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
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
* 1 4
s 12
= 11 13
imp 14 6
all 15
imp 16 6
v n2
* 2 13
+ 19 1
= 18 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 17 25
imp 26 6
s 18
+ 28 2
v n7
= 29 30
imp 31 6
all 32
imp 33 6
s 4
+ 35 2
v n3
* 28 37
s 38
= 36 39
imp 40 6
all 41
imp 42 6
v n4
* 2 39
+ 45 4
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
v n8
* 4 54
s 55
+ 56 2
s 28
* 58 37
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 2 60
+ 65 55
= 44 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 53 73
imp 34 74
all 75
all 76
s 44
+ 78 2
v n5
s 80
* 81 4
s 82
= 79 83
imp 84 6
all 85
imp 86 6
* 2 83
+ 88 44
= 18 89
imp 90 6
all 91
imp 92 6
imp 93 6
imp 87 94
imp 95 6
imp 96 6
imp 77 97
imp 98 6
imp 99 6
imp 27 100
imp 101 6
imp 102 6
all 103
imp 104 6
imp 105 6
all 106
imp 107 6
= 36 18
imp 109 6
all 110
imp 111 6
= 3 13
imp 113 6
all 114
imp 115 6
+ 19 0
= 18 117
imp 118 6
all 119
imp 120 6
imp 121 6
imp 116 122
imp 123 6
+ 81 2
s 30
* 126 4
s 127
= 125 128
imp 129 6
all 130
imp 131 6
* 2 128
+ 133 80
= 18 134
imp 135 6
all 136
imp 137 6
imp 138 6
imp 132 139
imp 140 6
v n11
= 79 142
imp 143 6
all 144
imp 145 6
s 37
+ 147 2
* 78 30
s 149
= 148 150
imp 151 6
all 152
imp 153 6
* 2 150
+ 155 37
= 54 156
imp 157 6
all 158
imp 159 6
imp 160 6
imp 154 161
imp 162 6
* 78 80
s 164
= 29 165
imp 166 6
all 167
imp 168 6
v n6
* 2 165
+ 171 18
= 170 172
imp 173 6
all 174
imp 175 6
imp 176 6
imp 169 177
imp 178 6
s 78
* 180 80
s 181
= 36 182
imp 183 6
all 184
imp 185 6
* 2 182
+ 187 4
= 170 188
imp 189 6
all 190
imp 191 6
imp 192 6
imp 186 193
imp 194 6
v n12
= 148 196
imp 197 6
all 198
imp 199 6
* 142 4
+ 201 18
= 2 202
imp 203 6
imp 200 204
imp 205 6
imp 195 206
imp 179 207
imp 163 208
imp 146 209
all 210
all 211
all 212
all 213
imp 214 6
imp 141 215
imp 216 6
imp 217 6
imp 124 218
imp 219 6
imp 220 6
all 221
imp 222 6
imp 223 6
all 224
imp 225 6
imp 226 6
all 227
imp 228 6
imp 229 6
all 230
imp 231 6
imp 112 232
imp 108 233
all 234
all 235
all 236
imp 9 237
all 238
* 1 18
s 240
= 3 241
imp 242 6
all 243
imp 244 6
* 2 241
+ 246 0
= 37 247
imp 248 6
all 249
imp 250 6
imp 251 6
imp 245 252
imp 253 6
s 170
* 255 18
s 256
= 36 257
imp 258 6
all 259
imp 260 6
* 2 257
+ 262 4
= 37 263
imp 264 6
all 265
imp 266 6
imp 267 6
imp 261 268
imp 269 6
v n10
= 79 271
imp 272 6
all 273
imp 274 6
* 78 54
s 276
= 148 277
imp 278 6
all 279
imp 280 6
v n9
* 2 277
+ 283 37
= 282 284
imp 285 6
all 286
imp 287 6
imp 288 6
imp 281 289
imp 290 6
* 78 170
s 292
= 29 293
imp 294 6
all 295
imp 296 6
* 2 293
+ 298 18
= 30 299
imp 300 6
all 301
imp 302 6
imp 303 6
imp 297 304
imp 305 6
* 180 170
s 307
= 36 308
imp 309 6
all 310
imp 311 6
* 2 308
+ 313 4
= 30 314
imp 315 6
all 316
imp 317 6
imp 318 6
imp 312 319
imp 320 6
= 148 142
imp 322 6
all 323
imp 324 6
* 271 4
+ 326 18
= 2 327
imp 328 6
imp 325 329
imp 330 6
imp 321 331
imp 306 332
imp 291 333
imp 275 334
all 335
all 336
all 337
all 338
imp 339 6
imp 270 340
imp 341 6
imp 342 6
imp 254 343
imp 344 6
= 29 54
imp 346 6
all 347
imp 348 6
* 28 170
s 350
= 36 351
imp 352 6
all 353
imp 354 6
* 2 351
+ 356 4
= 30 357
imp 358 6
all 359
imp 360 6
imp 361 6
imp 355 362
imp 363 6
= 36 282
imp 365 6
all 366
imp 367 6
imp 364 368
imp 349 369
all 370
all 371
imp 345 372
all 373
all 374
all 375
all 376
all 377
all 378
all 379
* 78 4
s 381
= 148 382
imp 383 6
all 384
imp 385 6
* 2 382
+ 387 37
= 18 388
imp 389 6
all 390
imp 391 6
imp 392 6
imp 386 393
imp 394 6
= 29 170
imp 396 6
all 397
imp 398 6
* 28 30
s 400
= 36 401
imp 402 6
all 403
imp 404 6
* 2 401
+ 406 4
= 54 407
imp 408 6
all 409
imp 410 6
imp 411 6
imp 405 412
imp 413 6
imp 414 53
imp 399 415
all 416
all 417
imp 418 6
imp 395 419
imp 420 6
imp 421 6
all 422
imp 423 6
imp 424 6
all 425
imp 426 6
all 427
all 428
all 429
all 430
= 36 80
imp 432 6
all 433
imp 434 6
* 147 44
s 436
= 29 437
imp 438 6
all 439
imp 440 6
* 2 437
+ 442 18
= 80 443
imp 444 6
all 445
imp 446 6
imp 447 6
imp 441 448
imp 449 6
v n15
v n16
* 451 452
+ 453 30
s 454
v n19
* 455 456
s 457
= 79 458
imp 459 6
all 460
imp 461 6
v n20
* 2 458
+ 464 44
= 463 465
imp 466 6
all 467
imp 468 6
imp 469 6
imp 462 470
imp 471 6
v n17
* 455 473
s 474
= 148 475
imp 476 6
all 477
imp 478 6
v n18
* 2 475
+ 481 37
= 480 482
imp 483 6
all 484
imp 485 6
imp 486 6
imp 479 487
imp 488 6
v n13
* 126 490
s 491
= 29 492
imp 493 6
all 494
imp 495 6
v n14
* 2 492
+ 498 18
= 497 499
imp 500 6
all 501
imp 502 6
imp 503 6
imp 496 504
imp 505 6
+ 18 2
= 507 196
imp 508 6
all 509
imp 510 6
+ 4 2
= 512 142
imp 511 513
+ 196 2
= 515 18
imp 516 6
all 517
imp 518 6
= 2 0
imp 519 520
imp 521 6
imp 514 522
imp 523 6
* 37 4
* 18 2
+ 525 526
= 44 527
imp 528 6
imp 524 529
imp 530 6
imp 531 6
imp 506 532
imp 533 6
imp 534 6
imp 489 535
imp 536 6
imp 537 6
imp 472 538
imp 539 6
imp 540 6
all 541
imp 542 6
imp 543 6
all 544
imp 545 6
imp 546 6
all 547
imp 548 6
imp 549 6
all 550
imp 551 6
+ 18 4
s 553
+ 554 2
s 147
* 556 44
s 557
= 555 558
imp 559 6
all 560
imp 561 6
* 2 558
+ 563 553
= 80 564
imp 565 6
all 566
imp 567 6
imp 568 6
imp 562 569
imp 570 6
imp 571 6
imp 552 572
imp 573 6
imp 574 6
imp 450 575
imp 576 6
imp 577 6
all 578
imp 579 6
imp 580 6
all 581
imp 582 6
imp 435 583
all 584
imp 585 6
imp 395 586
imp 587 6
imp 588 6
imp 124 589
imp 590 6
imp 591 6
all 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
all 600
all 601
all 602
all 603
all 604
all 605
all 606
all 607
all 608
all 609
= 29 37
imp 611 6
all 612
imp 613 6
* 28 44
s 615
= 36 616
imp 617 6
all 618
imp 619 6
* 2 616
+ 621 4
= 80 622
imp 623 6
all 624
imp 625 6
imp 626 6
imp 620 627
imp 628 6
= 36 170
imp 630 6
all 631
imp 632 6
imp 629 633
imp 614 634
all 635
all 636
* 78 18
s 638
= 36 639
imp 640 6
all 641
imp 642 6
* 2 639
+ 644 4
= 37 645
imp 646 6
all 647
imp 648 6
imp 649 6
imp 643 650
imp 651 6
= 79 54
imp 653 6
all 654
imp 655 6
* 78 282
s 657
= 148 658
imp 659 6
all 660
imp 661 6
* 2 658
+ 663 37
= 271 664
imp 665 6
all 666
imp 667 6
imp 668 6
imp 662 669
imp 670 6
imp 671 333
imp 656 672
all 673
all 674
all 675
all 676
imp 677 6
imp 652 678
imp 679 6
imp 680 6
imp 254 681
imp 682 6
imp 683 6
all 684
imp 685 6
imp 686 6
all 687
imp 688 6
imp 689 6
all 690
imp 691 6
imp 637 692
all 693
all 694
all 695
all 696
= 79 170
imp 698 6
all 699
imp 700 6
* 44 142
+ 702 37
s 703
* 704 497
s 705
= 29 706
imp 707 6
all 708
imp 709 6
* 2 706
+ 711 18
= 451 712
imp 713 6
all 714
imp 715 6
imp 716 6
imp 710 717
imp 718 6
* 704 196
s 720
= 36 721
imp 722 6
all 723
imp 724 6
* 2 721
+ 726 4
= 490 727
imp 728 6
all 729
imp 730 6
imp 731 6
imp 725 732
imp 733 6
+ 553 2
= 735 80
imp 736 6
all 737
imp 738 6
* 4 2
= 740 0
imp 741 6
imp 739 742
imp 743 6
imp 734 744
imp 719 745
imp 325 746
imp 701 747
all 748
all 749
all 750
all 751
+ 255 2
= 753 18
imp 754 6
all 755
imp 756 6
= 29 282
imp 758 6
all 759
imp 760 6
= 36 81
imp 762 6
all 763
imp 764 6
imp 364 765
imp 761 766
all 767
all 768
= 507 282
imp 770 6
all 771
imp 772 6
* 473 480
+ 774 30
s 775
v n21
* 776 777
s 778
= 79 779
imp 780 6
all 781
imp 782 6
v n22
* 2 779
+ 785 44
= 784 786
imp 787 6
all 788
imp 789 6
imp 790 6
imp 783 791
imp 792 6
* 776 456
s 794
= 148 795
imp 796 6
all 797
imp 798 6
* 2 795
+ 800 37
= 463 801
imp 802 6
all 803
imp 804 6
imp 805 6
imp 799 806
imp 807 6
* 126 451
s 809
= 29 810
imp 811 6
all 812
imp 813 6
* 2 810
+ 815 18
= 452 816
imp 817 6
all 818
imp 819 6
imp 820 6
imp 814 821
imp 822 6
= 507 497
imp 824 6
all 825
imp 826 6
= 512 490
imp 827 828
+ 497 2
= 830 18
imp 831 6
all 832
imp 833 6
imp 834 520
imp 835 6
imp 829 836
imp 837 6
imp 838 529
imp 839 6
imp 840 6
imp 823 841
imp 842 6
imp 843 6
imp 808 844
imp 845 6
imp 846 6
imp 793 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 855 6
all 856
imp 857 6
imp 858 6
all 859
imp 860 6
imp 861 572
imp 862 6
imp 863 6
imp 450 864
imp 865 6
imp 866 6
all 867
imp 868 6
imp 869 6
all 870
imp 871 6
imp 435 872
all 873
imp 874 6
imp 395 875
imp 876 6
imp 877 6
imp 124 878
imp 879 6
imp 880 6
all 881
imp 882 6
imp 883 6
all 884
imp 885 6
* 37 80
* 18 887
= 512 888
imp 889 6
all 890
imp 891 6
imp 886 892
imp 773 893
all 894
all 895
imp 769 896
imp 757 897
imp 752 898
all 899
all 900
all 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
all 909
* 1 37
s 911
= 3 912
imp 913 6
all 914
imp 915 6
* 2 912
+ 917 0
= 44 918
imp 919 6
all 920
imp 921 6
imp 922 6
imp 916 923
imp 924 6
* 126 37
s 926
= 29 927
imp 928 6
all 929
imp 930 6
* 2 927
+ 932 18
= 44 933
imp 934 6
all 935
imp 936 6
imp 937 6
imp 931 938
imp 939 6
= 29 150
imp 941 6
all 942
imp 943 6
+ 155 18
= 54 945
imp 946 6
all 947
imp 948 6
imp 949 6
imp 944 950
imp 951 6
* 180 30
s 953
= 36 954
imp 955 6
all 956
imp 957 6
* 2 954
+ 959 4
= 54 960
imp 961 6
all 962
imp 963 6
imp 964 6
imp 958 965
imp 966 6
imp 967 206
imp 952 968
imp 671 969
imp 146 970
all 971
all 972
all 973
all 974
imp 975 6
imp 940 976
imp 977 6
imp 978 6
imp 925 979
imp 980 6
= 29 142
imp 982 6
all 983
imp 984 6
* 4 196
s 986
+ 987 2
= 988 60
imp 989 6
all 990
imp 991 6
+ 65 986
= 44 993
imp 994 6
all 995
imp 996 6
imp 997 6
imp 992 998
imp 999 6
imp 53 1000
imp 985 1001
all 1002
all 1003
s 282
* 1005 4
s 1006
= 148 1007
imp 1008 6
all 1009
imp 1010 6
* 2 1007
+ 1012 37
= 18 1013
imp 1014 6
all 1015
imp 1016 6
imp 1017 6
imp 1011 1018
imp 1019 6
imp 1020 6
imp 1004 1021
imp 1022 6
imp 1023 6
imp 27 1024
imp 1025 6
imp 1026 6
all 1027
imp 1028 6
imp 1029 6
all 1030
imp 1031 6
= 29 4
imp 1033 6
all 1034
imp 1035 6
imp 1032 1036
imp 981 1037
all 1038
all 1039
all 1040
all 1041
all 1042
all 1043
all 1044
all 1045
= 148 271
imp 1047 6
all 1048
imp 1049 6
* 44 271
+ 1051 37
s 1052
* 1053 497
s 1054
= 29 1055
imp 1056 6
all 1057
imp 1058 6
* 2 1055
+ 1060 18
= 451 1061
imp 1062 6
all 1063
imp 1064 6
imp 1065 6
imp 1059 1066
imp 1067 6
* 1053 196
s 1069
= 36 1070
imp 1071 6
all 1072
imp 1073 6
* 2 1070
+ 1075 4
= 490 1076
imp 1077 6
all 1078
imp 1079 6
imp 1080 6
imp 1074 1081
imp 1082 6
= 735 282
imp 1084 6
all 1085
imp 1086 6
imp 1087 742
imp 1088 6
imp 1083 1089
imp 1068 1090
imp 1050 1091
imp 146 1092
all 1093
all 1094
all 1095
all 1096
= 29 271
imp 1098 6
all 1099
imp 1100 6
s 54
* 4 1102
s 1103
+ 1104 2
= 1105 60
imp 1106 6
all 1107
imp 1108 6
+ 65 1103
= 44 1110
imp 1111 6
all 1112
imp 1113 6
imp 1114 6
imp 1109 1115
imp 1116 6
imp 53 1117
imp 1101 1118
all 1119
all 1120
* 1102 4
s 1122
= 125 1123
imp 1124 6
all 1125
imp 1126 6
* 2 1123
+ 1128 80
= 18 1129
imp 1130 6
all 1131
imp 1132 6
imp 1133 6
imp 1127 1134
imp 1135 6
imp 1136 6
imp 1121 1137
imp 1138 6
imp 1139 6
imp 27 1140
imp 1141 6
imp 1142 6
all 1143
imp 1144 6
imp 1145 6
all 1146
imp 1147 6
* 271 282
* 1149 54
s 1150
* 4 1151
s 1152
+ 1153 2
= 1154 60
imp 1155 6
all 1156
imp 1157 6
+ 65 1152
= 44 1159
imp 1160 6
all 1161
imp 1162 6
imp 1163 6
imp 1158 1164
imp 1165 6
imp 53 1166
imp 985 1167
all 1168
all 1169
= 79 1007
imp 1171 6
all 1172
imp 1173 6
+ 1012 44
= 18 1175
imp 1176 6
all 1177
imp 1178 6
imp 1179 6
imp 1174 1180
imp 1181 6
imp 1182 6
imp 1170 1183
imp 1184 6
imp 1185 6
imp 27 1186
imp 1187 6
imp 1188 6
all 1189
imp 1190 6
imp 1191 6
all 1192
imp 1193 6
= 36 37
imp 1195 6
all 1196
imp 1197 6
* 1 80
s 1199
= 3 1200
imp 1201 6
all 1202
imp 1203 6
* 2 1200
+ 1205 0
= 170 1206
imp 1207 6
all 1208
imp 1209 6
imp 1210 6
imp 1204 1211
imp 1212 6
s 271
+ 1214 2
s 451
* 1216 80
s 1217
= 1215 1218
imp 1219 6
all 1220
imp 1221 6
* 2 1218
+ 1223 271
= 170 1224
imp 1225 6
all 1226
imp 1227 6
imp 1228 6
imp 1222 1229
imp 1230 6
= 79 456
imp 1232 6
all 1233
imp 1234 6
* 78 142
s 1236
= 148 1237
imp 1238 6
all 1239
imp 1240 6
* 2 1237
+ 1242 37
= 196 1243
imp 1244 6
all 1245
imp 1246 6
imp 1247 6
imp 1241 1248
imp 1249 6
= 29 658
imp 1251 6
all 1252
imp 1253 6
+ 663 18
= 271 1255
imp 1256 6
all 1257
imp 1258 6
imp 1259 6
imp 1254 1260
imp 1261 6
* 180 282
s 1263
= 36 1264
imp 1265 6
all 1266
imp 1267 6
* 2 1264
+ 1269 4
= 271 1270
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
imp 1268 1275
imp 1276 6
s 473
= 148 1278
imp 1279 6
all 1280
imp 1281 6
s 452
* 1283 4
+ 1284 18
= 2 1285
imp 1286 6
imp 1282 1287
imp 1288 6
imp 1277 1289
imp 1262 1290
imp 1250 1291
imp 1235 1292
all 1293
all 1294
all 1295
all 1296
imp 1297 6
imp 1231 1298
imp 1299 6
imp 1300 6
imp 1213 1301
imp 1302 6
= 29 480
imp 1304 6
all 1305
imp 1306 6
* 28 80
s 1308
= 36 1309
imp 1310 6
all 1311
imp 1312 6
* 2 1309
+ 1314 4
= 170 1315
imp 1316 6
all 1317
imp 1318 6
imp 1319 6
imp 1313 1320
imp 1321 6
s 456
* 1323 4
s 1324
= 148 1325
imp 1326 6
all 1327
imp 1328 6
* 2 1325
+ 1330 37
= 18 1331
imp 1332 6
all 1333
imp 1334 6
imp 1335 6
imp 1329 1336
imp 1337 6
= 36 463
imp 1339 6
all 1340
imp 1341 6
v n26
* 142 1343
+ 1344 30
s 1345
v n30
* 1346 1347
s 1348
= 79 1349
imp 1350 6
all 1351
imp 1352 6
v n31
* 2 1349
+ 1355 44
= 1354 1356
imp 1357 6
all 1358
imp 1359 6
imp 1360 6
imp 1353 1361
imp 1362 6
v n28
* 1346 1364
s 1365
= 148 1366
imp 1367 6
all 1368
imp 1369 6
v n29
* 2 1366
+ 1372 37
= 1371 1373
imp 1374 6
all 1375
imp 1376 6
imp 1377 6
imp 1370 1378
imp 1379 6
* 126 480
s 1381
= 29 1382
imp 1383 6
all 1384
imp 1385 6
* 2 1382
+ 1387 18
= 456 1388
imp 1389 6
all 1390
imp 1391 6
imp 1392 6
imp 1386 1393
imp 1394 6
v n24
= 507 1396
imp 1397 6
all 1398
imp 1399 6
v n23
= 512 1401
imp 1400 1402
+ 1396 2
= 1404 18
imp 1405 6
all 1406
imp 1407 6
imp 1408 520
imp 1409 6
imp 1403 1410
imp 1411 6
imp 1412 529
imp 1413 6
imp 1414 6
imp 1395 1415
imp 1416 6
imp 1417 6
imp 1380 1418
imp 1419 6
imp 1420 6
imp 1363 1421
imp 1422 6
imp 1423 6
all 1424
imp 1425 6
imp 1426 6
all 1427
imp 1428 6
imp 1429 6
all 1430
imp 1431 6
imp 1432 6
all 1433
imp 1434 6
imp 1435 572
imp 1436 6
imp 1437 6
imp 450 1438
imp 1439 6
imp 1440 6
all 1441
imp 1442 6
imp 1443 6
all 1444
imp 1445 6
imp 1342 1446
all 1447
imp 1448 6
imp 1338 1449
imp 1450 6
imp 1451 6
imp 124 1452
imp 1453 6
imp 1454 6
all 1455
imp 1456 6
imp 1457 6
all 1458
imp 1459 6
imp 1322 1460
imp 1307 1461
all 1462
all 1463
+ 1005 2
s 1284
= 1465 1466
imp 1467 6
all 1468
imp 1469 6
* 2 1466
+ 1471 282
= 18 1472
imp 1473 6
all 1474
imp 1475 6
imp 1476 6
imp 1470 1477
imp 1478 6
= 79 463
imp 1480 6
all 1481
imp 1482 6
* 456 480
* 1484 473
s 1485
= 148 1486
imp 1487 6
all 1488
imp 1489 6
* 480 473
* 1491 452
s 1492
* 1493 4
+ 1494 18
= 2 1495
imp 1496 6
imp 1490 1497
imp 1498 6
imp 195 1499
imp 179 1500
imp 163 1501
imp 1483 1502
all 1503
all 1504
all 1505
all 1506
imp 1507 6
imp 1479 1508
imp 1509 6
imp 1510 6
imp 124 1511
imp 1512 6
imp 1513 6
imp 1464 1514
imp 1515 6
imp 1516 6
imp 1303 1517
imp 1518 6
imp 1519 6
all 1520
imp 1521 6
imp 1522 6
all 1523
imp 1524 6
imp 1525 6
all 1526
imp 1527 6
imp 1528 6
all 1529
imp 1530 6
imp 1531 6
all 1532
imp 1533 6
imp 1534 6
all 1535
imp 1536 6
imp 1537 6
all 1538
imp 1539 6
imp 1540 6
all 1541
imp 1542 6
imp 1543 6
imp 1198 1544
imp 1545 6
imp 1546 6
all 1547
imp 1548 6
imp 1198 1549
imp 1194 1550
imp 1148 1551
imp 1097 1552
all 1553
all 1554
all 1555
all 1556
all 1557
all 1558
all 1559
all 1560
all 1561
all 1562
all 1563
imp 1046 1564
imp 910 1565
imp 697 1566
imp 610 1567
imp 431 1568
imp 380 1569
imp 239 1570"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 8 5
bot
imp 81 82
all 83
imp 84 82
all 85
= 2 5
imp 87 82
all 88
imp 89 82
all 90
= 8 6
imp 92 82
all 93
imp 94 82
all 95
= 5 1
= 25 5
imp 98 82
all 99
imp 100 82
imp 97 101
all 102
all 103
v n3
+ 105 1
= 106 17
imp 107 82
all 108
imp 109 82
= 106 5
imp 111 82
all 112
imp 113 82
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 1
= 121 105
imp 122 82
all 123
imp 124 82
+ 120 17
+ 126 1
+ 105 5
= 127 128
imp 129 82
all 130
imp 131 82
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
* 120 17
+ 139 1
* 105 5
= 140 141
imp 142 82
all 143
imp 144 82
imp 101 145
imp 125 146
all 147
all 148
all 149
all 150
+ 128 1
= 152 18
imp 153 82
all 154
imp 155 82
imp 156 110
all 157
all 158
all 159
s 17
+ 161 1
= 162 6
imp 163 82
all 164
imp 165 82
imp 101 166
all 167
all 168
= 7 5
imp 170 82
all 171
imp 172 82
imp 173 82
all 174
= 1 0
imp 176 82
s 1
= 5 178
imp 179 82
all 180
imp 181 82
imp 177 182
all 183
imp 101 82
= 8 17
imp 186 82
all 187
imp 188 82
imp 185 189
all 190
all 191
imp 97 82
= 162 5
imp 194 82
all 195
imp 196 82
imp 193 197
imp 101 198
all 199
all 200
imp 189 97
imp 101 202
all 203
all 204
s 0
+ 206 1
= 207 5
imp 208 82
all 209
imp 210 82
s 206
+ 212 1
* 206 5
s 214
= 213 215
imp 216 82
all 217
imp 218 82
* 1 215
+ 220 206
= 17 221
imp 222 82
all 223
imp 224 82
imp 225 82
imp 219 226
imp 227 82
v n7
= 162 229
imp 230 82
all 231
imp 232 82
* 161 105
s 234
= 7 235
imp 236 82
all 237
imp 238 82
* 1 235
+ 240 5
= 120 241
imp 242 82
all 243
imp 244 82
imp 245 82
imp 239 246
imp 247 82
v n8
* 5 249
s 250
+ 251 1
s 161
* 253 105
s 254
= 252 255
imp 256 82
all 257
imp 258 82
* 1 255
+ 260 250
= 120 261
imp 262 82
all 263
imp 264 82
imp 265 82
imp 259 266
imp 267 82
imp 248 268
imp 233 269
all 270
all 271
s 120
+ 273 1
v n5
s 275
* 276 5
s 277
= 274 278
imp 279 82
all 280
imp 281 82
* 1 278
+ 283 120
= 17 284
imp 285 82
all 286
imp 287 82
imp 288 82
imp 282 289
imp 290 82
imp 291 82
imp 272 292
imp 293 82
imp 294 82
imp 228 295
imp 296 82
imp 297 82
all 298
imp 299 82
imp 300 82
all 301
imp 302 82
= 7 17
imp 304 82
all 305
imp 306 82
= 207 215
imp 308 82
all 309
imp 310 82
+ 220 0
= 17 312
imp 313 82
all 314
imp 315 82
imp 316 82
imp 311 317
imp 318 82
+ 276 1
s 229
* 321 5
s 322
= 320 323
imp 324 82
all 325
imp 326 82
* 1 323
+ 328 275
= 17 329
imp 330 82
all 331
imp 332 82
imp 333 82
imp 327 334
imp 335 82
v n11
= 274 337
imp 338 82
all 339
imp 340 82
s 105
+ 342 1
* 273 229
s 344
= 343 345
imp 346 82
all 347
imp 348 82
* 1 345
+ 350 105
= 249 351
imp 352 82
all 353
imp 354 82
imp 355 82
imp 349 356
imp 357 82
* 273 275
s 359
= 162 360
imp 361 82
all 362
imp 363 82
v n6
* 1 360
+ 366 17
= 365 367
imp 368 82
all 369
imp 370 82
imp 371 82
imp 364 372
imp 373 82
s 273
* 375 275
s 376
= 7 377
imp 378 82
all 379
imp 380 82
* 1 377
+ 382 5
= 365 383
imp 384 82
all 385
imp 386 82
imp 387 82
imp 381 388
imp 389 82
v n12
= 343 391
imp 392 82
all 393
imp 394 82
* 337 5
+ 396 17
= 1 397
imp 398 82
imp 395 399
imp 400 82
imp 390 401
imp 374 402
imp 358 403
imp 341 404
all 405
all 406
all 407
all 408
imp 409 82
imp 336 410
imp 411 82
imp 412 82
imp 319 413
imp 414 82
imp 415 82
all 416
imp 417 82
imp 418 82
all 419
imp 420 82
imp 421 82
all 422
imp 423 82
imp 424 82
all 425
imp 426 82
imp 307 427
imp 303 428
all 429
all 430
all 431
imp 211 432
all 433
imp 434 433
all 435
= 207 6
imp 437 82
all 438
imp 439 82
all 440
* 206 17
s 442
= 207 443
imp 444 82
all 445
imp 446 82
* 1 443
+ 448 0
= 105 449
imp 450 82
all 451
imp 452 82
imp 453 82
imp 447 454
imp 455 82
s 365
* 457 17
s 458
= 7 459
imp 460 82
all 461
imp 462 82
* 1 459
+ 464 5
= 105 465
imp 466 82
all 467
imp 468 82
imp 469 82
imp 463 470
imp 471 82
v n10
= 274 473
imp 474 82
all 475
imp 476 82
* 273 249
s 478
= 343 479
imp 480 82
all 481
imp 482 82
v n9
* 1 479
+ 485 105
= 484 486
imp 487 82
all 488
imp 489 82
imp 490 82
imp 483 491
imp 492 82
* 273 365
s 494
= 162 495
imp 496 82
all 497
imp 498 82
* 1 495
+ 500 17
= 229 501
imp 502 82
all 503
imp 504 82
imp 505 82
imp 499 506
imp 507 82
* 375 365
s 509
= 7 510
imp 511 82
all 512
imp 513 82
* 1 510
+ 515 5
= 229 516
imp 517 82
all 518
imp 519 82
imp 520 82
imp 514 521
imp 522 82
= 343 337
imp 524 82
all 525
imp 526 82
* 473 5
+ 528 17
= 1 529
imp 530 82
imp 527 531
imp 532 82
imp 523 533
imp 508 534
imp 493 535
imp 477 536
all 537
all 538
all 539
all 540
imp 541 82
imp 472 542
imp 543 82
imp 544 82
imp 456 545
imp 546 82
= 162 249
imp 548 82
all 549
imp 550 82
* 161 365
s 552
= 7 553
imp 554 82
all 555
imp 556 82
* 1 553
+ 558 5
= 229 559
imp 560 82
all 561
imp 562 82
imp 563 82
imp 557 564
imp 565 82
= 7 484
imp 567 82
all 568
imp 569 82
imp 566 570
imp 551 571
all 572
all 573
imp 547 574
all 575
all 576
all 577
all 578
all 579
all 580
all 581
imp 582 575
all 583
all 584
all 585
all 586
all 587
all 588
all 589
* 273 5
s 591
= 343 592
imp 593 82
all 594
imp 595 82
* 1 592
+ 597 105
= 17 598
imp 599 82
all 600
imp 601 82
imp 602 82
imp 596 603
imp 604 82
= 162 365
imp 606 82
all 607
imp 608 82
* 161 229
s 610
= 7 611
imp 612 82
all 613
imp 614 82
* 1 611
+ 616 5
= 249 617
imp 618 82
all 619
imp 620 82
imp 621 82
imp 615 622
imp 623 82
imp 624 248
imp 609 625
all 626
all 627
imp 628 82
imp 605 629
imp 630 82
imp 631 82
all 632
imp 633 82
imp 634 82
all 635
imp 636 82
all 637
all 638
all 639
all 640
imp 641 637
all 642
all 643
all 644
all 645
imp 166 101
all 647
all 648
= 7 342
imp 650 82
all 651
imp 652 82
* 342 1
+ 654 5
= 655 17
imp 656 82
all 657
imp 658 82
imp 659 82
imp 653 660
imp 661 82
imp 662 82
all 663
imp 664 82
all 665
all 666
* 235 1
+ 668 5
= 669 120
imp 670 82
all 671
imp 672 82
imp 673 82
imp 239 674
imp 675 82
imp 676 248
all 677
all 678
all 679
all 680
imp 248 82
all 682
imp 683 82
all 684
all 685
all 686
imp 185 307
all 688
all 689
= 274 276
imp 691 82
all 692
imp 693 82
+ 591 105
= 695 275
* 273 1
+ 697 17
= 698 275
imp 699 189
imp 696 700
imp 694 701
all 702
all 703
all 704
all 705
all 706
all 707
= 162 342
imp 709 82
all 710
imp 711 82
+ 654 17
= 713 120
imp 714 82
all 715
imp 716 82
imp 717 82
imp 712 718
imp 719 82
= 655 120
imp 721 82
all 722
imp 723 82
imp 724 82
imp 653 725
imp 726 82
imp 727 97
imp 720 728
all 729
all 730
all 731
all 732
imp 248 676
all 734
all 735
all 736
all 737
* 342 120
s 739
= 162 740
imp 741 82
all 742
imp 743 82
* 1 740
+ 745 17
= 275 746
imp 747 82
all 748
imp 749 82
imp 750 82
imp 744 751
imp 752 82
= 7 740
imp 754 82
all 755
imp 756 82
+ 745 5
= 275 758
imp 759 82
all 760
imp 761 82
imp 762 82
imp 757 763
imp 764 82
imp 765 97
imp 753 766
all 767
all 768
all 769
all 770
all 771
= 162 275
imp 773 82
all 774
imp 775 82
* 161 249
s 777
= 7 778
imp 779 82
all 780
imp 781 82
* 1 778
+ 783 5
= 484 784
imp 785 82
all 786
imp 787 82
imp 788 82
imp 782 789
imp 790 82
imp 791 566
imp 776 792
all 793
all 794
= 162 105
imp 796 82
all 797
imp 798 82
* 161 120
s 800
= 7 801
imp 802 82
all 803
imp 804 82
* 1 801
+ 806 5
= 275 807
imp 808 82
all 809
imp 810 82
imp 811 82
imp 805 812
imp 813 82
imp 814 566
imp 799 815
imp 795 816
all 817
all 818
all 819
all 820
all 821
all 822
all 823
s 484
* 825 5
s 826
= 343 827
imp 828 82
all 829
imp 830 82
* 1 827
+ 832 105
= 17 833
imp 834 82
all 835
imp 836 82
imp 837 82
imp 831 838
imp 839 82
= 7 473
imp 841 82
all 842
imp 843 82
v n16
* 337 845
+ 846 229
s 847
v n19
* 848 849
s 850
= 274 851
imp 852 82
all 853
imp 854 82
v n20
* 1 851
+ 857 120
= 856 858
imp 859 82
all 860
imp 861 82
imp 862 82
imp 855 863
imp 864 82
v n17
* 848 866
s 867
= 343 868
imp 869 82
all 870
imp 871 82
v n18
* 1 868
+ 874 105
= 873 875
imp 876 82
all 877
imp 878 82
imp 879 82
imp 872 880
imp 881 82
v n14
* 321 883
s 884
= 162 885
imp 886 82
all 887
imp 888 82
v n15
* 1 885
+ 891 17
= 890 892
imp 893 82
all 894
imp 895 82
imp 896 82
imp 889 897
imp 898 82
v n13
= 25 900
imp 901 82
all 902
imp 903 82
= 8 391
imp 904 905
+ 900 1
= 907 17
imp 908 82
all 909
imp 910 82
imp 911 176
imp 912 82
imp 906 913
imp 914 82
+ 141 63
= 120 916
imp 917 82
imp 915 918
imp 919 82
imp 920 82
imp 899 921
imp 922 82
imp 923 82
imp 882 924
imp 925 82
imp 926 82
imp 865 927
imp 928 82
imp 929 82
all 930
imp 931 82
imp 932 82
all 933
imp 934 82
imp 935 82
all 936
imp 937 82
imp 938 82
all 939
imp 940 82
s 18
+ 942 1
s 342
* 944 120
s 945
= 943 946
imp 947 82
all 948
imp 949 82
* 1 946
+ 951 18
= 275 952
imp 953 82
all 954
imp 955 82
imp 956 82
imp 950 957
imp 958 82
imp 959 82
imp 941 960
imp 961 82
imp 962 82
imp 753 963
imp 964 82
imp 965 82
all 966
imp 967 82
imp 968 82
all 969
imp 970 82
imp 844 971
all 972
imp 973 82
imp 840 974
imp 975 82
imp 976 82
imp 319 977
imp 978 82
imp 979 82
all 980
imp 981 82
imp 982 82
all 983
imp 984 82
imp 985 82
all 986
imp 987 82
imp 307 988
all 989
s 337
* 991 5
s 992
= 343 993
imp 994 82
all 995
imp 996 82
* 1 993
+ 998 105
= 17 999
imp 1000 82
all 1001
imp 1002 82
imp 1003 82
imp 997 1004
imp 1005 82
= 7 391
imp 1007 82
all 1008
imp 1009 82
* 337 873
+ 1011 229
s 1012
v n21
* 1013 1014
s 1015
= 274 1016
imp 1017 82
all 1018
imp 1019 82
v n22
* 1 1016
+ 1022 120
= 1021 1023
imp 1024 82
all 1025
imp 1026 82
imp 1027 82
imp 1020 1028
imp 1029 82
* 1013 849
s 1031
= 343 1032
imp 1033 82
all 1034
imp 1035 82
* 1 1032
+ 1037 105
= 856 1038
imp 1039 82
all 1040
imp 1041 82
imp 1042 82
imp 1036 1043
imp 1044 82
* 321 845
s 1046
= 162 1047
imp 1048 82
all 1049
imp 1050 82
* 1 1047
+ 1052 17
= 866 1053
imp 1054 82
all 1055
imp 1056 82
imp 1057 82
imp 1051 1058
imp 1059 82
= 25 890
imp 1061 82
all 1062
imp 1063 82
= 8 883
imp 1064 1065
+ 890 1
= 1067 17
imp 1068 82
all 1069
imp 1070 82
imp 1071 176
imp 1072 82
imp 1066 1073
imp 1074 82
imp 1075 918
imp 1076 82
imp 1077 82
imp 1060 1078
imp 1079 82
imp 1080 82
imp 1045 1081
imp 1082 82
imp 1083 82
imp 1030 1084
imp 1085 82
imp 1086 82
all 1087
imp 1088 82
imp 1089 82
all 1090
imp 1091 82
imp 1092 82
all 1093
imp 1094 82
imp 1095 82
all 1096
imp 1097 82
imp 1098 960
imp 1099 82
imp 1100 82
imp 753 1101
imp 1102 82
imp 1103 82
all 1104
imp 1105 82
imp 1106 82
all 1107
imp 1108 82
imp 1010 1109
all 1110
imp 1111 82
imp 1006 1112
imp 1113 82
imp 1114 82
imp 319 1115
imp 1116 82
imp 1117 82
all 1118
imp 1119 82
imp 1120 82
all 1121
imp 1122 82
imp 248 1123
imp 776 1124
all 1125
all 1126
imp 1127 82
all 1128
imp 1129 82
imp 1130 82
all 1131
imp 1132 82
imp 990 1133
all 1134
imp 641 1135
all 1136
all 1137
all 1138
all 1139
all 1140
all 1141
all 1142
all 1143
= 7 275
imp 1145 82
all 1146
imp 1147 82
* 890 845
+ 1149 229
s 1150
* 1151 849
s 1152
= 274 1153
imp 1154 82
all 1155
imp 1156 82
* 1 1153
+ 1158 120
= 856 1159
imp 1160 82
all 1161
imp 1162 82
imp 1163 82
imp 1157 1164
imp 1165 82
* 1151 866
s 1167
= 343 1168
imp 1169 82
all 1170
imp 1171 82
* 1 1168
+ 1173 105
= 873 1174
imp 1175 82
all 1176
imp 1177 82
imp 1178 82
imp 1172 1179
imp 1180 82
* 321 900
s 1182
= 162 1183
imp 1184 82
all 1185
imp 1186 82
* 1 1183
+ 1188 17
= 883 1189
imp 1190 82
all 1191
imp 1192 82
imp 1193 82
imp 1187 1194
imp 1195 82
= 25 391
imp 1197 82
all 1198
imp 1199 82
= 8 337
imp 1200 1201
+ 391 1
= 1203 17
imp 1204 82
all 1205
imp 1206 82
imp 1207 176
imp 1208 82
imp 1202 1209
imp 1210 82
imp 1211 918
imp 1212 82
imp 1213 82
imp 1196 1214
imp 1215 82
imp 1216 82
imp 1181 1217
imp 1218 82
imp 1219 82
imp 1166 1220
imp 1221 82
imp 1222 82
all 1223
imp 1224 82
imp 1225 82
all 1226
imp 1227 82
imp 1228 82
all 1229
imp 1230 82
imp 1231 82
all 1232
imp 1233 82
imp 1234 960
imp 1235 82
imp 1236 82
imp 753 1237
imp 1238 82
imp 1239 82
all 1240
imp 1241 82
imp 1242 82
all 1243
imp 1244 82
imp 1148 1245
all 1246
imp 1247 82
imp 605 1248
imp 1249 82
imp 1250 82
imp 319 1251
imp 1252 82
imp 1253 82
all 1254
imp 1255 82
imp 1256 82
all 1257
imp 1258 82
imp 1259 82
all 1260
imp 1261 82
all 1262
all 1263
all 1264
all 1265
all 1266
all 1267
all 1268
all 1269
all 1270
all 1271
imp 1272 1263
all 1273
all 1274
all 1275
all 1276
all 1277
all 1278
all 1279
all 1280
all 1281
= 7 365
imp 1283 82
all 1284
imp 1285 82
imp 814 1286
imp 799 1287
all 1288
all 1289
* 273 17
s 1291
= 7 1292
imp 1293 82
all 1294
imp 1295 82
* 1 1292
+ 1297 5
= 105 1298
imp 1299 82
all 1300
imp 1301 82
imp 1302 82
imp 1296 1303
imp 1304 82
= 274 249
imp 1306 82
all 1307
imp 1308 82
* 273 484
s 1310
= 343 1311
imp 1312 82
all 1313
imp 1314 82
* 1 1311
+ 1316 105
= 473 1317
imp 1318 82
all 1319
imp 1320 82
imp 1321 82
imp 1315 1322
imp 1323 82
imp 1324 535
imp 1309 1325
all 1326
all 1327
all 1328
all 1329
imp 1330 82
imp 1305 1331
imp 1332 82
imp 1333 82
imp 456 1334
imp 1335 82
imp 1336 82
all 1337
imp 1338 82
imp 1339 82
all 1340
imp 1341 82
imp 1342 82
all 1343
imp 1344 82
imp 1290 1345
all 1346
all 1347
all 1348
all 1349
imp 1350 1347
all 1351
all 1352
all 1353
= 274 365
imp 1355 82
all 1356
imp 1357 82
* 120 337
+ 1359 105
s 1360
* 1361 883
s 1362
= 162 1363
imp 1364 82
all 1365
imp 1366 82
* 1 1363
+ 1368 17
= 890 1369
imp 1370 82
all 1371
imp 1372 82
imp 1373 82
imp 1367 1374
imp 1375 82
* 1361 391
s 1377
= 7 1378
imp 1379 82
all 1380
imp 1381 82
* 1 1378
+ 1383 5
= 900 1384
imp 1385 82
all 1386
imp 1387 82
imp 1388 82
imp 1382 1389
imp 1390 82
= 19 275
imp 1392 82
all 1393
imp 1394 82
= 52 0
imp 1396 82
imp 1395 1397
imp 1398 82
imp 1391 1399
imp 1376 1400
imp 527 1401
imp 1358 1402
all 1403
all 1404
all 1405
all 1406
+ 457 1
= 1408 17
imp 1409 82
all 1410
imp 1411 82
= 162 484
imp 1413 82
all 1414
imp 1415 82
= 7 276
imp 1417 82
all 1418
imp 1419 82
imp 566 1420
imp 1416 1421
all 1422
all 1423
= 25 484
imp 1425 82
all 1426
imp 1427 82
* 866 873
+ 1429 229
s 1430
* 1431 1014
s 1432
= 274 1433
imp 1434 82
all 1435
imp 1436 82
* 1 1433
+ 1438 120
= 1021 1439
imp 1440 82
all 1441
imp 1442 82
imp 1443 82
imp 1437 1444
imp 1445 82
* 1431 849
s 1447
= 343 1448
imp 1449 82
all 1450
imp 1451 82
* 1 1448
+ 1453 105
= 856 1454
imp 1455 82
all 1456
imp 1457 82
imp 1458 82
imp 1452 1459
imp 1460 82
* 321 890
s 1462
= 162 1463
imp 1464 82
all 1465
imp 1466 82
* 1 1463
+ 1468 17
= 845 1469
imp 1470 82
all 1471
imp 1472 82
imp 1473 82
imp 1467 1474
imp 1475 82
= 25 883
imp 1477 82
all 1478
imp 1479 82
= 8 900
imp 1480 1481
+ 883 1
= 1483 17
imp 1484 82
all 1485
imp 1486 82
imp 1487 176
imp 1488 82
imp 1482 1489
imp 1490 82
imp 1491 918
imp 1492 82
imp 1493 82
imp 1476 1494
imp 1495 82
imp 1496 82
imp 1461 1497
imp 1498 82
imp 1499 82
imp 1446 1500
imp 1501 82
imp 1502 82
all 1503
imp 1504 82
imp 1505 82
all 1506
imp 1507 82
imp 1508 82
all 1509
imp 1510 82
imp 1511 82
all 1512
imp 1513 82
imp 1514 960
imp 1515 82
imp 1516 82
imp 753 1517
imp 1518 82
imp 1519 82
all 1520
imp 1521 82
imp 1522 82
all 1523
imp 1524 82
imp 1148 1525
all 1526
imp 1527 82
imp 605 1528
imp 1529 82
imp 1530 82
imp 319 1531
imp 1532 82
imp 1533 82
all 1534
imp 1535 82
imp 1536 82
all 1537
imp 1538 82
* 105 275
* 17 1540
= 8 1541
imp 1542 82
all 1543
imp 1544 82
imp 1539 1545
imp 1428 1546
all 1547
all 1548
imp 1424 1549
imp 1412 1550
imp 1407 1551
all 1552
all 1553
all 1554
all 1555
all 1556
all 1557
all 1558
all 1559
all 1560
all 1561
all 1562
imp 1563 1552
all 1564
all 1565
all 1566
all 1567
all 1568
all 1569
all 1570
all 1571
all 1572
all 1573
all 1574
* 206 105
s 1576
= 207 1577
imp 1578 82
all 1579
imp 1580 82
* 1 1577
+ 1582 0
= 120 1583
imp 1584 82
all 1585
imp 1586 82
imp 1587 82
imp 1581 1588
imp 1589 82
* 321 105
s 1591
= 162 1592
imp 1593 82
all 1594
imp 1595 82
* 1 1592
+ 1597 17
= 120 1598
imp 1599 82
all 1600
imp 1601 82
imp 1602 82
imp 1596 1603
imp 1604 82
= 162 345
imp 1606 82
all 1607
imp 1608 82
+ 350 17
= 249 1610
imp 1611 82
all 1612
imp 1613 82
imp 1614 82
imp 1609 1615
imp 1616 82
* 375 229
s 1618
= 7 1619
imp 1620 82
all 1621
imp 1622 82
* 1 1619
+ 1624 5
= 249 1625
imp 1626 82
all 1627
imp 1628 82
imp 1629 82
imp 1623 1630
imp 1631 82
imp 1632 401
imp 1617 1633
imp 1324 1634
imp 341 1635
all 1636
all 1637
all 1638
all 1639
imp 1640 82
imp 1605 1641
imp 1642 82
imp 1643 82
imp 1590 1644
imp 1645 82
= 162 337
imp 1647 82
all 1648
imp 1649 82
* 5 391
s 1651
+ 1652 1
= 1653 255
imp 1654 82
all 1655
imp 1656 82
+ 260 1651
= 120 1658
imp 1659 82
all 1660
imp 1661 82
imp 1662 82
imp 1657 1663
imp 1664 82
imp 248 1665
imp 1650 1666
all 1667
all 1668
imp 840 82
imp 1669 1670
imp 1671 82
imp 1672 82
imp 228 1673
imp 1674 82
imp 1675 82
all 1676
imp 1677 82
imp 1678 82
all 1679
imp 1680 82
imp 1681 197
imp 1646 1682
all 1683
all 1684
all 1685
all 1686
all 1687
all 1688
all 1689
all 1690
imp 1691 1690
all 1692
= 343 473
imp 1694 82
all 1695
imp 1696 82
* 120 473
+ 1698 105
s 1699
* 1700 883
s 1701
= 162 1702
imp 1703 82
all 1704
imp 1705 82
* 1 1702
+ 1707 17
= 890 1708
imp 1709 82
all 1710
imp 1711 82
imp 1712 82
imp 1706 1713
imp 1714 82
* 1700 391
s 1716
= 7 1717
imp 1718 82
all 1719
imp 1720 82
* 1 1717
+ 1722 5
= 900 1723
imp 1724 82
all 1725
imp 1726 82
imp 1727 82
imp 1721 1728
imp 1729 82
= 19 484
imp 1731 82
all 1732
imp 1733 82
imp 1734 1397
imp 1735 82
imp 1730 1736
imp 1715 1737
imp 1697 1738
imp 341 1739
all 1740
all 1741
all 1742
all 1743
= 162 473
imp 1745 82
all 1746
imp 1747 82
s 249
* 5 1749
s 1750
+ 1751 1
= 1752 255
imp 1753 82
all 1754
imp 1755 82
+ 260 1750
= 120 1757
imp 1758 82
all 1759
imp 1760 82
imp 1761 82
imp 1756 1762
imp 1763 82
imp 248 1764
imp 1748 1765
all 1766
all 1767
* 1749 5
s 1769
= 320 1770
imp 1771 82
all 1772
imp 1773 82
* 1 1770
+ 1775 275
= 17 1776
imp 1777 82
all 1778
imp 1779 82
imp 1780 82
imp 1774 1781
imp 1782 82
imp 1783 82
imp 1768 1784
imp 1785 82
imp 1786 82
imp 228 1787
imp 1788 82
imp 1789 82
all 1790
imp 1791 82
imp 1792 82
all 1793
imp 1794 82
* 473 484
* 1796 249
s 1797
* 5 1798
s 1799
+ 1800 1
= 1801 255
imp 1802 82
all 1803
imp 1804 82
+ 260 1799
= 120 1806
imp 1807 82
all 1808
imp 1809 82
imp 1810 82
imp 1805 1811
imp 1812 82
imp 248 1813
imp 1650 1814
all 1815
all 1816
= 274 827
imp 1818 82
all 1819
imp 1820 82
+ 832 120
= 17 1822
imp 1823 82
all 1824
imp 1825 82
imp 1826 82
imp 1821 1827
imp 1828 82
imp 1829 82
imp 1817 1830
imp 1831 82
imp 1832 82
imp 228 1833
imp 1834 82
imp 1835 82
all 1836
imp 1837 82
imp 1838 82
all 1839
imp 1840 82
= 7 105
imp 1842 82
all 1843
imp 1844 82
* 206 275
s 1846
= 207 1847
imp 1848 82
all 1849
imp 1850 82
* 1 1847
+ 1852 0
= 365 1853
imp 1854 82
all 1855
imp 1856 82
imp 1857 82
imp 1851 1858
imp 1859 82
s 473
+ 1861 1
s 890
* 1863 275
s 1864
= 1862 1865
imp 1866 82
all 1867
imp 1868 82
* 1 1865
+ 1870 473
= 365 1871
imp 1872 82
all 1873
imp 1874 82
imp 1875 82
imp 1869 1876
imp 1877 82
= 274 849
imp 1879 82
all 1880
imp 1881 82
* 273 337
s 1883
= 343 1884
imp 1885 82
all 1886
imp 1887 82
* 1 1884
+ 1889 105
= 391 1890
imp 1891 82
all 1892
imp 1893 82
imp 1894 82
imp 1888 1895
imp 1896 82
= 162 1311
imp 1898 82
all 1899
imp 1900 82
+ 1316 17
= 473 1902
imp 1903 82
all 1904
imp 1905 82
imp 1906 82
imp 1901 1907
imp 1908 82
* 375 484
s 1910
= 7 1911
imp 1912 82
all 1913
imp 1914 82
* 1 1911
+ 1916 5
= 473 1917
imp 1918 82
all 1919
imp 1920 82
imp 1921 82
imp 1915 1922
imp 1923 82
s 866
= 343 1925
imp 1926 82
all 1927
imp 1928 82
s 845
* 1930 5
+ 1931 17
= 1 1932
imp 1933 82
imp 1929 1934
imp 1935 82
imp 1924 1936
imp 1909 1937
imp 1897 1938
imp 1882 1939
all 1940
all 1941
all 1942
all 1943
imp 1944 82
imp 1878 1945
imp 1946 82
imp 1947 82
imp 1860 1948
imp 1949 82
= 162 873
imp 1951 82
all 1952
imp 1953 82
* 161 275
s 1955
= 7 1956
imp 1957 82
all 1958
imp 1959 82
* 1 1956
+ 1961 5
= 365 1962
imp 1963 82
all 1964
imp 1965 82
imp 1966 82
imp 1960 1967
imp 1968 82
s 849
* 1970 5
s 1971
= 343 1972
imp 1973 82
all 1974
imp 1975 82
* 1 1972
+ 1977 105
= 17 1978
imp 1979 82
all 1980
imp 1981 82
imp 1982 82
imp 1976 1983
imp 1984 82
= 7 856
imp 1986 82
all 1987
imp 1988 82
v n26
* 337 1990
+ 1991 229
s 1992
v n30
* 1993 1994
s 1995
= 274 1996
imp 1997 82
all 1998
imp 1999 82
v n31
* 1 1996
+ 2002 120
= 2001 2003
imp 2004 82
all 2005
imp 2006 82
imp 2007 82
imp 2000 2008
imp 2009 82
v n28
* 1993 2011
s 2012
= 343 2013
imp 2014 82
all 2015
imp 2016 82
v n29
* 1 2013
+ 2019 105
= 2018 2020
imp 2021 82
all 2022
imp 2023 82
imp 2024 82
imp 2017 2025
imp 2026 82
* 321 873
s 2028
= 162 2029
imp 2030 82
all 2031
imp 2032 82
* 1 2029
+ 2034 17
= 849 2035
imp 2036 82
all 2037
imp 2038 82
imp 2039 82
imp 2033 2040
imp 2041 82
v n24
= 25 2043
imp 2044 82
all 2045
imp 2046 82
v n23
= 8 2048
imp 2047 2049
+ 2043 1
= 2051 17
imp 2052 82
all 2053
imp 2054 82
imp 2055 176
imp 2056 82
imp 2050 2057
imp 2058 82
imp 2059 918
imp 2060 82
imp 2061 82
imp 2042 2062
imp 2063 82
imp 2064 82
imp 2027 2065
imp 2066 82
imp 2067 82
imp 2010 2068
imp 2069 82
imp 2070 82
all 2071
imp 2072 82
imp 2073 82
all 2074
imp 2075 82
imp 2076 82
all 2077
imp 2078 82
imp 2079 82
all 2080
imp 2081 82
imp 2082 960
imp 2083 82
imp 2084 82
imp 753 2085
imp 2086 82
imp 2087 82
all 2088
imp 2089 82
imp 2090 82
all 2091
imp 2092 82
imp 1989 2093
all 2094
imp 2095 82
imp 1985 2096
imp 2097 82
imp 2098 82
imp 319 2099
imp 2100 82
imp 2101 82
all 2102
imp 2103 82
imp 2104 82
all 2105
imp 2106 82
imp 1969 2107
imp 1954 2108
all 2109
all 2110
+ 825 1
s 1931
= 2112 2113
imp 2114 82
all 2115
imp 2116 82
* 1 2113
+ 2118 484
= 17 2119
imp 2120 82
all 2121
imp 2122 82
imp 2123 82
imp 2117 2124
imp 2125 82
= 274 856
imp 2127 82
all 2128
imp 2129 82
* 849 873
* 2131 866
s 2132
= 343 2133
imp 2134 82
all 2135
imp 2136 82
* 873 866
* 2138 845
s 2139
* 2140 5
+ 2141 17
= 1 2142
imp 2143 82
imp 2137 2144
imp 2145 82
imp 390 2146
imp 374 2147
imp 358 2148
imp 2130 2149
all 2150
all 2151
all 2152
all 2153
imp 2154 82
imp 2126 2155
imp 2156 82
imp 2157 82
imp 319 2158
imp 2159 82
imp 2160 82
imp 2111 2161
imp 2162 82
imp 2163 82
imp 1950 2164
imp 2165 82
imp 2166 82
all 2167
imp 2168 82
imp 2169 82
all 2170
imp 2171 82
imp 2172 82
all 2173
imp 2174 82
imp 2175 82
all 2176
imp 2177 82
imp 2178 82
all 2179
imp 2180 82
imp 2181 82
all 2182
imp 2183 82
imp 2184 82
all 2185
imp 2186 82
imp 2187 82
all 2188
imp 2189 82
imp 2190 82
imp 1845 2191
imp 2192 82
imp 2193 82
all 2194
imp 2195 82
imp 1845 2196
imp 1841 2197
imp 1795 2198
imp 1744 2199
imp 1691 2200
imp 1563 2201
imp 1350 2202
imp 1272 2203
imp 641 2204
imp 582 2205
imp 434 2206
all 2207
all 2208
all 2209
all 2210
all 2211
all 2212
all 2213
all 2214
all 2215
all 2216
all 2217
= 274 391
imp 2219 82
all 2220
imp 2221 82
* 1361 890
s 2223
= 162 2224
imp 2225 82
all 2226
imp 2227 82
* 1 2224
+ 2229 17
= 845 2230
imp 2231 82
all 2232
imp 2233 82
imp 2234 82
imp 2228 2235
imp 2236 82
* 1361 900
s 2238
= 7 2239
imp 2240 82
all 2241
imp 2242 82
* 1 2239
+ 2244 5
= 883 2245
imp 2246 82
all 2247
imp 2248 82
imp 2249 82
imp 2243 2250
imp 2251 82
= 19 473
imp 2253 82
all 2254
imp 2255 82
imp 2256 1397
imp 2257 82
imp 2252 2258
imp 2237 2259
imp 527 2260
imp 2222 2261
all 2262
all 2263
all 2264
all 2265
* 5 825
s 2267
+ 2268 1
= 2269 255
imp 2270 82
all 2271
imp 2272 82
+ 260 2267
= 120 2274
imp 2275 82
all 2276
imp 2277 82
imp 2278 82
imp 2273 2279
imp 2280 82
imp 248 2281
imp 1650 2282
all 2283
all 2284
= 1408 827
imp 2286 82
all 2287
imp 2288 82
+ 832 365
= 17 2290
imp 2291 82
all 2292
imp 2293 82
imp 2294 82
imp 2289 2295
imp 2296 82
imp 2297 82
imp 2285 2298
imp 2299 82
imp 2300 82
imp 228 2301
imp 2302 82
imp 2303 82
all 2304
imp 2305 82
imp 2306 82
all 2307
imp 2308 82
= 162 391
imp 2310 82
all 2311
imp 2312 82
* 337 473
* 2314 484
s 2315
* 5 2316
s 2317
+ 2318 1
= 2319 255
imp 2320 82
all 2321
imp 2322 82
+ 260 2317
= 120 2324
imp 2325 82
all 2326
imp 2327 82
imp 2328 82
imp 2323 2329
imp 2330 82
imp 248 2331
imp 2313 2332
all 2333
all 2334
* 1861 5
s 2336
= 320 2337
imp 2338 82
all 2339
imp 2340 82
* 1 2337
+ 2342 275
= 17 2343
imp 2344 82
all 2345
imp 2346 82
imp 2347 82
imp 2341 2348
imp 2349 82
imp 2350 82
imp 2335 2351
imp 2352 82
imp 2353 82
imp 228 2354
imp 2355 82
imp 2356 82
all 2357
imp 2358 82
imp 2359 82
all 2360
imp 2361 82
= 7 120
imp 2363 82
all 2364
imp 2365 82
* 1930 275
s 2367
= 1862 2368
imp 2369 82
all 2370
imp 2371 82
* 1 2368
+ 2373 473
= 365 2374
imp 2375 82
all 2376
imp 2377 82
imp 2378 82
imp 2372 2379
imp 2380 82
s 873
= 343 2382
imp 2383 82
all 2384
imp 2385 82
* 1925 5
+ 2387 17
= 1 2388
imp 2389 82
imp 2386 2390
imp 2391 82
imp 1924 2392
imp 1909 2393
imp 1897 2394
imp 2130 2395
all 2396
all 2397
all 2398
all 2399
imp 2400 82
imp 2381 2401
imp 2402 82
imp 2403 82
imp 1860 2404
imp 2405 82
= 162 849
imp 2407 82
all 2408
imp 2409 82
s 856
* 2411 5
s 2412
= 343 2413
imp 2414 82
all 2415
imp 2416 82
* 1 2413
+ 2418 105
= 17 2419
imp 2420 82
all 2421
imp 2422 82
imp 2423 82
imp 2417 2424
imp 2425 82
= 7 1014
imp 2427 82
all 2428
imp 2429 82
v n27
* 337 2431
+ 2432 229
s 2433
* 2434 2001
s 2435
= 274 2436
imp 2437 82
all 2438
imp 2439 82
v n32
* 1 2436
+ 2442 120
= 2441 2443
imp 2444 82
all 2445
imp 2446 82
imp 2447 82
imp 2440 2448
imp 2449 82
* 2434 2018
s 2451
= 343 2452
imp 2453 82
all 2454
imp 2455 82
* 1 2452
+ 2457 105
= 1994 2458
imp 2459 82
all 2460
imp 2461 82
imp 2462 82
imp 2456 2463
imp 2464 82
v n25
= 25 2466
imp 2467 82
all 2468
imp 2469 82
= 8 2043
imp 2470 2471
+ 2466 1
= 2473 17
imp 2474 82
all 2475
imp 2476 82
imp 2477 176
imp 2478 82
imp 2472 2479
imp 2480 82
imp 2481 918
imp 2482 82
imp 2483 82
imp 2042 2484
imp 2485 82
imp 2486 82
imp 2465 2487
imp 2488 82
imp 2489 82
imp 2450 2490
imp 2491 82
imp 2492 82
all 2493
imp 2494 82
imp 2495 82
all 2496
imp 2497 82
imp 2498 82
all 2499
imp 2500 82
imp 2501 82
all 2502
imp 2503 82
imp 2504 960
imp 2505 82
imp 2506 82
imp 753 2507
imp 2508 82
imp 2509 82
all 2510
imp 2511 82
imp 2512 82
all 2513
imp 2514 82
imp 2430 2515
all 2516
imp 2517 82
imp 2426 2518
imp 2519 82
imp 2520 82
imp 319 2521
imp 2522 82
imp 2523 82
all 2524
imp 2525 82
imp 2526 82
all 2527
imp 2528 82
imp 1969 2529
imp 2410 2530
all 2531
all 2532
s 2387
= 2112 2534
imp 2535 82
all 2536
imp 2537 82
* 1 2534
+ 2539 484
= 17 2540
imp 2541 82
all 2542
imp 2543 82
imp 2544 82
imp 2538 2545
imp 2546 82
= 274 1014
imp 2548 82
all 2549
imp 2550 82
* 856 849
* 2552 873
s 2553
= 343 2554
imp 2555 82
all 2556
imp 2557 82
* 2133 5
+ 2559 17
= 1 2560
imp 2561 82
imp 2558 2562
imp 2563 82
imp 390 2564
imp 374 2565
imp 358 2566
imp 2551 2567
all 2568
all 2569
all 2570
all 2571
imp 2572 82
imp 2547 2573
imp 2574 82
imp 2575 82
imp 319 2576
imp 2577 82
imp 2578 82
imp 2533 2579
imp 2580 82
imp 2581 82
imp 2406 2582
imp 2583 82
imp 2584 82
all 2585
imp 2586 82
imp 2587 82
all 2588
imp 2589 82
imp 2590 82
all 2591
imp 2592 82
imp 2593 82
all 2594
imp 2595 82
imp 2596 82
all 2597
imp 2598 82
imp 2599 82
all 2600
imp 2601 82
imp 2602 82
all 2603
imp 2604 82
imp 2605 82
all 2606
imp 2607 82
imp 2608 82
imp 2366 2609
imp 2610 82
imp 2611 82
all 2612
imp 2613 82
imp 2366 2614
imp 2362 2615
imp 2309 2616
imp 2266 2617
imp 1691 2618
imp 1563 2619
imp 1350 2620
imp 1272 2621
imp 641 2622
imp 582 2623
imp 434 2624
= 274 900
imp 2626 82
all 2627
imp 2628 82
* 120 391
+ 2630 105
s 2631
* 2632 845
s 2633
= 162 2634
imp 2635 82
all 2636
imp 2637 82
* 1 2634
+ 2639 17
= 866 2640
imp 2641 82
all 2642
imp 2643 82
imp 2644 82
imp 2638 2645
imp 2646 82
* 2632 883
s 2648
= 7 2649
imp 2650 82
all 2651
imp 2652 82
* 1 2649
+ 2654 5
= 890 2655
imp 2656 82
all 2657
imp 2658 82
imp 2659 82
imp 2653 2660
imp 2661 82
= 19 337
imp 2663 82
all 2664
imp 2665 82
imp 2666 1397
imp 2667 82
imp 2662 2668
imp 2647 2669
imp 395 2670
imp 2629 2671
all 2672
all 2673
all 2674
all 2675
* 5 1861
s 2677
+ 2678 1
= 2679 255
imp 2680 82
all 2681
imp 2682 82
+ 260 2677
= 120 2684
imp 2685 82
all 2686
imp 2687 82
imp 2688 82
imp 2683 2689
imp 2690 82
imp 248 2691
imp 2313 2692
all 2693
all 2694
+ 321 1
= 2696 2337
imp 2697 82
all 2698
imp 2699 82
+ 2342 229
= 17 2701
imp 2702 82
all 2703
imp 2704 82
imp 2705 82
imp 2700 2706
imp 2707 82
imp 2708 82
imp 2695 2709
imp 2710 82
imp 2711 82
imp 228 2712
imp 2713 82
imp 2714 82
all 2715
imp 2716 82
imp 2717 82
all 2718
imp 2719 82
= 162 900
imp 2721 82
all 2722
imp 2723 82
* 391 337
* 2725 473
s 2726
* 5 2727
s 2728
+ 2729 1
= 2730 255
imp 2731 82
all 2732
imp 2733 82
+ 260 2728
= 120 2735
imp 2736 82
all 2737
imp 2738 82
imp 2739 82
imp 2734 2740
imp 2741 82
imp 248 2742
imp 2724 2743
all 2744
all 2745
= 274 993
imp 2747 82
all 2748
imp 2749 82
+ 998 120
= 17 2751
imp 2752 82
all 2753
imp 2754 82
imp 2755 82
imp 2750 2756
imp 2757 82
imp 2758 82
imp 2746 2759
imp 2760 82
imp 2761 82
imp 228 2762
imp 2763 82
imp 2764 82
all 2765
imp 2766 82
imp 2767 82
all 2768
imp 2769 82
* 1925 275
s 2771
= 1862 2772
imp 2773 82
all 2774
imp 2775 82
* 1 2772
+ 2777 473
= 365 2778
imp 2779 82
all 2780
imp 2781 82
imp 2782 82
imp 2776 2783
imp 2784 82
= 343 1970
imp 2786 82
all 2787
imp 2788 82
* 2382 5
+ 2790 17
= 1 2791
imp 2792 82
imp 2789 2793
imp 2794 82
imp 1924 2795
imp 1909 2796
imp 1897 2797
imp 2551 2798
all 2799
all 2800
all 2801
all 2802
imp 2803 82
imp 2785 2804
imp 2805 82
imp 2806 82
imp 1860 2807
imp 2808 82
= 162 856
imp 2810 82
all 2811
imp 2812 82
s 1014
* 2814 5
s 2815
= 343 2816
imp 2817 82
all 2818
imp 2819 82
* 1 2816
+ 2821 105
= 17 2822
imp 2823 82
all 2824
imp 2825 82
imp 2826 82
imp 2820 2827
imp 2828 82
= 7 1021
imp 2830 82
all 2831
imp 2832 82
* 337 2011
+ 2834 229
s 2835
* 2836 2441
s 2837
= 274 2838
imp 2839 82
all 2840
imp 2841 82
v n33
* 1 2838
+ 2844 120
= 2843 2845
imp 2846 82
all 2847
imp 2848 82
imp 2849 82
imp 2842 2850
imp 2851 82
* 2836 1994
s 2853
= 343 2854
imp 2855 82
all 2856
imp 2857 82
* 1 2854
+ 2859 105
= 2001 2860
imp 2861 82
all 2862
imp 2863 82
imp 2864 82
imp 2858 2865
imp 2866 82
= 25 1990
imp 2868 82
all 2869
imp 2870 82
= 8 2466
imp 2871 2872
+ 1990 1
= 2874 17
imp 2875 82
all 2876
imp 2877 82
imp 2878 176
imp 2879 82
imp 2873 2880
imp 2881 82
imp 2882 918
imp 2883 82
imp 2884 82
imp 2042 2885
imp 2886 82
imp 2887 82
imp 2867 2888
imp 2889 82
imp 2890 82
imp 2852 2891
imp 2892 82
imp 2893 82
all 2894
imp 2895 82
imp 2896 82
all 2897
imp 2898 82
imp 2899 82
all 2900
imp 2901 82
imp 2902 82
all 2903
imp 2904 82
imp 2905 960
imp 2906 82
imp 2907 82
imp 753 2908
imp 2909 82
imp 2910 82
all 2911
imp 2912 82
imp 2913 82
all 2914
imp 2915 82
imp 2833 2916
all 2917
imp 2918 82
imp 2829 2919
imp 2920 82
imp 2921 82
imp 319 2922
imp 2923 82
imp 2924 82
all 2925
imp 2926 82
imp 2927 82
all 2928
imp 2929 82
imp 1969 2930
imp 2813 2931
all 2932
all 2933
s 2790
= 2112 2935
imp 2936 82
all 2937
imp 2938 82
* 1 2935
+ 2940 484
= 17 2941
imp 2942 82
all 2943
imp 2944 82
imp 2945 82
imp 2939 2946
imp 2947 82
= 274 1021
imp 2949 82
all 2950
imp 2951 82
* 1014 856
* 2953 849
s 2954
= 343 2955
imp 2956 82
all 2957
imp 2958 82
* 2554 5
+ 2960 17
= 1 2961
imp 2962 82
imp 2959 2963
imp 2964 82
imp 390 2965
imp 374 2966
imp 358 2967
imp 2952 2968
all 2969
all 2970
all 2971
all 2972
imp 2973 82
imp 2948 2974
imp 2975 82
imp 2976 82
imp 319 2977
imp 2978 82
imp 2979 82
imp 2934 2980
imp 2981 82
imp 2982 82
imp 2809 2983
imp 2984 82
imp 2985 82
all 2986
imp 2987 82
imp 2988 82
all 2989
imp 2990 82
imp 2991 82
all 2992
imp 2993 82
imp 2994 82
all 2995
imp 2996 82
imp 2997 82
all 2998
imp 2999 82
imp 3000 82
all 3001
imp 3002 82
imp 3003 82
all 3004
imp 3005 82
imp 3006 82
all 3007
imp 3008 82
imp 3009 82
imp 1845 3010
imp 3011 82
imp 3012 82
all 3013
imp 3014 82
imp 1148 3015
imp 2770 3016
imp 2720 3017
imp 2676 3018
imp 1691 3019
imp 1563 3020
imp 1350 3021
imp 1272 3022
imp 641 3023
imp 582 3024
imp 434 3025
all 3026
= 274 883
imp 3028 82
all 3029
imp 3030 82
= 343 900
imp 3032 82
all 3033
imp 3034 82
* 120 900
+ 3036 105
s 3037
* 3038 866
s 3039
= 162 3040
imp 3041 82
all 3042
imp 3043 82
* 1 3040
+ 3045 17
= 873 3046
imp 3047 82
all 3048
imp 3049 82
imp 3050 82
imp 3044 3051
imp 3052 82
* 3038 890
s 3054
= 7 3055
imp 3056 82
all 3057
imp 3058 82
* 1 3055
+ 3060 5
= 845 3061
imp 3062 82
all 3063
imp 3064 82
imp 3065 82
imp 3059 3066
imp 3067 82
= 19 391
imp 3069 82
all 3070
imp 3071 82
imp 3072 1397
imp 3073 82
imp 3068 3074
imp 3053 3075
imp 3035 3076
imp 3031 3077
all 3078
all 3079
all 3080
all 3081
* 5 991
s 3083
+ 3084 1
= 3085 255
imp 3086 82
all 3087
imp 3088 82
+ 260 3083
= 120 3090
imp 3091 82
all 3092
imp 3093 82
imp 3094 82
imp 3089 3095
imp 3096 82
imp 248 3097
imp 2724 3098
all 3099
all 3100
= 320 993
imp 3102 82
all 3103
imp 3104 82
+ 998 275
= 17 3106
imp 3107 82
all 3108
imp 3109 82
imp 3110 82
imp 3105 3111
imp 3112 82
imp 3113 82
imp 3101 3114
imp 3115 82
imp 3116 82
imp 228 3117
imp 3118 82
imp 3119 82
all 3120
imp 3121 82
imp 3122 82
all 3123
imp 3124 82
= 162 883
imp 3126 82
all 3127
imp 3128 82
* 900 391
* 3130 337
s 3131
* 5 3132
s 3133
+ 3134 1
= 3135 255
imp 3136 82
all 3137
imp 3138 82
+ 260 3133
= 120 3140
imp 3141 82
all 3142
imp 3143 82
imp 3144 82
imp 3139 3145
imp 3146 82
imp 248 3147
imp 3129 3148
all 3149
all 3150
s 391
* 3152 5
s 3153
= 274 3154
imp 3155 82
all 3156
imp 3157 82
* 1 3154
+ 3159 120
= 17 3160
imp 3161 82
all 3162
imp 3163 82
imp 3164 82
imp 3158 3165
imp 3166 82
imp 3167 82
imp 3151 3168
imp 3169 82
imp 3170 82
imp 228 3171
imp 3172 82
imp 3173 82
all 3174
imp 3175 82
imp 3176 82
all 3177
imp 3178 82
* 2382 275
s 3180
= 1862 3181
imp 3182 82
all 3183
imp 3184 82
* 1 3181
+ 3186 473
= 365 3187
imp 3188 82
all 3189
imp 3190 82
imp 3191 82
imp 3185 3192
imp 3193 82
= 343 2411
imp 3195 82
all 3196
imp 3197 82
+ 1971 17
= 1 3199
imp 3200 82
imp 3198 3201
imp 3202 82
imp 1924 3203
imp 1909 3204
imp 1897 3205
imp 2952 3206
all 3207
all 3208
all 3209
all 3210
imp 3211 82
imp 3194 3212
imp 3213 82
imp 3214 82
imp 1860 3215
imp 3216 82
= 162 1014
imp 3218 82
all 3219
imp 3220 82
s 1021
* 3222 5
s 3223
= 343 3224
imp 3225 82
all 3226
imp 3227 82
* 1 3224
+ 3229 105
= 17 3230
imp 3231 82
all 3232
imp 3233 82
imp 3234 82
imp 3228 3235
imp 3236 82
= 7 2048
imp 3238 82
all 3239
imp 3240 82
* 337 2018
+ 3242 229
s 3243
* 3244 2843
s 3245
= 274 3246
imp 3247 82
all 3248
imp 3249 82
v n34
* 1 3246
+ 3252 120
= 3251 3253
imp 3254 82
all 3255
imp 3256 82
imp 3257 82
imp 3250 3258
imp 3259 82
* 3244 2001
s 3261
= 343 3262
imp 3263 82
all 3264
imp 3265 82
* 1 3262
+ 3267 105
= 2441 3268
imp 3269 82
all 3270
imp 3271 82
imp 3272 82
imp 3266 3273
imp 3274 82
= 25 2431
imp 3276 82
all 3277
imp 3278 82
= 8 1990
imp 3279 3280
+ 2431 1
= 3282 17
imp 3283 82
all 3284
imp 3285 82
imp 3286 176
imp 3287 82
imp 3281 3288
imp 3289 82
imp 3290 918
imp 3291 82
imp 3292 82
imp 2042 3293
imp 3294 82
imp 3295 82
imp 3275 3296
imp 3297 82
imp 3298 82
imp 3260 3299
imp 3300 82
imp 3301 82
all 3302
imp 3303 82
imp 3304 82
all 3305
imp 3306 82
imp 3307 82
all 3308
imp 3309 82
imp 3310 82
all 3311
imp 3312 82
imp 3313 960
imp 3314 82
imp 3315 82
imp 753 3316
imp 3317 82
imp 3318 82
all 3319
imp 3320 82
imp 3321 82
all 3322
imp 3323 82
imp 3241 3324
all 3325
imp 3326 82
imp 3237 3327
imp 3328 82
imp 3329 82
imp 319 3330
imp 3331 82
imp 3332 82
all 3333
imp 3334 82
imp 3335 82
all 3336
imp 3337 82
imp 1969 3338
imp 3221 3339
all 3340
all 3341
= 2112 1972
imp 3343 82
all 3344
imp 3345 82
+ 1977 484
= 17 3347
imp 3348 82
all 3349
imp 3350 82
imp 3351 82
imp 3346 3352
imp 3353 82
= 274 2048
imp 3355 82
all 3356
imp 3357 82
* 1021 1014
* 3359 856
s 3360
= 343 3361
imp 3362 82
all 3363
imp 3364 82
* 2955 5
+ 3366 17
= 1 3367
imp 3368 82
imp 3365 3369
imp 3370 82
imp 390 3371
imp 374 3372
imp 358 3373
imp 3358 3374
all 3375
all 3376
all 3377
all 3378
imp 3379 82
imp 3354 3380
imp 3381 82
imp 3382 82
imp 319 3383
imp 3384 82
imp 3385 82
imp 3342 3386
imp 3387 82
imp 3388 82
imp 3217 3389
imp 3390 82
imp 3391 82
all 3392
imp 3393 82
imp 3394 82
all 3395
imp 3396 82
imp 3397 82
all 3398
imp 3399 82
imp 3400 82
all 3401
imp 3402 82
imp 3403 82
all 3404
imp 3405 82
imp 3406 82
all 3407
imp 3408 82
imp 3409 82
all 3410
imp 3411 82
imp 3412 82
all 3413
imp 3414 82
imp 3415 82
imp 1845 3416
imp 3417 82
imp 3418 82
all 3419
imp 3420 82
imp 1845 3421
imp 3179 3422
imp 3125 3423
imp 3082 3424
imp 1691 3425
imp 1563 3426
imp 1350 3427
imp 1272 3428
imp 641 3429
imp 582 3430
imp 434 3431
all 3432
all 3433
= 274 890
imp 3435 82
all 3436
imp 3437 82
= 343 883
imp 3439 82
all 3440
imp 3441 82
* 120 883
+ 3443 105
s 3444
* 3445 873
s 3446
= 162 3447
imp 3448 82
all 3449
imp 3450 82
* 1 3447
+ 3452 17
= 849 3453
imp 3454 82
all 3455
imp 3456 82
imp 3457 82
imp 3451 3458
imp 3459 82
* 3445 845
s 3461
= 7 3462
imp 3463 82
all 3464
imp 3465 82
* 1 3462
+ 3467 5
= 866 3468
imp 3469 82
all 3470
imp 3471 82
imp 3472 82
imp 3466 3473
imp 3474 82
= 19 900
imp 3476 82
all 3477
imp 3478 82
imp 3479 1397
imp 3480 82
imp 3475 3481
imp 3460 3482
imp 3442 3483
imp 3438 3484
all 3485
all 3486
all 3487
all 3488
imp 3129 1765
all 3490
all 3491
= 320 3154
imp 3493 82
all 3494
imp 3495 82
+ 3159 275
= 17 3497
imp 3498 82
all 3499
imp 3500 82
imp 3501 82
imp 3496 3502
imp 3503 82
imp 3504 82
imp 3492 3505
imp 3506 82
imp 3507 82
imp 228 3508
imp 3509 82
imp 3510 82
all 3511
imp 3512 82
imp 3513 82
all 3514
imp 3515 82
= 162 890
imp 3517 82
all 3518
imp 3519 82
* 883 900
* 3521 249
s 3522
* 5 3523
s 3524
+ 3525 1
= 3526 255
imp 3527 82
all 3528
imp 3529 82
+ 260 3524
= 120 3531
imp 3532 82
all 3533
imp 3534 82
imp 3535 82
imp 3530 3536
imp 3537 82
imp 248 3538
imp 3520 3539
all 3540
all 3541
s 900
* 3543 5
s 3544
= 274 3545
imp 3546 82
all 3547
imp 3548 82
* 1 3545
+ 3550 120
= 17 3551
imp 3552 82
all 3553
imp 3554 82
imp 3555 82
imp 3549 3556
imp 3557 82
imp 3558 82
imp 3542 3559
imp 3560 82
imp 3561 82
imp 228 3562
imp 3563 82
imp 3564 82
all 3565
imp 3566 82
imp 3567 82
all 3568
imp 3569 82
* 1970 275
s 3571
= 1862 3572
imp 3573 82
all 3574
imp 3575 82
* 1 3572
+ 3577 473
= 365 3578
imp 3579 82
all 3580
imp 3581 82
imp 3582 82
imp 3576 3583
imp 3584 82
imp 3358 1939
all 3586
all 3587
all 3588
all 3589
imp 3590 82
imp 3585 3591
imp 3592 82
imp 3593 82
imp 1860 3594
imp 3595 82
= 162 1021
imp 3597 82
all 3598
imp 3599 82
s 2048
* 3601 5
s 3602
= 343 3603
imp 3604 82
all 3605
imp 3606 82
* 1 3603
+ 3608 105
= 17 3609
imp 3610 82
all 3611
imp 3612 82
imp 3613 82
imp 3607 3614
imp 3615 82
= 7 2043
imp 3617 82
all 3618
imp 3619 82
* 337 1994
+ 3621 229
s 3622
* 3623 3251
s 3624
= 274 3625
imp 3626 82
all 3627
imp 3628 82
v n35
* 1 3625
+ 3631 120
= 3630 3632
imp 3633 82
all 3634
imp 3635 82
imp 3636 82
imp 3629 3637
imp 3638 82
* 3623 2441
s 3640
= 343 3641
imp 3642 82
all 3643
imp 3644 82
* 1 3641
+ 3646 105
= 2843 3647
imp 3648 82
all 3649
imp 3650 82
imp 3651 82
imp 3645 3652
imp 3653 82
imp 3654 2065
imp 3655 82
imp 3656 82
imp 3639 3657
imp 3658 82
imp 3659 82
all 3660
imp 3661 82
imp 3662 82
all 3663
imp 3664 82
imp 3665 82
all 3666
imp 3667 82
imp 3668 82
all 3669
imp 3670 82
imp 3671 960
imp 3672 82
imp 3673 82
imp 753 3674
imp 3675 82
imp 3676 82
all 3677
imp 3678 82
imp 3679 82
all 3680
imp 3681 82
imp 3620 3682
all 3683
imp 3684 82
imp 3616 3685
imp 3686 82
imp 3687 82
imp 319 3688
imp 3689 82
imp 3690 82
all 3691
imp 3692 82
imp 3693 82
all 3694
imp 3695 82
imp 1969 3696
imp 3600 3697
all 3698
all 3699
= 2112 2413
imp 3701 82
all 3702
imp 3703 82
+ 2418 484
= 17 3705
imp 3706 82
all 3707
imp 3708 82
imp 3709 82
imp 3704 3710
imp 3711 82
= 274 2043
imp 3713 82
all 3714
imp 3715 82
* 2048 1021
* 3717 866
s 3718
= 343 3719
imp 3720 82
all 3721
imp 3722 82
* 3359 845
s 3724
* 3725 5
+ 3726 17
= 1 3727
imp 3728 82
imp 3723 3729
imp 3730 82
imp 390 3731
imp 374 3732
imp 358 3733
imp 3716 3734
all 3735
all 3736
all 3737
all 3738
imp 3739 82
imp 3712 3740
imp 3741 82
imp 3742 82
imp 319 3743
imp 3744 82
imp 3745 82
imp 3700 3746
imp 3747 82
imp 3748 82
imp 3596 3749
imp 3750 82
imp 3751 82
all 3752
imp 3753 82
imp 3754 82
all 3755
imp 3756 82
imp 3757 82
all 3758
imp 3759 82
imp 3760 82
all 3761
imp 3762 82
imp 3763 82
all 3764
imp 3765 82
imp 3766 82
all 3767
imp 3768 82
imp 3769 82
all 3770
imp 3771 82
imp 3772 82
all 3773
imp 3774 82
imp 3775 82
imp 1845 3776
imp 3777 82
imp 3778 82
all 3779
imp 3780 82
imp 1845 3781
imp 3570 3782
imp 3516 3783
imp 3489 3784
imp 1691 3785
imp 1563 3786
imp 1350 3787
imp 1272 3788
imp 641 3789
imp 582 3790
imp 434 3791
all 3792
all 3793
all 3794
= 274 845
imp 3796 82
all 3797
imp 3798 82
= 343 890
imp 3800 82
all 3801
imp 3802 82
* 120 890
+ 3804 105
s 3805
* 3806 849
s 3807
= 162 3808
imp 3809 82
all 3810
imp 3811 82
* 1 3808
+ 3813 17
= 856 3814
imp 3815 82
all 3816
imp 3817 82
imp 3818 82
imp 3812 3819
imp 3820 82
* 3806 866
s 3822
= 7 3823
imp 3824 82
all 3825
imp 3826 82
* 1 3823
+ 3828 5
= 873 3829
imp 3830 82
all 3831
imp 3832 82
imp 3833 82
imp 3827 3834
imp 3835 82
imp 3836 1736
imp 3821 3837
imp 3803 3838
imp 3799 3839
all 3840
all 3841
all 3842
all 3843
imp 3520 1765
all 3845
all 3846
= 320 3545
imp 3848 82
all 3849
imp 3850 82
+ 3550 275
= 17 3852
imp 3853 82
all 3854
imp 3855 82
imp 3856 82
imp 3851 3857
imp 3858 82
imp 3859 82
imp 3847 3860
imp 3861 82
imp 3862 82
imp 228 3863
imp 3864 82
imp 3865 82
all 3866
imp 3867 82
imp 3868 82
all 3869
imp 3870 82
= 162 845
imp 3872 82
all 3873
imp 3874 82
* 890 484
* 3876 249
s 3877
* 5 3878
s 3879
+ 3880 1
= 3881 255
imp 3882 82
all 3883
imp 3884 82
+ 260 3879
= 120 3886
imp 3887 82
all 3888
imp 3889 82
imp 3890 82
imp 3885 3891
imp 3892 82
imp 248 3893
imp 3875 3894
all 3895
all 3896
s 883
* 3898 5
s 3899
= 274 3900
imp 3901 82
all 3902
imp 3903 82
* 1 3900
+ 3905 120
= 17 3906
imp 3907 82
all 3908
imp 3909 82
imp 3910 82
imp 3904 3911
imp 3912 82
imp 3913 82
imp 3897 3914
imp 3915 82
imp 3916 82
imp 228 3917
imp 3918 82
imp 3919 82
all 3920
imp 3921 82
imp 3922 82
all 3923
imp 3924 82
* 2411 275
s 3926
= 1862 3927
imp 3928 82
all 3929
imp 3930 82
* 1 3927
+ 3932 473
= 365 3933
imp 3934 82
all 3935
imp 3936 82
imp 3937 82
imp 3931 3938
imp 3939 82
imp 3716 1939
all 3941
all 3942
all 3943
all 3944
imp 3945 82
imp 3940 3946
imp 3947 82
imp 3948 82
imp 1860 3949
imp 3950 82
= 162 2048
imp 3952 82
all 3953
imp 3954 82
s 2043
* 3956 5
s 3957
= 343 3958
imp 3959 82
all 3960
imp 3961 82
* 1 3958
+ 3963 105
= 17 3964
imp 3965 82
all 3966
imp 3967 82
imp 3968 82
imp 3962 3969
imp 3970 82
= 7 2466
imp 3972 82
all 3973
imp 3974 82
* 337 2001
+ 3976 229
s 3977
* 3978 3630
s 3979
= 274 3980
imp 3981 82
all 3982
imp 3983 82
v n36
* 1 3980
+ 3986 120
= 3985 3987
imp 3988 82
all 3989
imp 3990 82
imp 3991 82
imp 3984 3992
imp 3993 82
* 3978 2843
s 3995
= 343 3996
imp 3997 82
all 3998
imp 3999 82
* 1 3996
+ 4001 105
= 3251 4002
imp 4003 82
all 4004
imp 4005 82
imp 4006 82
imp 4000 4007
imp 4008 82
imp 4009 2065
imp 4010 82
imp 4011 82
imp 3994 4012
imp 4013 82
imp 4014 82
all 4015
imp 4016 82
imp 4017 82
all 4018
imp 4019 82
imp 4020 82
all 4021
imp 4022 82
imp 4023 82
all 4024
imp 4025 82
imp 4026 960
imp 4027 82
imp 4028 82
imp 753 4029
imp 4030 82
imp 4031 82
all 4032
imp 4033 82
imp 4034 82
all 4035
imp 4036 82
imp 3975 4037
all 4038
imp 4039 82
imp 3971 4040
imp 4041 82
imp 4042 82
imp 319 4043
imp 4044 82
imp 4045 82
all 4046
imp 4047 82
imp 4048 82
all 4049
imp 4050 82
imp 1969 4051
imp 3955 4052
all 4053
all 4054
= 2112 2816
imp 4056 82
all 4057
imp 4058 82
+ 2821 484
= 17 4060
imp 4061 82
all 4062
imp 4063 82
imp 4064 82
imp 4059 4065
imp 4066 82
= 274 2466
imp 4068 82
all 4069
imp 4070 82
* 2043 873
* 4072 866
s 4073
= 343 4074
imp 4075 82
all 4076
imp 4077 82
* 2048 866
* 4079 845
s 4080
* 4081 5
+ 4082 17
= 1 4083
imp 4084 82
imp 4078 4085
imp 4086 82
imp 390 4087
imp 374 4088
imp 358 4089
imp 4071 4090
all 4091
all 4092
all 4093
all 4094
imp 4095 82
imp 4067 4096
imp 4097 82
imp 4098 82
imp 319 4099
imp 4100 82
imp 4101 82
imp 4055 4102
imp 4103 82
imp 4104 82
imp 3951 4105
imp 4106 82
imp 4107 82
all 4108
imp 4109 82
imp 4110 82
all 4111
imp 4112 82
imp 4113 82
all 4114
imp 4115 82
imp 4116 82
all 4117
imp 4118 82
imp 4119 82
all 4120
imp 4121 82
imp 4122 82
all 4123
imp 4124 82
imp 4125 82
all 4126
imp 4127 82
imp 4128 82
all 4129
imp 4130 82
imp 4131 82
imp 1845 4132
imp 4133 82
imp 4134 82
all 4135
imp 4136 82
imp 1845 4137
imp 3925 4138
imp 3871 4139
imp 3844 4140
imp 1691 4141
imp 1563 4142
imp 1350 4143
imp 1272 4144
imp 641 4145
imp 582 4146
imp 434 4147
all 4148
all 4149
all 4150
all 4151
= 274 866
imp 4153 82
all 4154
imp 4155 82
* 1700 856
s 4157
= 162 4158
imp 4159 82
all 4160
imp 4161 82
* 1 4158
+ 4163 17
= 1014 4164
imp 4165 82
all 4166
imp 4167 82
imp 4168 82
imp 4162 4169
imp 4170 82
* 1700 873
s 4172
= 7 4173
imp 4174 82
all 4175
imp 4176 82
* 1 4173
+ 4178 5
= 849 4179
imp 4180 82
all 4181
imp 4182 82
imp 4183 82
imp 4177 4184
imp 4185 82
imp 4186 1736
imp 4171 4187
imp 1697 4188
imp 4156 4189
all 4190
all 4191
all 4192
all 4193
= 162 866
imp 4195 82
all 4196
imp 4197 82
imp 4198 1814
all 4199
all 4200
* 1863 5
s 4202
= 274 4203
imp 4204 82
all 4205
imp 4206 82
* 1 4203
+ 4208 120
= 17 4209
imp 4210 82
all 4211
imp 4212 82
imp 4213 82
imp 4207 4214
imp 4215 82
imp 4216 82
imp 4201 4217
imp 4218 82
imp 4219 82
imp 228 4220
imp 4221 82
imp 4222 82
all 4223
imp 4224 82
imp 4225 82
all 4226
imp 4227 82
= 162 2043
imp 4229 82
all 4230
imp 4231 82
* 1993 3985
s 4233
= 274 4234
imp 4235 82
all 4236
imp 4237 82
v n37
* 1 4234
+ 4240 120
= 4239 4241
imp 4242 82
all 4243
imp 4244 82
imp 4245 82
imp 4238 4246
imp 4247 82
* 1993 3251
s 4249
= 343 4250
imp 4251 82
all 4252
imp 4253 82
* 1 4250
+ 4255 105
= 3630 4256
imp 4257 82
all 4258
imp 4259 82
imp 4260 82
imp 4254 4261
imp 4262 82
imp 4263 2065
imp 4264 82
imp 4265 82
imp 4248 4266
imp 4267 82
imp 4268 82
all 4269
imp 4270 82
imp 4271 82
all 4272
imp 4273 82
imp 4274 82
all 4275
imp 4276 82
imp 4277 82
all 4278
imp 4279 82
imp 4280 960
imp 4281 82
imp 4282 82
imp 753 4283
imp 4284 82
imp 4285 82
all 4286
imp 4287 82
imp 4288 82
all 4289
imp 4290 82
imp 1989 4291
all 4292
imp 4293 82
imp 1985 4294
imp 4295 82
imp 4296 82
imp 319 4297
imp 4298 82
imp 4299 82
all 4300
imp 4301 82
imp 4302 82
all 4303
imp 4304 82
imp 1969 4305
imp 4232 4306
all 4307
all 4308
= 2112 3224
imp 4310 82
all 4311
imp 4312 82
+ 3229 484
= 17 4314
imp 4315 82
all 4316
imp 4317 82
imp 4318 82
imp 4313 4319
imp 4320 82
= 274 1990
imp 4322 82
all 4323
imp 4324 82
imp 4325 2149
all 4326
all 4327
all 4328
all 4329
imp 4330 82
imp 4321 4331
imp 4332 82
imp 4333 82
imp 319 4334
imp 4335 82
imp 4336 82
imp 4309 4337
imp 4338 82
imp 4339 82
imp 1950 4340
imp 4341 82
imp 4342 82
all 4343
imp 4344 82
imp 4345 82
all 4346
imp 4347 82
imp 4348 82
all 4349
imp 4350 82
imp 4351 82
all 4352
imp 4353 82
imp 4354 82
all 4355
imp 4356 82
imp 4357 82
all 4358
imp 4359 82
imp 4360 82
all 4361
imp 4362 82
imp 4363 82
all 4364
imp 4365 82
imp 4366 82
imp 1845 4367
imp 4368 82
imp 4369 82
all 4370
imp 4371 82
imp 1845 4372
imp 4228 4373
imp 1795 4374
imp 4194 4375
imp 1691 4376
imp 1563 4377
imp 1350 4378
imp 1272 4379
imp 641 4380
imp 582 4381
imp 434 4382
all 4383
all 4384
all 4385
all 4386
all 4387
* 1700 1014
s 4389
= 162 4390
imp 4391 82
all 4392
imp 4393 82
* 1 4390
+ 4395 17
= 1021 4396
imp 4397 82
all 4398
imp 4399 82
imp 4400 82
imp 4394 4401
imp 4402 82
* 1700 849
s 4404
= 7 4405
imp 4406 82
all 4407
imp 4408 82
* 1 4405
+ 4410 5
= 856 4411
imp 4412 82
all 4413
imp 4414 82
imp 4415 82
imp 4409 4416
imp 4417 82
imp 4418 1736
imp 4403 4419
imp 1697 4420
imp 341 4421
all 4422
all 4423
all 4424
all 4425
* 1993 4239
s 4427
= 274 4428
imp 4429 82
all 4430
imp 4431 82
v n38
* 1 4428
+ 4434 120
= 4433 4435
imp 4436 82
all 4437
imp 4438 82
imp 4439 82
imp 4432 4440
imp 4441 82
* 1993 3630
s 4443
= 343 4444
imp 4445 82
all 4446
imp 4447 82
* 1 4444
+ 4449 105
= 3985 4450
imp 4451 82
all 4452
imp 4453 82
imp 4454 82
imp 4448 4455
imp 4456 82
imp 4457 2065
imp 4458 82
imp 4459 82
imp 4442 4460
imp 4461 82
imp 4462 82
all 4463
imp 4464 82
imp 4465 82
all 4466
imp 4467 82
imp 4468 82
all 4469
imp 4470 82
imp 4471 82
all 4472
imp 4473 82
imp 4474 960
imp 4475 82
imp 4476 82
imp 753 4477
imp 4478 82
imp 4479 82
all 4480
imp 4481 82
imp 4482 82
all 4483
imp 4484 82
imp 1989 4485
all 4486
imp 4487 82
imp 1985 4488
imp 4489 82
imp 4490 82
imp 319 4491
imp 4492 82
imp 4493 82
all 4494
imp 4495 82
imp 4496 82
all 4497
imp 4498 82
imp 1969 4499
imp 1954 4500
all 4501
all 4502
imp 4503 2161
imp 4504 82
imp 4505 82
imp 1950 4506
imp 4507 82
imp 4508 82
all 4509
imp 4510 82
imp 4511 82
all 4512
imp 4513 82
imp 4514 82
all 4515
imp 4516 82
imp 4517 82
all 4518
imp 4519 82
imp 4520 82
all 4521
imp 4522 82
imp 4523 82
all 4524
imp 4525 82
imp 4526 82
all 4527
imp 4528 82
imp 4529 82
all 4530
imp 4531 82
imp 4532 82
imp 1845 4533
imp 4534 82
imp 4535 82
all 4536
imp 4537 82
imp 1845 4538
imp 1841 4539
imp 1795 4540
imp 4426 4541
imp 1691 4542
imp 1563 4543
imp 1350 4544
imp 1272 4545
imp 641 4546
imp 582 4547
imp 434 4548
all 4549
all 4550
all 4551
all 4552
all 4553
all 4554
* 1700 1021
s 4556
= 162 4557
imp 4558 82
all 4559
imp 4560 82
* 1 4557
+ 4562 17
= 2048 4563
imp 4564 82
all 4565
imp 4566 82
imp 4567 82
imp 4561 4568
imp 4569 82
= 1014 1723
imp 4571 82
all 4572
imp 4573 82
imp 4574 82
imp 1721 4575
imp 4576 82
imp 4577 1736
imp 4570 4578
imp 1697 4579
imp 341 4580
all 4581
all 4582
all 4583
all 4584
* 1993 4433
s 4586
= 274 4587
imp 4588 82
all 4589
imp 4590 82
v n39
* 1 4587
+ 4593 120
= 4592 4594
imp 4595 82
all 4596
imp 4597 82
imp 4598 82
imp 4591 4599
imp 4600 82
= 4239 2020
imp 4602 82
all 4603
imp 4604 82
imp 4605 82
imp 2017 4606
imp 4607 82
imp 4608 2065
imp 4609 82
imp 4610 82
imp 4601 4611
imp 4612 82
imp 4613 82
all 4614
imp 4615 82
imp 4616 82
all 4617
imp 4618 82
imp 4619 82
all 4620
imp 4621 82
imp 4622 82
all 4623
imp 4624 82
imp 4625 960
imp 4626 82
imp 4627 82
imp 753 4628
imp 4629 82
imp 4630 82
all 4631
imp 4632 82
imp 4633 82
all 4634
imp 4635 82
imp 1989 4636
all 4637
imp 4638 82
imp 1985 4639
imp 4640 82
imp 4641 82
imp 319 4642
imp 4643 82
imp 4644 82
all 4645
imp 4646 82
imp 4647 82
all 4648
imp 4649 82
imp 1969 4650
imp 1954 4651
all 4652
all 4653
imp 4654 2161
imp 4655 82
imp 4656 82
imp 1950 4657
imp 4658 82
imp 4659 82
all 4660
imp 4661 82
imp 4662 82
all 4663
imp 4664 82
imp 4665 82
all 4666
imp 4667 82
imp 4668 82
all 4669
imp 4670 82
imp 4671 82
all 4672
imp 4673 82
imp 4674 82
all 4675
imp 4676 82
imp 4677 82
all 4678
imp 4679 82
imp 4680 82
all 4681
imp 4682 82
imp 4683 82
imp 1845 4684
imp 4685 82
imp 4686 82
all 4687
imp 4688 82
imp 1845 4689
imp 1841 4690
imp 1795 4691
imp 4585 4692
imp 1691 4693
imp 1563 4694
imp 1350 4695
imp 1272 4696
imp 641 4697
imp 582 4698
imp 434 4699
all 4700
all 4701
all 4702
all 4703
all 4704
all 4705
all 4706
* 1700 2048
s 4708
= 162 4709
imp 4710 82
all 4711
imp 4712 82
* 1 4709
+ 4714 17
= 2043 4715
imp 4716 82
all 4717
imp 4718 82
imp 4719 82
imp 4713 4720
imp 4721 82
imp 4722 1737
imp 1697 4723
imp 341 4724
all 4725
all 4726
all 4727
all 4728
* 1993 4592
s 4730
= 274 4731
imp 4732 82
all 4733
imp 4734 82
v n40
* 1 4731
+ 4737 120
= 4736 4738
imp 4739 82
all 4740
imp 4741 82
imp 4742 82
imp 4735 4743
imp 4744 82
imp 4745 2068
imp 4746 82
imp 4747 82
all 4748
imp 4749 82
imp 4750 82
all 4751
imp 4752 82
imp 4753 82
all 4754
imp 4755 82
imp 4756 82
all 4757
imp 4758 82
imp 4759 960
imp 4760 82
imp 4761 82
imp 753 4762
imp 4763 82
imp 4764 82
all 4765
imp 4766 82
imp 4767 82
all 4768
imp 4769 82
imp 1989 4770
all 4771
imp 4772 82
imp 1985 4773
imp 4774 82
imp 4775 82
imp 319 4776
imp 4777 82
imp 4778 82
all 4779
imp 4780 82
imp 4781 82
all 4782
imp 4783 82
imp 1969 4784
imp 1954 4785
all 4786
all 4787
imp 4788 2161
imp 4789 82
imp 4790 82
imp 1950 4791
imp 4792 82
imp 4793 82
all 4794
imp 4795 82
imp 4796 82
all 4797
imp 4798 82
imp 4799 82
all 4800
imp 4801 82
imp 4802 82
all 4803
imp 4804 82
imp 4805 82
all 4806
imp 4807 82
imp 4808 82
all 4809
imp 4810 82
imp 4811 82
all 4812
imp 4813 82
imp 4814 82
all 4815
imp 4816 82
imp 4817 82
imp 1845 4818
imp 4819 82
imp 4820 82
all 4821
imp 4822 82
imp 1845 4823
imp 1841 4824
imp 1795 4825
imp 4729 4826
imp 1691 4827
imp 1563 4828
imp 1350 4829
imp 1272 4830
imp 641 4831
imp 582 4832
imp 434 4833
all 4834
all 4835
all 4836
all 4837
all 4838
all 4839
all 4840
all 4841
= 2466 1708
imp 4843 82
all 4844
imp 4845 82
imp 4846 82
imp 1706 4847
imp 4848 82
imp 4849 1737
imp 1697 4850
imp 341 4851
all 4852
all 4853
all 4854
all 4855
v n41
= 4857 2003
imp 4858 82
all 4859
imp 4860 82
imp 4861 82
imp 2000 4862
imp 4863 82
imp 4864 2068
imp 4865 82
imp 4866 82
all 4867
imp 4868 82
imp 4869 82
all 4870
imp 4871 82
imp 4872 82
all 4873
imp 4874 82
imp 4875 82
all 4876
imp 4877 82
imp 4878 960
imp 4879 82
imp 4880 82
imp 753 4881
imp 4882 82
imp 4883 82
all 4884
imp 4885 82
imp 4886 82
all 4887
imp 4888 82
imp 1989 4889
all 4890
imp 4891 82
imp 1985 4892
imp 4893 82
imp 4894 82
imp 319 4895
imp 4896 82
imp 4897 82
all 4898
imp 4899 82
imp 4900 82
all 4901
imp 4902 82
imp 1969 4903
imp 1954 4904
all 4905
all 4906
imp 4907 2161
imp 4908 82
imp 4909 82
imp 1950 4910
imp 4911 82
imp 4912 82
all 4913
imp 4914 82
imp 4915 82
all 4916
imp 4917 82
imp 4918 82
all 4919
imp 4920 82
imp 4921 82
all 4922
imp 4923 82
imp 4924 82
all 4925
imp 4926 82
imp 4927 82
all 4928
imp 4929 82
imp 4930 82
all 4931
imp 4932 82
imp 4933 82
all 4934
imp 4935 82
imp 4936 82
imp 1845 4937
imp 4938 82
imp 4939 82
all 4940
imp 4941 82
imp 1845 4942
imp 1841 4943
imp 1795 4944
imp 4856 4945
imp 1691 4946
imp 1563 4947
imp 1350 4948
imp 1272 4949
imp 641 4950
imp 582 4951
imp 434 4952
all 4953
all 4954
all 4955
all 4956
all 4957
all 4958
all 4959
all 4960
all 4961
hyp
spec 2217 473 4963
spec 4962 484 4964
spec 4842 249 4965
spec 4707 229 4966
spec 4555 365 4967
spec 4388 275 4968
spec 4152 120 4969
spec 3795 105 4970
spec 3434 17 4971
spec 3027 5 4972
spec 2625 1 4973
mp 434 4974 4963
mp 582 4975 4963
mp 641 4976 4963
mp 1272 4977 4963
mp 1350 4978 4963
mp 1563 4979 4963
mp 1691 4980 4963
gen 4981
gen 4982
gen 4983
gen 4984
gen 4985
gen 4986
gen 4987
gen 4988
gen 4989
gen 4990
gen 4991
intro 4992
intro 4993
intro 4994
intro 4995
intro 4996
intro 4997
intro 4998
intro 4999
= 343 3152
imp 5001 82
all 5002
imp 5003 82
+ 992 17
= 1 5005
imp 5006 82
imp 5004 5007
imp 5008 82
imp 390 5009
imp 374 5010
imp 358 5011
imp 3031 5012
all 5013
all 5014
all 5015
all 5016
imp 5017 82
imp 2350 5018
imp 5019 82
imp 5020 82
imp 319 5021
imp 5022 82
imp 5023 82
all 5024
imp 5025 82
imp 5026 82
all 5027
imp 5028 82
imp 5029 82
all 5030
imp 5031 82
imp 5032 82
all 5033
= 343 3543
imp 5035 82
all 5036
imp 5037 82
+ 3153 17
= 1 5039
imp 5040 82
imp 5038 5041
imp 5042 82
imp 390 5043
imp 374 5044
imp 358 5045
imp 3438 5046
all 5047
all 5048
all 5049
all 5050
imp 5051 82
imp 3113 5052
imp 5053 82
imp 5054 82
imp 319 5055
imp 5056 82
imp 5057 82
all 5058
imp 5059 82
imp 5060 82
all 5061
imp 5062 82
imp 5063 82
all 5064
imp 5065 82
imp 5066 82
all 5067
imp 5068 82
imp 2366 5069
imp 2309 5070
= 274 2337
imp 5072 82
all 5073
imp 5074 82
+ 2342 120
= 17 5076
imp 5077 82
all 5078
imp 5079 82
imp 5080 82
imp 5075 5081
imp 5082 82
imp 5083 82
imp 2695 5084
imp 5085 82
imp 5086 82
imp 228 5087
imp 5088 82
imp 5089 82
all 5090
imp 5091 82
imp 5092 82
all 5093
imp 5094 82
= 343 3898
imp 5096 82
all 5097
imp 5098 82
+ 3544 17
= 1 5100
imp 5101 82
imp 5099 5102
imp 5103 82
imp 390 5104
imp 374 5105
imp 358 5106
imp 3799 5107
all 5108
all 5109
all 5110
all 5111
imp 5112 82
imp 3504 5113
imp 5114 82
imp 5115 82
imp 319 5116
imp 5117 82
imp 5118 82
all 5119
imp 5120 82
imp 5121 82
all 5122
imp 5123 82
imp 5124 82
all 5125
imp 5126 82
imp 5127 82
all 5128
imp 5129 82
imp 307 5130
imp 5095 5131
all 5132
imp 233 3098
all 5134
all 5135
imp 5136 292
imp 5137 82
imp 5138 82
imp 228 5139
imp 5140 82
imp 5141 82
all 5142
imp 5143 82
imp 5144 82
all 5145
imp 5146 82
= 343 1863
imp 5148 82
all 5149
imp 5150 82
+ 3899 17
= 1 5152
imp 5153 82
imp 5151 5154
imp 5155 82
imp 390 5156
imp 374 5157
imp 358 5158
imp 341 5159
all 5160
all 5161
all 5162
all 5163
imp 5164 82
imp 336 5165
imp 5166 82
imp 5167 82
imp 319 5168
imp 5169 82
imp 5170 82
all 5171
imp 5172 82
imp 5173 82
all 5174
imp 5175 82
imp 5176 82
all 5177
imp 5178 82
imp 5179 82
all 5180
imp 5181 82
imp 307 5182
imp 5147 5183
all 5184
all 5185
= 207 273
imp 5187 82
all 5188
imp 5189 82
spec 435 342 4963
mp 434 5191 4963
spec 440 105 4963
mp 5190 5192 5193
spec 5186 275 5194
spec 5133 17 5195
spec 5071 1 5196
mp 1795 5197 4963
mp 1845 5198 4963
+ 991 1
= 5200 2368
imp 5201 82
all 5202
imp 5203 82
+ 2373 337
= 365 5205
imp 5206 82
all 5207
imp 5208 82
imp 5209 82
imp 5204 5210
imp 5211 82
imp 5212 2401
imp 5213 82
imp 5214 82
imp 1860 5215
imp 5216 82
imp 5217 2582
imp 5218 82
imp 5219 82
all 5220
imp 5221 82
imp 5222 82
all 5223
imp 5224 82
imp 5225 82
all 5226
imp 5227 82
imp 5228 82
all 5229
imp 5230 82
imp 5231 82
all 5232
imp 5233 82
imp 5234 82
all 5235
imp 5236 82
imp 5237 82
all 5238
imp 5239 82
imp 5240 82
all 5241
imp 5242 82
imp 5243 82
imp 2366 5244
imp 5245 82
imp 5246 82
all 5247
imp 5248 82
+ 3152 1
= 5250 2772
imp 5251 82
all 5252
imp 5253 82
+ 2777 391
= 365 5255
imp 5256 82
all 5257
imp 5258 82
imp 5259 82
imp 5254 5260
imp 5261 82
imp 5262 2804
imp 5263 82
imp 5264 82
imp 1860 5265
imp 5266 82
imp 5267 2983
imp 5268 82
imp 5269 82
all 5270
imp 5271 82
imp 5272 82
all 5273
imp 5274 82
imp 5275 82
all 5276
imp 5277 82
imp 5278 82
all 5279
imp 5280 82
imp 5281 82
all 5282
imp 5283 82
imp 5284 82
all 5285
imp 5286 82
imp 5287 82
all 5288
imp 5289 82
imp 5290 82
all 5291
imp 5292 82
imp 5293 82
imp 1148 5294
imp 5295 82
imp 5296 82
all 5297
imp 5298 82
+ 3543 1
= 5300 3181
imp 5301 82
all 5302
imp 5303 82
+ 3186 900
= 365 5305
imp 5306 82
all 5307
imp 5308 82
imp 5309 82
imp 5304 5310
imp 5311 82
imp 5312 3212
imp 5313 82
imp 5314 82
imp 1860 5315
imp 5316 82
imp 5317 3389
imp 5318 82
imp 5319 82
all 5320
imp 5321 82
imp 5322 82
all 5323
imp 5324 82
imp 5325 82
all 5326
imp 5327 82
imp 5328 82
all 5329
imp 5330 82
imp 5331 82
all 5332
imp 5333 82
imp 5334 82
all 5335
imp 5336 82
imp 5337 82
all 5338
imp 5339 82
imp 5340 82
all 5341
imp 5342 82
imp 5343 82
imp 1286 5344
imp 5345 82
imp 5346 82
all 5347
imp 5348 82
= 7 229
imp 5350 82
all 5351
imp 5352 82
+ 3898 1
= 5354 3572
imp 5355 82
all 5356
imp 5357 82
+ 3577 883
= 365 5359
imp 5360 82
all 5361
imp 5362 82
imp 5363 82
imp 5358 5364
imp 5365 82
= 343 2814
imp 5367 82
all 5368
imp 5369 82
+ 2412 17
= 1 5371
imp 5372 82
imp 5370 5373
imp 5374 82
imp 1924 5375
imp 1909 5376
imp 1897 5377
imp 3358 5378
all 5379
all 5380
all 5381
all 5382
imp 5383 82
imp 5366 5384
imp 5385 82
imp 5386 82
imp 1860 5387
imp 5388 82
= 25 2011
imp 5390 82
all 5391
imp 5392 82
= 8 2431
imp 5393 5394
+ 2011 1
= 5396 17
imp 5397 82
all 5398
imp 5399 82
imp 5400 176
imp 5401 82
imp 5395 5402
imp 5403 82
imp 5404 918
imp 5405 82
imp 5406 82
imp 2042 5407
imp 5408 82
imp 5409 82
imp 3654 5410
imp 5411 82
imp 5412 82
imp 3639 5413
imp 5414 82
imp 5415 82
all 5416
imp 5417 82
imp 5418 82
all 5419
imp 5420 82
imp 5421 82
all 5422
imp 5423 82
imp 5424 82
all 5425
imp 5426 82
imp 5427 960
imp 5428 82
imp 5429 82
imp 753 5430
imp 5431 82
imp 5432 82
all 5433
imp 5434 82
imp 5435 82
all 5436
imp 5437 82
imp 3620 5438
all 5439
imp 5440 82
imp 3616 5441
imp 5442 82
imp 5443 82
imp 319 5444
imp 5445 82
imp 5446 82
all 5447
imp 5448 82
imp 5449 82
all 5450
imp 5451 82
imp 1969 5452
imp 3600 5453
all 5454
all 5455
* 3717 1014
s 5457
= 343 5458
imp 5459 82
all 5460
imp 5461 82
* 3361 5
+ 5463 17
= 1 5464
imp 5465 82
imp 5462 5466
imp 5467 82
imp 390 5468
imp 374 5469
imp 358 5470
imp 3716 5471
all 5472
all 5473
all 5474
all 5475
imp 5476 82
imp 3712 5477
imp 5478 82
imp 5479 82
imp 319 5480
imp 5481 82
imp 5482 82
imp 5456 5483
imp 5484 82
imp 5485 82
imp 5389 5486
imp 5487 82
imp 5488 82
all 5489
imp 5490 82
imp 5491 82
all 5492
imp 5493 82
imp 5494 82
all 5495
imp 5496 82
imp 5497 82
all 5498
imp 5499 82
imp 5500 82
all 5501
imp 5502 82
imp 5503 82
all 5504
imp 5505 82
imp 5506 82
all 5507
imp 5508 82
imp 5509 82
all 5510
imp 5511 82
imp 5512 82
imp 5353 5513
imp 5514 82
imp 5515 82
all 5516
imp 5517 82
= 7 1861
imp 5519 82
all 5520
imp 5521 82
imp 1969 5522
imp 2313 5523
all 5524
all 5525
= 343 2113
imp 5527 82
all 5528
imp 5529 82
+ 2118 105
= 17 5531
imp 5532 82
all 5533
imp 5534 82
imp 5535 82
imp 5530 5536
imp 5537 82
= 7 866
imp 5539 82
all 5540
imp 5541 82
* 337 2048
+ 5543 229
s 5544
* 5545 2431
s 5546
= 274 5547
imp 5548 82
all 5549
imp 5550 82
* 1 5547
+ 5552 120
= 2011 5553
imp 5554 82
all 5555
imp 5556 82
imp 5557 82
imp 5551 5558
imp 5559 82
* 5545 2466
s 5561
= 343 5562
imp 5563 82
all 5564
imp 5565 82
* 1 5562
+ 5567 105
= 1990 5568
imp 5569 82
all 5570
imp 5571 82
imp 5572 82
imp 5566 5573
imp 5574 82
= 25 1014
imp 5576 82
all 5577
imp 5578 82
= 8 856
imp 5579 5580
+ 1014 1
= 5582 17
imp 5583 82
all 5584
imp 5585 82
imp 5586 176
imp 5587 82
imp 5581 5588
imp 5589 82
imp 5590 918
imp 5591 82
imp 5592 82
imp 1060 5593
imp 5594 82
imp 5595 82
imp 5575 5596
imp 5597 82
imp 5598 82
imp 5560 5599
imp 5600 82
imp 5601 82
all 5602
imp 5603 82
imp 5604 82
all 5605
imp 5606 82
imp 5607 82
all 5608
imp 5609 82
imp 5610 82
all 5611
imp 5612 82
imp 5613 960
imp 5614 82
imp 5615 82
imp 753 5616
imp 5617 82
imp 5618 82
all 5619
imp 5620 82
imp 5621 82
all 5622
imp 5623 82
imp 5542 5624
all 5625
imp 5626 82
imp 5538 5627
imp 5628 82
imp 5629 82
imp 319 5630
imp 5631 82
imp 5632 82
all 5633
imp 5634 82
imp 5635 82
all 5636
imp 5637 82
imp 248 5638
imp 3520 5639
all 5640
all 5641
imp 5642 82
all 5643
imp 5644 82
imp 5645 82
all 5646
= 343 3900
imp 5648 82
all 5649
imp 5650 82
+ 3905 105
= 17 5652
imp 5653 82
all 5654
imp 5655 82
imp 5656 82
imp 5651 5657
imp 5658 82
= 7 890
imp 5660 82
all 5661
imp 5662 82
* 337 1014
+ 5664 229
s 5665
* 5666 2466
s 5667
= 274 5668
imp 5669 82
all 5670
imp 5671 82
* 1 5668
+ 5673 120
= 1990 5674
imp 5675 82
all 5676
imp 5677 82
imp 5678 82
imp 5672 5679
imp 5680 82
* 5666 2048
s 5682
= 343 5683
imp 5684 82
all 5685
imp 5686 82
* 1 5683
+ 5688 105
= 2043 5689
imp 5690 82
all 5691
imp 5692 82
imp 5693 82
imp 5687 5694
imp 5695 82
= 25 849
imp 5697 82
all 5698
imp 5699 82
= 8 873
imp 5700 5701
+ 849 1
= 5703 17
imp 5704 82
all 5705
imp 5706 82
imp 5707 176
imp 5708 82
imp 5702 5709
imp 5710 82
imp 5711 918
imp 5712 82
imp 5713 82
imp 899 5714
imp 5715 82
imp 5716 82
imp 5696 5717
imp 5718 82
imp 5719 82
imp 5681 5720
imp 5721 82
imp 5722 82
all 5723
imp 5724 82
imp 5725 82
all 5726
imp 5727 82
imp 5728 82
all 5729
imp 5730 82
imp 5731 82
all 5732
imp 5733 82
imp 5734 960
imp 5735 82
imp 5736 82
imp 753 5737
imp 5738 82
imp 5739 82
all 5740
imp 5741 82
imp 5742 82
all 5743
imp 5744 82
imp 5663 5745
all 5746
imp 5747 82
imp 5659 5748
imp 5749 82
imp 5750 82
imp 319 5751
imp 5752 82
imp 5753 82
all 5754
imp 5755 82
imp 5756 82
all 5757
imp 5758 82
imp 5759 82
all 5760
imp 5761 82
imp 1010 5762
all 5763
= 343 4203
imp 5765 82
all 5766
imp 5767 82
+ 4208 105
= 17 5769
imp 5770 82
all 5771
imp 5772 82
imp 5773 82
imp 5768 5774
imp 5775 82
= 7 845
imp 5777 82
all 5778
imp 5779 82
* 337 1021
+ 5781 229
s 5782
* 5783 1990
s 5784
= 274 5785
imp 5786 82
all 5787
imp 5788 82
* 1 5785
+ 5790 120
= 2431 5791
imp 5792 82
all 5793
imp 5794 82
imp 5795 82
imp 5789 5796
imp 5797 82
* 5783 2043
s 5799
= 343 5800
imp 5801 82
all 5802
imp 5803 82
* 1 5800
+ 5805 105
= 2466 5806
imp 5807 82
all 5808
imp 5809 82
imp 5810 82
imp 5804 5811
imp 5812 82
= 25 856
imp 5814 82
all 5815
imp 5816 82
= 8 849
imp 5817 5818
+ 856 1
= 5820 17
imp 5821 82
all 5822
imp 5823 82
imp 5824 176
imp 5825 82
imp 5819 5826
imp 5827 82
imp 5828 918
imp 5829 82
imp 5830 82
imp 1476 5831
imp 5832 82
imp 5833 82
imp 5813 5834
imp 5835 82
imp 5836 82
imp 5798 5837
imp 5838 82
imp 5839 82
all 5840
imp 5841 82
imp 5842 82
all 5843
imp 5844 82
imp 5845 82
all 5846
imp 5847 82
imp 5848 82
all 5849
imp 5850 82
imp 5851 960
imp 5852 82
imp 5853 82
imp 753 5854
imp 5855 82
imp 5856 82
all 5857
imp 5858 82
imp 5859 82
all 5860
imp 5861 82
imp 5780 5862
all 5863
imp 5864 82
imp 5776 5865
imp 5866 82
imp 5867 82
imp 319 5868
imp 5869 82
imp 5870 82
all 5871
imp 5872 82
imp 5873 82
all 5874
imp 5875 82
imp 5876 82
all 5877
imp 5878 82
imp 307 5879
all 5880
= 343 2534
imp 5882 82
all 5883
imp 5884 82
+ 2539 105
= 17 5886
imp 5887 82
all 5888
imp 5889 82
imp 5890 82
imp 5885 5891
imp 5892 82
= 7 873
imp 5894 82
all 5895
imp 5896 82
* 337 2043
+ 5898 229
s 5899
* 5900 2011
s 5901
= 274 5902
imp 5903 82
all 5904
imp 5905 82
* 1 5902
+ 5907 120
= 2018 5908
imp 5909 82
all 5910
imp 5911 82
imp 5912 82
imp 5906 5913
imp 5914 82
* 5900 1990
s 5916
= 343 5917
imp 5918 82
all 5919
imp 5920 82
* 1 5917
+ 5922 105
= 2431 5923
imp 5924 82
all 5925
imp 5926 82
imp 5927 82
imp 5921 5928
imp 5929 82
* 321 866
s 5931
= 162 5932
imp 5933 82
all 5934
imp 5935 82
* 1 5932
+ 5937 17
= 873 5938
imp 5939 82
all 5940
imp 5941 82
imp 5942 82
imp 5936 5943
imp 5944 82
= 25 1021
imp 5946 82
all 5947
imp 5948 82
= 8 1014
imp 5949 5950
+ 1021 1
= 5952 17
imp 5953 82
all 5954
imp 5955 82
imp 5956 176
imp 5957 82
imp 5951 5958
imp 5959 82
imp 5960 918
imp 5961 82
imp 5962 82
imp 5945 5963
imp 5964 82
imp 5965 82
imp 5930 5966
imp 5967 82
imp 5968 82
imp 5915 5969
imp 5970 82
imp 5971 82
all 5972
imp 5973 82
imp 5974 82
all 5975
imp 5976 82
imp 5977 82
all 5978
imp 5979 82
imp 5980 82
all 5981
imp 5982 82
imp 5983 960
imp 5984 82
imp 5985 82
imp 753 5986
imp 5987 82
imp 5988 82
all 5989
imp 5990 82
imp 5991 82
all 5992
imp 5993 82
imp 5897 5994
all 5995
imp 5996 82
imp 5893 5997
imp 5998 82
imp 5999 82
imp 319 6000
imp 6001 82
imp 6002 82
all 6003
imp 6004 82
imp 6005 82
all 6006
imp 6007 82
imp 248 6008
imp 776 6009
all 6010
all 6011
imp 6012 82
all 6013
imp 6014 82
imp 6015 82
all 6016
imp 6017 82
imp 5881 6018
imp 1060 921
imp 6020 82
imp 6021 82
imp 5575 6022
imp 6023 82
imp 6024 82
imp 5560 6025
imp 6026 82
imp 6027 82
all 6028
imp 6029 82
imp 6030 82
all 6031
imp 6032 82
imp 6033 82
all 6034
imp 6035 82
imp 6036 82
all 6037
imp 6038 82
imp 6039 960
imp 6040 82
imp 6041 82
imp 753 6042
imp 6043 82
imp 6044 82
all 6045
imp 6046 82
imp 6047 82
all 6048
imp 6049 82
imp 5542 6050
all 6051
imp 6052 82
imp 5538 6053
imp 6054 82
imp 6055 82
imp 319 6056
imp 6057 82
imp 6058 82
all 6059
imp 6060 82
imp 6061 82
all 6062
imp 6063 82
imp 6064 82
all 6065
imp 6066 82
imp 307 6067
all 6068
= 343 2935
imp 6070 82
all 6071
imp 6072 82
+ 2940 105
= 17 6074
imp 6075 82
all 6076
imp 6077 82
imp 6078 82
imp 6073 6079
imp 6080 82
= 7 849
imp 6082 82
all 6083
imp 6084 82
* 337 2466
+ 6086 229
s 6087
* 6088 2018
s 6089
= 274 6090
imp 6091 82
all 6092
imp 6093 82
* 1 6090
+ 6095 120
= 1994 6096
imp 6097 82
all 6098
imp 6099 82
imp 6100 82
imp 6094 6101
imp 6102 82
* 6088 2431
s 6104
= 343 6105
imp 6106 82
all 6107
imp 6108 82
* 1 6105
+ 6110 105
= 2011 6111
imp 6112 82
all 6113
imp 6114 82
imp 6115 82
imp 6109 6116
imp 6117 82
imp 2042 1078
imp 6119 82
imp 6120 82
imp 6118 6121
imp 6122 82
imp 6123 82
imp 6103 6124
imp 6125 82
imp 6126 82
all 6127
imp 6128 82
imp 6129 82
all 6130
imp 6131 82
imp 6132 82
all 6133
imp 6134 82
imp 6135 82
all 6136
imp 6137 82
imp 6138 960
imp 6139 82
imp 6140 82
imp 753 6141
imp 6142 82
imp 6143 82
all 6144
imp 6145 82
imp 6146 82
all 6147
imp 6148 82
imp 6085 6149
all 6150
imp 6151 82
imp 6081 6152
imp 6153 82
imp 6154 82
imp 319 6155
imp 6156 82
imp 6157 82
all 6158
imp 6159 82
imp 6160 82
all 6161
imp 6162 82
imp 248 6163
imp 776 6164
all 6165
all 6166
imp 6167 82
all 6168
imp 6169 82
imp 6170 82
all 6171
imp 6172 82
imp 6069 6173
all 6174
imp 641 6175
= 873 892
imp 6177 82
all 6178
imp 6179 82
imp 6180 82
imp 889 6181
imp 6182 82
imp 6183 921
imp 6184 82
imp 6185 82
imp 5930 6186
imp 6187 82
imp 6188 82
imp 5915 6189
imp 6190 82
imp 6191 82
all 6192
imp 6193 82
imp 6194 82
all 6195
imp 6196 82
imp 6197 82
all 6198
imp 6199 82
imp 6200 82
all 6201
imp 6202 82
imp 6203 960
imp 6204 82
imp 6205 82
imp 753 6206
imp 6207 82
imp 6208 82
all 6209
imp 6210 82
imp 6211 82
all 6212
imp 6213 82
imp 5897 6214
all 6215
imp 6216 82
imp 5893 6217
imp 6218 82
imp 6219 82
imp 319 6220
imp 6221 82
imp 6222 82
all 6223
imp 6224 82
imp 6225 82
all 6226
imp 6227 82
imp 6228 82
all 6229
imp 6230 82
imp 307 6231
all 6232
= 856 1053
imp 6234 82
all 6235
imp 6236 82
imp 6237 82
imp 1051 6238
imp 6239 82
imp 6240 1078
imp 6241 82
imp 6242 82
imp 2027 6243
imp 6244 82
imp 6245 82
imp 2010 6246
imp 6247 82
imp 6248 82
all 6249
imp 6250 82
imp 6251 82
all 6252
imp 6253 82
imp 6254 82
all 6255
imp 6256 82
imp 6257 82
all 6258
imp 6259 82
imp 6260 960
imp 6261 82
imp 6262 82
imp 753 6263
imp 6264 82
imp 6265 82
all 6266
imp 6267 82
imp 6268 82
all 6269
imp 6270 82
imp 1989 6271
all 6272
imp 6273 82
imp 1985 6274
imp 6275 82
imp 6276 82
imp 319 6277
imp 6278 82
imp 6279 82
all 6280
imp 6281 82
imp 6282 82
all 6283
imp 6284 82
imp 248 6285
imp 776 6286
all 6287
all 6288
imp 6289 82
all 6290
imp 6291 82
imp 6292 82
all 6293
imp 6294 82
imp 6233 6295
all 6296
imp 641 6297
all 6298
imp 6118 924
imp 6300 82
imp 6301 82
imp 6103 6302
imp 6303 82
imp 6304 82
all 6305
imp 6306 82
imp 6307 82
all 6308
imp 6309 82
imp 6310 82
all 6311
imp 6312 82
imp 6313 82
all 6314
imp 6315 82
imp 6316 960
imp 6317 82
imp 6318 82
imp 753 6319
imp 6320 82
imp 6321 82
all 6322
imp 6323 82
imp 6324 82
all 6325
imp 6326 82
imp 6085 6327
all 6328
imp 6329 82
imp 6081 6330
imp 6331 82
imp 6332 82
imp 319 6333
imp 6334 82
imp 6335 82
all 6336
imp 6337 82
imp 6338 82
all 6339
imp 6340 82
imp 6341 82
all 6342
imp 6343 82
imp 307 6344
all 6345
imp 2465 1081
imp 6347 82
imp 6348 82
imp 2450 6349
imp 6350 82
imp 6351 82
all 6352
imp 6353 82
imp 6354 82
all 6355
imp 6356 82
imp 6357 82
all 6358
imp 6359 82
imp 6360 82
all 6361
imp 6362 82
imp 6363 960
imp 6364 82
imp 6365 82
imp 753 6366
imp 6367 82
imp 6368 82
all 6369
imp 6370 82
imp 6371 82
all 6372
imp 6373 82
imp 2430 6374
all 6375
imp 6376 82
imp 2426 6377
imp 6378 82
imp 6379 82
imp 319 6380
imp 6381 82
imp 6382 82
all 6383
imp 6384 82
imp 6385 82
all 6386
imp 6387 82
imp 248 6388
imp 776 6389
all 6390
all 6391
imp 6392 82
all 6393
imp 6394 82
imp 6395 82
all 6396
imp 6397 82
imp 6346 6398
all 6399
imp 641 6400
all 6401
all 6402
* 848 1994
s 6404
= 274 6405
imp 6406 82
all 6407
imp 6408 82
* 1 6405
+ 6410 120
= 2001 6411
imp 6412 82
all 6413
imp 6414 82
imp 6415 82
imp 6409 6416
imp 6417 82
* 848 2011
s 6419
= 343 6420
imp 6421 82
all 6422
imp 6423 82
* 1 6420
+ 6425 105
= 2018 6426
imp 6427 82
all 6428
imp 6429 82
imp 6430 82
imp 6424 6431
imp 6432 82
imp 6433 924
imp 6434 82
imp 6435 82
imp 6418 6436
imp 6437 82
imp 6438 82
all 6439
imp 6440 82
imp 6441 82
all 6442
imp 6443 82
imp 6444 82
all 6445
imp 6446 82
imp 6447 82
all 6448
imp 6449 82
imp 6450 960
imp 6451 82
imp 6452 82
imp 753 6453
imp 6454 82
imp 6455 82
all 6456
imp 6457 82
imp 6458 82
all 6459
imp 6460 82
imp 844 6461
all 6462
imp 6463 82
imp 840 6464
imp 6465 82
imp 6466 82
imp 319 6467
imp 6468 82
imp 6469 82
all 6470
imp 6471 82
imp 6472 82
all 6473
imp 6474 82
imp 6475 82
all 6476
imp 6477 82
imp 307 6478
all 6479
* 1013 2441
s 6481
= 274 6482
imp 6483 82
all 6484
imp 6485 82
* 1 6482
+ 6487 120
= 2843 6488
imp 6489 82
all 6490
imp 6491 82
imp 6492 82
imp 6486 6493
imp 6494 82
* 1013 1994
s 6496
= 343 6497
imp 6498 82
all 6499
imp 6500 82
* 1 6497
+ 6502 105
= 2001 6503
imp 6504 82
all 6505
imp 6506 82
imp 6507 82
imp 6501 6508
imp 6509 82
imp 6510 1081
imp 6511 82
imp 6512 82
imp 6495 6513
imp 6514 82
imp 6515 82
all 6516
imp 6517 82
imp 6518 82
all 6519
imp 6520 82
imp 6521 82
all 6522
imp 6523 82
imp 6524 82
all 6525
imp 6526 82
imp 6527 960
imp 6528 82
imp 6529 82
imp 753 6530
imp 6531 82
imp 6532 82
all 6533
imp 6534 82
imp 6535 82
all 6536
imp 6537 82
imp 1010 6538
all 6539
imp 6540 82
imp 1006 6541
imp 6542 82
imp 6543 82
imp 319 6544
imp 6545 82
imp 6546 82
all 6547
imp 6548 82
imp 6549 82
all 6550
imp 6551 82
imp 248 6552
imp 776 6553
all 6554
all 6555
imp 6556 82
all 6557
imp 6558 82
imp 6559 82
all 6560
imp 6561 82
imp 6480 6562
all 6563
imp 641 6564
all 6565
all 6566
all 6567
* 848 2001
s 6569
= 274 6570
imp 6571 82
all 6572
imp 6573 82
* 1 6570
+ 6575 120
= 2441 6576
imp 6577 82
all 6578
imp 6579 82
imp 6580 82
imp 6574 6581
imp 6582 82
= 1994 875
imp 6584 82
all 6585
imp 6586 82
imp 6587 82
imp 872 6588
imp 6589 82
imp 6590 924
imp 6591 82
imp 6592 82
imp 6583 6593
imp 6594 82
imp 6595 82
all 6596
imp 6597 82
imp 6598 82
all 6599
imp 6600 82
imp 6601 82
all 6602
imp 6603 82
imp 6604 82
all 6605
imp 6606 82
imp 6607 960
imp 6608 82
imp 6609 82
imp 753 6610
imp 6611 82
imp 6612 82
all 6613
imp 6614 82
imp 6615 82
all 6616
imp 6617 82
imp 844 6618
all 6619
imp 6620 82
imp 840 6621
imp 6622 82
imp 6623 82
imp 319 6624
imp 6625 82
imp 6626 82
all 6627
imp 6628 82
imp 6629 82
all 6630
imp 6631 82
imp 6632 82
all 6633
imp 6634 82
imp 307 6635
all 6636
* 1013 2843
s 6638
= 274 6639
imp 6640 82
all 6641
imp 6642 82
* 1 6639
+ 6644 120
= 3251 6645
imp 6646 82
all 6647
imp 6648 82
imp 6649 82
imp 6643 6650
imp 6651 82
= 2441 1038
imp 6653 82
all 6654
imp 6655 82
imp 6656 82
imp 1036 6657
imp 6658 82
imp 6659 1081
imp 6660 82
imp 6661 82
imp 6652 6662
imp 6663 82
imp 6664 82
all 6665
imp 6666 82
imp 6667 82
all 6668
imp 6669 82
imp 6670 82
all 6671
imp 6672 82
imp 6673 82
all 6674
imp 6675 82
imp 6676 960
imp 6677 82
imp 6678 82
imp 753 6679
imp 6680 82
imp 6681 82
all 6682
imp 6683 82
imp 6684 82
all 6685
imp 6686 82
imp 1010 6687
all 6688
imp 6689 82
imp 1006 6690
imp 6691 82
imp 6692 82
imp 319 6693
imp 6694 82
imp 6695 82
all 6696
imp 6697 82
imp 6698 82
all 6699
imp 6700 82
imp 248 6701
imp 776 6702
all 6703
all 6704
imp 6705 82
all 6706
imp 6707 82
imp 6708 82
all 6709
imp 6710 82
imp 6637 6711
all 6712
imp 641 6713
all 6714
all 6715
all 6716
all 6717
* 848 2441
s 6719
= 274 6720
imp 6721 82
all 6722
imp 6723 82
* 1 6720
+ 6725 120
= 2843 6726
imp 6727 82
all 6728
imp 6729 82
imp 6730 82
imp 6724 6731
imp 6732 82
imp 6733 927
imp 6734 82
imp 6735 82
all 6736
imp 6737 82
imp 6738 82
all 6739
imp 6740 82
imp 6741 82
all 6742
imp 6743 82
imp 6744 82
all 6745
imp 6746 82
imp 6747 960
imp 6748 82
imp 6749 82
imp 753 6750
imp 6751 82
imp 6752 82
all 6753
imp 6754 82
imp 6755 82
all 6756
imp 6757 82
imp 844 6758
all 6759
imp 6760 82
imp 840 6761
imp 6762 82
imp 6763 82
imp 319 6764
imp 6765 82
imp 6766 82
all 6767
imp 6768 82
imp 6769 82
all 6770
imp 6771 82
imp 6772 82
all 6773
imp 6774 82
imp 307 6775
all 6776
* 1013 3251
s 6778
= 274 6779
imp 6780 82
all 6781
imp 6782 82
* 1 6779
+ 6784 120
= 3630 6785
imp 6786 82
all 6787
imp 6788 82
imp 6789 82
imp 6783 6790
imp 6791 82
imp 6792 1084
imp 6793 82
imp 6794 82
all 6795
imp 6796 82
imp 6797 82
all 6798
imp 6799 82
imp 6800 82
all 6801
imp 6802 82
imp 6803 82
all 6804
imp 6805 82
imp 6806 960
imp 6807 82
imp 6808 82
imp 753 6809
imp 6810 82
imp 6811 82
all 6812
imp 6813 82
imp 6814 82
all 6815
imp 6816 82
imp 1010 6817
all 6818
imp 6819 82
imp 1006 6820
imp 6821 82
imp 6822 82
imp 319 6823
imp 6824 82
imp 6825 82
all 6826
imp 6827 82
imp 6828 82
all 6829
imp 6830 82
imp 248 6831
imp 776 6832
all 6833
all 6834
imp 6835 82
all 6836
imp 6837 82
imp 6838 82
all 6839
imp 6840 82
imp 6777 6841
all 6842
imp 641 6843
all 6844
all 6845
all 6846
all 6847
all 6848
= 3251 858
imp 6850 82
all 6851
imp 6852 82
imp 6853 82
imp 855 6854
imp 6855 82
imp 6856 927
imp 6857 82
imp 6858 82
all 6859
imp 6860 82
imp 6861 82
all 6862
imp 6863 82
imp 6864 82
all 6865
imp 6866 82
imp 6867 82
all 6868
imp 6869 82
imp 6870 960
imp 6871 82
imp 6872 82
imp 753 6873
imp 6874 82
imp 6875 82
all 6876
imp 6877 82
imp 6878 82
all 6879
imp 6880 82
imp 844 6881
all 6882
imp 6883 82
imp 840 6884
imp 6885 82
imp 6886 82
imp 319 6887
imp 6888 82
imp 6889 82
all 6890
imp 6891 82
imp 6892 82
all 6893
imp 6894 82
imp 6895 82
all 6896
imp 6897 82
imp 307 6898
all 6899
= 3985 1023
imp 6901 82
all 6902
imp 6903 82
imp 6904 82
imp 1020 6905
imp 6906 82
imp 6907 1084
imp 6908 82
imp 6909 82
all 6910
imp 6911 82
imp 6912 82
all 6913
imp 6914 82
imp 6915 82
all 6916
imp 6917 82
imp 6918 82
all 6919
imp 6920 82
imp 6921 960
imp 6922 82
imp 6923 82
imp 753 6924
imp 6925 82
imp 6926 82
all 6927
imp 6928 82
imp 6929 82
all 6930
imp 6931 82
imp 1010 6932
all 6933
imp 6934 82
imp 1006 6935
imp 6936 82
imp 6937 82
imp 319 6938
imp 6939 82
imp 6940 82
all 6941
imp 6942 82
imp 6943 82
all 6944
imp 6945 82
imp 248 6946
imp 776 6947
all 6948
all 6949
imp 6950 82
all 6951
imp 6952 82
imp 6953 82
all 6954
imp 6955 82
imp 6900 6956
all 6957
imp 641 6958
all 6959
all 6960
all 6961
all 6962
all 6963
all 6964
spec 1143 883 4963
spec 6965 900 6966
spec 6849 391 6967
spec 6718 337 6968
spec 6568 484 6969
spec 6403 105 6970
spec 6299 17 6971
spec 6176 229 6972
mp 641 6973 4963
spec 6019 473 6974
* 391 1021
+ 6976 229
s 6977
* 6978 1990
s 6979
= 274 6980
imp 6981 82
all 6982
imp 6983 82
* 1 6980
+ 6985 120
= 2431 6986
imp 6987 82
all 6988
imp 6989 82
imp 6990 82
imp 6984 6991
imp 6992 82
* 6978 2043
s 6994
= 343 6995
imp 6996 82
all 6997
imp 6998 82
* 1 6995
+ 7000 105
= 2466 7001
imp 7002 82
all 7003
imp 7004 82
imp 7005 82
imp 6999 7006
imp 7007 82
imp 7008 5834
imp 7009 82
imp 7010 82
imp 6993 7011
imp 7012 82
imp 7013 82
all 7014
imp 7015 82
imp 7016 82
all 7017
imp 7018 82
imp 7019 82
all 7020
imp 7021 82
imp 7022 82
all 7023
imp 7024 82
imp 7025 960
imp 7026 82
imp 7027 82
imp 753 7028
imp 7029 82
imp 7030 82
all 7031
imp 7032 82
imp 7033 82
all 7034
imp 7035 82
imp 1148 7036
all 7037
imp 7038 82
imp 605 7039
imp 7040 82
imp 7041 82
imp 319 7042
imp 7043 82
imp 7044 82
all 7045
imp 7046 82
imp 7047 82
all 7048
imp 7049 82
imp 7050 82
all 7051
imp 7052 82
* 900 2048
+ 7054 229
s 7055
* 7056 2431
s 7057
= 274 7058
imp 7059 82
all 7060
imp 7061 82
* 1 7058
+ 7063 120
= 2011 7064
imp 7065 82
all 7066
imp 7067 82
imp 7068 82
imp 7062 7069
imp 7070 82
* 7056 2466
s 7072
= 343 7073
imp 7074 82
all 7075
imp 7076 82
* 1 7073
+ 7078 105
= 1990 7079
imp 7080 82
all 7081
imp 7082 82
imp 7083 82
imp 7077 7084
imp 7085 82
imp 1060 1214
imp 7087 82
imp 7088 82
imp 7086 7089
imp 7090 82
imp 7091 82
imp 7071 7092
imp 7093 82
imp 7094 82
all 7095
imp 7096 82
imp 7097 82
all 7098
imp 7099 82
imp 7100 82
all 7101
imp 7102 82
imp 7103 82
all 7104
imp 7105 82
imp 7106 960
imp 7107 82
imp 7108 82
imp 753 7109
imp 7110 82
imp 7111 82
all 7112
imp 7113 82
imp 7114 82
all 7115
imp 7116 82
imp 1148 7117
all 7118
imp 7119 82
imp 605 7120
imp 7121 82
imp 7122 82
imp 319 7123
imp 7124 82
imp 7125 82
all 7126
imp 7127 82
imp 7128 82
all 7129
imp 7130 82
imp 7131 82
all 7132
imp 7133 82
all 7134
imp 1272 7135
* 883 2043
+ 7137 229
s 7138
* 7139 2011
s 7140
= 274 7141
imp 7142 82
all 7143
imp 7144 82
* 1 7141
+ 7146 120
= 2018 7147
imp 7148 82
all 7149
imp 7150 82
imp 7151 82
imp 7145 7152
imp 7153 82
* 7139 1990
s 7155
= 343 7156
imp 7157 82
all 7158
imp 7159 82
* 1 7156
+ 7161 105
= 2431 7162
imp 7163 82
all 7164
imp 7165 82
imp 7166 82
imp 7160 7167
imp 7168 82
= 873 1189
imp 7170 82
all 7171
imp 7172 82
imp 7173 82
imp 1187 7174
imp 7175 82
imp 7176 1214
imp 7177 82
imp 7178 82
imp 7169 7179
imp 7180 82
imp 7181 82
imp 7154 7182
imp 7183 82
imp 7184 82
all 7185
imp 7186 82
imp 7187 82
all 7188
imp 7189 82
imp 7190 82
all 7191
imp 7192 82
imp 7193 82
all 7194
imp 7195 82
imp 7196 960
imp 7197 82
imp 7198 82
imp 753 7199
imp 7200 82
imp 7201 82
all 7202
imp 7203 82
imp 7204 82
all 7205
imp 7206 82
imp 1148 7207
all 7208
imp 7209 82
imp 605 7210
imp 7211 82
imp 7212 82
imp 319 7213
imp 7214 82
imp 7215 82
all 7216
imp 7217 82
imp 7218 82
all 7219
imp 7220 82
imp 7221 82
all 7222
imp 7223 82
all 7224
imp 1272 7225
all 7226
* 890 2466
+ 7228 229
s 7229
* 7230 2018
s 7231
= 274 7232
imp 7233 82
all 7234
imp 7235 82
* 1 7232
+ 7237 120
= 1994 7238
imp 7239 82
all 7240
imp 7241 82
imp 7242 82
imp 7236 7243
imp 7244 82
* 7230 2431
s 7246
= 343 7247
imp 7248 82
all 7249
imp 7250 82
* 1 7247
+ 7252 105
= 2011 7253
imp 7254 82
all 7255
imp 7256 82
imp 7257 82
imp 7251 7258
imp 7259 82
imp 7260 1217
imp 7261 82
imp 7262 82
imp 7245 7263
imp 7264 82
imp 7265 82
all 7266
imp 7267 82
imp 7268 82
all 7269
imp 7270 82
imp 7271 82
all 7272
imp 7273 82
imp 7274 82
all 7275
imp 7276 82
imp 7277 960
imp 7278 82
imp 7279 82
imp 753 7280
imp 7281 82
imp 7282 82
all 7283
imp 7284 82
imp 7285 82
all 7286
imp 7287 82
imp 1148 7288
all 7289
imp 7290 82
imp 605 7291
imp 7292 82
imp 7293 82
imp 319 7294
imp 7295 82
imp 7296 82
all 7297
imp 7298 82
imp 7299 82
all 7300
imp 7301 82
imp 7302 82
all 7303
imp 7304 82
all 7305
imp 1272 7306
all 7307
all 7308
* 890 1990
+ 7310 229
s 7311
* 7312 1994
s 7313
= 274 7314
imp 7315 82
all 7316
imp 7317 82
* 1 7314
+ 7319 120
= 2001 7320
imp 7321 82
all 7322
imp 7323 82
imp 7324 82
imp 7318 7325
imp 7326 82
* 7312 2011
s 7328
= 343 7329
imp 7330 82
all 7331
imp 7332 82
* 1 7329
+ 7334 105
= 2018 7335
imp 7336 82
all 7337
imp 7338 82
imp 7339 82
imp 7333 7340
imp 7341 82
imp 7342 1217
imp 7343 82
imp 7344 82
imp 7327 7345
imp 7346 82
imp 7347 82
all 7348
imp 7349 82
imp 7350 82
all 7351
imp 7352 82
imp 7353 82
all 7354
imp 7355 82
imp 7356 82
all 7357
imp 7358 82
imp 7359 960
imp 7360 82
imp 7361 82
imp 753 7362
imp 7363 82
imp 7364 82
all 7365
imp 7366 82
imp 7367 82
all 7368
imp 7369 82
imp 1148 7370
all 7371
imp 7372 82
imp 605 7373
imp 7374 82
imp 7375 82
imp 319 7376
imp 7377 82
imp 7378 82
all 7379
imp 7380 82
imp 7381 82
all 7382
imp 7383 82
imp 7384 82
all 7385
imp 7386 82
all 7387
imp 1272 7388
all 7389
all 7390
all 7391
* 1151 2001
s 7393
= 274 7394
imp 7395 82
all 7396
imp 7397 82
* 1 7394
+ 7399 120
= 2441 7400
imp 7401 82
all 7402
imp 7403 82
imp 7404 82
imp 7398 7405
imp 7406 82
* 1151 2018
s 7408
= 343 7409
imp 7410 82
all 7411
imp 7412 82
* 1 7409
+ 7414 105
= 1994 7415
imp 7416 82
all 7417
imp 7418 82
imp 7419 82
imp 7413 7420
imp 7421 82
imp 7422 1217
imp 7423 82
imp 7424 82
imp 7407 7425
imp 7426 82
imp 7427 82
all 7428
imp 7429 82
imp 7430 82
all 7431
imp 7432 82
imp 7433 82
all 7434
imp 7435 82
imp 7436 82
all 7437
imp 7438 82
imp 7439 960
imp 7440 82
imp 7441 82
imp 753 7442
imp 7443 82
imp 7444 82
all 7445
imp 7446 82
imp 7447 82
all 7448
imp 7449 82
imp 1148 7450
all 7451
imp 7452 82
imp 605 7453
imp 7454 82
imp 7455 82
imp 319 7456
imp 7457 82
imp 7458 82
all 7459
imp 7460 82
imp 7461 82
all 7462
imp 7463 82
imp 7464 82
all 7465
imp 7466 82
all 7467
imp 1272 7468
all 7469
all 7470
all 7471
all 7472
* 1151 2441
s 7474
= 274 7475
imp 7476 82
all 7477
imp 7478 82
* 1 7475
+ 7480 120
= 2843 7481
imp 7482 82
all 7483
imp 7484 82
imp 7485 82
imp 7479 7486
imp 7487 82
= 2001 1174
imp 7489 82
all 7490
imp 7491 82
imp 7492 82
imp 1172 7493
imp 7494 82
imp 7495 1217
imp 7496 82
imp 7497 82
imp 7488 7498
imp 7499 82
imp 7500 82
all 7501
imp 7502 82
imp 7503 82
all 7504
imp 7505 82
imp 7506 82
all 7507
imp 7508 82
imp 7509 82
all 7510
imp 7511 82
imp 7512 960
imp 7513 82
imp 7514 82
imp 753 7515
imp 7516 82
imp 7517 82
all 7518
imp 7519 82
imp 7520 82
all 7521
imp 7522 82
imp 1148 7523
all 7524
imp 7525 82
imp 605 7526
imp 7527 82
imp 7528 82
imp 319 7529
imp 7530 82
imp 7531 82
all 7532
imp 7533 82
imp 7534 82
all 7535
imp 7536 82
imp 7537 82
all 7538
imp 7539 82
all 7540
imp 1272 7541
all 7542
all 7543
all 7544
all 7545
all 7546
* 1151 2843
s 7548
= 274 7549
imp 7550 82
all 7551
imp 7552 82
* 1 7549
+ 7554 120
= 3251 7555
imp 7556 82
all 7557
imp 7558 82
imp 7559 82
imp 7553 7560
imp 7561 82
imp 7562 1220
imp 7563 82
imp 7564 82
all 7565
imp 7566 82
imp 7567 82
all 7568
imp 7569 82
imp 7570 82
all 7571
imp 7572 82
imp 7573 82
all 7574
imp 7575 82
imp 7576 960
imp 7577 82
imp 7578 82
imp 753 7579
imp 7580 82
imp 7581 82
all 7582
imp 7583 82
imp 7584 82
all 7585
imp 7586 82
imp 1148 7587
all 7588
imp 7589 82
imp 605 7590
imp 7591 82
imp 7592 82
imp 319 7593
imp 7594 82
imp 7595 82
all 7596
imp 7597 82
imp 7598 82
all 7599
imp 7600 82
imp 7601 82
all 7602
imp 7603 82
all 7604
imp 1272 7605
all 7606
all 7607
all 7608
all 7609
all 7610
all 7611
= 3630 1159
imp 7613 82
all 7614
imp 7615 82
imp 7616 82
imp 1157 7617
imp 7618 82
imp 7619 1220
imp 7620 82
imp 7621 82
all 7622
imp 7623 82
imp 7624 82
all 7625
imp 7626 82
imp 7627 82
all 7628
imp 7629 82
imp 7630 82
all 7631
imp 7632 82
imp 7633 960
imp 7634 82
imp 7635 82
imp 753 7636
imp 7637 82
imp 7638 82
all 7639
imp 7640 82
imp 7641 82
all 7642
imp 7643 82
imp 1148 7644
all 7645
imp 7646 82
imp 605 7647
imp 7648 82
imp 7649 82
imp 319 7650
imp 7651 82
imp 7652 82
all 7653
imp 7654 82
imp 7655 82
all 7656
imp 7657 82
imp 7658 82
all 7659
imp 7660 82
all 7661
imp 1272 7662
all 7663
all 7664
all 7665
all 7666
all 7667
all 7668
all 7669
spec 1281 890 4963
spec 7670 883 7671
spec 7612 900 7672
spec 7547 391 7673
spec 7473 473 7674
spec 7392 1 7675
spec 7309 120 7676
spec 7227 105 7677
spec 7136 249 7678
mp 1272 7679 4963
spec 7053 473 7680
intro 7681
gen 7682
mp 5764 6975 7683
= 7 249
imp 7685 82
all 7686
imp 7687 82
+ 1863 1
= 7689 3927
imp 7690 82
all 7691
imp 7692 82
+ 3932 890
= 365 7694
imp 7695 82
all 7696
imp 7697 82
imp 7698 82
imp 7693 7699
imp 7700 82
= 343 3222
imp 7702 82
all 7703
imp 7704 82
+ 2815 17
= 1 7706
imp 7707 82
imp 7705 7708
imp 7709 82
imp 1924 7710
imp 1909 7711
imp 1897 7712
imp 3716 7713
all 7714
all 7715
all 7716
all 7717
imp 7718 82
imp 7701 7719
imp 7720 82
imp 7721 82
imp 1860 7722
imp 7723 82
= 25 2018
imp 7725 82
all 7726
imp 7727 82
= 8 2011
imp 7728 7729
+ 2018 1
= 7731 17
imp 7732 82
all 7733
imp 7734 82
imp 7735 176
imp 7736 82
imp 7730 7737
imp 7738 82
imp 7739 918
imp 7740 82
imp 7741 82
imp 2042 7742
imp 7743 82
imp 7744 82
imp 4009 7745
imp 7746 82
imp 7747 82
imp 3994 7748
imp 7749 82
imp 7750 82
all 7751
imp 7752 82
imp 7753 82
all 7754
imp 7755 82
imp 7756 82
all 7757
imp 7758 82
imp 7759 82
all 7760
imp 7761 82
imp 7762 960
imp 7763 82
imp 7764 82
imp 753 7765
imp 7766 82
imp 7767 82
all 7768
imp 7769 82
imp 7770 82
all 7771
imp 7772 82
imp 3975 7773
all 7774
imp 7775 82
imp 3971 7776
imp 7777 82
imp 7778 82
imp 319 7779
imp 7780 82
imp 7781 82
all 7782
imp 7783 82
imp 7784 82
all 7785
imp 7786 82
imp 1969 7787
imp 3955 7788
all 7789
all 7790
* 2043 2048
* 7792 1021
s 7793
= 343 7794
imp 7795 82
all 7796
imp 7797 82
* 5458 5
+ 7799 17
= 1 7800
imp 7801 82
imp 7798 7802
imp 7803 82
imp 390 7804
imp 374 7805
imp 358 7806
imp 4071 7807
all 7808
all 7809
all 7810
all 7811
imp 7812 82
imp 4067 7813
imp 7814 82
imp 7815 82
imp 319 7816
imp 7817 82
imp 7818 82
imp 7791 7819
imp 7820 82
imp 7821 82
imp 7724 7822
imp 7823 82
imp 7824 82
all 7825
imp 7826 82
imp 7827 82
all 7828
imp 7829 82
imp 7830 82
all 7831
imp 7832 82
imp 7833 82
all 7834
imp 7835 82
imp 7836 82
all 7837
imp 7838 82
imp 7839 82
all 7840
imp 7841 82
imp 7842 82
all 7843
imp 7844 82
imp 7845 82
all 7846
imp 7847 82
imp 7848 82
imp 7688 7849
imp 7850 82
imp 7851 82
all 7852
imp 7853 82
+ 1930 1
* 2814 275
s 7856
= 7855 7857
imp 7858 82
all 7859
imp 7860 82
* 1 7857
+ 7862 845
= 365 7863
imp 7864 82
all 7865
imp 7866 82
imp 7867 82
imp 7861 7868
imp 7869 82
= 343 3601
imp 7871 82
all 7872
imp 7873 82
+ 3223 17
= 1 7875
imp 7876 82
imp 7874 7877
imp 7878 82
imp 1924 7879
imp 1909 7880
imp 1897 7881
imp 4071 7882
all 7883
all 7884
all 7885
all 7886
imp 7887 82
imp 7870 7888
imp 7889 82
imp 7890 82
imp 1860 7891
imp 7892 82
s 2466
* 7894 5
s 7895
= 343 7896
imp 7897 82
all 7898
imp 7899 82
* 1 7896
+ 7901 105
= 17 7902
imp 7903 82
all 7904
imp 7905 82
imp 7906 82
imp 7900 7907
imp 7908 82
= 7 1990
imp 7910 82
all 7911
imp 7912 82
* 337 2441
+ 7914 229
s 7915
* 7916 3985
s 7917
= 274 7918
imp 7919 82
all 7920
imp 7921 82
* 1 7918
+ 7923 120
= 4239 7924
imp 7925 82
all 7926
imp 7927 82
imp 7928 82
imp 7922 7929
imp 7930 82
* 7916 3251
s 7932
= 343 7933
imp 7934 82
all 7935
imp 7936 82
* 1 7933
+ 7938 105
= 3630 7939
imp 7940 82
all 7941
imp 7942 82
imp 7943 82
imp 7937 7944
imp 7945 82
= 25 1994
imp 7947 82
all 7948
imp 7949 82
= 8 2018
imp 7950 7951
+ 1994 1
= 7953 17
imp 7954 82
all 7955
imp 7956 82
imp 7957 176
imp 7958 82
imp 7952 7959
imp 7960 82
imp 7961 918
imp 7962 82
imp 7963 82
imp 2042 7964
imp 7965 82
imp 7966 82
imp 7946 7967
imp 7968 82
imp 7969 82
imp 7931 7970
imp 7971 82
imp 7972 82
all 7973
imp 7974 82
imp 7975 82
all 7976
imp 7977 82
imp 7978 82
all 7979
imp 7980 82
imp 7981 82
all 7982
imp 7983 82
imp 7984 960
imp 7985 82
imp 7986 82
imp 753 7987
imp 7988 82
imp 7989 82
all 7990
imp 7991 82
imp 7992 82
all 7993
imp 7994 82
imp 7913 7995
all 7996
imp 7997 82
imp 7909 7998
imp 7999 82
imp 8000 82
imp 319 8001
imp 8002 82
imp 8003 82
all 8004
imp 8005 82
imp 8006 82
all 8007
imp 8008 82
imp 1969 8009
imp 4232 8010
all 8011
all 8012
* 2466 2043
* 8014 2048
s 8015
= 343 8016
imp 8017 82
all 8018
imp 8019 82
* 7794 5
+ 8021 17
= 1 8022
imp 8023 82
imp 8020 8024
imp 8025 82
imp 390 8026
imp 374 8027
imp 358 8028
imp 4325 8029
all 8030
all 8031
all 8032
all 8033
imp 8034 82
imp 4321 8035
imp 8036 82
imp 8037 82
imp 319 8038
imp 8039 82
imp 8040 82
imp 8013 8041
imp 8042 82
imp 8043 82
imp 7893 8044
imp 8045 82
imp 8046 82
all 8047
imp 8048 82
imp 8049 82
all 8050
imp 8051 82
imp 8052 82
all 8053
imp 8054 82
imp 8055 82
all 8056
imp 8057 82
imp 8058 82
all 8059
imp 8060 82
imp 8061 82
all 8062
imp 8063 82
imp 8064 82
all 8065
imp 8066 82
imp 8067 82
all 8068
imp 8069 82
imp 8070 82
imp 570 8071
imp 8072 82
imp 8073 82
all 8074
imp 8075 82
* 1930 17
s 8077
= 7 8078
imp 8079 82
all 8080
imp 8081 82
* 1 8078
+ 8083 5
= 105 8084
imp 8085 82
all 8086
imp 8087 82
imp 8088 82
imp 8082 8089
imp 8090 82
imp 523 2146
imp 508 8092
imp 493 8093
imp 2130 8094
all 8095
all 8096
all 8097
all 8098
imp 8099 82
imp 8091 8100
imp 8101 82
imp 8102 82
imp 456 8103
imp 8104 82
imp 8105 82
all 8106
imp 8107 82
imp 8108 82
all 8109
imp 8110 82
imp 8111 82
all 8112
* 3521 391
s 8114
= 7 8115
imp 8116 82
all 8117
imp 8118 82
imp 248 8119
imp 3520 8120
all 8121
all 8122
* 890 883
* 8124 900
s 8125
= 7 8126
imp 8127 82
all 8128
imp 8129 82
imp 814 8130
imp 799 8131
all 8132
all 8133
imp 523 2564
imp 508 8135
imp 1324 8136
imp 1309 8137
all 8138
all 8139
all 8140
all 8141
imp 8142 82
imp 1305 8143
imp 8144 82
imp 8145 82
imp 456 8146
imp 8147 82
imp 8148 82
all 8149
imp 8150 82
imp 8151 82
all 8152
imp 8153 82
imp 8154 82
all 8155
imp 8156 82
imp 8134 8157
= 365 807
imp 8159 82
all 8160
imp 8161 82
imp 8162 82
imp 805 8163
imp 8164 82
* 845 890
* 8166 883
s 8167
= 7 8168
imp 8169 82
all 8170
imp 8171 82
imp 8165 8172
imp 799 8173
all 8174
all 8175
= 337 1317
imp 8177 82
all 8178
imp 8179 82
imp 8180 82
imp 1315 8181
imp 8182 82
imp 523 2965
imp 508 8184
imp 8183 8185
imp 1309 8186
all 8187
all 8188
all 8189
all 8190
imp 8191 82
imp 1305 8192
imp 8193 82
imp 8194 82
imp 456 8195
imp 8196 82
imp 8197 82
all 8198
imp 8199 82
imp 8200 82
all 8201
imp 8202 82
imp 8203 82
all 8204
imp 8205 82
imp 8176 8206
all 8207
imp 1350 8208
* 866 845
* 8210 890
s 8211
= 7 8212
imp 8213 82
all 8214
imp 8215 82
imp 814 8216
imp 799 8217
all 8218
all 8219
imp 523 3371
imp 508 8221
imp 1324 8222
imp 1309 8223
all 8224
all 8225
all 8226
all 8227
imp 8228 82
imp 1305 8229
imp 8230 82
imp 8231 82
imp 456 8232
imp 8233 82
imp 8234 82
all 8235
imp 8236 82
imp 8237 82
all 8238
imp 8239 82
imp 8240 82
all 8241
imp 8242 82
imp 8220 8243
all 8244
imp 1350 8245
all 8246
spec 1353 2316 4963
spec 8247 5 8248
spec 8209 1 8249
mp 1350 8250 4963
spec 8158 391 8251
* 900 2725
* 883 3130
= 8254 1
* 391 900
* 337 8256
= 1 8114
= 8114 1
* 8256 337
* 900 883
* 8261 391
= 8262 1
* 337 900
* 391 8264
* 391 883
* 900 8266
= 8267 1
* 337 391
* 8269 900
* 8256 1
* 900 1
* 391 8272
= 8271 8273
* 900 5
* 8275 1
* 900 52
= 8276 8277
all 8278
spec 79 337 4963
spec 8279 391 8280
spec 8274 900 8281
* 2725 900
* 3130 883
* 1 883
= 8284 8285
* 1 900
= 8272 8287
spec 59 391 4963
spec 8288 337 8289
refl 8283
law 8291
subst 8286 2725 8269 8290 8292
= 1 8284
* 3130 1
* 391 1
* 900 8296
= 8295 8297
* 883 5
* 8299 1
* 883 52
= 8300 8301
all 8302
spec 79 391 4963
spec 8303 337 8304
spec 8298 900 8305
subst 8294 8283 8265 8306 8292
subst 8268 8283 8270 8293 8307
subst 8268 8270 8257 8282 8308
* 900 337
* 391 8310
* 883 391
* 900 8312
= 8313 8272
* 883 1
= 8315 8285
spec 59 900 4963
spec 8316 337 8317
refl 8311
law 8319
subst 8314 8310 8264 8318 8320
* 8261 1
* 900 8315
= 8322 8323
spec 8303 900 8304
spec 8324 337 8325
subst 8263 8311 8265 8321 8326
subst 8263 8265 8257 8309 8327
* 1 391
= 8114 8329
spec 8316 391 8317
refl 3131
law 8332
subst 8330 3130 8256 8331 8333
subst 8259 8260 8257 8328 8334
subst 8258 3131 8257 8335 8333
* 900 8269
* 883 8256
= 8338 1
* 337 3130
* 391 3521
= 8341 8296
refl 8340
law 8343
subst 8342 3130 8256 8331 8344
* 8264 391
* 8266 1
* 391 8315
= 8347 8348
spec 8279 900 8280
spec 8349 391 8350
* 8310 391
* 8312 900
= 8353 8287
refl 8352
law 8355
subst 8354 8310 8264 8318 8356
= 1 8353
* 8312 1
* 883 8296
= 8359 8360
* 890 5
* 8362 1
* 890 52
= 8363 8364
all 8365
spec 79 900 4963
spec 8366 337 8367
spec 8361 391 8368
subst 8358 8352 8337 8369 8356
subst 8339 8352 8346 8357 8370
subst 8339 8346 8340 8351 8371
subst 8339 8340 8257 8345 8372
= 8254 8315
refl 8253
law 8375
subst 8374 2725 8269 8290 8376
subst 8255 8337 8257 8373 8377
subst 8255 8257 3131 8336 8378
= 8 8254
imp 8380 82
all 8381
imp 8382 82
spec 168 1 4963
spec 167 8253 8384
= 1483 883
imp 8386 82
all 8387
imp 8388 82
= 1067 890
imp 8390 82
all 8391
imp 8392 82
* 391 2043
+ 8394 229
s 8395
* 8396 2011
s 8397
= 274 8398
imp 8399 82
all 8400
imp 8401 82
* 1 8398
+ 8403 120
= 2018 8404
imp 8405 82
all 8406
imp 8407 82
imp 8408 82
imp 8402 8409
imp 8410 82
* 8396 1990
s 8412
= 343 8413
imp 8414 82
all 8415
imp 8416 82
* 1 8413
+ 8418 105
= 2431 8419
imp 8420 82
all 8421
imp 8422 82
imp 8423 82
imp 8417 8424
imp 8425 82
imp 8426 5966
imp 8427 82
imp 8428 82
imp 8411 8429
imp 8430 82
imp 8431 82
all 8432
imp 8433 82
imp 8434 82
all 8435
imp 8436 82
imp 8437 82
all 8438
imp 8439 82
imp 8440 82
all 8441
imp 8442 82
imp 8443 960
imp 8444 82
imp 8445 82
imp 753 8446
imp 8447 82
imp 8448 82
all 8449
imp 8450 82
imp 8451 82
all 8452
imp 8453 82
imp 5897 8454
all 8455
imp 8456 82
imp 5893 8457
imp 8458 82
imp 8459 82
imp 319 8460
imp 8461 82
imp 8462 82
all 8463
imp 8464 82
imp 8465 82
all 8466
imp 8467 82
* 890 3521
= 8 8469
imp 8470 82
all 8471
imp 8472 82
imp 8468 8473
imp 8393 8474
= 25 845
imp 8476 82
all 8477
imp 8478 82
* 900 2466
+ 8480 229
s 8481
* 8482 2018
s 8483
= 274 8484
imp 8485 82
all 8486
imp 8487 82
* 1 8484
+ 8489 120
= 1994 8490
imp 8491 82
all 8492
imp 8493 82
imp 8494 82
imp 8488 8495
imp 8496 82
* 8482 2431
s 8498
= 343 8499
imp 8500 82
all 8501
imp 8502 82
* 1 8499
+ 8504 105
= 2011 8505
imp 8506 82
all 8507
imp 8508 82
imp 8509 82
imp 8503 8510
imp 8511 82
= 25 2048
imp 8513 82
all 8514
imp 8515 82
= 8 1021
imp 8516 8517
+ 2048 1
= 8519 17
imp 8520 82
all 8521
imp 8522 82
imp 8523 176
imp 8524 82
imp 8518 8525
imp 8526 82
imp 8527 918
imp 8528 82
imp 8529 82
imp 2042 8530
imp 8531 82
imp 8532 82
imp 8512 8533
imp 8534 82
imp 8535 82
imp 8497 8536
imp 8537 82
imp 8538 82
all 8539
imp 8540 82
imp 8541 82
all 8542
imp 8543 82
imp 8544 82
all 8545
imp 8546 82
imp 8547 82
all 8548
imp 8549 82
imp 8550 960
imp 8551 82
imp 8552 82
imp 753 8553
imp 8554 82
imp 8555 82
all 8556
imp 8557 82
imp 8558 82
all 8559
imp 8560 82
imp 1148 8561
all 8562
imp 8563 82
imp 605 8564
imp 8565 82
imp 8566 82
imp 319 8567
imp 8568 82
imp 8569 82
all 8570
imp 8571 82
imp 8572 82
all 8573
imp 8574 82
* 17 8124
= 8 8576
imp 8577 82
all 8578
imp 8579 82
imp 8575 8580
imp 8479 8581
all 8582
* 161 484
s 8584
= 7 8585
imp 8586 82
all 8587
imp 8588 82
* 1 8585
+ 8590 5
= 473 8591
imp 8592 82
all 8593
imp 8594 82
imp 8595 82
imp 8589 8596
imp 8597 82
= 7 3898
imp 8599 82
all 8600
imp 8601 82
imp 8598 8602
imp 3875 8603
all 8604
all 8605
= 343 873
imp 8607 82
all 8608
imp 8609 82
* 120 873
+ 8611 105
s 8612
* 8613 1021
s 8614
= 162 8615
imp 8616 82
all 8617
imp 8618 82
* 1 8615
+ 8620 17
= 2048 8621
imp 8622 82
all 8623
imp 8624 82
imp 8625 82
imp 8619 8626
imp 8627 82
* 8613 856
s 8629
= 7 8630
imp 8631 82
all 8632
imp 8633 82
* 1 8630
+ 8635 5
= 1014 8636
imp 8637 82
all 8638
imp 8639 82
imp 8640 82
imp 8634 8641
imp 8642 82
= 19 866
imp 8644 82
all 8645
imp 8646 82
imp 8647 1397
imp 8648 82
imp 8643 8649
imp 8628 8650
imp 8610 8651
imp 1882 8652
all 8653
all 8654
all 8655
all 8656
= 343 849
imp 8658 82
all 8659
imp 8660 82
* 120 849
+ 8662 105
s 8663
* 8664 2048
s 8665
= 162 8666
imp 8667 82
all 8668
imp 8669 82
* 1 8666
+ 8671 17
= 2043 8672
imp 8673 82
all 8674
imp 8675 82
imp 8676 82
imp 8670 8677
imp 8678 82
* 8664 1014
s 8680
= 7 8681
imp 8682 82
all 8683
imp 8684 82
* 1 8681
+ 8686 5
= 1021 8687
imp 8688 82
all 8689
imp 8690 82
imp 8691 82
imp 8685 8692
imp 8693 82
imp 8694 1399
imp 8679 8695
imp 8661 8696
imp 2130 8697
all 8698
all 8699
all 8700
all 8701
= 343 845
imp 8703 82
all 8704
imp 8705 82
* 161 473
s 8707
= 7 8708
imp 8709 82
all 8710
imp 8711 82
* 1 8708
+ 8713 5
= 337 8714
imp 8715 82
all 8716
imp 8717 82
imp 8718 82
imp 8712 8719
imp 8720 82
= 7 1863
imp 8722 82
all 8723
imp 8724 82
imp 8721 8725
imp 4198 8726
all 8727
all 8728
= 25 866
imp 8730 82
all 8731
imp 8732 82
* 883 1990
+ 8734 229
s 8735
* 8736 1994
s 8737
= 274 8738
imp 8739 82
all 8740
imp 8741 82
* 1 8738
+ 8743 120
= 2001 8744
imp 8745 82
all 8746
imp 8747 82
imp 8748 82
imp 8742 8749
imp 8750 82
* 8736 2011
s 8752
= 343 8753
imp 8754 82
all 8755
imp 8756 82
* 1 8753
+ 8758 105
= 2018 8759
imp 8760 82
all 8761
imp 8762 82
imp 8763 82
imp 8757 8764
imp 8765 82
* 321 849
s 8767
= 162 8768
imp 8769 82
all 8770
imp 8771 82
* 1 8768
+ 8773 17
= 856 8774
imp 8775 82
all 8776
imp 8777 82
imp 8778 82
imp 8772 8779
imp 8780 82
imp 8781 2062
imp 8782 82
imp 8783 82
imp 8766 8784
imp 8785 82
imp 8786 82
imp 8751 8787
imp 8788 82
imp 8789 82
all 8790
imp 8791 82
imp 8792 82
all 8793
imp 8794 82
imp 8795 82
all 8796
imp 8797 82
imp 8798 82
all 8799
imp 8800 82
imp 8801 960
imp 8802 82
imp 8803 82
imp 753 8804
imp 8805 82
imp 8806 82
all 8807
imp 8808 82
imp 8809 82
all 8810
imp 8811 82
imp 1148 8812
all 8813
imp 8814 82
imp 605 8815
imp 8816 82
imp 8817 82
imp 319 8818
imp 8819 82
imp 8820 82
all 8821
imp 8822 82
imp 8823 82
all 8824
imp 8825 82
* 105 890
* 17 8827
= 8 8828
imp 8829 82
all 8830
imp 8831 82
imp 8826 8832
imp 8733 8833
all 8834
all 8835
imp 8729 8836
imp 8706 8837
imp 8702 8838
imp 1563 8839
= 343 856
imp 8841 82
all 8842
imp 8843 82
* 120 856
+ 8845 105
s 8846
* 8847 2043
s 8848
= 162 8849
imp 8850 82
all 8851
imp 8852 82
* 1 8849
+ 8854 17
= 2466 8855
imp 8856 82
all 8857
imp 8858 82
imp 8859 82
imp 8853 8860
imp 8861 82
* 8847 1021
s 8863
= 7 8864
imp 8865 82
all 8866
imp 8867 82
* 1 8864
+ 8869 5
= 2048 8870
imp 8871 82
all 8872
imp 8873 82
imp 8874 82
imp 8868 8875
imp 8876 82
imp 8877 1399
imp 8862 8878
imp 8844 8879
imp 1358 8880
all 8881
all 8882
all 8883
all 8884
= 274 17
imp 8886 82
all 8887
imp 8888 82
* 161 337
s 8890
= 7 8891
imp 8892 82
all 8893
imp 8894 82
* 1 8891
+ 8896 5
= 391 8897
imp 8898 82
all 8899
imp 8900 82
imp 8901 82
imp 8895 8902
imp 8903 82
= 7 1930
imp 8905 82
all 8906
imp 8907 82
imp 8904 8908
imp 1954 8909
all 8910
all 8911
= 25 873
imp 8913 82
all 8914
imp 8915 82
* 890 2431
+ 8917 229
s 8918
* 8919 2001
s 8920
= 274 8921
imp 8922 82
all 8923
imp 8924 82
* 1 8921
+ 8926 120
= 2441 8927
imp 8928 82
all 8929
imp 8930 82
imp 8931 82
imp 8925 8932
imp 8933 82
* 8919 2018
s 8935
= 343 8936
imp 8937 82
all 8938
imp 8939 82
* 1 8936
+ 8941 105
= 1994 8942
imp 8943 82
all 8944
imp 8945 82
imp 8946 82
imp 8940 8947
imp 8948 82
* 321 856
s 8950
= 162 8951
imp 8952 82
all 8953
imp 8954 82
* 1 8951
+ 8956 17
= 1014 8957
imp 8958 82
all 8959
imp 8960 82
imp 8961 82
imp 8955 8962
imp 8963 82
imp 8964 2484
imp 8965 82
imp 8966 82
imp 8949 8967
imp 8968 82
imp 8969 82
imp 8934 8970
imp 8971 82
imp 8972 82
all 8973
imp 8974 82
imp 8975 82
all 8976
imp 8977 82
imp 8978 82
all 8979
imp 8980 82
imp 8981 82
all 8982
imp 8983 82
imp 8984 960
imp 8985 82
imp 8986 82
imp 753 8987
imp 8988 82
imp 8989 82
all 8990
imp 8991 82
imp 8992 82
all 8993
imp 8994 82
imp 1148 8995
all 8996
imp 8997 82
imp 605 8998
imp 8999 82
imp 9000 82
imp 319 9001
imp 9002 82
imp 9003 82
all 9004
imp 9005 82
imp 9006 82
all 9007
imp 9008 82
* 105 845
* 17 9010
= 8 9011
imp 9012 82
all 9013
imp 9014 82
imp 9009 9015
imp 8916 9016
all 9017
all 9018
imp 8912 9019
imp 8889 9020
imp 8885 9021
imp 1563 9022
all 9023
= 343 1014
imp 9025 82
all 9026
imp 9027 82
* 120 1014
+ 9029 105
s 9030
* 9031 2466
s 9032
= 162 9033
imp 9034 82
all 9035
imp 9036 82
* 1 9033
+ 9038 17
= 1990 9039
imp 9040 82
all 9041
imp 9042 82
imp 9043 82
imp 9037 9044
imp 9045 82
* 9031 2048
s 9047
= 7 9048
imp 9049 82
all 9050
imp 9051 82
* 1 9048
+ 9053 5
= 2043 9054
imp 9055 82
all 9056
imp 9057 82
imp 9058 82
imp 9052 9059
imp 9060 82
imp 9061 1399
imp 9046 9062
imp 9028 9063
imp 1358 9064
all 9065
all 9066
all 9067
all 9068
= 320 17
imp 9070 82
all 9071
imp 9072 82
* 161 391
s 9074
= 7 9075
imp 9076 82
all 9077
imp 9078 82
* 1 9075
+ 9080 5
= 900 9081
imp 9082 82
all 9083
imp 9084 82
imp 9085 82
imp 9079 9086
imp 9087 82
imp 9088 1420
imp 2410 9089
all 9090
all 9091
* 845 2011
+ 9093 229
s 9094
* 9095 2441
s 9096
= 274 9097
imp 9098 82
all 9099
imp 9100 82
* 1 9097
+ 9102 120
= 2843 9103
imp 9104 82
all 9105
imp 9106 82
imp 9107 82
imp 9101 9108
imp 9109 82
* 9095 1994
s 9111
= 343 9112
imp 9113 82
all 9114
imp 9115 82
* 1 9112
+ 9117 105
= 2001 9118
imp 9119 82
all 9120
imp 9121 82
imp 9122 82
imp 9116 9123
imp 9124 82
* 321 1014
s 9126
= 162 9127
imp 9128 82
all 9129
imp 9130 82
* 1 9127
+ 9132 17
= 1021 9133
imp 9134 82
all 9135
imp 9136 82
imp 9137 82
imp 9131 9138
imp 9139 82
imp 9140 1494
imp 9141 82
imp 9142 82
imp 9125 9143
imp 9144 82
imp 9145 82
imp 9110 9146
imp 9147 82
imp 9148 82
all 9149
imp 9150 82
imp 9151 82
all 9152
imp 9153 82
imp 9154 82
all 9155
imp 9156 82
imp 9157 82
all 9158
imp 9159 82
imp 9160 960
imp 9161 82
imp 9162 82
imp 753 9163
imp 9164 82
imp 9165 82
all 9166
imp 9167 82
imp 9168 82
all 9169
imp 9170 82
imp 1148 9171
all 9172
imp 9173 82
imp 605 9174
imp 9175 82
imp 9176 82
imp 319 9177
imp 9178 82
imp 9179 82
all 9180
imp 9181 82
imp 9182 82
all 9183
imp 9184 82
imp 9185 1545
imp 5700 9186
all 9187
all 9188
imp 9092 9189
imp 9073 9190
imp 9069 9191
imp 1563 9192
all 9193
all 9194
= 343 1021
imp 9196 82
all 9197
imp 9198 82
* 120 1021
+ 9200 105
s 9201
* 9202 1990
s 9203
= 162 9204
imp 9205 82
all 9206
imp 9207 82
* 1 9204
+ 9209 17
= 2431 9210
imp 9211 82
all 9212
imp 9213 82
imp 9214 82
imp 9208 9215
imp 9216 82
* 9202 2043
s 9218
= 7 9219
imp 9220 82
all 9221
imp 9222 82
* 1 9219
+ 9224 5
= 2466 9225
imp 9226 82
all 9227
imp 9228 82
imp 9229 82
imp 9223 9230
imp 9231 82
imp 9232 1399
imp 9217 9233
imp 9199 9234
imp 1358 9235
all 9236
all 9237
all 9238
all 9239
= 883 559
imp 9241 82
all 9242
imp 9243 82
imp 9244 82
imp 557 9245
imp 9246 82
imp 9247 1420
imp 2813 9248
all 9249
all 9250
* 866 2018
+ 9252 229
s 9253
* 9254 2843
s 9255
= 274 9256
imp 9257 82
all 9258
imp 9259 82
* 1 9256
+ 9261 120
= 3251 9262
imp 9263 82
all 9264
imp 9265 82
imp 9266 82
imp 9260 9267
imp 9268 82
* 9254 2001
s 9270
= 343 9271
imp 9272 82
all 9273
imp 9274 82
* 1 9271
+ 9276 105
= 2441 9277
imp 9278 82
all 9279
imp 9280 82
imp 9281 82
imp 9275 9282
imp 9283 82
= 2048 1469
imp 9285 82
all 9286
imp 9287 82
imp 9288 82
imp 1467 9289
imp 9290 82
imp 9291 1494
imp 9292 82
imp 9293 82
imp 9284 9294
imp 9295 82
imp 9296 82
imp 9269 9297
imp 9298 82
imp 9299 82
all 9300
imp 9301 82
imp 9302 82
all 9303
imp 9304 82
imp 9305 82
all 9306
imp 9307 82
imp 9308 82
all 9309
imp 9310 82
imp 9311 960
imp 9312 82
imp 9313 82
imp 753 9314
imp 9315 82
imp 9316 82
all 9317
imp 9318 82
imp 9319 82
all 9320
imp 9321 82
imp 1148 9322
all 9323
imp 9324 82
imp 605 9325
imp 9326 82
imp 9327 82
imp 319 9328
imp 9329 82
imp 9330 82
all 9331
imp 9332 82
imp 9333 82
all 9334
imp 9335 82
imp 9336 1545
imp 5817 9337
all 9338
all 9339
imp 9251 9340
imp 1412 9341
imp 9240 9342
imp 1563 9343
all 9344
all 9345
all 9346
= 343 2048
imp 9348 82
all 9349
imp 9350 82
* 120 2048
+ 9352 105
s 9353
* 9354 2431
s 9355
= 162 9356
imp 9357 82
all 9358
imp 9359 82
* 1 9356
+ 9361 17
= 2011 9362
imp 9363 82
all 9364
imp 9365 82
imp 9366 82
imp 9360 9367
imp 9368 82
* 9354 2466
s 9370
= 7 9371
imp 9372 82
all 9373
imp 9374 82
* 1 9371
+ 9376 5
= 1990 9377
imp 9378 82
all 9379
imp 9380 82
imp 9381 82
imp 9375 9382
imp 9383 82
imp 9384 1399
imp 9369 9385
imp 9351 9386
imp 1358 9387
all 9388
all 9389
all 9390
all 9391
= 2696 17
imp 9393 82
all 9394
imp 9395 82
imp 3221 1421
all 9397
all 9398
* 873 1994
+ 9400 229
s 9401
* 9402 3251
s 9403
= 274 9404
imp 9405 82
all 9406
imp 9407 82
* 1 9404
+ 9409 120
= 3630 9410
imp 9411 82
all 9412
imp 9413 82
imp 9414 82
imp 9408 9415
imp 9416 82
* 9402 2441
s 9418
= 343 9419
imp 9420 82
all 9421
imp 9422 82
* 1 9419
+ 9424 105
= 2843 9425
imp 9426 82
all 9427
imp 9428 82
imp 9429 82
imp 9423 9430
imp 9431 82
imp 9432 1497
imp 9433 82
imp 9434 82
imp 9417 9435
imp 9436 82
imp 9437 82
all 9438
imp 9439 82
imp 9440 82
all 9441
imp 9442 82
imp 9443 82
all 9444
imp 9445 82
imp 9446 82
all 9447
imp 9448 82
imp 9449 960
imp 9450 82
imp 9451 82
imp 753 9452
imp 9453 82
imp 9454 82
all 9455
imp 9456 82
imp 9457 82
all 9458
imp 9459 82
imp 1148 9460
all 9461
imp 9462 82
imp 605 9463
imp 9464 82
imp 9465 82
imp 319 9466
imp 9467 82
imp 9468 82
all 9469
imp 9470 82
imp 9471 82
all 9472
imp 9473 82
imp 9474 1545
imp 5579 9475
all 9476
all 9477
imp 9399 9478
imp 9396 9479
imp 9392 9480
imp 1563 9481
all 9482
all 9483
all 9484
all 9485
= 343 2043
imp 9487 82
all 9488
imp 9489 82
* 120 2043
+ 9491 105
s 9492
* 9493 2011
s 9494
= 162 9495
imp 9496 82
all 9497
imp 9498 82
* 1 9495
+ 9500 17
= 2018 9501
imp 9502 82
all 9503
imp 9504 82
imp 9505 82
imp 9499 9506
imp 9507 82
* 9493 1990
s 9509
= 7 9510
imp 9511 82
all 9512
imp 9513 82
* 1 9510
+ 9515 5
= 2431 9516
imp 9517 82
all 9518
imp 9519 82
imp 9520 82
imp 9514 9521
imp 9522 82
imp 9523 1399
imp 9508 9524
imp 9490 9525
imp 1358 9526
all 9527
all 9528
all 9529
all 9530
imp 3600 1421
all 9532
all 9533
* 866 2001
+ 9535 229
s 9536
* 9537 3630
s 9538
= 274 9539
imp 9540 82
all 9541
imp 9542 82
* 1 9539
+ 9544 120
= 3985 9545
imp 9546 82
all 9547
imp 9548 82
imp 9549 82
imp 9543 9550
imp 9551 82
* 9537 2843
s 9553
= 343 9554
imp 9555 82
all 9556
imp 9557 82
* 1 9554
+ 9559 105
= 3251 9560
imp 9561 82
all 9562
imp 9563 82
imp 9564 82
imp 9558 9565
imp 9566 82
imp 9567 1497
imp 9568 82
imp 9569 82
imp 9552 9570
imp 9571 82
imp 9572 82
all 9573
imp 9574 82
imp 9575 82
all 9576
imp 9577 82
imp 9578 82
all 9579
imp 9580 82
imp 9581 82
all 9582
imp 9583 82
imp 9584 960
imp 9585 82
imp 9586 82
imp 753 9587
imp 9588 82
imp 9589 82
all 9590
imp 9591 82
imp 9592 82
all 9593
imp 9594 82
imp 1148 9595
all 9596
imp 9597 82
imp 605 9598
imp 9599 82
imp 9600 82
imp 319 9601
imp 9602 82
imp 9603 82
all 9604
imp 9605 82
imp 9606 82
all 9607
imp 9608 82
imp 9609 1545
imp 5949 9610
all 9611
all 9612
imp 9534 9613
imp 1412 9614
imp 9531 9615
imp 1563 9616
all 9617
all 9618
all 9619
all 9620
all 9621
* 1361 2018
s 9623
= 162 9624
imp 9625 82
all 9626
imp 9627 82
* 1 9624
+ 9629 17
= 1994 9630
imp 9631 82
all 9632
imp 9633 82
imp 9634 82
imp 9628 9635
imp 9636 82
* 1361 2431
s 9638
= 7 9639
imp 9640 82
all 9641
imp 9642 82
* 1 9639
+ 9644 5
= 2011 9645
imp 9646 82
all 9647
imp 9648 82
imp 9649 82
imp 9643 9650
imp 9651 82
imp 9652 1399
imp 9637 9653
imp 527 9654
imp 1358 9655
all 9656
all 9657
all 9658
all 9659
* 1431 3985
s 9661
= 274 9662
imp 9663 82
all 9664
imp 9665 82
* 1 9662
+ 9667 120
= 4239 9668
imp 9669 82
all 9670
imp 9671 82
imp 9672 82
imp 9666 9673
imp 9674 82
* 1431 3251
s 9676
= 343 9677
imp 9678 82
all 9679
imp 9680 82
* 1 9677
+ 9682 105
= 3630 9683
imp 9684 82
all 9685
imp 9686 82
imp 9687 82
imp 9681 9688
imp 9689 82
imp 9690 1497
imp 9691 82
imp 9692 82
imp 9675 9693
imp 9694 82
imp 9695 82
all 9696
imp 9697 82
imp 9698 82
all 9699
imp 9700 82
imp 9701 82
all 9702
imp 9703 82
imp 9704 82
all 9705
imp 9706 82
imp 9707 960
imp 9708 82
imp 9709 82
imp 753 9710
imp 9711 82
imp 9712 82
all 9713
imp 9714 82
imp 9715 82
all 9716
imp 9717 82
imp 1148 9718
all 9719
imp 9720 82
imp 605 9721
imp 9722 82
imp 9723 82
imp 319 9724
imp 9725 82
imp 9726 82
all 9727
imp 9728 82
imp 9729 82
all 9730
imp 9731 82
imp 9732 1545
imp 1428 9733
all 9734
all 9735
imp 1424 9736
imp 1412 9737
imp 9660 9738
imp 1563 9739
all 9740
all 9741
all 9742
all 9743
all 9744
all 9745
* 1361 1994
s 9747
= 162 9748
imp 9749 82
all 9750
imp 9751 82
* 1 9748
+ 9753 17
= 2001 9754
imp 9755 82
all 9756
imp 9757 82
imp 9758 82
imp 9752 9759
imp 9760 82
= 2018 1384
imp 9762 82
all 9763
imp 9764 82
imp 9765 82
imp 1382 9766
imp 9767 82
imp 9768 1399
imp 9761 9769
imp 527 9770
imp 1358 9771
all 9772
all 9773
all 9774
all 9775
* 1431 4239
s 9777
= 274 9778
imp 9779 82
all 9780
imp 9781 82
* 1 9778
+ 9783 120
= 4433 9784
imp 9785 82
all 9786
imp 9787 82
imp 9788 82
imp 9782 9789
imp 9790 82
= 3985 1454
imp 9792 82
all 9793
imp 9794 82
imp 9795 82
imp 1452 9796
imp 9797 82
imp 9798 1497
imp 9799 82
imp 9800 82
imp 9791 9801
imp 9802 82
imp 9803 82
all 9804
imp 9805 82
imp 9806 82
all 9807
imp 9808 82
imp 9809 82
all 9810
imp 9811 82
imp 9812 82
all 9813
imp 9814 82
imp 9815 960
imp 9816 82
imp 9817 82
imp 753 9818
imp 9819 82
imp 9820 82
all 9821
imp 9822 82
imp 9823 82
all 9824
imp 9825 82
imp 1148 9826
all 9827
imp 9828 82
imp 605 9829
imp 9830 82
imp 9831 82
imp 319 9832
imp 9833 82
imp 9834 82
all 9835
imp 9836 82
imp 9837 82
all 9838
imp 9839 82
imp 9840 1545
imp 1428 9841
all 9842
all 9843
imp 1424 9844
imp 1412 9845
imp 9776 9846
imp 1563 9847
all 9848
all 9849
all 9850
all 9851
all 9852
all 9853
all 9854
* 1361 2001
s 9856
= 162 9857
imp 9858 82
all 9859
imp 9860 82
* 1 9857
+ 9862 17
= 2441 9863
imp 9864 82
all 9865
imp 9866 82
imp 9867 82
imp 9861 9868
imp 9869 82
imp 9870 1400
imp 527 9871
imp 1358 9872
all 9873
all 9874
all 9875
all 9876
* 1431 4433
s 9878
= 274 9879
imp 9880 82
all 9881
imp 9882 82
* 1 9879
+ 9884 120
= 4592 9885
imp 9886 82
all 9887
imp 9888 82
imp 9889 82
imp 9883 9890
imp 9891 82
imp 9892 1500
imp 9893 82
imp 9894 82
all 9895
imp 9896 82
imp 9897 82
all 9898
imp 9899 82
imp 9900 82
all 9901
imp 9902 82
imp 9903 82
all 9904
imp 9905 82
imp 9906 960
imp 9907 82
imp 9908 82
imp 753 9909
imp 9910 82
imp 9911 82
all 9912
imp 9913 82
imp 9914 82
all 9915
imp 9916 82
imp 1148 9917
all 9918
imp 9919 82
imp 605 9920
imp 9921 82
imp 9922 82
imp 319 9923
imp 9924 82
imp 9925 82
all 9926
imp 9927 82
imp 9928 82
all 9929
imp 9930 82
imp 9931 1545
imp 1428 9932
all 9933
all 9934
imp 1424 9935
imp 1412 9936
imp 9877 9937
imp 1563 9938
all 9939
all 9940
all 9941
all 9942
all 9943
all 9944
all 9945
all 9946
= 2843 1369
imp 9948 82
all 9949
imp 9950 82
imp 9951 82
imp 1367 9952
imp 9953 82
imp 9954 1400
imp 527 9955
imp 1358 9956
all 9957
all 9958
all 9959
all 9960
= 4736 1439
imp 9962 82
all 9963
imp 9964 82
imp 9965 82
imp 1437 9966
imp 9967 82
imp 9968 1500
imp 9969 82
imp 9970 82
all 9971
imp 9972 82
imp 9973 82
all 9974
imp 9975 82
imp 9976 82
all 9977
imp 9978 82
imp 9979 82
all 9980
imp 9981 82
imp 9982 960
imp 9983 82
imp 9984 82
imp 753 9985
imp 9986 82
imp 9987 82
all 9988
imp 9989 82
imp 9990 82
all 9991
imp 9992 82
imp 1148 9993
all 9994
imp 9995 82
imp 605 9996
imp 9997 82
imp 9998 82
imp 319 9999
imp 10000 82
imp 10001 82
all 10002
imp 10003 82
imp 10004 82
all 10005
imp 10006 82
imp 10007 1545
imp 1428 10008
all 10009
all 10010
imp 1424 10011
imp 1412 10012
imp 9961 10013
imp 1563 10014
all 10015
all 10016
all 10017
all 10018
all 10019
all 10020
all 10021
all 10022
all 10023
spec 1574 873 4963
spec 10024 866 10025
spec 9947 845 10026
spec 9855 890 10027
spec 9746 900 10028
spec 9622 5 10029
spec 9486 229 10030
spec 9347 365 10031
spec 9195 337 10032
spec 9024 883 10033
spec 8840 391 10034
mp 1563 10035 4963
mp 8657 10036 4963
mp 3520 10037 4963
mp 8606 10038 4963
spec 8583 900 10039
spec 8475 1 10040
spec 85 900 4963
mp 8389 10041 10042
mp 5638 10043 4963
mp 8383 8385 10044
subst 166 8253 3131 8379 10045
intro 10046
imp 765 8468
imp 8706 10048
imp 6118 8533
imp 10050 82
imp 10051 82
imp 6103 10052
imp 10053 82
imp 10054 82
all 10055
imp 10056 82
imp 10057 82
all 10058
imp 10059 82
imp 10060 82
all 10061
imp 10062 82
imp 10063 82
all 10064
imp 10065 82
imp 10066 960
imp 10067 82
imp 10068 82
imp 753 10069
imp 10070 82
imp 10071 82
all 10072
imp 10073 82
imp 10074 82
all 10075
imp 10076 82
imp 6085 10077
all 10078
imp 10079 82
imp 6081 10080
imp 10081 82
imp 10082 82
imp 319 10083
imp 10084 82
imp 10085 82
all 10086
imp 10087 82
imp 10088 82
all 10089
imp 10090 82
imp 1969 10091
imp 4198 10092
all 10093
spec 10094 5 4963
spec 10049 1 10095
mp 3520 10096 4963
mp 248 10097 4963
mp 5638 10047 10098
intro 10099
intro 10100
gen 10101
gen 10102
mp 8123 8252 10103
+ 1925 1
* 3222 275
s 10106
= 10105 10107
imp 10108 82
all 10109
imp 10110 82
* 1 10107
+ 10112 866
= 365 10113
imp 10114 82
all 10115
imp 10116 82
imp 10117 82
imp 10111 10118
imp 10119 82
= 343 3956
imp 10121 82
all 10122
imp 10123 82
+ 3602 17
= 1 10125
imp 10126 82
imp 10124 10127
imp 10128 82
imp 1924 10129
imp 1909 10130
imp 1897 10131
imp 4325 10132
all 10133
all 10134
all 10135
all 10136
imp 10137 82
imp 10120 10138
imp 10139 82
imp 10140 82
imp 1860 10141
imp 10142 82
= 162 2466
imp 10144 82
all 10145
imp 10146 82
s 1990
* 10148 5
s 10149
= 343 10150
imp 10151 82
all 10152
imp 10153 82
* 1 10150
+ 10155 105
= 17 10156
imp 10157 82
all 10158
imp 10159 82
imp 10160 82
imp 10154 10161
imp 10162 82
= 7 2431
imp 10164 82
all 10165
imp 10166 82
* 337 2843
+ 10168 229
s 10169
* 10170 4239
s 10171
= 274 10172
imp 10173 82
all 10174
imp 10175 82
* 1 10172
+ 10177 120
= 4433 10178
imp 10179 82
all 10180
imp 10181 82
imp 10182 82
imp 10176 10183
imp 10184 82
* 10170 3630
s 10186
= 343 10187
imp 10188 82
all 10189
imp 10190 82
* 1 10187
+ 10192 105
= 3985 10193
imp 10194 82
all 10195
imp 10196 82
imp 10197 82
imp 10191 10198
imp 10199 82
= 25 2001
imp 10201 82
all 10202
imp 10203 82
= 8 1994
imp 10204 10205
+ 2001 1
= 10207 17
imp 10208 82
all 10209
imp 10210 82
imp 10211 176
imp 10212 82
imp 10206 10213
imp 10214 82
imp 10215 918
imp 10216 82
imp 10217 82
imp 2042 10218
imp 10219 82
imp 10220 82
imp 10200 10221
imp 10222 82
imp 10223 82
imp 10185 10224
imp 10225 82
imp 10226 82
all 10227
imp 10228 82
imp 10229 82
all 10230
imp 10231 82
imp 10232 82
all 10233
imp 10234 82
imp 10235 82
all 10236
imp 10237 82
imp 10238 960
imp 10239 82
imp 10240 82
imp 753 10241
imp 10242 82
imp 10243 82
all 10244
imp 10245 82
imp 10246 82
all 10247
imp 10248 82
imp 10167 10249
all 10250
imp 10251 82
imp 10163 10252
imp 10253 82
imp 10254 82
imp 319 10255
imp 10256 82
imp 10257 82
all 10258
imp 10259 82
imp 10260 82
all 10261
imp 10262 82
imp 1969 10263
imp 10147 10264
all 10265
all 10266
= 2112 3603
imp 10268 82
all 10269
imp 10270 82
+ 3608 484
= 17 10272
imp 10273 82
all 10274
imp 10275 82
imp 10276 82
imp 10271 10277
imp 10278 82
= 274 2431
imp 10280 82
all 10281
imp 10282 82
* 1990 2466
* 10284 2043
s 10285
= 343 10286
imp 10287 82
all 10288
imp 10289 82
* 8016 5
+ 10291 17
= 1 10292
imp 10293 82
imp 10290 10294
imp 10295 82
imp 390 10296
imp 374 10297
imp 358 10298
imp 10283 10299
all 10300
all 10301
all 10302
all 10303
imp 10304 82
imp 10279 10305
imp 10306 82
imp 10307 82
imp 319 10308
imp 10309 82
imp 10310 82
imp 10267 10311
imp 10312 82
imp 10313 82
imp 10143 10314
imp 10315 82
imp 10316 82
all 10317
imp 10318 82
imp 10319 82
all 10320
imp 10321 82
imp 10322 82
all 10323
imp 10324 82
imp 10325 82
all 10326
imp 10327 82
imp 10328 82
all 10329
imp 10330 82
imp 10331 82
all 10332
imp 10333 82
imp 10334 82
all 10335
imp 10336 82
imp 10337 82
all 10338
imp 10339 82
imp 10340 82
imp 844 10341
imp 10342 82
imp 10343 82
all 10344
imp 10345 82
= 7 337
imp 10347 82
all 10348
imp 10349 82
+ 2382 1
* 3601 275
s 10352
= 10351 10353
imp 10354 82
all 10355
imp 10356 82
* 1 10353
+ 10358 873
= 365 10359
imp 10360 82
all 10361
imp 10362 82
imp 10363 82
imp 10357 10364
imp 10365 82
= 343 7894
imp 10367 82
all 10368
imp 10369 82
+ 3957 17
= 1 10371
imp 10372 82
imp 10370 10373
imp 10374 82
imp 1924 10375
imp 1909 10376
imp 1897 10377
imp 10283 10378
all 10379
all 10380
all 10381
all 10382
imp 10383 82
imp 10366 10384
imp 10385 82
imp 10386 82
imp 1860 10387
imp 10388 82
= 162 1990
imp 10390 82
all 10391
imp 10392 82
s 2431
* 10394 5
s 10395
= 343 10396
imp 10397 82
all 10398
imp 10399 82
* 1 10396
+ 10401 105
= 17 10402
imp 10403 82
all 10404
imp 10405 82
imp 10406 82
imp 10400 10407
imp 10408 82
= 7 2011
imp 10410 82
all 10411
imp 10412 82
* 337 3251
+ 10414 229
s 10415
* 10416 4433
s 10417
= 274 10418
imp 10419 82
all 10420
imp 10421 82
* 1 10418
+ 10423 120
= 4592 10424
imp 10425 82
all 10426
imp 10427 82
imp 10428 82
imp 10422 10429
imp 10430 82
* 10416 3985
s 10432
= 343 10433
imp 10434 82
all 10435
imp 10436 82
* 1 10433
+ 10438 105
= 4239 10439
imp 10440 82
all 10441
imp 10442 82
imp 10443 82
imp 10437 10444
imp 10445 82
= 25 2441
imp 10447 82
all 10448
imp 10449 82
= 8 2001
imp 10450 10451
+ 2441 1
= 10453 17
imp 10454 82
all 10455
imp 10456 82
imp 10457 176
imp 10458 82
imp 10452 10459
imp 10460 82
imp 10461 918
imp 10462 82
imp 10463 82
imp 2042 10464
imp 10465 82
imp 10466 82
imp 10446 10467
imp 10468 82
imp 10469 82
imp 10431 10470
imp 10471 82
imp 10472 82
all 10473
imp 10474 82
imp 10475 82
all 10476
imp 10477 82
imp 10478 82
all 10479
imp 10480 82
imp 10481 82
all 10482
imp 10483 82
imp 10484 960
imp 10485 82
imp 10486 82
imp 753 10487
imp 10488 82
imp 10489 82
all 10490
imp 10491 82
imp 10492 82
all 10493
imp 10494 82
imp 10413 10495
all 10496
imp 10497 82
imp 10409 10498
imp 10499 82
imp 10500 82
imp 319 10501
imp 10502 82
imp 10503 82
all 10504
imp 10505 82
imp 10506 82
all 10507
imp 10508 82
imp 1969 10509
imp 10393 10510
all 10511
all 10512
= 2112 3958
imp 10514 82
all 10515
imp 10516 82
+ 3963 484
= 17 10518
imp 10519 82
all 10520
imp 10521 82
imp 10522 82
imp 10517 10523
imp 10524 82
= 274 2011
imp 10526 82
all 10527
imp 10528 82
* 2431 1990
* 10530 2466
s 10531
= 343 10532
imp 10533 82
all 10534
imp 10535 82
* 10286 5
+ 10537 17
= 1 10538
imp 10539 82
imp 10536 10540
imp 10541 82
imp 390 10542
imp 374 10543
imp 358 10544
imp 10529 10545
all 10546
all 10547
all 10548
all 10549
imp 10550 82
imp 10525 10551
imp 10552 82
imp 10553 82
imp 319 10554
imp 10555 82
imp 10556 82
imp 10513 10557
imp 10558 82
imp 10559 82
imp 10389 10560
imp 10561 82
imp 10562 82
all 10563
imp 10564 82
imp 10565 82
all 10566
imp 10567 82
imp 10568 82
all 10569
imp 10570 82
imp 10571 82
all 10572
imp 10573 82
imp 10574 82
all 10575
imp 10576 82
imp 10577 82
all 10578
imp 10579 82
imp 10580 82
all 10581
imp 10582 82
imp 10583 82
all 10584
imp 10585 82
imp 10586 82
imp 10350 10587
imp 10588 82
imp 10589 82
all 10590
imp 10591 82
+ 1970 1
* 3956 275
s 10594
= 10593 10595
imp 10596 82
all 10597
imp 10598 82
* 1 10595
+ 10600 849
= 365 10601
imp 10602 82
all 10603
imp 10604 82
imp 10605 82
imp 10599 10606
imp 10607 82
= 343 10148
imp 10609 82
all 10610
imp 10611 82
+ 7895 17
= 1 10613
imp 10614 82
imp 10612 10615
imp 10616 82
imp 1924 10617
imp 1909 10618
imp 1897 10619
imp 10529 10620
all 10621
all 10622
all 10623
all 10624
imp 10625 82
imp 10608 10626
imp 10627 82
imp 10628 82
imp 1860 10629
imp 10630 82
= 162 2431
imp 10632 82
all 10633
imp 10634 82
s 2011
* 10636 5
s 10637
= 343 10638
imp 10639 82
all 10640
imp 10641 82
* 1 10638
+ 10643 105
= 17 10644
imp 10645 82
all 10646
imp 10647 82
imp 10648 82
imp 10642 10649
imp 10650 82
= 7 2018
imp 10652 82
all 10653
imp 10654 82
* 337 3630
+ 10656 229
s 10657
* 10658 4592
s 10659
= 274 10660
imp 10661 82
all 10662
imp 10663 82
* 1 10660
+ 10665 120
= 4736 10666
imp 10667 82
all 10668
imp 10669 82
imp 10670 82
imp 10664 10671
imp 10672 82
* 10658 4239
s 10674
= 343 10675
imp 10676 82
all 10677
imp 10678 82
* 1 10675
+ 10680 105
= 4433 10681
imp 10682 82
all 10683
imp 10684 82
imp 10685 82
imp 10679 10686
imp 10687 82
= 25 2843
imp 10689 82
all 10690
imp 10691 82
= 8 2441
imp 10692 10693
+ 2843 1
= 10695 17
imp 10696 82
all 10697
imp 10698 82
imp 10699 176
imp 10700 82
imp 10694 10701
imp 10702 82
imp 10703 918
imp 10704 82
imp 10705 82
imp 2042 10706
imp 10707 82
imp 10708 82
imp 10688 10709
imp 10710 82
imp 10711 82
imp 10673 10712
imp 10713 82
imp 10714 82
all 10715
imp 10716 82
imp 10717 82
all 10718
imp 10719 82
imp 10720 82
all 10721
imp 10722 82
imp 10723 82
all 10724
imp 10725 82
imp 10726 960
imp 10727 82
imp 10728 82
imp 753 10729
imp 10730 82
imp 10731 82
all 10732
imp 10733 82
imp 10734 82
all 10735
imp 10736 82
imp 10655 10737
all 10738
imp 10739 82
imp 10651 10740
imp 10741 82
imp 10742 82
imp 319 10743
imp 10744 82
imp 10745 82
all 10746
imp 10747 82
imp 10748 82
all 10749
imp 10750 82
imp 1969 10751
imp 10635 10752
all 10753
all 10754
= 2112 7896
imp 10756 82
all 10757
imp 10758 82
+ 7901 484
= 17 10760
imp 10761 82
all 10762
imp 10763 82
imp 10764 82
imp 10759 10765
imp 10766 82
= 274 2018
imp 10768 82
all 10769
imp 10770 82
* 2011 2431
* 10772 1990
s 10773
= 343 10774
imp 10775 82
all 10776
imp 10777 82
* 10532 5
+ 10779 17
= 1 10780
imp 10781 82
imp 10778 10782
imp 10783 82
imp 390 10784
imp 374 10785
imp 358 10786
imp 10771 10787
all 10788
all 10789
all 10790
all 10791
imp 10792 82
imp 10767 10793
imp 10794 82
imp 10795 82
imp 319 10796
imp 10797 82
imp 10798 82
imp 10755 10799
imp 10800 82
imp 10801 82
imp 10631 10802
imp 10803 82
imp 10804 82
all 10805
imp 10806 82
imp 10807 82
all 10808
imp 10809 82
imp 10810 82
all 10811
imp 10812 82
imp 10813 82
all 10814
imp 10815 82
imp 10816 82
all 10817
imp 10818 82
imp 10819 82
all 10820
imp 10821 82
imp 10822 82
all 10823
imp 10824 82
imp 10825 82
all 10826
imp 10827 82
imp 10828 82
imp 1010 10829
imp 10830 82
imp 10831 82
all 10832
imp 10833 82
spec 10832 1 4963
* 5 2133
s 10836
+ 10837 1
= 10838 255
imp 10839 82
all 10840
imp 10841 82
+ 260 10836
= 120 10843
imp 10844 82
all 10845
imp 10846 82
imp 10847 82
imp 10842 10848
imp 10849 82
imp 248 10850
imp 2813 10851
all 10852
all 10853
= 5300 2935
imp 10855 82
all 10856
imp 10857 82
+ 2940 900
= 17 10859
imp 10860 82
all 10861
imp 10862 82
imp 10863 82
imp 10858 10864
imp 10865 82
imp 10866 82
imp 10854 10867
imp 10868 82
imp 10869 82
imp 228 10870
imp 10871 82
imp 10872 82
all 10873
imp 10874 82
imp 10875 82
all 10876
imp 10877 82
* 1925 105
s 10879
= 162 10880
imp 10881 82
all 10882
imp 10883 82
* 1 10880
+ 10885 17
= 120 10886
imp 10887 82
all 10888
imp 10889 82
imp 10890 82
imp 10884 10891
imp 10892 82
imp 1632 2564
imp 1617 10894
imp 1324 10895
imp 2551 10896
all 10897
all 10898
all 10899
all 10900
imp 10901 82
imp 10893 10902
imp 10903 82
imp 10904 82
imp 1590 10905
imp 10906 82
* 5 2554
s 10908
+ 10909 1
= 10910 255
imp 10911 82
all 10912
imp 10913 82
+ 260 10908
= 120 10915
imp 10916 82
all 10917
imp 10918 82
imp 10919 82
imp 10914 10920
imp 10921 82
imp 248 10922
imp 3221 10923
all 10924
all 10925
imp 1985 82
imp 10926 10927
imp 10928 82
imp 10929 82
imp 228 10930
imp 10931 82
imp 10932 82
all 10933
imp 10934 82
imp 10935 82
all 10936
imp 10937 82
imp 10938 197
imp 10907 10939
* 206 120
s 10941
= 207 10942
imp 10943 82
all 10944
imp 10945 82
* 1 10942
+ 10947 0
= 275 10948
imp 10949 82
all 10950
imp 10951 82
imp 10952 82
imp 10946 10953
imp 10954 82
* 2382 120
s 10956
= 162 10957
imp 10958 82
all 10959
imp 10960 82
* 1 10957
+ 10962 17
= 275 10963
imp 10964 82
all 10965
imp 10966 82
imp 10967 82
imp 10961 10968
imp 10969 82
* 273 473
s 10971
= 343 10972
imp 10973 82
all 10974
imp 10975 82
* 1 10972
+ 10977 105
= 337 10978
imp 10979 82
all 10980
imp 10981 82
imp 10982 82
imp 10976 10983
imp 10984 82
= 162 479
imp 10986 82
all 10987
imp 10988 82
+ 485 17
= 484 10990
imp 10991 82
all 10992
imp 10993 82
imp 10994 82
imp 10989 10995
imp 10996 82
* 375 249
s 10998
= 7 10999
imp 11000 82
all 11001
imp 11002 82
* 1 10999
+ 11004 5
= 484 11005
imp 11006 82
all 11007
imp 11008 82
imp 11009 82
imp 11003 11010
imp 11011 82
imp 11012 2965
imp 10997 11013
imp 10985 11014
imp 2952 11015
all 11016
all 11017
all 11018
all 11019
imp 11020 82
imp 10970 11021
imp 11022 82
imp 11023 82
imp 10955 11024
imp 11025 82
* 5 2955
s 11027
+ 11028 1
= 11029 255
imp 11030 82
all 11031
imp 11032 82
+ 260 11027
= 120 11034
imp 11035 82
all 11036
imp 11037 82
imp 11038 82
imp 11033 11039
imp 11040 82
imp 248 11041
imp 3600 11042
all 11043
all 11044
imp 2426 82
imp 11045 11046
imp 11047 82
imp 11048 82
imp 228 11049
imp 11050 82
imp 11051 82
all 11052
imp 11053 82
imp 11054 82
all 11055
imp 11056 82
imp 11057 197
imp 11026 11058
all 11059
= 365 1583
imp 11061 82
all 11062
imp 11063 82
imp 11064 82
imp 1581 11065
imp 11066 82
* 1970 105
s 11068
= 162 11069
imp 11070 82
all 11071
imp 11072 82
* 1 11069
+ 11074 17
= 365 11075
imp 11076 82
all 11077
imp 11078 82
imp 11079 82
imp 11073 11080
imp 11081 82
= 473 1610
imp 11083 82
all 11084
imp 11085 82
imp 11086 82
imp 1609 11087
imp 11088 82
= 473 1625
imp 11090 82
all 11091
imp 11092 82
imp 11093 82
imp 1623 11094
imp 11095 82
imp 11096 3371
imp 11089 11097
imp 1897 11098
imp 3358 11099
all 11100
all 11101
all 11102
all 11103
imp 11104 82
imp 11082 11105
imp 11106 82
imp 11107 82
imp 11067 11108
imp 11109 82
* 5 3361
s 11111
+ 11112 1
= 11113 255
imp 11114 82
all 11115
imp 11116 82
+ 260 11111
= 120 11118
imp 11119 82
all 11120
imp 11121 82
imp 11122 82
imp 11117 11123
imp 11124 82
imp 248 11125
imp 3955 11126
all 11127
all 11128
imp 2829 82
imp 11129 11130
imp 11131 82
imp 11132 82
imp 228 11133
imp 11134 82
imp 11135 82
all 11136
imp 11137 82
imp 11138 82
all 11139
imp 11140 82
imp 11141 197
imp 11110 11142
all 11143
all 11144
* 2411 105
s 11146
= 162 11147
imp 11148 82
all 11149
imp 11150 82
* 1 11147
+ 11152 17
= 120 11153
imp 11154 82
all 11155
imp 11156 82
imp 11157 82
imp 11151 11158
imp 11159 82
* 273 391
s 11161
= 343 11162
imp 11163 82
all 11164
imp 11165 82
* 1 11162
+ 11167 105
= 900 11168
imp 11169 82
all 11170
imp 11171 82
imp 11172 82
imp 11166 11173
imp 11174 82
imp 1632 5468
imp 1617 11176
imp 11175 11177
imp 3716 11178
all 11179
all 11180
all 11181
all 11182
imp 11183 82
imp 11160 11184
imp 11185 82
imp 11186 82
imp 1590 11187
imp 11188 82
* 5 5458
s 11190
+ 11191 1
= 11192 255
imp 11193 82
all 11194
imp 11195 82
+ 260 11190
= 120 11197
imp 11198 82
all 11199
imp 11200 82
imp 11201 82
imp 11196 11202
imp 11203 82
imp 248 11204
imp 4232 11205
all 11206
all 11207
imp 3237 82
imp 11208 11209
imp 11210 82
imp 11211 82
imp 228 11212
imp 11213 82
imp 11214 82
all 11215
imp 11216 82
imp 11217 82
all 11218
imp 11219 82
imp 11220 197
imp 11189 11221
all 11222
all 11223
all 11224
* 2814 105
s 11226
= 162 11227
imp 11228 82
all 11229
imp 11230 82
* 1 11227
+ 11232 17
= 120 11233
imp 11234 82
all 11235
imp 11236 82
imp 11237 82
imp 11231 11238
imp 11239 82
= 883 1317
imp 11241 82
all 11242
imp 11243 82
imp 11244 82
imp 1315 11245
imp 11246 82
imp 1632 7804
imp 1617 11248
imp 11247 11249
imp 4071 11250
all 11251
all 11252
all 11253
all 11254
imp 11255 82
imp 11240 11256
imp 11257 82
imp 11258 82
imp 1590 11259
imp 11260 82
* 5 7794
s 11262
+ 11263 1
= 11264 255
imp 11265 82
all 11266
imp 11267 82
+ 260 11262
= 120 11269
imp 11270 82
all 11271
imp 11272 82
imp 11273 82
imp 11268 11274
imp 11275 82
imp 248 11276
imp 10147 11277
all 11278
all 11279
imp 3616 82
imp 11280 11281
imp 11282 82
imp 11283 82
imp 228 11284
imp 11285 82
imp 11286 82
all 11287
imp 11288 82
imp 11289 82
all 11290
imp 11291 82
imp 11292 197
imp 11261 11293
all 11294
all 11295
all 11296
all 11297
* 3222 105
s 11299
= 162 11300
imp 11301 82
all 11302
imp 11303 82
* 1 11300
+ 11305 17
= 120 11306
imp 11307 82
all 11308
imp 11309 82
imp 11310 82
imp 11304 11311
imp 11312 82
imp 1632 8026
imp 1617 11314
imp 1324 11315
imp 4325 11316
all 11317
all 11318
all 11319
all 11320
imp 11321 82
imp 11313 11322
imp 11323 82
imp 11324 82
imp 1590 11325
imp 11326 82
* 5 8016
s 11328
+ 11329 1
= 11330 255
imp 11331 82
all 11332
imp 11333 82
+ 260 11328
= 120 11335
imp 11336 82
all 11337
imp 11338 82
imp 11339 82
imp 11334 11340
imp 11341 82
imp 248 11342
imp 10393 11343
all 11344
all 11345
imp 3971 82
imp 11346 11347
imp 11348 82
imp 11349 82
imp 228 11350
imp 11351 82
imp 11352 82
all 11353
imp 11354 82
imp 11355 82
all 11356
imp 11357 82
imp 11358 197
imp 11327 11359
all 11360
all 11361
all 11362
all 11363
all 11364
imp 1632 10296
imp 1617 11366
imp 1324 11367
imp 341 11368
all 11369
all 11370
all 11371
all 11372
imp 11373 82
imp 1605 11374
imp 11375 82
imp 11376 82
imp 1590 11377
imp 11378 82
* 5 10286
s 11380
+ 11381 1
= 11382 255
imp 11383 82
all 11384
imp 11385 82
+ 260 11380
= 120 11387
imp 11388 82
all 11389
imp 11390 82
imp 11391 82
imp 11386 11392
imp 11393 82
imp 248 11394
imp 1650 11395
all 11396
all 11397
imp 11398 1670
imp 11399 82
imp 11400 82
imp 228 11401
imp 11402 82
imp 11403 82
all 11404
imp 11405 82
imp 11406 82
all 11407
imp 11408 82
imp 11409 197
imp 11379 11410
all 11411
all 11412
all 11413
all 11414
all 11415
all 11416
spec 1692 8115 4963
mp 1691 11418 4963
spec 11417 890 11419
spec 11365 120 11420
spec 11298 105 11421
spec 11225 17 11422
spec 11145 5 11423
spec 11060 1 11424
spec 10940 473 11425
mp 8105 11426 4963
mp 10878 11427 4963
mp 10350 4963 11428
= 856 1890
imp 11430 82
all 11431
imp 11432 82
imp 11433 82
imp 1888 11434
imp 11435 82
imp 11436 10131
imp 4325 11437
all 11438
all 11439
all 11440
all 11441
imp 11442 82
imp 10120 11443
imp 11444 82
imp 11445 82
imp 1860 11446
imp 11447 82
= 2431 2035
imp 11449 82
all 11450
imp 11451 82
imp 11452 82
imp 2033 11453
imp 11454 82
imp 11455 10218
imp 11456 82
imp 11457 82
imp 10200 11458
imp 11459 82
imp 11460 82
imp 10185 11461
imp 11462 82
imp 11463 82
all 11464
imp 11465 82
imp 11466 82
all 11467
imp 11468 82
imp 11469 82
all 11470
imp 11471 82
imp 11472 82
all 11473
imp 11474 82
imp 11475 960
imp 11476 82
imp 11477 82
imp 753 11478
imp 11479 82
imp 11480 82
all 11481
imp 11482 82
imp 11483 82
all 11484
imp 11485 82
imp 10167 11486
all 11487
imp 11488 82
imp 10163 11489
imp 11490 82
imp 11491 82
imp 319 11492
imp 11493 82
imp 11494 82
all 11495
imp 11496 82
imp 11497 82
all 11498
imp 11499 82
imp 1969 11500
imp 10147 11501
all 11502
all 11503
+ 1749 1
= 11505 3603
imp 11506 82
all 11507
imp 11508 82
+ 3608 249
= 17 11510
imp 11511 82
all 11512
imp 11513 82
imp 11514 82
imp 11509 11515
imp 11516 82
imp 11517 10305
imp 11518 82
imp 11519 82
imp 319 11520
imp 11521 82
imp 11522 82
imp 11504 11523
imp 11524 82
imp 11525 82
imp 11448 11526
imp 11527 82
imp 11528 82
all 11529
imp 11530 82
imp 11531 82
all 11532
imp 11533 82
imp 11534 82
all 11535
imp 11536 82
imp 11537 82
all 11538
imp 11539 82
imp 11540 82
all 11541
imp 11542 82
imp 11543 82
all 11544
imp 11545 82
imp 11546 82
all 11547
imp 11548 82
spec 10584 249 4963
* 273 873
s 11551
= 343 11552
imp 11553 82
all 11554
imp 11555 82
* 1 11552
+ 11557 105
= 849 11558
imp 11559 82
all 11560
imp 11561 82
imp 11562 82
imp 11556 11563
imp 11564 82
imp 11565 7881
imp 4071 11566
all 11567
all 11568
all 11569
all 11570
imp 11571 82
imp 7870 11572
imp 11573 82
imp 11574 82
imp 1860 11575
imp 11576 82
* 321 2466
s 11578
= 162 11579
imp 11580 82
all 11581
imp 11582 82
* 1 11579
+ 11584 17
= 1990 11585
imp 11586 82
all 11587
imp 11588 82
imp 11589 82
imp 11583 11590
imp 11591 82
imp 11592 7964
imp 11593 82
imp 11594 82
imp 7946 11595
imp 11596 82
imp 11597 82
imp 7931 11598
imp 11599 82
imp 11600 82
all 11601
imp 11602 82
imp 11603 82
all 11604
imp 11605 82
imp 11606 82
all 11607
imp 11608 82
imp 11609 82
all 11610
imp 11611 82
imp 11612 960
imp 11613 82
imp 11614 82
imp 753 11615
imp 11616 82
imp 11617 82
all 11618
imp 11619 82
imp 11620 82
all 11621
imp 11622 82
imp 7913 11623
all 11624
imp 11625 82
imp 7909 11626
imp 11627 82
imp 11628 82
imp 319 11629
imp 11630 82
imp 11631 82
all 11632
imp 11633 82
imp 11634 82
all 11635
imp 11636 82
imp 1969 11637
imp 4232 11638
all 11639
all 11640
= 2696 3224
imp 11642 82
all 11643
imp 11644 82
+ 3229 229
= 17 11646
imp 11647 82
all 11648
imp 11649 82
imp 11650 82
imp 11645 11651
imp 11652 82
imp 11653 8035
imp 11654 82
imp 11655 82
imp 319 11656
imp 11657 82
imp 11658 82
imp 11641 11659
imp 11660 82
imp 11661 82
imp 11577 11662
imp 11663 82
imp 11664 82
all 11665
imp 11666 82
imp 11667 82
all 11668
imp 11669 82
imp 11670 82
all 11671
imp 11672 82
imp 11673 82
all 11674
imp 11675 82
imp 11676 82
all 11677
imp 11678 82
imp 11679 82
all 11680
imp 11681 82
spec 11547 229 4963
= 391 1853
imp 11684 82
all 11685
imp 11686 82
imp 11687 82
imp 1851 11688
imp 11689 82
= 391 7694
imp 11691 82
all 11692
imp 11693 82
imp 11694 82
imp 7693 11695
imp 11696 82
* 273 866
s 11698
= 343 11699
imp 11700 82
all 11701
imp 11702 82
* 1 11699
+ 11704 105
= 873 11705
imp 11706 82
all 11707
imp 11708 82
imp 11709 82
imp 11703 11710
imp 11711 82
= 845 1902
imp 11713 82
all 11714
imp 11715 82
imp 11716 82
imp 1901 11717
imp 11718 82
= 845 1917
imp 11720 82
all 11721
imp 11722 82
imp 11723 82
imp 1915 11724
imp 11725 82
imp 11726 7710
imp 11719 11727
imp 11712 11728
imp 3716 11729
all 11730
all 11731
all 11732
all 11733
imp 11734 82
imp 11697 11735
imp 11736 82
imp 11737 82
imp 11690 11738
imp 11739 82
* 321 2043
s 11741
= 162 11742
imp 11743 82
all 11744
imp 11745 82
* 1 11742
+ 11747 17
= 2466 11748
imp 11749 82
all 11750
imp 11751 82
imp 11752 82
imp 11746 11753
imp 11754 82
imp 11755 7742
imp 11756 82
imp 11757 82
imp 4009 11758
imp 11759 82
imp 11760 82
imp 3994 11761
imp 11762 82
imp 11763 82
all 11764
imp 11765 82
imp 11766 82
all 11767
imp 11768 82
imp 11769 82
all 11770
imp 11771 82
imp 11772 82
all 11773
imp 11774 82
imp 11775 960
imp 11776 82
imp 11777 82
imp 753 11778
imp 11779 82
imp 11780 82
all 11781
imp 11782 82
imp 11783 82
all 11784
imp 11785 82
imp 3975 11786
all 11787
imp 11788 82
imp 3971 11789
imp 11790 82
imp 11791 82
imp 319 11792
imp 11793 82
imp 11794 82
all 11795
imp 11796 82
imp 11797 82
all 11798
imp 11799 82
imp 1969 11800
imp 3955 11801
all 11802
all 11803
= 1408 2816
imp 11805 82
all 11806
imp 11807 82
+ 2821 365
= 17 11809
imp 11810 82
all 11811
imp 11812 82
imp 11813 82
imp 11808 11814
imp 11815 82
imp 11816 7813
imp 11817 82
imp 11818 82
imp 319 11819
imp 11820 82
imp 11821 82
imp 11804 11822
imp 11823 82
imp 11824 82
imp 11740 11825
imp 11826 82
imp 11827 82
all 11828
imp 11829 82
imp 11830 82
all 11831
imp 11832 82
imp 11833 82
all 11834
imp 11835 82
imp 11836 82
all 11837
imp 11838 82
imp 11839 82
all 11840
imp 11841 82
spec 11680 365 4963
* 206 473
s 11844
= 207 11845
imp 11846 82
all 11847
imp 11848 82
* 1 11845
+ 11850 0
= 337 11851
imp 11852 82
all 11853
imp 11854 82
imp 11855 82
imp 11849 11856
imp 11857 82
* 1970 473
s 11859
= 5354 11860
imp 11861 82
all 11862
imp 11863 82
* 1 11860
+ 11865 883
= 337 11866
imp 11867 82
all 11868
imp 11869 82
imp 11870 82
imp 11864 11871
imp 11872 82
* 273 845
s 11874
= 343 11875
imp 11876 82
all 11877
imp 11878 82
* 1 11875
+ 11880 105
= 866 11881
imp 11882 82
all 11883
imp 11884 82
imp 11885 82
imp 11879 11886
imp 11887 82
* 273 883
s 11889
= 162 11890
imp 11891 82
all 11892
imp 11893 82
* 1 11890
+ 11895 17
= 890 11896
imp 11897 82
all 11898
imp 11899 82
imp 11900 82
imp 11894 11901
imp 11902 82
* 375 883
s 11904
= 7 11905
imp 11906 82
all 11907
imp 11908 82
* 1 11905
+ 11910 5
= 890 11911
imp 11912 82
all 11913
imp 11914 82
imp 11915 82
imp 11909 11916
imp 11917 82
imp 11918 5375
imp 11903 11919
imp 11888 11920
imp 3358 11921
all 11922
all 11923
all 11924
all 11925
imp 11926 82
imp 11873 11927
imp 11928 82
imp 11929 82
imp 11858 11930
imp 11931 82
* 321 2048
s 11933
= 162 11934
imp 11935 82
all 11936
imp 11937 82
* 1 11934
+ 11939 17
= 2043 11940
imp 11941 82
all 11942
imp 11943 82
imp 11944 82
imp 11938 11945
imp 11946 82
imp 11947 5407
imp 11948 82
imp 11949 82
imp 3654 11950
imp 11951 82
imp 11952 82
imp 3639 11953
imp 11954 82
imp 11955 82
all 11956
imp 11957 82
imp 11958 82
all 11959
imp 11960 82
imp 11961 82
all 11962
imp 11963 82
imp 11964 82
all 11965
imp 11966 82
imp 11967 960
imp 11968 82
imp 11969 82
imp 753 11970
imp 11971 82
imp 11972 82
all 11973
imp 11974 82
imp 11975 82
all 11976
imp 11977 82
imp 3620 11978
all 11979
imp 11980 82
imp 3616 11981
imp 11982 82
imp 11983 82
imp 319 11984
imp 11985 82
imp 11986 82
all 11987
imp 11988 82
imp 11989 82
all 11990
imp 11991 82
imp 1969 11992
imp 3600 11993
all 11994
all 11995
= 320 2413
imp 11997 82
all 11998
imp 11999 82
+ 2418 275
= 17 12001
imp 12002 82
all 12003
imp 12004 82
imp 12005 82
imp 12000 12006
imp 12007 82
imp 12008 5477
imp 12009 82
imp 12010 82
imp 319 12011
imp 12012 82
imp 12013 82
imp 11996 12014
imp 12015 82
imp 12016 82
imp 11932 12017
imp 12018 82
imp 12019 82
all 12020
imp 12021 82
imp 12022 82
all 12023
imp 12024 82
imp 12025 82
all 12026
imp 12027 82
imp 12028 82
all 12029
imp 12030 82
spec 11840 275 4963
* 206 484
s 12033
= 207 12034
imp 12035 82
all 12036
imp 12037 82
* 1 12034
+ 12039 0
= 473 12040
imp 12041 82
all 12042
imp 12043 82
imp 12044 82
imp 12038 12045
imp 12046 82
* 2382 484
s 12048
= 5300 12049
imp 12050 82
all 12051
imp 12052 82
* 1 12049
+ 12054 900
= 473 12055
imp 12056 82
all 12057
imp 12058 82
imp 12059 82
imp 12053 12060
imp 12061 82
* 273 890
s 12063
= 343 12064
imp 12065 82
all 12066
imp 12067 82
* 1 12064
+ 12069 105
= 845 12070
imp 12071 82
all 12072
imp 12073 82
imp 12074 82
imp 12068 12075
imp 12076 82
* 273 900
s 12078
= 162 12079
imp 12080 82
all 12081
imp 12082 82
* 1 12079
+ 12084 17
= 883 12085
imp 12086 82
all 12087
imp 12088 82
imp 12089 82
imp 12083 12090
imp 12091 82
* 375 900
s 12093
= 7 12094
imp 12095 82
all 12096
imp 12097 82
* 1 12094
+ 12099 5
= 883 12100
imp 12101 82
all 12102
imp 12103 82
imp 12104 82
imp 12098 12105
imp 12106 82
imp 12107 3203
imp 12092 12108
imp 12077 12109
imp 2952 12110
all 12111
all 12112
all 12113
all 12114
imp 12115 82
imp 12062 12116
imp 12117 82
imp 12118 82
imp 12047 12119
imp 12120 82
= 473 1962
imp 12122 82
all 12123
imp 12124 82
imp 12125 82
imp 1960 12126
imp 12127 82
* 321 1021
s 12129
= 162 12130
imp 12131 82
all 12132
imp 12133 82
* 1 12130
+ 12135 17
= 2048 12136
imp 12137 82
all 12138
imp 12139 82
imp 12140 82
imp 12134 12141
imp 12142 82
imp 12143 3293
imp 12144 82
imp 12145 82
imp 3275 12146
imp 12147 82
imp 12148 82
imp 3260 12149
imp 12150 82
imp 12151 82
all 12152
imp 12153 82
imp 12154 82
all 12155
imp 12156 82
imp 12157 82
all 12158
imp 12159 82
imp 12160 82
all 12161
imp 12162 82
imp 12163 960
imp 12164 82
imp 12165 82
imp 753 12166
imp 12167 82
imp 12168 82
all 12169
imp 12170 82
imp 12171 82
all 12172
imp 12173 82
imp 3241 12174
all 12175
imp 12176 82
imp 3237 12177
imp 12178 82
imp 12179 82
imp 319 12180
imp 12181 82
imp 12182 82
all 12183
imp 12184 82
imp 12185 82
all 12186
imp 12187 82
imp 12128 12188
imp 3221 12189
all 12190
all 12191
= 274 1972
imp 12193 82
all 12194
imp 12195 82
+ 1977 120
= 17 12197
imp 12198 82
all 12199
imp 12200 82
imp 12201 82
imp 12196 12202
imp 12203 82
= 391 351
imp 12205 82
all 12206
imp 12207 82
imp 12208 82
imp 349 12209
imp 12210 82
imp 12211 3373
imp 3358 12212
all 12213
all 12214
all 12215
all 12216
imp 12217 82
imp 12204 12218
imp 12219 82
imp 12220 82
imp 319 12221
imp 12222 82
imp 12223 82
imp 12192 12224
imp 12225 82
imp 12226 82
imp 12121 12227
imp 12228 82
imp 12229 82
all 12230
imp 12231 82
imp 12232 82
all 12233
imp 12234 82
imp 12235 82
all 12236
imp 12237 82
spec 12029 120 4963
* 206 249
s 12240
= 207 12241
imp 12242 82
all 12243
imp 12244 82
* 1 12241
+ 12246 0
= 484 12247
imp 12248 82
all 12249
imp 12250 82
imp 12251 82
imp 12245 12252
imp 12253 82
* 1925 249
s 12255
= 5250 12256
imp 12257 82
all 12258
imp 12259 82
* 1 12256
+ 12261 391
= 484 12262
imp 12263 82
all 12264
imp 12265 82
imp 12266 82
imp 12260 12267
imp 12268 82
= 343 11890
imp 12270 82
all 12271
imp 12272 82
+ 11895 105
= 890 12274
imp 12275 82
all 12276
imp 12277 82
imp 12278 82
imp 12273 12279
imp 12280 82
= 162 11162
imp 12282 82
all 12283
imp 12284 82
+ 11167 17
= 900 12286
imp 12287 82
all 12288
imp 12289 82
imp 12290 82
imp 12285 12291
imp 12292 82
* 375 391
s 12294
= 7 12295
imp 12296 82
all 12297
imp 12298 82
* 1 12295
+ 12300 5
= 900 12301
imp 12302 82
all 12303
imp 12304 82
imp 12305 82
imp 12299 12306
imp 12307 82
imp 12308 2795
imp 12293 12309
imp 12281 12310
imp 2551 12311
all 12312
all 12313
all 12314
all 12315
imp 12316 82
imp 12269 12317
imp 12318 82
imp 12319 82
imp 12254 12320
imp 12321 82
imp 9140 2885
imp 12323 82
imp 12324 82
imp 2867 12325
imp 12326 82
imp 12327 82
imp 2852 12328
imp 12329 82
imp 12330 82
all 12331
imp 12332 82
imp 12333 82
all 12334
imp 12335 82
imp 12336 82
all 12337
imp 12338 82
imp 12339 82
all 12340
imp 12341 82
imp 12342 960
imp 12343 82
imp 12344 82
imp 753 12345
imp 12346 82
imp 12347 82
all 12348
imp 12349 82
imp 12350 82
all 12351
imp 12352 82
imp 2833 12353
all 12354
imp 12355 82
imp 2829 12356
imp 12357 82
imp 12358 82
imp 319 12359
imp 12360 82
imp 12361 82
all 12362
imp 12363 82
imp 12364 82
all 12365
imp 12366 82
imp 791 12367
imp 2813 12368
all 12369
all 12370
imp 10985 2967
imp 2952 12372
all 12373
all 12374
all 12375
all 12376
imp 12377 82
imp 6081 12378
imp 12379 82
imp 12380 82
imp 319 12381
imp 12382 82
imp 12383 82
imp 12371 12384
imp 12385 82
imp 12386 82
imp 12322 12387
imp 12388 82
imp 12389 82
all 12390
imp 12391 82
imp 12392 82
all 12393
imp 12394 82
spec 12236 105 4963
* 206 229
s 12397
= 207 12398
imp 12399 82
all 12400
imp 12401 82
* 1 12398
+ 12403 0
= 249 12404
imp 12405 82
all 12406
imp 12407 82
imp 12408 82
imp 12402 12409
imp 12410 82
* 1930 229
s 12412
= 5200 12413
imp 12414 82
all 12415
imp 12416 82
* 1 12413
+ 12418 337
= 249 12419
imp 12420 82
all 12421
imp 12422 82
imp 12423 82
imp 12417 12424
imp 12425 82
= 343 12079
imp 12427 82
all 12428
imp 12429 82
+ 12084 105
= 883 12431
imp 12432 82
all 12433
imp 12434 82
imp 12435 82
imp 12430 12436
imp 12437 82
= 162 1884
imp 12439 82
all 12440
imp 12441 82
+ 1889 17
= 391 12443
imp 12444 82
all 12445
imp 12446 82
imp 12447 82
imp 12442 12448
imp 12449 82
* 375 337
s 12451
= 7 12452
imp 12453 82
all 12454
imp 12455 82
* 1 12452
+ 12457 5
= 391 12458
imp 12459 82
all 12460
imp 12461 82
imp 12462 82
imp 12456 12463
imp 12464 82
imp 12465 2392
imp 12450 12466
imp 12438 12467
imp 2130 12468
all 12469
all 12470
all 12471
all 12472
imp 12473 82
imp 12426 12474
imp 12475 82
imp 12476 82
imp 12411 12477
imp 12478 82
imp 2465 8967
imp 12480 82
imp 12481 82
imp 2450 12482
imp 12483 82
imp 12484 82
all 12485
imp 12486 82
imp 12487 82
all 12488
imp 12489 82
imp 12490 82
all 12491
imp 12492 82
imp 12493 82
all 12494
imp 12495 82
imp 12496 960
imp 12497 82
imp 12498 82
imp 753 12499
imp 12500 82
imp 12501 82
all 12502
imp 12503 82
imp 12504 82
all 12505
imp 12506 82
imp 2430 12507
all 12508
imp 12509 82
imp 2426 12510
imp 12511 82
imp 12512 82
imp 319 12513
imp 12514 82
imp 12515 82
all 12516
imp 12517 82
imp 12518 82
all 12519
imp 12520 82
imp 624 12521
imp 2410 12522
all 12523
all 12524
= 120 312
imp 12526 82
all 12527
imp 12528 82
imp 12529 82
imp 311 12530
imp 12531 82
= 162 2534
imp 12533 82
all 12534
imp 12535 82
+ 2539 17
= 120 12537
imp 12538 82
all 12539
imp 12540 82
imp 12541 82
imp 12536 12542
imp 12543 82
= 249 367
imp 12545 82
all 12546
imp 12547 82
imp 12548 82
imp 364 12549
imp 12550 82
= 249 383
imp 12552 82
all 12553
imp 12554 82
imp 12555 82
imp 381 12556
imp 12557 82
imp 12558 2564
imp 12551 12559
imp 1324 12560
imp 2551 12561
all 12562
all 12563
all 12564
all 12565
imp 12566 82
imp 12544 12567
imp 12568 82
imp 12569 82
imp 12532 12570
imp 12571 82
imp 12572 82
imp 12525 12573
imp 12574 82
imp 12575 82
imp 12479 12576
imp 12577 82
imp 12578 82
all 12579
imp 12580 82
spec 12393 17 4963
* 206 365
s 12583
= 207 12584
imp 12585 82
all 12586
imp 12587 82
* 1 12584
+ 12589 0
= 229 12590
imp 12591 82
all 12592
imp 12593 82
imp 12594 82
imp 12588 12595
imp 12596 82
* 1863 365
s 12598
= 1862 12599
imp 12600 82
all 12601
imp 12602 82
* 1 12599
+ 12604 473
= 229 12605
imp 12606 82
all 12607
imp 12608 82
imp 12609 82
imp 12603 12610
imp 12611 82
= 162 10972
imp 12613 82
all 12614
imp 12615 82
+ 10977 17
= 337 12617
imp 12618 82
all 12619
imp 12620 82
imp 12621 82
imp 12616 12622
imp 12623 82
* 375 473
s 12625
= 7 12626
imp 12627 82
all 12628
imp 12629 82
* 1 12626
+ 12631 5
= 337 12632
imp 12633 82
all 12634
imp 12635 82
imp 12636 82
imp 12630 12637
imp 12638 82
imp 12639 1936
imp 12624 12640
imp 11175 12641
imp 1882 12642
all 12643
all 12644
all 12645
all 12646
imp 12647 82
imp 12612 12648
imp 12649 82
imp 12650 82
imp 12597 12651
imp 12652 82
imp 2027 8784
imp 12654 82
imp 12655 82
imp 2010 12656
imp 12657 82
imp 12658 82
all 12659
imp 12660 82
imp 12661 82
all 12662
imp 12663 82
imp 12664 82
all 12665
imp 12666 82
imp 12667 82
all 12668
imp 12669 82
imp 12670 960
imp 12671 82
imp 12672 82
imp 753 12673
imp 12674 82
imp 12675 82
all 12676
imp 12677 82
imp 12678 82
all 12679
imp 12680 82
imp 1989 12681
all 12682
imp 12683 82
imp 1985 12684
imp 12685 82
imp 12686 82
imp 319 12687
imp 12688 82
imp 12689 82
all 12690
imp 12691 82
imp 12692 82
all 12693
imp 12694 82
imp 566 12695
imp 1954 12696
all 12697
all 12698
imp 12699 8106
imp 12700 82
imp 12701 82
imp 12653 12702
imp 12703 82
spec 12579 5 4963
mp 12653 4963 4963
mp 12699 4963 4963
mp 8105 12707 4963
intro 12708
mp 12701 12706 12709
intro 12710
mp 12704 12705 12711
intro 12712
mp 12581 12582 12713
intro 12714
mp 12395 12396 12715
intro 12716
mp 12238 12239 12717
intro 12718
mp 12031 12032 12719
intro 12720
mp 11842 11843 12721
intro 12722
mp 11682 11683 12723
intro 12724
mp 11549 11550 12725
intro 12726
mp 10586 11429 12727
intro 12728
mp 10589 10835 12729
intro 12730
mp 10834 4963 12731
intro 12732
gen 12733
mp 8107 4963 12734
intro 12735
dne 12736
mp 10592 4963 12737
intro 12738
gen 12739
mp 8110 4963 12740
intro 12741
dne 12742
mp 10346 4963 12743
intro 12744
gen 12745
mp 8113 10104 12746
intro 12747
dne 12748
mp 8076 4963 12749
intro 12750
gen 12751
mp 5644 4963 12752
intro 12753
dne 12754
mp 7854 4963 12755
intro 12756
gen 12757
mp 5647 7684 12758
intro 12759
dne 12760
intro 12761
* 991 17
s 12763
= 7 12764
imp 12765 82
all 12766
imp 12767 82
* 1 12764
+ 12769 5
= 105 12770
imp 12771 82
all 12772
imp 12773 82
imp 12774 82
imp 12768 12775
imp 12776 82
imp 523 5043
imp 508 12778
imp 493 12779
imp 3438 12780
all 12781
all 12782
all 12783
all 12784
imp 12785 82
imp 12777 12786
imp 12787 82
imp 12788 82
imp 456 12789
imp 12790 82
= 7 991
imp 12792 82
all 12793
imp 12794 82
imp 566 12795
imp 2724 12796
all 12797
all 12798
imp 12791 12799
imp 582 12800
= 120 449
imp 12802 82
all 12803
imp 12804 82
imp 12805 82
imp 447 12806
imp 12807 82
* 3152 17
s 12809
= 7 12810
imp 12811 82
all 12812
imp 12813 82
* 1 12810
+ 12815 5
= 120 12816
imp 12817 82
all 12818
imp 12819 82
imp 12820 82
imp 12814 12821
imp 12822 82
= 249 501
imp 12824 82
all 12825
imp 12826 82
imp 12827 82
imp 499 12828
imp 12829 82
= 249 516
imp 12831 82
all 12832
imp 12833 82
imp 12834 82
imp 514 12835
imp 12836 82
imp 12837 5104
imp 12830 12838
imp 1324 12839
imp 3799 12840
all 12841
all 12842
all 12843
all 12844
imp 12845 82
imp 12823 12846
imp 12847 82
imp 12848 82
imp 12808 12849
imp 12850 82
= 7 3152
imp 12852 82
all 12853
imp 12854 82
imp 624 12855
imp 3129 12856
all 12857
all 12858
imp 12851 12859
imp 582 12860
all 12861
* 3543 17
s 12863
= 7 12864
imp 12865 82
all 12866
imp 12867 82
* 1 12864
+ 12869 5
= 105 12870
imp 12871 82
all 12872
imp 12873 82
imp 12874 82
imp 12868 12875
imp 12876 82
imp 523 5156
imp 508 12878
imp 10985 12879
imp 4156 12880
all 12881
all 12882
all 12883
all 12884
imp 12885 82
imp 12877 12886
imp 12887 82
imp 12888 82
imp 456 12889
imp 12890 82
= 7 3543
imp 12892 82
all 12893
imp 12894 82
imp 791 12895
imp 3520 12896
all 12897
all 12898
imp 12891 12899
imp 582 12900
all 12901
all 12902
* 3898 17
s 12904
= 7 12905
imp 12906 82
all 12907
imp 12908 82
* 1 12905
+ 12910 5
= 105 12911
imp 12912 82
all 12913
imp 12914 82
imp 12915 82
imp 12909 12916
imp 12917 82
= 274 873
imp 12919 82
all 12920
imp 12921 82
= 391 486
imp 12923 82
all 12924
imp 12925 82
imp 12926 82
imp 483 12927
imp 12928 82
= 343 1930
imp 12930 82
all 12931
imp 12932 82
+ 4202 17
= 1 12934
imp 12935 82
imp 12933 12936
imp 12937 82
imp 523 12938
imp 508 12939
imp 12929 12940
imp 12922 12941
all 12942
all 12943
all 12944
all 12945
imp 12946 82
imp 12918 12947
imp 12948 82
imp 12949 82
imp 456 12950
imp 12951 82
= 473 559
imp 12953 82
all 12954
imp 12955 82
imp 12956 82
imp 557 12957
imp 12958 82
imp 12959 8602
imp 3875 12960
all 12961
all 12962
imp 12952 12963
imp 582 12964
all 12965
all 12966
all 12967
* 1863 17
s 12969
= 7 12970
imp 12971 82
all 12972
imp 12973 82
* 1 12970
+ 12975 5
= 105 12976
imp 12977 82
all 12978
imp 12979 82
imp 12980 82
imp 12974 12981
imp 12982 82
imp 523 1936
imp 508 12984
imp 493 12985
imp 1882 12986
all 12987
all 12988
all 12989
all 12990
imp 12991 82
imp 12983 12992
imp 12993 82
imp 12994 82
imp 456 12995
imp 12996 82
imp 566 8725
imp 4198 12998
all 12999
all 13000
imp 12997 13001
imp 582 13002
all 13003
all 13004
all 13005
all 13006
imp 523 2392
imp 508 13008
imp 493 13009
imp 477 13010
all 13011
all 13012
all 13013
all 13014
imp 13015 82
imp 472 13016
imp 13017 82
imp 13018 82
imp 456 13019
imp 13020 82
imp 566 8908
imp 551 13022
all 13023
all 13024
imp 13021 13025
imp 582 13026
all 13027
all 13028
all 13029
all 13030
all 13031
spec 589 321 4963
spec 13032 484 13033
spec 13007 105 13034
spec 12968 17 13035
spec 12903 5 13036
spec 12862 1 13037
spec 12801 120 13038
mp 582 13039 4963
mp 5023 13040 4963
mp 5526 12762 13041
mp 5518 4963 13042
intro 13043
gen 13044
mp 5025 4963 13045
intro 13046
dne 13047
mp 5349 4963 13048
intro 13049
gen 13050
mp 5028 4963 13051
intro 13052
dne 13053
mp 5299 4963 13054
intro 13055
gen 13056
mp 5031 4963 13057
intro 13058
dne 13059
mp 5249 4963 13060
intro 13061
gen 13062
mp 5034 5199 13063
intro 13064
dne 13065
intro 13066
intro 13067
intro 13068
intro 13069
intro 13070
intro 13071
intro 13072
intro 13073
intro 13074
intro 13075
intro 13076
gen 13077
gen 13078
gen 13079
gen 13080
gen 13081
gen 13082
gen 13083
gen 13084
gen 13085
gen 13086
gen 13087
mp 2218 5000 13088
intro 13089
spec 1690 1 4963
intro 13091
gen 13092
mp 1693 13090 13093
intro 13094
= 274 229
imp 13096 82
all 13097
imp 13098 82
* 2632 890
s 13100
= 162 13101
imp 13102 82
all 13103
imp 13104 82
* 1 13101
+ 13106 17
= 845 13107
imp 13108 82
all 13109
imp 13110 82
imp 13111 82
imp 13105 13112
imp 13113 82
* 2632 900
s 13115
= 7 13116
imp 13117 82
all 13118
imp 13119 82
* 1 13116
+ 13121 5
= 883 13122
imp 13123 82
all 13124
imp 13125 82
imp 13126 82
imp 13120 13127
imp 13128 82
imp 13129 1399
imp 13114 13130
imp 395 13131
imp 13099 13132
all 13133
all 13134
all 13135
all 13136
= 2696 105
imp 13138 82
all 13139
imp 13140 82
= 7 457
imp 13142 82
all 13143
imp 13144 82
imp 624 13145
imp 1748 13146
all 13147
all 13148
= 25 473
imp 13150 82
all 13151
imp 13152 82
* 873 849
+ 13154 229
s 13155
* 13156 1021
s 13157
= 274 13158
imp 13159 82
all 13160
imp 13161 82
* 1 13158
+ 13163 120
= 2048 13164
imp 13165 82
all 13166
imp 13167 82
imp 13168 82
imp 13162 13169
imp 13170 82
* 13156 856
s 13172
= 343 13173
imp 13174 82
all 13175
imp 13176 82
* 1 13173
+ 13178 105
= 1014 13179
imp 13180 82
all 13181
imp 13182 82
imp 13183 82
imp 13177 13184
imp 13185 82
imp 13186 1081
imp 13187 82
imp 13188 82
imp 13171 13189
imp 13190 82
imp 13191 82
all 13192
imp 13193 82
imp 13194 82
all 13195
imp 13196 82
imp 13197 82
all 13198
imp 13199 82
imp 13200 82
all 13201
imp 13202 82
imp 13203 960
imp 13204 82
imp 13205 82
imp 753 13206
imp 13207 82
imp 13208 82
all 13209
imp 13210 82
imp 13211 82
all 13212
imp 13213 82
imp 1148 13214
all 13215
imp 13216 82
imp 605 13217
imp 13218 82
imp 13219 82
imp 319 13220
imp 13221 82
imp 13222 82
all 13223
imp 13224 82
imp 13225 82
all 13226
imp 13227 82
* 105 365
* 17 13229
= 8 13230
imp 13231 82
all 13232
imp 13233 82
imp 13228 13234
imp 13153 13235
all 13236
all 13237
imp 13149 13238
imp 13141 13239
imp 13137 13240
* 3038 845
s 13242
= 162 13243
imp 13244 82
all 13245
imp 13246 82
* 1 13243
+ 13248 17
= 866 13249
imp 13250 82
all 13251
imp 13252 82
imp 13253 82
imp 13247 13254
imp 13255 82
* 3038 883
s 13257
= 7 13258
imp 13259 82
all 13260
imp 13261 82
* 1 13258
+ 13263 5
= 890 13264
imp 13265 82
all 13266
imp 13267 82
imp 13268 82
imp 13262 13269
imp 13270 82
imp 13271 1399
imp 13256 13272
imp 3035 13273
imp 1358 13274
all 13275
all 13276
all 13277
all 13278
= 11505 17
imp 13280 82
all 13281
imp 13282 82
= 7 321
imp 13284 82
all 13285
imp 13286 82
imp 791 13287
imp 1650 13288
all 13289
all 13290
= 25 337
imp 13292 82
all 13293
imp 13294 82
* 849 856
+ 13296 229
s 13297
* 13298 2048
s 13299
= 274 13300
imp 13301 82
all 13302
imp 13303 82
* 1 13300
+ 13305 120
= 2043 13306
imp 13307 82
all 13308
imp 13309 82
imp 13310 82
imp 13304 13311
imp 13312 82
* 13298 1014
s 13314
= 343 13315
imp 13316 82
all 13317
imp 13318 82
* 1 13315
+ 13320 105
= 1021 13321
imp 13322 82
all 13323
imp 13324 82
imp 13325 82
imp 13319 13326
imp 13327 82
= 8 890
imp 8479 13329
+ 845 1
= 13331 17
imp 13332 82
all 13333
imp 13334 82
imp 13335 176
imp 13336 82
imp 13330 13337
imp 13338 82
imp 13339 918
imp 13340 82
imp 13341 82
imp 5945 13342
imp 13343 82
imp 13344 82
imp 13328 13345
imp 13346 82
imp 13347 82
imp 13313 13348
imp 13349 82
imp 13350 82
all 13351
imp 13352 82
imp 13353 82
all 13354
imp 13355 82
imp 13356 82
all 13357
imp 13358 82
imp 13359 82
all 13360
imp 13361 82
imp 13362 960
imp 13363 82
imp 13364 82
imp 753 13365
imp 13366 82
imp 13367 82
all 13368
imp 13369 82
imp 13370 82
all 13371
imp 13372 82
imp 1148 13373
all 13374
imp 13375 82
imp 605 13376
imp 13377 82
imp 13378 82
imp 319 13379
imp 13380 82
imp 13381 82
all 13382
imp 13383 82
imp 13384 82
all 13385
imp 13386 82
* 105 229
* 17 13388
= 8 13389
imp 13390 82
all 13391
imp 13392 82
imp 13387 13393
imp 13295 13394
all 13395
all 13396
imp 13291 13397
imp 13283 13398
imp 13279 13399
all 13400
* 3445 866
s 13402
= 162 13403
imp 13404 82
all 13405
imp 13406 82
* 1 13403
+ 13408 17
= 873 13409
imp 13410 82
all 13411
imp 13412 82
imp 13413 82
imp 13407 13414
imp 13415 82
* 3445 890
s 13417
= 7 13418
imp 13419 82
all 13420
imp 13421 82
* 1 13418
+ 13423 5
= 845 13424
imp 13425 82
all 13426
imp 13427 82
imp 13428 82
imp 13422 13429
imp 13430 82
imp 13431 1399
imp 13416 13432
imp 3442 13433
imp 1358 13434
all 13435
all 13436
all 13437
all 13438
= 2112 17
imp 13440 82
all 13441
imp 13442 82
imp 8598 1420
imp 2313 13444
all 13445
all 13446
* 856 1014
+ 13448 229
s 13449
* 13450 2043
s 13451
= 274 13452
imp 13453 82
all 13454
imp 13455 82
* 1 13452
+ 13457 120
= 2466 13458
imp 13459 82
all 13460
imp 13461 82
imp 13462 82
imp 13456 13463
imp 13464 82
* 13450 1021
s 13466
= 343 13467
imp 13468 82
all 13469
imp 13470 82
* 1 13467
+ 13472 105
= 2048 13473
imp 13474 82
all 13475
imp 13476 82
imp 13477 82
imp 13471 13478
imp 13479 82
imp 2042 1494
imp 13481 82
imp 13482 82
imp 13480 13483
imp 13484 82
imp 13485 82
imp 13465 13486
imp 13487 82
imp 13488 82
all 13489
imp 13490 82
imp 13491 82
all 13492
imp 13493 82
imp 13494 82
all 13495
imp 13496 82
imp 13497 82
all 13498
imp 13499 82
imp 13500 960
imp 13501 82
imp 13502 82
imp 753 13503
imp 13504 82
imp 13505 82
all 13506
imp 13507 82
imp 13508 82
all 13509
imp 13510 82
imp 1148 13511
all 13512
imp 13513 82
imp 605 13514
imp 13515 82
imp 13516 82
imp 319 13517
imp 13518 82
imp 13519 82
all 13520
imp 13521 82
imp 13522 82
all 13523
imp 13524 82
imp 13525 1545
imp 1200 13526
all 13527
all 13528
imp 13447 13529
imp 13443 13530
imp 13439 13531
all 13532
all 13533
* 3806 873
s 13535
= 162 13536
imp 13537 82
all 13538
imp 13539 82
* 1 13536
+ 13541 17
= 849 13542
imp 13543 82
all 13544
imp 13545 82
imp 13546 82
imp 13540 13547
imp 13548 82
* 3806 845
s 13550
= 7 13551
imp 13552 82
all 13553
imp 13554 82
* 1 13551
+ 13556 5
= 866 13557
imp 13558 82
all 13559
imp 13560 82
imp 13561 82
imp 13555 13562
imp 13563 82
imp 13564 1399
imp 13549 13565
imp 3803 13566
imp 1358 13567
all 13568
all 13569
all 13570
all 13571
= 1862 17
imp 13573 82
all 13574
imp 13575 82
= 337 559
imp 13577 82
all 13578
imp 13579 82
imp 13580 82
imp 557 13581
imp 13582 82
imp 13583 1420
imp 2724 13584
all 13585
all 13586
* 1014 1021
+ 13588 229
s 13589
* 13590 2466
s 13591
= 274 13592
imp 13593 82
all 13594
imp 13595 82
* 1 13592
+ 13597 120
= 1990 13598
imp 13599 82
all 13600
imp 13601 82
imp 13602 82
imp 13596 13603
imp 13604 82
* 13590 2048
s 13606
= 343 13607
imp 13608 82
all 13609
imp 13610 82
* 1 13607
+ 13612 105
= 2043 13613
imp 13614 82
all 13615
imp 13616 82
imp 13617 82
imp 13611 13618
imp 13619 82
= 856 1469
imp 13621 82
all 13622
imp 13623 82
imp 13624 82
imp 1467 13625
imp 13626 82
imp 13627 1494
imp 13628 82
imp 13629 82
imp 13620 13630
imp 13631 82
imp 13632 82
imp 13605 13633
imp 13634 82
imp 13635 82
all 13636
imp 13637 82
imp 13638 82
all 13639
imp 13640 82
imp 13641 82
all 13642
imp 13643 82
imp 13644 82
all 13645
imp 13646 82
imp 13647 960
imp 13648 82
imp 13649 82
imp 753 13650
imp 13651 82
imp 13652 82
all 13653
imp 13654 82
imp 13655 82
all 13656
imp 13657 82
imp 1148 13658
all 13659
imp 13660 82
imp 605 13661
imp 13662 82
imp 13663 82
imp 319 13664
imp 13665 82
imp 13666 82
all 13667
imp 13668 82
imp 13669 82
all 13670
imp 13671 82
imp 13672 1545
imp 904 13673
all 13674
all 13675
imp 13587 13676
imp 13576 13677
imp 13572 13678
all 13679
all 13680
all 13681
* 120 845
+ 13683 105
s 13684
* 13685 849
s 13686
= 162 13687
imp 13688 82
all 13689
imp 13690 82
* 1 13687
+ 13692 17
= 856 13693
imp 13694 82
all 13695
imp 13696 82
imp 13697 82
imp 13691 13698
imp 13699 82
* 13685 866
s 13701
= 7 13702
imp 13703 82
all 13704
imp 13705 82
* 1 13702
+ 13707 5
= 873 13708
imp 13709 82
all 13710
imp 13711 82
imp 13712 82
imp 13706 13713
imp 13714 82
imp 13715 1399
imp 13700 13716
imp 8706 13717
imp 1358 13718
all 13719
all 13720
all 13721
all 13722
= 5200 17
imp 13724 82
all 13725
imp 13726 82
imp 3129 1421
all 13728
all 13729
* 1021 2048
+ 13731 229
s 13732
* 13733 1990
s 13734
= 274 13735
imp 13736 82
all 13737
imp 13738 82
* 1 13735
+ 13740 120
= 2431 13741
imp 13742 82
all 13743
imp 13744 82
imp 13745 82
imp 13739 13746
imp 13747 82
* 13733 2043
s 13749
= 343 13750
imp 13751 82
all 13752
imp 13753 82
* 1 13750
+ 13755 105
= 2466 13756
imp 13757 82
all 13758
imp 13759 82
imp 13760 82
imp 13754 13761
imp 13762 82
imp 13763 1497
imp 13764 82
imp 13765 82
imp 13748 13766
imp 13767 82
imp 13768 82
all 13769
imp 13770 82
imp 13771 82
all 13772
imp 13773 82
imp 13774 82
all 13775
imp 13776 82
imp 13777 82
all 13778
imp 13779 82
imp 13780 960
imp 13781 82
imp 13782 82
imp 753 13783
imp 13784 82
imp 13785 82
all 13786
imp 13787 82
imp 13788 82
all 13789
imp 13790 82
imp 1148 13791
all 13792
imp 13793 82
imp 605 13794
imp 13795 82
imp 13796 82
imp 319 13797
imp 13798 82
imp 13799 82
all 13800
imp 13801 82
imp 13802 82
all 13803
imp 13804 82
imp 13805 1545
imp 1480 13806
all 13807
all 13808
imp 13730 13809
imp 13727 13810
imp 13723 13811
all 13812
all 13813
all 13814
all 13815
= 343 866
imp 13817 82
all 13818
imp 13819 82
* 120 866
+ 13821 105
s 13822
* 13823 856
s 13824
= 162 13825
imp 13826 82
all 13827
imp 13828 82
* 1 13825
+ 13830 17
= 1014 13831
imp 13832 82
all 13833
imp 13834 82
imp 13835 82
imp 13829 13836
imp 13837 82
* 13823 873
s 13839
= 7 13840
imp 13841 82
all 13842
imp 13843 82
* 1 13840
+ 13845 5
= 849 13846
imp 13847 82
all 13848
imp 13849 82
imp 13850 82
imp 13844 13851
imp 13852 82
imp 13853 1399
imp 13838 13854
imp 13820 13855
imp 1358 13856
all 13857
all 13858
all 13859
all 13860
imp 3520 1421
all 13862
all 13863
* 866 2043
+ 13865 229
s 13866
* 13867 2431
s 13868
= 274 13869
imp 13870 82
all 13871
imp 13872 82
* 1 13869
+ 13874 120
= 2011 13875
imp 13876 82
all 13877
imp 13878 82
imp 13879 82
imp 13873 13880
imp 13881 82
* 13867 2466
s 13883
= 343 13884
imp 13885 82
all 13886
imp 13887 82
* 1 13884
+ 13889 105
= 1990 13890
imp 13891 82
all 13892
imp 13893 82
imp 13894 82
imp 13888 13895
imp 13896 82
imp 13897 1497
imp 13898 82
imp 13899 82
imp 13882 13900
imp 13901 82
imp 13902 82
all 13903
imp 13904 82
imp 13905 82
all 13906
imp 13907 82
imp 13908 82
all 13909
imp 13910 82
imp 13911 82
all 13912
imp 13913 82
imp 13914 960
imp 13915 82
imp 13916 82
imp 753 13917
imp 13918 82
imp 13919 82
all 13920
imp 13921 82
imp 13922 82
all 13923
imp 13924 82
imp 1148 13925
all 13926
imp 13927 82
imp 605 13928
imp 13929 82
imp 13930 82
imp 319 13931
imp 13932 82
imp 13933 82
all 13934
imp 13935 82
imp 13936 82
all 13937
imp 13938 82
imp 13939 1545
imp 1064 13940
all 13941
all 13942
imp 13864 13943
imp 1412 13944
imp 13861 13945
all 13946
all 13947
all 13948
all 13949
all 13950
* 1361 1014
s 13952
= 162 13953
imp 13954 82
all 13955
imp 13956 82
* 1 13953
+ 13958 17
= 1021 13959
imp 13960 82
all 13961
imp 13962 82
imp 13963 82
imp 13957 13964
imp 13965 82
* 1361 849
s 13967
= 7 13968
imp 13969 82
all 13970
imp 13971 82
* 1 13968
+ 13973 5
= 856 13974
imp 13975 82
all 13976
imp 13977 82
imp 13978 82
imp 13972 13979
imp 13980 82
imp 13981 1399
imp 13966 13982
imp 527 13983
imp 1358 13984
all 13985
all 13986
all 13987
all 13988
* 1431 2011
s 13990
= 274 13991
imp 13992 82
all 13993
imp 13994 82
* 1 13991
+ 13996 120
= 2018 13997
imp 13998 82
all 13999
imp 14000 82
imp 14001 82
imp 13995 14002
imp 14003 82
* 1431 1990
s 14005
= 343 14006
imp 14007 82
all 14008
imp 14009 82
* 1 14006
+ 14011 105
= 2431 14012
imp 14013 82
all 14014
imp 14015 82
imp 14016 82
imp 14010 14017
imp 14018 82
imp 14019 1497
imp 14020 82
imp 14021 82
imp 14004 14022
imp 14023 82
imp 14024 82
all 14025
imp 14026 82
imp 14027 82
all 14028
imp 14029 82
imp 14030 82
all 14031
imp 14032 82
imp 14033 82
all 14034
imp 14035 82
imp 14036 960
imp 14037 82
imp 14038 82
imp 753 14039
imp 14040 82
imp 14041 82
all 14042
imp 14043 82
imp 14044 82
all 14045
imp 14046 82
imp 1148 14047
all 14048
imp 14049 82
imp 605 14050
imp 14051 82
imp 14052 82
imp 319 14053
imp 14054 82
imp 14055 82
all 14056
imp 14057 82
imp 14058 82
all 14059
imp 14060 82
imp 14061 1545
imp 1428 14062
all 14063
all 14064
imp 1424 14065
imp 1412 14066
imp 13989 14067
all 14068
all 14069
all 14070
all 14071
all 14072
all 14073
* 1361 1021
s 14075
= 162 14076
imp 14077 82
all 14078
imp 14079 82
* 1 14076
+ 14081 17
= 2048 14082
imp 14083 82
all 14084
imp 14085 82
imp 14086 82
imp 14080 14087
imp 14088 82
= 1014 1384
imp 14090 82
all 14091
imp 14092 82
imp 14093 82
imp 1382 14094
imp 14095 82
imp 14096 1399
imp 14089 14097
imp 527 14098
imp 1358 14099
all 14100
all 14101
all 14102
all 14103
* 1431 2018
s 14105
= 274 14106
imp 14107 82
all 14108
imp 14109 82
* 1 14106
+ 14111 120
= 1994 14112
imp 14113 82
all 14114
imp 14115 82
imp 14116 82
imp 14110 14117
imp 14118 82
= 2011 1454
imp 14120 82
all 14121
imp 14122 82
imp 14123 82
imp 1452 14124
imp 14125 82
imp 14126 1497
imp 14127 82
imp 14128 82
imp 14119 14129
imp 14130 82
imp 14131 82
all 14132
imp 14133 82
imp 14134 82
all 14135
imp 14136 82
imp 14137 82
all 14138
imp 14139 82
imp 14140 82
all 14141
imp 14142 82
imp 14143 960
imp 14144 82
imp 14145 82
imp 753 14146
imp 14147 82
imp 14148 82
all 14149
imp 14150 82
imp 14151 82
all 14152
imp 14153 82
imp 1148 14154
all 14155
imp 14156 82
imp 605 14157
imp 14158 82
imp 14159 82
imp 319 14160
imp 14161 82
imp 14162 82
all 14163
imp 14164 82
imp 14165 82
all 14166
imp 14167 82
imp 14168 1545
imp 1428 14169
all 14170
all 14171
imp 1424 14172
imp 1412 14173
imp 14104 14174
all 14175
all 14176
all 14177
all 14178
all 14179
all 14180
all 14181
* 1361 2048
s 14183
= 162 14184
imp 14185 82
all 14186
imp 14187 82
* 1 14184
+ 14189 17
= 2043 14190
imp 14191 82
all 14192
imp 14193 82
imp 14194 82
imp 14188 14195
imp 14196 82
imp 14197 1400
imp 527 14198
imp 1358 14199
all 14200
all 14201
all 14202
all 14203
* 1431 1994
s 14205
= 274 14206
imp 14207 82
all 14208
imp 14209 82
* 1 14206
+ 14211 120
= 2001 14212
imp 14213 82
all 14214
imp 14215 82
imp 14216 82
imp 14210 14217
imp 14218 82
imp 14219 1500
imp 14220 82
imp 14221 82
all 14222
imp 14223 82
imp 14224 82
all 14225
imp 14226 82
imp 14227 82
all 14228
imp 14229 82
imp 14230 82
all 14231
imp 14232 82
imp 14233 960
imp 14234 82
imp 14235 82
imp 753 14236
imp 14237 82
imp 14238 82
all 14239
imp 14240 82
imp 14241 82
all 14242
imp 14243 82
imp 1148 14244
all 14245
imp 14246 82
imp 605 14247
imp 14248 82
imp 14249 82
imp 319 14250
imp 14251 82
imp 14252 82
all 14253
imp 14254 82
imp 14255 82
all 14256
imp 14257 82
imp 14258 1545
imp 1428 14259
all 14260
all 14261
imp 1424 14262
imp 1412 14263
imp 14204 14264
all 14265
all 14266
all 14267
all 14268
all 14269
all 14270
all 14271
all 14272
= 2466 1369
imp 14274 82
all 14275
imp 14276 82
imp 14277 82
imp 1367 14278
imp 14279 82
imp 14280 1400
imp 527 14281
imp 1358 14282
all 14283
all 14284
all 14285
all 14286
= 2441 1439
imp 14288 82
all 14289
imp 14290 82
imp 14291 82
imp 1437 14292
imp 14293 82
imp 14294 1500
imp 14295 82
imp 14296 82
all 14297
imp 14298 82
imp 14299 82
all 14300
imp 14301 82
imp 14302 82
all 14303
imp 14304 82
imp 14305 82
all 14306
imp 14307 82
imp 14308 960
imp 14309 82
imp 14310 82
imp 753 14311
imp 14312 82
imp 14313 82
all 14314
imp 14315 82
imp 14316 82
all 14317
imp 14318 82
imp 1148 14319
all 14320
imp 14321 82
imp 605 14322
imp 14323 82
imp 14324 82
imp 319 14325
imp 14326 82
imp 14327 82
all 14328
imp 14329 82
imp 14330 82
all 14331
imp 14332 82
imp 14333 1545
imp 1428 14334
all 14335
all 14336
imp 1424 14337
imp 1412 14338
imp 14287 14339
all 14340
all 14341
all 14342
all 14343
all 14344
all 14345
all 14346
all 14347
all 14348
spec 1562 473 4963
spec 14349 484 14350
spec 14273 249 14351
spec 14182 229 14352
spec 14074 365 14353
spec 13951 275 14354
spec 13816 120 14355
spec 13682 105 14356
spec 13534 17 14357
spec 13401 5 14358
spec 13241 1 14359
intro 14360
gen 14361
gen 14362
gen 14363
gen 14364
gen 14365
gen 14366
gen 14367
gen 14368
gen 14369
gen 14370
gen 14371
mp 1575 13095 14372
intro 14373
imp 8165 5353
imp 799 14375
all 14376
all 14377
imp 523 401
imp 508 14379
imp 8183 14380
imp 1309 14381
all 14382
all 14383
all 14384
all 14385
imp 14386 82
imp 1305 14387
imp 14388 82
imp 14389 82
imp 456 14390
imp 14391 82
imp 14392 82
all 14393
imp 14394 82
imp 14395 82
all 14396
imp 14397 82
imp 14398 82
all 14399
imp 14400 82
imp 14378 14401
all 14402
imp 814 7688
imp 799 14404
all 14405
all 14406
* 391 5
+ 14408 17
= 1 14409
imp 14410 82
imp 3035 14411
imp 14412 82
imp 523 14413
imp 508 14414
imp 1324 14415
imp 1309 14416
all 14417
all 14418
all 14419
all 14420
imp 14421 82
imp 1305 14422
imp 14423 82
imp 14424 82
imp 456 14425
imp 14426 82
imp 14427 82
all 14428
imp 14429 82
imp 14430 82
all 14431
imp 14432 82
imp 14433 82
all 14434
imp 14435 82
imp 14407 14436
all 14437
all 14438
spec 1349 17 4963
spec 14439 5 14440
spec 14403 1 14441
intro 14442
gen 14443
gen 14444
gen 14445
mp 1354 14374 14446
intro 14447
* 845 866
+ 14449 229
s 14450
* 14451 856
s 14452
= 274 14453
imp 14454 82
all 14455
imp 14456 82
* 1 14453
+ 14458 120
= 1014 14459
imp 14460 82
all 14461
imp 14462 82
imp 14463 82
imp 14457 14464
imp 14465 82
* 14451 873
s 14467
= 343 14468
imp 14469 82
all 14470
imp 14471 82
* 1 14468
+ 14473 105
= 849 14474
imp 14475 82
all 14476
imp 14477 82
imp 14478 82
imp 14472 14479
imp 14480 82
imp 899 1214
imp 14482 82
imp 14483 82
imp 14481 14484
imp 14485 82
imp 14486 82
imp 14466 14487
imp 14488 82
imp 14489 82
all 14490
imp 14491 82
imp 14492 82
all 14493
imp 14494 82
imp 14495 82
all 14496
imp 14497 82
imp 14498 82
all 14499
imp 14500 82
imp 14501 960
imp 14502 82
imp 14503 82
imp 753 14504
imp 14505 82
imp 14506 82
all 14507
imp 14508 82
imp 14509 82
all 14510
imp 14511 82
imp 1148 14512
all 14513
imp 14514 82
imp 605 14515
imp 14516 82
imp 14517 82
imp 319 14518
imp 14519 82
imp 14520 82
all 14521
imp 14522 82
imp 14523 82
all 14524
imp 14525 82
imp 14526 82
all 14527
imp 14528 82
all 14529
= 845 1189
imp 14531 82
all 14532
imp 14533 82
imp 14534 82
imp 1187 14535
imp 14536 82
imp 14537 1214
imp 14538 82
imp 14539 82
imp 1461 14540
imp 14541 82
imp 14542 82
imp 1446 14543
imp 14544 82
imp 14545 82
all 14546
imp 14547 82
imp 14548 82
all 14549
imp 14550 82
imp 14551 82
all 14552
imp 14553 82
imp 14554 82
all 14555
imp 14556 82
imp 14557 960
imp 14558 82
imp 14559 82
imp 753 14560
imp 14561 82
imp 14562 82
all 14563
imp 14564 82
imp 14565 82
all 14566
imp 14567 82
imp 1148 14568
all 14569
imp 14570 82
imp 605 14571
imp 14572 82
imp 14573 82
imp 319 14574
imp 14575 82
imp 14576 82
all 14577
imp 14578 82
imp 14579 82
all 14580
imp 14581 82
imp 14582 82
all 14583
imp 14584 82
all 14585
all 14586
imp 13186 1217
imp 14588 82
imp 14589 82
imp 13171 14590
imp 14591 82
imp 14592 82
all 14593
imp 14594 82
imp 14595 82
all 14596
imp 14597 82
imp 14598 82
all 14599
imp 14600 82
imp 14601 82
all 14602
imp 14603 82
imp 14604 960
imp 14605 82
imp 14606 82
imp 753 14607
imp 14608 82
imp 14609 82
all 14610
imp 14611 82
imp 14612 82
all 14613
imp 14614 82
imp 1148 14615
all 14616
imp 14617 82
imp 605 14618
imp 14619 82
imp 14620 82
imp 319 14621
imp 14622 82
imp 14623 82
all 14624
imp 14625 82
imp 14626 82
all 14627
imp 14628 82
imp 14629 82
all 14630
imp 14631 82
all 14632
all 14633
all 14634
* 890 856
+ 14636 229
s 14637
* 14638 2048
s 14639
= 274 14640
imp 14641 82
all 14642
imp 14643 82
* 1 14640
+ 14645 120
= 2043 14646
imp 14647 82
all 14648
imp 14649 82
imp 14650 82
imp 14644 14651
imp 14652 82
* 14638 1014
s 14654
= 343 14655
imp 14656 82
all 14657
imp 14658 82
* 1 14655
+ 14660 105
= 1021 14661
imp 14662 82
all 14663
imp 14664 82
imp 14665 82
imp 14659 14666
imp 14667 82
imp 14668 1217
imp 14669 82
imp 14670 82
imp 14653 14671
imp 14672 82
imp 14673 82
all 14674
imp 14675 82
imp 14676 82
all 14677
imp 14678 82
imp 14679 82
all 14680
imp 14681 82
imp 14682 82
all 14683
imp 14684 82
imp 14685 960
imp 14686 82
imp 14687 82
imp 753 14688
imp 14689 82
imp 14690 82
all 14691
imp 14692 82
imp 14693 82
all 14694
imp 14695 82
imp 1148 14696
all 14697
imp 14698 82
imp 605 14699
imp 14700 82
imp 14701 82
imp 319 14702
imp 14703 82
imp 14704 82
all 14705
imp 14706 82
imp 14707 82
all 14708
imp 14709 82
imp 14710 82
all 14711
imp 14712 82
all 14713
all 14714
all 14715
all 14716
* 1151 2043
s 14718
= 274 14719
imp 14720 82
all 14721
imp 14722 82
* 1 14719
+ 14724 120
= 2466 14725
imp 14726 82
all 14727
imp 14728 82
imp 14729 82
imp 14723 14730
imp 14731 82
* 1151 1021
s 14733
= 343 14734
imp 14735 82
all 14736
imp 14737 82
* 1 14734
+ 14739 105
= 2048 14740
imp 14741 82
all 14742
imp 14743 82
imp 14744 82
imp 14738 14745
imp 14746 82
imp 14747 1217
imp 14748 82
imp 14749 82
imp 14732 14750
imp 14751 82
imp 14752 82
all 14753
imp 14754 82
imp 14755 82
all 14756
imp 14757 82
imp 14758 82
all 14759
imp 14760 82
imp 14761 82
all 14762
imp 14763 82
imp 14764 960
imp 14765 82
imp 14766 82
imp 753 14767
imp 14768 82
imp 14769 82
all 14770
imp 14771 82
imp 14772 82
all 14773
imp 14774 82
imp 1148 14775
all 14776
imp 14777 82
imp 605 14778
imp 14779 82
imp 14780 82
imp 319 14781
imp 14782 82
imp 14783 82
all 14784
imp 14785 82
imp 14786 82
all 14787
imp 14788 82
imp 14789 82
all 14790
imp 14791 82
all 14792
all 14793
all 14794
all 14795
all 14796
* 1151 2466
s 14798
= 274 14799
imp 14800 82
all 14801
imp 14802 82
* 1 14799
+ 14804 120
= 1990 14805
imp 14806 82
all 14807
imp 14808 82
imp 14809 82
imp 14803 14810
imp 14811 82
= 2043 1174
imp 14813 82
all 14814
imp 14815 82
imp 14816 82
imp 1172 14817
imp 14818 82
imp 14819 1217
imp 14820 82
imp 14821 82
imp 14812 14822
imp 14823 82
imp 14824 82
all 14825
imp 14826 82
imp 14827 82
all 14828
imp 14829 82
imp 14830 82
all 14831
imp 14832 82
imp 14833 82
all 14834
imp 14835 82
imp 14836 960
imp 14837 82
imp 14838 82
imp 753 14839
imp 14840 82
imp 14841 82
all 14842
imp 14843 82
imp 14844 82
all 14845
imp 14846 82
imp 1148 14847
all 14848
imp 14849 82
imp 605 14850
imp 14851 82
imp 14852 82
imp 319 14853
imp 14854 82
imp 14855 82
all 14856
imp 14857 82
imp 14858 82
all 14859
imp 14860 82
imp 14861 82
all 14862
imp 14863 82
all 14864
all 14865
all 14866
all 14867
all 14868
all 14869
* 1151 1990
s 14871
= 274 14872
imp 14873 82
all 14874
imp 14875 82
* 1 14872
+ 14877 120
= 2431 14878
imp 14879 82
all 14880
imp 14881 82
imp 14882 82
imp 14876 14883
imp 14884 82
imp 14885 1220
imp 14886 82
imp 14887 82
all 14888
imp 14889 82
imp 14890 82
all 14891
imp 14892 82
imp 14893 82
all 14894
imp 14895 82
imp 14896 82
all 14897
imp 14898 82
imp 14899 960
imp 14900 82
imp 14901 82
imp 753 14902
imp 14903 82
imp 14904 82
all 14905
imp 14906 82
imp 14907 82
all 14908
imp 14909 82
imp 1148 14910
all 14911
imp 14912 82
imp 605 14913
imp 14914 82
imp 14915 82
imp 319 14916
imp 14917 82
imp 14918 82
all 14919
imp 14920 82
imp 14921 82
all 14922
imp 14923 82
imp 14924 82
all 14925
imp 14926 82
all 14927
all 14928
all 14929
all 14930
all 14931
all 14932
all 14933
= 2011 1159
imp 14935 82
all 14936
imp 14937 82
imp 14938 82
imp 1157 14939
imp 14940 82
imp 14941 1220
imp 14942 82
imp 14943 82
all 14944
imp 14945 82
imp 14946 82
all 14947
imp 14948 82
imp 14949 82
all 14950
imp 14951 82
imp 14952 82
all 14953
imp 14954 82
imp 14955 960
imp 14956 82
imp 14957 82
imp 753 14958
imp 14959 82
imp 14960 82
all 14961
imp 14962 82
imp 14963 82
all 14964
imp 14965 82
imp 1148 14966
all 14967
imp 14968 82
imp 605 14969
imp 14970 82
imp 14971 82
imp 319 14972
imp 14973 82
imp 14974 82
all 14975
imp 14976 82
imp 14977 82
all 14978
imp 14979 82
imp 14980 82
all 14981
imp 14982 82
all 14983
all 14984
all 14985
all 14986
all 14987
all 14988
all 14989
all 14990
spec 1271 249 4963
spec 14991 229 14992
spec 14934 365 14993
spec 14870 275 14994
spec 14797 120 14995
spec 14717 105 14996
spec 14635 17 14997
spec 14587 5 14998
spec 14530 1 14999
intro 15000
gen 15001
gen 15002
gen 15003
gen 15004
gen 15005
gen 15006
gen 15007
gen 15008
gen 15009
mp 1282 14448 15010
intro 15011
= 7 161
imp 15013 82
all 15014
imp 15015 82
imp 15016 988
all 15017
= 162 276
imp 15019 82
all 15020
imp 15021 82
imp 15022 1124
all 15023
all 15024
imp 15025 82
all 15026
imp 15027 82
imp 15028 82
all 15029
imp 15030 82
imp 15018 15031
imp 1134 15032
all 15033
= 7 0
imp 15035 82
all 15036
imp 15037 82
= 343 1770
imp 15039 82
all 15040
imp 15041 82
+ 1775 105
= 17 15043
imp 15044 82
all 15045
imp 15046 82
imp 15047 82
imp 15042 15048
imp 15049 82
* 337 890
+ 15051 229
s 15052
* 15053 873
s 15054
= 274 15055
imp 15056 82
all 15057
imp 15058 82
* 1 15055
+ 15060 120
= 849 15061
imp 15062 82
all 15063
imp 15064 82
imp 15065 82
imp 15059 15066
imp 15067 82
* 15053 845
s 15069
= 343 15070
imp 15071 82
all 15072
imp 15073 82
* 1 15070
+ 15075 105
= 866 15076
imp 15077 82
all 15078
imp 15079 82
imp 15080 82
imp 15074 15081
imp 15082 82
imp 15083 1217
imp 15084 82
imp 15085 82
imp 15068 15086
imp 15087 82
imp 15088 82
all 15089
imp 15090 82
imp 15091 82
all 15092
imp 15093 82
imp 15094 82
all 15095
imp 15096 82
imp 15097 82
all 15098
imp 15099 82
imp 15100 960
imp 15101 82
imp 15102 82
imp 753 15103
imp 15104 82
imp 15105 82
all 15106
imp 15107 82
imp 15108 82
all 15109
imp 15110 82
imp 570 15111
all 15112
imp 15113 82
imp 15050 15114
imp 15115 82
imp 15116 82
imp 319 15117
imp 15118 82
imp 15119 82
all 15120
imp 15121 82
imp 15122 82
all 15123
imp 15124 82
imp 15125 82
all 15126
imp 15127 82
imp 15038 15128
all 15129
= 162 0
imp 15131 82
all 15132
imp 15133 82
= 343 2337
imp 15135 82
all 15136
imp 15137 82
+ 2342 105
= 17 15139
imp 15140 82
all 15141
imp 15142 82
imp 15143 82
imp 15138 15144
imp 15145 82
* 337 866
+ 15147 229
s 15148
* 15149 856
s 15150
= 274 15151
imp 15152 82
all 15153
imp 15154 82
* 1 15151
+ 15156 120
= 1014 15157
imp 15158 82
all 15159
imp 15160 82
imp 15161 82
imp 15155 15162
imp 15163 82
* 15149 873
s 15165
= 343 15166
imp 15167 82
all 15168
imp 15169 82
* 1 15166
+ 15171 105
= 849 15172
imp 15173 82
all 15174
imp 15175 82
imp 15176 82
imp 15170 15177
imp 15178 82
imp 15179 1497
imp 15180 82
imp 15181 82
imp 15164 15182
imp 15183 82
imp 15184 82
all 15185
imp 15186 82
imp 15187 82
all 15188
imp 15189 82
imp 15190 82
all 15191
imp 15192 82
imp 15193 82
all 15194
imp 15195 82
imp 15196 960
imp 15197 82
imp 15198 82
imp 753 15199
imp 15200 82
imp 15201 82
all 15202
imp 15203 82
imp 15204 82
all 15205
imp 15206 82
imp 10350 15207
all 15208
imp 15209 82
imp 15146 15210
imp 15211 82
imp 15212 82
imp 319 15213
imp 15214 82
imp 15215 82
all 15216
imp 15217 82
imp 15218 82
all 15219
imp 15220 82
imp 248 15221
imp 15134 15222
all 15223
all 15224
imp 15225 82
all 15226
imp 15227 82
imp 15228 82
all 15229
imp 15230 82
imp 15130 15231
ind 1134
= 0 241
imp 15234 82
all 15235
imp 15236 82
imp 15237 82
imp 239 15238
imp 15239 82
imp 15240 985
imp 15134 15241
all 15242
all 15243
imp 15244 82
all 15245
imp 15246 82
spec 15229 0 4963
* 161 0
s 15249
= 7 15250
imp 15251 82
all 15252
imp 15253 82
* 1 15250
+ 15255 5
= 0 15256
imp 15257 82
all 15258
imp 15259 82
imp 15260 82
imp 15254 15261
imp 15262 82
imp 15263 15125
imp 15134 15264
all 15265
all 15266
spec 15245 0 4963
= 162 17
imp 15269 82
all 15270
imp 15271 82
spec 174 5 4963
= 2 17
imp 15274 82
all 15275
imp 15276 82
= 343 0
imp 15278 82
all 15279
imp 15280 82
= 343 5
imp 15282 82
all 15283
imp 15284 82
imp 90 15285
imp 15281 15286
= 274 5
imp 15288 82
all 15289
imp 15290 82
imp 101 15291
imp 8889 15292
all 15293
spec 118 6 4963
spec 15294 0 15295
spec 15287 5 15296
mp 15134 15297 4963
spec 90 5 4963
mp 15277 15298 15299
mp 15272 15273 15300
intro 15301
dne 15302
intro 15303
intro 15304
gen 15305
gen 15306
mp 15267 15268 15307
intro 15308
mp 15247 15248 15309
intro 15310
intro 15311
mp 15232 15233 15312
imp 15221 82
all 15314
imp 15315 82
imp 653 15316
spec 15317 1 4963
= 25 161
imp 15319 82
all 15320
imp 15321 82
imp 114 197
imp 799 15323
= 343 17
imp 15325 82
all 15326
imp 15327 82
imp 101 15285
imp 15328 15329
all 15330
spec 118 178 4963
spec 15331 5 15332
spec 15324 6 15333
mp 307 15334 4963
spec 95 5 4963
mp 15322 15335 15336
mp 15016 15318 15337
intro 15338
gen 15339
mp 990 4963 15340
= 162 457
imp 15342 82
all 15343
imp 15344 82
= 343 3154
imp 15346 82
all 15347
imp 15348 82
+ 3159 105
= 17 15350
imp 15351 82
all 15352
imp 15353 82
imp 15354 82
imp 15349 15355
imp 15356 82
= 7 900
imp 15358 82
all 15359
imp 15360 82
* 337 849
+ 15362 229
s 15363
* 15364 1021
s 15365
= 274 15366
imp 15367 82
all 15368
imp 15369 82
* 1 15366
+ 15371 120
= 2048 15372
imp 15373 82
all 15374
imp 15375 82
imp 15376 82
imp 15370 15377
imp 15378 82
* 15364 856
s 15380
= 343 15381
imp 15382 82
all 15383
imp 15384 82
* 1 15381
+ 15386 105
= 1014 15387
imp 15388 82
all 15389
imp 15390 82
imp 15391 82
imp 15385 15392
imp 15393 82
imp 15394 13345
imp 15395 82
imp 15396 82
imp 15379 15397
imp 15398 82
imp 15399 82
all 15400
imp 15401 82
imp 15402 82
all 15403
imp 15404 82
imp 15405 82
all 15406
imp 15407 82
imp 15408 82
all 15409
imp 15410 82
imp 15411 960
imp 15412 82
imp 15413 82
imp 753 15414
imp 15415 82
imp 15416 82
all 15417
imp 15418 82
imp 15419 82
all 15420
imp 15421 82
imp 15361 15422
all 15423
imp 15424 82
imp 15357 15425
imp 15426 82
imp 15427 82
imp 319 15428
imp 15429 82
imp 15430 82
all 15431
imp 15432 82
imp 15433 82
all 15434
imp 15435 82
imp 248 15436
imp 15345 15437
all 15438
all 15439
imp 15440 82
all 15441
imp 15442 82
imp 15443 82
all 15444
imp 15445 82
= 162 321
imp 15447 82
all 15448
imp 15449 82
= 343 3545
imp 15451 82
all 15452
imp 15453 82
+ 3550 105
= 17 15455
imp 15456 82
all 15457
imp 15458 82
imp 15459 82
imp 15454 15460
imp 15461 82
= 7 883
imp 15463 82
all 15464
imp 15465 82
* 337 856
+ 15467 229
s 15468
* 15469 2048
s 15470
= 274 15471
imp 15472 82
all 15473
imp 15474 82
* 1 15471
+ 15476 120
= 2043 15477
imp 15478 82
all 15479
imp 15480 82
imp 15481 82
imp 15475 15482
imp 15483 82
* 15469 1014
s 15485
= 343 15486
imp 15487 82
all 15488
imp 15489 82
* 1 15486
+ 15491 105
= 1021 15492
imp 15493 82
all 15494
imp 15495 82
imp 15496 82
imp 15490 15497
imp 15498 82
= 8 845
imp 8733 15500
+ 866 1
= 15502 17
imp 15503 82
all 15504
imp 15505 82
imp 15506 176
imp 15507 82
imp 15501 15508
imp 15509 82
imp 15510 918
imp 15511 82
imp 15512 82
imp 2042 15513
imp 15514 82
imp 15515 82
imp 15499 15516
imp 15517 82
imp 15518 82
imp 15484 15519
imp 15520 82
imp 15521 82
all 15522
imp 15523 82
imp 15524 82
all 15525
imp 15526 82
imp 15527 82
all 15528
imp 15529 82
imp 15530 82
all 15531
imp 15532 82
imp 15533 960
imp 15534 82
imp 15535 82
imp 753 15536
imp 15537 82
imp 15538 82
all 15539
imp 15540 82
imp 15541 82
all 15542
imp 15543 82
imp 15466 15544
all 15545
imp 15546 82
imp 15462 15547
imp 15548 82
imp 15549 82
imp 319 15550
imp 15551 82
imp 15552 82
all 15553
imp 15554 82
imp 15555 82
all 15556
imp 15557 82
imp 248 15558
imp 15450 15559
all 15560
all 15561
imp 15562 82
all 15563
imp 15564 82
imp 15565 82
all 15566
imp 15567 82
* 900 866
+ 15569 229
s 15570
* 15571 856
s 15572
= 274 15573
imp 15574 82
all 15575
imp 15576 82
* 1 15573
+ 15578 120
= 1014 15579
imp 15580 82
all 15581
imp 15582 82
imp 15583 82
imp 15577 15584
imp 15585 82
* 15571 873
s 15587
= 343 15588
imp 15589 82
all 15590
imp 15591 82
* 1 15588
+ 15593 105
= 849 15594
imp 15595 82
all 15596
imp 15597 82
imp 15598 82
imp 15592 15599
imp 15600 82
imp 15601 1497
imp 15602 82
imp 15603 82
imp 15586 15604
imp 15605 82
imp 15606 82
all 15607
imp 15608 82
imp 15609 82
all 15610
imp 15611 82
imp 15612 82
all 15613
imp 15614 82
imp 15615 82
all 15616
imp 15617 82
imp 15618 960
imp 15619 82
imp 15620 82
imp 753 15621
imp 15622 82
imp 15623 82
all 15624
imp 15625 82
imp 15626 82
all 15627
imp 15628 82
imp 10350 15629
all 15630
imp 15631 82
imp 15146 15632
imp 15633 82
imp 15634 82
imp 319 15635
imp 15636 82
imp 15637 82
all 15638
imp 15639 82
imp 15640 82
all 15641
imp 15642 82
imp 15643 82
all 15644
= 343 342
imp 15646 82
all 15647
imp 15648 82
= 7 273
imp 15650 82
all 15651
imp 15652 82
imp 1123 82
all 15654
imp 15655 82
imp 15653 15656
spec 15657 17 4963
spec 85 161 4963
mp 15649 15658 15659
= 162 1749
imp 15661 82
all 15662
imp 15663 82
* 5666 2043
s 15665
= 274 15666
imp 15667 82
all 15668
imp 15669 82
* 1 15666
+ 15671 120
= 2466 15672
imp 15673 82
all 15674
imp 15675 82
imp 15676 82
imp 15670 15677
imp 15678 82
* 5666 1021
s 15680
= 343 15681
imp 15682 82
all 15683
imp 15684 82
* 1 15681
+ 15686 105
= 2048 15687
imp 15688 82
all 15689
imp 15690 82
imp 15691 82
imp 15685 15692
imp 15693 82
= 8 866
imp 8916 15695
+ 873 1
= 15697 17
imp 15698 82
all 15699
imp 15700 82
imp 15701 176
imp 15702 82
imp 15696 15703
imp 15704 82
imp 15705 918
imp 15706 82
imp 15707 82
imp 8781 15708
imp 15709 82
imp 15710 82
imp 15694 15711
imp 15712 82
imp 15713 82
imp 15679 15714
imp 15715 82
imp 15716 82
all 15717
imp 15718 82
imp 15719 82
all 15720
imp 15721 82
imp 15722 82
all 15723
imp 15724 82
imp 15725 82
all 15726
imp 15727 82
imp 15728 960
imp 15729 82
imp 15730 82
imp 753 15731
imp 15732 82
imp 15733 82
all 15734
imp 15735 82
imp 15736 82
all 15737
imp 15738 82
imp 5663 15739
all 15740
imp 15741 82
imp 5659 15742
imp 15743 82
imp 15744 82
imp 319 15745
imp 15746 82
imp 15747 82
all 15748
imp 15749 82
imp 15750 82
all 15751
imp 15752 82
imp 248 15753
imp 15664 15754
all 15755
all 15756
imp 15757 82
all 15758
imp 15759 82
imp 15760 82
all 15761
imp 15762 82
* 457 5
s 15764
= 343 15765
imp 15766 82
all 15767
imp 15768 82
* 1 15765
+ 15770 105
= 17 15771
imp 15772 82
all 15773
imp 15774 82
imp 15775 82
imp 15769 15776
imp 15777 82
imp 566 248
imp 551 15779
all 15780
all 15781
imp 15782 82
imp 15778 15783
imp 15784 82
imp 15785 82
all 15786
imp 15787 82
imp 15788 82
all 15789
= 343 323
imp 15791 82
all 15792
imp 15793 82
+ 328 105
= 17 15795
imp 15796 82
all 15797
imp 15798 82
imp 15799 82
imp 15794 15800
imp 15801 82
imp 1416 625
all 15803
all 15804
imp 15805 82
imp 15802 15806
imp 15807 82
imp 15808 82
all 15809
imp 15810 82
imp 15811 82
all 15812
imp 15813 82
imp 641 15814
imp 791 248
imp 609 15816
all 15817
all 15818
imp 15819 82
imp 605 15820
imp 15821 82
imp 15822 82
all 15823
imp 15824 82
imp 15825 82
all 15826
imp 15827 82
imp 641 15828
all 15829
= 473 617
imp 15831 82
all 15832
imp 15833 82
imp 15834 82
imp 615 15835
imp 15836 82
imp 15837 248
imp 609 15838
all 15839
all 15840
imp 15841 82
imp 605 15842
imp 15843 82
imp 15844 82
all 15845
imp 15846 82
imp 15847 82
all 15848
imp 15849 82
imp 641 15850
all 15851
all 15852
spec 645 17 4963
spec 15853 5 15854
spec 15830 105 15855
spec 15815 1 15856
mp 641 15857 4963
= 162 825
imp 15859 82
all 15860
imp 15861 82
* 5783 2466
s 15863
= 274 15864
imp 15865 82
all 15866
imp 15867 82
* 1 15864
+ 15869 120
= 1990 15870
imp 15871 82
all 15872
imp 15873 82
imp 15874 82
imp 15868 15875
imp 15876 82
* 5783 2048
s 15878
= 343 15879
imp 15880 82
all 15881
imp 15882 82
* 1 15879
+ 15884 105
= 2043 15885
imp 15886 82
all 15887
imp 15888 82
imp 15889 82
imp 15883 15890
imp 15891 82
imp 8964 5714
imp 15893 82
imp 15894 82
imp 15892 15895
imp 15896 82
imp 15897 82
imp 15877 15898
imp 15899 82
imp 15900 82
all 15901
imp 15902 82
imp 15903 82
all 15904
imp 15905 82
imp 15906 82
all 15907
imp 15908 82
imp 15909 82
all 15910
imp 15911 82
imp 15912 960
imp 15913 82
imp 15914 82
imp 753 15915
imp 15916 82
imp 15917 82
all 15918
imp 15919 82
imp 15920 82
all 15921
imp 15922 82
imp 5780 15923
all 15924
imp 15925 82
imp 5776 15926
imp 15927 82
imp 15928 82
imp 319 15929
imp 15930 82
imp 15931 82
all 15932
imp 15933 82
imp 15934 82
all 15935
imp 15936 82
imp 248 15937
imp 15862 15938
all 15939
all 15940
imp 15941 82
all 15942
imp 15943 82
imp 15944 82
all 15945
imp 15946 82
= 162 1861
imp 15948 82
all 15949
imp 15950 82
* 5545 1990
s 15952
= 274 15953
imp 15954 82
all 15955
imp 15956 82
* 1 15953
+ 15958 120
= 2431 15959
imp 15960 82
all 15961
imp 15962 82
imp 15963 82
imp 15957 15964
imp 15965 82
* 5545 2043
s 15967
= 343 15968
imp 15969 82
all 15970
imp 15971 82
* 1 15968
+ 15973 105
= 2466 15974
imp 15975 82
all 15976
imp 15977 82
imp 15978 82
imp 15972 15979
imp 15980 82
imp 9140 5831
imp 15982 82
imp 15983 82
imp 15981 15984
imp 15985 82
imp 15986 82
imp 15966 15987
imp 15988 82
imp 15989 82
all 15990
imp 15991 82
imp 15992 82
all 15993
imp 15994 82
imp 15995 82
all 15996
imp 15997 82
imp 15998 82
all 15999
imp 16000 82
imp 16001 960
imp 16002 82
imp 16003 82
imp 753 16004
imp 16005 82
imp 16006 82
all 16007
imp 16008 82
imp 16009 82
all 16010
imp 16011 82
imp 5542 16012
all 16013
imp 16014 82
imp 5538 16015
imp 16016 82
imp 16017 82
imp 319 16018
imp 16019 82
imp 16020 82
all 16021
imp 16022 82
imp 16023 82
all 16024
imp 16025 82
imp 248 16026
imp 15951 16027
all 16028
all 16029
imp 16030 82
all 16031
imp 16032 82
imp 16033 82
all 16034
imp 16035 82
= 275 241
imp 16037 82
all 16038
imp 16039 82
imp 16040 82
imp 239 16041
imp 16042 82
imp 16043 15937
imp 15862 16044
all 16045
all 16046
imp 16047 82
all 16048
imp 16049 82
spec 16034 5 4963
spec 16048 1 4963
= 5 229
imp 16053 82
= 343 484
imp 16055 82
all 16056
imp 16057 82
* 342 229
s 16059
= 7 16060
imp 16061 82
all 16062
imp 16063 82
* 1 16060
+ 16065 5
= 249 16066
imp 16067 82
all 16068
imp 16069 82
imp 16070 82
imp 16064 16071
imp 16072 82
* 6978 2466
s 16074
= 274 16075
imp 16076 82
all 16077
imp 16078 82
* 1 16075
+ 16080 120
= 1990 16081
imp 16082 82
all 16083
imp 16084 82
imp 16085 82
imp 16079 16086
imp 16087 82
* 6978 2048
s 16089
= 343 16090
imp 16091 82
all 16092
imp 16093 82
* 1 16090
+ 16095 105
= 2043 16096
imp 16097 82
all 16098
imp 16099 82
imp 16100 82
imp 16094 16101
imp 16102 82
imp 16103 15895
imp 16104 82
imp 16105 82
imp 16088 16106
imp 16107 82
imp 16108 82
all 16109
imp 16110 82
imp 16111 82
all 16112
imp 16113 82
imp 16114 82
all 16115
imp 16116 82
imp 16117 82
all 16118
imp 16119 82
imp 16120 960
imp 16121 82
imp 16122 82
imp 753 16123
imp 16124 82
imp 16125 82
all 16126
imp 16127 82
imp 16128 82
all 16129
imp 16130 82
imp 5780 16131
all 16132
imp 16133 82
imp 5776 16134
imp 16135 82
imp 16136 82
imp 319 16137
imp 16138 82
imp 16139 82
all 16140
imp 16141 82
imp 16142 82
all 16143
imp 16144 82
imp 16073 16145
imp 16058 16146
imp 791 16026
imp 1748 16148
all 16149
spec 16150 5 4963
spec 16147 1 16151
mp 551 16152 4963
imp 791 1969
imp 1748 16154
all 16155
all 16156
imp 8598 566
imp 1650 16158
all 16159
all 16160
imp 765 16073
imp 16058 16162
imp 16161 16163
imp 8721 624
imp 2313 16165
all 16166
all 16167
imp 1969 791
imp 1748 16169
imp 16168 16170
all 16171
imp 8904 791
imp 776 16173
all 16174
all 16175
imp 566 8598
imp 799 16177
imp 16176 16178
all 16179
all 16180
imp 9088 12959
imp 776 16182
all 16183
all 16184
= 249 807
imp 16186 82
all 16187
imp 16188 82
imp 16189 82
imp 805 16190
imp 16191 82
imp 16192 8721
imp 799 16193
imp 16185 16194
all 16195
all 16196
all 16197
* 161 900
s 16199
= 7 16200
imp 16201 82
all 16202
imp 16203 82
* 1 16200
+ 16205 5
= 883 16206
imp 16207 82
all 16208
imp 16209 82
imp 16210 82
imp 16204 16211
imp 16212 82
imp 16213 566
imp 776 16214
all 16215
all 16216
imp 814 8904
imp 799 16218
imp 16217 16219
all 16220
all 16221
all 16222
all 16223
= 890 784
imp 16225 82
all 16226
imp 16227 82
imp 16228 82
imp 782 16229
imp 16230 82
imp 16231 566
imp 776 16232
all 16233
all 16234
= 900 559
imp 16236 82
all 16237
imp 16238 82
imp 16239 82
imp 557 16240
imp 16241 82
imp 814 16242
imp 799 16243
imp 16235 16244
all 16245
all 16246
all 16247
all 16248
all 16249
spec 823 365 4963
spec 16250 275 16251
spec 16224 105 16252
spec 16198 17 16253
spec 16181 229 16254
spec 16172 5 16255
spec 16164 1 16256
mp 16157 16257 4963
mp 551 16258 4963
mp 248 16259 4963
mp 566 16153 16260
intro 16261
= 25 249
imp 16263 82
all 16264
imp 16265 82
= 17 1
imp 16267 82
imp 16268 15285
imp 114 16269
spec 200 5 4963
spec 16270 229 16271
= 343 6
imp 16273 82
all 16274
imp 16275 82
imp 16276 114
spec 648 5 4963
spec 16277 229 16278
mp 15664 16279 4963
mp 16266 16272 16280
mp 16054 16281 4963
mp 551 16262 16282
mp 15753 4963 16283
intro 16284
* 473 1021
+ 16286 229
s 16287
* 16288 2466
s 16289
= 274 16290
imp 16291 82
all 16292
imp 16293 82
* 1 16290
+ 16295 120
= 1990 16296
imp 16297 82
all 16298
imp 16299 82
imp 16300 82
imp 16294 16301
imp 16302 82
* 16288 2048
s 16304
= 343 16305
imp 16306 82
all 16307
imp 16308 82
* 1 16305
+ 16310 105
= 2043 16311
imp 16312 82
all 16313
imp 16314 82
imp 16315 82
imp 16309 16316
imp 16317 82
imp 16318 15895
imp 16319 82
imp 16320 82
imp 16303 16321
imp 16322 82
imp 16323 82
all 16324
imp 16325 82
imp 16326 82
all 16327
imp 16328 82
imp 16329 82
all 16330
imp 16331 82
imp 16332 82
all 16333
imp 16334 82
imp 16335 960
imp 16336 82
imp 16337 82
imp 753 16338
imp 16339 82
imp 16340 82
all 16341
imp 16342 82
imp 16343 82
all 16344
imp 16345 82
imp 5780 16346
all 16347
imp 16348 82
imp 4216 16349
imp 16350 82
imp 16351 82
imp 319 16352
imp 16353 82
imp 16354 82
all 16355
imp 16356 82
imp 16357 82
all 16358
imp 16359 82
= 1 17
refl 5
law 16362
subst 16361 5 229 4963 16363
* 873 1021
+ 16365 229
s 16366
* 16367 2466
s 16368
= 274 16369
imp 16370 82
all 16371
imp 16372 82
* 1 16369
+ 16374 120
= 1990 16375
imp 16376 82
all 16377
imp 16378 82
imp 16379 82
imp 16373 16380
imp 16381 82
* 16367 2048
s 16383
= 343 16384
imp 16385 82
all 16386
imp 16387 82
* 1 16384
+ 16389 105
= 2043 16390
imp 16391 82
all 16392
imp 16393 82
imp 16394 82
imp 16388 16395
imp 16396 82
imp 16397 15895
imp 16398 82
imp 16399 82
imp 16382 16400
imp 16401 82
imp 16402 82
all 16403
imp 16404 82
imp 16405 82
all 16406
imp 16407 82
imp 16408 82
all 16409
imp 16410 82
imp 16411 82
all 16412
imp 16413 82
imp 16414 960
imp 16415 82
imp 16416 82
imp 753 16417
imp 16418 82
imp 16419 82
all 16420
imp 16421 82
imp 16422 82
all 16423
imp 16424 82
imp 5780 16425
all 16426
imp 16427 82
imp 5776 16428
imp 16429 82
imp 16430 82
imp 319 16431
imp 16432 82
imp 16433 82
all 16434
imp 16435 82
imp 16436 82
all 16437
imp 16438 82
* 1749 105
s 16440
= 7 16441
imp 16442 82
all 16443
imp 16444 82
* 1 16441
+ 16446 5
= 120 16447
imp 16448 82
all 16449
imp 16450 82
imp 16451 82
imp 16445 16452
imp 16453 82
= 320 16441
imp 16455 82
all 16456
imp 16457 82
+ 16446 275
= 120 16459
imp 16460 82
all 16461
imp 16462 82
imp 16463 82
imp 16458 16464
imp 16465 82
* 825 120
s 16467
= 1408 16468
imp 16469 82
all 16470
imp 16471 82
* 1 16468
+ 16473 365
= 275 16474
imp 16475 82
all 16476
imp 16477 82
imp 16478 82
imp 16472 16479
imp 16480 82
= 7 16468
imp 16482 82
all 16483
imp 16484 82
+ 16473 5
= 275 16486
imp 16487 82
all 16488
imp 16489 82
imp 16490 82
imp 16485 16491
imp 16492 82
= 275 1
imp 16493 16494
imp 16481 16495
* 1861 275
s 16497
= 162 16498
imp 16499 82
all 16500
imp 16501 82
* 1 16498
+ 16503 17
= 365 16504
imp 16505 82
all 16506
imp 16507 82
imp 16508 82
imp 16502 16509
imp 16510 82
= 7 16498
imp 16512 82
all 16513
imp 16514 82
+ 16503 5
= 365 16516
imp 16517 82
all 16518
imp 16519 82
imp 16520 82
imp 16515 16521
imp 16522 82
imp 16523 97
imp 16511 16524
all 16525
* 342 365
s 16527
= 162 16528
imp 16529 82
all 16530
imp 16531 82
* 1 16528
+ 16533 17
= 229 16534
imp 16535 82
all 16536
imp 16537 82
imp 16538 82
imp 16532 16539
imp 16540 82
= 7 16528
imp 16542 82
all 16543
imp 16544 82
+ 16533 5
= 229 16546
imp 16547 82
all 16548
imp 16549 82
imp 16550 82
imp 16545 16551
imp 16552 82
imp 16553 97
imp 16541 16554
all 16555
all 16556
= 249 746
imp 16558 82
all 16559
imp 16560 82
imp 16561 82
imp 744 16562
imp 16563 82
= 249 758
imp 16565 82
all 16566
imp 16567 82
imp 16568 82
imp 757 16569
imp 16570 82
imp 16571 97
imp 16564 16572
all 16573
all 16574
all 16575
spec 771 105 4963
spec 16576 17 16577
spec 16557 229 16578
spec 16526 120 16579
spec 16496 1 16580
mp 16466 16581 4963
* 6 120
s 16583
= 162 16584
imp 16585 82
all 16586
imp 16587 82
* 1 16584
+ 16589 17
= 275 16590
imp 16591 82
all 16592
imp 16593 82
imp 16594 82
imp 16588 16595
imp 16596 82
subst 16597 5 229 4963 4963
mp 16454 16582 16598
subst 16439 120 1 16599 4963
subst 16360 229 5 16364 16600
mp 15753 4963 16601
intro 16602
mp 16054 16285 16603
intro 16604
dne 16605
intro 16606
intro 16607
gen 16608
gen 16609
mp 15757 16052 16610
intro 16611
mp 16050 16051 16612
intro 16613
intro 16614
mp 15782 4963 4963
intro 16616
intro 16617
mp 15784 4963 16618
intro 16619
dne 16620
mp 15782 16615 16621
intro 16622
mp 15778 4963 4963
intro 16624
intro 16625
mp 15784 4963 16626
intro 16627
dne 16628
mp 15778 16623 16629
intro 16630
mp 15785 16631 4963
mp 16036 4963 16632
intro 16633
gen 16634
mp 15787 4963 16635
intro 16636
dne 16637
mp 15947 4963 16638
intro 16639
gen 16640
mp 15790 15858 16641
intro 16642
dne 16643
mp 15763 4963 16644
intro 16645
gen 16646
mp 15645 15660 16647
intro 16648
dne 16649
mp 15568 4963 16650
intro 16651
gen 16652
mp 1129 4963 16653
intro 16654
dne 16655
mp 15446 4963 16656
intro 16657
gen 16658
mp 1132 15341 16659
intro 16660
dne 16661
intro 16662
intro 16663
gen 16664
mp 15034 15313 16665
intro 16666
gen 16667
gen 16668
gen 16669
gen 16670
gen 16671
gen 16672
gen 16673
gen 16674
mp 1144 15012 16675
intro 16676
imp 16073 82
all 16678
imp 791 82
all 16680
imp 16681 82
= 473 241
imp 16683 82
all 16684
imp 16685 82
imp 16686 82
imp 239 16687
imp 16688 82
imp 16689 82
all 16690
imp 16691 82
all 16692
spec 686 365 4963
spec 16693 275 16694
spec 16682 5 16695
= 162 16060
imp 16697 82
all 16698
imp 16699 82
+ 16065 17
= 249 16701
imp 16702 82
all 16703
imp 16704 82
imp 16705 82
imp 16700 16706
imp 16707 82
= 7 479
imp 16709 82
all 16710
imp 16711 82
+ 485 5
= 484 16713
imp 16714 82
all 16715
imp 16716 82
imp 16717 82
imp 16712 16718
imp 16719 82
* 342 275
s 16721
= 162 16722
imp 16723 82
all 16724
imp 16725 82
* 1 16722
+ 16727 17
= 365 16728
imp 16729 82
all 16730
imp 16731 82
imp 16732 82
imp 16726 16733
imp 16734 82
= 7 16722
imp 16736 82
all 16737
imp 16738 82
+ 16727 5
= 365 16740
imp 16741 82
all 16742
imp 16743 82
imp 16744 82
imp 16739 16745
imp 16746 82
= 7 495
imp 16748 82
all 16749
imp 16750 82
+ 500 5
= 229 16752
imp 16753 82
all 16754
imp 16755 82
imp 16756 82
imp 16751 16757
imp 16758 82
imp 16759 97
imp 508 16760
* 276 229
s 16762
= 162 16763
imp 16764 82
all 16765
imp 16766 82
* 1 16763
+ 16768 17
= 249 16769
imp 16770 82
all 16771
imp 16772 82
imp 16773 82
imp 16767 16774
imp 16775 82
= 7 16763
imp 16777 82
all 16778
imp 16779 82
+ 16768 5
= 249 16781
imp 16782 82
all 16783
imp 16784 82
imp 16785 82
imp 16780 16786
imp 16787 82
imp 16788 97
imp 16776 16789
all 16790
* 342 249
s 16792
= 162 16793
imp 16794 82
all 16795
imp 16796 82
* 1 16793
+ 16798 17
= 484 16799
imp 16800 82
all 16801
imp 16802 82
imp 16803 82
imp 16797 16804
imp 16805 82
= 7 16793
imp 16807 82
all 16808
imp 16809 82
+ 16798 5
= 484 16811
imp 16812 82
all 16813
imp 16814 82
imp 16815 82
imp 16810 16816
imp 16817 82
imp 16818 97
imp 16806 16819
all 16820
all 16821
= 473 746
imp 16823 82
all 16824
imp 16825 82
imp 16826 82
imp 744 16827
imp 16828 82
= 473 758
imp 16830 82
all 16831
imp 16832 82
imp 16833 82
imp 757 16834
imp 16835 82
imp 16836 97
imp 16829 16837
all 16838
all 16839
all 16840
spec 771 275 4963
spec 16841 120 16842
spec 16822 17 16843
spec 16791 1 16844
spec 16761 5 16845
= 343 120
imp 16847 82
all 16848
imp 16849 82
= 274 275
imp 16851 82
all 16852
imp 16853 82
imp 16720 16759
imp 16854 16855
imp 8598 624
imp 609 16857
all 16858
spec 16859 17 4963
spec 16856 1 16860
mp 16850 16861 4963
mp 16073 16862 4963
mp 16747 16846 16863
mp 16735 16864 4963
subst 16720 1 5 16865 4963
mp 16708 4963 16866
intro 16867
gen 16868
mp 16679 16696 16869
intro 16870
dne 16871
intro 16872
intro 16873
intro 16874
gen 16875
gen 16876
gen 16877
gen 16878
gen 16879
gen 16880
gen 16881
mp 824 16677 16882
intro 16883
* 740 1
+ 16885 5
= 16886 275
imp 16887 82
all 16888
imp 16889 82
imp 16890 82
imp 757 16891
imp 16892 82
+ 16885 17
= 16894 275
imp 16895 82
all 16896
imp 16897 82
imp 16898 82
imp 744 16899
imp 16900 82
= 343 360
imp 16902 82
all 16903
imp 16904 82
* 360 1
+ 16906 105
= 16907 365
imp 16908 82
all 16909
imp 16910 82
imp 16911 82
imp 16905 16912
imp 16913 82
= 7 360
imp 16915 82
all 16916
imp 16917 82
+ 16906 5
= 16919 365
imp 16920 82
all 16921
imp 16922 82
imp 16923 82
imp 16918 16924
imp 16925 82
imp 16926 16267
imp 16914 16927
* 276 365
s 16929
= 162 16930
imp 16931 82
all 16932
imp 16933 82
* 16930 1
+ 16935 17
= 16936 229
imp 16937 82
all 16938
imp 16939 82
imp 16940 82
imp 16934 16941
imp 16942 82
= 7 16930
imp 16944 82
all 16945
imp 16946 82
+ 16935 5
= 16948 229
imp 16949 82
all 16950
imp 16951 82
imp 16952 82
imp 16947 16953
imp 16954 82
imp 16955 97
imp 16943 16956
all 16957
= 713 249
imp 16959 82
all 16960
imp 16961 82
imp 16962 82
imp 712 16963
imp 16964 82
= 655 249
imp 16966 82
all 16967
imp 16968 82
imp 16969 82
imp 653 16970
imp 16971 82
imp 16972 97
imp 16965 16973
all 16974
all 16975
spec 732 120 4963
spec 16976 234 16977
spec 16958 5 16978
spec 16928 1 16979
+ 366 5
= 365 16981
imp 16982 82
all 16983
imp 16984 82
imp 16985 82
imp 16918 16986
imp 16987 82
imp 16988 16926
* 553 1
+ 16990 5
= 16991 229
imp 16992 82
all 16993
imp 16994 82
imp 16995 82
imp 557 16996
imp 16997 82
imp 566 16998
all 16999
= 249 241
imp 17001 82
all 17002
imp 17003 82
imp 17004 82
imp 239 17005
imp 17006 82
= 669 249
imp 17008 82
all 17009
imp 17010 82
imp 17011 82
imp 239 17012
imp 17013 82
imp 17007 17014
all 17015
all 17016
spec 737 120 4963
spec 17017 105 17018
spec 17000 17 17019
spec 16989 5 17020
mp 753 17021 4963
mp 16901 16980 17022
spec 16989 1 17020
mp 765 17024 4963
mp 16893 17023 17025
intro 17026
intro 17027
gen 17028
gen 17029
gen 17030
gen 17031
gen 17032
mp 772 16884 17033
intro 17034
mp 239 4963 4963
intro 17036
intro 17037
mp 247 4963 17038
intro 17039
dne 17040
mp 239 4963 17041
mp 245 4963 4963
intro 17043
intro 17044
mp 247 4963 17045
intro 17046
dne 17047
spec 16896 1 4963
* 740 5
+ 17050 17
= 17051 1
= 1 275
refl 120
law 17054
subst 17053 120 241 4963 17055
= 17051 42
= 16885 745
spec 59 235 4963
spec 17058 1 17059
refl 669
law 17061
subst 17057 668 240 17060 17062
subst 17052 241 120 17056 17063
mp 670 17049 17064
intro 17065
mp 16898 4963 17066
intro 17067
gen 17068
mp 244 17048 17069
intro 17070
dne 17071
mp 673 17042 17072
intro 17073
intro 17074
gen 17075
gen 17076
gen 17077
gen 17078
mp 738 17035 17079
intro 17080
imp 699 82
all 17082
= 105 17
+ 591 17
= 695 17085
+ 1 120
+ 1 105
= 17087 17088
= 120 105
imp 17089 17090
+ 1 275
= 17092 13
= 275 5
imp 17093 17094
all 17095
spec 46 105 4963
spec 17096 17 17097
spec 17091 591 17098
* 276 17
+ 17100 120
= 17101 1
= 365 1
* 276 1
+ 17104 105
+ 17100 105
= 17105 17106
= 1 5
= 8 105
imp 17109 82
all 17110
imp 17111 82
imp 17112 16267
imp 114 17113
spec 204 5 4963
spec 17114 1 17115
= 343 276
imp 17117 82
all 17118
imp 17119 82
= 274 457
imp 17121 82
all 17122
imp 17123 82
+ 277 105
= 17125 365
+ 17104 120
= 17127 365
imp 17128 189
imp 17126 17129
imp 17124 17130
= 320 321
imp 17132 82
all 17133
imp 17134 82
+ 15764 120
= 17136 229
* 457 1
+ 17138 275
= 17139 229
imp 17140 189
imp 17137 17141
imp 17135 17142
all 17143
= 1408 1749
imp 17145 82
all 17146
imp 17147 82
+ 322 275
= 17149 249
* 321 1
+ 17151 17
= 17152 249
imp 17153 189
imp 17150 17154
imp 17148 17155
all 17156
all 17157
= 274 825
imp 17159 82
all 17160
imp 17161 82
+ 1769 105
= 17163 484
* 1749 1
+ 17165 17
= 17166 484
imp 17167 189
imp 17164 17168
imp 17162 17169
all 17170
all 17171
all 17172
= 695 473
= 698 473
imp 17175 189
imp 17174 17176
imp 694 17177
all 17178
all 17179
all 17180
all 17181
spec 707 275 4963
spec 17182 120 17183
spec 17173 17 17184
spec 17158 105 17185
spec 17144 1 17186
spec 17131 5 17187
mp 17120 17188 4963
mp 699 17189 4963
mp 696 17190 4963
mp 101 17116 17191
= 320 457
imp 17193 82
all 17194
imp 17195 82
= 17101 365
= 17105 365
imp 17198 17112
imp 17197 17199
imp 17196 17200
= 1408 321
imp 17202 82
all 17203
imp 17204 82
+ 15764 275
= 17206 229
+ 17138 120
= 17208 229
imp 17209 189
imp 17207 17210
imp 17205 17211
all 17212
= 2696 1749
imp 17214 82
all 17215
imp 17216 82
+ 322 365
= 17218 249
imp 17219 17154
imp 17217 17220
all 17221
all 17222
spec 17173 105 17184
spec 17223 17 17224
spec 17213 5 17225
spec 17201 1 17226
mp 694 17227 4963
mp 696 17228 4963
mp 699 17229 4963
mp 189 17192 17230
subst 16361 5 1 17231 16363
refl 1
law 17233
subst 17108 1 5 17232 17234
refl 17085
law 17236
subst 17107 5 1 17235 17237
= 1 17125
refl 698
law 17240
subst 17239 698 275 4963 17241
subst 17103 698 17085 17238 17242
subst 17102 275 17085 17243 4963
mp 17086 17099 17244
mp 17084 4963 17245
intro 17246
gen 17247
mp 17083 4963 17248
intro 17249
dne 17250
mp 37 4963 17251
intro 17252
gen 17253
mp 716 4963 17254
intro 17255
dne 17256
intro 17257
mp 724 4963 4963
intro 17259
intro 17260
mp 726 4963 17261
intro 17262
dne 17263
mp 724 17258 17264
intro 17265
mp 653 4963 4963
intro 17267
intro 17268
mp 726 4963 17269
intro 17270
dne 17271
mp 653 17266 17272
intro 17273
mp 727 17274 4963
intro 17275
mp 717 4963 4963
intro 17277
intro 17278
mp 719 4963 17279
intro 17280
dne 17281
mp 717 17276 17282
intro 17283
mp 712 4963 4963
intro 17285
intro 17286
mp 719 4963 17287
intro 17288
dne 17289
mp 712 17284 17290
intro 17291
mp 720 17292 4963
intro 17293
intro 17294
gen 17295
gen 17296
gen 17297
gen 17298
mp 733 17081 17299
intro 17300
s 17101
+ 17302 1
= 17303 17101
imp 17304 82
all 17305
imp 17306 82
spec 174 695 4963
+ 17125 1
= 17309 17101
imp 17310 82
all 17311
imp 17312 82
= 17303 17125
imp 17314 82
all 17315
imp 17316 82
* 457 105
+ 17318 275
s 17319
+ 17320 1
+ 458 120
= 17321 17322
imp 17323 82
all 17324
imp 17325 82
+ 17322 1
= 17327 5
imp 17328 82
all 17329
imp 17330 82
= 17321 5
imp 17332 82
all 17333
imp 17334 82
imp 17331 17335
imp 17326 17336
* 321 120
+ 17338 365
s 17339
+ 17340 1
= 17341 17
imp 17342 82
all 17343
imp 17344 82
= 17341 5
imp 17346 82
all 17347
imp 17348 82
imp 101 17349
imp 17345 17350
all 17351
s 695
spec 118 17353 4963
spec 17352 698 17354
spec 17337 695 17355
+ 17100 276
+ 17357 1
= 17358 17125
imp 17359 82
all 17360
imp 17361 82
= 17303 17357
imp 17363 82
all 17364
imp 17365 82
+ 17318 457
= 17321 17367
imp 17368 82
all 17369
imp 17370 82
+ 17367 1
= 17372 5
imp 17373 82
all 17374
imp 17375 82
imp 17376 17335
imp 17371 17377
+ 591 273
spec 17352 17379 17354
spec 17378 698 17380
+ 17100 273
+ 17382 1
= 17383 17357
imp 17384 82
all 17385
imp 17386 82
= 17303 17382
imp 17388 82
all 17389
imp 17390 82
+ 17318 276
= 17321 17392
imp 17393 82
all 17394
imp 17395 82
+ 17392 1
= 17397 5
imp 17398 82
all 17399
imp 17400 82
imp 17401 17335
imp 17396 17402
+ 591 342
spec 17352 17404 17354
spec 17403 17379 17405
= 17353 17404
= 17302 1
imp 17408 17335
spec 103 17353 4963
spec 17409 17404 17410
= 1 17382
addS 591 105
law 17413
refl 17404
law 17415
subst 17412 17404 17353 17414 17416
mp 17407 17411 17417
mp 17391 17406 17418
+ 17100 1
= 17420 17100
imp 17421 82
all 17422
imp 17423 82
+ 17318 1
= 17425 17318
imp 17426 82
all 17427
imp 17428 82
= 320 5
imp 17430 82
all 17431
imp 17432 82
+ 17318 5
= 17397 17434
imp 17435 82
all 17436
imp 17437 82
imp 17433 17438
imp 17429 17439
+ 17338 1
= 17441 17338
imp 17442 82
all 17443
imp 17444 82
+ 17338 17
+ 17446 1
+ 17338 5
= 17447 17448
imp 17449 82
all 17450
imp 17451 82
imp 101 17452
imp 17445 17453
all 17454
* 1749 275
+ 17456 1
= 17457 105
imp 17458 82
all 17459
imp 17460 82
+ 17456 17
+ 17462 1
= 17463 128
imp 17464 82
all 17465
imp 17466 82
imp 101 17467
imp 17461 17468
all 17469
all 17470
spec 137 591 4963
spec 17471 591 17472
spec 17455 342 17473
spec 17440 273 17474
spec 85 591 4963
mp 17424 17475 17476
mp 694 17477 4963
mp 17387 17419 17478
mp 17366 17381 17479
+ 277 1
= 17481 17125
imp 17482 82
all 17483
imp 17484 82
= 17358 277
imp 17486 82
all 17487
imp 17488 82
= 17372 458
imp 17490 82
all 17491
imp 17492 82
+ 458 1
= 17494 5
imp 17495 82
all 17496
imp 17497 82
imp 17498 17376
imp 17493 17499
+ 17338 321
+ 17501 1
= 17502 17
imp 17503 82
all 17504
imp 17505 82
= 17502 5
imp 17507 82
all 17508
imp 17509 82
imp 101 17510
imp 17506 17511
all 17512
spec 118 17379 4963
spec 17513 697 17514
spec 17500 698 17515
* 276 161
+ 17517 1
= 17518 277
imp 17519 82
all 17520
imp 17521 82
= 17358 17517
imp 17523 82
all 17524
imp 17525 82
* 457 342
= 17372 17527
imp 17528 82
all 17529
imp 17530 82
+ 17527 1
= 17532 5
imp 17533 82
all 17534
imp 17535 82
imp 17536 17376
imp 17531 17537
* 273 6
spec 17513 17539 17514
spec 17538 697 17540
= 17379 17539
= 17357 1
imp 17543 17376
spec 103 17379 4963
spec 17544 17539 17545
= 1 17517
mulS 273 5
law 17548
refl 17539
law 17550
subst 17547 17539 17379 17549 17551
mp 17542 17546 17552
mp 17526 17541 17553
= 320 276
imp 17555 82
all 17556
imp 17557 82
= 1408 457
imp 17559 82
all 17560
imp 17561 82
= 17532 15764
imp 17563 82
all 17564
imp 17565 82
imp 15285 17566
imp 17562 17567
= 2696 321
imp 17569 82
all 17570
imp 17571 82
* 321 17
+ 17573 1
= 17574 322
imp 17575 82
all 17576
imp 17577 82
imp 101 17578
imp 17572 17579
all 17580
= 11505 105
imp 17582 82
all 17583
imp 17584 82
* 1749 17
+ 17586 1
= 17587 141
imp 17588 82
all 17589
imp 17590 82
imp 101 17591
imp 17585 17592
all 17593
all 17594
spec 150 273 4963
spec 17595 273 17596
spec 17581 6 17597
spec 17568 1 17598
spec 85 273 4963
mp 17558 17599 17600
mp 197 17601 4963
mp 17522 17554 17602
mp 17489 17516 17603
= 698 698
spec 17483 17 4963
mp 17605 17606 17241
intro 17607
mp 17485 17604 17608
mp 17362 17480 17609
mp 17317 17356 17610
= 698 695
= 17125 1
imp 17613 17331
spec 103 698 4963
spec 17614 695 17615
= 1 17101
refl 695
law 17618
subst 17617 695 275 4963 17619
subst 17613 275 695 17620 4963
mp 17612 17616 17621
mp 17313 17611 17622
mp 17307 17308 17623
intro 17624
imp 189 82
spec 689 1 4963
spec 688 5 17627
mp 17626 17628 4963
mp 197 17625 17629
intro 17630
dne 17631
intro 17632
intro 17633
intro 17634
gen 17635
gen 17636
gen 17637
gen 17638
gen 17639
gen 17640
mp 708 17301 17641
intro 17642
imp 17108 82
spec 200 1 4963
spec 199 5 17645
imp 114 82
imp 17647 17112
spec 191 5 4963
spec 17648 1 17649
mp 185 17650 4963
mp 189 17646 17651
imp 16267 114
spec 103 5 4963
spec 17653 1 17654
subst 17108 1 5 4963 17234
mp 97 17655 17656
mp 101 4963 17657
intro 17658
mp 17644 17652 17659
intro 17660
gen 17661
gen 17662
mp 690 17643 17663
intro 17664
imp 676 82
all 17666
= 16886 17
imp 17668 82
all 17669
imp 17670 82
imp 17671 82
imp 757 17672
imp 17673 82
imp 17674 82
all 17675
imp 17676 82
* 178 5
spec 666 17678 4963
spec 17677 17 17679
imp 765 82
all 17681
imp 17682 82
spec 17681 1 4963
imp 16893 765
* 1956 1
+ 17686 5
= 17687 365
imp 17688 82
all 17689
imp 17690 82
imp 17691 82
imp 1960 17692
imp 17693 82
imp 17694 1969
all 17695
= 669 229
imp 17697 82
all 17698
imp 17699 82
imp 17700 82
imp 239 17701
imp 17702 82
= 229 241
imp 17704 82
all 17705
imp 17706 82
imp 17707 82
imp 239 17708
imp 17709 82
imp 17703 17710
all 17711
all 17712
spec 680 105 4963
spec 17713 17 17714
spec 17696 5 17715
spec 17685 1 17716
mp 676 17717 4963
mp 248 17684 17718
intro 17719
mp 17683 4963 17720
intro 17721
gen 17722
mp 17667 17680 17723
intro 17724
dne 17725
gen 17726
gen 17727
gen 17728
mp 687 17665 17729
intro 17730
mp 675 4963 17038
intro 17732
dne 17733
mp 239 4963 17734
mp 673 4963 4963
intro 17736
intro 17737
mp 675 4963 17738
intro 17739
dne 17740
spec 748 1 4963
= 1 17051
subst 17743 669 120 4963 17062
subst 16494 669 241 17063 17744
mp 242 17742 17745
intro 17746
mp 750 4963 17747
intro 17748
gen 17749
mp 672 17741 17750
intro 17751
dne 17752
mp 245 17735 17753
intro 17754
intro 17755
gen 17756
gen 17757
gen 17758
gen 17759
mp 681 17731 17760
intro 17761
= 655 161
imp 17763 82
all 17764
imp 17765 82
imp 17766 82
imp 653 17767
imp 17768 82
imp 17769 82
all 17770
imp 17771 82
imp 665 17772
all 17773
* 161 1
+ 17775 5
= 17776 0
imp 17777 82
all 17778
imp 17779 82
imp 17780 82
imp 15016 17781
imp 17782 82
imp 17783 82
all 17784
imp 17785 82
ind 665
+ 51 0
= 17788 0
imp 17789 82
all 17790
imp 17791 82
imp 17792 82
imp 440 17793
imp 17794 82
spec 17784 0 4963
spec 440 1 4963
mp 440 4963 17797
* 178 0
+ 17799 0
= 17800 0
spec 17790 0 4963
* 6 0
+ 17803 0
= 17804 1
mul0 178
law 17806
add0 17799
law 17808
subst 17805 17799 0 17807 17809
mp 17801 17802 17810
intro 17811
mp 17792 17798 17812
intro 17813
mp 17795 17796 17814
intro 17815
mp 17786 17787 17816
+ 697 5
= 17818 342
imp 17819 82
all 17820
imp 17821 82
imp 17822 82
imp 15653 17823
imp 17824 82
imp 17825 82
all 17826
imp 17827 82
mp 659 4963 4963
intro 17829
intro 17830
mp 661 4963 17831
intro 17832
dne 17833
+ 17104 5
= 17835 273
imp 17836 82
all 17837
imp 17838 82
imp 17839 82
imp 1420 17840
imp 17841 82
imp 17842 82
all 17843
imp 17844 82
= 6 342
imp 17846 82
+ 253 1
= 17848 273
imp 17849 82
all 17850
imp 17851 82
+ 697 161
= 17853 342
imp 17854 82
all 17855
imp 17856 82
imp 17857 82
imp 17852 17858
imp 17859 82
spec 17843 6 4963
= 162 273
imp 17862 82
all 17863
imp 17864 82
= 161 1
imp 17866 82
+ 944 1
= 17868 5
imp 17869 82
all 17870
imp 17871 82
imp 17867 17872
imp 15285 17873
spec 200 6 4963
spec 17874 342 17875
mp 17865 17876 4963
mp 17847 17877 4963
mp 17852 4963 17878
+ 654 6
= 17880 161
spec 17855 1 4963
+ 591 161
= 17883 1
s 655
s 17085
= 17886 178
refl 17885
law 17888
subst 17887 655 17 4963 17889
addS 654 5
law 17891
subst 17884 17885 161 17890 17892
mp 17881 17882 17893
intro 17894
mp 17857 17879 17895
intro 17896
mp 17860 17861 17897
intro 17898
mp 17845 4963 17899
intro 17900
+ 697 0
= 17902 342
imp 17903 82
all 17904
imp 17905 82
imp 17906 82
imp 5190 17907
imp 17908 82
spec 17843 0 4963
mp 5190 4963 5193
* 342 178
+ 17912 0
= 17913 161
spec 17904 178 4963
+ 17539 0
= 17916 1
+ 654 342
= 17379 1
+ 57 1
+ 57 161
= 17920 17921
= 1 273
= 1 161
refl 6
law 17925
subst 17924 6 342 4963 17926
refl 342
law 17928
subst 17923 342 6 17927 17929
+ 51 6
refl 17931
law 17932
subst 17922 6 342 17930 17933
subst 17919 17880 161 17893 17934
mulS 342 1
law 17936
add0 17912
law 17938
subst 17917 17912 17918 17937 17939
subst 17917 17918 161 17935 17940
mp 17914 17915 17941
intro 17942
mp 17906 17911 17943
intro 17944
mp 17909 17910 17945
intro 17946
mp 17845 4963 17947
intro 17948
mp 17847 17901 17949
intro 17950
dne 17951
mp 17845 4963 17952
intro 17953
gen 17954
mp 658 17834 17955
intro 17956
dne 17957
intro 17958
mp 661 4963 17269
intro 17960
dne 17961
mp 653 17959 17962
mp 17828 4963 17963
intro 17964
gen 17965
mp 664 4963 17966
intro 17967
dne 17968
intro 17969
gen 17970
mp 17774 17817 17971
gen 17972
mp 667 17762 17973
intro 17974
+ 17 206
+ 17976 1
+ 5 206
= 17977 17978
imp 17979 82
all 17980
imp 17981 82
+ 120 5
+ 17983 1
= 17984 18
imp 17985 82
all 17986
imp 17987 82
= 121 17
imp 17989 82
all 17990
imp 17991 82
imp 17988 17992
all 17993
spec 159 5 4963
spec 17994 1 17995
spec 157 206 17996
= 162 17978
imp 17998 82
all 17999
imp 18000 82
= 17977 161
imp 18002 82
all 18003
imp 18004 82
+ 105 206
+ 18006 1
= 18007 342
imp 18008 82
all 18009
imp 18010 82
= 18007 5
imp 18012 82
all 18013
imp 18014 82
imp 15285 18015
imp 18011 18016
+ 1 206
+ 120 206
+ 18019 1
= 18020 17
imp 18021 82
all 18022
imp 18023 82
= 18020 5
imp 18025 82
all 18026
imp 18027 82
imp 101 18028
imp 18024 18029
all 18030
spec 118 17978 4963
spec 18031 6 18032
spec 18017 18018 18033
= 17978 6
= 17976 1
imp 18036 18015
spec 103 17978 4963
spec 18037 6 18038
+ 206 5
= 25 42
spec 15 5 4963
spec 18041 206 18042
= 1 17976
+ 5 0
s 18045
+ 17 0
s 18047
= 18048 178
add0 5
law 18050
refl 18046
law 18052
subst 18049 18045 5 18051 18053
addS 5 0
law 18055
subst 18036 18046 6 18054 18056
refl 17978
law 18058
subst 18044 17978 6 18057 18059
subst 17866 17978 18040 18043 18060
subst 17924 6 18040 18061 17926
subst 18036 18040 6 18062 18043
mp 18035 18039 18063
mp 18005 18034 18064
= 7 17978
imp 18066 82
all 18067
imp 18068 82
= 343 161
imp 18070 82
all 18071
imp 18072 82
imp 197 15285
imp 18073 18074
spec 15294 178 15295
spec 18075 18018 18076
mp 166 18077 4963
= 178 18018
= 6 1
imp 18080 197
spec 103 178 4963
spec 18081 18018 18082
= 1 17978
spec 15 1 4963
spec 14 206 18085
refl 18018
law 18087
subst 18084 18018 207 18086 18088
= 17978 1
+ 1 0
s 18091
= 18046 178
add0 1
law 18094
refl 18092
law 18096
subst 18093 18091 1 18095 18097
addS 1 0
law 18099
subst 18090 18092 178 18098 18100
subst 18084 18018 178 18101 18088
subst 18080 18018 207 18086 18102
subst 18080 207 18018 18089 18103
mp 18079 18083 18104
mp 18069 18078 18105
mp 18001 18065 18106
mp 17982 17997 18107
intro 18108
gen 18109
gen 18110
mp 649 17975 18111
intro 18112
= 343 278
imp 18114 82
all 18115
imp 18116 82
+ 283 105
= 17 18118
imp 18119 82
all 18120
imp 18121 82
imp 18122 82
imp 18117 18123
imp 18124 82
imp 233 15816
all 18126
all 18127
imp 18128 82
imp 18125 18129
imp 18130 82
imp 18131 82
all 18132
imp 18133 82
imp 18134 82
all 18135
imp 18136 82
imp 8598 248
imp 609 18138
all 18139
all 18140
imp 18141 82
imp 605 18142
imp 18143 82
imp 18144 82
all 18145
imp 18146 82
imp 18147 82
all 18148
imp 18149 82
all 18150
= 337 617
imp 18152 82
all 18153
imp 18154 82
imp 18155 82
imp 615 18156
imp 18157 82
imp 18158 248
imp 609 18159
all 18160
all 18161
imp 18162 82
imp 605 18163
imp 18164 82
imp 18165 82
all 18166
imp 18167 82
imp 18168 82
all 18169
imp 18170 82
all 18171
all 18172
spec 640 105 4963
spec 18173 17 18174
spec 18151 5 18175
spec 18137 1 18176
intro 18177
gen 18178
gen 18179
gen 18180
gen 18181
mp 646 18113 18182
intro 18183
= 7 1592
imp 18185 82
all 18186
imp 18187 82
+ 1597 5
= 120 18189
imp 18190 82
all 18191
imp 18192 82
imp 18193 82
imp 18188 18194
imp 18195 82
imp 18196 1641
imp 18197 82
imp 18198 82
imp 1590 18199
imp 18200 82
imp 624 844
imp 1416 18202
all 18203
all 18204
imp 18201 18205
= 275 449
imp 18207 82
all 18208
imp 18209 82
imp 18210 82
imp 447 18211
imp 18212 82
s 17586
= 7 18214
imp 18215 82
all 18216
imp 18217 82
* 1 18214
+ 18219 5
= 275 18220
imp 18221 82
all 18222
imp 18223 82
imp 18224 82
imp 18218 18225
imp 18226 82
= 484 501
imp 18228 82
all 18229
imp 18230 82
imp 18231 82
imp 499 18232
imp 18233 82
= 484 516
imp 18235 82
all 18236
imp 18237 82
imp 18238 82
imp 514 18239
imp 18240 82
imp 18241 14413
imp 18234 18242
imp 10985 18243
imp 2222 18244
all 18245
all 18246
all 18247
all 18248
imp 18249 82
imp 18227 18250
imp 18251 82
imp 18252 82
imp 18213 18253
imp 18254 82
imp 791 10350
imp 1748 18256
all 18257
all 18258
imp 18255 18259
all 18260
* 825 17
s 18262
= 7 18263
imp 18264 82
all 18265
imp 18266 82
* 1 18263
+ 18268 5
= 105 18269
imp 18270 82
all 18271
imp 18272 82
imp 18273 82
imp 18267 18274
imp 18275 82
+ 8275 17
= 1 18277
imp 18278 82
imp 3442 18279
imp 18280 82
imp 523 18281
imp 508 18282
imp 1897 18283
imp 2629 18284
all 18285
all 18286
all 18287
all 18288
imp 18289 82
imp 18276 18290
imp 18291 82
imp 18292 82
imp 456 18293
imp 18294 82
imp 8598 1010
imp 1650 18296
all 18297
all 18298
imp 18295 18299
all 18300
all 18301
* 1861 17
s 18303
= 7 18304
imp 18305 82
all 18306
imp 18307 82
* 1 18304
+ 18309 5
= 105 18310
imp 18311 82
all 18312
imp 18313 82
imp 18314 82
imp 18308 18315
imp 18316 82
= 900 486
imp 18318 82
all 18319
imp 18320 82
imp 18321 82
imp 483 18322
imp 18323 82
+ 8299 17
= 1 18325
imp 18326 82
imp 3803 18327
imp 18328 82
imp 523 18329
imp 508 18330
imp 18324 18331
imp 3031 18332
all 18333
all 18334
all 18335
all 18336
imp 18337 82
imp 18317 18338
imp 18339 82
imp 18340 82
imp 456 18341
imp 18342 82
imp 13583 15361
imp 2313 18344
all 18345
all 18346
imp 18343 18347
all 18348
all 18349
all 18350
+ 8362 17
= 1 18352
imp 18353 82
imp 8706 18354
imp 18355 82
imp 523 18356
imp 508 18357
imp 493 18358
imp 3438 18359
all 18360
all 18361
all 18362
all 18363
imp 18364 82
imp 12777 18365
imp 18366 82
imp 18367 82
imp 456 18368
imp 18369 82
imp 566 15466
imp 2724 18371
all 18372
all 18373
imp 18370 18374
all 18375
all 18376
all 18377
all 18378
* 845 5
+ 18380 17
= 1 18381
imp 18382 82
imp 13820 18383
imp 18384 82
imp 523 18385
imp 508 18386
imp 493 18387
imp 477 18388
all 18389
all 18390
all 18391
all 18392
imp 18393 82
imp 472 18394
imp 18395 82
imp 18396 82
imp 456 18397
imp 18398 82
imp 566 5663
imp 551 18400
all 18401
all 18402
imp 18399 18403
all 18404
all 18405
all 18406
all 18407
all 18408
spec 581 365 4963
spec 18409 275 18410
spec 18379 120 18411
spec 18351 105 18412
spec 18302 17 18413
spec 18261 5 18414
spec 18206 1 18415
intro 18416
gen 18417
gen 18418
gen 18419
gen 18420
gen 18421
gen 18422
gen 18423
mp 590 18184 18424
intro 18425
imp 90 440
spec 168 0 4963
spec 18427 1 18428
spec 90 1 4963
mp 90 18429 18430
gen 18431
mp 441 18426 18432
intro 18433
spec 433 1 4963
intro 18435
gen 18436
mp 436 18434 18437
intro 18438
spec 15294 1 15295
spec 15330 5 18440
spec 16270 1 16271
mp 101 18442 4963
mp 193 18443 4963
mp 197 18441 18444
mp 189 18445 4963
mp 15272 15273 18446
intro 18447
dne 18448
intro 18449
intro 18450
gen 18451
gen 18452
mp 205 18439 18453
intro 18454
spec 183 1 4963
mp 177 18456 4963
= 274 105
imp 18458 82
all 18459
imp 18460 82
spec 18459 1 4963
+ 273 5
= 18463 1
= 1 105
= 1 126
refl 128
law 18467
subst 18466 128 17 4963 18468
refl 17
law 18470
subst 18465 17 128 18469 18471
= 18463 121
subst 16361 5 178 4963 16363
+ 206 17088
+ 105 178
+ 120 6
= 1 18477
= 18477 1
+ 105 207
+ 120 18040
= 18481 1
+ 206 106
+ 206 17983
= 18484 207
= 121 17087
spec 15 105 4963
spec 18486 1 18487
refl 18483
law 18489
subst 18485 106 17088 18488 18490
+ 120 207
+ 206 121
= 18492 18493
+ 275 8
+ 275 1
+ 5 18496
= 18495 18497
all 18498
spec 34 105 4963
spec 18499 206 18500
spec 18494 1 18501
subst 18482 18483 18475 18491 18502
= 18477 121
refl 18476
law 18505
subst 18504 178 207 18103 18506
subst 18479 18480 18475 18503 18507
subst 18478 18476 18475 18508 18506
+ 206 105
+ 18510 1
+ 206 120
+ 18512 5
= 18513 1
+ 18512 1
= 18515 18493
+ 18040 1
+ 206 8
= 18517 18518
all 18519
spec 23 206 4963
spec 18520 105 18521
spec 18516 1 18522
subst 18514 18483 18475 18491 18523
= 18463 13
= 273 1
spec 18486 206 18487
= 1 18019
= 18019 1
+ 105 0
s 18530
+ 120 0
s 18532
= 18533 178
add0 105
law 18535
refl 18531
law 18537
subst 18534 18530 105 18536 18538
addS 105 0
law 18540
subst 18529 18531 342 18539 18541
refl 18006
law 18543
subst 18528 18006 342 18542 18544
subst 18526 18006 18510 18527 18545
refl 343
law 18547
subst 18525 342 18510 18546 18548
subst 18464 18511 18475 18524 18549
subst 18464 18475 18476 18509 18550
subst 18473 178 5 18474 18551
subst 18464 128 17 18472 18552
mp 15325 18462 18553
intro 18554
mp 18461 4963 18555
intro 18556
gen 18557
mp 181 18457 18558
intro 18559
dne 18560
mp 15328 4963 18561
intro 18562
= 105 1
= 105 106
subst 17108 1 0 4963 17234
= 1 18530
add0 17
law 18568
refl 18047
law 18570
subst 18567 18047 17 18569 18571
subst 18565 0 1 18566 18572
subst 18564 25 5 4963 18573
mp 37 4963 18574
intro 18575
dne 18576
mp 15328 4963 18577
intro 18578
mp 177 18563 18579
intro 18580
dne 18581
mp 15328 4963 18582
intro 18583
gen 18584
mp 100 4963 18585
intro 18586
dne 18587
intro 18588
intro 18589
gen 18590
gen 18591
mp 201 18455 18592
intro 18593
imp 197 82
= 8 161
imp 18596 82
all 18597
imp 18598 82
imp 18595 18599
all 18600
imp 191 18601
all 18602
imp 90 82
= 8 0
imp 18605 82
all 18606
imp 18607 82
imp 18604 18608
all 18609
ind 191
mp 90 4963 18430
intro 18612
dne 18613
intro 18614
gen 18615
mp 18610 18611 18616
= 25 342
imp 18618 82
all 18619
imp 18620 82
= 8 273
imp 18622 82
all 18623
imp 18624 82
spec 167 17 8384
= 121 5
imp 18627 82
all 18628
imp 18629 82
imp 18630 82
= 8 120
imp 18632 82
all 18633
imp 18634 82
imp 18631 18635
spec 18636 1 4963
= 274 6
imp 18638 82
all 18639
imp 18640 82
imp 18630 18641
spec 168 17 4963
spec 18642 1 18643
mp 114 18644 4963
subst 15291 178 5 18474 18645
mp 15328 4963 18646
intro 18647
mp 17647 18637 18648
mp 17112 18626 18649
subst 18625 178 5 18474 18650
mp 18621 4963 18651
intro 18652
gen 18653
mp 181 18457 18654
intro 18655
dne 18656
mp 18599 4963 18657
intro 18658
= 8 342
imp 18660 82
all 18661
imp 18662 82
spec 90 6 4963
subst 18663 0 1 18566 18664
mp 18599 4963 18665
intro 18666
mp 177 18659 18667
intro 18668
dne 18669
intro 18670
gen 18671
intro 18672
gen 18673
mp 18603 18617 18674
mp 192 18594 18675
intro 18676
= 178 0
imp 18678 82
= 6 178
imp 18680 82
all 18681
imp 18682 82
imp 18679 18683
imp 183 18684
all 18685
= 0 0
imp 18687 82
= 0 178
imp 18689 82
all 18690
imp 18691 82
imp 18688 18692
ind 183
refl 0
law 18695
mp 18687 4963 18696
intro 18697
dne 18698
intro 18699
mp 18693 18694 18700
= 178 178
spec 18681 1 4963
refl 178
law 18704
mp 18702 18703 18705
intro 18706
intro 18707
intro 18708
gen 18709
mp 18686 18701 18710
mp 184 18677 18711
intro 18712
nz 1
law 18714
+ 5 178
= 18716 18045
+ 1 6
= 18718 18091
= 6 0
imp 18719 18720
+ 1 161
= 18722 13
= 161 5
imp 18723 18724
all 18725
spec 46 178 4963
spec 18726 0 18727
spec 18721 5 18728
+ 17 6
= 18730 1
+ 161 5
= 18732 1
= 1 18047
refl 18045
law 18735
subst 18734 18045 5 18051 18736
subst 18733 5 18045 18737 4963
+ 206 13
= 1 18732
+ 206 17
+ 18741 5
= 18742 1
+ 206 18
= 18744 207
spec 18041 1 18042
refl 18518
law 18747
subst 18745 8 13 18746 18748
+ 18741 1
+ 206 25
= 18750 18751
spec 18520 5 18521
spec 18752 1 18753
subst 18743 18518 18739 18749 18754
= 18732 13
refl 7
law 18757
subst 18756 6 18040 18061 18758
subst 18733 18517 18739 18755 18759
subst 18740 7 18739 18760 18758
+ 5 207
+ 17 18040
= 18763 1
+ 17 207
= 18765 18751
+ 105 8
+ 5 106
= 18767 18768
all 18769
spec 34 5 4963
spec 18770 206 18771
spec 18766 1 18772
subst 18764 18518 18739 18749 18773
= 18730 25
refl 18716
law 18776
subst 18775 178 207 18103 18777
subst 18731 18762 18739 18774 18778
subst 18731 18739 7 18761 18779
subst 18731 7 18045 18738 18780
mp 18717 18729 18781
mp 18678 18715 18782
mp 82 4963 18783
intro 18784
gen 18785
mp 172 4963 18786
intro 18787
dne 18788
intro 18789
gen 18790
mp 175 18713 18791
intro 18792
spec 18071 1 4963
+ 342 5
= 18795 178
= 1 128
refl 25
law 18798
subst 18797 25 5 4963 18799
subst 16361 5 25 18800 16363
= 18795 1
+ 206 42
s 25
s 128
= 1 18805
= 18805 1
+ 42 206
+ 5 105
+ 18809 206
= 18810 1
+ 1 18741
= 18762 18518
spec 34 1 4963
spec 33 206 18814
spec 18813 17 18815
+ 1 17976
+ 5 18006
= 18818 8
= 106 17088
spec 15 17 4963
spec 18820 206 18821
refl 18817
law 18823
subst 18819 17976 18741 18822 18824
+ 18809 1
= 18826 18768
spec 23 1 4963
spec 22 17 18828
spec 18827 206 18829
subst 18811 18817 18812 18825 18830
subst 18811 18812 18803 18816 18831
s 42
= 1 18810
+ 42 0
s 18835
+ 18809 0
s 18837
= 18838 178
add0 42
law 18840
refl 18836
law 18842
subst 18839 18835 42 18841 18843
addS 42 0
law 18845
subst 18811 18836 18833 18844 18846
refl 18808
law 18848
subst 18834 18808 18833 18847 18849
= 18805 178
spec 18820 1 18821
refl 18804
law 18853
subst 18851 25 42 18852 18854
subst 18807 18833 18808 18850 18855
subst 18807 18808 18803 18832 18856
subst 18806 18804 18803 18857 18854
+ 18510 5
= 18859 1
+ 206 128
= 18861 207
refl 18751
law 18863
subst 18862 25 42 18852 18864
= 18511 18483
spec 18520 17 18521
spec 18866 1 18867
subst 18860 18751 18803 18865 18868
= 18795 13
= 342 1
= 1 18006
= 18006 1
= 18531 178
refl 18048
law 18875
subst 18874 18047 17 18569 18876
addS 17 0
law 18878
subst 18873 18048 161 18877 18879
refl 17976
law 18881
subst 18872 17976 161 18880 18882
subst 18871 17976 18741 18822 18883
refl 162
law 18885
subst 18870 161 18741 18884 18886
subst 18802 18750 18803 18869 18887
subst 18802 18803 18804 18858 18888
subst 18796 25 5 18801 18889
mp 163 18794 18890
intro 18891
mp 18073 4963 18892
intro 18893
gen 18894
mp 100 4963 18895
intro 18896
dne 18897
intro 18898
gen 18899
gen 18900
mp 169 18793 18901
intro 18902
spec 123 1 4963
+ 106 5
= 18905 18
= 17984 106
= 17983 105
imp 18907 18908
+ 275 17
+ 18910 1
= 18911 8
= 18910 5
imp 18912 18913
all 18914
spec 40 106 4963
spec 18915 17 18916
spec 18909 5 18917
+ 17983 17
= 18919 1
+ 1 18809
+ 126 5
= 1 18922
= 18922 1
+ 17 120
+ 18925 5
= 18926 1
+ 5 17088
spec 18770 1 18771
spec 32 105 18929
+ 17 17983
= 18931 25
refl 18768
law 18933
subst 18932 106 17088 18488 18934
+ 18925 1
+ 17 121
= 18936 18937
= 152 18767
all 18939
spec 23 5 4963
spec 18940 105 18941
spec 18938 1 18942
subst 18927 18768 18928 18935 18943
subst 18927 18928 18921 18930 18944
= 18922 13
spec 18486 5 18487
refl 152
law 18948
subst 18946 128 18809 18947 18949
subst 18924 18826 18921 18945 18950
subst 18923 152 18921 18951 18949
+ 17088 5
+ 5 120
+ 18954 17
= 18955 1
+ 1 128
+ 5 126
= 18958 8
refl 18957
law 18960
subst 18959 128 18809 18947 18961
+ 18954 1
+ 5 121
= 18963 18964
spec 22 105 18828
spec 18965 5 18966
subst 18956 18957 18921 18962 18967
= 18919 42
refl 18905
law 18970
subst 18969 106 17088 18488 18971
subst 18920 18953 18921 18968 18972
subst 18920 18921 152 18952 18973
subst 18920 152 18 4963 18974
mp 18906 18918 18975
mp 107 18904 18976
intro 18977
mp 125 4963 18978
intro 18979
gen 18980
mp 155 4963 18981
intro 18982
dne 18983
intro 18984
gen 18985
gen 18986
gen 18987
mp 160 18903 18988
intro 18989
* 275 105
+ 18991 1
= 18992 139
imp 18993 82
all 18994
imp 18995 82
* 365 120
+ 18997 1
= 18998 18991
imp 18999 82
all 19000
imp 19001 82
* 5 105
* 120 1
+ 19003 19004
+ 18991 19005
= 19006 139
spec 19000 19005 4963
* 17 120
+ 19009 57
+ 18997 19010
* 1 105
= 19011 19012
+ 275 5
+ 365 17
= 1 19015
refl 19014
law 19017
subst 19016 19014 120 4963 19018
subst 17053 120 19014 19019 17055
* 19015 5
+ 19009 19021
+ 18997 19022
* 19015 1
= 19023 19024
= 1 17983
refl 106
law 19027
subst 19026 106 17 4963 19028
subst 18465 17 106 19029 18471
= 19023 1
* 1 275
+ 19003 1540
+ 19032 19033
+ 57 19034
* 19014 106
* 19015 17983
= 1 19037
= 19037 1
+ 5 275
* 19040 17088
+ 17 365
* 19042 18954
= 19043 1
+ 57 19003
+ 19032 1540
+ 19045 19046
* 5 17
+ 19048 19009
* 5 365
* 120 365
+ 19050 19051
+ 19049 19052
= 19053 1
+ 19003 19046
+ 57 19055
+ 19009 19052
+ 19048 19057
+ 19048 1
= 19058 19059
+ 19050 1
+ 19009 19061
+ 19009 1
+ 19050 19063
= 19062 19064
+ 1540 8
+ 1540 1
+ 5 19067
= 19066 19068
all 19069
spec 34 19003 4963
spec 19070 19032 19071
spec 19065 1540 19072
refl 19056
law 19074
subst 19060 19055 19034 19073 19075
+ 19049 1
+ 19048 19063
= 19077 19078
* 17 105
+ 19080 5
+ 19081 1
+ 19080 8
= 19082 19083
all 19084
spec 23 57 4963
spec 19085 19003 19086
spec 19079 19046 19087
subst 19054 19056 19035 19076 19088
* 5 17088
* 275 17088
+ 19090 19091
* 17 18954
* 365 18954
+ 19093 19094
= 19095 1
+ 19045 19091
+ 19049 19094
= 19098 19077
= 19094 1
* 275 1
+ 19101 18991
* 365 5
+ 19103 18997
= 19104 1
+ 19032 18991
+ 19050 18997
= 19107 19061
* 365 1
* 1 365
= 19109 19110
spec 59 275 4963
spec 19111 105 19112
refl 19106
law 19114
subst 19108 18991 1540 19113 19115
+ 1 18997
= 19104 19117
spec 19111 1 19112
refl 19102
law 19120
subst 19118 19101 19032 19119 19121
subst 19105 19106 19046 19116 19122
* 365 8
+ 19103 19109
= 19124 19125
* 229 8
* 229 5
* 229 1
+ 19128 19129
= 19127 19130
all 19131
spec 67 275 4963
spec 19132 1 19133
spec 19126 105 19134
subst 19100 19102 19046 19123 19135
refl 19097
law 19137
subst 19099 19091 19046 19136 19138
+ 1 19094
= 19095 19140
= 19093 1
+ 52 19003
+ 62 19009
+ 1 19009
= 19144 19145
* 1 17
= 63 19147
spec 59 5 4963
spec 19148 1 19149
refl 19143
law 19151
subst 19146 52 57 19150 19152
* 105 8
* 105 1
+ 141 19155
= 19154 19156
all 19157
spec 67 5 4963
spec 19158 1 19159
spec 65 105 19160
subst 19142 19143 19045 19153 19161
refl 19092
law 19163
subst 19141 19090 19045 19162 19164
subst 19096 19097 19047 19139 19165
* 19042 1
+ 63 19109
= 19167 19168
* 128 1
+ 19155 52
= 19170 19171
all 19172
spec 73 5 4963
spec 19173 275 19174
spec 19169 17088 19175
subst 19044 19092 19047 19166 19176
subst 19044 19047 19035 19089 19177
* 19040 106
* 19042 17983
= 19180 19167
refl 19179
law 19182
subst 19181 106 17088 18488 19183
* 1 17983
= 19037 19185
+ 365 1
+ 1 365
= 19187 19188
spec 15 275 4963
spec 19189 5 19190
refl 19036
law 19192
subst 19186 19014 19040 19191 19193
subst 19039 19179 19041 19184 19194
subst 19039 19041 19035 19178 19195
subst 19038 19036 19035 19196 19193
+ 19032 19003
+ 57 19198
+ 1540 19199
+ 19050 19009
+ 19048 19201
+ 19051 19202
= 19203 1
+ 1540 19198
+ 57 19205
+ 19051 19201
+ 19048 19207
= 19208 19059
= 19207 1
+ 1540 19003
+ 19032 19211
+ 19051 19009
+ 19050 19213
= 19214 19061
+ 19051 1
+ 1 19051
= 19216 19217
spec 15 1540 4963
spec 19218 19003 19219
refl 19212
law 19221
subst 19215 19211 19033 19220 19222
+ 19051 19061
+ 19050 19216
= 19224 19225
* 275 229
+ 19227 8
+ 19227 1
+ 5 19229
= 19228 19230
all 19231
spec 34 1540 4963
spec 19232 19032 19233
spec 19226 19003 19234
subst 19210 19212 19034 19223 19235
refl 19206
law 19237
subst 19209 19205 19034 19236 19238
+ 19051 19059
+ 19048 19216
= 19240 19241
spec 19232 57 19233
spec 19242 19198 19243
subst 19204 19206 19035 19239 19244
* 19014 1
+ 19003 19246
+ 1540 19247
+ 19051 19022
= 19249 19216
= 19022 1
+ 57 19032
+ 19003 19252
+ 19048 19050
+ 19009 19254
= 19255 1
+ 19003 19032
+ 57 19257
+ 19009 19050
+ 19048 19259
= 19260 19059
= 19063 19145
spec 15 19003 4963
spec 19262 19032 19263
refl 19258
law 19265
subst 19261 19257 19198 19264 19266
+ 19009 19059
= 19268 19078
spec 19070 57 19071
spec 19269 19032 19270
subst 19256 19258 19199 19267 19271
= 19022 19063
= 19021 1
* 19040 1
* 19042 5
= 19276 1
+ 52 19101
+ 62 19103
= 19279 1
+ 57 19101
+ 19048 19103
= 19282 19059
refl 19281
law 19284
subst 19283 19101 19032 19119 19285
+ 1 19103
= 19279 19287
refl 19278
law 19289
subst 19288 52 57 19150 19290
subst 19280 19281 19252 19286 19291
spec 19169 1 19175
subst 19277 19278 19252 19292 19293
= 19021 57
refl 19246
law 19296
subst 19295 19014 19040 19191 19297
subst 19274 19275 19252 19294 19298
refl 19247
law 19300
subst 19273 19246 19252 19299 19301
subst 19251 19253 19199 19272 19302
refl 19248
law 19304
subst 19250 19247 19199 19303 19305
+ 1 19022
= 19023 19307
+ 18991 19247
refl 19309
law 19310
subst 19308 18991 1540 19113 19311
subst 19031 19248 19200 19306 19312
subst 19031 19200 19035 19245 19313
subst 19031 19035 19036 19197 19314
subst 19025 106 17 19030 19315
subst 19013 19014 120 19020 19316
mp 19007 19008 19317
intro 19318
mp 19002 4963 19319
intro 19320
gen 19321
mp 109 4963 19322
intro 19323
dne 19324
mp 18996 4963 19325
intro 19326
gen 19327
mp 124 4963 19328
intro 19329
dne 19330
intro 19331
intro 19332
gen 19333
gen 19334
gen 19335
gen 19336
mp 151 18990 19337
intro 19338
+ 275 105
+ 19340 1
= 19341 126
imp 19342 82
all 19343
imp 19344 82
+ 365 120
+ 19346 1
= 19347 19340
imp 19348 82
all 19349
imp 19350 82
+ 19340 8
= 19352 126
spec 19349 8 4963
+ 19346 18
= 19355 17088
+ 19015 1
= 19355 19357
= 19355 1
+ 105 275
+ 5 19360
+ 1 19361
+ 19014 106
+ 19015 17983
= 1 19364
= 19364 1
+ 19040 17088
+ 19042 18954
= 19368 1
+ 1 19360
+ 5 19370
spec 32 19360 18929
+ 275 17088
+ 5 19373
+ 365 18954
+ 17 19375
= 19376 25
= 19375 1
+ 1 19340
+ 5 19346
= 19380 8
spec 19189 105 19190
refl 19379
law 19383
subst 19381 19340 19360 19382 19384
+ 365 8
+ 5 19187
= 19386 19387
+ 229 8
+ 229 1
+ 5 19390
= 19389 19391
all 19392
spec 34 275 4963
spec 19393 1 19394
spec 19388 105 19395
subst 19378 19379 19370 19385 19396
refl 19374
law 19398
subst 19377 19373 19370 19397 19399
+ 19042 1
+ 17 19187
= 19401 19402
spec 18940 275 18941
spec 19403 17088 19404
subst 19369 19374 19371 19400 19405
subst 19369 19371 19362 19372 19406
+ 19040 106
+ 19042 17983
= 19409 19401
refl 19408
law 19411
subst 19410 106 17088 18488 19412
+ 1 17983
= 19364 19414
refl 19363
law 19416
subst 19415 19014 19040 19191 19417
subst 19366 19408 19367 19413 19418
subst 19366 19367 19362 19407 19419
subst 19365 19363 19362 19420 19417
+ 19360 13
+ 120 365
+ 5 17
+ 19423 19424
= 19425 1
+ 1 19040
+ 105 19427
+ 5 19042
+ 120 19429
= 19430 1
+ 105 19040
+ 1 19432
+ 120 19042
+ 5 19434
= 19435 8
+ 120 25
= 19437 18937
spec 18499 5 18500
spec 19438 275 19439
refl 19433
law 19441
subst 19436 19432 19361 19440 19442
+ 120 8
= 19444 18964
spec 18499 1 18500
spec 19445 19040 19446
subst 19431 19433 19362 19443 19447
+ 275 13
+ 105 19449
+ 365 19424
+ 120 19451
= 19452 121
= 19451 1
+ 1 19014
+ 5 19015
= 19456 8
refl 19455
law 19458
subst 19457 19014 19040 19191 19459
spec 19388 5 19395
subst 19454 19455 19427 19460 19461
refl 19450
law 19463
subst 19453 19449 19427 19462 19464
+ 19423 1
+ 120 19187
= 19466 19467
+ 19014 1
= 19469 18495
all 19470
spec 23 105 4963
spec 19471 275 19472
spec 19468 13 19473
subst 19426 19450 19428 19465 19474
subst 19426 19428 19362 19448 19475
+ 19360 8
+ 19423 18
= 19478 19466
refl 19477
law 19480
subst 19479 8 13 18746 19481
+ 1 18
= 19355 19483
refl 19352
law 19485
subst 19484 19340 19360 19382 19486
subst 19359 19477 19422 19482 19487
subst 19359 19422 19362 19476 19488
subst 19359 19362 19363 19421 19489
subst 19358 106 17 19030 19490
subst 19356 19014 120 19020 19491
mp 19353 19354 19492
intro 19493
mp 19351 4963 19494
intro 19495
gen 19496
mp 109 4963 19497
intro 19498
dne 19499
mp 19345 4963 19500
intro 19501
gen 19502
mp 124 4963 19503
intro 19504
dne 19505
intro 19506
intro 19507
gen 19508
gen 19509
gen 19510
gen 19511
mp 138 19339 19512
intro 19513
= 18496 105
imp 19515 82
all 19516
imp 19517 82
= 19444 17
spec 19516 8 4963
+ 275 18
= 19521 1
= 19521 13
= 1 120
= 1 18910
refl 17983
law 19526
subst 19525 17983 105 4963 19527
refl 105
law 19529
subst 19524 105 17983 19528 19530
+ 1 18954
+ 18910 5
= 1 19533
= 19533 1
+ 17 275
+ 19536 5
= 19537 1
+ 5 17087
spec 32 120 18929
+ 17 19014
= 19541 25
= 18496 17092
spec 15 120 4963
spec 19543 1 19544
refl 18964
law 19546
subst 19542 121 17087 19545 19547
+ 19536 1
+ 17 18496
= 19549 19550
spec 18940 120 18941
spec 19551 1 19552
subst 19538 18964 19539 19548 19553
subst 19538 19539 19532 19540 19554
= 19533 13
spec 19543 5 19544
refl 17984
law 19558
subst 19556 17983 18954 19557 19559
subst 19535 18963 19532 19555 19560
subst 19534 17984 19532 19561 19559
+ 120 13
+ 275 19424
= 19564 1
+ 5 18910
= 19566 8
refl 19414
law 19568
subst 19567 17983 18954 19557 19569
all 19388
spec 34 120 4963
spec 19571 1 19572
spec 18498 5 19573
subst 19565 19414 19532 19570 19574
= 19521 18496
refl 19444
law 19577
subst 19576 8 13 18746 19578
subst 19522 19563 19532 19575 19579
subst 19522 19532 17984 19562 19580
subst 19523 17983 105 19531 19581
subst 19522 106 17 19030 19582
mp 19519 19520 19583
intro 19584
mp 19518 4963 19585
intro 19586
gen 19587
mp 109 4963 19588
intro 19589
dne 19590
mp 17992 4963 19591
intro 19592
gen 19593
mp 109 4963 19594
intro 19595
dne 19596
intro 19597
intro 19598
gen 19599
gen 19600
gen 19601
mp 119 19514 19602
intro 19603
= 18045 1
spec 99 0 4963
= 18047 1
subst 19607 5 1 4963 18051
mp 19605 19606 19608
intro 19609
intro 19610
gen 19611
gen 19612
mp 104 19604 19613
intro 19614
= 18018 178
spec 93 206 4963
= 1 6
subst 19618 178 207 18103 18705
subst 18090 207 178 19619 18086
mp 19616 19617 19620
intro 19621
gen 19622
mp 96 19615 19623
intro 19624
spec 88 1 4963
spec 3 1 4963
mp 3 19626 19627
intro 19628
gen 19629
mp 91 19625 19630
intro 19631
= 18091 1
spec 83 0 4963
mp 19633 19634 18095
intro 19635
gen 19636
mp 86 19632 19637
intro 19638
* 62 178
* 5 178
* 17 19641
= 19640 19642
imp 77 19643
all 19644
* 52 0
* 1 0
* 5 19647
= 19646 19648
ind 77
* 62 0
= 19651 1
= 0 1
* 5 0
* 17 0
= 19655 63
= 1 19654
mul0 1
law 19658
refl 19647
law 19660
subst 19657 19647 0 19659 19661
refl 19654
law 19663
subst 19656 0 19647 19662 19664
= 1 19655
mul0 5
law 19667
subst 19666 19654 0 19668 19664
subst 19653 19654 19648 19665 19669
mul0 52
law 19671
subst 19652 0 19648 19670 19672
mp 19649 19650 19673
* 105 17
* 19675 6
= 19676 1
+ 75 62
* 19675 5
+ 19679 19675
= 19680 1
+ 76 62
* 105 62
+ 19683 19675
= 19684 1
+ 52 5
* 17 19686
+ 62 17
* 105 19688
= 19689 19155
* 17 6
= 1 19691
mulS 5 1
law 19693
refl 19641
law 19695
subst 19692 19641 19686 19694 19696
refl 19687
law 19698
subst 19690 19686 19641 19697 19699
= 1 19689
+ 62 1
* 105 19702
+ 19683 19155
= 19703 19704
* 120 8
* 120 5
+ 19707 19004
= 19706 19708
all 19709
spec 67 17 4963
spec 19710 52 19711
spec 19705 5 19712
subst 19701 19687 19682 19713 19699
subst 19685 19687 19642 19700 19714
+ 1 19675
= 19680 19716
refl 19678
law 19718
subst 19717 75 76 4963 19719
subst 19681 19682 19642 19715 19720
mulS 62 1
law 19722
subst 19677 19678 19642 19721 19723
intro 19724
gen 19725
mp 19645 19674 19726
gen 19727
gen 19728
mp 80 19639 19729
intro 19730
+ 105 17
* 19732 5
= 19733 1
* 1 18
* 5 19732
= 19736 1
+ 19147 57
+ 19003 19048
= 19739 1
+ 63 57
+ 141 19048
+ 141 1
= 19742 19743
spec 59 1 4963
spec 58 5 19745
refl 19741
law 19747
subst 19744 57 52 19746 19748
+ 1 19048
= 19739 19750
spec 58 17 19745
refl 19738
law 19753
subst 19751 19147 63 19752 19754
subst 19740 19741 70 19749 19755
* 5 106
+ 19003 52
= 19757 19758
spec 67 1 4963
spec 66 17 19760
spec 19759 5 19761
subst 19737 19738 70 19756 19762
* 19732 1
* 1 19732
= 19764 19765
spec 59 18 4963
spec 19766 1 19767
subst 19734 19735 70 19763 19768
gen 19769
gen 19770
gen 19771
mp 74 19731 19772
intro 19773
* 17 18716
* 17 178
+ 62 19776
= 19775 19777
imp 65 19778
all 19779
* 5 18091
+ 52 19654
= 19781 19782
ind 65
* 17 18045
= 19785 1
= 62 1
+ 52 0
+ 62 0
= 19789 19702
refl 19788
law 19791
subst 19790 0 19654 19669 19792
= 1 19789
add0 52
law 19795
subst 19794 19788 52 19796 19792
subst 19787 19788 19782 19793 19797
= 19785 63
refl 19781
law 19800
subst 19799 18091 1 18095 19801
subst 19786 52 19782 19798 19802
mp 19783 19784 19803
* 105 18730
= 19805 1
* 17 9
* 105 942
= 19808 1
+ 61 17
* 105 18
+ 19811 105
= 19812 1
+ 64 17
+ 19675 141
+ 19815 105
= 19816 1
+ 63 17
+ 62 19818
+ 141 105
+ 19675 19820
+ 19675 1
= 19821 19822
* 105 6
= 1 19824
mulS 17 1
law 19826
refl 19776
law 19828
subst 19825 19776 19818 19827 19829
refl 19819
law 19831
subst 19823 19818 19776 19830 19832
+ 19815 1
+ 19675 19743
= 19834 19835
* 120 105
+ 19837 5
+ 19838 1
+ 19837 8
= 19839 19840
all 19841
spec 23 62 4963
spec 19842 63 19843
spec 19836 17 19844
subst 19817 19819 19777 19833 19845
= 19812 17088
refl 19810
law 19848
subst 19847 61 64 4963 19849
subst 19813 19814 19777 19846 19850
mulS 17 8
law 19852
subst 19809 19810 19777 19851 19853
= 19805 19155
addS 5 1
law 19856
refl 19775
law 19858
subst 19855 18716 9 19857 19859
subst 19806 19807 19777 19854 19860
intro 19861
gen 19862
mp 19780 19804 19863
gen 19864
gen 19865
mp 68 19774 19866
intro 19867
= 19641 17678
imp 58 19869
all 19870
= 19647 48
ind 58
= 19654 1
* 0 5
= 1 19875
spec 49 1 4963
refl 48
law 19878
subst 19876 48 0 19877 19879
subst 19874 0 48 19880 19659
mp 19872 19873 19881
= 19691 1
= 19688 1
+ 57 5
* 6 17
= 1 19886
spec 55 1 4963
spec 54 5 19888
refl 17678
law 19890
subst 19887 17678 19885 19889 19891
= 19688 42
refl 19686
law 19894
subst 19893 52 57 4963 19895
subst 19884 19885 17678 19892 19896
subst 19883 19686 17678 19897 19694
intro 19898
gen 19899
mp 19871 19882 19900
gen 19901
mp 60 19868 19902
intro 19903
* 6 178
+ 19641 178
= 19905 19906
imp 54 19907
all 19908
+ 19647 0
= 17799 19910
ind 54
= 17803 1
+ 19654 0
= 1 19914
add0 19647
law 19916
refl 19910
law 19918
subst 19915 19910 19647 19917 19919
subst 19653 19647 19910 19920 19662
subst 19913 0 19910 19921 17807
mp 19911 19912 19922
* 161 6
= 19924 1
* 161 5
+ 19926 161
= 19927 1
+ 53 6
+ 62 5
+ 19930 161
= 19931 1
+ 53 5
s 19933
+ 19930 17
s 19935
= 19936 1
+ 19686 1
s 19938
+ 19688 5
s 19940
= 19941 1
+ 19686 178
+ 19688 6
= 19944 18718
refl 19943
law 19946
subst 19945 19686 19641 19697 19947
= 1 19944
addS 19686 1
law 19950
subst 19949 19943 19939 19951 19947
subst 19942 19943 19906 19948 19952
= 19936 178
+ 19930 1
+ 19702 5
= 19955 19956
+ 19675 5
+ 19958 1
+ 19822 5
= 19959 19960
all 19961
spec 29 52 4963
spec 19962 1 19963
spec 19957 5 19964
refl 19934
law 19966
subst 19954 19933 19938 19965 19967
subst 19937 19939 19906 19953 19968
addS 53 5
law 19970
subst 19932 19934 19906 19969 19971
= 19927 18722
subst 19973 51 53 4963 17933
subst 19928 19929 19906 19972 19974
mulS 6 1
law 19976
subst 19925 17931 19906 19975 19977
intro 19978
gen 19979
mp 19909 19923 19980
gen 19981
mp 56 19904 19982
intro 19983
* 0 178
= 19985 0
imp 49 19986
all 19987
* 0 0
= 19989 0
ind 49
mul0 0
law 19992
mp 19990 19991 19993
* 0 6
= 19995 1
+ 48 0
+ 19875 0
= 19998 1
add0 48
law 20000
subst 19999 48 0 4963 20001
mulS 0 1
law 20003
subst 19996 19997 0 20002 20004
intro 20005
gen 20006
mp 19988 19994 20007
mp 50 19984 20008
intro 20009
= 106 25
imp 20011 17084
= 121 8
= 120 5
imp 20013 20014
all 20015
spec 40 17 4963
spec 20016 5 20017
spec 20012 1 20018
= 128 1
= 18809 1
spec 14 5 18085
subst 20021 13 8 20022 4963
subst 20020 42 8 20023 18852
mp 36 20019 20024
intro 20025
gen 20026
gen 20027
gen 20028
mp 47 20010 20029
intro 20030
+ 17 178
= 20032 18716
imp 20033 37
imp 38 20034
all 20035
= 18045 18091
imp 20037 97
ind 38
subst 19607 18091 1 18095 4963
subst 16267 18045 1 20040 18737
intro 20041
mp 20038 20039 20042
= 18804 9
inj 25 8
law 20045
+ 105 6
= 20047 1
subst 20048 18716 9 19857 4963
= 1 20047
addS 17 1
law 20051
refl 20032
law 20053
subst 20050 20032 18804 20052 20054
subst 18807 20032 9 20049 20055
mp 20044 20046 20056
mp 36 4963 20057
intro 20058
intro 20059
gen 20060
mp 20036 20043 20061
gen 20062
gen 20063
mp 41 20031 20064
intro 20065
+ 105 18
= 20067 1
+ 19732 5
= 20069 1
+ 19424 1
+ 17 105
+ 20072 1
+ 17 106
= 20073 20074
spec 18940 17 18941
spec 20075 1 20076
= 20069 13
spec 18820 5 18821
refl 19
law 20080
subst 20078 18 19424 20079 20081
subst 20070 20071 31 20077 20082
= 1 20069
+ 19732 1
+ 105 25
= 20085 20086
= 17984 19444
all 20088
spec 23 17 4963
spec 20089 5 20090
spec 20087 1 20091
subst 20084 19 20 20092 20081
subst 20068 19 31 20083 20093
gen 20094
gen 20095
gen 20096
mp 35 20066 20097
intro 20098
+ 17 13
+ 128 17
= 1 20101
spec 20089 1 20090
spec 18939 5 20103
refl 26
law 20105
subst 20102 26 20100 20104 20106
= 20067 106
refl 20
law 20109
subst 20108 8 13 18746 20110
subst 20068 20100 26 20107 20111
subst 20070 20 26 20112 20092
gen 20113
gen 20114
gen 20115
mp 30 20099 20116
intro 20117
+ 18 178
+ 17 18716
= 20119 20120
imp 21 20121
all 20122
+ 8 0
+ 5 18091
= 20124 20125
ind 21
+ 18 0
= 20128 1
= 18 25
= 1 18045
refl 18091
law 20132
subst 20131 18091 1 18095 20133
refl 8
law 20135
subst 20130 1 18091 20134 20136
add0 8
law 20138
subst 20129 8 20125 20137 20139
mp 20126 20127 20140
+ 19732 6
= 20142 1
s 19
s 20069
= 20145 1
s 20
s 20067
= 20148 1
+ 17 9
+ 105 942
= 20151 106
= 1 18730
subst 20153 18716 9 19857 18777
refl 20150
law 20155
subst 20152 9 18716 20154 20156
= 1 20151
addS 17 8
law 20159
subst 20158 20150 20147 20160 20156
subst 20149 20150 20120 20157 20161
= 20145 178
refl 20144
law 20164
subst 20163 19 20 4963 20165
subst 20146 20147 20120 20162 20166
addS 18 1
law 20168
subst 20143 20144 20120 20167 20169
intro 20170
gen 20171
mp 20123 20141 20172
gen 20173
gen 20174
mp 24 20118 20175
intro 20176
+ 178 5
= 18716 20178
imp 14 20179
all 20180
= 18091 2
ind 14
+ 0 5
= 1 20184
refl 2
law 20186
subst 20185 2 1 19627 20187
subst 19605 1 2 20188 18095
mp 20182 20183 20189
= 942 1
s 13
+ 6 17
= 1 20193
spec 11 1 4963
spec 10 5 20195
refl 20178
law 20197
subst 20194 20178 20192 20196 20198
= 942 178
refl 9
law 20201
subst 20200 8 13 4963 20202
subst 20191 20192 20178 20199 20203
subst 18731 9 20178 20204 19857
intro 20205
gen 20206
mp 20181 20190 20207
gen 20208
mp 16 20177 20209
intro 20210
+ 6 178
s 18716
= 20212 20213
imp 10 20214
all 20215
+ 178 0
= 20217 18092
ind 10
+ 6 0
= 20220 1
subst 18680 1 18091 20134 18705
add0 178
law 20223
subst 20221 178 18092 20222 20224
mp 20218 20219 20225
+ 161 6
= 20227 1
s 7
s 18732
= 20230 1
s 9
s 942
= 20233 178
refl 20232
law 20235
subst 20234 9 18716 20154 20236
= 20230 178
refl 20229
law 20239
subst 20238 7 9 4963 20240
subst 20231 20232 20213 20237 20241
addS 6 1
law 20243
subst 20228 20229 20213 20242 20244
intro 20245
gen 20246
mp 20216 20226 20247
gen 20248
mp 12 20211 20249
intro 20250
+ 0 178
= 20252 178
imp 3 20253
all 20254
+ 0 0
= 20256 0
ind 3
add0 0
law 20259
mp 20257 20258 20260
+ 0 6
= 20262 1
s 2
s 20184
= 20265 178
refl 20264
law 20267
subst 20266 2 1 4963 20268
addS 0 1
law 20270
subst 20263 20264 178 20269 20271
intro 20272
gen 20273
mp 20255 20261 20274
mp 4 20251 20275"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    ((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n0) → False)) → False) → ((n11 = ((n0 * n10) + n9)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n0) → False)) → False) → ((n10 = ((n0 * n9) + n8)) → False)) → False))))))))) → False)) → False) → False)) → False) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n9) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n9) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n1))) + n16)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n3))) → False)) → False) → (((∀ n20 : Nat, ((n2 = ((n20 * (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n3))) + n17)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n13) * n7))) → False)) → False) → (((∀ n20 : Nat, ((n6 = ((n20 * (Nat.succ ((Nat.succ n13) * n7))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n20 : Nat, (((n18 + n20) = n8) → False)) → False) → ((n18 + n19) = n8)) → ((((∀ n20 : Nat, (((n8 + n20) = n18) → False)) → False) → (n19 = 0)) → False)) → False) → ((n15 = ((n16 * n18) + (n17 * n19))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n4) * n2))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ n3) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n2))) → False)) → False) → (((∀ n11 : Nat, ((n1 = ((n11 * (Nat.succ ((Nat.succ n7) * n2))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n0) → False)) → False) → ((n10 = ((n0 * n9) + n8)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n11) + n15) = n9) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n4) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n3))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((n13 + n14) + n15) = n10) → False)) → False) → (((n13 * n14) = 0) → False)) → False))))))))) → (((∀ n11 : Nat, ((((Nat.succ n5) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n11) * n7))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ n8)) → False)) → False))))) → (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((n11 + n13) = n4) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n11) * n14))) + n12)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n11) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n1))) → False)) → False) → (((∀ n22 : Nat, ((n0 = ((n22 * (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n1))) + n18)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n3))) → False)) → False) → (((∀ n22 : Nat, ((n2 = ((n22 * (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n3))) + n19)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n15) * n7))) → False)) → False) → (((∀ n22 : Nat, ((n6 = ((n22 * (Nat.succ ((Nat.succ n15) * n7))) + n20)) → False)) → False) → False)) → False) → ((((((((∀ n22 : Nat, (((n20 + n22) = n8) → False)) → False) → ((n20 + n21) = n8)) → ((((∀ n22 : Nat, (((n8 + n22) = n20) → False)) → False) → (n21 = 0)) → False)) → False) → ((n17 = ((n18 * n20) + (n19 * n21))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((n12 + n13) = (n11 * (n10 * n8))) → False)) → False))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n0) → False)) → False) → ((n11 = ((n0 * n10) + n9)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n7) → False)) → False))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n11) + n15) = n4) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n5) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n3))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((n13 + n14) + n15) = n6) → False)) → False) → (((n13 * n14) = 0) → False)) → False))))))))) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n5) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ n7))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ n7)))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n5) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n4) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ ((n5 * n6) * n7)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ ((n5 * n6) * n7))))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n4) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n8) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n9) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n20 : Nat, ((n14 = ((n20 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n10) + n20) = (Nat.succ ((Nat.succ n5) * n15))) → False)) → False) → (((∀ n20 : Nat, ((n14 = ((n20 * (Nat.succ ((Nat.succ n5) * n15))) + n10)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n20) + n24) = n5) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n13))) → False)) → False) → (((∀ n24 : Nat, ((n12 = ((n24 * (Nat.succ ((Nat.succ n20) * n13))) + n21)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n15))) → False)) → False) → (((∀ n24 : Nat, ((n14 = ((n24 * (Nat.succ ((Nat.succ n20) * n15))) + n22)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n15))) → False)) → False) → (((∀ n24 : Nat, ((n14 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n15))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ n7)) → False)) → False) → ((n23 = (((Nat.succ n7) * n22) + n21)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n4) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ n20) * n17))) + n21)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ 0) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n5) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n21)) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n24) + n25) = n5) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((((((∀ n31 : Nat, ((((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1))) → False)) → False) → (((∀ n31 : Nat, ((n0 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1))) + n27)) → False)) → False) → False)) → False) → (((((((∀ n31 : Nat, ((((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3))) → False)) → False) → (((∀ n31 : Nat, ((n2 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3))) + n28)) → False)) → False) → False)) → False) → (((((((∀ n31 : Nat, ((((Nat.succ n29) + n31) = (Nat.succ ((Nat.succ n24) * n13))) → False)) → False) → (((∀ n31 : Nat, ((n12 = ((n31 * (Nat.succ ((Nat.succ n24) * n13))) + n29)) → False)) → False) → False)) → False) → ((((((((∀ n31 : Nat, (((n29 + n31) = n7) → False)) → False) → ((n29 + n30) = n7)) → ((((∀ n31 : Nat, (((n7 + n31) = n29) → False)) → False) → (n30 = 0)) → False)) → False) → ((n26 = ((n27 * n29) + (n28 * n30))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ (n25 + n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 + n26))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n11) + n20) = (Nat.succ ((Nat.succ n4) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n11)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n20) + n24) = n4) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n17))) → False)) → False) → (((∀ n24 : Nat, ((n16 = ((n24 * (Nat.succ ((Nat.succ n20) * n17))) + n21)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ n20) * n19))) + n22)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n23 = (((Nat.succ ((n5 * n6) * n7)) * n22) + n21)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n0)) ∧ (n11 = ((n0 * n10) + n9)))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n0)) ∧ (n10 = ((n0 * n9) + n8))))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n9) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n9)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n1))) + n16)))) ∧ (((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n3)))) ∧ (∃ n20 : Nat, (n2 = ((n20 * (Nat.succ ((Nat.succ ((n5 * n4) + n13)) * n3))) + n17)))) ∧ (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n13) * n7)))) ∧ (∃ n20 : Nat, (n6 = ((n20 * (Nat.succ ((Nat.succ n13) * n7))) + n18)))) ∧ ((((∃ n20 : Nat, ((n18 + n20) = n8)) → ((n18 + n19) = n8)) ∧ ((∃ n20 : Nat, ((n8 + n20) = n18)) → (n19 = 0))) ∧ (n15 = ((n16 * n18) + (n17 * n19))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15)))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n3)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n4) * n2))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ n3) * n5))) + n6)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n2)))) ∧ (∃ n11 : Nat, (n1 = ((n11 * (Nat.succ ((Nat.succ n7) * n2))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n0)) ∧ (n10 = ((n0 * n9) + n8))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n11) + n15) = n9)) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n4)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n1))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n3))) + n14)))) → ((∃ n15 : Nat, (((n13 + n14) + n15) = n10)) ∧ ((n13 * n14) = 0)))))))))) → ((∃ n11 : Nat, (((Nat.succ n5) + n11) = n9)) → ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n11) * n7))) + n12)))) → (∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ n8))))))) → (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, ((n11 + n13) = n4)) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n11) * n14))) + n12)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n11)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n1)))) ∧ (∃ n22 : Nat, (n0 = ((n22 * (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n1))) + n18)))) ∧ (((∃ n22 : Nat, (((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n3)))) ∧ (∃ n22 : Nat, (n2 = ((n22 * (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n3))) + n19)))) ∧ (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n15) * n7)))) ∧ (∃ n22 : Nat, (n6 = ((n22 * (Nat.succ ((Nat.succ n15) * n7))) + n20)))) ∧ ((((∃ n22 : Nat, ((n20 + n22) = n8)) → ((n20 + n21) = n8)) ∧ ((∃ n22 : Nat, ((n8 + n22) = n20)) → (n21 = 0))) ∧ (n17 = ((n18 * n20) + (n19 * n21))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) → (∃ n13 : Nat, ((n12 + n13) = (n11 * (n10 * n8)))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n0)) ∧ (n11 = ((n0 * n10) + n9))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n7)))))))) → (∃ n8 : Nat, (((Nat.succ n6) + n8) = n7)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n11) + n15) = n4)) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n5)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n1))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n5) + n12)) * n3))) + n14)))) → ((∃ n15 : Nat, (((n13 + n14) + n15) = n6)) ∧ ((n13 * n14) = 0)))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n5)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ n7))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ n7)))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n5) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n8)))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n4)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ ((n5 * n6) * n7)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ ((n5 * n6) * n7))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n4) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n9)))))))) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n8)) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n9)) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, ((((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n20 : Nat, (n14 = ((n20 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) ∧ (((∃ n20 : Nat, (((Nat.succ n10) + n20) = (Nat.succ ((Nat.succ n5) * n15)))) ∧ (∃ n20 : Nat, (n14 = ((n20 * (Nat.succ ((Nat.succ n5) * n15))) + n10)))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n20) + n24) = n5)) → (((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n13)))) ∧ (∃ n24 : Nat, (n12 = ((n24 * (Nat.succ ((Nat.succ n20) * n13))) + n21)))) → (((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n15)))) ∧ (∃ n24 : Nat, (n14 = ((n24 * (Nat.succ ((Nat.succ n20) * n15))) + n22)))) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n15)))) ∧ (∃ n24 : Nat, (n14 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n15))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ n7))) ∧ (n23 = (((Nat.succ n7) * n22) + n21))))))))))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n4)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ n20) * n17))) + n21)))) → (∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ 0) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + 0)))) ∧ (((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n5) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n21)))) ∧ (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n24) + n25) = n5)) → (∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (((∃ n31 : Nat, (((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1)))) ∧ (∃ n31 : Nat, (n0 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n1))) + n27)))) ∧ (((∃ n31 : Nat, (((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3)))) ∧ (∃ n31 : Nat, (n2 = ((n31 * (Nat.succ ((Nat.succ ((n20 * n5) + n24)) * n3))) + n28)))) ∧ (((∃ n31 : Nat, (((Nat.succ n29) + n31) = (Nat.succ ((Nat.succ n24) * n13)))) ∧ (∃ n31 : Nat, (n12 = ((n31 * (Nat.succ ((Nat.succ n24) * n13))) + n29)))) ∧ ((((∃ n31 : Nat, ((n29 + n31) = n7)) → ((n29 + n30) = n7)) ∧ ((∃ n31 : Nat, ((n7 + n31) = n29)) → (n30 = 0))) ∧ (n26 = ((n27 * n29) + (n28 * n30))))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ (n25 + n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 + n26))))))))))))))))))) ∧ (((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + 0)))) ∧ (((∃ n20 : Nat, (((Nat.succ n11) + n20) = (Nat.succ ((Nat.succ n4) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n11)))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n20) + n24) = n4)) → (((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n20) * n17)))) ∧ (∃ n24 : Nat, (n16 = ((n24 * (Nat.succ ((Nat.succ n20) * n17))) + n21)))) → (((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ n20) * n19))) + n22)))) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n23 = (((Nat.succ ((n5 * n6) * n7)) * n22) + n21))))))))))))))))))))))))))))))))))))))))))))))) :=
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
