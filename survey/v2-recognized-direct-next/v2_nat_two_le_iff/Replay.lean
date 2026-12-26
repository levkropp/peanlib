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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
= 3 0
imp 11 7
= 3 1
imp 13 7
imp 14 7
imp 12 15
imp 16 7
imp 10 17
imp 17 10
imp 19 7
imp 18 20
imp 21 7
all 22"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
v n3
+ 49 1
= 50 17
imp 51 44
all 52
imp 53 44
= 25 5
imp 55 44
all 56
imp 57 44
= 50 5
imp 59 44
all 60
imp 61 44
imp 58 62
imp 54 63
all 64
all 65
all 66
= 7 5
imp 68 44
all 69
imp 70 44
imp 71 44
all 72
= 1 0
imp 74 44
s 1
= 5 76
imp 77 44
all 78
imp 79 44
imp 75 80
all 81
= 5 1
imp 83 44
s 17
+ 85 1
= 86 5
imp 87 44
all 88
imp 89 44
imp 84 90
imp 58 91
all 92
all 93
s 0
= 1 95
imp 96 44
imp 97 44
imp 75 98
imp 99 44
s 95
+ 101 1
= 102 5
imp 103 44
all 104
imp 105 44
imp 100 106
imp 106 100
hyp
+ 95 1
= 110 0
imp 111 44
all 112
imp 113 44
spec 72 0 109
= 102 0
imp 116 44
all 117
imp 118 44
= 110 101
imp 120 44
all 121
imp 122 44
= 110 5
imp 124 44
all 125
imp 126 44
imp 106 127
imp 123 128
= 110 17
imp 130 44
all 131
imp 132 44
imp 58 127
imp 133 134
all 135
spec 66 95 109
spec 136 101 137
spec 129 0 138
+ 95 95
= 140 101
spec 121 95 109
= 1 101
= 1 140
= 140 1
+ 95 0
s 146
= 147 76
add0 95
law 149
refl 147
law 151
subst 148 146 95 150 152
addS 95 0
law 154
subst 145 147 101 153 155
refl 140
law 157
subst 144 140 101 156 158
refl 101
law 160
subst 143 101 140 159 161
mp 141 142 162
intro 163
mp 123 139 164
subst 106 1 0 109 109
mp 119 165 166
mp 114 115 167
intro 168
mp 75 109 169
= 102 95
imp 171 44
all 172
imp 173 44
spec 72 95 109
= 102 101
imp 176 44
all 177
imp 178 44
imp 106 106
imp 179 180
= 102 17
imp 182 44
all 183
imp 184 44
imp 58 106
imp 185 186
all 187
spec 66 101 109
spec 188 101 189
spec 181 95 190
+ 101 0
= 192 101
spec 177 0 109
= 192 1
+ 140 0
add0 140
law 197
+ 1 0
= 192 199
refl 192
law 201
subst 200 101 140 159 202
subst 195 196 140 198 203
subst 195 140 101 162 204
mp 193 194 205
intro 206
mp 179 191 207
subst 106 1 95 109 109
mp 174 208 209
mp 174 175 210
intro 211
mp 97 170 212
intro 213
intro 214
mp 108 109 215
= 95 1
imp 217 44
imp 218 106
imp 127 219
spec 93 95 109
spec 220 1 221
= 0 1
imp 223 44
imp 224 127
imp 47 225
spec 93 0 109
spec 226 1 227
spec 47 1 109
mp 47 228 229
mp 75 109 109
intro 231
intro 232
mp 99 109 233
intro 234
dne 235
refl 0
law 237
subst 74 0 1 109 238
mp 74 236 239
intro 240
mp 224 230 241
mp 127 222 242
mp 97 109 109
intro 244
intro 245
mp 99 109 246
intro 247
dne 248
refl 95
law 250
subst 96 95 1 109 251
mp 96 249 252
intro 253
mp 218 243 254
intro 255
mp 107 216 256
intro 257
gen 258
intro 259
s 49
+ 261 1
= 262 17
imp 263 44
all 264
imp 265 44
spec 81 1 109
mp 75 267 109
v n4
s 269
+ 270 1
= 271 49
imp 272 44
all 273
imp 274 44
spec 273 1 109
+ 270 5
= 277 1
+ 49 5
= 1 49
+ 269 17
= 1 281
refl 279
law 283
subst 282 279 17 109 284
refl 17
law 286
subst 280 17 279 285 287
+ 269 1
= 277 289
= 1 17
refl 5
law 292
subst 291 5 76 109 293
+ 1 49
+ 95 295
+ 49 76
+ 269 6
= 1 298
= 298 1
+ 49 110
+ 95 5
+ 269 302
= 303 1
+ 95 50
+ 269 5
+ 95 306
= 307 110
+ 1 269
= 289 309
spec 15 49 109
spec 310 1 311
refl 305
law 313
subst 308 50 295 312 314
+ 269 110
+ 95 289
= 316 317
v n5
+ 319 8
+ 319 1
+ 5 321
= 320 322
all 323
spec 29 49 109
spec 324 95 325
spec 318 1 326
subst 304 305 296 315 327
= 298 289
= 6 1
+ 1 95
spec 15 1 109
spec 14 95 332
+ 5 95
= 1 334
= 334 1
s 199
+ 5 0
s 338
= 339 76
add0 1
law 341
refl 337
law 343
subst 340 199 1 342 344
addS 1 0
law 346
subst 336 337 76 345 347
refl 331
law 349
subst 335 331 76 348 350
subst 330 331 110 333 351
refl 297
law 353
subst 329 76 110 352 354
subst 300 301 296 328 355
subst 299 297 296 356 354
+ 95 49
+ 358 1
+ 95 269
+ 360 5
= 361 1
+ 360 1
= 363 317
+ 302 1
+ 95 8
= 365 366
all 367
spec 23 95 109
spec 368 49 369
spec 364 1 370
subst 362 305 296 315 371
= 277 13
= 270 1
+ 49 95
spec 310 95 311
+ 269 95
= 1 377
= 377 1
+ 49 0
s 380
+ 269 0
s 382
= 383 76
add0 49
law 385
refl 381
law 387
subst 384 380 49 386 388
addS 49 0
law 390
subst 379 381 261 389 391
refl 375
law 393
subst 378 375 261 392 394
subst 374 375 358 376 395
refl 262
law 397
subst 373 261 358 396 398
subst 278 359 296 372 399
subst 278 296 297 357 400
subst 290 76 5 294 401
subst 278 279 17 288 402
mp 263 276 403
intro 404
mp 275 109 405
intro 406
gen 407
mp 79 268 408
intro 409
dne 410
mp 266 109 411
intro 412
= 49 1
= 49 50
= 1 5
refl 1
law 417
subst 416 1 0 109 418
= 1 380
+ 17 0
add0 17
law 422
refl 421
law 424
subst 420 421 17 423 425
subst 415 0 1 419 426
subst 414 25 5 109 427
mp 32 109 428
intro 429
dne 430
mp 266 109 431
intro 432
mp 75 413 433
intro 434
dne 435
mp 266 109 436
intro 437
gen 438
mp 57 109 439
intro 440
dne 441
intro 442
intro 443
gen 444
gen 445
mp 94 260 446
intro 447
= 76 0
imp 449 44
= 6 76
imp 451 44
all 452
imp 453 44
imp 450 454
imp 81 455
all 456
= 0 0
imp 458 44
= 0 76
imp 460 44
all 461
imp 462 44
imp 459 463
ind 81
mp 458 109 238
intro 466
dne 467
intro 468
mp 464 465 469
= 76 76
spec 452 1 109
refl 76
law 473
mp 471 472 474
intro 475
intro 476
intro 477
gen 478
mp 457 470 479
mp 82 448 480
intro 481
nz 1
law 483
+ 5 76
= 485 338
+ 1 6
= 487 199
= 6 0
imp 488 489
+ 1 85
= 491 13
= 85 5
imp 492 493
all 494
spec 41 76 109
spec 495 0 496
spec 490 5 497
+ 17 6
= 499 1
+ 85 5
= 501 1
= 1 421
add0 5
law 504
refl 338
law 506
subst 503 338 5 505 507
subst 502 5 338 508 109
+ 95 13
= 1 501
+ 95 17
+ 512 5
= 513 1
+ 95 18
= 515 110
= 25 37
spec 15 5 109
spec 517 1 518
refl 366
law 520
subst 516 8 13 519 521
+ 512 1
+ 95 25
= 523 524
spec 368 5 369
spec 525 1 526
subst 514 366 510 522 527
= 501 13
= 85 1
spec 517 95 518
+ 17 95
= 1 532
= 532 1
s 421
= 535 76
refl 339
law 537
subst 536 338 5 505 538
addS 5 0
law 540
subst 534 339 6 539 541
refl 334
law 543
subst 533 334 6 542 544
subst 530 334 302 531 545
refl 7
law 547
subst 529 6 302 546 548
subst 502 365 510 528 549
subst 511 7 510 550 548
+ 5 110
+ 17 302
= 553 1
+ 17 110
= 555 524
+ 49 8
+ 5 50
= 557 558
all 559
spec 29 5 109
spec 560 95 561
spec 556 1 562
subst 554 366 510 522 563
= 499 25
refl 485
law 566
subst 565 76 110 352 567
subst 500 552 510 564 568
subst 500 510 7 551 569
subst 500 7 338 509 570
mp 486 498 571
mp 449 484 572
mp 44 109 573
intro 574
gen 575
mp 70 109 576
intro 577
dne 578
intro 579
gen 580
mp 73 482 581
intro 582
= 289 17
imp 584 44
all 585
imp 586 44
= 321 49
imp 588 44
all 589
imp 590 44
+ 269 8
= 592 17
spec 589 8 109
+ 319 18
= 595 1
= 1 306
refl 50
law 598
subst 597 50 17 109 599
subst 280 17 50 600 287
= 595 13
= 1 269
+ 319 17
= 1 604
refl 306
law 606
subst 605 306 49 109 607
refl 49
law 609
subst 603 49 306 608 610
+ 5 269
+ 1 612
+ 306 1
+ 604 5
= 1 615
= 615 1
+ 612 1
+ 17 319
+ 619 5
= 620 1
+ 5 309
spec 560 1 561
spec 27 269 623
+ 5 289
+ 319 5
+ 17 626
= 627 25
+ 1 319
= 321 629
spec 15 269 109
spec 630 1 631
refl 625
law 633
subst 628 289 309 632 634
+ 619 1
+ 17 321
= 636 637
+ 279 1
= 639 557
all 640
spec 23 5 109
spec 641 269 642
spec 638 1 643
subst 621 625 622 635 644
subst 621 622 613 624 645
= 615 13
spec 630 5 631
refl 614
law 649
subst 647 306 612 648 650
subst 617 618 613 646 651
subst 616 614 613 652 650
+ 269 13
+ 5 17
+ 319 655
= 656 1
+ 1 306
+ 5 604
= 659 8
refl 658
law 661
subst 660 306 612 648 662
v n6
+ 664 8
+ 664 1
+ 5 666
= 665 667
all 668
spec 29 269 109
spec 669 1 670
spec 323 5 671
subst 657 658 613 663 672
= 595 321
refl 592
law 675
subst 674 8 13 519 676
subst 596 654 613 673 677
subst 596 613 614 653 678
subst 602 306 49 611 679
subst 596 50 17 601 680
mp 593 594 681
intro 682
mp 591 109 683
intro 684
gen 685
mp 53 109 686
intro 687
dne 688
mp 587 109 689
intro 690
gen 691
mp 53 109 692
intro 693
dne 694
intro 695
intro 696
gen 697
gen 698
gen 699
mp 67 583 700
intro 701
spec 45 1 109
spec 3 1 109
mp 3 703 704
intro 705
gen 706
mp 48 702 707
intro 708
= 50 25
= 49 17
imp 710 711
= 289 8
= 269 5
imp 713 714
all 715
spec 35 17 109
spec 716 5 717
spec 712 1 718
= 279 1
+ 5 49
= 721 1
spec 14 5 332
subst 722 13 8 723 109
= 50 295
spec 15 17 109
spec 725 1 726
subst 720 37 8 724 727
mp 31 719 728
intro 729
gen 730
gen 731
gen 732
mp 42 709 733
intro 734
+ 17 76
= 736 485
imp 737 32
imp 33 738
all 739
= 338 199
imp 741 83
ind 33
= 17 1
= 421 1
subst 745 199 1 342 109
subst 744 338 1 746 508
intro 747
mp 742 743 748
s 25
= 750 9
inj 25 8
law 752
s 279
= 754 1
+ 49 6
= 756 1
addS 5 1
law 758
subst 757 485 9 759 109
= 1 756
addS 17 1
law 762
refl 736
law 764
subst 761 736 750 763 765
subst 755 736 9 760 766
mp 751 753 767
mp 31 109 768
intro 769
intro 770
gen 771
mp 740 749 772
gen 773
gen 774
mp 36 735 775
intro 776
+ 49 18
= 778 1
+ 49 17
+ 780 5
= 781 1
+ 655 1
+ 17 49
+ 784 1
+ 17 50
= 785 786
spec 641 17 642
spec 787 1 788
= 781 13
spec 725 5 726
refl 19
law 792
subst 790 18 655 791 793
subst 782 783 26 789 794
= 1 781
+ 780 1
+ 49 25
= 797 798
= 614 592
all 800
spec 23 17 109
spec 801 5 802
spec 799 1 803
subst 796 19 20 804 793
subst 779 19 26 795 805
gen 806
gen 807
gen 808
mp 30 777 809
intro 810
+ 18 76
+ 17 485
= 812 813
imp 21 814
all 815
+ 8 0
+ 5 199
= 817 818
ind 21
+ 18 0
= 821 1
= 18 25
= 1 338
refl 199
law 825
subst 824 199 1 342 826
refl 8
law 828
subst 823 1 199 827 829
add0 8
law 831
subst 822 8 818 830 832
mp 819 820 833
+ 780 6
= 835 1
s 19
s 781
= 838 1
s 20
s 778
= 841 1
+ 17 9
s 18
+ 49 844
= 845 50
= 1 499
subst 847 485 9 759 567
refl 843
law 849
subst 846 9 485 848 850
= 1 845
addS 17 8
law 853
subst 852 843 840 854 850
subst 842 843 813 851 855
= 838 76
refl 837
law 858
subst 857 19 20 109 859
subst 839 840 813 856 860
addS 18 1
law 862
subst 836 837 813 861 863
intro 864
gen 865
mp 816 834 866
gen 867
gen 868
mp 24 811 869
intro 870
+ 76 5
= 485 872
imp 14 873
all 874
= 199 2
ind 14
= 338 1
+ 0 5
= 1 879
refl 2
law 881
subst 880 2 1 704 882
subst 878 1 2 883 342
mp 876 877 884
= 844 1
s 13
+ 6 17
= 1 888
spec 11 1 109
spec 10 5 890
refl 872
law 892
subst 889 872 887 891 893
= 844 76
refl 9
law 896
subst 895 8 13 109 897
subst 886 887 872 894 898
subst 500 9 872 899 759
intro 900
gen 901
mp 875 885 902
gen 903
mp 16 871 904
intro 905
+ 6 76
s 485
= 907 908
imp 10 909
all 910
+ 76 0
= 912 337
ind 10
+ 6 0
= 915 1
subst 451 1 199 827 474
add0 76
law 918
subst 916 76 337 917 919
mp 913 914 920
+ 85 6
= 922 1
s 7
s 501
= 925 1
s 9
s 844
= 928 76
refl 927
law 930
subst 929 9 485 848 931
= 925 76
refl 924
law 934
subst 933 7 9 109 935
subst 926 927 908 932 936
addS 6 1
law 938
subst 923 924 908 937 939
intro 940
gen 941
mp 911 921 942
gen 943
mp 12 906 944
intro 945
+ 0 76
= 947 76
imp 3 948
all 949
+ 0 0
= 951 0
ind 3
add0 0
law 954
mp 952 953 955
+ 0 6
= 957 1
s 2
s 879
= 960 76
refl 959
law 962
subst 961 2 1 109 963
addS 0 1
law 965
subst 958 959 76 964 966
intro 967
gen 968
mp 950 956 969
mp 4 946 970"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → False)) → False)) → ((((((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (((n0 = 0) → False) ∧ ((n0 = (Nat.succ 0)) → False))) ∧ ((((n0 = 0) → False) ∧ ((n0 = (Nat.succ 0)) → False)) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0))))) :=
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
