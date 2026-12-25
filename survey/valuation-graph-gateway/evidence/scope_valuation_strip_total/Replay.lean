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
  peanis_table% "v n3
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 1 3
imp 9 10
= 0 3
imp 12 10
s 4
+ 14 1
v n1
* 4 16
s 17
= 15 18
imp 19 6
all 20
imp 21 6
v n2
* 1 18
+ 24 4
= 23 25
imp 26 6
all 27
imp 28 6
imp 29 6
imp 22 30
imp 31 6
s 23
+ 33 1
v n6
= 34 35
imp 36 6
all 37
imp 38 6
s 16
+ 40 1
* 33 0
s 42
= 41 43
imp 44 6
all 45
imp 46 6
v n4
* 1 43
+ 49 16
= 48 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 47 55
imp 56 6
v n8
* 16 58
s 59
+ 60 1
s 33
* 62 0
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 1 64
+ 69 59
= 48 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 68 75
imp 76 6
imp 57 77
imp 39 78
all 79
all 80
s 0
+ 82 1
s 48
* 84 16
s 85
= 83 86
imp 87 6
all 88
imp 89 6
* 1 86
+ 91 0
= 23 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 99 6
imp 81 100
imp 101 6
imp 102 6
imp 32 103
imp 104 6
imp 105 6
all 106
imp 107 6
imp 108 6
all 109
imp 110 6
* 1 23
= 112 48
imp 113 6
imp 111 114
imp 115 6
imp 116 6
all 117
imp 118 6
= 15 0
imp 120 6
all 121
imp 122 6
imp 12 6
* 0 1
= 125 23
imp 126 6
all 127
imp 128 6
imp 129 6
imp 124 130
imp 123 131
imp 132 6
imp 119 133
imp 134 6
imp 135 6
imp 13 136
imp 137 6
imp 138 6
imp 11 139
imp 140 6
imp 141 6
all 142
imp 143 6
imp 144 6
all 145
imp 146 6
all 147
all 148"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
imp 173 108
all 216
all 217
s 51
+ 219 1
* 51 5
s 221
= 220 222
imp 223 89
all 224
imp 225 89
* 1 222
+ 227 51
= 17 228
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
= 169 0
imp 236 89
all 237
imp 238 89
* 168 112
s 240
= 7 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 5
= 127 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
v n5
* 5 255
s 256
+ 257 1
s 168
* 259 112
s 260
= 258 261
imp 262 89
all 263
imp 264 89
* 1 261
+ 266 256
= 127 267
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
imp 254 274
imp 239 275
all 276
all 277
imp 235 89
imp 278 279
imp 280 89
imp 281 89
imp 235 282
imp 283 89
imp 284 89
all 285
imp 286 89
imp 287 89
all 288
imp 289 89
all 290
s 127
+ 292 1
= 293 112
imp 294 89
all 295
imp 296 89
+ 51 1
= 298 17
imp 299 89
all 300
imp 301 89
s 146
+ 303 1
= 304 148
imp 305 89
all 306
imp 307 89
imp 108 308
imp 302 309
imp 297 310
all 311
all 312
all 313
all 314
= 7 17
imp 316 89
all 317
imp 318 89
imp 200 319
all 320
all 321
= 298 6
imp 323 89
all 324
imp 325 89
all 326
= 298 5
imp 328 89
all 329
imp 330 89
= 298 69
imp 332 89
all 333
imp 334 89
imp 331 335
imp 302 336
all 337
all 338
* 112 1
= 340 17
imp 341 89
all 342
imp 343 89
= 340 69
imp 345 89
all 346
imp 347 89
imp 344 348
all 349
all 350
all 351
= 25 69
imp 353 89
all 354
imp 355 89
imp 331 356
all 357
all 358
= 8 112
imp 360 89
all 361
imp 362 89
= 59 17
imp 364 89
all 365
imp 366 89
imp 363 367
imp 331 368
all 369
imp 121 89
imp 370 371
imp 372 89
imp 373 89
imp 331 374
imp 375 89
imp 376 89
all 377
imp 378 89
all 379
all 380
s 112
= 7 382
imp 383 89
all 384
imp 385 89
* 382 1
+ 387 5
= 388 17
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 395 89
all 396
imp 397 89
all 398
all 399
* 241 1
+ 401 5
= 402 127
imp 403 89
all 404
imp 405 89
imp 406 89
imp 245 407
imp 408 89
imp 409 254
all 410
all 411
all 412
all 413
imp 254 89
all 415
imp 416 89
all 417
all 418
all 419
imp 331 197
all 421
* 5 5
* 5 423
s 424
= 58 425
imp 426 89
all 427
imp 428 89
imp 331 429
all 430
* 112 17
* 432 59
* 148 70
= 433 434
all 435
all 436
all 437
all 438
= 298 127
imp 440 89
all 441
imp 442 89
= 8 127
imp 444 89
all 445
imp 446 89
= 59 255
imp 448 89
all 449
imp 450 89
imp 447 451
imp 331 452
all 453
= 25 112
imp 455 89
all 456
imp 457 89
* 168 255
s 459
* 460 5
* 382 255
s 462
* 463 1
s 464
= 461 465
imp 466 89
all 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 319 472
imp 458 473
imp 454 474
imp 443 475
all 476
all 477
all 478
all 479
s 70
* 5 481
+ 482 1
* 17 483
s 484
s 69
* 486 481
= 485 487
all 488
all 489
all 490
= 59 112
imp 492 89
all 493
imp 494 89
imp 204 495
imp 331 496
all 497
= 7 112
imp 499 89
all 500
imp 501 89
* 6 127
s 503
* 504 1
* 382 127
s 506
* 507 17
s 508
= 505 509
imp 510 89
all 511
imp 512 89
imp 502 513
all 514
imp 515 89
all 516
imp 517 89
imp 498 518
imp 302 519
all 520
all 521
s 387
+ 432 5
* 523 524
+ 17 525
* 1 524
+ 527 17
* 528 382
+ 529 5
= 526 530
all 531
all 532
all 533
all 534
= 169 507
imp 536 89
all 537
imp 538 89
* 1 507
+ 540 17
= 255 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
* 507 1
= 549 5
imp 550 89
all 551
imp 552 89
+ 255 5
= 554 541
imp 555 89
all 556
imp 557 89
imp 558 89
imp 539 559
imp 560 89
imp 553 561
imp 548 562
all 563
all 564
all 565
all 566
all 567
= 298 112
imp 569 89
all 570
imp 571 89
= 59 127
imp 573 89
all 574
imp 575 89
imp 363 576
imp 331 577
all 578
= 5 541
imp 580 89
all 581
imp 582 89
imp 583 89
imp 539 584
imp 585 89
= 169 255
imp 587 89
all 588
imp 589 89
v n6
* 168 591
s 592
= 7 593
imp 594 89
all 595
imp 596 89
v n7
* 1 593
+ 599 5
= 598 600
imp 601 89
all 602
imp 603 89
imp 604 89
imp 597 605
imp 606 89
= 112 600
imp 608 89
all 609
imp 610 89
imp 611 89
imp 597 612
imp 613 89
imp 607 614
imp 590 615
all 616
all 617
imp 618 89
imp 586 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 363 624
imp 579 625
imp 572 626
all 627
all 628
all 629
all 630
imp 254 447
all 632
all 633
all 634
all 635
s 255
= 293 637
imp 638 89
all 639
imp 640 89
* 292 5
+ 642 112
= 643 255
* 292 1
+ 645 17
= 646 255
imp 647 204
imp 644 648
imp 641 649
all 650
all 651
all 652
all 653
all 654
all 655
= 169 382
imp 657 89
all 658
imp 659 89
+ 387 17
= 661 127
imp 662 89
all 663
imp 664 89
imp 665 89
imp 660 666
imp 667 89
= 388 127
imp 669 89
all 670
imp 671 89
imp 672 89
imp 386 673
imp 674 89
imp 675 104
imp 668 676
all 677
all 678
all 679
all 680
imp 254 409
all 682
all 683
all 684
all 685
= 7 507
imp 687 89
all 688
imp 689 89
+ 540 5
= 255 691
imp 692 89
all 693
imp 694 89
imp 695 89
imp 690 696
imp 697 89
imp 698 104
imp 548 699
all 700
all 701
all 702
all 703
all 704
= 128 5
imp 706 89
all 707
imp 708 89
* 168 127
s 710
= 7 711
imp 712 89
all 713
imp 714 89
* 1 711
+ 716 5
= 112 717
imp 718 89
all 719
imp 720 89
imp 721 89
imp 715 722
imp 723 89
imp 607 724
imp 590 725
all 726
all 727
imp 728 89
all 729
imp 730 89
imp 709 731
imp 370 732
imp 331 733
all 734
all 735
all 736
all 737
+ 382 1
s 642
= 739 740
imp 741 89
all 742
imp 743 89
* 1 740
+ 745 112
= 17 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 744 751
imp 752 89
= 169 591
imp 754 89
all 755
imp 756 89
* 168 598
s 758
= 7 759
imp 760 89
all 761
imp 762 89
v n8
* 1 759
+ 765 5
= 764 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 763 771
imp 772 89
imp 773 254
imp 757 774
all 775
all 776
imp 777 89
imp 753 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 783 89
all 784
imp 785 89
all 786
all 787
all 788
all 789
* 168 764
s 791
= 7 792
imp 793 89
all 794
imp 795 89
v n9
* 1 792
+ 798 5
= 797 799
imp 800 89
all 801
imp 802 89
imp 803 89
imp 796 804
imp 805 89
imp 806 607
imp 590 807
all 808
all 809
= 169 112
imp 811 89
all 812
imp 813 89
= 255 717
imp 815 89
all 816
imp 817 89
imp 818 89
imp 715 819
imp 820 89
imp 821 607
imp 814 822
imp 810 823
all 824
all 825
all 826
all 827
all 828
all 829
all 830
* 5 598
s 832
+ 833 1
= 834 261
imp 835 89
all 836
imp 837 89
+ 266 832
= 127 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 838 844
imp 845 89
imp 254 846
imp 757 847
all 848
all 849
imp 753 89
imp 850 851
imp 852 89
imp 853 89
imp 235 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
s 591
= 169 863
imp 864 89
all 865
imp 866 89
imp 867 847
all 868
all 869
* 112 255
s 871
+ 872 1
s 292
* 874 5
s 875
= 873 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 871
= 17 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
imp 889 89
imp 870 890
imp 891 89
imp 892 89
imp 235 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 862 901
all 902
all 903
all 904
= 128 51
imp 906 89
all 907
imp 908 89
= 5 0
imp 909 910
= 17 0
imp 912 910
= 169 598
imp 914 89
all 915
imp 916 89
* 5 797
s 918
+ 919 1
= 920 261
imp 921 89
all 922
imp 923 89
+ 266 918
= 127 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 254 932
imp 917 933
all 934
all 935
* 637 5
s 937
= 739 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 112
= 17 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 951 89
imp 936 952
imp 953 89
imp 954 89
imp 235 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
= 64 112
imp 964 89
imp 963 965
imp 966 89
imp 967 89
all 968
imp 969 89
= 220 127
imp 971 89
all 972
imp 973 89
imp 912 89
* 127 1
= 976 5
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 974 982
imp 983 89
imp 970 984
imp 985 89
imp 986 89
imp 913 987
imp 988 89
imp 989 89
imp 911 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
all 998
all 999
= 113 51
imp 1001 89
all 1002
imp 1003 89
imp 1004 910
= 112 0
imp 1006 910
* 5 764
s 1008
+ 1009 1
= 1010 261
imp 1011 89
all 1012
imp 1013 89
+ 266 1008
= 127 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1014 1020
imp 1021 89
imp 254 1022
imp 917 1023
all 1024
all 1025
imp 1026 952
imp 1027 89
imp 1028 89
imp 235 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
= 64 127
imp 1038 89
imp 1037 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
= 220 112
imp 1045 89
all 1046
imp 1047 89
imp 1006 89
= 340 5
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1049 1054
imp 1048 1055
imp 1056 89
imp 1044 1057
imp 1058 89
imp 1059 89
imp 1007 1060
imp 1061 89
imp 1062 89
imp 1005 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
hyp
spec 999 1 1071
spec 998 5 1072
imp 909 191
= 127 0
imp 1075 191
imp 757 933
all 1077
all 1078
imp 1079 851
imp 1080 89
imp 1081 89
imp 235 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
* 1 17
= 1091 255
imp 1092 89
imp 1090 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1075 89
= 976 17
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1099 1104
imp 974 1105
imp 1106 89
imp 1098 1107
imp 1108 89
imp 1109 89
imp 1076 1110
imp 1111 89
imp 1112 89
imp 1074 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
+ 255 1
= 1122 51
imp 1123 89
all 1124
imp 1125 89
imp 1126 191
= 255 0
imp 1128 191
v n10
* 5 1130
s 1131
+ 1132 1
= 1133 261
imp 1134 89
all 1135
imp 1136 89
+ 266 1131
= 127 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1137 1143
imp 1144 89
imp 254 1145
imp 757 1146
all 1147
all 1148
imp 1149 851
imp 1150 89
imp 1151 89
imp 235 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
= 1091 591
imp 1161 89
imp 1160 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
= 220 255
imp 1168 89
all 1169
imp 1170 89
imp 1128 89
* 255 1
= 1173 17
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1172 1178
imp 1171 1179
imp 1180 89
imp 1167 1181
imp 1182 89
imp 1183 89
imp 1129 1184
imp 1185 89
imp 1186 89
imp 1127 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
spec 1193 1 1071
spec 1116 5 1071
mp 1065 1197 1071
intro 1198
mp 1118 1196 1199
intro 1200
mp 1195 1071 1201
intro 1202
gen 1203
mp 1067 1071 1204
intro 1205
dne 1206
mp 1121 1071 1207
intro 1208
gen 1209
mp 1070 1073 1210
intro 1211
dne 1212
gen 1213
gen 1214
intro 1215
imp 1126 910
imp 917 1146
all 1218
all 1219
imp 1220 952
imp 1221 89
imp 1222 89
imp 235 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 965
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
= 1173 5
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 975 1241
imp 1171 1242
imp 1243 89
imp 1236 1244
imp 1245 89
imp 1246 89
imp 913 1247
imp 1248 89
imp 1249 89
imp 1217 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 319 1258
all 1259
all 1260
= 7 6
imp 1262 89
all 1263
imp 1264 89
= 7 168
imp 1266 89
all 1267
imp 1268 89
imp 1269 1258
+ 591 1
= 1271 51
imp 1272 89
all 1273
imp 1274 89
imp 1275 910
v n11
* 5 1277
s 1278
+ 1279 1
= 1280 261
imp 1281 89
all 1282
imp 1283 89
+ 266 1278
= 127 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
imp 254 1292
imp 917 1293
all 1294
all 1295
imp 1296 952
imp 1297 89
imp 1298 89
imp 235 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 965
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
= 220 591
imp 1313 89
all 1314
imp 1315 89
* 591 1
= 1317 5
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 975 1322
imp 1316 1323
imp 1324 89
imp 1312 1325
imp 1326 89
imp 1327 89
imp 913 1328
imp 1329 89
imp 1330 89
imp 1276 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 319 1339
all 1340
spec 1341 193 1071
spec 1270 1 1342
spec 92 193 1071
mp 1265 1343 1344
gen 1345
intro 1346
all 1270
imp 1260 1348
all 1349
= 7 0
imp 1351 89
all 1352
imp 1353 89
imp 1354 998
all 1355
ind 1260
spec 181 1 1071
imp 97 186
imp 239 1359
= 739 17
imp 1361 89
all 1362
imp 1363 89
= 739 5
imp 1365 89
all 1366
imp 1367 89
imp 108 1368
imp 1364 1369
all 1370
spec 125 193 1071
spec 1371 0 1372
spec 1360 1 1373
mp 1354 1374 1071
spec 97 1 1071
mp 97 1375 1376
mp 180 1358 1377
intro 1378
dne 1379
intro 1380
gen 1381
mp 1356 1357 1382
imp 1004 89
= 0 0
imp 909 1385
imp 910 1385
imp 239 933
all 1388
all 1389
= 739 222
imp 1391 89
all 1392
imp 1393 89
+ 227 112
= 17 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1394 1400
imp 1401 89
imp 1402 89
imp 1390 1403
imp 1404 89
imp 1405 89
imp 235 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
= 64 17
imp 1415 89
imp 1414 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 910 89
imp 1422 981
imp 974 1423
imp 1424 89
imp 1421 1425
imp 1426 89
imp 1427 89
imp 1387 1428
imp 1429 89
imp 1430 89
imp 1386 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
spec 1256 0 1071
imp 1004 1385
imp 191 1385
imp 239 1023
all 1440
all 1441
imp 1442 1403
imp 1443 89
imp 1444 89
imp 235 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
= 64 5
imp 1454 89
imp 1453 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 192 1054
imp 1048 1461
imp 1462 89
imp 1460 1463
imp 1464 89
imp 1465 89
imp 1439 1466
imp 1467 89
imp 1468 89
imp 1438 1469
imp 1470 89
spec 1434 1 1071
refl 0
law 1473
intro 1474
mp 1438 1071 1475
mp 1439 1071 1475
imp 239 847
all 1478
all 1479
imp 1480 279
imp 1481 89
imp 1482 89
imp 235 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 56 89
imp 1491 1492
imp 1493 89
spec 1458 51 1071
spec 290 17 1071
mp 1491 1071 1496
spec 56 1 1071
mp 56 1497 1498
intro 1499
mp 1494 1495 1500
intro 1501
mp 1460 1071 1502
intro 1071
intro 1504
mp 1462 1503 1505
intro 1506
mp 1465 1477 1507
intro 1508
mp 1468 1476 1509
intro 1510
mp 1471 1472 1511
intro 1512
mp 1436 1437 1513
intro 1514
mp 1258 1071 1515
intro 1516
imp 1307 1039
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1049 1322
imp 1316 1523
imp 1524 89
imp 1522 1525
imp 1526 89
imp 1527 89
imp 1007 1528
imp 1529 89
imp 1530 89
imp 1276 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
+ 598 1
= 1540 51
imp 1541 89
all 1542
imp 1543 89
imp 1544 910
v n12
* 5 1546
s 1547
+ 1548 1
= 1549 261
imp 1550 89
all 1551
imp 1552 89
+ 266 1547
= 127 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1560 89
imp 254 1561
imp 917 1562
all 1563
all 1564
imp 1565 952
imp 1566 89
imp 1567 89
imp 235 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 965
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
= 220 598
imp 1582 89
all 1583
imp 1584 89
* 598 1
= 1586 5
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 975 1591
imp 1585 1592
imp 1593 89
imp 1581 1594
imp 1595 89
imp 1596 89
imp 913 1597
imp 1598 89
imp 1599 89
imp 1545 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 502 1608
spec 1609 1 1071
+ 222 1
= 1611 17
imp 1612 89
all 1613
imp 1614 89
= 7 222
imp 1616 89
all 1617
imp 1618 89
* 51 17
s 1620
= 169 1621
imp 1622 89
all 1623
imp 1624 89
+ 1621 1
= 1626 5
imp 1627 89
all 1628
imp 1629 89
imp 1630 186
imp 1625 1631
s 55
spec 1371 1633 1372
spec 1632 5 1634
= 193 1633
= 6 1
imp 1637 186
spec 110 193 1071
spec 1638 1633 1639
= 1 222
= 222 1
+ 1 51
spec 15 1 1071
spec 14 51 1644
+ 5 51
= 1 1646
= 1646 1
+ 1 0
s 1649
+ 5 0
s 1651
= 1652 193
add0 1
law 1654
refl 1650
law 1656
subst 1653 1649 1 1655 1657
addS 1 0
law 1659
subst 1648 1650 193 1658 1660
refl 1643
law 1662
subst 1647 1643 193 1661 1663
= 222 193
refl 1633
law 1666
subst 1665 55 1 1498 1667
subst 1642 193 1643 1664 1668
subst 1642 1643 298 1645 1669
subst 1641 1633 298 1670 1667
subst 1637 1643 298 1645 1664
subst 1637 298 1633 1671 1672
mp 1636 1640 1673
mp 1619 1635 1674
* 127 5
+ 1676 1
= 1677 17
imp 1678 89
all 1679
imp 1680 89
= 1611 1676
imp 1682 89
all 1683
imp 1684 89
* 255 17
= 1626 1686
imp 1687 89
all 1688
imp 1689 89
+ 1686 1
= 1691 5
imp 1692 89
all 1693
imp 1694 89
imp 1695 1630
imp 1690 1696
* 51 112
s 1698
+ 1699 1
= 1700 17
imp 1701 89
all 1702
imp 1703 89
= 1700 5
imp 1705 89
all 1706
imp 1707 89
imp 108 1708
imp 1704 1709
all 1710
spec 125 1633 1071
spec 1711 340 1712
spec 1697 5 1713
* 255 5
= 1626 1715
imp 1716 89
all 1717
imp 1718 89
imp 108 1719
imp 302 1720
imp 1171 1721
* 591 5
= 1626 1723
imp 1724 89
all 1725
imp 1726 89
imp 108 1727
imp 302 1728
imp 1316 1729
all 1730
= 1626 148
imp 1732 89
all 1733
imp 1734 89
imp 108 1735
imp 302 1736
imp 1048 1737
all 1738
all 1739
spec 314 51 1071
spec 1740 112 1741
spec 1731 1 1742
spec 1722 1 1743
imp 909 89
= 1122 5
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
= 7 255
imp 1751 89
all 1752
imp 1753 89
imp 1750 1754
spec 321 112 1071
spec 1755 51 1756
mp 1745 1757 1071
mp 974 1744 1758
= 0 1
imp 1760 89
imp 1761 331
imp 97 1762
spec 210 0 1071
spec 1763 1 1764
mp 97 1765 1376
= 17 1
= 976 0
= 1 5
refl 1
law 1770
subst 1769 1 0 1071 1771
mul0 112
law 1773
subst 1768 0 1 1772 1774
= 1 1676
refl 340
law 1777
subst 1776 340 5 1071 1778
subst 1767 340 0 1775 1779
mp 910 1071 1780
intro 1781
subst 191 0 1 1071 1474
mp 191 1782 1783
intro 1784
mp 1761 1766 1785
mp 331 1759 1786
spec 92 1 1071
mp 92 1787 1788
mp 1685 1714 1789
= 1676 1
imp 1791 1695
spec 110 340 1071
spec 1792 5 1793
mp 1050 1794 1071
mp 1681 1790 1795
mp 1615 1675 1796
mp 319 1610 1797
imp 1075 910
= 64 255
imp 1800 89
imp 1576 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1099 1591
imp 1585 1807
imp 1808 89
imp 1806 1809
imp 1810 89
imp 1811 89
imp 1799 1812
imp 1813 89
imp 1814 89
imp 1545 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
+ 764 1
= 1824 51
imp 1825 89
all 1826
imp 1827 89
imp 1828 910
imp 1128 910
v n13
* 5 1831
s 1832
+ 1833 1
= 1834 261
imp 1835 89
all 1836
imp 1837 89
+ 266 1832
= 127 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1838 1844
imp 1845 89
imp 254 1846
imp 917 1847
all 1848
all 1849
imp 1850 952
imp 1851 89
imp 1852 89
imp 235 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
= 64 591
imp 1862 89
imp 1861 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
= 220 764
imp 1869 89
all 1870
imp 1871 89
* 764 1
= 1873 5
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1172 1878
imp 1872 1879
imp 1880 89
imp 1868 1881
imp 1882 89
imp 1883 89
imp 1830 1884
imp 1885 89
imp 1886 89
imp 1829 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
+ 797 1
= 1896 51
imp 1897 89
all 1898
imp 1899 89
imp 1900 910
= 591 0
imp 1902 910
v n14
* 5 1904
s 1905
+ 1906 1
= 1907 261
imp 1908 89
all 1909
imp 1910 89
+ 266 1905
= 127 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1911 1917
imp 1918 89
imp 254 1919
imp 917 1920
all 1921
all 1922
imp 1923 952
imp 1924 89
imp 1925 89
imp 235 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
= 64 598
imp 1935 89
imp 1934 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
= 220 797
imp 1942 89
all 1943
imp 1944 89
imp 1902 89
* 797 1
= 1947 5
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1946 1952
imp 1945 1953
imp 1954 89
imp 1941 1955
imp 1956 89
imp 1957 89
imp 1903 1958
imp 1959 89
imp 1960 89
imp 1901 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
= 382 0
imp 1828 1970
imp 1128 1970
s 797
= 169 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 1847
all 1978
all 1979
s 598
s 1981
* 1982 5
s 1983
= 739 1984
imp 1985 89
all 1986
imp 1987 89
* 1 1984
+ 1989 112
= 17 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1988 1995
imp 1996 89
imp 1997 89
imp 1980 1998
imp 1999 89
imp 2000 89
imp 235 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 1863
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 1881
imp 2015 89
imp 2016 89
imp 1972 2017
imp 2018 89
imp 2019 89
imp 1971 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
spec 1967 168 1071
= 168 0
imp 1544 2027
imp 1075 2027
s 764
= 169 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 1562
all 2035
all 2036
s 863
* 2038 5
s 2039
= 739 2040
imp 2041 89
all 2042
imp 2043 89
* 1 2040
+ 2045 112
= 17 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 2044 2051
imp 2052 89
imp 2053 89
imp 2037 2054
imp 2055 89
imp 2056 89
imp 235 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 1093
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
= 1586 17
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 1099 2075
imp 1585 2076
imp 2077 89
imp 2070 2078
imp 2079 89
imp 2080 89
imp 2029 2081
imp 2082 89
imp 2083 89
imp 2028 2084
imp 2085 89
spec 2023 5 1071
mp 1544 1071 1071
intro 2088
dne 2089
intro 2090
mp 2028 1071 2091
mp 1075 1071 1071
intro 2093
dne 2094
intro 2095
mp 2029 1071 2096
= 169 1981
imp 2098 89
all 2099
imp 2100 89
imp 2101 1293
all 2102
all 2103
* 112 797
s 2105
+ 2106 1
s 637
* 2108 5
s 2109
= 2107 2110
imp 2111 89
all 2112
imp 2113 89
* 1 2110
+ 2115 2105
= 17 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
imp 2123 89
imp 2104 2124
imp 2125 89
imp 2126 89
imp 235 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
* 1 591
* 2136 5
= 2137 127
imp 2138 89
imp 2135 2139
imp 2140 89
spec 2068 2136 1071
= 169 764
imp 2143 89
all 2144
imp 2145 89
imp 2146 1562
all 2147
all 2148
* 863 5
s 2150
= 739 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 112
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
imp 2164 89
imp 2149 2165
imp 2166 89
imp 2167 89
imp 235 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
* 112 1130
s 2177
+ 2178 1
= 2179 2040
imp 2180 89
all 2181
imp 2182 89
+ 2045 2177
= 17 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2183 2189
imp 2190 89
imp 2191 89
imp 2037 2192
imp 2193 89
imp 2194 89
imp 235 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2176 2203
imp 757 1847
all 2205
all 2206
imp 2207 851
imp 2208 89
imp 2209 89
imp 235 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 867 1847
all 2219
all 2220
* 112 1277
s 2222
+ 2223 1
= 2224 876
imp 2225 89
all 2226
imp 2227 89
+ 881 2222
= 17 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2228 2234
imp 2235 89
imp 2236 89
imp 2221 2237
imp 2238 89
imp 2239 89
imp 235 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2218 2248
all 2249
spec 904 591 1071
spec 2250 17 2251
spec 2204 1 2252
mp 1307 2253 1071
mp 2135 1071 2254
* 832 17
= 2256 1
* 591 64
* 5 17
* 598 2259
= 2260 1
* 591 112
= 2260 1586
refl 2258
law 2264
subst 2263 64 112 1071 2265
subst 2261 2262 127 1071 2266
* 5 591
* 1 2268
= 1 2260
* 1 1723
* 598 17
* 5 2272
= 2273 59
* 1 598
= 1586 2275
spec 66 591 1071
spec 2276 5 2277
refl 2271
law 2279
subst 2274 1723 2268 2278 2280
* 832 1
* 5 1586
= 2282 2283
spec 86 1 1071
spec 85 591 2285
spec 2284 5 2286
* 1317 5
* 598 5
* 2289 17
= 2290 1091
spec 2276 1 2277
refl 2288
law 2293
subst 2291 1317 2136 2292 2294
= 1 2290
* 2289 1
* 598 59
= 2297 2298
* 764 5
* 2300 1
* 764 59
= 2301 2302
all 2303
spec 86 591 1071
spec 2304 1 2305
spec 2299 5 2306
subst 2296 2288 2258 2307 2294
subst 2261 2288 2137 2295 2308
subst 2261 2137 2271 2287 2309
subst 2261 2271 2269 2281 2310
subst 2270 2258 2269 2311 2265
subst 2257 2271 2269 2281 2287
subst 2257 2269 2258 2312 2313
subst 2257 2258 127 2267 2314
mp 2138 2255 2315
intro 2316
mp 2141 2142 2317
intro 2318
mp 2070 1071 2319
mp 1585 1071 1071
= 255 1
= 1586 0
= 1 127
refl 112
law 2325
subst 2324 112 0 1071 2326
mul0 591
law 2328
subst 2323 0 112 2327 2329
* 598 127
= 1 2331
refl 2262
law 2333
subst 2332 2262 127 1071 2334
subst 2322 2262 0 2330 2335
mp 1075 1071 2336
intro 2337
mp 1049 2321 2338
intro 2339
intro 2340
mp 2077 2320 2341
intro 2342
mp 2080 2097 2343
intro 2344
mp 2083 2092 2345
intro 2346
mp 2086 2087 2347
intro 2348
mp 2025 2026 2349
intro 2350
intro 2351
mp 964 1071 1071
intro 2353
intro 2354
mp 1308 1071 2355
intro 2356
dne 2357
mp 964 2352 2358
intro 2359
mp 1307 1071 1071
intro 2361
intro 2362
mp 1308 1071 2363
intro 2364
dne 2365
mp 1307 2360 2366
intro 2367
mp 1309 2368 1071
mp 1969 1071 2369
intro 2370
gen 2371
mp 1311 1071 2372
intro 2373
dne 2374
intro 2375
mp 1324 1071 1071
intro 2377
intro 2378
mp 1326 1071 2379
intro 2380
dne 2381
mp 1324 2376 2382
intro 2383
mp 1312 1071 1071
intro 2385
intro 2386
mp 1326 1071 2387
intro 2388
dne 2389
mp 1312 2384 2390
intro 2391
mp 1327 1071 1071
intro 2393
intro 2394
mp 1329 1071 2395
intro 2396
dne 2397
mp 1327 2392 2398
intro 2399
mp 913 1071 1071
intro 2401
intro 2402
mp 1329 1071 2403
intro 2404
dne 2405
mp 913 2400 2406
intro 2407
mp 1330 1071 1071
intro 2409
intro 2410
mp 1332 1071 2411
intro 2412
dne 2413
mp 1330 2408 2414
intro 2415
mp 1276 1071 1071
intro 2417
intro 2418
mp 1332 1071 2419
intro 2420
dne 2421
mp 1276 2416 2422
intro 2423
mp 1333 2424 1071
mp 1895 1071 2425
intro 2426
gen 2427
mp 1335 1071 2428
intro 2429
dne 2430
mp 1823 1071 2431
intro 2432
gen 2433
mp 1338 1798 2434
intro 2435
dne 2436
mp 1539 1071 2437
intro 2438
gen 2439
mp 1052 1071 2440
intro 2441
dne 2442
mp 1258 1071 2443
intro 2444
mp 1054 1517 2445
intro 2446
dne 2447
mp 1258 1071 2448
intro 2449
mp 191 1071 1071
intro 2451
dne 2452
intro 2453
intro 2454
mp 1462 1503 2455
intro 2456
mp 1465 1477 2457
intro 2458
mp 1468 1476 2459
intro 2460
mp 1471 1472 2461
intro 2462
mp 1436 1437 2463
intro 2464
mp 1258 1071 2465
intro 2466
mp 192 2450 2467
intro 2468
dne 2469
mp 1258 1071 2470
intro 2471
= 220 51
imp 2473 89
all 2474
imp 2475 89
spec 181 51 1071
= 220 5
imp 2478 89
all 2479
imp 2480 89
imp 709 2481
imp 974 2482
= 220 17
imp 2484 89
all 2485
imp 2486 89
imp 108 2481
imp 2487 2488
all 2489
spec 125 219 1071
spec 2490 17 2491
spec 2483 51 2492
mp 1048 2493 1071
mp 1004 2494 1071
mp 2476 2477 2495
intro 2496
dne 2497
intro 2498
intro 2499
mp 1462 1503 2500
intro 2501
mp 1465 1477 2502
intro 2503
mp 1468 1476 2504
intro 2505
mp 1471 1472 2506
intro 2507
mp 1436 1437 2508
intro 2509
mp 1258 1071 2510
intro 2511
mp 1384 2472 2512
intro 2513
dne 2514
intro 2515
= 7 127
imp 2517 89
all 2518
imp 2519 89
imp 2520 1608
spec 2521 1 1071
imp 121 186
imp 814 2523
spec 1371 5 1372
spec 2524 17 2525
mp 319 2526 1071
= 739 6
imp 2528 89
all 2529
imp 2530 89
imp 2531 121
spec 217 5 1071
spec 2532 17 2533
mp 660 2534 1071
mp 458 2527 2535
mp 502 2522 2536
intro 2537
gen 2538
mp 1341 2516 2539
intro 2540
gen 2541
intro 2542
gen 2543
mp 1350 1383 2544
mp 1261 1347 2545
gen 2546
mp 1000 1216 2547
intro 2548
imp 2101 1023
all 2550
all 2551
* 127 591
s 2553
+ 2554 1
= 2555 2110
imp 2556 89
all 2557
imp 2558 89
+ 2115 2553
= 17 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2559 2565
imp 2566 89
imp 2567 89
imp 2552 2568
imp 2569 89
imp 2570 89
imp 235 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2034 933
all 2580
all 2581
* 255 598
s 2583
+ 2584 1
= 2585 2040
imp 2586 89
all 2587
imp 2588 89
+ 2045 2583
= 17 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2589 2595
imp 2596 89
imp 2597 89
imp 2582 2598
imp 2599 89
imp 2600 89
imp 235 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
= 7 460
imp 2610 89
all 2611
imp 2612 89
* 1 460
+ 2614 5
= 591 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2613 2620
imp 2621 89
imp 2622 254
imp 2034 2623
all 2624
all 2625
imp 2626 89
imp 2597 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 607 254
imp 1977 2635
all 2636
all 2637
imp 2638 89
imp 1997 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
* 17 127
= 797 766
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 763 2653
imp 2654 89
imp 2655 254
imp 757 2656
all 2657
all 2658
imp 2659 89
imp 753 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
all 2668
all 2669
spec 789 5 1071
spec 2670 1 2671
spec 787 382 2672
spec 2647 2648 2673
imp 1977 1146
all 2675
all 2676
* 591 764
s 2678
+ 2679 1
= 2680 1984
imp 2681 89
all 2682
imp 2683 89
+ 1989 2678
= 17 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2684 2690
imp 2691 89
imp 2692 89
imp 2677 2693
imp 2694 89
imp 2695 89
imp 235 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
s 1130
= 169 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 1293
all 2710
all 2711
* 598 797
s 2713
+ 2714 1
s 2030
* 2716 5
s 2717
= 2715 2718
imp 2719 89
all 2720
imp 2721 89
* 1 2718
+ 2723 2713
= 17 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2722 2729
imp 2730 89
imp 2731 89
imp 2712 2732
imp 2733 89
imp 2734 89
imp 235 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
= 112 228
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 226 2748
imp 2749 89
= 255 247
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 245 2755
imp 2756 89
= 255 1138
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 1137 2762
imp 2763 89
imp 2757 2764
imp 1977 2765
all 2766
all 2767
= 112 2685
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2684 2773
imp 2774 89
imp 2775 89
imp 2768 2776
imp 2777 89
imp 2778 89
imp 2750 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
spec 2741 5 1071
spec 2782 1 1071
= 220 1699
imp 2787 89
all 2788
imp 2789 89
* 1 1699
+ 2791 51
= 127 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 2790 2797
imp 2798 89
= 298 863
imp 2800 89
all 2801
imp 2802 89
= 298 1981
imp 2804 89
all 2805
imp 2806 89
* 51 127
s 2808
= 7 2809
imp 2810 89
all 2811
imp 2812 89
* 1 2809
+ 2814 5
= 255 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2813 2820
imp 2821 89
= 7 1621
imp 2823 89
all 2824
imp 2825 89
* 1 1621
+ 2827 5
= 112 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2826 2833
imp 2834 89
imp 2822 2835
imp 2807 2836
spec 2625 0 1071
spec 2837 51 2838
spec 326 255 1071
mp 2803 2839 2840
mp 2799 2841 1071
mp 235 1071 2842
= 5 598
imp 2844 89
* 259 255
s 2846
= 920 2847
imp 2848 89
all 2849
imp 2850 89
* 1 2847
+ 2852 918
= 591 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2851 2858
imp 2859 89
+ 259 1
= 2861 2030
imp 2862 89
all 2863
imp 2864 89
s 382
+ 2866 1
= 2867 1973
imp 2868 89
all 2869
imp 2870 89
* 2866 591
s 2872
= 7 2873
imp 2874 89
all 2875
imp 2876 89
* 1 2873
+ 2878 5
= 598 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2877 2884
imp 2885 89
* 2866 127
s 2887
= 7 2888
imp 2889 89
all 2890
imp 2891 89
* 1 2888
+ 2893 5
= 255 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2892 2899
imp 2900 89
imp 2886 2901
imp 2871 2902
* 1 764
imp 773 2622
imp 2709 2905
all 2906
spec 2907 6 1071
spec 2903 2904 2908
= 2867 6
imp 2910 89
all 2911
imp 2912 89
imp 1368 2913
spec 175 6 1071
spec 2914 598 2915
mp 2146 2916 1071
mp 2865 2909 2917
= 739 797
imp 2919 89
all 2920
imp 2921 89
* 382 591
s 2923
= 7 2924
imp 2925 89
all 2926
imp 2927 89
* 1 2924
+ 2929 5
= 598 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2928 2935
imp 2936 89
= 1133 2873
imp 2938 89
all 2939
imp 2940 89
+ 2878 1131
= 598 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2941 2947
imp 2948 89
imp 2937 2949
imp 2922 2950
= 169 1130
imp 2952 89
all 2953
imp 2954 89
* 259 598
s 2956
= 1280 2957
imp 2958 89
all 2959
imp 2960 89
* 1 2957
+ 2962 1278
= 764 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2961 2968
imp 2969 89
imp 773 2970
imp 2955 2971
all 2972
spec 2973 5 1071
spec 2951 1 2974
mp 2146 2975 1071
all 2907
s 1277
= 169 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 807
all 2983
all 2984
= 739 1973
imp 2986 89
all 2987
imp 2988 89
imp 698 2937
imp 2989 2990
imp 2985 2991
s 1546
= 169 2993
imp 2994 89
all 2995
imp 2996 89
* 168 797
s 2998
= 7 2999
imp 3000 89
all 3001
imp 3002 89
* 1 2999
+ 3004 5
= 1130 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3003 3010
imp 3011 89
imp 3012 773
imp 2997 3013
all 3014
all 3015
imp 2622 773
imp 2709 3017
imp 3016 3018
all 3019
* 168 1130
s 3021
= 7 3022
imp 3023 89
all 3024
imp 3025 89
* 1 3022
+ 3027 5
= 1277 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3026 3033
imp 3034 89
imp 3035 806
imp 590 3036
all 3037
all 3038
imp 607 806
imp 814 3040
imp 3039 3041
all 3042
all 3043
* 168 1277
s 3045
= 7 3046
imp 3047 89
all 3048
imp 3049 89
* 1 3046
+ 3051 5
= 1546 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3050 3057
imp 3058 89
= 1130 600
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 597 3064
imp 3065 89
imp 3059 3066
imp 590 3067
all 3068
all 3069
= 764 717
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 715 3075
imp 3076 89
imp 3077 3012
imp 814 3078
imp 3070 3079
all 3080
all 3081
all 3082
* 168 1546
s 3084
= 7 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 5
= 1831 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
imp 3098 607
imp 590 3099
all 3100
all 3101
imp 821 3035
imp 814 3103
imp 3102 3104
all 3105
all 3106
all 3107
all 3108
= 1904 799
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 796 3114
imp 3115 89
imp 3116 607
imp 590 3117
all 3118
all 3119
= 1546 600
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 597 3125
imp 3126 89
imp 821 3127
imp 814 3128
imp 3120 3129
all 3130
all 3131
all 3132
all 3133
all 3134
spec 830 255 1071
spec 3135 127 3136
spec 3109 112 3137
spec 3083 17 3138
spec 3044 1981 3139
spec 3020 5 3140
spec 2992 1 3141
mp 2977 3142 1071
mp 2034 3143 1071
mp 254 3144 1071
mp 2622 2976 3145
mp 2860 2918 3146
intro 3147
= 25 764
imp 3149 89
all 3150
imp 3151 89
imp 1767 89
imp 3153 1368
imp 121 3154
spec 210 5 1071
spec 3155 598 3156
spec 2532 598 2533
mp 2034 3158 1071
mp 3152 3157 3159
mp 2845 3160 1071
mp 2146 3148 3161
mp 932 1071 3162
intro 3163
* 17 1130
s 3165
+ 3166 1
s 6
* 3168 127
s 3169
= 3167 3170
imp 3171 89
all 3172
imp 3173 89
* 1 3170
+ 3175 3165
= 255 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3174 3181
imp 3182 89
= 1 17
refl 5
law 3185
subst 3184 5 598 1071 3186
s 1973
* 3188 127
s 3189
= 1133 3190
imp 3191 89
all 3192
imp 3193 89
* 1 3190
+ 3195 1131
= 255 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3194 3201
imp 3202 89
* 2030 112
s 3204
= 7 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 5
= 127 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
+ 1981 1
= 3219 3205
imp 3220 89
all 3221
imp 3222 89
+ 3210 598
= 127 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3223 3229
imp 3230 89
+ 2030 1
* 1973 127
s 3233
= 3232 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 764
= 255 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
= 7 3234
imp 3248 89
all 3249
imp 3250 89
+ 3239 5
= 255 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3251 3257
imp 3258 89
= 598 1
imp 3259 3260
imp 3247 3261
* 2705 255
s 3263
= 169 3264
imp 3265 89
all 3266
imp 3267 89
* 1 3264
+ 3269 17
= 591 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3268 3275
imp 3276 89
= 7 3264
imp 3278 89
all 3279
imp 3280 89
+ 3269 5
= 591 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3281 3287
imp 3288 89
imp 3289 104
imp 3277 3290
all 3291
= 169 2924
imp 3293 89
all 3294
imp 3295 89
+ 2929 17
= 598 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3296 3302
imp 3303 89
imp 2937 104
imp 3304 3305
all 3306
all 3307
= 764 541
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 539 3313
imp 3314 89
= 764 691
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 690 3320
imp 3321 89
imp 3322 104
imp 3315 3323
all 3324
all 3325
all 3326
spec 704 112 1071
spec 3327 17 3328
spec 3308 598 3329
spec 3292 591 3330
spec 3262 1 3331
* 2030 255
s 3333
= 3219 3334
imp 3335 89
all 3336
imp 3337 89
* 1 3334
+ 3339 598
= 591 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3338 3345
imp 3346 89
= 3232 2030
imp 3348 89
all 3349
imp 3350 89
+ 1973 1
= 3352 1973
imp 3353 89
all 3354
imp 3355 89
* 1973 591
s 3357
= 7 3358
imp 3359 89
all 3360
imp 3361 89
* 1 3358
+ 3363 5
= 598 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
imp 3371 3259
imp 3356 3372
spec 2907 598 1071
spec 3373 591 3374
spec 92 1981 1071
mp 3351 3375 3376
mp 3347 3377 1071
mp 3231 3332 3378
= 169 504
imp 3380 89
all 3381
imp 3382 89
* 1 504
+ 3384 17
= 255 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
subst 3392 5 598 1071 1071
mp 3218 3379 3393
subst 3203 591 1 3394 1071
subst 3183 598 5 3187 3395
mp 932 1071 3396
intro 3397
mp 2845 3164 3398
intro 3399
dne 3400
intro 3401
intro 3402
gen 3403
gen 3404
mp 2582 1071 3405
mp 2597 3406 1071
intro 3407
mp 2600 2843 3408
intro 3409
mp 2603 2786 3410
intro 3411
mp 2784 2785 3412
intro 3413
intro 3414
mp 2626 1071 1071
intro 3416
intro 3417
mp 2628 1071 3418
intro 3419
dne 3420
mp 2626 3415 3421
intro 3422
mp 2597 1071 1071
intro 3424
intro 3425
mp 2628 1071 3426
intro 3427
dne 3428
mp 2597 3423 3429
intro 3430
mp 2629 3431 1071
mp 2743 1071 3432
intro 3433
gen 3434
mp 2631 1071 3435
intro 3436
dne 3437
mp 2704 1071 3438
intro 3439
gen 3440
mp 2634 2674 3441
intro 3442
dne 3443
intro 3444
mp 753 1071 1071
intro 3446
intro 3447
mp 852 1071 3448
intro 3449
dne 3450
mp 753 3445 3451
intro 3452
mp 850 1071 1071
intro 3454
intro 3455
mp 852 1071 3456
intro 3457
dne 3458
mp 850 3453 3459
intro 3460
mp 853 1071 1071
intro 3462
intro 3463
mp 855 1071 3464
intro 3465
dne 3466
mp 853 3461 3467
intro 3468
mp 235 1071 1071
intro 3470
intro 3471
mp 855 1071 3472
intro 3473
dne 3474
mp 235 3469 3475
intro 3476
mp 856 3477 1071
mp 2609 1071 3478
intro 3479
gen 3480
mp 858 1071 3481
intro 3482
dne 3483
mp 2579 1071 3484
intro 3485
gen 3486
mp 861 1071 3487
intro 3488
dne 3489
intro 3490
gen 3491
gen 3492
gen 3493
mp 905 2549 3494
intro 3495
* 382 598
s 3497
= 7 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 5
= 764 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
imp 3511 89
all 3512
imp 806 89
all 3514
imp 3515 89
= 1130 247
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 245 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
all 3526
spec 419 591 1071
spec 3527 255 3528
spec 3516 5 3529
= 169 3498
imp 3531 89
all 3532
imp 3533 89
+ 3503 17
= 764 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3534 3540
imp 3541 89
* 292 764
s 3543
= 7 3544
imp 3545 89
all 3546
imp 3547 89
* 1 3544
+ 3549 5
= 797 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3548 3555
imp 3556 89
= 169 463
imp 3558 89
all 3559
imp 3560 89
* 1 463
+ 3562 17
= 591 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
= 7 463
imp 3571 89
all 3572
imp 3573 89
+ 3562 5
= 591 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3574 3580
imp 3581 89
* 292 591
s 3583
= 169 3584
imp 3585 89
all 3586
imp 3587 89
* 1 3584
+ 3589 17
= 598 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3588 3595
imp 3596 89
= 7 3584
imp 3598 89
all 3599
imp 3600 89
+ 3589 5
= 598 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3601 3607
imp 3608 89
imp 3609 104
imp 3597 3610
* 637 598
s 3612
= 169 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 17
= 764 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3617 3624
imp 3625 89
= 7 3613
imp 3627 89
all 3628
imp 3629 89
+ 3618 5
= 764 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3630 3636
imp 3637 89
imp 3638 104
imp 3626 3639
all 3640
* 382 764
s 3642
= 169 3643
imp 3644 89
all 3645
imp 3646 89
* 1 3643
+ 3648 17
= 797 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3647 3654
imp 3655 89
= 7 3643
imp 3657 89
all 3658
imp 3659 89
+ 3648 5
= 797 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3660 3666
imp 3667 89
imp 3668 104
imp 3656 3669
all 3670
all 3671
= 1130 541
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 539 3677
imp 3678 89
= 1130 691
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 690 3684
imp 3685 89
imp 3686 104
imp 3679 3687
all 3688
all 3689
all 3690
spec 704 255 1071
spec 3691 127 3692
spec 3672 17 3693
spec 3641 1 3694
spec 3611 5 3695
= 739 127
imp 3697 89
all 3698
imp 3699 89
= 293 255
imp 3701 89
all 3702
imp 3703 89
imp 3557 3609
imp 3704 3705
imp 757 3013
all 3707
spec 3708 17 1071
spec 3706 1 3709
mp 3700 3710 1071
mp 3511 3711 1071
mp 3582 3696 3712
mp 3570 3713 1071
subst 3557 1 5 3714 1071
mp 3542 1071 3715
intro 3716
gen 3717
mp 3513 3530 3718
intro 3719
dne 3720
intro 3721
intro 3722
intro 3723
gen 3724
gen 3725
gen 3726
gen 3727
gen 3728
gen 3729
gen 3730
mp 831 3496 3731
intro 3732
imp 447 367
imp 331 3734
all 3735
+ 255 17
+ 3737 1
= 3738 5
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
imp 3745 89
imp 331 3746
imp 3747 89
imp 3748 89
all 3749
+ 591 112
+ 3751 1
= 3752 5
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 370 3757
imp 3758 89
imp 3759 89
imp 331 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
spec 380 113 1071
spec 3765 5 3766
= 293 938
imp 3768 89
all 3769
imp 3770 89
+ 943 127
= 17 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3771 3777
imp 3778 89
imp 806 254
imp 917 3780
all 3781
all 3782
imp 3783 89
imp 3779 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 773 724
imp 757 3793
all 3794
all 3795
imp 3796 89
all 3797
= 8 255
imp 3799 89
all 3800
imp 3801 89
imp 3802 367
imp 331 3803
all 3804
= 1271 5
imp 3806 89
all 3807
imp 3808 89
imp 806 724
imp 917 3810
all 3811
all 3812
imp 3813 89
all 3814
imp 3815 89
imp 3809 3816
imp 3805 3817
imp 331 3818
= 1540 5
imp 3820 89
all 3821
imp 3822 89
imp 3012 724
imp 590 3824
all 3825
all 3826
imp 3827 89
all 3828
imp 3829 89
imp 3823 3830
imp 370 3831
imp 331 3832
all 3833
= 1824 5
imp 3835 89
all 3836
imp 3837 89
= 1277 600
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 597 3843
imp 3844 89
imp 3845 724
imp 590 3846
all 3847
all 3848
imp 3849 89
all 3850
imp 3851 89
imp 3838 3852
imp 370 3853
imp 331 3854
all 3855
all 3856
spec 737 127 1071
spec 3857 112 3858
spec 3834 17 3859
spec 3819 1 3860
mp 331 3861 1071
mp 3736 3862 1071
= 1122 3737
imp 3864 89
all 3865
imp 3866 89
= 1271 3751
imp 3868 89
all 3869
imp 3870 89
imp 3756 3809
imp 3871 3872
= 1540 17
imp 3874 89
all 3875
imp 3876 89
imp 108 3823
imp 3877 3878
all 3879
+ 127 5
spec 125 127 1071
spec 3880 3881 3882
spec 3873 1 3883
= 3881 3881
spec 3865 5 1071
refl 3881
law 3887
mp 3885 3886 3888
intro 3889
mp 3867 3884 3890
mp 3742 3891 1071
mp 1749 3863 3892
+ 637 1
= 3894 2151
imp 3895 89
all 3896
imp 3897 89
+ 2156 255
= 17 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3898 3904
imp 3905 89
imp 3012 254
imp 2146 3907
all 3908
all 3909
imp 3910 89
imp 3906 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
* 637 112
s 3920
= 293 3921
imp 3922 89
all 3923
imp 3924 89
* 1 3921
+ 3926 127
= 5 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 3925 3932
imp 3933 89
= 127 2615
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 2613 3939
imp 3940 89
= 112 2615
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 2613 3946
imp 3947 89
imp 3941 3948
imp 917 3949
all 3950
all 3951
imp 3952 89
imp 3934 3953
imp 3954 89
imp 3955 89
all 3956
imp 3802 495
imp 331 3958
all 3959
= 8 591
imp 3961 89
all 3962
imp 3963 89
imp 3964 576
imp 331 3965
all 3966
* 863 127
s 3968
= 169 3969
imp 3970 89
all 3971
imp 3972 89
* 1 3969
+ 3974 17
= 5 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3973 3980
imp 3981 89
= 255 600
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 597 3987
imp 3988 89
imp 3989 614
imp 2146 3990
all 3991
all 3992
imp 3993 89
imp 3982 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 363 3999
imp 3967 4000
imp 572 4001
imp 363 451
imp 331 4003
all 4004
= 5 3563
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 3561 4010
imp 4011 89
= 591 766
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 763 4017
imp 4018 89
= 112 766
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 763 4024
imp 4025 89
imp 4019 4026
imp 590 4027
all 4028
all 4029
imp 4030 89
imp 4012 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 447 4036
imp 4005 4037
imp 443 4038
all 4039
spec 630 1 1071
spec 629 5 4041
spec 4040 112 4042
spec 4002 17 4043
mp 302 4044 1071
mp 3960 4045 1071
= 3752 17
imp 4047 89
all 4048
imp 4049 89
= 113 3751
imp 4051 89
all 4052
imp 4053 89
+ 598 127
= 128 4055
imp 4056 89
all 4057
imp 4058 89
+ 4055 1
= 4060 5
imp 4061 89
all 4062
imp 4063 89
imp 4064 709
imp 4059 4065
= 1122 17
imp 4067 89
all 4068
imp 4069 89
imp 108 1749
imp 4070 4071
all 4072
spec 125 17 1071
spec 4073 3737 4074
spec 4066 5 4075
+ 17 255
= 4077 3737
spec 4052 255 1071
+ 1 112
= 113 4080
spec 15 17 1071
spec 4081 255 4082
mp 4078 4079 4083
intro 4084
mp 4054 4076 4085
mp 4050 4086 1071
mp 117 4046 4087
+ 863 1
* 1981 5
s 4090
= 4089 4091
imp 4092 89
all 4093
imp 4094 89
* 1 4091
+ 4096 591
= 17 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4095 4102
imp 4103 89
= 169 797
imp 4105 89
all 4106
imp 4107 89
imp 3035 254
imp 4108 4109
all 4110
all 4111
imp 4112 89
imp 4104 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
spec 4119 1 1071
imp 806 3948
imp 917 4123
all 4124
all 4125
imp 4126 89
imp 3934 4127
imp 4128 89
spec 3914 17 1071
mp 3934 1071 1071
= 739 764
imp 4132 89
all 4133
imp 4134 89
= 255 2930
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 2928 4140
imp 4141 89
= 127 2930
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 2928 4147
imp 4148 89
imp 4142 4149
imp 4135 4150
= 255 766
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 763 4156
imp 4157 89
imp 4019 4158
imp 4108 4159
all 4160
spec 4161 5 1071
spec 4151 1 4162
mp 917 4163 1071
* 382 797
s 4165
= 7 4166
imp 4167 89
all 4168
imp 4169 89
* 1 4166
+ 4171 5
= 1130 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 4170 4177
imp 4178 89
imp 4179 4142
imp 4135 4180
imp 3035 4019
imp 4108 4182
all 4183
spec 4184 5 1071
spec 4181 1 4185
mp 917 4186 1071
mp 806 4187 1071
mp 3941 4164 4188
intro 4189
intro 4190
gen 4191
gen 4192
mp 4126 4131 4193
intro 4194
mp 4129 4130 4195
intro 4196
mp 3916 4122 4197
intro 4198
intro 4199
mp 3952 1071 1071
intro 4201
intro 4202
mp 3954 1071 4203
intro 4204
dne 4205
mp 3952 4200 4206
intro 4207
intro 4131
intro 4209
mp 3954 1071 4210
intro 4211
dne 4212
mp 3934 4208 4213
intro 4214
mp 3955 4215 1071
mp 4121 1071 4216
intro 4217
gen 4218
mp 3957 4088 4219
intro 4220
dne 4221
mp 3919 1071 4222
intro 4223
gen 4224
mp 3798 3893 4225
intro 4226
dne 4227
intro 4228
mp 3742 1071 1071
intro 4230
intro 4231
mp 3744 1071 4232
intro 4233
dne 4234
mp 3742 4229 4235
intro 4236
mp 3736 1071 1071
intro 4238
intro 4239
mp 3744 1071 4240
intro 4241
dne 4242
mp 3736 4237 4243
intro 4244
mp 3745 1071 1071
intro 4246
intro 4247
mp 3747 1071 4248
intro 4249
dne 4250
mp 3745 4245 4251
intro 4252
mp 331 1071 1071
intro 4254
intro 4255
mp 3747 1071 4256
intro 4257
dne 4258
mp 331 4253 4259
intro 4260
mp 3748 4261 1071
mp 3792 1071 4262
intro 4263
gen 4264
mp 3750 3767 4265
intro 4266
dne 4267
gen 4268
gen 4269
gen 4270
gen 4271
mp 790 3733 4272
intro 4273
= 169 127
imp 4275 89
all 4276
imp 4277 89
imp 773 3948
imp 4278 4279
all 4280
all 4281
imp 4282 89
all 4283
imp 4284 89
imp 363 4285
all 4286
= 25 17
imp 4288 89
all 4289
imp 4290 89
spec 4286 5 1071
spec 92 5 1071
mp 4291 4292 4293
intro 4294
= 169 292
imp 4296 89
all 4297
imp 4298 89
imp 4299 4279
all 4300
all 4301
imp 4302 89
all 4303
imp 4304 89
imp 502 4305
imp 4286 4306
all 4307
= 2 17
imp 4309 89
all 4310
imp 4311 89
imp 239 725
all 4313
all 4314
imp 4315 89
all 4316
imp 4317 89
imp 4312 4318
ind 4286
= 0 247
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 245 4325
imp 4326 89
imp 2622 4327
imp 239 4328
all 4329
all 4330
spec 4316 0 1071
= 169 17
imp 4333 89
all 4334
imp 4335 89
spec 181 5 1071
= 739 0
imp 4338 89
all 4339
imp 4340 89
imp 97 1368
imp 4341 4342
= 293 17
imp 4344 89
all 4345
imp 4346 89
= 293 5
imp 4348 89
all 4349
imp 4350 89
imp 108 4351
imp 4347 4352
all 4353
spec 125 6 1071
spec 4354 0 4355
spec 4343 5 4356
mp 239 4357 1071
spec 97 5 1071
mp 4312 4358 4359
mp 4336 4337 4360
intro 4361
dne 4362
intro 4363
intro 4364
gen 4365
gen 4366
mp 4331 4332 4367
intro 4368
intro 4369
mp 4319 4320 4370
mp 363 1071 1071
= 169 637
imp 4373 89
all 4374
imp 4375 89
imp 806 614
imp 4376 4377
all 4378
all 4379
imp 4380 89
all 4381
imp 4382 89
imp 2937 89
all 4384
imp 773 89
all 4386
imp 4387 89
= 797 247
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 245 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
all 4398
spec 419 255 1071
spec 4399 127 4400
spec 4388 5 4401
imp 3012 4026
imp 867 4403
all 4404
all 4405
imp 4406 89
all 4407
imp 4408 89
* 292 255
s 4410
= 169 4411
imp 4412 89
all 4413
imp 4414 89
* 1 4411
+ 4416 17
= 5 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4415 4422
imp 4423 89
imp 4158 4026
imp 757 4425
all 4426
all 4427
imp 4428 89
imp 4424 4429
imp 4430 89
imp 4431 89
all 4432
= 298 255
imp 4434 89
all 4435
imp 4436 89
= 59 591
imp 4438 89
all 4439
imp 4440 89
imp 3802 4441
imp 331 4442
all 4443
* 637 591
s 4445
= 169 4446
imp 4447 89
all 4448
imp 4449 89
* 1 4446
+ 4451 17
= 5 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4450 4457
imp 4458 89
= 591 799
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 796 4464
imp 4465 89
= 112 799
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 796 4471
imp 4472 89
imp 4466 4473
imp 917 4474
all 4475
all 4476
imp 4477 89
imp 4459 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 3802 4483
imp 4444 4484
imp 4437 4485
= 298 591
imp 4487 89
all 4488
imp 4489 89
= 59 598
imp 4491 89
all 4492
imp 4493 89
imp 363 4494
imp 331 4495
all 4496
= 5 3535
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 3534 4502
imp 4503 89
= 598 3005
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 3003 4509
imp 4510 89
= 112 3005
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 3003 4516
imp 4517 89
imp 4511 4518
imp 590 4519
all 4520
all 4521
imp 4522 89
imp 4504 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 3964 4528
imp 4497 4529
imp 4490 4530
all 4531
= 764 600
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 597 4537
imp 4538 89
imp 4539 614
imp 590 4540
all 4541
all 4542
imp 4543 89
imp 586 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 363 4549
imp 579 4550
imp 572 4551
all 4552
all 4553
spec 630 5 1071
spec 4554 112 4555
spec 4532 17 4556
spec 4486 1 4557
mp 443 4558 1071
= 8 598
imp 4560 89
all 4561
imp 4562 89
imp 4563 4441
imp 331 4564
spec 4565 1 1071
mp 331 4566 1071
= 128 591
imp 4568 89
all 4569
imp 4570 89
= 25 255
imp 4572 89
all 4573
imp 4574 89
imp 1749 108
imp 4575 4576
spec 125 1 1071
spec 124 112 4578
spec 4577 255 4579
mp 447 4580 1071
mp 4571 4581 1071
mp 3964 4567 4582
intro 4583
intro 4584
gen 4585
mp 454 4559 4586
= 1540 127
imp 4588 89
all 4589
imp 4590 89
imp 3838 108
imp 3152 4592
spec 124 591 4578
spec 4593 112 4594
* 292 598
s 4596
= 7 4597
imp 4598 89
all 4599
imp 4600 89
* 1 4597
+ 4602 5
= 764 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4601 4608
imp 4609 89
= 8 764
imp 4611 89
all 4612
imp 4613 89
imp 4610 4614
= 8 797
imp 4616 89
all 4617
imp 4618 89
imp 806 4619
all 4620
= 8 1130
imp 4622 89
all 4623
imp 4624 89
imp 3523 4625
all 4626
all 4627
spec 635 591 1071
spec 4628 255 4629
spec 4621 17 4630
spec 4615 1 4631
mp 2937 4632 1071
mp 4563 4595 4633
mp 4591 4634 1071
mp 447 4587 4635
imp 3035 4473
imp 2101 4637
all 4638
all 4639
imp 4640 89
all 4641
imp 4642 89
spec 4641 1 1071
= 5 255
imp 4645 89
= 739 598
imp 4647 89
all 4648
imp 4649 89
= 591 3661
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 3660 4655
imp 4656 89
= 127 3661
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 3660 4662
imp 4663 89
imp 4657 4664
imp 4650 4665
= 255 3005
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 3003 4671
imp 4672 89
imp 4511 4673
imp 2146 4674
all 4675
spec 4676 5 1071
spec 4666 1 4677
mp 757 4678 1071
* 382 1130
s 4680
= 7 4681
imp 4682 89
all 4683
imp 4684 89
* 1 4681
+ 4686 5
= 1277 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4685 4692
imp 4693 89
imp 4694 4657
imp 4650 4695
imp 3059 4511
imp 2146 4697
all 4698
spec 4699 5 1071
spec 4696 1 4700
mp 757 4701 1071
mp 3012 4702 1071
mp 4158 4679 4703
intro 4704
= 25 591
imp 4706 89
all 4707
imp 4708 89
spec 3155 255 3156
spec 2532 255 2533
mp 867 4711 1071
mp 4709 4710 4712
mp 4646 4713 1071
mp 757 4705 4714
mp 4026 1071 4715
intro 4716
* 6 764
s 4718
= 169 4719
imp 4720 89
all 4721
imp 4722 89
* 1 4719
+ 4724 17
= 127 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4723 4730
imp 4731 89
subst 3184 5 255 1071 3186
* 863 797
s 4734
= 7 4735
imp 4736 89
all 4737
imp 4738 89
* 1 4735
+ 4740 5
= 1130 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4739 4746
imp 4747 89
* 1981 764
s 4749
= 7 4750
imp 4751 89
all 4752
imp 4753 89
* 1 4750
+ 4755 5
= 127 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4754 4761
imp 4762 89
= 293 4735
imp 4764 89
all 4765
imp 4766 89
+ 4740 127
= 1130 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4767 4773
imp 4774 89
* 1981 1130
s 4776
= 3894 4777
imp 4778 89
all 4779
imp 4780 89
* 1 4777
+ 4782 255
= 1277 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4781 4788
imp 4789 89
= 7 4777
imp 4791 89
all 4792
imp 4793 89
+ 4782 5
= 1277 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4794 4800
imp 4801 89
= 127 1
imp 4802 4803
imp 4790 4804
* 2030 1277
s 4806
= 169 4807
imp 4808 89
all 4809
imp 4810 89
* 1 4807
+ 4812 17
= 1546 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4811 4818
imp 4819 89
= 7 4807
imp 4821 89
all 4822
imp 4823 89
+ 4812 5
= 1546 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 4824 4830
imp 4831 89
imp 4832 104
imp 4820 4833
all 4834
* 382 1546
s 4836
= 169 4837
imp 4838 89
all 4839
imp 4840 89
* 1 4837
+ 4842 17
= 1831 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 4841 4848
imp 4849 89
= 7 4837
imp 4851 89
all 4852
imp 4853 89
+ 4842 5
= 1831 4855
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 4854 4860
imp 4861 89
imp 4862 104
imp 4850 4863
all 4864
all 4865
= 1904 541
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 539 4871
imp 4872 89
= 1904 691
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 690 4878
imp 4879 89
imp 4880 104
imp 4873 4881
all 4882
all 4883
all 4884
spec 704 797 1071
spec 4885 764 4886
spec 4866 255 4887
spec 4835 112 4888
spec 4805 1 4889
mp 4775 4890 1071
mp 4748 4891 1071
subst 4763 112 1 4892 1071
intro 4893
* 6 1130
s 4895
= 169 4896
imp 4897 89
all 4898
imp 4899 89
* 1 4896
+ 4901 17
= 1277 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4900 4907
imp 4908 89
= 1 591
refl 255
law 4911
subst 4910 255 5 4733 4912
subst 4909 5 255 4913 1071
mp 4748 4894 4914
subst 4732 255 5 4733 4915
mp 4026 1071 4916
intro 4917
mp 4646 4717 4918
intro 4919
dne 4920
intro 4921
intro 4922
gen 4923
gen 4924
mp 4406 4644 4925
intro 4926
intro 4927
mp 4428 1071 1071
intro 4929
intro 4930
mp 4430 1071 4931
intro 4932
dne 4933
mp 4428 4928 4934
intro 4935
mp 4424 1071 1071
intro 4937
intro 4938
mp 4430 1071 4939
intro 4940
dne 4941
mp 4424 4936 4942
intro 4943
mp 4431 4944 1071
mp 4643 1071 4945
intro 4946
gen 4947
mp 4433 4636 4948
intro 4949
dne 4950
mp 4409 1071 4951
intro 4952
gen 4953
mp 4385 4402 4954
intro 4955
dne 4956
mp 4383 1071 4957
intro 4958
gen 4959
mp 4284 4372 4960
intro 4961
dne 4962
intro 4963
= 25 168
imp 4965 89
all 4966
imp 4967 89
imp 186 108
imp 4968 4969
spec 124 193 4578
spec 4970 17 4971
spec 102 1 1071
mp 102 4972 4973
mp 502 4974 1071
mp 363 4964 4975
intro 4976
intro 4977
gen 4978
mp 4308 4371 4979
mp 4287 4295 4980
intro 4981
intro 4982
intro 4983
gen 4984
gen 4985
gen 4986
gen 4987
mp 738 4274 4988
intro 4989
+ 549 5
= 4991 255
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 690 4996
imp 4997 89
+ 549 17
= 4999 255
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 539 5004
imp 5005 89
= 739 4411
imp 5007 89
all 5008
imp 5009 89
* 4411 1
+ 5011 112
= 5012 591
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5010 5017
imp 5018 89
= 7 4411
imp 5020 89
all 5021
imp 5022 89
+ 5011 5
= 5024 591
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5023 5029
imp 5030 89
imp 5031 1767
imp 5019 5032
* 4446 1
+ 5034 17
= 5035 598
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 4450 5040
imp 5041 89
= 7 4446
imp 5043 89
all 5044
imp 5045 89
+ 5034 5
= 5047 598
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5046 5052
imp 5053 89
imp 5054 104
imp 5042 5055
all 5056
= 661 764
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 660 5062
imp 5063 89
= 388 764
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 386 5069
imp 5070 89
imp 5071 104
imp 5064 5072
all 5073
all 5074
spec 680 127 1071
spec 5075 240 5076
spec 5057 5 5077
spec 5033 1 5078
+ 4416 5
= 591 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 5023 5085
imp 5086 89
imp 5087 5031
* 593 1
+ 5089 5
= 5090 598
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 597 5095
imp 5096 89
imp 607 5097
all 5098
= 764 247
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 245 5104
imp 5105 89
= 402 764
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 245 5111
imp 5112 89
imp 5106 5113
all 5114
all 5115
spec 685 127 1071
spec 5116 112 5117
spec 5099 17 5118
spec 5088 5 5119
mp 548 5120 1071
mp 5006 5079 5121
spec 5088 1 5119
mp 698 5123 1071
mp 4998 5122 5124
intro 5125
intro 5126
gen 5127
gen 5128
gen 5129
gen 5130
gen 5131
mp 705 4990 5132
intro 5133
mp 245 1071 1071
intro 5135
intro 5136
mp 253 1071 5137
intro 5138
dne 5139
mp 245 1071 5140
mp 251 1071 1071
intro 5142
intro 5143
mp 253 1071 5144
intro 5145
dne 5146
spec 5001 1 1071
* 507 5
+ 5149 17
= 5150 1
= 1 255
refl 127
law 5153
subst 5152 127 247 1071 5154
= 5150 42
= 549 540
spec 66 241 1071
spec 5157 1 5158
refl 402
law 5160
subst 5156 401 246 5159 5161
subst 5151 247 127 5155 5162
mp 403 5148 5163
intro 5164
mp 5003 1071 5165
intro 5166
gen 5167
mp 250 5147 5168
intro 5169
dne 5170
mp 406 5141 5171
intro 5172
intro 5173
gen 5174
gen 5175
gen 5176
gen 5177
mp 686 5134 5178
intro 5179
imp 647 89
all 5181
= 112 17
+ 642 17
= 643 5184
+ 1 127
= 5186 4080
= 127 112
imp 5187 5188
+ 1 255
= 5190 13
= 255 5
imp 5191 5192
all 5193
spec 46 112 1071
spec 5194 17 5195
spec 5189 642 5196
* 637 17
+ 5198 127
= 5199 1
= 591 1
* 637 1
+ 5202 112
+ 5198 112
= 5203 5204
imp 363 1767
imp 121 5206
spec 214 5 1071
spec 5207 1 5208
= 739 637
imp 5210 89
all 5211
imp 5212 89
= 293 863
imp 5214 89
all 5215
imp 5216 89
+ 937 112
= 5218 591
+ 5202 127
= 5220 591
imp 5221 204
imp 5219 5222
imp 5217 5223
= 3894 1981
imp 5225 89
all 5226
imp 5227 89
+ 2150 127
= 5229 598
* 863 1
+ 5231 255
= 5232 598
imp 5233 204
imp 5230 5234
imp 5228 5235
all 5236
= 4089 2030
imp 5238 89
all 5239
imp 5240 89
+ 4090 255
= 5242 764
* 1981 1
+ 5244 17
= 5245 764
imp 5246 204
imp 5243 5247
imp 5241 5248
all 5249
all 5250
= 293 1973
imp 5252 89
all 5253
imp 5254 89
* 2030 5
+ 5256 112
= 5257 797
* 2030 1
+ 5259 17
= 5260 797
imp 5261 204
imp 5258 5262
imp 5255 5263
all 5264
all 5265
all 5266
= 643 1130
= 646 1130
imp 5269 204
imp 5268 5270
imp 641 5271
all 5272
all 5273
all 5274
all 5275
spec 655 255 1071
spec 5276 127 5277
spec 5267 17 5278
spec 5251 112 5279
spec 5237 1 5280
spec 5224 5 5281
mp 5213 5282 1071
mp 647 5283 1071
mp 644 5284 1071
mp 108 5209 5285
= 3894 863
imp 5287 89
all 5288
imp 5289 89
= 5199 591
= 5203 591
imp 5292 363
imp 5291 5293
imp 5290 5294
= 4089 1981
imp 5296 89
all 5297
imp 5298 89
+ 2150 255
= 5300 598
+ 5231 127
= 5302 598
imp 5303 204
imp 5301 5304
imp 5299 5305
all 5306
= 3219 2030
imp 5308 89
all 5309
imp 5310 89
+ 4090 591
= 5312 764
imp 5313 5247
imp 5311 5314
all 5315
all 5316
spec 5267 112 5278
spec 5317 17 5318
spec 5307 5 5319
spec 5295 1 5320
mp 641 5321 1071
mp 644 5322 1071
mp 647 5323 1071
mp 204 5286 5324
subst 3184 5 1 5325 3186
subst 1769 1 5 5326 1771
refl 5184
law 5328
subst 5205 5 1 5327 5329
= 1 5218
refl 646
law 5332
subst 5331 646 255 1071 5333
subst 5201 646 5184 5330 5334
subst 5200 255 5184 5335 1071
mp 5185 5197 5336
mp 5183 1071 5337
intro 5338
gen 5339
mp 5182 1071 5340
intro 5341
dne 5342
mp 37 1071 5343
intro 5344
gen 5345
mp 664 1071 5346
intro 5347
dne 5348
intro 5349
mp 672 1071 1071
intro 5351
intro 5352
mp 674 1071 5353
intro 5354
dne 5355
mp 672 5350 5356
intro 5357
mp 386 1071 1071
intro 5359
intro 5360
mp 674 1071 5361
intro 5362
dne 5363
mp 386 5358 5364
intro 5365
mp 675 5366 1071
intro 5367
mp 665 1071 1071
intro 5369
intro 5370
mp 667 1071 5371
intro 5372
dne 5373
mp 665 5368 5374
intro 5375
mp 660 1071 1071
intro 5377
intro 5378
mp 667 1071 5379
intro 5380
dne 5381
mp 660 5376 5382
intro 5383
mp 668 5384 1071
intro 5385
intro 5386
gen 5387
gen 5388
gen 5389
gen 5390
mp 681 5180 5391
intro 5392
s 5199
+ 5394 1
= 5395 5199
imp 5396 89
all 5397
imp 5398 89
spec 181 643 1071
+ 5218 1
= 5401 5199
imp 5402 89
all 5403
imp 5404 89
= 5395 5218
imp 5406 89
all 5407
imp 5408 89
* 863 112
+ 5410 255
s 5411
+ 5412 1
* 863 17
+ 5414 127
= 5413 5415
imp 5416 89
all 5417
imp 5418 89
+ 5415 1
= 5420 5
imp 5421 89
all 5422
imp 5423 89
= 5413 5
imp 5425 89
all 5426
imp 5427 89
imp 5424 5428
imp 5419 5429
* 1981 127
+ 5431 591
s 5432
+ 5433 1
= 5434 17
imp 5435 89
all 5436
imp 5437 89
= 5434 5
imp 5439 89
all 5440
imp 5441 89
imp 108 5442
imp 5438 5443
all 5444
s 643
spec 125 5446 1071
spec 5445 646 5447
spec 5430 643 5448
+ 5198 637
+ 5450 1
= 5451 5218
imp 5452 89
all 5453
imp 5454 89
= 5395 5450
imp 5456 89
all 5457
imp 5458 89
+ 5410 863
= 5413 5460
imp 5461 89
all 5462
imp 5463 89
+ 5460 1
= 5465 5
imp 5466 89
all 5467
imp 5468 89
imp 5469 5428
imp 5464 5470
+ 642 292
spec 5445 5472 5447
spec 5471 646 5473
+ 5198 292
+ 5475 1
= 5476 5450
imp 5477 89
all 5478
imp 5479 89
= 5395 5475
imp 5481 89
all 5482
imp 5483 89
+ 5410 637
= 5413 5485
imp 5486 89
all 5487
imp 5488 89
+ 5485 1
= 5490 5
imp 5491 89
all 5492
imp 5493 89
imp 5494 5428
imp 5489 5495
+ 642 382
spec 5445 5497 5447
spec 5496 5472 5498
= 5446 5497
= 5394 1
imp 5501 5428
spec 110 5446 1071
spec 5502 5497 5503
= 1 5475
addS 642 112
law 5506
refl 5497
law 5508
subst 5505 5497 5446 5507 5509
mp 5500 5504 5510
mp 5484 5499 5511
+ 5198 1
= 5513 5198
imp 5514 89
all 5515
imp 5516 89
+ 5410 1
= 5518 5410
imp 5519 89
all 5520
imp 5521 89
= 3894 5
imp 5523 89
all 5524
imp 5525 89
+ 5410 5
= 5490 5527
imp 5528 89
all 5529
imp 5530 89
imp 5526 5531
imp 5522 5532
+ 5431 1
= 5534 5431
imp 5535 89
all 5536
imp 5537 89
+ 5431 17
+ 5539 1
+ 5431 5
= 5540 5541
imp 5542 89
all 5543
imp 5544 89
imp 108 5545
imp 5538 5546
all 5547
+ 3333 1
= 5549 112
imp 5550 89
all 5551
imp 5552 89
+ 3333 17
+ 5554 1
= 5555 135
imp 5556 89
all 5557
imp 5558 89
imp 108 5559
imp 5553 5560
all 5561
all 5562
spec 144 642 1071
spec 5563 642 5564
spec 5548 382 5565
spec 5533 292 5566
spec 92 642 1071
mp 5517 5567 5568
mp 641 5569 1071
mp 5480 5512 5570
mp 5459 5474 5571
+ 937 1
= 5573 5218
imp 5574 89
all 5575
imp 5576 89
= 5451 937
imp 5578 89
all 5579
imp 5580 89
= 5465 5414
imp 5582 89
all 5583
imp 5584 89
+ 5414 1
= 5586 5
imp 5587 89
all 5588
imp 5589 89
imp 5590 5469
imp 5585 5591
+ 5431 1981
+ 5593 1
= 5594 17
imp 5595 89
all 5596
imp 5597 89
= 5594 5
imp 5599 89
all 5600
imp 5601 89
imp 108 5602
imp 5598 5603
all 5604
spec 125 5472 1071
spec 5605 645 5606
spec 5592 646 5607
* 637 168
+ 5609 1
= 5610 937
imp 5611 89
all 5612
imp 5613 89
= 5451 5609
imp 5615 89
all 5616
imp 5617 89
* 863 382
= 5465 5619
imp 5620 89
all 5621
imp 5622 89
+ 5619 1
= 5624 5
imp 5625 89
all 5626
imp 5627 89
imp 5628 5469
imp 5623 5629
* 292 6
spec 5605 5631 5606
spec 5630 645 5632
= 5472 5631
= 5450 1
imp 5635 5469
spec 110 5472 1071
spec 5636 5631 5637
= 1 5609
mulS 292 5
law 5640
refl 5631
law 5642
subst 5639 5631 5472 5641 5643
mp 5634 5638 5644
mp 5618 5633 5645
= 3894 637
imp 5647 89
all 5648
imp 5649 89
= 4089 863
imp 5651 89
all 5652
imp 5653 89
= 5624 2150
imp 5655 89
all 5656
imp 5657 89
imp 1368 5658
imp 5654 5659
= 3219 1981
imp 5661 89
all 5662
imp 5663 89
* 1981 17
+ 5665 1
= 5666 4090
imp 5667 89
all 5668
imp 5669 89
imp 108 5670
imp 5664 5671
all 5672
= 3232 112
imp 5674 89
all 5675
imp 5676 89
* 2030 17
+ 5678 1
= 5679 148
imp 5680 89
all 5681
imp 5682 89
imp 108 5683
imp 5677 5684
all 5685
all 5686
spec 157 292 1071
spec 5687 292 5688
spec 5673 6 5689
spec 5660 1 5690
spec 92 292 1071
mp 5650 5691 5692
mp 186 5693 1071
mp 5614 5646 5694
mp 5581 5608 5695
= 646 646
spec 5575 17 1071
mp 5697 5698 5333
intro 5699
mp 5577 5696 5700
mp 5455 5572 5701
mp 5409 5449 5702
= 646 643
= 5218 1
imp 5705 5424
spec 110 646 1071
spec 5706 643 5707
= 1 5199
refl 643
law 5710
subst 5709 643 255 1071 5711
subst 5705 255 643 5712 1071
mp 5704 5708 5713
mp 5405 5703 5714
mp 5399 5400 5715
intro 5716
imp 204 89
spec 321 1 1071
spec 320 5 5719
mp 5718 5720 1071
mp 186 5717 5721
intro 5722
dne 5723
intro 5724
intro 5725
intro 5726
gen 5727
gen 5728
gen 5729
gen 5730
gen 5731
gen 5732
mp 656 5393 5733
intro 5734
+ 5 246
= 5736 127
spec 4573 246 1071
* 5 507
+ 17 5739
= 5740 1
= 25 42
spec 15 5 1071
spec 5742 246 5743
subst 5741 247 127 5155 5744
mp 5737 5738 5745
intro 5746
mp 4575 1071 5747
intro 5748
gen 5749
mp 250 5147 5750
intro 5751
dne 5752
intro 5753
gen 5754
gen 5755
gen 5756
gen 5757
mp 636 5735 5758
intro 5759
* 6 255
s 5761
* 5762 1
* 4411 17
s 5764
= 5763 5765
imp 5766 89
all 5767
imp 5768 89
imp 2520 5769
all 5770
imp 5771 89
all 5772
imp 204 451
imp 331 5774
all 5775
* 6 591
s 5777
* 5778 1
* 2924 17
s 5780
= 5779 5781
imp 5782 89
all 5783
imp 5784 89
imp 502 5785
all 5786
imp 5787 89
all 5788
imp 5789 89
imp 5776 5790
imp 443 5791
spec 521 17 1071
spec 5792 5 5793
mp 572 5794 1071
mp 579 5795 1071
+ 4416 112
= 5 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5010 5802
imp 5803 89
imp 773 4026
imp 757 5805
all 5806
all 5807
imp 5808 89
imp 5804 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
s 5149
* 506 255
+ 5816 17
* 5815 5817
+ 255 5818
= 5819 541
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 539 5824
imp 5825 89
* 4446 112
s 5827
* 4445 598
+ 5829 127
* 5828 5830
+ 598 5831
= 5832 600
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 597 5837
imp 5838 89
imp 607 5839
imp 590 5840
all 5841
all 5842
imp 5843 89
imp 5826 5844
imp 5845 89
s 401
* 240 127
+ 5848 5
* 5847 5849
+ 127 5850
spec 5812 5851 1071
= 25 506
imp 5853 89
all 5854
imp 5855 89
imp 121 2531
spec 175 5 1071
spec 5857 240 5858
= 128 506
imp 5860 89
all 5861
imp 5862 89
= 25 127
imp 5864 89
all 5865
imp 5866 89
= 113 255
imp 5868 89
all 5869
imp 5870 89
imp 1749 121
imp 5871 5872
= 128 17
imp 5874 89
all 5875
imp 5876 89
imp 108 709
imp 5877 5878
all 5879
spec 125 5 1071
spec 5880 112 5881
spec 5873 240 5882
mp 5867 5883 1071
+ 2808 1
= 5885 506
imp 5886 89
all 5887
imp 5888 89
= 128 2808
imp 5890 89
all 5891
imp 5892 89
* 51 255
= 1122 5894
imp 5895 89
all 5896
imp 5897 89
+ 5894 1
= 5899 5
imp 5900 89
all 5901
imp 5902 89
imp 5903 1749
imp 5898 5904
= 1271 17
imp 5906 89
all 5907
imp 5908 89
imp 108 3809
imp 5909 5910
all 5911
spec 125 112 1071
spec 5912 1698 5913
spec 5905 240 5914
= 112 1698
imp 4803 1749
spec 110 112 1071
spec 5917 1698 5918
= 1 2808
spec 56 112 1071
refl 1698
law 5922
subst 5920 1698 112 5921 5923
mp 5916 5919 5924
mp 5893 5915 5925
= 128 127
imp 5927 89
all 5928
imp 5929 89
= 298 382
imp 5931 89
all 5932
imp 5933 89
= 298 292
imp 5935 89
all 5936
imp 5937 89
= 5899 642
imp 5939 89
all 5940
imp 5941 89
imp 1749 5942
imp 5938 5943
= 298 637
imp 5945 89
all 5946
imp 5947 89
+ 1620 1
= 5949 937
imp 5950 89
all 5951
imp 5952 89
imp 108 5953
imp 5948 5954
all 5955
= 5949 148
imp 5957 89
all 5958
imp 5959 89
imp 108 5960
imp 572 5961
all 5962
all 5963
spec 157 51 1071
spec 5964 168 5965
spec 5956 112 5966
spec 5944 112 5967
spec 326 17 1071
mp 5934 5968 5969
spec 92 112 1071
mp 5930 5970 5971
mp 5889 5926 5972
mp 5863 5884 5973
mp 5856 5859 5974
mp 539 1071 5975
* 1 5849
+ 5977 127
* 5978 241
+ 5979 5
= 5851 5980
spec 5821 5978 1071
s 549
* 5983 5817
+ 255 5984
* 1 5817
+ 5986 255
* 5987 507
+ 5988 17
= 5985 5989
s 5011
* 4410 591
+ 5992 5
* 5991 5993
+ 591 5994
* 1 5993
+ 5996 591
* 5997 4411
+ 5998 5
= 5995 5999
all 6000
s 5034
* 4445 17
+ 6003 5
* 6002 6004
+ 17 6005
* 1 6004
+ 6007 17
* 6008 4446
+ 6009 5
= 6006 6010
all 6011
all 6012
spec 534 240 1071
spec 6013 127 6014
spec 6001 5 6015
spec 5990 1 6016
mp 5981 5982 6017
intro 6018
mp 5823 5976 6019
intro 6020
mp 5826 1071 6021
= 5089 5831
imp 6023 89
all 6024
imp 6025 89
* 3498 1
= 6027 5
imp 6028 89
all 6029
imp 6030 89
+ 764 5
= 6032 3535
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 3534 6037
imp 6038 89
imp 6031 6039
imp 3542 6040
+ 5992 112
* 5765 6042
= 169 3544
imp 6044 89
all 6045
imp 6046 89
+ 3549 17
= 797 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 6047 6053
imp 6054 89
* 3544 1
= 6056 5
imp 6057 89
all 6058
imp 6059 89
+ 797 5
= 6061 6048
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6047 6066
imp 6067 89
imp 6060 6068
imp 6055 6069
all 6070
= 169 4166
imp 6072 89
all 6073
imp 6074 89
+ 4171 17
= 1130 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6075 6081
imp 6082 89
* 4166 1
= 6084 5
imp 6085 89
all 6086
imp 6087 89
+ 1130 5
= 6089 6076
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6075 6094
imp 6095 89
imp 6088 6096
imp 6083 6097
all 6098
all 6099
= 1277 541
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 539 6105
imp 6106 89
+ 1277 5
= 6108 541
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 539 6113
imp 6114 89
imp 553 6115
imp 6107 6116
all 6117
all 6118
all 6119
spec 567 591 1071
spec 6120 255 6121
spec 6100 5 6122
spec 6071 1 6123
spec 6041 6043 6124
mp 607 6125 1071
= 5089 5828
imp 6127 89
all 6128
imp 6129 89
* 863 598
s 6131
* 6132 127
s 6133
= 6027 6134
imp 6135 89
all 6136
imp 6137 89
* 6134 5
= 6027 6139
imp 6140 89
all 6141
imp 6142 89
imp 6138 6143
= 6056 17
imp 6145 89
all 6146
imp 6147 89
= 6056 69
imp 6149 89
all 6150
imp 6151 89
imp 6148 6152
all 6153
spec 351 5762 1071
spec 6154 5765 6155
spec 6144 6042 6156
= 7 591
imp 6158 89
all 6159
imp 6160 89
* 6 598
s 6162
* 6163 1
= 6164 6134
imp 6165 89
all 6166
imp 6167 89
imp 6161 6168
spec 6169 5 1071
mp 590 6170 1071
mp 6130 6157 6171
mp 6026 6126 6172
intro 6173
intro 6174
gen 6175
gen 6176
mp 5843 6022 6177
intro 6178
mp 5846 5852 6179
intro 6180
mp 5814 1071 6181
intro 6182
gen 6183
mp 5773 5796 6184
intro 6185
dne 6186
intro 6187
intro 6188
intro 6189
gen 6190
gen 6191
gen 6192
gen 6193
mp 631 5760 6194
intro 6195
mp 539 1071 1071
intro 6197
intro 6198
mp 547 1071 6199
intro 6200
dne 6201
mp 539 1071 6202
mp 545 1071 1071
intro 6204
intro 6205
mp 547 1071 6206
intro 6207
dne 6208
+ 591 17
= 6210 5797
imp 6211 89
all 6212
imp 6213 89
= 5011 17
imp 6215 89
all 6216
+ 598 112
+ 4451 127
= 6218 6219
imp 6220 89
all 6221
imp 6222 89
* 8 4411
+ 6224 112
= 6210 6225
spec 6221 8 1071
* 18 4446
+ 6228 127
= 4080 6229
* 5 4411
+ 6231 112
= 1 598
refl 591
law 6234
subst 6233 591 6232 1071 6235
* 17 4446
+ 6237 127
+ 6238 1
= 6239 6229
= 1 112
* 4446 5
= 1 6242
refl 5011
law 6244
subst 6243 5011 17 1071 6245
refl 17
law 6247
subst 6241 17 5011 6246 6248
+ 6238 6242
= 6250 1
* 127 255
* 1 6252
* 1 255
* 5 6252
+ 256 112
+ 6255 6256
+ 5 6257
+ 6254 6258
+ 6253 6259
+ 1 6260
= 1 6229
= 6229 1
+ 6255 256
+ 5 6264
+ 6254 6265
+ 6253 6266
+ 1 6267
+ 6268 112
* 255 591
* 5 6270
* 17 6270
* 17 591
+ 6272 6273
+ 17 6274
+ 2268 6275
+ 6271 6276
+ 5 6277
+ 6278 127
= 6279 1
+ 6267 112
+ 1 6281
+ 6277 127
+ 5 6283
= 6284 8
= 6283 1
+ 6266 112
+ 6253 6287
+ 6276 127
+ 6271 6289
+ 6271 1
= 6290 6291
= 6289 1
+ 6265 112
+ 6254 6294
+ 6275 127
+ 2268 6296
+ 2268 1
= 6297 6298
= 6296 1
+ 6264 112
+ 5 6301
+ 6274 127
+ 17 6303
= 6304 25
+ 6274 1
+ 6273 1
+ 6272 6307
= 6306 6308
* 591 598
* 112 6310
+ 6311 5
+ 6312 1
+ 6311 8
= 6313 6314
all 6315
spec 23 6255 1071
spec 6316 256 6317
spec 6309 112 6318
refl 6302
law 6320
subst 6305 6301 6257 6319 6321
+ 6275 1
+ 17 6306
= 6323 6324
+ 112 8
= 159 6326
all 6327
spec 23 5 1071
spec 6328 6264 6329
spec 6325 112 6330
subst 6300 6302 6258 6322 6331
refl 6295
law 6333
subst 6299 6294 6258 6332 6334
+ 6276 1
+ 2268 6323
= 6336 6337
* 17 598
+ 6339 5
+ 6340 1
+ 6339 8
= 6341 6342
all 6343
spec 23 6254 1071
spec 6344 6265 6345
spec 6338 112 6346
subst 6293 6295 6259 6335 6347
refl 6288
law 6349
subst 6292 6287 6259 6348 6350
+ 6277 1
+ 6271 6336
= 6352 6353
* 17 6310
+ 6355 5
+ 6356 1
+ 6355 8
= 6357 6358
all 6359
spec 23 6253 1071
spec 6360 6266 6361
spec 6354 112 6362
subst 6286 6288 6260 6351 6363
refl 6282
law 6365
subst 6285 6281 6260 6364 6366
+ 6278 1
+ 5 6352
= 6368 6369
spec 23 1 1071
spec 22 6267 6371
spec 6370 112 6372
subst 6280 6282 6261 6367 6373
= 6229 5186
= 6228 1
+ 6252 255
+ 51 6377
* 13 6378
+ 5 17
+ 6270 591
+ 51 6381
* 6380 6382
= 6383 1
+ 6253 6254
+ 1 6385
+ 6386 6265
+ 6271 2268
+ 5 6388
+ 6389 6275
= 6390 1
+ 6385 6265
+ 1 6392
+ 6388 6275
+ 5 6394
= 6395 8
+ 6388 1
+ 6271 6298
= 6397 6398
spec 6360 6254 6361
spec 6399 6265 6400
refl 6393
law 6402
subst 6396 6392 6267 6401 6403
+ 6389 1
+ 5 6397
= 6405 6406
spec 22 6385 6371
spec 6407 6265 6408
subst 6391 6393 6268 6404 6409
* 1 6378
* 5 6378
+ 6411 6412
* 5 6382
* 17 6382
+ 6414 6415
= 6416 1
+ 6386 6412
+ 6389 6415
= 6419 6405
= 6415 1
* 5 51
* 5 6377
+ 6422 6423
* 17 51
* 17 6381
+ 6425 6426
= 6427 1
+ 5 6423
+ 17 6426
= 6430 25
+ 6270 1
* 17 6432
+ 6272 70
= 6433 6434
* 112 8
+ 148 340
= 6436 6437
all 6438
spec 74 5 1071
spec 6439 6252 6440
spec 6435 255 6441
refl 6429
law 6443
subst 6431 6423 6264 6442 6444
+ 1 6426
= 6427 6446
spec 53 5 1071
refl 6424
law 6449
subst 6447 6422 5 6448 6450
subst 6428 6429 6265 6445 6451
* 17 298
+ 6425 70
= 6453 6454
spec 6439 51 6440
spec 6455 6377 6456
subst 6421 6424 6265 6452 6457
refl 6418
law 6459
subst 6420 6412 6265 6458 6460
+ 1 6415
= 6416 6462
= 6414 1
* 1 6377
+ 52 6465
* 5 6381
+ 6422 6467
= 6468 1
+ 1 6465
+ 5 6467
= 6471 8
* 5 6432
+ 6271 59
= 6473 6474
spec 74 1 1071
spec 73 6252 6476
spec 6475 255 6477
refl 6470
law 6479
subst 6472 6465 6385 6478 6480
+ 1 6467
= 6468 6482
spec 53 1 1071
refl 6466
law 6485
subst 6483 52 1 6484 6486
subst 6469 6470 6386 6481 6487
* 5 298
+ 6422 59
= 6489 6490
spec 73 51 6476
spec 6491 6377 6492
subst 6464 6466 6386 6488 6493
refl 6413
law 6495
subst 6463 6411 6386 6494 6496
subst 6417 6418 6387 6461 6497
* 6380 1
+ 59 70
= 6499 6500
spec 80 1 1071
spec 79 5 6502
spec 6501 6378 6503
subst 6384 6413 6387 6498 6504
subst 6384 6387 6268 6410 6505
* 13 4411
* 6380 4446
= 6508 6499
= 4446 1
+ 6377 51
+ 6381 51
= 6512 1
+ 51 255
+ 6252 6514
+ 6270 298
+ 51 6432
= 6516 6517
+ 6310 8
+ 6310 1
+ 5 6520
= 6519 6521
all 6522
spec 34 6252 1071
spec 6523 51 6524
spec 6518 255 6525
+ 255 51
+ 6252 6527
+ 591 51
+ 6270 6529
= 6530 6432
+ 1 591
= 1271 6532
spec 15 255 1071
spec 6533 51 6534
refl 6528
law 6536
subst 6531 6527 6514 6535 6537
+ 6381 1
+ 6270 1271
= 6539 6540
+ 6310 5
+ 6542 1
= 6543 6519
all 6544
spec 23 6252 1071
spec 6545 255 6546
spec 6541 51 6547
subst 6513 6528 6515 6538 6548
subst 6513 6515 6378 6526 6549
s 6377
= 1 6512
+ 6377 0
s 6553
+ 6381 0
s 6555
= 6556 193
add0 6377
law 6558
refl 6554
law 6560
subst 6557 6553 6377 6559 6561
addS 6377 0
law 6563
subst 6513 6554 6551 6562 6564
refl 6511
law 6566
subst 6552 6511 6551 6565 6567
= 4446 193
= 4445 1
+ 51 127
* 6571 255
* 6514 591
= 6573 1
+ 255 6252
spec 6533 6252 6534
+ 5894 6252
* 51 591
+ 6578 6270
+ 1 6270
= 6579 6580
spec 56 255 1071
refl 6577
law 6583
subst 6581 5894 255 6582 6584
* 6514 1
+ 55 1173
= 6586 6587
+ 51 5
* 6589 1
+ 55 59
= 6590 6591
all 6592
spec 80 51 1071
spec 6593 127 6594
spec 6588 255 6595
subst 6574 6577 6575 6585 6596
subst 6574 6575 6377 6576 6597
= 4445 2136
= 637 1
+ 127 51
= 1122 5190
spec 15 127 1071
spec 6602 51 6603
= 1 6527
= 6527 1
+ 127 0
s 6607
+ 255 0
s 6609
= 6610 193
add0 127
law 6612
refl 6608
law 6614
subst 6611 6607 127 6613 6615
addS 127 0
law 6617
subst 6606 6608 292 6616 6618
refl 6601
law 6620
subst 6605 6601 292 6619 6621
subst 6600 6601 6571 6604 6622
refl 4410
law 6624
subst 6599 292 6571 6623 6625
subst 6570 6572 6377 6598 6626
refl 4411
law 6628
subst 6569 4410 6377 6627 6629
subst 6510 6551 6511 6568 6630
subst 6510 6511 6378 6550 6631
refl 6507
law 6633
subst 6509 4411 6378 6632 6634
= 6228 4451
spec 5742 1 5743
refl 6224
law 6638
subst 6636 8 13 6637 6639
subst 6376 6507 6379 6635 6640
subst 6376 6379 6268 6506 6641
refl 6225
law 6643
subst 6375 6224 6268 6642 6644
subst 6263 6269 6261 6374 6645
subst 6262 6225 6261 6646 6644
+ 6258 6386
+ 6273 127
+ 6272 6649
+ 17 6650
+ 6651 6389
= 6652 1
+ 6254 6257
+ 6253 6654
+ 1 6655
+ 5 6656
+ 2268 6650
+ 6271 6658
+ 5 6659
+ 17 6660
= 6661 1
+ 5 6655
+ 1 6663
+ 17 6659
+ 5 6665
= 6666 8
= 6665 1
+ 5 6654
+ 6253 6669
+ 17 6658
+ 6271 6671
= 6672 6291
+ 17 6298
+ 2268 25
= 6674 6675
+ 5 113
= 6326 6677
all 6678
spec 34 5 1071
spec 6679 6254 6680
spec 6676 6257 6681
refl 6670
law 6683
subst 6673 6669 6259 6682 6684
+ 17 6291
+ 6271 25
= 6686 6687
spec 6679 6253 6680
spec 6688 6654 6689
subst 6668 6670 6260 6685 6690
refl 6664
law 6692
subst 6667 6663 6260 6691 6693
spec 6679 1 6680
spec 32 6655 6695
subst 6662 6664 6261 6694 6696
+ 6257 6386
+ 5 6698
+ 6650 6389
+ 17 6700
= 6701 25
= 6700 1
+ 6254 6256
+ 6253 6704
+ 1 6705
+ 6255 6706
+ 2268 6649
+ 6271 6708
+ 5 6709
+ 6272 6710
= 6711 1
+ 6255 6705
+ 1 6713
+ 6272 6709
+ 5 6715
= 6716 8
= 6715 1
+ 6255 6704
+ 6253 6719
+ 6272 6708
+ 6271 6721
= 6722 6291
+ 6272 6298
+ 6272 1
+ 2268 6725
= 6724 6726
+ 6311 1
+ 5 6728
= 6314 6729
all 6730
spec 34 6255 1071
spec 6731 6254 6732
spec 6727 6256 6733
refl 6720
law 6735
subst 6723 6719 6654 6734 6736
+ 6272 6291
+ 6271 6725
= 6738 6739
spec 6731 6253 6732
spec 6740 6704 6741
subst 6718 6720 6655 6737 6742
refl 6714
law 6744
subst 6717 6713 6655 6743 6745
+ 6272 8
+ 5 6725
= 6747 6748
spec 6731 1 6732
spec 6749 6705 6750
subst 6712 6714 6656 6746 6751
+ 6256 6386
+ 6255 6753
+ 6649 6389
+ 6272 6755
= 6756 6725
= 6755 1
+ 6254 112
+ 6253 6759
+ 1 6760
+ 256 6761
+ 2268 127
+ 6271 6763
+ 5 6764
+ 6273 6765
= 6766 1
+ 256 6760
+ 1 6768
+ 6273 6764
+ 5 6770
= 6771 8
= 6770 1
+ 256 6759
+ 6253 6774
+ 6273 6763
+ 6271 6776
= 6777 6291
+ 6273 6298
+ 2268 6307
= 6779 6780
* 112 598
+ 6782 8
+ 6782 1
+ 5 6784
= 6783 6785
all 6786
spec 34 256 1071
spec 6787 6254 6788
spec 6781 112 6789
refl 6775
law 6791
subst 6778 6774 6704 6790 6792
+ 6273 6291
+ 6271 6307
= 6794 6795
spec 6787 6253 6788
spec 6796 6759 6797
subst 6773 6775 6705 6793 6798
refl 6769
law 6800
subst 6772 6768 6705 6799 6801
+ 6273 8
+ 5 6307
= 6803 6804
spec 6787 1 6788
spec 6805 6760 6806
subst 6767 6769 6706 6802 6807
+ 112 6386
+ 256 6809
+ 127 6389
+ 6273 6811
= 6812 6307
= 6811 1
+ 112 6385
+ 1 6815
+ 127 6388
+ 5 6817
= 6818 8
= 6817 1
+ 112 6254
+ 6253 6821
+ 127 2268
+ 6271 6823
= 6824 6291
= 128 5186
spec 15 112 1071
spec 6826 6254 6827
refl 6822
law 6829
subst 6825 6821 6759 6828 6830
+ 127 6291
+ 6271 128
= 6832 6833
+ 255 8
+ 5 1122
= 6835 6836
all 6837
spec 34 112 1071
spec 6838 6253 6839
spec 6834 6254 6840
subst 6820 6822 6760 6831 6841
refl 6816
law 6843
subst 6819 6815 6760 6842 6844
+ 127 8
+ 5 128
= 6846 6847
spec 6838 1 6839
spec 6848 6385 6849
subst 6814 6816 6761 6845 6850
refl 6810
law 6852
subst 6813 6809 6761 6851 6853
+ 6649 1
+ 6273 128
= 6855 6856
+ 6782 5
+ 6858 1
= 6859 6783
all 6860
spec 23 256 1071
spec 6861 112 6862
spec 6857 6386 6863
subst 6758 6810 6762 6854 6864
subst 6758 6762 6706 6808 6865
refl 6754
law 6867
subst 6757 6753 6706 6866 6868
+ 6650 1
+ 6272 6855
= 6870 6871
spec 6316 6256 6317
spec 6872 6386 6873
subst 6703 6754 6707 6869 6874
subst 6703 6707 6656 6752 6875
refl 6699
law 6877
subst 6702 6698 6656 6876 6878
+ 6651 1
+ 17 6870
= 6880 6881
spec 6328 6257 6329
spec 6882 6386 6883
subst 6653 6699 6657 6879 6884
subst 6653 6657 6261 6697 6885
+ 6258 5011
+ 6651 6242
= 6888 6880
= 6242 1
* 6378 1
* 6382 5
= 6892 1
* 6377 1
+ 55 6894
* 6381 5
+ 221 6896
= 6897 1
+ 1 6894
+ 5 6896
= 6900 8
= 6896 1
* 6252 1
+ 6903 1173
* 6270 5
+ 6905 1723
= 6906 1
+ 6253 1173
+ 6271 1723
= 6909 6291
= 1317 2136
spec 66 255 1071
spec 6911 1 6912
refl 6908
law 6914
subst 6910 1173 6254 6913 6915
+ 1 1723
= 6906 6917
= 6905 1
* 127 6254
* 255 2268
= 6921 1
* 1 127
* 6923 255
* 256 1
* 5 1173
= 6925 6926
spec 85 127 2285
spec 6927 255 6928
* 976 255
* 1715 591
= 6931 2136
= 1173 6254
spec 66 127 1071
spec 6933 1 6934
refl 6930
law 6936
subst 6932 976 6923 6935 6937
= 1 6931
* 1715 1
* 255 59
= 6940 6941
* 1723 1
* 591 59
= 6943 6944
all 6945
spec 86 127 1071
spec 6946 1 6947
spec 6942 255 6948
subst 6939 6930 6920 6949 6937
subst 6922 6930 6924 6938 6950
subst 6922 6924 6253 6929 6951
* 127 1173
* 255 1723
= 6954 1173
refl 6953
law 6956
subst 6955 1173 6254 6913 6957
* 6270 1
* 255 1317
= 6959 6960
spec 6946 255 6947
spec 6961 1 6962
subst 6919 6953 6920 6958 6963
subst 6919 6920 6253 6952 6964
refl 6904
law 6966
subst 6918 6903 6253 6965 6967
subst 6907 6908 6385 6916 6968
* 6381 1
+ 6959 1317
= 6970 6971
* 6542 1
* 6310 1
+ 6974 59
= 6973 6975
all 6976
spec 80 6252 1071
spec 6977 255 6978
spec 6972 1 6979
subst 6902 6904 6385 6969 6980
refl 6899
law 6982
subst 6901 6894 6385 6981 6983
+ 1 6896
= 6897 6985
refl 6895
law 6987
subst 6986 55 1 1498 6988
subst 6898 6899 6386 6984 6989
* 6382 1
+ 55 6970
= 6991 6992
spec 6593 6377 6594
spec 6993 1 6994
subst 6893 6895 6386 6990 6995
= 6242 64
subst 6997 4411 6378 6632 6245
subst 6890 6891 6386 6996 6998
refl 6887
law 7000
subst 6889 5011 6386 6999 7001
+ 1 6242
= 6250 7003
= 6238 1
= 6238 5186
= 6237 1
= 6237 70
refl 6231
law 7009
subst 7008 4411 6378 6632 7010
subst 7007 6412 6265 6458 7011
refl 6232
law 7013
subst 7006 6231 6265 7012 7014
subst 7005 6294 6258 6332 7015
+ 6232 5011
refl 7017
law 7018
subst 7004 6232 6258 7016 7019
subst 6251 6887 6648 7002 7020
subst 6251 6648 6261 6886 7021
subst 6251 6261 6225 6647 7022
subst 6240 5011 17 6249 7023
subst 6230 6232 591 6236 7024
mp 6226 6227 7025
intro 7026
mp 6223 1071 7027
intro 7028
gen 7029
mp 6217 1071 7030
intro 7031
dne 7032
mp 6214 1071 7033
intro 7034
gen 7035
mp 544 6209 7036
intro 7037
dne 7038
mp 558 6203 7039
intro 7040
intro 7041
intro 7042
gen 7043
gen 7044
gen 7045
gen 7046
gen 7047
mp 568 6196 7048
intro 7049
* 127 112
+ 7051 17
* 740 7052
+ 112 7053
= 7054 1
* 5 112
* 1 7056
* 17 112
* 1 7058
* 112 112
* 17 7060
* 1 7061
+ 17 7058
+ 5 7063
+ 7062 7064
+ 7059 7065
+ 7057 7066
+ 64 7067
* 5 7052
+ 7069 112
* 7070 292
+ 7071 17
= 1 7072
= 7072 1
+ 7062 7063
+ 7059 7075
+ 7057 7076
+ 64 7077
+ 7078 5
* 5 2648
* 112 127
* 5 7081
* 127 127
* 112 7083
* 5 7084
+ 112 7081
+ 7085 7086
+ 7082 7087
+ 7080 7088
+ 2259 7089
+ 7090 17
= 7091 1
+ 7077 5
+ 64 7093
+ 7089 17
+ 2259 7095
+ 2259 1
= 7096 7097
= 7095 1
+ 7076 5
+ 7057 7100
+ 7088 17
+ 7080 7102
+ 7080 1
= 7103 7104
= 7102 1
+ 7075 5
+ 7059 7107
+ 7087 17
+ 7082 7109
+ 7082 1
= 7110 7111
= 7109 1
+ 7063 5
+ 7062 7114
+ 7086 17
+ 7085 7116
+ 7085 1
= 7117 7118
= 7116 1
+ 5 7058
+ 17 7121
+ 112 25
+ 17 113
= 7123 7124
all 6848
spec 34 17 1071
spec 7126 5 7127
spec 7125 7058 7128
+ 7058 5
+ 17 7130
+ 7081 17
+ 112 7132
= 7133 113
+ 7081 1
+ 1 7081
= 7135 7136
spec 15 7058 1071
spec 7137 5 7138
refl 7131
law 7140
subst 7134 7130 7121 7139 7141
+ 7086 1
+ 112 7135
= 7143 7144
+ 3881 1
= 7146 6846
all 7147
spec 23 17 1071
spec 7148 7058 7149
spec 7145 5 7150
subst 7120 7131 7122 7142 7151
subst 7120 7122 7064 7129 7152
refl 7115
law 7154
subst 7119 7114 7064 7153 7155
+ 7087 1
+ 7085 7143
= 7157 7158
* 255 255
* 127 7160
* 17 7161
+ 7162 5
+ 7163 1
+ 7162 8
= 7164 7165
all 7166
spec 23 7062 1071
spec 7167 7063 7168
spec 7159 5 7169
subst 7113 7115 7065 7156 7170
refl 7108
law 7172
subst 7112 7107 7065 7171 7173
+ 7088 1
+ 7082 7157
= 7175 7176
* 17 6252
+ 7178 5
+ 7179 1
+ 7178 8
= 7180 7181
all 7182
spec 23 7059 1071
spec 7183 7075 7184
spec 7177 5 7185
subst 7106 7108 7066 7174 7186
refl 7101
law 7188
subst 7105 7100 7066 7187 7189
+ 7089 1
+ 7080 7175
= 7191 7192
* 17 871
+ 7194 5
+ 7195 1
+ 7194 8
= 7196 7197
all 7198
spec 23 7057 1071
spec 7199 7076 7200
spec 7193 5 7201
subst 7099 7101 7067 7190 7202
refl 7094
law 7204
subst 7098 7093 7067 7203 7205
+ 7090 1
+ 2259 7191
= 7207 7208
+ 7130 1
+ 7058 8
= 7210 7211
all 7212
spec 23 64 1071
spec 7213 7077 7214
spec 7209 5 7215
subst 7092 7094 7068 7206 7216
= 7072 42
= 7071 1
+ 7059 17
+ 64 7220
+ 51 112
* 7221 7222
+ 7082 112
+ 2259 7224
* 7225 6571
= 7226 1
+ 64 7057
+ 7228 7076
+ 2259 7080
+ 7230 1
+ 2259 7104
= 7231 7232
spec 7213 7057 7214
spec 7233 7076 7234
* 64 7222
* 7220 7222
+ 7236 7237
* 2259 6571
* 7224 6571
+ 7239 7240
= 7241 1
+ 7228 7237
+ 7230 7240
= 7244 7231
= 7240 1
+ 7059 7062
+ 7247 7063
+ 7082 7085
+ 7249 1
+ 7082 7118
= 7250 7251
spec 7183 7062 7184
spec 7252 7063 7253
* 7059 7222
* 17 7222
+ 7255 7256
* 7082 6571
* 112 6571
+ 7258 7259
= 7260 1
+ 7247 7256
+ 7249 7259
= 7263 7250
= 7259 1
+ 6425 7058
* 112 51
+ 7267 7081
= 7268 7136
spec 53 17 1071
refl 7266
law 7271
subst 7269 6425 17 7270 7272
* 112 298
+ 7267 340
= 7274 7275
* 127 8
+ 1676 976
= 7277 7278
all 7279
spec 74 17 1071
spec 7280 51 7281
spec 7276 112 7282
subst 7265 7266 7063 7273 7283
refl 7262
law 7285
subst 7264 7256 7063 7284 7286
+ 1 7259
= 7260 7288
= 7258 1
* 7059 51
* 7059 112
+ 7291 7292
* 7082 51
* 7082 127
+ 7294 7295
= 7296 1
+ 7059 7292
+ 7082 7295
= 7299 7111
= 7295 1
* 7058 112
* 1 7302
* 7081 127
* 5 7304
= 7305 59
* 7081 1
* 112 976
= 7307 7308
* 1676 1
* 127 59
= 7310 7311
all 7312
spec 86 17 1071
spec 7313 112 7314
spec 7309 112 7315
refl 7303
law 7317
subst 7306 7302 7061 7316 7318
* 7082 1
* 5 7307
= 7320 7321
spec 85 7058 2285
spec 7322 112 7323
subst 7301 7303 7062 7319 7324
refl 7298
law 7326
subst 7300 7292 7062 7325 7327
+ 1 7295
= 7296 7329
spec 53 7059 1071
refl 7293
law 7332
subst 7330 7291 7059 7331 7333
subst 7297 7298 7247 7328 7334
* 7082 298
+ 7294 7320
= 7336 7337
* 7178 8
* 7178 5
* 7178 1
+ 7340 7341
= 7339 7342
all 7343
spec 74 7059 1071
spec 7344 51 7345
spec 7338 112 7346
subst 7290 7293 7247 7335 7347
refl 7257
law 7349
subst 7289 7255 7247 7348 7350
subst 7261 7262 7248 7287 7351
* 7224 1
+ 7320 340
= 7353 7354
* 7179 1
+ 7341 59
= 7356 7357
all 7358
spec 80 7059 1071
spec 7359 17 7360
spec 7355 7222 7361
subst 7246 7257 7248 7352 7362
subst 7246 7248 7076 7254 7363
refl 7243
law 7365
subst 7245 7237 7076 7364 7366
+ 1 7240
= 7241 7368
= 7239 1
* 64 51
* 64 112
+ 7371 7372
* 2259 51
* 2259 127
+ 7374 7375
= 7376 1
+ 64 7372
+ 2259 7375
= 7379 7097
* 2259 1
* 5 70
= 7381 7382
spec 85 5 2285
spec 7383 112 7384
refl 7378
law 7386
subst 7380 7372 7057 7385 7387
+ 1 7375
= 7376 7389
spec 53 64 1071
refl 7373
law 7392
subst 7390 7371 64 7391 7393
subst 7377 7378 7228 7388 7394
* 2259 298
+ 7374 7381
= 7396 7397
* 7058 8
* 7058 5
* 7058 1
+ 7400 7401
= 7399 7402
all 7403
spec 74 64 1071
spec 7404 51 7405
spec 7398 112 7406
subst 7370 7373 7228 7395 7407
refl 7238
law 7409
subst 7369 7236 7228 7408 7410
subst 7242 7243 7229 7367 7411
* 7225 1
+ 7381 7353
= 7413 7414
* 7130 1
+ 7401 59
= 7416 7417
all 7418
spec 80 64 1071
spec 7419 7220 7420
spec 7415 7222 7421
subst 7227 7238 7229 7412 7422
subst 7227 7229 7078 7235 7423
* 7221 382
* 7225 292
= 7426 7413
= 292 1
+ 112 51
spec 6826 51 6827
= 1 6601
= 6601 1
+ 112 0
s 7433
= 6608 193
add0 112
law 7436
refl 7434
law 7438
subst 7435 7433 112 7437 7439
addS 112 0
law 7441
subst 7432 7434 382 7440 7442
refl 7429
law 7444
subst 7431 7429 382 7443 7445
subst 7428 7429 7222 7430 7446
refl 7425
law 7448
subst 7427 382 7222 7447 7449
* 1 292
= 7071 7451
= 7070 1
+ 64 7059
+ 7454 17
+ 2259 7082
+ 7456 1
+ 2259 7111
= 7457 7458
spec 7213 7059 7214
spec 7459 17 7460
= 7070 4080
= 7069 1
* 1 7121
* 5 25
+ 2259 59
= 7465 7466
spec 73 5 6476
spec 7467 7058 7468
= 7069 59
= 7052 1
= 7052 42
= 976 6923
spec 66 112 1071
spec 7473 17 7474
refl 524
law 7476
subst 7472 432 7058 7475 7477
subst 7471 7130 7121 7139 7478
refl 527
law 7480
subst 7470 524 7121 7479 7481
subst 7463 7464 7454 7469 7482
refl 528
law 7484
subst 7462 527 7454 7483 7485
subst 7453 7455 7221 7461 7486
refl 529
law 7488
subst 7452 528 7221 7487 7489
subst 7219 7425 7223 7450 7490
subst 7219 7223 7078 7424 7491
refl 530
law 7493
subst 7218 529 7078 7492 7494
subst 7074 7079 7068 7217 7495
subst 7073 530 7068 7496 7494
+ 7062 7121
+ 7059 7498
+ 7057 7499
+ 64 7500
+ 17 7501
+ 17 7081
+ 7085 7503
+ 7082 7504
+ 7080 7505
+ 2259 7506
+ 112 7507
= 7508 1
+ 17 7500
+ 64 7510
+ 112 7506
+ 2259 7512
= 7513 7097
= 7512 1
+ 17 7499
+ 7057 7516
+ 112 7505
+ 7080 7518
= 7519 7104
= 7518 1
+ 17 7498
+ 7059 7522
+ 112 7504
+ 7082 7524
= 7525 7111
= 7524 1
+ 7062 7122
+ 112 7503
+ 7085 7529
= 7530 7118
refl 7528
law 7532
subst 7531 7122 7064 7129 7533
+ 112 7118
+ 7085 113
= 7535 7536
spec 7126 7062 7127
spec 7537 7121 7538
subst 7527 7528 7065 7534 7539
refl 7523
law 7541
subst 7526 7522 7065 7540 7542
+ 112 7111
+ 7082 113
= 7544 7545
spec 7126 7059 7127
spec 7546 7498 7547
subst 7521 7523 7066 7543 7548
refl 7517
law 7550
subst 7520 7516 7066 7549 7551
+ 112 7104
+ 7080 113
= 7553 7554
spec 7126 7057 7127
spec 7555 7499 7556
subst 7515 7517 7067 7552 7557
refl 7511
law 7559
subst 7514 7510 7067 7558 7560
+ 112 7097
+ 2259 113
= 7562 7563
spec 7126 64 7127
spec 7564 7500 7565
subst 7509 7511 7068 7561 7566
= 7054 113
= 7053 1
* 1 112
+ 1 7570
+ 51 7571
* 7572 7121
* 5 127
+ 5 7574
+ 51 7575
* 7576 7503
= 7577 1
+ 7057 7247
+ 64 7579
+ 7121 7580
+ 7080 7249
+ 2259 7582
+ 7503 7583
= 7584 1
+ 7062 7058
+ 7059 7586
+ 7057 7587
+ 64 7588
+ 5 7589
+ 7085 7081
+ 7082 7591
+ 7080 7592
+ 2259 7593
+ 17 7594
= 7595 1
+ 5 7588
+ 64 7597
+ 17 7593
+ 2259 7599
= 7600 7097
= 7599 1
+ 5 7587
+ 7057 7603
+ 17 7592
+ 7080 7605
= 7606 7104
= 7605 1
+ 5 7586
+ 7059 7609
+ 17 7591
+ 7082 7611
= 7612 7111
+ 17 7118
+ 7085 25
= 7614 7615
spec 6679 7062 6680
spec 7616 7058 7617
refl 7610
law 7619
subst 7613 7609 7498 7618 7620
+ 17 7111
+ 7082 25
= 7622 7623
spec 6679 7059 6680
spec 7624 7586 7625
subst 7608 7610 7499 7621 7626
refl 7604
law 7628
subst 7607 7603 7499 7627 7629
+ 17 7104
+ 7080 25
= 7631 7632
spec 6679 7057 6680
spec 7633 7587 7634
subst 7602 7604 7500 7630 7635
refl 7598
law 7637
subst 7601 7597 7500 7636 7638
+ 17 7097
+ 2259 25
= 7640 7641
spec 6679 64 6680
spec 7642 7588 7643
subst 7596 7598 7501 7639 7644
+ 7058 7580
+ 5 7646
+ 7081 7583
+ 17 7648
= 7649 25
= 7648 1
+ 7058 7579
+ 64 7652
+ 7081 7582
+ 2259 7654
= 7655 7097
= 7654 1
+ 7058 7247
+ 7057 7658
+ 7081 7249
+ 7080 7660
= 7661 7104
= 7660 1
+ 7058 7062
+ 7059 7664
+ 7081 7085
+ 7082 7666
= 7667 7111
spec 7137 7062 7138
refl 7665
law 7670
subst 7668 7664 7586 7669 7671
+ 7081 7111
+ 7082 7135
= 7673 7674
+ 6252 8
+ 6252 1
+ 5 7677
= 7676 7678
all 7679
spec 34 7058 1071
spec 7680 7059 7681
spec 7675 7062 7682
subst 7663 7665 7587 7672 7683
refl 7659
law 7685
subst 7662 7658 7587 7684 7686
+ 7081 7104
+ 7080 7135
= 7688 7689
spec 7680 7057 7681
spec 7690 7247 7691
subst 7657 7659 7588 7687 7692
refl 7653
law 7694
subst 7656 7652 7588 7693 7695
+ 7081 7097
+ 2259 7135
= 7697 7698
spec 7680 64 7681
spec 7699 7579 7700
subst 7651 7653 7589 7696 7701
refl 7647
law 7703
subst 7650 7646 7589 7702 7704
+ 7503 1
+ 17 7135
= 7706 7707
spec 6328 7058 6329
spec 7708 7580 7709
subst 7585 7647 7590 7705 7710
subst 7585 7590 7501 7645 7711
* 51 7121
* 7571 7121
+ 7713 7714
* 51 7503
* 7575 7503
+ 7716 7717
= 7718 1
+ 7121 7714
+ 7503 7717
= 7721 7706
= 7717 1
+ 7057 7062
+ 7454 7724
+ 7080 7085
+ 7456 7726
= 7727 1
+ 7059 7724
+ 64 7729
+ 7082 7726
+ 2259 7731
= 7732 7097
+ 7082 7104
+ 7080 7111
= 7734 7735
+ 7178 1
+ 5 7737
= 7181 7738
all 7739
spec 34 7059 1071
spec 7740 7057 7741
spec 7736 7062 7742
refl 7730
law 7744
subst 7733 7729 7579 7743 7745
spec 7459 7724 7460
subst 7728 7730 7580 7746 7747
* 7570 7121
+ 7464 7749
* 5 7503
* 7574 7503
+ 7751 7752
= 7753 1
+ 7454 7749
+ 7456 7752
= 7756 7457
= 7752 1
* 7570 5
* 7570 7058
+ 7759 7760
* 7574 17
* 7574 7081
+ 7762 7763
= 7764 1
+ 7057 7760
+ 7080 7763
= 7767 7104
= 7763 1
* 112 7058
* 1 7770
* 127 7081
* 5 7772
= 7773 59
= 7772 1
* 432 112
* 7051 127
= 7777 6923
refl 7776
law 7779
subst 7778 432 7058 7475 7780
= 1 7777
* 7051 1
* 127 340
= 7783 7784
all 6942
spec 86 112 1071
spec 7786 17 7787
spec 7785 112 7788
subst 7782 7776 7770 7789 7780
subst 7775 7776 7302 7781 7790
subst 7775 7302 7061 7316 7791
refl 7771
law 7793
subst 7774 7770 7061 7792 7794
* 7574 1
* 5 976
= 7796 7797
spec 85 112 2285
spec 7798 7058 7799
subst 7769 7771 7062 7795 7800
refl 7766
law 7802
subst 7768 7760 7062 7801 7803
+ 1 7763
= 7764 7805
= 7762 1
* 1 148
* 5 146
= 7809 59
spec 7473 5 7474
refl 7808
law 7812
subst 7810 148 7056 7811 7813
spec 7798 5 7799
subst 7807 7808 7057 7814 7815
refl 7761
law 7817
subst 7806 7759 7057 7816 7818
subst 7765 7766 7724 7804 7819
* 7574 25
+ 7762 7796
= 7821 7822
* 17 255
* 7824 8
* 7824 5
* 7824 1
+ 7826 7827
= 7825 7828
all 7829
spec 74 7570 1071
spec 7830 5 7831
spec 7823 7058 7832
subst 7758 7761 7724 7820 7833
refl 7755
law 7835
subst 7757 7749 7724 7834 7836
+ 1 7752
= 7753 7838
refl 7750
law 7840
subst 7839 7464 7454 7469 7841
subst 7754 7755 7725 7837 7842
* 7575 1
+ 59 7796
= 7844 7845
spec 79 7570 6502
spec 7846 7121 7847
subst 7723 7750 7725 7843 7848
subst 7723 7725 7580 7748 7849
refl 7720
law 7851
subst 7722 7714 7580 7850 7852
+ 1 7717
= 7718 7854
= 7716 1
* 51 7058
+ 221 7857
* 51 7081
+ 1620 7859
= 7860 1
+ 5 7857
+ 17 7859
= 7863 25
spec 56 7058 1071
refl 7862
law 7866
subst 7864 7857 7058 7865 7867
+ 1 7859
= 7860 7869
spec 56 5 1071
refl 7858
law 7872
subst 7870 221 5 7871 7873
subst 7861 7862 7121 7868 7874
* 51 25
+ 1620 55
= 7876 7877
* 51 8
+ 221 55
= 7879 7880
all 7881
spec 74 51 1071
spec 7882 5 7883
spec 7878 7058 7884
subst 7856 7858 7121 7875 7885
refl 7715
law 7887
subst 7855 7713 7121 7886 7888
subst 7719 7720 7581 7853 7889
* 7576 1
+ 55 7844
= 7891 7892
spec 6593 7571 6594
spec 7893 7121 7894
subst 7578 7715 7581 7890 7895
subst 7578 7581 7501 7712 7896
* 7572 524
* 7576 7052
= 7899 7891
refl 7898
law 7901
subst 7900 524 7121 7479 7902
* 1 7052
= 7053 7904
= 740 1
+ 7571 51
+ 7575 51
= 7908 1
+ 51 7570
+ 1 7910
+ 5 298
+ 51 8
= 7912 7913
spec 34 1 1071
spec 33 51 7915
spec 7914 7570 7916
+ 7570 51
+ 1 7918
+ 7574 51
+ 5 7920
= 7921 8
+ 7574 1
+ 1 7574
= 7923 7924
spec 15 7570 1071
spec 7925 51 7926
refl 7919
law 7928
subst 7922 7918 7910 7927 7929
+ 7575 1
+ 5 7923
= 7931 7932
spec 22 7570 6371
spec 7933 51 7934
subst 7909 7919 7911 7930 7935
subst 7909 7911 7572 7917 7936
s 7571
= 1 7908
+ 7571 0
s 7940
+ 7575 0
s 7942
= 7943 193
add0 7571
law 7945
refl 7941
law 7947
subst 7944 7940 7571 7946 7948
addS 7571 0
law 7950
subst 7909 7941 7938 7949 7951
refl 7907
law 7953
subst 7939 7907 7938 7952 7954
= 740 193
= 642 1
* 7222 1
* 6571 5
= 7959 1
+ 55 340
+ 221 1676
= 7962 1
+ 1 340
+ 5 1676
= 7965 8
spec 7473 1 7474
refl 7964
law 7968
subst 7966 340 7570 7967 7969
+ 1 1676
= 7962 7971
refl 7961
law 7973
subst 7972 55 1 1498 7974
subst 7963 7964 7571 7970 7975
* 6571 1
+ 55 976
= 7977 7978
spec 6593 112 6594
spec 7979 1 7980
subst 7960 7961 7571 7976 7981
= 642 64
refl 387
law 7984
subst 7983 382 7222 7447 7985
subst 7957 7958 7571 7982 7986
refl 523
law 7988
subst 7956 387 7571 7987 7989
subst 7906 7938 7907 7955 7990
subst 7906 7907 7572 7937 7991
refl 525
law 7993
subst 7905 523 7572 7992 7994
subst 7569 7898 7573 7903 7995
subst 7569 7573 7501 7897 7996
refl 526
law 7998
subst 7568 525 7501 7997 7999
subst 7055 7502 7068 7567 8000
subst 7055 7068 530 7497 8001
gen 8002
gen 8003
gen 8004
gen 8005
mp 535 7050 8006
intro 8007
imp 502 5769
all 8009
imp 8010 89
all 8011
imp 8012 89
imp 204 8013
all 8014
spec 8014 1 1071
mp 92 8016 1788
intro 8017
imp 386 5769
all 8019
imp 8020 89
all 8021
imp 8022 89
imp 319 8023
imp 8014 8024
all 8025
imp 1354 513
all 8027
imp 8028 89
all 8029
imp 8030 89
imp 97 8031
ind 8014
* 6 112
s 8034
* 8035 1
* 241 0
s 8037
= 8036 8038
imp 8039 89
all 8040
imp 8041 89
imp 1354 8042
all 8043
spec 8029 0 1071
mp 8044 8045 1382
intro 8046
intro 8047
mp 8032 8033 8048
spec 4970 5 4971
mp 102 8050 4973
mp 319 8051 1071
mp 204 1071 8052
= 7 292
imp 8054 89
all 8055
imp 8056 89
* 4446 17
s 8058
= 5779 8059
imp 8060 89
all 8061
imp 8062 89
imp 8057 8063
all 8064
imp 8065 89
all 8066
imp 8067 89
* 463 5
= 8069 5991
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
= 113 112
imp 8076 89
all 8077
imp 8078 89
* 593 5
= 8080 6002
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 2520 8087
imp 5930 8088
imp 4444 8089
imp 4437 8090
imp 3964 4494
imp 331 8092
all 8093
* 759 5
s 6027
= 8095 8096
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 319 8103
imp 4575 8104
imp 8094 8105
imp 4490 8106
all 8107
= 298 598
imp 8109 89
all 8110
imp 8111 89
= 59 764
imp 8113 89
all 8114
imp 8115 89
imp 447 8116
imp 331 8117
all 8118
* 792 5
* 3643 1
s 8121
= 8120 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 319 8129
imp 458 8130
imp 8119 8131
imp 8112 8132
all 8133
all 8134
spec 479 112 1071
spec 8135 17 8136
spec 8108 17 8137
spec 8091 5 8138
mp 443 8139 1071
mp 454 8140 1071
spec 92 17 1071
mp 8079 8141 8142
mp 814 8143 1071
= 7 637
imp 8145 89
all 8146
imp 8147 89
* 6132 17
s 8149
= 6164 8150
imp 8151 89
all 8152
imp 8153 89
imp 8148 8154
all 8155
imp 8156 89
all 8157
imp 8158 89
= 7 863
imp 8160 89
all 8161
imp 8162 89
* 4719 1
* 4750 17
s 8165
= 8164 8166
imp 8167 89
all 8168
imp 8169 89
imp 8163 8170
all 8171
imp 8172 89
all 8173
imp 8174 89
* 127 8150
+ 8176 17
* 6132 8177
s 8178
= 6164 8179
imp 8180 89
all 8181
imp 8182 89
imp 8148 8183
all 8184
* 17 5991
+ 8186 1
spec 8173 8187 1071
* 792 1
= 8189 5
imp 8190 89
all 8191
imp 8192 89
s 6242
* 5828 8194
* 112 8194
+ 8196 5
* 4446 8197
s 8198
= 1 8179
* 6132 1
s 8201
* 127 8202
+ 8203 1
* 6132 8204
s 8205
* 6134 8202
= 8206 8207
* 4750 1
s 8209
* 5 8210
+ 8211 1
* 4750 8212
s 8213
* 4750 5
s 8215
* 8216 8210
= 8214 8217
all 8218
spec 490 4446 1071
spec 8219 112 8220
spec 8208 5 8221
refl 8199
law 8223
subst 8200 8199 8195 8222 8224
imp 2324 89
* 6134 8150
= 6164 8227
imp 8228 89
all 8229
imp 8230 89
* 4750 255
s 8232
= 8189 8233
imp 8234 89
all 8235
imp 8236 89
* 8233 5
= 8189 8238
imp 8239 89
all 8240
imp 8241 89
imp 8237 8242
= 6084 17
imp 8244 89
all 8245
imp 8246 89
= 6084 69
imp 8248 89
all 8249
imp 8250 89
imp 8247 8251
all 8252
* 193 591
s 8254
spec 351 8255 1071
spec 8253 5828 8256
spec 8243 8194 8257
= 8164 8233
imp 8259 89
all 8260
imp 8261 89
imp 6161 8262
spec 8263 1 1071
spec 210 1 1071
spec 209 127 8265
spec 217 1 1071
spec 216 127 8267
mp 8148 8268 1071
mp 3802 8266 8269
mp 8226 8270 1071
mp 1754 8264 8271
mp 6168 8258 8272
mp 8231 1071 8273
intro 8274
* 4750 112
s 8276
* 8233 8277
= 8164 8278
imp 8279 89
all 8280
imp 8281 89
subst 1769 1 127 1071 1771
* 863 764
s 8284
* 8285 1
= 8286 5
imp 8287 89
all 8288
imp 8289 89
* 8194 5828
= 1 8227
* 6134 1
* 1 6134
= 8293 8294
spec 66 5828 1071
spec 8295 8194 8296
refl 8195
law 8298
subst 8292 8195 8291 8297 8299
* 3613 1
= 8301 8150
imp 8302 89
all 8303
imp 8304 89
= 8286 8277
imp 8306 89
all 8307
imp 8308 89
* 8277 5
= 8286 8310
imp 8311 89
all 8312
imp 8313 89
imp 8309 8314
* 1981 797
s 8316
* 8317 1
= 8318 17
imp 8319 89
all 8320
imp 8321 89
= 8318 69
imp 8323 89
all 8324
imp 8325 89
imp 8322 8326
all 8327
spec 351 3584 1071
spec 8328 8194 8329
spec 8315 5828 8330
* 3584 17
= 8332 8194
spec 8303 17 1071
mp 8333 8334 1071
intro 8335
mp 8305 8331 8336
subst 8290 8291 8195 8300 8337
subst 8282 127 1 8283 8338
mp 8231 1071 8339
intro 8340
mp 8226 8275 8341
intro 8342
dne 8343
subst 8193 8195 8199 8225 8344
intro 8345
gen 8346
mp 8185 8188 8347
intro 8348
mp 8175 1071 8349
intro 8350
gen 8351
mp 8072 1071 8352
intro 8353
dne 8354
mp 8159 1071 8355
intro 8356
gen 8357
mp 8075 8144 8358
intro 8359
dne 8360
mp 8068 1071 8361
intro 8362
gen 8363
mp 8012 8053 8364
intro 8365
dne 8366
intro 8367
intro 8368
gen 8369
mp 8026 8049 8370
mp 8015 8018 8371
intro 8372
intro 8373
gen 8374
gen 8375
mp 522 8008 8376
intro 8377
s 148
* 17 8379
+ 8380 5
* 112 8381
s 8382
= 8383 1
* 17 17
* 5 8385
* 1 8386
+ 1091 2259
+ 8387 8388
+ 51 8389
s 432
* 8391 8379
= 1 8392
= 8392 1
+ 51 2259
+ 51 1091
* 8395 8396
+ 51 7058
+ 51 7056
* 8398 8399
= 8400 1
+ 8387 2259
+ 8396 8402
* 5 7061
+ 8404 7058
+ 8399 8405
= 8406 1
+ 1091 8402
+ 51 8408
+ 7056 8405
+ 51 8410
= 8411 298
+ 8404 1
+ 7056 8413
+ 7056 1
+ 8404 8415
= 8414 8416
+ 2648 8
+ 2648 1
+ 5 8419
= 8418 8420
all 8421
spec 34 1091 1071
spec 8422 8387 8423
spec 8417 2259 8424
refl 8409
law 8426
subst 8412 8408 8389 8425 8427
+ 8399 1
+ 51 8415
= 8429 8430
+ 6589 1
= 8432 7913
all 8433
spec 23 51 1071
spec 8434 1091 8435
spec 8431 8402 8436
subst 8407 8409 8390 8428 8437
* 51 8396
* 2259 8396
+ 8439 8440
* 51 8399
* 7058 8399
+ 8442 8443
= 8444 1
+ 8396 8440
+ 8399 8443
= 8447 8429
= 8443 1
+ 2259 8387
+ 7058 1
+ 1 7058
= 8451 8452
spec 15 2259 1071
spec 8453 8387 8454
* 2259 1091
+ 7374 8456
* 7058 51
* 7058 7056
+ 8458 8459
= 8460 1
+ 2259 8456
+ 7058 8459
= 8463 8451
= 8459 1
* 1 8385
* 5 8466
* 5 7060
* 17 8468
= 8469 1
* 64 8385
spec 7383 8385 7384
* 59 8385
* 69 7060
* 1 7060
= 8474 8475
= 70 1091
spec 66 5 1071
spec 8477 1 8478
refl 8473
law 8480
subst 8476 59 64 8479 8481
= 1 8474
* 148 1
* 112 59
= 8484 8485
all 8486
spec 86 5 1071
spec 8487 1 8488
spec 84 8385 8489
subst 8483 8473 8467 8490 8481
subst 8470 8473 8471 8482 8491
subst 8470 8471 8387 8472 8492
* 17 1091
* 5 8494
* 112 7056
* 17 8496
= 8497 70
= 8496 1
* 1091 17
* 7056 1
* 5 340
= 8501 8502
spec 85 17 2285
spec 8503 17 8504
* 70 17
* 148 112
= 8507 7570
= 340 7570
spec 66 17 1071
spec 8509 1 8510
refl 8506
law 8512
subst 8508 70 1091 8511 8513
= 1 8507
spec 7313 1 7314
spec 8486 17 8516
subst 8515 8506 8494 8517 8513
subst 8499 8506 8500 8514 8518
subst 8499 8500 8466 8505 8519
refl 8495
law 8521
subst 8498 8494 8466 8520 8522
* 17 340
= 7401 8524
spec 8487 17 8488
spec 8525 1091 8526
subst 8465 8495 8467 8523 8527
subst 8465 8467 8387 8493 8528
refl 8462
law 8530
subst 8464 8456 8387 8529 8531
+ 1 8459
= 8460 8533
spec 53 2259 1071
refl 8457
law 8536
subst 8534 7374 2259 8535 8537
subst 8461 8462 8450 8532 8538
* 7058 298
+ 8458 7401
= 8540 8541
* 7081 8
* 7081 5
+ 8544 7307
= 8543 8545
all 8546
spec 74 2259 1071
spec 8547 51 8548
spec 8542 1091 8549
subst 8449 8457 8450 8539 8550
subst 8449 8450 8402 8455 8551
refl 8446
law 8553
subst 8448 8440 8402 8552 8554
+ 1 8443
= 8444 8556
= 8442 1
* 51 51
* 51 1091
+ 8559 8560
* 51 7056
+ 8559 8562
= 8563 1
+ 51 8560
+ 51 8562
= 8566 298
spec 56 1091 1071
refl 8565
law 8569
subst 8567 8560 1091 8568 8570
+ 1 8562
= 8563 8572
spec 56 51 1071
refl 8561
law 8575
subst 8573 8559 51 8574 8576
subst 8564 8565 8396 8571 8577
* 51 298
+ 8559 55
= 8579 8580
spec 7882 51 7883
spec 8581 1091 8582
subst 8558 8561 8396 8578 8583
refl 8441
law 8585
subst 8557 8439 8396 8584 8586
subst 8445 8446 8403 8555 8587
* 8398 1
+ 55 7401
= 8589 8590
spec 6593 2259 6594
spec 8591 8396 8592
subst 8401 8441 8403 8588 8593
subst 8401 8403 8390 8438 8594
* 8395 481
* 8398 8379
= 8597 8589
= 8379 1
+ 1091 51
+ 1 7056
= 8415 8601
spec 15 1091 1071
spec 8602 51 8603
s 1091
+ 7056 51
= 1 8606
= 8606 1
+ 1091 0
s 8609
+ 7056 0
s 8611
= 8612 193
add0 1091
law 8614
refl 8610
law 8616
subst 8613 8609 1091 8615 8617
addS 1091 0
law 8619
subst 8608 8610 8605 8618 8620
refl 8600
law 8622
subst 8607 8600 8605 8621 8623
= 8379 193
refl 481
law 8626
subst 8625 70 1091 8511 8627
subst 8599 8605 8600 8624 8628
subst 8599 8600 8396 8604 8629
refl 8596
law 8631
subst 8598 481 8396 8630 8632
* 1 8379
= 8392 8634
= 8391 1
+ 2259 51
spec 8453 51 8454
s 2259
+ 7058 51
= 1 8640
= 8640 1
+ 2259 0
s 8643
+ 7058 0
s 8645
= 8646 193
add0 2259
law 8648
refl 8644
law 8650
subst 8647 8643 2259 8649 8651
addS 2259 0
law 8653
subst 8642 8644 8639 8652 8654
refl 8637
law 8656
subst 8641 8637 8639 8655 8657
= 8391 193
spec 8509 5 8510
refl 486
law 8661
subst 8659 69 2259 8660 8662
subst 8636 8639 8637 8658 8663
subst 8636 8637 8395 8638 8664
refl 487
law 8666
subst 8635 486 8395 8665 8667
subst 8394 8596 8397 8633 8668
subst 8394 8397 8390 8595 8669
subst 8393 487 8390 8670 8667
+ 8389 51
+ 7056 7058
+ 8404 8673
+ 8674 51
= 8675 1
+ 51 8388
+ 8387 8677
+ 8404 298
+ 51 8413
= 8679 8680
* 17 7084
+ 8682 8
+ 8682 1
+ 5 8684
= 8683 8685
all 8686
spec 34 8387 1071
spec 8687 51 8688
spec 8681 8388 8689
+ 8388 51
+ 8387 8691
+ 8673 51
+ 8404 8693
= 8694 8413
= 8693 1
+ 1091 8395
+ 7056 298
= 8698 8430
spec 8422 51 8423
spec 8699 2259 8700
+ 1091 8637
+ 7056 8640
= 8703 8415
refl 8702
law 8705
subst 8704 8637 8395 8638 8706
+ 8673 1
+ 7056 8451
= 8708 8709
+ 2648 5
+ 8711 1
= 8712 8418
all 8713
spec 23 1091 1071
spec 8714 2259 8715
spec 8710 51 8716
subst 8696 8702 8697 8707 8717
subst 8696 8697 8677 8701 8718
refl 8692
law 8720
subst 8695 8691 8677 8719 8721
+ 8674 1
+ 8404 8708
= 8723 8724
+ 8682 5
+ 8726 1
= 8727 8683
all 8728
spec 23 8387 1071
spec 8729 8388 8730
spec 8725 51 8731
subst 8676 8692 8678 8722 8732
subst 8676 8678 8390 8690 8733
s 8389
= 1 8675
+ 8389 0
s 8737
+ 8674 0
s 8739
= 8740 193
add0 8389
law 8742
refl 8738
law 8744
subst 8741 8737 8389 8743 8745
addS 8389 0
law 8747
subst 8676 8738 8735 8746 8748
refl 8672
law 8750
subst 8736 8672 8735 8749 8751
= 8383 193
= 8382 1
* 1 2259
+ 8755 5
+ 1 8756
* 17 8757
* 5 7058
+ 8759 17
+ 5 8760
* 112 8761
= 8762 1
* 17 8756
+ 70 8764
* 112 8760
+ 148 8766
= 8767 1
+ 1091 8764
+ 7056 8766
= 8770 8415
= 8766 1
* 17 8755
+ 8773 69
* 112 8759
+ 8775 432
= 8776 1
+ 8387 69
+ 8404 432
= 8779 8413
refl 8778
law 8781
subst 8780 69 2259 8660 8782
+ 1 432
= 8776 8784
= 8775 1
* 17 2259
* 1 8787
* 5 7770
= 8789 59
= 7770 1
* 2259 17
spec 8525 17 8526
* 69 17
= 7776 7570
refl 8794
law 8796
subst 8795 69 2259 8660 8797
= 1 7776
* 432 1
* 112 70
= 8800 8801
spec 7313 5 7314
spec 8802 17 8803
subst 8799 8794 8787 8804 8797
subst 8791 8794 8792 8798 8805
subst 8791 8792 8386 8793 8806
refl 8788
law 8808
subst 8790 8787 8386 8807 8809
* 1091 2259
spec 8503 2259 8504
* 70 2259
* 148 7058
= 8814 7059
refl 8813
law 8816
subst 8815 70 1091 8511 8817
= 1 8814
spec 8486 2259 8516
subst 8819 8813 8773 8820 8817
subst 8786 8813 8811 8818 8821
subst 8786 8811 8788 8812 8822
subst 8786 8788 8387 8810 8823
refl 8774
law 8825
subst 8785 8773 8387 8824 8826
subst 8777 8778 8402 8783 8827
+ 8759 1
* 112 8829
+ 8775 340
= 8830 8831
spec 7280 8755 7281
spec 8832 5 8833
subst 8772 8774 8402 8828 8834
refl 8769
law 8836
subst 8771 8764 8402 8835 8837
+ 1 8766
= 8767 8839
refl 8765
law 8841
subst 8840 70 1091 8511 8842
subst 8768 8769 8408 8838 8843
spec 7280 1 7281
spec 6438 8756 8845
subst 8763 8765 8408 8844 8846
subst 8763 8408 8389 8425 8847
= 8382 340
= 8381 1
+ 8756 1
+ 8760 5
= 8852 1
+ 8755 13
+ 8759 8
+ 5 8829
= 8855 8856
* 17 7081
+ 8858 8
+ 8858 1
+ 5 8860
= 8859 8861
all 8862
spec 34 8755 1071
spec 8863 1 8864
spec 8857 5 8865
+ 8755 8
+ 8759 18
= 8868 8829
refl 8867
law 8870
subst 8869 8 13 6637 8871
+ 8760 1
+ 8759 25
= 8873 8874
+ 8858 5
+ 8876 1
= 8877 8859
all 8878
spec 23 8755 1071
spec 8879 5 8880
spec 8875 1 8881
subst 8853 8867 8854 8872 8882
subst 8853 8854 8757 8866 8883
= 8381 13
= 8380 1
* 5 8396
* 17 8399
= 8888 1
+ 5 8755
spec 5742 8755 5743
* 5 1091
+ 6422 8892
* 17 7056
+ 6425 8894
= 8895 1
+ 5 8892
+ 17 8894
= 8898 25
= 8894 1
* 64 17
spec 7383 17 7384
* 59 17
* 69 112
= 8904 7570
refl 8903
law 8906
subst 8905 59 64 8479 8907
= 1 8904
spec 84 17 8489
subst 8909 8903 8892 8910 8907
subst 8900 8903 8901 8908 8911
subst 8900 8901 8755 8902 8912
refl 8897
law 8914
subst 8899 8892 8755 8913 8915
+ 1 8894
= 8895 8917
refl 8893
law 8919
subst 8918 6422 5 6448 8920
subst 8896 8897 8890 8916 8921
spec 6455 1091 6456
subst 8889 8893 8890 8922 8923
subst 8889 8890 8756 8891 8924
= 8380 70
refl 482
law 8927
subst 8926 481 8396 8630 8928
subst 8886 8887 8756 8925 8929
refl 483
law 8931
subst 8885 482 8756 8930 8932
subst 8850 8851 8757 8884 8933
refl 484
law 8935
subst 8849 483 8757 8934 8936
subst 8754 8758 8389 8848 8937
refl 485
law 8939
subst 8753 484 8389 8938 8940
subst 8384 8735 8672 8752 8941
subst 8384 8672 8390 8734 8942
subst 8384 8390 487 8671 8943
gen 8944
gen 8945
gen 8946
mp 491 8378 8947
intro 8948
* 2924 5
* 3584 1
s 8951
= 8950 8952
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
= 58 255
imp 8960 89
all 8961
spec 4443 193 1071
spec 326 1 1071
mp 326 8963 8964
= 113 127
imp 8966 89
all 8967
imp 8968 89
imp 709 186
imp 4278 8970
spec 1371 17 1372
spec 8971 112 8972
+ 193 5
= 8974 17
spec 500 5 1071
+ 6 17
= 8977 1
+ 51 13
+ 168 5
= 1 8980
= 8980 1
+ 51 17
+ 8983 5
= 8984 1
+ 51 18
= 8986 298
refl 7913
law 8988
subst 8987 8 13 6637 8989
+ 8983 1
+ 51 25
= 8991 8992
spec 8434 5 8435
spec 8993 1 8994
subst 8985 7913 8979 8990 8995
= 8980 13
= 168 1
spec 5742 51 5743
+ 17 51
= 1 9000
= 9000 1
+ 17 0
s 9003
= 9004 193
add0 5
law 9006
refl 1652
law 9008
subst 9005 1651 5 9007 9009
addS 5 0
law 9011
subst 9002 1652 6 9010 9012
refl 1646
law 9014
subst 9001 1646 6 9013 9015
subst 8998 1646 6589 8999 9016
refl 7
law 9018
subst 8997 6 6589 9017 9019
subst 8982 8432 8979 8996 9020
subst 8981 7 8979 9021 9019
+ 298 5
spec 8434 1 8435
spec 8433 5 9024
= 8977 42
refl 8974
law 9027
subst 9026 193 298 1672 9028
subst 8978 9023 8979 9025 9029
subst 8978 8979 7 9022 9030
subst 8978 7 17 1071 9031
mp 8975 8976 9032
intro 9033
mp 502 8973 9034
mp 8969 9035 1071
mp 2520 8965 9036
* 4597 5
s 8301
= 9038 9039
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
* 2924 1
* 2923 2923
* 2923 9048
s 9049
= 9047 9050
imp 9051 89
all 9052
= 298 2923
imp 9054 89
all 9055
imp 9056 89
spec 430 459 1071
= 298 642
imp 9059 89
all 9060
imp 9061 89
imp 331 9062
imp 5938 9063
spec 338 168 1071
spec 9064 255 9065
mp 5934 9066 5969
mp 4490 9067 1071
mp 9057 9058 9068
* 637 764
s 9070
* 9071 5
s 8286
= 9072 9073
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
* 292 17
* 292 4596
* 9081 9082
+ 9083 5
* 4597 9084
= 9085 9039
imp 9086 89
all 9087
imp 9088 89
* 382 5
* 382 2923
* 9090 9091
+ 9092 1
spec 9078 9093 1071
* 2924 9093
* 3584 9092
s 9096
= 9095 9097
spec 9087 9092 1071
= 9085 1
* 2924 9092
+ 9101 9047
* 4597 9083
+ 9103 9038
= 9104 1
+ 9101 9050
* 4596 4596
* 4596 9107
s 9108
+ 9103 9109
= 9110 1
* 592 9092
s 9112
+ 9101 9113
* 3497 9083
s 9115
+ 9103 9116
= 9117 1
+ 2924 592
* 9119 9092
s 9120
+ 4597 3497
* 9122 9083
s 9123
* 1 9083
s 9125
= 9124 9126
= 1 3613
= 3613 1
+ 382 168
* 9130 591
s 9131
+ 292 382
* 9133 598
s 9134
= 9135 1
+ 2923 592
s 9137
= 1 9122
+ 4597 1
+ 4596 1
s 9141
= 9140 9142
spec 11 2923 1071
spec 9143 592 9144
refl 9119
law 9146
subst 9139 9119 9138 9145 9147
= 9135 193
* 9133 1
+ 645 387
= 9150 9151
+ 637 5
* 9153 1
+ 5202 59
= 9154 9155
all 9156
spec 80 382 1071
spec 9157 168 9158
spec 9152 591 9159
refl 9132
law 9161
subst 9149 9131 9137 9160 9162
subst 9136 9138 9119 9148 9163
s 2275
= 3613 9165
+ 382 17
s 9167
= 1 9133
addS 382 17
law 9170
refl 9130
law 9172
subst 9169 9130 9168 9171 9173
= 637 193
+ 292 112
= 1 9176
refl 9167
law 9178
subst 9177 9167 127 1071 9179
refl 292
law 9181
subst 9175 127 9167 9180 9182
subst 6600 9168 9130 9174 9183
refl 3584
law 9185
subst 9166 292 9130 9184 9186
subst 9129 9132 9119 9164 9187
subst 9128 3584 9119 9188 9186
refl 9121
law 9190
subst 9127 9119 3584 9189 9191
+ 9101 9112
s 9193
+ 9103 9115
s 9195
= 9196 193
= 1 9123
* 9122 1
* 4597 1
* 3497 1
+ 9200 9201
= 9199 9202
+ 9071 5
* 9204 1
* 9071 1
+ 9206 59
= 9205 9207
all 9208
spec 80 2924 1071
spec 9209 592 9210
spec 9203 9092 9211
refl 9120
law 9213
subst 9198 9120 9193 9212 9214
refl 9194
law 9216
subst 9197 9193 9120 9215 9217
addS 9101 9112
law 9219
subst 9118 9194 9121 9218 9220
subst 9118 9121 9097 9192 9221
+ 9103 193
= 9110 9223
= 1 9115
= 9115 1
* 168 9090
* 591 9091
* 9227 9228
* 598 9082
* 1 9230
= 9231 9108
* 382 9081
= 1 9233
= 9233 1
* 168 5
* 382 9236
* 382 17
* 292 9238
= 9239 645
refl 9237
law 9241
subst 9240 9236 591 1071 9242
+ 8759 7056
+ 2259 9244
+ 5 9245
= 1 9239
= 9239 1
+ 5 2259
* 7222 9249
* 6571 7063
= 9251 1
+ 9249 9244
+ 7063 1
+ 17 8451
= 9254 9255
spec 6328 2259 6329
spec 9256 9244 9257
* 51 9249
* 112 9249
+ 9259 9260
* 51 7063
* 127 7063
+ 9262 9263
= 9264 1
+ 9249 9260
+ 7063 9263
= 9267 9254
= 9263 1
+ 7056 8759
+ 1 2648
= 8419 9271
spec 15 7056 1071
spec 9272 8759 9273
* 112 2259
+ 148 9275
* 127 7058
+ 146 9277
= 9278 1
+ 7056 9275
+ 2648 9277
= 9281 8419
= 9277 1
* 5 432
* 17 7051
= 9285 70
refl 9284
law 9287
subst 9286 432 7058 7475 9288
* 7056 17
* 2648 1
* 17 976
= 9291 9292
spec 8487 112 8488
spec 9293 17 9294
* 148 17
* 146 112
= 9297 7570
refl 9296
law 9299
subst 9298 148 7056 7811 9300
= 1 9297
* 146 1
* 127 70
= 9303 9304
spec 7786 5 7787
spec 9305 17 9306
subst 9302 9296 9275 9307 9300
subst 9283 9296 9290 9301 9308
subst 9283 9290 9284 9295 9309
subst 9283 9284 8759 9289 9310
refl 9280
law 9312
subst 9282 9275 8759 9311 9313
+ 1 9277
= 9278 9315
refl 9276
law 9317
subst 9316 148 7056 7811 9318
subst 9279 9280 9270 9314 9319
* 127 25
+ 146 976
= 9321 9322
* 255 8
+ 1715 1173
= 9324 9325
all 9326
spec 74 112 1071
spec 9327 5 9328
spec 9323 2259 9329
subst 9269 9276 9270 9320 9330
subst 9269 9270 9244 9274 9331
refl 9266
law 9333
subst 9268 9260 9244 9332 9334
+ 1 9263
= 9264 9336
= 9262 1
* 51 2259
+ 221 9339
+ 1620 7857
= 9341 1
+ 5 9339
+ 17 7857
= 9344 25
spec 56 2259 1071
refl 9343
law 9347
subst 9345 9339 2259 9346 9348
+ 1 7857
= 9341 9350
refl 9340
law 9352
subst 9351 221 5 7871 9353
subst 9342 9343 9249 9349 9354
spec 7878 2259 7884
subst 9338 9340 9249 9355 9356
refl 9261
law 9358
subst 9337 9259 9249 9357 9359
subst 9265 9266 9253 9335 9360
spec 7979 9249 7980
subst 9252 9261 9253 9361 9362
subst 9252 9253 9246 9258 9363
* 7222 9236
* 6571 9238
= 9366 7977
= 9238 1
* 8983 5
* 7222 17
= 9370 1
+ 221 69
+ 1620 432
= 9373 1
+ 5 69
+ 17 432
= 9376 25
refl 9375
law 9378
subst 9377 69 2259 8660 9379
= 9373 8784
refl 9372
law 9382
subst 9381 221 5 7871 9383
subst 9374 9375 9249 9380 9384
= 7958 7961
spec 6593 17 6594
spec 9386 5 9387
subst 9371 9372 9249 9385 9388
= 9238 1091
= 382 1
spec 4081 51 4082
= 1 7429
= 7429 1
= 7434 193
add0 17
law 9396
refl 9004
law 9398
subst 9395 9003 17 9397 9399
addS 17 0
law 9401
subst 9394 9004 168 9400 9402
refl 9000
law 9404
subst 9393 9000 168 9403 9405
subst 9391 9000 8983 9392 9406
refl 9236
law 9408
subst 9390 168 8983 9407 9409
subst 9368 9369 9249 9389 9410
refl 9365
law 9412
subst 9367 9236 9249 9411 9413
* 1 9238
= 9239 9415
subst 9416 382 7222 7447 9242
subst 9248 9365 9250 9414 9417
subst 9248 9250 9246 9364 9418
subst 9247 9237 9246 9419 9242
+ 5 7056
* 8983 9421
+ 17 2648
* 7222 9423
= 9424 1
+ 2259 8759
+ 9421 9426
+ 7058 8858
+ 9423 9428
= 9429 1
+ 7056 9426
+ 5 9431
+ 2648 9428
+ 17 9433
= 9434 25
= 9433 1
+ 2259 9270
+ 2648 8858
+ 7058 9438
= 9439 8451
refl 9437
law 9441
subst 9440 9270 9244 9274 9442
+ 2648 8451
+ 7058 8419
= 9444 9445
+ 871 8
+ 871 1
+ 5 9448
= 9447 9449
all 9450
spec 34 7056 1071
spec 9451 2259 9452
spec 9446 8759 9453
subst 9436 9437 9245 9443 9454
refl 9432
law 9456
subst 9435 9431 9245 9455 9457
+ 9423 1
+ 17 8419
= 9459 9460
spec 6328 7056 6329
spec 9461 9426 9462
subst 9430 9432 9246 9458 9463
* 51 9421
* 17 9421
+ 9465 9466
* 51 9423
* 112 9423
+ 9468 9469
= 9470 1
+ 9421 9466
+ 9423 9469
= 9473 9459
= 9469 1
+ 69 8894
* 112 2648
+ 432 9477
= 9478 1
+ 2259 8894
+ 7058 9477
= 9481 8451
= 9477 1
* 2259 112
spec 8525 112 8526
* 432 127
= 9486 6923
refl 8904
law 9488
subst 9487 69 2259 8660 9489
= 1 9486
spec 8802 112 8803
subst 9491 8904 8894 9492 9489
subst 9483 8904 9484 9490 9493
subst 9483 9484 8759 9485 9494
refl 9480
law 9496
subst 9482 8894 8759 9495 9497
+ 1 9477
= 9478 9499
refl 9476
law 9501
subst 9500 69 2259 8660 9502
subst 9479 9480 9426 9498 9503
* 112 25
+ 432 340
= 9505 9506
spec 7280 5 7281
spec 9507 7056 9508
subst 9475 9476 9426 9504 9509
refl 9472
law 9511
subst 9474 9466 9426 9510 9512
+ 1 9469
= 9470 9514
= 9468 1
+ 221 8562
* 51 2648
+ 1620 9518
= 9519 1
+ 5 8562
+ 17 9518
= 9522 25
spec 56 7056 1071
refl 9521
law 9525
subst 9523 8562 7056 9524 9526
+ 1 9518
= 9519 9528
refl 9517
law 9530
subst 9529 221 5 7871 9531
subst 9520 9521 9421 9527 9532
spec 7878 7056 7884
subst 9516 9517 9421 9533 9534
refl 9467
law 9536
subst 9515 9465 9421 9535 9537
subst 9471 9472 9427 9513 9538
spec 9386 9421 9387
subst 9425 9467 9427 9539 9540
subst 9425 9427 9246 9464 9541
* 8983 9090
* 7222 9081
= 9544 7958
= 9081 1
* 7222 5
* 6571 17
= 9548 1
+ 221 148
+ 1620 146
= 9551 1
+ 5 148
+ 17 146
= 9554 25
refl 9553
law 9556
subst 9555 148 7056 7811 9557
+ 1 146
= 9551 9559
refl 9550
law 9561
subst 9560 221 5 7871 9562
subst 9552 9553 9421 9558 9563
spec 7979 5 7980
subst 9549 9550 9421 9564 9565
= 9081 1091
refl 9090
law 9568
subst 9567 382 7222 7447 9569
subst 9546 9547 9421 9566 9570
refl 9543
law 9572
subst 9545 9090 9421 9571 9573
* 1 9081
= 9233 9575
refl 9227
law 9577
subst 9576 168 8983 9407 9578
subst 9235 9543 9422 9574 9579
subst 9235 9422 9246 9542 9580
subst 9235 9246 9237 9420 9581
subst 9235 9237 2923 9243 9582
subst 9234 9227 2923 9583 9578
* 4596 1
= 9585 9108
= 1 9230
= 9230 1
* 591 382
* 9589 2923
* 598 292
* 9591 4596
* 1 4596
= 9592 9593
spec 2276 382 2277
refl 9590
law 9596
subst 9594 9589 2923 9595 9597
= 1 9592
* 9591 1
* 598 645
= 9600 9601
spec 2304 382 2305
spec 9602 2923 9603
subst 9599 9590 9228 9604 9597
subst 9588 9590 9048 9598 9605
refl 9228
law 9607
subst 9587 9228 9048 9606 9608
refl 9049
law 9610
subst 9586 9048 9228 9609 9611
subst 9232 2923 9227 9584 9612
* 9081 1
* 3497 9614
* 9233 1586
= 9615 9616
* 3543 59
* 642 1873
= 9618 9619
all 9620
* 5198 59
* 937 70
= 9622 9623
all 9624
all 9625
spec 438 168 1071
spec 9626 591 9627
spec 9621 9090 9628
spec 9617 9091 9629
subst 9226 9229 9049 9613 9630
refl 9112
law 9632
subst 9225 9112 9049 9631 9633
refl 9106
law 9635
subst 9224 9049 9112 9634 9636
subst 9111 9114 9097 9222 9637
+ 9103 1
= 9104 9639
refl 9102
law 9641
subst 9640 9047 9050 1071 9642
subst 9105 9106 9097 9638 9643
+ 9083 1
* 4597 9645
+ 9103 9200
= 9646 9647
* 9071 8
+ 9072 9206
= 9649 9650
all 9651
spec 74 2924 1071
spec 9652 9092 9653
spec 9648 1 9654
subst 9100 9102 9097 9644 9655
mp 9098 9099 9656
intro 9657
mp 9089 9094 9658
intro 9659
mp 9080 1071 9660
intro 9661
gen 9662
mp 9053 9069 9663
intro 9664
dne 9665
mp 9046 1071 9666
intro 9667
gen 9668
mp 8962 9037 9669
intro 9670
dne 9671
mp 8959 1071 9672
intro 9673
gen 9674
mp 318 1071 9675
intro 9676
dne 9677
intro 9678
intro 9679
intro 9680
intro 9681
gen 9682
gen 9683
gen 9684
gen 9685
mp 480 8949 9686
intro 9687
* 7051 69
= 9689 1
* 112 83
* 112 69
* 127 9692
= 9693 1
* 112 7382
* 146 148
= 1 9696
spec 9305 70 9306
refl 434
law 9699
subst 9697 434 9695 9698 9700
= 9693 976
= 9692 1
* 17 148
= 1 9704
= 9704 1
= 9704 70
refl 7382
law 9708
subst 9707 70 1091 8511 9709
subst 9706 8892 8755 8913 9710
subst 9705 7382 8755 9711 9709
* 17 64
= 9275 1
* 1 69
= 9284 59
refl 9715
law 9717
subst 9716 69 2259 8660 9718
* 1091 5
spec 8503 5 8504
* 70 5
= 9296 1091
refl 9722
law 9724
subst 9723 70 1091 8511 9725
= 1 9296
spec 8486 5 8516
subst 9727 9722 9713 9728 9725
subst 9714 9722 9720 9726 9729
subst 9714 9720 9715 9721 9730
subst 9714 9715 8755 9719 9731
= 9692 340
refl 83
law 9734
subst 9733 59 64 8479 9735
subst 9703 9713 8755 9732 9736
subst 9703 8755 7382 9712 9737
refl 9691
law 9739
subst 9702 83 7382 9738 9740
subst 9694 9695 434 9701 9741
spec 7785 59 7788
subst 9690 9691 434 9742 9743
gen 9744
gen 9745
gen 9746
gen 9747
mp 439 9688 9748
intro 9749
spec 421 1 1071
mp 331 9751 1071
* 168 1
* 17 8385
s 9754
= 9753 9755
imp 9756 89
all 9757
imp 9758 89
s 59
* 6 9760
= 9761 425
spec 9757 9760 1071
s 64
* 193 9764
* 1 1
* 1 9766
s 9767
= 9765 9768
subst 3184 5 193 1071 3186
* 6 5
s 9771
* 3168 9772
= 9773 1
+ 9766 9767
+ 9766 9775
+ 9766 9776
+ 1 9777
+ 1 9778
+ 1 9779
+ 51 9780
+ 51 9781
* 193 193
* 193 9783
s 9784
* 6 6
* 6 9786
s 9787
= 1 9788
= 9788 1
+ 9781 51
+ 423 424
+ 423 9792
+ 423 9793
+ 5 9794
+ 5 9795
+ 5 9796
+ 51 9797
+ 9798 51
= 9799 1
+ 9780 51
+ 51 9801
+ 9797 51
+ 51 9803
= 9804 298
= 9803 1
+ 51 9779
+ 1 9807
spec 7914 9779 7916
+ 9779 51
+ 1 9810
+ 9796 51
+ 5 9812
= 9813 8
= 9812 1
+ 51 9778
+ 1 9816
spec 7914 9778 7916
+ 9778 51
+ 1 9819
+ 9795 51
+ 5 9821
= 9822 8
= 9821 1
+ 51 9777
+ 1 9825
spec 7914 9777 7916
+ 9777 51
+ 1 9828
+ 9794 51
+ 5 9830
= 9831 8
= 9830 1
+ 51 9776
+ 9766 9834
+ 423 298
+ 423 1
+ 51 9837
= 9836 9838
+ 8385 8
+ 8385 1
+ 5 9841
= 9840 9842
all 9843
spec 34 9766 1071
spec 9844 51 9845
spec 9839 9776 9846
+ 9776 51
+ 9766 9848
+ 9793 51
+ 423 9850
= 9851 9837
= 9850 1
+ 51 9775
+ 9766 9854
spec 9839 9775 9846
+ 9775 51
+ 9766 9857
+ 9792 51
+ 423 9859
= 9860 9837
= 9859 1
+ 51 9767
+ 9766 9863
spec 9839 9767 9846
+ 9767 51
+ 9766 9866
+ 424 51
+ 423 9868
= 9869 9837
+ 424 1
+ 1 424
= 9871 9872
spec 15 9767 1071
spec 9873 51 9874
refl 9867
law 9876
subst 9870 9866 9863 9875 9877
+ 9792 1
+ 423 9871
= 9879 9880
+ 8385 5
+ 9882 1
= 9883 9840
all 9884
spec 23 9766 1071
spec 9885 9767 9886
spec 9881 51 9887
subst 9862 9867 9864 9878 9888
subst 9862 9864 9854 9865 9889
refl 9858
law 9891
subst 9861 9857 9854 9890 9892
+ 9793 1
+ 423 9879
= 9894 9895
spec 9885 9775 9886
spec 9896 51 9897
subst 9853 9858 9855 9893 9898
subst 9853 9855 9834 9856 9899
refl 9849
law 9901
subst 9852 9848 9834 9900 9902
+ 9794 1
+ 423 9894
= 9904 9905
spec 9885 9776 9886
spec 9906 51 9907
subst 9833 9849 9835 9903 9908
subst 9833 9835 9825 9847 9909
refl 9829
law 9911
subst 9832 9828 9825 9910 9912
+ 9795 1
+ 5 9904
= 9914 9915
spec 22 9777 6371
spec 9916 51 9917
subst 9824 9829 9826 9913 9918
subst 9824 9826 9816 9827 9919
refl 9820
law 9921
subst 9823 9819 9816 9920 9922
+ 9796 1
+ 5 9914
= 9924 9925
spec 22 9778 6371
spec 9926 51 9927
subst 9815 9820 9817 9923 9928
subst 9815 9817 9807 9818 9929
refl 9811
law 9931
subst 9814 9810 9807 9930 9932
+ 9797 1
+ 5 9924
= 9934 9935
spec 22 9779 6371
spec 9936 51 9937
subst 9806 9811 9808 9933 9938
subst 9806 9808 9781 9809 9939
refl 9802
law 9941
subst 9805 9801 9781 9940 9942
+ 9798 1
+ 51 9934
= 9944 9945
spec 8434 9780 8435
spec 9946 51 9947
subst 9800 9802 9782 9943 9948
s 9781
= 1 9799
+ 9781 0
s 9952
+ 9798 0
s 9954
= 9955 193
add0 9781
law 9957
refl 9953
law 9959
subst 9956 9952 9781 9958 9960
addS 9781 0
law 9962
subst 9800 9953 9950 9961 9963
refl 9791
law 9965
subst 9951 9791 9950 9964 9966
= 9788 193
= 9787 1
+ 1 9766
+ 1 9970
+ 51 9971
* 298 9972
+ 5 423
+ 5 9974
+ 51 9975
* 6589 9976
= 9977 1
+ 1 9776
+ 9972 9979
+ 5 9793
+ 9976 9981
= 9982 1
+ 9971 9979
+ 51 9984
+ 9975 9981
+ 51 9986
= 9987 298
= 9986 1
+ 9970 9979
+ 1 9990
+ 9974 9981
+ 5 9992
= 9993 8
= 9992 1
+ 9766 9979
+ 1 9996
+ 423 9981
+ 5 9998
= 9999 8
+ 423 8
+ 5 9837
= 10001 10002
spec 9844 1 9845
spec 10003 9776 10004
refl 9997
law 10006
subst 10000 9996 9778 10005 10007
+ 9974 1
= 10009 10002
spec 22 9766 6371
spec 10010 9979 10011
subst 9995 9997 9779 10008 10012
refl 9991
law 10014
subst 9994 9990 9779 10013 10015
+ 9975 1
+ 5 10009
= 10017 10018
spec 22 9970 6371
spec 10019 9979 10020
subst 9989 9991 9780 10016 10021
refl 9985
law 10023
subst 9988 9984 9780 10022 10024
+ 9976 1
+ 51 10017
= 10026 10027
spec 8434 9971 8435
spec 10028 9979 10029
subst 9983 9985 9781 10025 10030
* 51 9972
* 1 9972
+ 10032 10033
* 51 9976
* 5 9976
+ 10035 10036
= 10037 1
+ 9972 10033
+ 9976 10036
= 10040 10026
= 10036 1
* 1 9971
+ 52 10043
* 5 9975
+ 6422 10045
= 10046 1
+ 1 10043
+ 5 10045
= 10049 8
= 10045 1
* 1 9970
+ 9766 10052
* 5 9974
+ 423 10054
= 10055 9837
* 5 8
+ 423 59
= 10057 10058
spec 73 1 6476
spec 10059 9766 10060
refl 10053
law 10062
subst 10056 10052 9775 10061 10063
spec 10059 9970 10060
subst 10051 10053 9776 10064 10065
refl 10048
law 10067
subst 10050 10043 9776 10066 10068
+ 1 10045
= 10046 10070
refl 10044
law 10072
subst 10071 52 1 6484 10073
subst 10047 10048 9979 10069 10074
spec 6491 9971 6492
subst 10042 10044 9979 10075 10076
refl 10039
law 10078
subst 10041 10033 9979 10077 10079
+ 1 10036
= 10037 10081
= 10035 1
* 51 9971
+ 8559 10084
* 51 9975
+ 8559 10086
= 10087 1
+ 51 10084
+ 51 10086
= 10090 298
= 10086 1
* 51 9970
+ 55 10093
* 51 9974
+ 221 10095
= 10096 1
+ 1 10093
+ 5 10095
= 10099 8
= 10095 1
* 51 9766
+ 55 10102
* 51 423
+ 221 10104
= 10105 1
+ 1 10102
+ 5 10104
= 10108 8
spec 56 9766 1071
refl 10107
law 10111
subst 10109 10102 9766 10110 10112
+ 1 10104
= 10105 10114
refl 10103
law 10116
subst 10115 55 1 1498 10117
subst 10106 10107 9970 10113 10118
spec 7882 1 7883
spec 7881 9766 10120
subst 10101 10103 9970 10119 10121
refl 10098
law 10123
subst 10100 10093 9970 10122 10124
+ 1 10095
= 10096 10126
refl 10094
law 10128
subst 10127 55 1 1498 10129
subst 10097 10098 9971 10125 10130
spec 7881 9970 10120
subst 10092 10094 9971 10131 10132
refl 10089
law 10134
subst 10091 10084 9971 10133 10135
+ 1 10086
= 10087 10137
refl 10085
law 10139
subst 10138 8559 51 8574 10140
subst 10088 10089 9972 10136 10141
spec 8581 9971 8582
subst 10083 10085 9972 10142 10143
refl 10034
law 10145
subst 10082 10032 9972 10144 10146
subst 10038 10039 9980 10080 10147
spec 6593 1 6594
spec 6592 9972 10149
subst 9978 10034 9980 10148 10150
subst 9978 9980 9781 10031 10151
* 298 9783
* 6589 9786
= 10154 6590
= 9786 1
* 298 298
* 6589 6589
= 10158 1
+ 298 9970
spec 8433 9970 9024
* 1 298
+ 8579 10162
* 51 6589
* 5 6589
+ 10164 10165
= 10166 1
+ 298 10162
+ 6589 10165
= 10169 8432
= 10165 1
+ 52 9766
+ 6422 423
+ 1 423
= 10173 10174
refl 10172
law 10176
subst 10175 52 1 6484 10177
spec 6491 1 6492
subst 10171 10172 9970 10178 10179
refl 10168
law 10181
subst 10170 10162 9970 10180 10182
+ 1 10165
= 10166 10184
= 10164 1
+ 8559 221
= 10187 1
+ 51 55
+ 51 221
= 10190 298
refl 10189
law 10192
subst 10191 55 1 1498 10193
+ 1 221
= 10187 10195
refl 8580
law 10197
subst 10196 8559 51 8574 10198
subst 10188 10189 298 10194 10199
spec 8581 1 8582
subst 10186 8580 298 10200 10201
refl 10163
law 10203
subst 10185 8579 298 10202 10204
subst 10167 10168 10160 10183 10205
spec 6592 298 10149
subst 10159 10163 10160 10206 10207
subst 10159 10160 9972 10161 10208
* 298 193
* 6589 6
= 10211 6590
refl 10210
law 10213
subst 10212 193 298 1672 10214
* 1 6
= 9786 10216
refl 9783
law 10218
subst 10217 193 298 1672 10219
subst 10156 10210 10157 10215 10220
subst 10156 10157 9972 10209 10221
refl 10153
law 10223
subst 10155 9783 9972 10222 10224
* 1 9786
= 9787 10226
refl 9784
law 10228
subst 10227 193 298 1672 10229
subst 9969 10153 9973 10225 10230
subst 9969 9973 9781 10152 10231
refl 9785
law 10233
subst 9968 9784 9781 10232 10234
subst 9790 9950 9791 9967 10235
subst 9790 9791 9782 9949 10236
subst 9789 9785 9782 10237 10234
+ 51 298
+ 51 9970
* 10239 10240
+ 51 6589
+ 51 9974
* 10242 10243
= 10244 1
+ 1 9979
+ 51 10246
+ 10240 10247
+ 5 9981
+ 51 10249
+ 10243 10250
= 10251 1
+ 9970 10247
+ 51 10253
+ 9974 10250
+ 51 10255
= 10256 298
= 10255 1
+ 9766 10247
+ 1 10259
+ 423 10250
+ 5 10261
= 10262 8
= 10261 1
+ 9766 10246
+ 51 10265
+ 423 10249
+ 51 10267
= 10268 298
= 10267 1
spec 10003 9979 10004
subst 10270 9997 9779 10008 10271
refl 10266
law 10273
subst 10269 10265 9779 10272 10274
spec 9839 10246 9846
subst 10264 10266 9807 10275 10276
refl 10260
law 10278
subst 10263 10259 9807 10277 10279
spec 10010 10247 10011
subst 10258 10260 9808 10280 10281
subst 10258 9808 9781 9809 10282
refl 10254
law 10284
subst 10257 10253 9781 10283 10285
+ 10243 1
+ 51 10009
= 10287 10288
spec 8434 9970 8435
spec 10289 10247 10290
subst 10252 10254 9782 10286 10291
* 51 10240
* 298 10240
+ 10293 10294
* 51 10243
* 6589 10243
+ 10296 10297
= 10298 1
+ 10240 10294
+ 10243 10297
= 10301 10287
= 10297 1
+ 1 9775
+ 10240 10304
+ 5 9792
+ 10243 10306
= 10307 1
+ 9970 10304
+ 51 10309
+ 9974 10306
+ 51 10311
= 10312 298
= 10311 1
+ 9766 10304
+ 1 10315
+ 423 10306
+ 5 10317
= 10318 8
spec 10003 9775 10004
refl 10316
law 10321
subst 10319 10315 9979 10320 10322
spec 10010 10304 10011
subst 10314 10316 10246 10323 10324
refl 10310
law 10326
subst 10313 10309 10246 10325 10327
spec 10289 10304 10290
subst 10308 10310 10247 10328 10329
* 1 10240
+ 10293 10331
* 5 10243
+ 10296 10333
= 10334 1
+ 10240 10331
+ 10243 10333
= 10337 10287
= 10333 1
+ 52 10052
+ 6422 10054
= 10341 1
+ 1 10052
+ 5 10054
= 10344 8
refl 10343
law 10346
subst 10345 10052 9775 10061 10347
+ 1 10054
= 10341 10349
refl 10340
law 10351
subst 10350 52 1 6484 10352
subst 10342 10343 10304 10348 10353
spec 6491 9970 6492
subst 10339 10340 10304 10354 10355
refl 10336
law 10357
subst 10338 10331 10304 10356 10358
+ 1 10333
= 10334 10360
= 10296 1
+ 8559 10093
+ 8559 10095
= 10364 1
+ 51 10093
+ 51 10095
= 10367 298
refl 10366
law 10369
subst 10368 10093 9970 10122 10370
= 10364 10126
refl 10363
law 10373
subst 10372 8559 51 8574 10374
subst 10365 10366 10240 10371 10375
spec 8581 9970 8582
subst 10362 10363 10240 10376 10377
refl 10332
law 10379
subst 10361 10293 10240 10378 10380
subst 10335 10336 10305 10359 10381
spec 6592 10240 10149
subst 10303 10332 10305 10382 10383
subst 10303 10305 10247 10330 10384
refl 10300
law 10386
subst 10302 10294 10247 10385 10387
+ 1 10297
= 10298 10389
refl 10295
law 10391
subst 10390 10293 10240 10378 10392
subst 10299 10300 10248 10388 10393
* 10242 1
+ 55 6590
= 10395 10396
spec 6593 298 6594
spec 10397 10240 10398
subst 10245 10295 10248 10394 10399
subst 10245 10248 9782 10292 10400
* 193 1
s 10402
* 10239 10403
* 10242 9772
= 10405 10395
= 9772 1
+ 9970 51
+ 9974 51
= 10409 1
+ 51 9766
+ 1 10411
spec 7914 9766 7916
+ 9766 51
+ 1 10414
+ 423 51
+ 5 10416
= 10417 8
= 9837 10174
spec 15 9766 1071
spec 10419 51 10420
refl 10415
law 10422
subst 10418 10414 10411 10421 10423
spec 10010 51 10011
subst 10410 10415 10412 10424 10425
subst 10410 10412 10240 10413 10426
s 9970
= 1 10409
+ 9970 0
s 10430
+ 9974 0
s 10432
= 10433 193
add0 9970
law 10435
refl 10431
law 10437
subst 10434 10430 9970 10436 10438
addS 9970 0
law 10440
subst 10410 10431 10428 10439 10441
refl 10408
law 10443
subst 10429 10408 10428 10442 10444
= 9772 193
= 9771 1
* 298 1
* 6589 5
= 10449 1
+ 55 9766
+ 221 423
= 10452 10174
refl 10451
law 10454
subst 10453 55 1 1498 10455
spec 6592 1 10149
subst 10450 10451 9970 10456 10457
= 9771 64
refl 10402
law 10460
subst 10459 193 298 1672 10461
subst 10447 10448 9970 10458 10462
refl 10403
law 10464
subst 10446 10402 9970 10463 10465
subst 10407 10428 10408 10445 10466
subst 10407 10408 10240 10427 10467
refl 10404
law 10469
subst 10406 10403 10240 10468 10470
* 1 9772
= 9773 10472
s 193
= 3168 1
+ 298 51
+ 6589 51
= 10477 1
+ 51 1643
+ 51 1646
= 10480 298
refl 10479
law 10482
subst 10481 1643 298 1645 10483
spec 8433 51 9024
subst 10478 10479 10239 10484 10485
s 298
= 1 10477
+ 298 0
s 10489
+ 6589 0
s 10491
= 10492 193
add0 298
law 10494
refl 10490
law 10496
subst 10493 10489 298 10495 10497
addS 298 0
law 10499
subst 10478 10490 10487 10498 10500
refl 10476
law 10502
subst 10488 10476 10487 10501 10503
= 3168 193
refl 10474
law 10506
subst 10505 193 298 1672 10507
subst 10475 10487 10476 10504 10508
subst 10475 10476 10239 10486 10509
* 10474 10403
refl 10511
law 10512
subst 10473 10474 10239 10510 10513
subst 9774 10404 10241 10471 10514
subst 9774 10241 9782 10401 10515
subst 9774 9782 9785 10238 10516
subst 9769 193 5 9770 10517
mp 9762 9763 10518
intro 10519
mp 9759 1071 10520
intro 10521
gen 10522
mp 196 9752 10523
intro 10524
dne 10525
intro 10526
gen 10527
mp 431 9750 10528
intro 10529
spec 198 1 1071
imp 331 1761
spec 189 0 1071
spec 10532 1 10533
mp 331 10534 1071
mp 1760 10535 1772
intro 10536
mp 192 10531 10537
intro 10538
gen 10539
mp 422 10530 10540
intro 10541
imp 409 89
all 10543
= 4991 17
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 690 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
* 193 5
spec 399 10555 1071
spec 10554 17 10556
imp 698 89
all 10558
imp 10559 89
spec 10558 1 1071
imp 4998 698
* 460 1
+ 10563 5
= 10564 591
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 2613 10569
imp 10570 89
imp 10571 2622
all 10572
= 402 598
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 245 10578
imp 10579 89
= 598 247
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 245 10585
imp 10586 89
imp 10580 10587
all 10588
all 10589
spec 413 112 1071
spec 10590 17 10591
spec 10573 5 10592
spec 10562 1 10593
mp 409 10594 1071
mp 254 10561 10595
intro 10596
mp 10560 1071 10597
intro 10598
gen 10599
mp 10544 10557 10600
intro 10601
dne 10602
gen 10603
gen 10604
gen 10605
mp 420 10542 10606
intro 10607
mp 408 1071 5137
intro 10609
dne 10610
mp 245 1071 10611
mp 406 1071 1071
intro 10613
intro 10614
mp 408 1071 10615
intro 10616
dne 10617
spec 543 1 1071
= 1 5150
subst 10620 402 127 1071 5161
subst 2322 402 247 5162 10621
mp 248 10619 10622
intro 10623
mp 545 1071 10624
intro 10625
gen 10626
mp 405 10618 10627
intro 10628
dne 10629
mp 251 10612 10630
intro 10631
intro 10632
gen 10633
gen 10634
gen 10635
gen 10636
mp 414 10608 10637
intro 10638
= 388 168
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
imp 386 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 398 10649
all 10650
+ 9753 5
= 10652 0
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 1269 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
ind 398
+ 58 0
= 10664 0
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 326 10669
imp 10670 89
spec 10660 0 1071
mp 326 1071 8964
* 193 0
+ 10674 0
= 10675 0
spec 10666 0 1071
* 6 0
+ 10678 0
= 10679 1
mul0 193
law 10681
add0 10674
law 10683
subst 10680 10674 0 10682 10684
mp 10676 10677 10685
intro 10686
mp 10668 10673 10687
intro 10688
mp 10671 10672 10689
intro 10690
mp 10662 10663 10691
+ 645 5
= 10693 382
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
imp 8057 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
mp 392 1071 1071
intro 10704
intro 10705
mp 394 1071 10706
intro 10707
dne 10708
+ 5202 5
= 10710 292
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 8148 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
= 6 382
imp 10721 89
= 2861 292
imp 10723 89
all 10724
imp 10725 89
+ 645 168
= 10727 382
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 10726 10732
imp 10733 89
spec 10718 6 1071
imp 8998 89
= 2867 5
imp 10737 89
all 10738
imp 10739 89
imp 10736 10740
imp 1368 10741
spec 210 6 1071
spec 10742 382 10743
mp 4299 10744 1071
mp 10722 10745 1071
mp 10726 1071 10746
+ 387 6
= 10748 168
spec 10729 1 1071
+ 642 168
= 10751 1
s 388
s 5184
= 10754 193
refl 10753
law 10756
subst 10755 388 17 1071 10757
addS 387 5
law 10759
subst 10752 10753 168 10758 10760
mp 10749 10750 10761
intro 10762
mp 10731 10747 10763
intro 10764
mp 10734 10735 10765
intro 10766
mp 10720 1071 10767
intro 10768
+ 645 0
= 10770 382
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 5938 10775
imp 10776 89
spec 10718 0 1071
spec 326 112 1071
mp 5938 1071 10779
* 382 193
+ 10781 0
= 10782 168
spec 10772 193 1071
+ 5631 0
= 10785 1
+ 387 382
= 5472 1
+ 64 1
+ 64 168
= 10789 10790
= 1 292
= 1 168
refl 6
law 10794
subst 10793 6 382 1071 10795
refl 382
law 10797
subst 10792 382 6 10796 10798
+ 58 6
refl 10800
law 10801
subst 10791 6 382 10799 10802
subst 10788 10748 168 10761 10803
mulS 382 1
law 10805
add0 10781
law 10807
subst 10786 10781 10787 10806 10808
subst 10786 10787 168 10804 10809
mp 10783 10784 10810
intro 10811
mp 10774 10780 10812
intro 10813
mp 10777 10778 10814
intro 10815
mp 10720 1071 10816
intro 10817
mp 10722 10769 10818
intro 10819
dne 10820
mp 10720 1071 10821
intro 10822
gen 10823
mp 391 10709 10824
intro 10825
dne 10826
intro 10827
mp 394 1071 5361
intro 10829
dne 10830
mp 386 10828 10831
mp 10703 1071 10832
intro 10833
gen 10834
mp 397 1071 10835
intro 10836
dne 10837
intro 10838
gen 10839
mp 10651 10692 10840
gen 10841
mp 400 10639 10842
intro 10843
= 8 382
imp 10845 89
all 10846
imp 10847 89
imp 10848 367
imp 331 10849
all 10850
imp 10851 371
imp 10852 89
imp 10853 89
imp 331 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 379 10859
all 10860
= 8 0
imp 10862 89
all 10863
imp 10864 89
imp 10865 367
imp 331 10866
all 10867
imp 10868 200
imp 10869 89
imp 10870 89
imp 331 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
ind 379
= 59 168
imp 10878 89
all 10879
imp 10880 89
imp 10865 10881
imp 331 10882
all 10883
imp 102 89
imp 10884 10885
imp 10886 89
imp 10887 89
imp 326 10888
imp 10889 89
spec 10874 193 1071
= 298 0
imp 10892 89
all 10893
imp 10894 89
spec 181 0 1071
imp 108 331
imp 302 10897
all 10898
spec 125 51 1071
spec 10899 1 10900
spec 10898 0 10901
mp 331 10902 1071
mp 10865 10903 1071
mp 10895 10896 10904
intro 10905
dne 10906
intro 10907
intro 10908
gen 10909
mp 10884 1071 10910
mp 102 10911 4973
intro 10912
mp 10887 10673 10913
intro 10914
mp 10890 10891 10915
intro 10916
mp 10876 10877 10917
= 8 292
imp 10919 89
all 10920
imp 10921 89
imp 10922 367
imp 331 10923
all 10924
imp 709 89
imp 10925 10926
imp 10927 89
imp 10928 89
imp 331 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
* 5 168
= 298 10935
imp 10936 89
all 10937
imp 10938 89
* 17 382
= 59 10940
imp 10941 89
all 10942
imp 10943 89
imp 10848 10944
imp 331 10945
all 10946
= 113 10935
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
imp 10947 10952
imp 10953 89
imp 10954 89
imp 10939 10955
imp 10956 89
spec 10932 10216 1071
= 298 168
imp 10959 89
all 10960
imp 10961 89
spec 338 1 1071
spec 337 6 10963
mp 331 10964 1071
spec 326 5 1071
mp 10962 10965 10966
mp 10939 1071 10967
imp 10793 89
= 70 112
imp 10970 89
all 10971
imp 10972 89
= 70 148
imp 10974 89
all 10975
imp 10976 89
imp 10973 10977
spec 351 1 1071
spec 350 5 10979
spec 10978 168 10980
imp 447 495
imp 331 10982
spec 10983 1 1071
mp 331 10984 1071
spec 216 17 8267
spec 209 168 8265
mp 10848 10987 1071
mp 10969 10988 1071
mp 386 10986 10989
mp 363 10985 10990
mp 367 10981 10991
mp 10944 1071 10992
intro 10993
= 64 10935
spec 10942 5 1071
= 1091 10940
subst 1769 1 168 1071 1771
* 1 382
= 387 10999
spec 66 168 1071
spec 11000 5 11001
subst 10997 168 1 10998 11002
mp 10995 10996 11003
intro 11004
mp 10944 1071 11005
intro 11006
mp 10969 10994 11007
intro 11008
dne 11009
intro 11010
intro 11011
gen 11012
mp 10947 1071 11013
= 8 10935
imp 11015 89
all 11016
imp 11017 89
spec 4073 1 4074
spec 5879 10216 11019
mp 121 11020 1071
spec 358 1 1071
spec 357 6 11022
mp 10962 11023 10966
mp 11018 11021 11024
mp 10951 11014 11025
intro 11026
mp 10954 10968 11027
intro 11028
mp 10957 10958 11029
intro 11030
intro 11031
mp 121 1071 1071
intro 11033
intro 11034
mp 372 1071 11035
intro 11036
dne 11037
mp 121 11032 11038
intro 11039
mp 370 1071 1071
intro 11041
intro 11042
mp 372 1071 11043
intro 11044
dne 11045
mp 370 11040 11046
intro 11047
mp 373 1071 1071
intro 11049
intro 11050
mp 375 1071 11051
intro 11052
dne 11053
mp 373 11048 11054
intro 11055
mp 375 1071 4256
intro 11057
dne 11058
mp 331 11056 11059
intro 11060
mp 376 11061 1071
mp 10934 1071 11062
intro 11063
gen 11064
mp 378 1071 11065
intro 11066
dne 11067
intro 11068
gen 11069
mp 10861 10918 11070
gen 11071
mp 381 10844 11072
intro 11073
+ 6425 1
= 11075 69
imp 11076 89
all 11077
imp 11078 89
= 25 6425
imp 11080 89
all 11081
imp 11082 89
= 113 7267
imp 11084 89
all 11085
imp 11086 89
+ 7267 1
= 11088 5
imp 11089 89
all 11090
imp 11091 89
imp 11092 121
imp 11087 11093
spec 5880 6422 5881
spec 11094 59 11095
= 5 6422
imp 1767 121
spec 110 5 1071
spec 11098 6422 11099
= 1 6425
refl 6422
law 11102
subst 11101 6422 5 6448 11103
mp 11097 11100 11104
mp 11083 11096 11105
= 11088 148
imp 11107 89
all 11108
imp 11109 89
imp 331 11110
imp 8079 11111
= 147 1676
imp 11113 89
all 11114
imp 11115 89
imp 108 11116
imp 5930 11117
all 11118
= 1122 112
imp 11120 89
all 11121
imp 11122 89
= 1691 148
imp 11124 89
all 11125
imp 11126 89
imp 108 11127
imp 11123 11128
all 11129
all 11130
spec 157 5 1071
spec 11131 5 11132
spec 11119 51 11133
spec 11112 1 11134
mp 4291 11135 4293
mp 331 11136 1071
mp 11079 11106 11137
intro 11138
gen 11139
gen 11140
mp 359 11074 11141
intro 11142
= 976 432
imp 11144 89
all 11145
imp 11146 89
* 112 64
= 11148 69
spec 11145 64 1071
* 127 2259
= 11151 1
* 340 5
* 1676 17
= 11154 1091
refl 11153
law 11156
subst 11155 340 17 1071 11157
= 1 11154
spec 7786 1 7787
spec 7312 5 11160
subst 11159 11153 11148 11161 11157
subst 11152 11153 69 11158 11162
mp 11149 11150 11163
intro 11164
mp 11147 1071 11165
intro 11166
gen 11167
mp 343 1071 11168
intro 11169
dne 11170
intro 11171
gen 11172
gen 11173
gen 11174
mp 352 11143 11175
intro 11176
+ 8559 1
= 11178 69
imp 11179 89
all 11180
imp 11181 89
= 298 8559
imp 11183 89
all 11184
imp 11185 89
= 11178 5
imp 11187 89
all 11188
imp 11189 89
imp 11190 331
imp 11186 11191
spec 10899 8559 10900
spec 11192 59 11193
= 51 8559
= 51 1
imp 11196 331
spec 110 51 1071
spec 11197 8559 11198
= 1 8559
refl 8559
law 11201
subst 11200 8559 51 8574 11202
mp 11195 11199 11203
mp 11186 11194 11204
= 11178 148
imp 11206 89
all 11207
imp 11208 89
imp 331 11209
imp 572 11210
= 5949 1676
imp 11212 89
all 11213
imp 11214 89
imp 108 11215
imp 443 11216
all 11217
spec 5964 5 5965
spec 11218 51 11219
spec 11211 1 11220
mp 302 11221 1071
mp 331 11222 1071
mp 11182 11205 11223
intro 11224
intro 11225
gen 11226
gen 11227
mp 339 11177 11228
intro 11229
imp 97 326
spec 175 0 1071
spec 11231 1 11232
mp 97 11233 1376
gen 11234
mp 327 11230 11235
intro 11236
imp 1769 89
spec 209 5 8265
imp 371 363
spec 206 5 1071
spec 11240 1 11241
mp 200 11242 1071
mp 204 11239 11243
spec 11098 1 11099
subst 1769 1 5 1071 1771
mp 104 11245 11246
mp 108 1071 11247
intro 11248
mp 11238 11244 11249
intro 11250
gen 11251
gen 11252
mp 322 11237 11253
intro 11254
+ 9081 1
= 11256 148
imp 11257 89
all 11258
imp 11259 89
= 304 9081
imp 11261 89
all 11262
imp 11263 89
* 255 112
s 11265
+ 11266 1
= 11267 3920
imp 11268 89
all 11269
imp 11270 89
+ 3920 1
= 11272 5
imp 11273 89
all 11274
imp 11275 89
= 11267 5
imp 11277 89
all 11278
imp 11279 89
imp 11276 11280
imp 11271 11281
* 591 127
s 11283
+ 11284 1
= 11285 17
imp 11286 89
all 11287
imp 11288 89
= 11285 5
imp 11290 89
all 11291
imp 11292 89
imp 108 11293
imp 11289 11294
all 11295
spec 125 8379 1071
spec 11296 9090 11297
spec 11282 70 11298
+ 146 51
+ 11300 1
= 11301 9081
imp 11302 89
all 11303
imp 11304 89
= 304 11300
imp 11306 89
all 11307
imp 11308 89
+ 11265 51
= 11267 11310
imp 11311 89
all 11312
imp 11313 89
+ 11310 1
= 11315 5
imp 11316 89
all 11317
imp 11318 89
imp 11319 11280
imp 11314 11320
+ 148 51
spec 11296 11322 11297
spec 11321 9090 11323
= 8379 11322
= 303 1
imp 11326 11280
spec 110 8379 1071
spec 11327 11322 11328
= 1 11300
= 11300 1
spec 9272 51 9273
= 11300 1643
refl 11322
law 11334
subst 11333 148 7056 7811 11335
subst 11331 8606 8399 11332 11336
subst 11330 11322 8399 11337 11335
s 7056
+ 2648 51
= 1 11340
= 11340 1
+ 2648 0
s 11343
= 11344 193
add0 7056
law 11346
refl 8612
law 11348
subst 11345 8611 7056 11347 11349
addS 7056 0
law 11351
subst 11342 8612 11339 11350 11352
refl 8606
law 11354
subst 11341 8606 11339 11353 11355
= 303 193
refl 8379
law 11358
subst 11357 148 7056 7811 11359
subst 11326 11339 8606 11356 11360
subst 11326 8606 8399 11332 11361
subst 11326 8399 11322 11338 11362
mp 11325 11329 11363
mp 11309 11324 11364
+ 146 17
+ 11366 1
= 11367 9081
imp 11368 89
all 11369
imp 11370 89
= 11301 11366
imp 11372 89
all 11373
imp 11374 89
+ 11265 112
= 11315 11376
imp 11377 89
all 11378
imp 11379 89
+ 11376 1
= 11381 5
imp 11382 89
all 11383
imp 11384 89
imp 11385 11319
imp 11380 11386
+ 11283 51
+ 11388 1
= 11389 17
imp 11390 89
all 11391
imp 11392 89
= 11389 5
imp 11394 89
all 11395
imp 11396 89
imp 108 11397
imp 11393 11398
all 11399
+ 148 5
spec 125 11322 1071
spec 11400 11401 11402
spec 11387 9090 11403
= 147 146
imp 11405 89
all 11406
imp 11407 89
+ 11265 1
= 11409 11265
imp 11410 89
all 11411
imp 11412 89
+ 11265 5
= 11315 11414
imp 11415 89
all 11416
imp 11417 89
imp 331 11418
imp 11413 11419
+ 11283 1
= 11421 11283
imp 11422 89
all 11423
imp 11424 89
+ 11283 17
+ 11426 1
+ 11283 5
= 11427 11428
imp 11429 89
all 11430
imp 11431 89
imp 108 11432
imp 11425 11433
all 11434
* 598 255
+ 11436 1
= 11437 112
imp 11438 89
all 11439
imp 11440 89
+ 11436 17
+ 11442 1
= 11443 135
imp 11444 89
all 11445
imp 11446 89
imp 108 11447
imp 11441 11448
all 11449
all 11450
spec 144 148 1071
spec 11451 148 11452
spec 11435 51 11453
spec 11420 5 11454
spec 92 148 1071
mp 11408 11455 11456
mp 302 11457 1071
mp 11375 11404 11458
= 11401 9090
= 11366 1
imp 11461 11385
spec 110 11401 1071
spec 11462 9090 11463
= 1 9081
subst 11465 9090 9421 9571 9569
+ 7056 5
spec 9272 5 9273
= 11366 42
refl 11401
law 11470
subst 11469 148 7056 7811 11471
subst 11461 11467 9421 11468 11472
subst 11461 9421 9090 11466 11473
mp 11460 11464 11474
mp 11371 11459 11475
mp 11305 11365 11476
mp 11264 11299 11477
= 3894 127
imp 11479 89
all 11480
imp 11481 89
= 11272 1676
imp 11483 89
all 11484
imp 11485 89
imp 121 11486
imp 11482 11487
= 4089 255
imp 11489 89
all 11490
imp 11491 89
= 5586 1715
imp 11493 89
all 11494
imp 11495 89
imp 108 11496
imp 11492 11497
all 11498
= 3219 112
imp 11500 89
all 11501
imp 11502 89
= 5666 148
imp 11504 89
all 11505
imp 11506 89
imp 108 11507
imp 11503 11508
all 11509
all 11510
spec 157 382 1071
spec 11511 17 11512
spec 11499 5 11513
spec 11488 1 11514
mp 297 11515 1071
mp 108 11516 1071
mp 11260 11478 11517
intro 11518
intro 11519
intro 11520
gen 11521
gen 11522
gen 11523
gen 11524
mp 315 11255 11525
intro 11526
= 51 228
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 226 11532
imp 11533 89
= 51 247
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 245 11539
imp 11540 89
s 7574
+ 11542 1
= 11543 261
imp 11544 89
all 11545
imp 11546 89
+ 266 7574
= 51 11548
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 11547 11553
imp 11554 89
imp 11541 11555
imp 239 11556
all 11557
all 11558
imp 11534 89
imp 11559 11560
imp 11561 89
imp 11562 89
imp 11534 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
spec 288 51 1071
s 8559
= 220 11570
imp 11571 89
all 11572
imp 11573 89
* 1 11570
+ 11575 51
= 51 11576
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
imp 11574 11581
imp 11582 89
* 168 51
s 11584
= 7 11585
imp 11586 89
all 11587
imp 11588 89
* 1 11585
+ 11590 5
= 51 11591
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
imp 11589 11596
imp 11597 89
+ 11339 1
* 259 51
s 11600
= 11599 11601
imp 11602 89
all 11603
imp 11604 89
* 1 11601
+ 11606 7056
= 51 11607
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 11605 11612
imp 11613 89
imp 11598 11614
imp 239 11615
all 11616
all 11617
imp 11583 89
imp 11618 11619
imp 11620 89
imp 11621 89
imp 11583 11622
imp 11623 89
spec 11566 51 1071
+ 219 0
= 11626 11570
spec 11572 0 1071
= 11626 1
+ 51 51
= 1 11570
= 11570 1
= 1 11630
= 11630 1
+ 51 0
s 11635
= 11636 193
add0 51
law 11638
refl 11636
law 11640
subst 11637 11635 51 11639 11641
addS 51 0
law 11643
subst 11634 11636 219 11642 11644
refl 11630
law 11646
subst 11633 11630 219 11645 11647
= 11570 193
refl 11570
law 11650
subst 11649 8559 51 8574 11651
subst 11632 219 11630 11648 11652
subst 11631 11570 11630 11653 11651
+ 11630 0
add0 11630
law 11656
= 11626 1649
refl 11626
law 11659
subst 11658 219 11630 11648 11660
subst 11629 11655 11630 11657 11661
subst 11629 11630 11570 11654 11662
mp 11627 11628 11663
intro 11664
mp 11574 1071 11665
* 0 11570
+ 11667 51
= 51 11668
spec 11578 0 1071
= 1 11668
= 11668 1
+ 0 51
spec 3 51 1071
= 11668 1643
= 11667 1
* 0 11630
spec 49 11630 1071
= 11667 48
refl 11667
law 11680
subst 11679 11570 11630 11653 11681
subst 11676 11677 0 11678 11682
refl 11668
law 11684
subst 11675 11667 0 11683 11685
subst 11672 11673 51 11674 11686
subst 11671 11668 51 11687 11685
mp 11669 11670 11688
intro 11689
mp 11580 11666 11690
intro 11691
mp 11583 1071 11692
mp 11618 1071 4367
mp 11583 11694 11692
intro 11695
mp 11621 11693 11696
intro 11697
mp 11624 11625 11698
intro 11699
mp 11568 11569 11700
intro 11701
gen 11702
mp 291 11527 11703
intro 11704
+ 9000 1
= 11706 1646
imp 11707 89
all 11708
imp 11709 89
= 7146 18
imp 11711 89
all 11712
imp 11713 89
imp 11714 5877
all 11715
spec 166 5 1071
spec 11716 1 11717
spec 164 51 11718
= 169 1646
imp 11720 89
all 11721
imp 11722 89
= 11706 168
imp 11724 89
all 11725
imp 11726 89
+ 7429 1
= 11728 382
imp 11729 89
all 11730
imp 11731 89
= 11728 5
imp 11733 89
all 11734
imp 11735 89
imp 1368 11736
imp 11732 11737
+ 6601 1
= 11739 17
imp 11740 89
all 11741
imp 11742 89
= 11739 5
imp 11744 89
all 11745
imp 11746 89
imp 108 11747
imp 11743 11748
all 11749
spec 125 1646 1071
spec 11750 6 11751
spec 11738 1643 11752
= 1646 6
imp 9002 11736
spec 110 1646 1071
spec 11755 6 11756
subst 10793 6 6589 9017 10795
subst 9002 6589 6 11758 8999
mp 11754 11757 11759
mp 11727 11753 11760
= 7 1646
imp 11762 89
all 11763
imp 11764 89
= 739 168
imp 11766 89
all 11767
imp 11768 89
imp 186 1368
imp 11769 11770
spec 4354 193 4355
spec 11771 1643 11772
mp 173 11773 1071
= 193 1643
spec 1638 1643 1639
subst 1647 1643 298 1645 1663
subst 1637 298 1643 11777 1672
mp 11775 11776 11778
mp 11765 11774 11779
mp 11723 11761 11780
mp 11710 11719 11781
intro 11782
gen 11783
gen 11784
mp 218 11705 11785
intro 11786
spec 4354 1 4355
spec 1370 5 11788
spec 3155 1 3156
mp 108 11790 1071
mp 187 11791 1071
mp 186 11789 11792
mp 204 11793 1071
mp 4336 4337 11794
intro 11795
dne 11796
intro 11797
intro 11798
gen 11799
gen 11800
mp 215 11787 11801
intro 11802
mp 192 10531 1071
spec 295 1 1071
+ 292 5
= 11806 1
= 1 133
refl 135
law 11809
subst 11808 135 17 1071 11810
subst 6241 17 135 11811 6248
= 11806 128
+ 51 4080
+ 112 193
+ 127 6
= 1 11816
= 11816 1
+ 112 298
+ 127 6589
= 11820 1
+ 51 113
+ 51 3881
= 11823 298
spec 6826 1 6827
refl 11822
law 11826
subst 11824 113 4080 11825 11827
+ 127 298
+ 51 128
= 11829 11830
spec 6838 51 6839
spec 11831 1 11832
subst 11821 11822 11814 11828 11833
= 11816 128
refl 11815
law 11836
subst 11835 193 298 1672 11837
subst 11818 11819 11814 11834 11838
subst 11817 11815 11814 11839 11837
+ 7222 1
+ 6571 5
= 11842 1
+ 6571 1
= 11844 11830
spec 8434 112 8435
spec 11845 1 11846
subst 11843 11822 11814 11828 11847
= 11806 13
refl 739
law 11850
subst 11849 382 7222 7447 11851
subst 11807 11841 11814 11848 11852
subst 11807 11814 11815 11840 11853
subst 11813 193 5 9770 11854
subst 11807 135 17 11812 11855
mp 1361 11805 11856
intro 11857
mp 297 1071 11858
intro 11859
gen 11860
mp 196 11804 11861
intro 11862
dne 11863
mp 1364 1071 11864
intro 11865
= 112 1
= 112 113
= 1 7433
refl 9003
law 11870
subst 11869 9003 17 9397 11871
subst 11868 0 1 1772 11872
subst 11867 25 5 1071 11873
mp 37 1071 11874
intro 11875
dne 11876
mp 1364 1071 11877
intro 11878
mp 192 11866 11879
intro 11880
dne 11881
mp 1364 1071 11882
intro 11883
gen 11884
mp 107 1071 11885
intro 11886
dne 11887
intro 11888
intro 11889
gen 11890
gen 11891
mp 211 11803 11892
intro 11893
imp 186 89
= 8 168
imp 11896 89
all 11897
imp 11898 89
imp 11895 11899
all 11900
imp 206 11901
all 11902
imp 97 89
imp 11904 10865
all 11905
ind 206
mp 97 1071 1376
intro 11908
dne 11909
intro 11910
gen 11911
mp 11906 11907 11912
= 25 382
imp 11914 89
all 11915
imp 11916 89
spec 175 1 1071
spec 174 17 11918
imp 10926 447
spec 11920 1 1071
= 293 6
imp 11922 89
all 11923
imp 11924 89
imp 709 11925
spec 175 17 1071
spec 11926 1 11927
mp 121 11928 1071
subst 4351 193 5 9770 11929
mp 1364 1071 11930
intro 11931
mp 371 11921 11932
mp 363 11919 11933
subst 10922 193 5 9770 11934
mp 11917 1071 11935
intro 11936
gen 11937
mp 196 11804 11938
intro 11939
dne 11940
mp 11899 1071 11941
intro 11942
spec 97 6 1071
subst 10848 0 1 1772 11944
mp 11899 1071 11945
intro 11946
mp 192 11943 11947
intro 11948
dne 11949
intro 11950
gen 11951
intro 11952
gen 11953
mp 11903 11913 11954
mp 207 11894 11955
intro 11956
= 193 0
imp 11958 89
= 6 193
imp 11960 89
all 11961
imp 11962 89
imp 11959 11963
imp 198 11964
all 11965
imp 1385 89
= 0 193
imp 11968 89
all 11969
imp 11970 89
imp 11967 11971
ind 198
mp 1385 1071 1474
intro 11974
dne 11975
intro 11976
mp 11972 11973 11977
= 193 193
spec 11961 1 1071
refl 193
law 11981
mp 11979 11980 11982
intro 11983
intro 11984
intro 11985
gen 11986
mp 11966 11978 11987
mp 199 11957 11988
intro 11989
mp 186 11789 1071
spec 110 1 1071
spec 109 5 11992
subst 3184 5 1 1071 3186
mp 1769 11993 11994
mp 204 11991 11995
mp 4336 4337 11996
intro 11997
intro 11998
gen 11999
gen 12000
mp 190 11990 12001
intro 12002
nz 1
law 12004
+ 5 193
= 12006 1651
+ 1 6
= 12008 1649
= 6 0
imp 12009 12010
+ 1 168
= 12012 13
= 168 5
imp 12013 12014
all 12015
spec 46 193 1071
spec 12016 0 12017
spec 12011 5 12018
+ 17 6
= 12020 1
= 1 9003
refl 1651
law 12023
subst 12022 1651 5 9007 12024
subst 8982 5 1651 12025 1071
+ 17 6589
= 12027 1
+ 17 298
= 12029 8992
spec 6679 51 6680
spec 12030 1 12031
subst 12028 7913 8979 8990 12032
= 12020 25
refl 12006
law 12035
subst 12034 193 298 1672 12036
subst 12021 7912 8979 12033 12037
subst 12021 8979 7 9022 12038
subst 12021 7 1651 12026 12039
mp 12007 12019 12040
mp 11958 12005 12041
mp 89 1071 12042
intro 12043
gen 12044
mp 179 1071 12045
intro 12046
dne 12047
intro 12048
gen 12049
mp 182 12003 12050
intro 12051
spec 11767 1 1071
+ 382 5
= 12054 193
= 1 135
refl 25
law 12057
subst 12056 25 5 1071 12058
subst 3184 5 25 12059 3186
= 12054 1
+ 51 42
s 25
s 135
= 1 12064
= 12064 1
+ 42 51
+ 5 112
+ 12068 51
= 12069 1
+ 1 8983
spec 7914 17 7916
+ 1 9000
+ 5 7429
= 12074 8
refl 12073
law 12076
subst 12075 9000 8983 9392 12077
+ 12068 1
= 12079 6677
spec 22 17 6371
spec 12080 51 12081
subst 12070 12073 12071 12078 12082
subst 12070 12071 12062 12072 12083
s 42
= 1 12069
+ 42 0
s 12087
+ 12068 0
s 12089
= 12090 193
add0 42
law 12092
refl 12088
law 12094
subst 12091 12087 42 12093 12095
addS 42 0
law 12097
subst 12070 12088 12085 12096 12098
refl 12067
law 12100
subst 12086 12067 12085 12099 12101
= 12064 193
spec 4081 1 4082
refl 12063
law 12105
subst 12103 25 42 12104 12106
subst 12066 12085 12067 12102 12107
subst 12066 12067 12062 12084 12108
subst 12065 12063 12062 12109 12106
+ 7222 5
= 12111 1
+ 51 135
= 12113 298
refl 8992
law 12115
subst 12114 25 42 12104 12116
= 11841 11822
spec 8434 17 8435
spec 12118 1 12119
subst 12112 8992 12062 12117 12120
= 12054 13
refl 169
law 12123
subst 12122 168 8983 9407 12124
subst 12061 8991 12062 12121 12125
subst 12061 12062 12063 12110 12126
subst 12055 25 5 12060 12127
mp 170 12053 12128
intro 12129
mp 11769 1071 12130
intro 12131
gen 12132
mp 107 1071 12133
intro 12134
dne 12135
intro 12136
gen 12137
gen 12138
mp 176 12052 12139
intro 12140
spec 130 1 1071
+ 113 5
= 12143 18
= 7146 113
= 3881 112
imp 12145 12146
= 3738 8
= 3737 5
imp 12148 12149
all 12150
spec 40 113 1071
spec 12151 17 12152
spec 12147 5 12153
+ 3881 17
= 12155 1
+ 1 12068
+ 133 5
= 1 12158
= 12158 1
+ 17 127
+ 12161 5
= 12162 1
+ 5 4080
spec 32 112 6695
+ 17 3881
= 12166 25
refl 6677
law 12168
subst 12167 113 4080 11825 12169
+ 12161 1
+ 17 128
= 12171 12172
spec 6328 112 6329
spec 12173 1 12174
subst 12163 6677 12164 12170 12175
subst 12163 12164 12157 12165 12176
= 12158 13
spec 6826 5 6827
refl 159
law 12180
subst 12178 135 12068 12179 12181
subst 12160 12079 12157 12177 12182
subst 12159 159 12157 12183 12181
+ 4080 5
+ 5 127
+ 12186 17
= 12187 1
+ 1 135
+ 5 133
= 12190 8
refl 12189
law 12192
subst 12191 135 12068 12179 12193
+ 12186 1
= 12195 6847
spec 22 112 6371
spec 12196 5 12197
subst 12188 12189 12157 12194 12198
= 12155 42
refl 12143
law 12201
subst 12200 113 4080 11825 12202
subst 12156 12185 12157 12199 12203
subst 12156 12157 159 12184 12204
subst 12156 159 18 1071 12205
mp 12144 12154 12206
mp 114 12142 12207
intro 12208
mp 132 1071 12209
intro 12210
gen 12211
mp 162 1071 12212
intro 12213
dne 12214
intro 12215
gen 12216
gen 12217
gen 12218
mp 167 12141 12219
intro 12220
= 11409 146
imp 12222 89
all 12223
imp 12224 89
= 11421 11265
imp 12226 89
all 12227
imp 12228 89
+ 7056 976
+ 11265 12230
= 12231 146
spec 12227 12230 1071
+ 2648 64
+ 11283 12234
= 12235 7570
= 1 6210
refl 554
law 12238
subst 12237 554 127 1071 12239
subst 5152 127 554 12240 5154
* 6210 5
+ 2648 12242
+ 11283 12243
* 6210 1
= 12244 12245
= 1 3881
refl 113
law 12248
subst 12247 113 17 1071 12249
subst 6241 17 113 12250 6248
= 12244 1
+ 7056 871
+ 6254 12253
+ 64 12254
* 554 113
* 6210 3881
= 1 12257
= 12257 1
+ 5 255
* 12260 4080
+ 17 591
* 12262 12186
= 12263 1
+ 64 7056
+ 6254 871
+ 12265 12266
+ 2259 2648
+ 2268 2553
+ 12268 12269
= 12270 1
+ 7056 12266
+ 64 12272
+ 2648 12269
+ 2259 12274
= 12275 7097
+ 2648 6298
+ 2268 8419
= 12277 12278
spec 9451 6254 9452
spec 12279 871 12280
refl 12273
law 12282
subst 12276 12272 12254 12281 12283
+ 12268 1
+ 2259 8419
= 12285 12286
spec 7213 7056 7214
spec 12287 12266 12288
subst 12271 12273 12255 12284 12289
* 5 4080
* 255 4080
+ 12291 12292
* 17 12186
* 591 12186
+ 12294 12295
= 12296 1
+ 12265 12292
+ 12268 12295
= 12299 12285
= 12295 1
+ 1173 11265
+ 1723 11283
= 12303 1
+ 6254 11265
+ 2268 11283
= 12306 6298
spec 6911 112 6912
refl 12305
law 12309
subst 12307 11265 871 12308 12310
+ 1 11283
= 12303 12312
refl 12302
law 12314
subst 12313 1173 6254 6913 12315
subst 12304 12305 12266 12311 12316
* 591 8
+ 1723 1317
= 12318 12319
* 598 8
+ 2289 1586
= 12321 12322
all 12323
spec 74 255 1071
spec 12324 1 12325
spec 12320 112 12326
subst 12301 12302 12266 12317 12327
refl 12298
law 12329
subst 12300 12292 12266 12328 12330
+ 1 12295
= 12296 12332
= 12294 1
+ 59 7056
+ 69 2648
= 12336 9271
refl 12335
law 12338
subst 12337 59 64 8479 12339
spec 6439 1 6440
spec 72 112 12341
subst 12334 12335 12265 12340 12342
refl 12293
law 12344
subst 12333 12291 12265 12343 12345
subst 12297 12298 12267 12331 12346
* 12262 1
+ 70 1317
= 12348 12349
* 135 1
+ 340 59
= 12351 12352
all 12353
spec 80 5 1071
spec 12354 255 12355
spec 12350 4080 12356
subst 12264 12293 12267 12347 12357
subst 12264 12267 12255 12290 12358
* 12260 113
* 12262 3881
= 12361 12348
refl 12360
law 12363
subst 12362 113 4080 11825 12364
* 1 3881
= 12257 12366
spec 6533 5 6534
refl 12256
law 12369
subst 12367 554 12260 12368 12370
subst 12259 12360 12261 12365 12371
subst 12259 12261 12255 12359 12372
subst 12258 12256 12255 12373 12370
+ 6254 7056
+ 64 12375
+ 871 12376
+ 2268 2648
+ 2259 12378
+ 2553 12379
= 12380 1
+ 871 12375
+ 64 12382
+ 2553 12378
+ 2259 12384
= 12385 7097
= 12384 1
+ 871 7056
+ 6254 12388
+ 2553 2648
+ 2268 12390
= 12391 6298
+ 2553 1
+ 1 2553
= 12393 12394
spec 15 871 1071
spec 12395 7056 12396
refl 12389
law 12398
subst 12392 12388 12253 12397 12399
+ 2553 6298
+ 2268 12393
= 12401 12402
+ 2583 8
+ 2583 1
+ 5 12405
= 12404 12406
all 12407
spec 34 871 1071
spec 12408 6254 12409
spec 12403 7056 12410
subst 12387 12389 12254 12400 12411
refl 12383
law 12413
subst 12386 12382 12254 12412 12414
+ 2553 7097
+ 2259 12393
= 12416 12417
spec 12408 64 12409
spec 12418 12375 12419
subst 12381 12383 12255 12415 12420
* 554 1
+ 7056 12422
+ 871 12423
+ 2553 12243
= 12425 12393
= 12243 1
+ 64 6254
+ 7056 12428
+ 2259 2268
+ 2648 12430
= 12431 1
+ 7056 6254
+ 64 12433
+ 2648 2268
+ 2259 12435
= 12436 7097
spec 9272 6254 9273
refl 12434
law 12439
subst 12437 12433 12375 12438 12440
+ 2648 7097
= 12442 12286
spec 9451 64 9452
spec 12443 6254 12444
subst 12432 12434 12376 12441 12445
= 12243 8419
= 12242 1
* 12260 1
* 12262 5
= 12450 1
+ 59 1173
+ 69 1723
= 12453 1
+ 64 1173
+ 2259 1723
= 12456 7097
refl 12455
law 12458
subst 12457 1173 6254 6913 12459
= 12453 6917
refl 12452
law 12462
subst 12461 59 64 8479 12463
subst 12454 12455 12428 12460 12464
spec 12350 1 12356
subst 12451 12452 12428 12465 12466
= 12242 64
refl 12422
law 12469
subst 12468 554 12260 12368 12470
subst 12448 12449 12428 12467 12471
refl 12423
law 12473
subst 12447 12422 12428 12472 12474
subst 12427 12429 12376 12446 12475
refl 12424
law 12477
subst 12426 12423 12376 12476 12478
+ 1 12243
= 12244 12480
+ 11265 12423
refl 12482
law 12483
subst 12481 11265 871 12308 12484
subst 12252 12424 12377 12479 12485
subst 12252 12377 12255 12421 12486
subst 12252 12255 12256 12374 12487
subst 12246 113 17 12251 12488
subst 12236 554 127 12241 12489
mp 12232 12233 12490
intro 12491
mp 12229 1071 12492
intro 12493
gen 12494
mp 116 1071 12495
intro 12496
dne 12497
mp 12225 1071 12498
intro 12499
gen 12500
mp 131 1071 12501
intro 12502
dne 12503
intro 12504
intro 12505
gen 12506
gen 12507
gen 12508
gen 12509
mp 158 12221 12510
intro 12511
+ 255 112
+ 12513 1
= 12514 133
imp 12515 89
all 12516
imp 12517 89
+ 591 127
+ 12519 1
= 12520 12513
imp 12521 89
all 12522
imp 12523 89
+ 12513 8
= 12525 133
spec 12522 8 1071
+ 12519 18
= 12528 4080
+ 6210 1
= 12528 12530
= 12528 1
+ 112 255
+ 5 12533
+ 1 12534
+ 554 113
+ 6210 3881
= 1 12537
= 12537 1
+ 12260 4080
+ 12262 12186
= 12541 1
+ 1 12533
+ 5 12543
spec 32 12533 6695
+ 255 4080
+ 5 12546
+ 591 12186
+ 17 12548
= 12549 25
= 12548 1
+ 1 12513
+ 5 12519
= 12553 8
spec 6533 112 6534
refl 12552
law 12556
subst 12554 12513 12533 12555 12557
+ 591 8
+ 5 1271
= 12559 12560
+ 598 8
+ 5 1540
= 12562 12563
all 12564
spec 34 255 1071
spec 12565 1 12566
spec 12561 112 12567
subst 12551 12552 12543 12558 12568
refl 12547
law 12570
subst 12550 12546 12543 12569 12571
+ 12262 1
+ 17 1271
= 12573 12574
spec 6328 255 6329
spec 12575 4080 12576
subst 12542 12547 12544 12572 12577
subst 12542 12544 12535 12545 12578
+ 12260 113
+ 12262 3881
= 12581 12573
refl 12580
law 12583
subst 12582 113 4080 11825 12584
+ 1 3881
= 12537 12586
refl 12536
law 12588
subst 12587 554 12260 12368 12589
subst 12539 12580 12540 12585 12590
subst 12539 12540 12535 12579 12591
subst 12538 12536 12535 12592 12589
+ 12533 13
+ 127 591
+ 12595 6380
= 12596 1
+ 1 12260
+ 112 12598
+ 5 12262
+ 127 12600
= 12601 1
+ 112 12260
+ 1 12603
+ 127 12262
+ 5 12605
= 12606 8
+ 127 25
= 12608 12172
spec 6838 5 6839
spec 12609 255 12610
refl 12604
law 12612
subst 12607 12603 12534 12611 12613
spec 6848 12260 6849
subst 12602 12604 12535 12614 12615
+ 255 13
+ 112 12617
+ 591 6380
+ 127 12619
= 12620 128
= 12619 1
+ 1 554
+ 5 6210
= 12624 8
refl 12623
law 12626
subst 12625 554 12260 12368 12627
spec 12561 5 12567
subst 12622 12623 12598 12628 12629
refl 12618
law 12631
subst 12621 12617 12598 12630 12632
+ 12595 1
+ 127 1271
= 12634 12635
+ 554 1
= 12637 6835
all 12638
spec 23 112 1071
spec 12639 255 12640
spec 12636 13 12641
subst 12597 12618 12599 12633 12642
subst 12597 12599 12535 12616 12643
+ 12533 8
+ 12595 18
= 12646 12634
refl 12645
law 12648
subst 12647 8 13 6637 12649
+ 1 18
= 12528 12651
refl 12525
law 12653
subst 12652 12513 12533 12555 12654
subst 12532 12645 12594 12650 12655
subst 12532 12594 12535 12644 12656
subst 12532 12535 12536 12593 12657
subst 12531 113 17 12251 12658
subst 12529 554 127 12241 12659
mp 12526 12527 12660
intro 12661
mp 12524 1071 12662
intro 12663
gen 12664
mp 116 1071 12665
intro 12666
dne 12667
mp 12518 1071 12668
intro 12669
gen 12670
mp 131 1071 12671
intro 12672
dne 12673
intro 12674
intro 12675
gen 12676
gen 12677
gen 12678
gen 12679
mp 145 12512 12680
intro 12681
= 6846 17
spec 11121 8 1071
+ 255 18
= 12685 1
= 12685 13
= 1 3737
subst 12688 3881 112 1071 3888
subst 2324 112 3881 12689 2326
+ 1 12186
+ 3737 5
= 1 12692
= 12692 1
+ 4077 5
= 12695 1
+ 5 5186
spec 32 127 6695
+ 17 554
= 12699 25
spec 6602 1 6603
refl 6847
law 12702
subst 12700 128 5186 12701 12703
+ 4077 1
+ 17 1122
= 12705 12706
spec 6328 127 6329
spec 12707 1 12708
subst 12696 6847 12697 12704 12709
subst 12696 12697 12691 12698 12710
= 12692 13
spec 6602 5 6603
refl 7146
law 12714
subst 12712 3881 12186 12713 12715
subst 12694 12195 12691 12711 12716
subst 12693 7146 12691 12717 12715
+ 127 13
+ 255 6380
= 12720 1
+ 5 3737
= 12722 8
refl 12586
law 12724
subst 12723 3881 12186 12713 12725
all 12561
spec 34 127 1071
spec 12727 1 12728
spec 6837 5 12729
subst 12721 12586 12691 12726 12730
= 12685 1122
refl 6846
law 12733
subst 12732 8 13 6637 12734
subst 12686 12719 12691 12731 12735
subst 12686 12691 7146 12718 12736
subst 12687 3881 112 12690 12737
subst 12686 113 17 12251 12738
mp 12683 12684 12739
intro 12740
mp 11123 1071 12741
intro 12742
gen 12743
mp 116 1071 12744
intro 12745
dne 12746
mp 5877 1071 12747
intro 12748
gen 12749
mp 116 1071 12750
intro 12751
dne 12752
intro 12753
intro 12754
gen 12755
gen 12756
gen 12757
mp 126 12682 12758
intro 12759
= 1651 1
spec 106 0 1071
= 9003 1
subst 12763 5 1 1071 9007
mp 12761 12762 12764
intro 12765
intro 12766
gen 12767
gen 12768
mp 111 12760 12769
intro 12770
= 1643 193
spec 100 51 1071
= 1 6
subst 12774 193 298 1672 11982
subst 1648 298 193 12775 1645
mp 12772 12773 12776
intro 12777
gen 12778
mp 103 12771 12779
intro 12780
spec 95 1 1071
spec 3 1 1071
mp 3 12782 12783
intro 12784
gen 12785
mp 98 12781 12786
intro 12787
= 1649 1
spec 90 0 1071
mp 12789 12790 1655
intro 12791
gen 12792
mp 93 12788 12793
intro 12794
* 69 193
* 5 193
* 17 12797
= 12796 12798
imp 84 12799
all 12800
* 59 0
* 1 0
* 5 12803
= 12802 12804
ind 84
* 69 0
= 12807 1
* 5 0
* 17 0
= 12810 70
= 1 12809
mul0 1
law 12813
refl 12803
law 12815
subst 12812 12803 0 12814 12816
refl 12809
law 12818
subst 12811 0 12803 12817 12819
= 1 12810
mul0 5
law 12822
subst 12821 12809 0 12823 12819
subst 1760 12809 12804 12820 12824
mul0 59
law 12826
subst 12808 0 12804 12825 12827
mp 12805 12806 12828
* 432 6
= 12830 1
+ 82 69
* 432 5
+ 12833 432
= 12834 1
+ 83 69
+ 9692 432
= 12837 1
+ 59 5
* 17 12839
+ 69 17
* 112 12841
= 12842 340
* 17 6
= 1 12844
mulS 5 1
law 12846
refl 12797
law 12848
subst 12845 12797 12839 12847 12849
refl 12840
law 12851
subst 12843 12839 12797 12850 12852
= 1 12842
+ 69 1
* 112 12855
+ 9692 340
= 12856 12857
spec 7280 59 7281
spec 12858 5 12859
subst 12854 12840 12836 12860 12852
subst 12838 12840 12798 12853 12861
= 12834 8784
refl 12832
law 12864
subst 12863 82 83 1071 12865
subst 12835 12836 12798 12862 12866
mulS 69 1
law 12868
subst 12831 12832 12798 12867 12869
intro 12870
gen 12871
mp 12801 12829 12872
gen 12873
gen 12874
mp 87 12795 12875
intro 12876
+ 112 17
* 12878 5
= 12879 1
* 1 18
* 5 12878
= 12882 1
+ 1091 64
+ 7056 2259
= 12885 1
+ 70 64
+ 148 2259
+ 148 1
= 12888 12889
spec 66 1 1071
spec 65 5 12891
refl 12887
law 12893
subst 12890 64 59 12892 12894
+ 1 2259
= 12885 12896
spec 65 17 12891
refl 12884
law 12899
subst 12897 1091 70 12898 12900
subst 12886 12887 77 12895 12901
* 5 113
+ 7056 59
= 12903 12904
spec 73 17 6476
spec 12905 5 12906
subst 12883 12884 77 12902 12907
* 12878 1
* 1 12878
= 12909 12910
spec 66 18 1071
spec 12911 1 12912
subst 12880 12881 77 12908 12913
gen 12914
gen 12915
gen 12916
mp 81 12877 12917
intro 12918
* 17 12006
* 17 193
+ 69 12921
= 12920 12922
imp 72 12923
all 12924
* 5 1649
+ 59 12809
= 12926 12927
ind 72
* 17 1651
= 12930 1
= 69 1
+ 59 0
+ 69 0
= 12934 12855
refl 12933
law 12936
subst 12935 0 12809 12824 12937
= 1 12934
add0 59
law 12940
subst 12939 12933 59 12941 12937
subst 12932 12933 12927 12938 12942
= 12930 70
refl 12926
law 12945
subst 12944 1649 1 1655 12946
subst 12931 59 12927 12943 12947
mp 12928 12929 12948
* 112 12020
= 12950 1
* 17 9
s 18
* 112 12953
= 12954 1
+ 68 17
* 112 18
+ 12957 112
= 12958 1
+ 71 17
+ 432 148
+ 12961 112
= 12962 1
+ 70 17
+ 69 12964
+ 148 112
+ 432 12966
+ 432 1
= 12967 12968
* 112 6
= 1 12970
mulS 17 1
law 12972
refl 12921
law 12974
subst 12971 12921 12964 12973 12975
refl 12965
law 12977
subst 12969 12964 12921 12976 12978
+ 12961 1
+ 432 12889
= 12980 12981
+ 7051 5
+ 12983 1
+ 7051 8
= 12984 12985
all 12986
spec 23 69 1071
spec 12987 70 12988
spec 12982 17 12989
subst 12963 12965 12922 12979 12990
= 12958 4080
refl 12956
law 12993
subst 12992 68 71 1071 12994
subst 12959 12960 12922 12991 12995
mulS 17 8
law 12997
subst 12955 12956 12922 12996 12998
= 12950 340
addS 5 1
law 13001
refl 12920
law 13003
subst 13000 12006 9 13002 13004
subst 12951 12952 12922 12999 13005
intro 13006
gen 13007
mp 12925 12949 13008
gen 13009
gen 13010
mp 75 12919 13011
intro 13012
= 12797 10555
imp 65 13014
all 13015
= 12803 48
ind 65
= 12809 1
* 0 5
= 1 13020
spec 49 1 1071
refl 48
law 13023
subst 13021 48 0 13022 13024
subst 13019 0 48 13025 12814
mp 13017 13018 13026
= 12844 1
= 12841 1
+ 64 5
* 6 17
= 1 13031
spec 62 1 1071
spec 61 5 13033
refl 10555
law 13035
subst 13032 10555 13030 13034 13036
= 12841 42
refl 12839
law 13039
subst 13038 59 64 1071 13040
subst 13029 13030 10555 13037 13041
subst 13028 12839 10555 13042 12847
intro 13043
gen 13044
mp 13016 13027 13045
gen 13046
mp 67 13013 13047
intro 13048
* 6 193
+ 12797 193
= 13050 13051
imp 61 13052
all 13053
+ 12803 0
= 10674 13055
ind 61
= 10678 1
+ 12809 0
= 1 13059
add0 12803
law 13061
refl 13055
law 13063
subst 13060 13055 12803 13062 13064
subst 1760 12803 13055 13065 12817
subst 13058 0 13055 13066 10682
mp 13056 13057 13067
* 168 6
= 13069 1
+ 9236 168
= 13071 1
+ 60 6
+ 69 5
+ 13074 168
= 13075 1
+ 60 5
s 13077
+ 13074 17
s 13079
= 13080 1
+ 12839 1
s 13082
+ 12841 5
s 13084
= 13085 1
+ 12839 193
+ 12841 6
= 13088 12008
refl 13087
law 13090
subst 13089 12839 12797 12850 13091
= 1 13088
addS 12839 1
law 13094
subst 13093 13087 13083 13095 13091
subst 13086 13087 13051 13092 13096
= 13080 193
+ 13074 1
+ 12855 5
= 13099 13100
+ 524 1
+ 12968 5
= 13102 13103
all 13104
spec 29 59 1071
spec 13105 1 13106
spec 13101 5 13107
refl 13078
law 13109
subst 13098 13077 13082 13108 13110
subst 13081 13083 13051 13097 13111
addS 60 5
law 13113
subst 13076 13078 13051 13112 13114
= 13071 12012
subst 13116 58 60 1071 10802
subst 13072 13073 13051 13115 13117
mulS 6 1
law 13119
subst 13070 10800 13051 13118 13120
intro 13121
gen 13122
mp 13054 13068 13123
gen 13124
mp 63 13049 13125
intro 13126
* 51 193
= 13128 193
imp 56 13129
all 13130
* 51 0
= 13132 0
ind 56
mul0 51
law 13135
mp 13133 13134 13136
* 51 6
= 13138 1
+ 55 51
+ 221 51
= 13141 1
+ 55 0
s 13143
+ 221 0
s 13145
= 13146 1
subst 1665 55 1 1071 1667
= 13146 193
add0 55
law 13150
refl 13144
law 13152
subst 13149 13143 55 13151 13153
subst 13147 1633 193 13148 13154
addS 55 0
law 13156
subst 13142 13144 193 13155 13157
mulS 51 1
law 13159
subst 13139 13140 193 13158 13160
intro 13161
gen 13162
mp 13131 13137 13163
mp 57 13127 13164
intro 13165
= 6422 1
+ 12803 1
+ 12809 5
= 13169 1
= 13169 13
refl 13168
law 13172
subst 13171 12803 0 12814 13173
subst 13170 2 1 12783 13174
mulS 1 0
law 13176
subst 13167 13168 1 13175 13177
gen 13178
mp 54 13166 13179
intro 13180
* 0 193
= 13182 0
imp 49 13183
all 13184
* 0 0
= 13186 0
ind 49
mul0 0
law 13189
mp 13187 13188 13190
* 0 6
= 13192 1
+ 48 0
+ 13020 0
= 13195 1
add0 48
law 13197
subst 13196 48 0 1071 13198
mulS 0 1
law 13200
subst 13193 13194 0 13199 13201
intro 13202
gen 13203
mp 13185 13191 13204
mp 50 13181 13205
intro 13206
= 113 25
imp 13208 5183
= 128 8
= 127 5
imp 13210 13211
all 13212
spec 40 17 1071
spec 13213 5 13214
spec 13209 1 13215
= 135 1
= 12068 1
spec 14 5 1644
subst 13218 13 8 13219 1071
subst 13217 42 8 13220 12104
mp 36 13216 13221
intro 13222
gen 13223
gen 13224
gen 13225
mp 47 13207 13226
intro 13227
+ 17 193
= 13229 12006
imp 13230 37
imp 38 13231
all 13232
= 1651 1649
imp 13234 104
ind 38
subst 12763 1649 1 1655 1071
subst 1767 1651 1 13237 12025
intro 13238
mp 13235 13236 13239
= 12063 9
inj 25 8
law 13242
+ 112 6
= 13244 1
subst 13245 12006 9 13002 1071
= 1 13244
addS 17 1
law 13248
refl 13229
law 13250
subst 13247 13229 12063 13249 13251
subst 12066 13229 9 13246 13252
mp 13241 13243 13253
mp 36 1071 13254
intro 13255
intro 13256
gen 13257
mp 13233 13240 13258
gen 13259
gen 13260
mp 41 13228 13261
intro 13262
+ 112 18
= 13264 1
+ 12878 5
= 13266 1
+ 6380 1
+ 17 112
+ 13269 1
= 13270 7124
spec 6328 17 6329
spec 13271 1 13272
= 13266 13
spec 4081 5 4082
refl 19
law 13276
subst 13274 18 6380 13275 13277
subst 13267 13268 31 13273 13278
= 1 13266
+ 12878 1
= 13281 7123
spec 7148 5 7149
spec 13282 1 13283
subst 13280 19 20 13284 13277
subst 13265 19 31 13279 13285
gen 13286
gen 13287
gen 13288
mp 35 13263 13289
intro 13290
+ 17 13
+ 135 17
= 1 13293
spec 7148 1 7149
spec 6327 5 13295
refl 26
law 13297
subst 13294 26 13292 13296 13298
= 13264 113
refl 20
law 13301
subst 13300 8 13 6637 13302
subst 13265 13292 26 13299 13303
subst 13267 20 26 13304 13284
gen 13305
gen 13306
gen 13307
mp 30 13291 13308
intro 13309
+ 18 193
+ 17 12006
= 13311 13312
imp 21 13313
all 13314
+ 8 0
+ 5 1649
= 13316 13317
ind 21
+ 18 0
= 13320 1
= 18 25
= 1 1651
refl 1649
law 13324
subst 13323 1649 1 1655 13325
refl 8
law 13327
subst 13322 1 1649 13326 13328
add0 8
law 13330
subst 13321 8 13317 13329 13331
mp 13318 13319 13332
+ 12878 6
= 13334 1
s 19
s 13266
= 13337 1
s 20
s 13264
= 13340 1
+ 17 9
+ 112 12953
= 13343 113
= 1 12020
subst 13345 12006 9 13002 12036
refl 13342
law 13347
subst 13344 9 12006 13346 13348
= 1 13343
addS 17 8
law 13351
subst 13350 13342 13339 13352 13348
subst 13341 13342 13312 13349 13353
= 13337 193
refl 13336
law 13356
subst 13355 19 20 1071 13357
subst 13338 13339 13312 13354 13358
addS 18 1
law 13360
subst 13335 13336 13312 13359 13361
intro 13362
gen 13363
mp 13315 13333 13364
gen 13365
gen 13366
mp 24 13310 13367
intro 13368
= 12006 8974
imp 14 13370
all 13371
= 1649 2
ind 14
+ 0 5
= 1 13375
refl 2
law 13377
subst 13376 2 1 12783 13378
subst 12761 1 2 13379 1655
mp 13373 13374 13380
= 12953 1
s 13
= 1 8977
spec 11 1 1071
spec 10 5 13385
subst 13384 8974 13383 13386 9028
= 12953 193
refl 9
law 13389
subst 13388 8 13 1071 13390
subst 13382 13383 8974 13387 13391
subst 12021 9 8974 13392 13002
intro 13393
gen 13394
mp 13372 13381 13395
gen 13396
mp 16 13369 13397
intro 13398
+ 6 193
s 12006
= 13400 13401
imp 10 13402
all 13403
+ 193 0
= 13405 1650
ind 10
+ 6 0
= 13408 1
subst 11960 1 1649 13326 11982
add0 193
law 13411
subst 13409 193 1650 13410 13412
mp 13406 13407 13413
+ 168 6
= 13415 1
s 7
s 8980
= 13418 1
s 9
s 12953
= 13421 193
refl 13420
law 13423
subst 13422 9 12006 13346 13424
= 13418 193
refl 13417
law 13427
subst 13426 7 9 1071 13428
subst 13419 13420 13401 13425 13429
addS 6 1
law 13431
subst 13416 13417 13401 13430 13432
intro 13433
gen 13434
mp 13404 13414 13435
gen 13436
mp 12 13399 13437
intro 13438
+ 0 193
= 13440 193
imp 3 13441
all 13442
+ 0 0
= 13444 0
ind 3
add0 0
law 13447
mp 13445 13446 13448
+ 0 6
= 13450 1
s 2
s 13375
= 13453 193
refl 13452
law 13455
subst 13454 2 1 1071 13456
addS 0 1
law 13458
subst 13451 13452 193 13457 13459
intro 13460
gen 13461
mp 13443 13449 13462
mp 4 13439 13463"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((n4 * n2) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n2)) → False)))))))))) :=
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
