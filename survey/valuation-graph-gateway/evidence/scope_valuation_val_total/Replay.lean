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
  peanis_table% "v n4
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 10 3
imp 9 11
v n2
= 13 3
imp 14 11
s 4
+ 16 1
* 4 10
s 18
= 17 19
imp 20 6
all 21
imp 22 6
* 1 19
+ 24 4
= 13 25
imp 26 6
all 27
imp 28 6
imp 29 6
imp 23 30
imp 31 6
s 13
+ 33 1
v n7
= 34 35
imp 36 6
all 37
imp 38 6
s 10
+ 40 1
v n3
* 33 42
s 43
= 41 44
imp 45 6
all 46
imp 47 6
* 1 44
+ 49 10
= 0 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 48 55
imp 56 6
v n9
* 10 58
s 59
+ 60 1
s 33
* 62 42
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 1 64
+ 69 59
= 0 70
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
s 42
+ 82 1
v n5
s 84
* 85 10
s 86
= 83 87
imp 88 6
all 89
imp 90 6
* 1 87
+ 92 42
= 13 93
imp 94 6
all 95
imp 96 6
imp 97 6
imp 91 98
imp 99 6
imp 100 6
imp 81 101
imp 102 6
imp 103 6
imp 32 104
imp 105 6
imp 106 6
all 107
imp 108 6
imp 109 6
all 110
imp 111 6
* 1 10
= 113 42
imp 114 6
imp 112 115
imp 116 6
imp 117 6
all 118
imp 119 6
= 17 0
imp 121 6
all 122
imp 123 6
imp 14 6
* 0 1
= 126 10
imp 127 6
all 128
imp 129 6
imp 130 6
imp 125 131
imp 124 132
imp 133 6
imp 120 134
imp 135 6
imp 136 6
imp 15 137
imp 138 6
imp 139 6
imp 12 140
imp 141 6
imp 142 6
all 143
imp 144 6
imp 145 6
all 146
imp 147 6
all 148
all 149"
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
+ 255 1
= 1001 51
imp 1002 89
all 1003
imp 1004 89
imp 1005 910
v n10
* 5 1007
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
imp 1037 965
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
= 220 255
imp 1043 89
all 1044
imp 1045 89
* 255 1
= 1047 5
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 975 1052
imp 1046 1053
imp 1054 89
imp 1042 1055
imp 1056 89
imp 1057 89
imp 913 1058
imp 1059 89
imp 1060 89
imp 1006 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
hyp
spec 999 5 1070
spec 1069 1 1071
= 112 0
imp 1073 910
= 64 127
imp 1075 89
imp 1037 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1073 89
imp 1082 1052
imp 1046 1083
imp 1084 89
imp 1081 1085
imp 1086 89
imp 1087 89
imp 1074 1088
imp 1089 89
imp 1090 89
imp 1006 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
+ 591 1
= 1100 51
imp 1101 89
all 1102
imp 1103 89
imp 1104 910
= 127 0
imp 1106 910
v n11
* 5 1108
s 1109
+ 1110 1
= 1111 261
imp 1112 89
all 1113
imp 1114 89
+ 266 1109
= 127 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1115 1121
imp 1122 89
imp 254 1123
imp 917 1124
all 1125
all 1126
imp 1127 952
imp 1128 89
imp 1129 89
imp 235 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
= 64 255
imp 1139 89
imp 1138 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
= 220 591
imp 1146 89
all 1147
imp 1148 89
imp 1106 89
* 591 1
= 1151 5
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1150 1156
imp 1149 1157
imp 1158 89
imp 1145 1159
imp 1160 89
imp 1161 89
imp 1107 1162
imp 1163 89
imp 1164 89
imp 1105 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1005 912
imp 1073 912
= 169 764
imp 1176 89
all 1177
imp 1178 89
imp 1179 1023
all 1180
all 1181
* 863 5
s 1183
= 739 1184
imp 1185 89
all 1186
imp 1187 89
* 1 1184
+ 1189 112
= 17 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1188 1195
imp 1196 89
imp 1197 89
imp 1182 1198
imp 1199 89
imp 1200 89
imp 235 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 1076
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 1085
imp 1215 89
imp 1216 89
imp 1175 1217
imp 1218 89
imp 1219 89
imp 1174 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
spec 1171 5 1070
spec 1223 1 1070
mp 992 1227 1070
intro 1228
mp 1225 1226 1229
intro 1230
mp 1173 1070 1231
intro 1232
gen 1233
mp 994 1070 1234
intro 1235
dne 1236
mp 1099 1070 1237
intro 1238
gen 1239
mp 997 1072 1240
intro 1241
dne 1242
gen 1243
gen 1244
intro 1245
imp 319 1069
all 1247
all 1248
= 7 6
imp 1250 89
all 1251
imp 1252 89
= 7 168
imp 1254 89
all 1255
imp 1256 89
imp 1257 1069
imp 1138 965
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 975 1156
imp 1149 1264
imp 1265 89
imp 1263 1266
imp 1267 89
imp 1268 89
imp 913 1269
imp 1270 89
imp 1271 89
imp 1105 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 319 1280
all 1281
spec 1282 193 1070
spec 1258 1 1283
spec 92 193 1070
mp 1253 1284 1285
gen 1286
intro 1287
all 1258
imp 1248 1289
all 1290
= 7 0
imp 1292 89
all 1293
imp 1294 89
imp 1295 998
all 1296
ind 1248
spec 181 1 1070
imp 97 186
imp 239 1300
= 739 17
imp 1302 89
all 1303
imp 1304 89
= 739 5
imp 1306 89
all 1307
imp 1308 89
imp 108 1309
imp 1305 1310
all 1311
spec 125 193 1070
spec 1312 0 1313
spec 1301 1 1314
mp 1295 1315 1070
spec 97 1 1070
mp 97 1316 1317
mp 180 1299 1318
intro 1319
dne 1320
intro 1321
gen 1322
mp 1297 1298 1323
= 113 51
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
= 340 5
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
= 0 0
imp 909 1335
imp 910 1335
imp 239 933
all 1338
all 1339
= 739 222
imp 1341 89
all 1342
imp 1343 89
+ 227 112
= 17 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1344 1350
imp 1351 89
imp 1352 89
imp 1340 1353
imp 1354 89
imp 1355 89
imp 235 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
= 64 17
imp 1365 89
imp 1364 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 910 89
imp 1372 981
imp 974 1373
imp 1374 89
imp 1371 1375
imp 1376 89
imp 1377 89
imp 1337 1378
imp 1379 89
imp 1380 89
imp 1336 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
spec 1067 0 1070
imp 1328 1335
imp 191 1335
* 5 764
s 1390
+ 1391 1
= 1392 261
imp 1393 89
all 1394
imp 1395 89
+ 266 1390
= 127 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1396 1402
imp 1403 89
imp 254 1404
imp 239 1405
all 1406
all 1407
imp 1408 1353
imp 1409 89
imp 1410 89
imp 235 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
= 64 5
imp 1420 89
imp 1419 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
= 220 112
imp 1427 89
all 1428
imp 1429 89
imp 192 1334
imp 1430 1431
imp 1432 89
imp 1426 1433
imp 1434 89
imp 1435 89
imp 1389 1436
imp 1437 89
imp 1438 89
imp 1388 1439
imp 1440 89
spec 1384 1 1070
refl 0
law 1443
intro 1444
mp 1388 1070 1445
mp 1389 1070 1445
imp 239 847
all 1448
all 1449
imp 1450 279
imp 1451 89
imp 1452 89
imp 235 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 56 89
imp 1461 1462
imp 1463 89
spec 1424 51 1070
spec 290 17 1070
mp 1461 1070 1466
spec 56 1 1070
mp 56 1467 1468
intro 1469
mp 1464 1465 1470
intro 1471
mp 1426 1070 1472
intro 1070
intro 1474
mp 1432 1473 1475
intro 1476
mp 1435 1447 1477
intro 1478
mp 1438 1446 1479
intro 1480
mp 1441 1442 1481
intro 1482
mp 1386 1387 1483
intro 1484
mp 1069 1070 1485
intro 1486
imp 1138 1076
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1082 1156
imp 1149 1493
imp 1494 89
imp 1492 1495
imp 1496 89
imp 1497 89
imp 1074 1498
imp 1499 89
imp 1500 89
imp 1105 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
+ 598 1
= 1510 51
imp 1511 89
all 1512
imp 1513 89
imp 1514 910
v n12
* 5 1516
s 1517
+ 1518 1
= 1519 261
imp 1520 89
all 1521
imp 1522 89
+ 266 1517
= 127 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1523 1529
imp 1530 89
imp 254 1531
imp 917 1532
all 1533
all 1534
imp 1535 952
imp 1536 89
imp 1537 89
imp 235 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 965
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
= 220 598
imp 1552 89
all 1553
imp 1554 89
* 598 1
= 1556 5
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 975 1561
imp 1555 1562
imp 1563 89
imp 1551 1564
imp 1565 89
imp 1566 89
imp 913 1567
imp 1568 89
imp 1569 89
imp 1515 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 502 1578
spec 1579 1 1070
+ 222 1
= 1581 17
imp 1582 89
all 1583
imp 1584 89
= 7 222
imp 1586 89
all 1587
imp 1588 89
* 51 17
s 1590
= 169 1591
imp 1592 89
all 1593
imp 1594 89
+ 1591 1
= 1596 5
imp 1597 89
all 1598
imp 1599 89
imp 1600 186
imp 1595 1601
s 55
spec 1312 1603 1313
spec 1602 5 1604
= 193 1603
= 6 1
imp 1607 186
spec 110 193 1070
spec 1608 1603 1609
= 1 222
= 222 1
+ 1 51
spec 15 1 1070
spec 14 51 1614
+ 5 51
= 1 1616
= 1616 1
+ 1 0
s 1619
+ 5 0
s 1621
= 1622 193
add0 1
law 1624
refl 1620
law 1626
subst 1623 1619 1 1625 1627
addS 1 0
law 1629
subst 1618 1620 193 1628 1630
refl 1613
law 1632
subst 1617 1613 193 1631 1633
= 222 193
refl 1603
law 1636
subst 1635 55 1 1468 1637
subst 1612 193 1613 1634 1638
subst 1612 1613 298 1615 1639
subst 1611 1603 298 1640 1637
subst 1607 1613 298 1615 1634
subst 1607 298 1603 1641 1642
mp 1606 1610 1643
mp 1589 1605 1644
* 127 5
+ 1646 1
= 1647 17
imp 1648 89
all 1649
imp 1650 89
= 1581 1646
imp 1652 89
all 1653
imp 1654 89
* 255 17
= 1596 1656
imp 1657 89
all 1658
imp 1659 89
+ 1656 1
= 1661 5
imp 1662 89
all 1663
imp 1664 89
imp 1665 1600
imp 1660 1666
* 51 112
s 1668
+ 1669 1
= 1670 17
imp 1671 89
all 1672
imp 1673 89
= 1670 5
imp 1675 89
all 1676
imp 1677 89
imp 108 1678
imp 1674 1679
all 1680
spec 125 1603 1070
spec 1681 340 1682
spec 1667 5 1683
* 255 5
= 1596 1685
imp 1686 89
all 1687
imp 1688 89
imp 108 1689
imp 302 1690
imp 1046 1691
* 591 5
= 1596 1693
imp 1694 89
all 1695
imp 1696 89
imp 108 1697
imp 302 1698
imp 1149 1699
all 1700
= 1596 148
imp 1702 89
all 1703
imp 1704 89
imp 108 1705
imp 302 1706
imp 1430 1707
all 1708
all 1709
spec 314 51 1070
spec 1710 112 1711
spec 1701 1 1712
spec 1692 1 1713
imp 909 89
= 1001 5
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
= 7 255
imp 1721 89
all 1722
imp 1723 89
imp 1720 1724
spec 321 112 1070
spec 1725 51 1726
mp 1715 1727 1070
mp 974 1714 1728
= 0 1
imp 1730 89
imp 1731 331
imp 97 1732
spec 210 0 1070
spec 1733 1 1734
mp 97 1735 1317
= 17 1
= 976 0
= 1 5
refl 1
law 1740
subst 1739 1 0 1070 1741
mul0 112
law 1743
subst 1738 0 1 1742 1744
= 1 1646
refl 340
law 1747
subst 1746 340 5 1070 1748
subst 1737 340 0 1745 1749
mp 910 1070 1750
intro 1751
subst 191 0 1 1070 1444
mp 191 1752 1753
intro 1754
mp 1731 1736 1755
mp 331 1729 1756
spec 92 1 1070
mp 92 1757 1758
mp 1655 1684 1759
= 1646 1
imp 1761 1665
spec 110 340 1070
spec 1762 5 1763
mp 1330 1764 1070
mp 1651 1760 1765
mp 1585 1645 1766
mp 319 1580 1767
imp 1546 1140
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1150 1561
imp 1555 1774
imp 1775 89
imp 1773 1776
imp 1777 89
imp 1778 89
imp 1107 1779
imp 1780 89
imp 1781 89
imp 1515 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
+ 764 1
= 1791 51
imp 1792 89
all 1793
imp 1794 89
imp 1795 910
= 255 0
imp 1797 910
v n13
* 5 1799
s 1800
+ 1801 1
= 1802 261
imp 1803 89
all 1804
imp 1805 89
+ 266 1800
= 127 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1813 89
imp 254 1814
imp 917 1815
all 1816
all 1817
imp 1818 952
imp 1819 89
imp 1820 89
imp 235 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
= 64 591
imp 1830 89
imp 1829 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
= 220 764
imp 1837 89
all 1838
imp 1839 89
imp 1797 89
* 764 1
= 1842 5
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1840 1848
imp 1849 89
imp 1836 1850
imp 1851 89
imp 1852 89
imp 1798 1853
imp 1854 89
imp 1855 89
imp 1796 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
+ 797 1
= 1865 51
imp 1866 89
all 1867
imp 1868 89
imp 1869 910
= 591 0
imp 1871 910
v n14
* 5 1873
s 1874
+ 1875 1
= 1876 261
imp 1877 89
all 1878
imp 1879 89
+ 266 1874
= 127 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1880 1886
imp 1887 89
imp 254 1888
imp 917 1889
all 1890
all 1891
imp 1892 952
imp 1893 89
imp 1894 89
imp 235 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
= 64 598
imp 1904 89
imp 1903 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
= 220 797
imp 1911 89
all 1912
imp 1913 89
imp 1871 89
* 797 1
= 1916 5
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1915 1921
imp 1914 1922
imp 1923 89
imp 1910 1924
imp 1925 89
imp 1926 89
imp 1872 1927
imp 1928 89
imp 1929 89
imp 1870 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
= 382 0
imp 1795 1939
imp 1797 1939
s 797
= 169 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 1815
all 1947
all 1948
s 598
s 1950
* 1951 5
s 1952
= 739 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 112
= 17 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
imp 1966 89
imp 1949 1967
imp 1968 89
imp 1969 89
imp 235 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 1831
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 1850
imp 1984 89
imp 1985 89
imp 1941 1986
imp 1987 89
imp 1988 89
imp 1940 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
spec 1936 168 1070
= 168 0
imp 1514 1996
imp 1106 1996
s 764
= 169 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 1532
all 2004
all 2005
s 863
* 2007 5
s 2008
= 739 2009
imp 2010 89
all 2011
imp 2012 89
* 1 2009
+ 2014 112
= 17 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2013 2020
imp 2021 89
imp 2022 89
imp 2006 2023
imp 2024 89
imp 2025 89
imp 235 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
* 1 17
= 2035 255
imp 2036 89
imp 2034 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
= 1556 17
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 1150 2047
imp 1555 2048
imp 2049 89
imp 2042 2050
imp 2051 89
imp 2052 89
imp 1998 2053
imp 2054 89
imp 2055 89
imp 1997 2056
imp 2057 89
spec 1992 5 1070
mp 1514 1070 1070
intro 2060
dne 2061
intro 2062
mp 1997 1070 2063
mp 1106 1070 1070
intro 2065
dne 2066
intro 2067
mp 1998 1070 2068
= 169 1950
imp 2070 89
all 2071
imp 2072 89
imp 2073 1124
all 2074
all 2075
* 112 797
s 2077
+ 2078 1
s 637
* 2080 5
s 2081
= 2079 2082
imp 2083 89
all 2084
imp 2085 89
* 1 2082
+ 2087 2077
= 17 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2086 2093
imp 2094 89
imp 2095 89
imp 2076 2096
imp 2097 89
imp 2098 89
imp 235 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
* 1 591
* 2108 5
= 2109 127
imp 2110 89
imp 2107 2111
imp 2112 89
spec 2040 2108 1070
imp 1179 1532
all 2115
all 2116
imp 2117 1198
imp 2118 89
imp 2119 89
imp 235 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
* 112 1007
s 2129
+ 2130 1
= 2131 2009
imp 2132 89
all 2133
imp 2134 89
+ 2014 2129
= 17 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2135 2141
imp 2142 89
imp 2143 89
imp 2006 2144
imp 2145 89
imp 2146 89
imp 235 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2128 2155
imp 757 1815
all 2157
all 2158
imp 2159 851
imp 2160 89
imp 2161 89
imp 235 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 867 1815
all 2171
all 2172
* 112 1108
s 2174
+ 2175 1
= 2176 876
imp 2177 89
all 2178
imp 2179 89
+ 881 2174
= 17 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 2187 89
imp 2188 89
imp 2173 2189
imp 2190 89
imp 2191 89
imp 235 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2170 2200
all 2201
spec 904 591 1070
spec 2202 17 2203
spec 2156 1 2204
mp 1138 2205 1070
mp 2107 1070 2206
* 832 17
= 2208 1
* 591 64
* 5 17
* 598 2211
= 2212 1
* 591 112
= 2212 1556
refl 2210
law 2216
subst 2215 64 112 1070 2217
subst 2213 2214 127 1070 2218
* 5 591
* 1 2220
= 1 2212
* 1 1693
* 598 17
* 5 2224
= 2225 59
* 1 598
= 1556 2227
spec 66 591 1070
spec 2228 5 2229
refl 2223
law 2231
subst 2226 1693 2220 2230 2232
* 832 1
* 5 1556
= 2234 2235
spec 86 1 1070
spec 85 591 2237
spec 2236 5 2238
* 1151 5
* 598 5
* 2241 17
= 2242 2035
spec 2228 1 2229
refl 2240
law 2245
subst 2243 1151 2108 2244 2246
= 1 2242
* 2241 1
* 598 59
= 2249 2250
* 764 5
* 2252 1
* 764 59
= 2253 2254
all 2255
spec 86 591 1070
spec 2256 1 2257
spec 2251 5 2258
subst 2248 2240 2210 2259 2246
subst 2213 2240 2109 2247 2260
subst 2213 2109 2223 2239 2261
subst 2213 2223 2221 2233 2262
subst 2222 2210 2221 2263 2217
subst 2209 2223 2221 2233 2239
subst 2209 2221 2210 2264 2265
subst 2209 2210 127 2219 2266
mp 2110 2207 2267
intro 2268
mp 2113 2114 2269
intro 2270
mp 2042 1070 2271
mp 1555 1070 1070
= 255 1
= 1556 0
= 1 127
refl 112
law 2277
subst 2276 112 0 1070 2278
mul0 591
law 2280
subst 2275 0 112 2279 2281
* 598 127
= 1 2283
refl 2214
law 2285
subst 2284 2214 127 1070 2286
subst 2274 2214 0 2282 2287
mp 1106 1070 2288
intro 2289
mp 1082 2273 2290
intro 2291
intro 2292
mp 2049 2272 2293
intro 2294
mp 2052 2069 2295
intro 2296
mp 2055 2064 2297
intro 2298
mp 2058 2059 2299
intro 2300
mp 1994 1995 2301
intro 2302
intro 2303
mp 964 1070 1070
intro 2305
intro 2306
mp 1259 1070 2307
intro 2308
dne 2309
mp 964 2304 2310
intro 2311
mp 1138 1070 1070
intro 2313
intro 2314
mp 1259 1070 2315
intro 2316
dne 2317
mp 1138 2312 2318
intro 2319
mp 1260 2320 1070
mp 1938 1070 2321
intro 2322
gen 2323
mp 1262 1070 2324
intro 2325
dne 2326
intro 2327
mp 1265 1070 1070
intro 2329
intro 2330
mp 1267 1070 2331
intro 2332
dne 2333
mp 1265 2328 2334
intro 2335
mp 1263 1070 1070
intro 2337
intro 2338
mp 1267 1070 2339
intro 2340
dne 2341
mp 1263 2336 2342
intro 2343
mp 1268 1070 1070
intro 2345
intro 2346
mp 1270 1070 2347
intro 2348
dne 2349
mp 1268 2344 2350
intro 2351
mp 913 1070 1070
intro 2353
intro 2354
mp 1270 1070 2355
intro 2356
dne 2357
mp 913 2352 2358
intro 2359
mp 1271 1070 1070
intro 2361
intro 2362
mp 1273 1070 2363
intro 2364
dne 2365
mp 1271 2360 2366
intro 2367
mp 1105 1070 1070
intro 2369
intro 2370
mp 1273 1070 2371
intro 2372
dne 2373
mp 1105 2368 2374
intro 2375
mp 1274 2376 1070
mp 1864 1070 2377
intro 2378
gen 2379
mp 1276 1070 2380
intro 2381
dne 2382
mp 1790 1070 2383
intro 2384
gen 2385
mp 1279 1768 2386
intro 2387
dne 2388
mp 1509 1070 2389
intro 2390
gen 2391
mp 1332 1070 2392
intro 2393
dne 2394
mp 1069 1070 2395
intro 2396
mp 1334 1487 2397
intro 2398
dne 2399
mp 1069 1070 2400
intro 2401
mp 191 1070 1070
intro 2403
dne 2404
intro 2405
intro 2406
mp 1432 1473 2407
intro 2408
mp 1435 1447 2409
intro 2410
mp 1438 1446 2411
intro 2412
mp 1441 1442 2413
intro 2414
mp 1386 1387 2415
intro 2416
mp 1069 1070 2417
intro 2418
mp 192 2402 2419
intro 2420
dne 2421
mp 1069 1070 2422
intro 2423
= 220 51
imp 2425 89
all 2426
imp 2427 89
spec 181 51 1070
= 220 5
imp 2430 89
all 2431
imp 2432 89
imp 709 2433
imp 974 2434
= 220 17
imp 2436 89
all 2437
imp 2438 89
imp 108 2433
imp 2439 2440
all 2441
spec 125 219 1070
spec 2442 17 2443
spec 2435 51 2444
mp 1430 2445 1070
mp 1328 2446 1070
mp 2428 2429 2447
intro 2448
dne 2449
intro 2450
intro 2451
mp 1432 1473 2452
intro 2453
mp 1435 1447 2454
intro 2455
mp 1438 1446 2456
intro 2457
mp 1441 1442 2458
intro 2459
mp 1386 1387 2460
intro 2461
mp 1069 1070 2462
intro 2463
mp 1329 2424 2464
intro 2465
dne 2466
intro 2467
= 7 127
imp 2469 89
all 2470
imp 2471 89
imp 2472 1578
spec 2473 1 1070
imp 121 186
imp 814 2475
spec 1312 5 1313
spec 2476 17 2477
mp 319 2478 1070
= 739 6
imp 2480 89
all 2481
imp 2482 89
imp 2483 121
spec 217 5 1070
spec 2484 17 2485
mp 660 2486 1070
mp 458 2479 2487
mp 502 2474 2488
intro 2489
gen 2490
mp 1282 2468 2491
intro 2492
gen 2493
intro 2494
gen 2495
mp 1291 1324 2496
mp 1249 1288 2497
gen 2498
mp 1000 1246 2499
intro 2500
imp 2073 1405
all 2502
all 2503
* 127 591
s 2505
+ 2506 1
= 2507 2082
imp 2508 89
all 2509
imp 2510 89
+ 2087 2505
= 17 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2511 2517
imp 2518 89
imp 2519 89
imp 2504 2520
imp 2521 89
imp 2522 89
imp 235 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2003 933
all 2532
all 2533
* 255 598
s 2535
+ 2536 1
= 2537 2009
imp 2538 89
all 2539
imp 2540 89
+ 2014 2535
= 17 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2541 2547
imp 2548 89
imp 2549 89
imp 2534 2550
imp 2551 89
imp 2552 89
imp 235 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
= 7 460
imp 2562 89
all 2563
imp 2564 89
* 1 460
+ 2566 5
= 591 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2565 2572
imp 2573 89
imp 2574 254
imp 2003 2575
all 2576
all 2577
imp 2578 89
imp 2549 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 607 254
imp 1946 2587
all 2588
all 2589
imp 2590 89
imp 1966 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
* 17 127
= 797 766
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 763 2605
imp 2606 89
imp 2607 254
imp 757 2608
all 2609
all 2610
imp 2611 89
imp 753 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
all 2620
all 2621
spec 789 5 1070
spec 2622 1 2623
spec 787 382 2624
spec 2599 2600 2625
imp 1946 1023
all 2627
all 2628
* 591 764
s 2630
+ 2631 1
= 2632 1953
imp 2633 89
all 2634
imp 2635 89
+ 1958 2630
= 17 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2636 2642
imp 2643 89
imp 2644 89
imp 2629 2645
imp 2646 89
imp 2647 89
imp 235 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
s 1007
= 169 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 1124
all 2662
all 2663
* 598 797
s 2665
+ 2666 1
s 1999
* 2668 5
s 2669
= 2667 2670
imp 2671 89
all 2672
imp 2673 89
* 1 2670
+ 2675 2665
= 17 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2674 2681
imp 2682 89
imp 2683 89
imp 2664 2684
imp 2685 89
imp 2686 89
imp 235 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
= 112 228
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 226 2700
imp 2701 89
= 255 247
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 245 2707
imp 2708 89
= 255 1015
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 1014 2714
imp 2715 89
imp 2709 2716
imp 1946 2717
all 2718
all 2719
= 112 2637
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2636 2725
imp 2726 89
imp 2727 89
imp 2720 2728
imp 2729 89
imp 2730 89
imp 2702 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
spec 2693 5 1070
spec 2734 1 1070
= 220 1669
imp 2739 89
all 2740
imp 2741 89
* 1 1669
+ 2743 51
= 127 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
= 298 863
imp 2752 89
all 2753
imp 2754 89
= 298 1950
imp 2756 89
all 2757
imp 2758 89
* 51 127
s 2760
= 7 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 5
= 255 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
= 7 1591
imp 2775 89
all 2776
imp 2777 89
* 1 1591
+ 2779 5
= 112 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2778 2785
imp 2786 89
imp 2774 2787
imp 2759 2788
spec 2577 0 1070
spec 2789 51 2790
spec 326 255 1070
mp 2755 2791 2792
mp 2751 2793 1070
mp 235 1070 2794
= 5 598
imp 2796 89
* 259 255
s 2798
= 920 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 918
= 591 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
+ 259 1
= 2813 1999
imp 2814 89
all 2815
imp 2816 89
s 382
+ 2818 1
= 2819 1942
imp 2820 89
all 2821
imp 2822 89
* 2818 591
s 2824
= 7 2825
imp 2826 89
all 2827
imp 2828 89
* 1 2825
+ 2830 5
= 598 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2829 2836
imp 2837 89
* 2818 127
s 2839
= 7 2840
imp 2841 89
all 2842
imp 2843 89
* 1 2840
+ 2845 5
= 255 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2844 2851
imp 2852 89
imp 2838 2853
imp 2823 2854
* 1 764
imp 773 2574
imp 2661 2857
all 2858
spec 2859 6 1070
spec 2855 2856 2860
= 2819 6
imp 2862 89
all 2863
imp 2864 89
imp 1309 2865
spec 175 6 1070
spec 2866 598 2867
mp 1179 2868 1070
mp 2817 2861 2869
= 739 797
imp 2871 89
all 2872
imp 2873 89
* 382 591
s 2875
= 7 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 5
= 598 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
= 1010 2825
imp 2890 89
all 2891
imp 2892 89
+ 2830 1008
= 598 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2889 2901
imp 2874 2902
= 169 1007
imp 2904 89
all 2905
imp 2906 89
* 259 598
s 2908
= 1111 2909
imp 2910 89
all 2911
imp 2912 89
* 1 2909
+ 2914 1109
= 764 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2913 2920
imp 2921 89
imp 773 2922
imp 2907 2923
all 2924
spec 2925 5 1070
spec 2903 1 2926
mp 1179 2927 1070
all 2859
s 1108
= 169 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 807
all 2935
all 2936
= 739 1942
imp 2938 89
all 2939
imp 2940 89
imp 698 2889
imp 2941 2942
imp 2937 2943
s 1516
= 169 2945
imp 2946 89
all 2947
imp 2948 89
* 168 797
s 2950
= 7 2951
imp 2952 89
all 2953
imp 2954 89
* 1 2951
+ 2956 5
= 1007 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2955 2962
imp 2963 89
imp 2964 773
imp 2949 2965
all 2966
all 2967
imp 2574 773
imp 2661 2969
imp 2968 2970
all 2971
* 168 1007
s 2973
= 7 2974
imp 2975 89
all 2976
imp 2977 89
* 1 2974
+ 2979 5
= 1108 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2978 2985
imp 2986 89
imp 2987 806
imp 590 2988
all 2989
all 2990
imp 607 806
imp 814 2992
imp 2991 2993
all 2994
all 2995
* 168 1108
s 2997
= 7 2998
imp 2999 89
all 3000
imp 3001 89
* 1 2998
+ 3003 5
= 1516 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3002 3009
imp 3010 89
= 1007 600
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 597 3016
imp 3017 89
imp 3011 3018
imp 590 3019
all 3020
all 3021
= 764 717
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 715 3027
imp 3028 89
imp 3029 2964
imp 814 3030
imp 3022 3031
all 3032
all 3033
all 3034
* 168 1516
s 3036
= 7 3037
imp 3038 89
all 3039
imp 3040 89
* 1 3037
+ 3042 5
= 1799 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3041 3048
imp 3049 89
imp 3050 607
imp 590 3051
all 3052
all 3053
imp 821 2987
imp 814 3055
imp 3054 3056
all 3057
all 3058
all 3059
all 3060
= 1873 799
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 796 3066
imp 3067 89
imp 3068 607
imp 590 3069
all 3070
all 3071
= 1516 600
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 597 3077
imp 3078 89
imp 821 3079
imp 814 3080
imp 3072 3081
all 3082
all 3083
all 3084
all 3085
all 3086
spec 830 255 1070
spec 3087 127 3088
spec 3061 112 3089
spec 3035 17 3090
spec 2996 1950 3091
spec 2972 5 3092
spec 2944 1 3093
mp 2929 3094 1070
mp 2003 3095 1070
mp 254 3096 1070
mp 2574 2928 3097
mp 2812 2870 3098
intro 3099
= 25 764
imp 3101 89
all 3102
imp 3103 89
imp 1737 89
imp 3105 1309
imp 121 3106
spec 210 5 1070
spec 3107 598 3108
spec 2484 598 2485
mp 2003 3110 1070
mp 3104 3109 3111
mp 2797 3112 1070
mp 1179 3100 3113
mp 932 1070 3114
intro 3115
* 17 1007
s 3117
+ 3118 1
s 6
* 3120 127
s 3121
= 3119 3122
imp 3123 89
all 3124
imp 3125 89
* 1 3122
+ 3127 3117
= 255 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3126 3133
imp 3134 89
= 1 17
refl 5
law 3137
subst 3136 5 598 1070 3138
s 1942
* 3140 127
s 3141
= 1010 3142
imp 3143 89
all 3144
imp 3145 89
* 1 3142
+ 3147 1008
= 255 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3146 3153
imp 3154 89
* 1999 112
s 3156
= 7 3157
imp 3158 89
all 3159
imp 3160 89
* 1 3157
+ 3162 5
= 127 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3161 3168
imp 3169 89
+ 1950 1
= 3171 3157
imp 3172 89
all 3173
imp 3174 89
+ 3162 598
= 127 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3175 3181
imp 3182 89
+ 1999 1
* 1942 127
s 3185
= 3184 3186
imp 3187 89
all 3188
imp 3189 89
* 1 3186
+ 3191 764
= 255 3192
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 3190 3197
imp 3198 89
= 7 3186
imp 3200 89
all 3201
imp 3202 89
+ 3191 5
= 255 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3203 3209
imp 3210 89
= 598 1
imp 3211 3212
imp 3199 3213
* 2657 255
s 3215
= 169 3216
imp 3217 89
all 3218
imp 3219 89
* 1 3216
+ 3221 17
= 591 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3220 3227
imp 3228 89
= 7 3216
imp 3230 89
all 3231
imp 3232 89
+ 3221 5
= 591 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3233 3239
imp 3240 89
imp 3241 104
imp 3229 3242
all 3243
= 169 2876
imp 3245 89
all 3246
imp 3247 89
+ 2881 17
= 598 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3248 3254
imp 3255 89
imp 2889 104
imp 3256 3257
all 3258
all 3259
= 764 541
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 539 3265
imp 3266 89
= 764 691
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 690 3272
imp 3273 89
imp 3274 104
imp 3267 3275
all 3276
all 3277
all 3278
spec 704 112 1070
spec 3279 17 3280
spec 3260 598 3281
spec 3244 591 3282
spec 3214 1 3283
* 1999 255
s 3285
= 3171 3286
imp 3287 89
all 3288
imp 3289 89
* 1 3286
+ 3291 598
= 591 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3290 3297
imp 3298 89
= 3184 1999
imp 3300 89
all 3301
imp 3302 89
+ 1942 1
= 3304 1942
imp 3305 89
all 3306
imp 3307 89
* 1942 591
s 3309
= 7 3310
imp 3311 89
all 3312
imp 3313 89
* 1 3310
+ 3315 5
= 598 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 3314 3321
imp 3322 89
imp 3323 3211
imp 3308 3324
spec 2859 598 1070
spec 3325 591 3326
spec 92 1950 1070
mp 3303 3327 3328
mp 3299 3329 1070
mp 3183 3284 3330
= 169 504
imp 3332 89
all 3333
imp 3334 89
* 1 504
+ 3336 17
= 255 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3335 3342
imp 3343 89
subst 3344 5 598 1070 1070
mp 3170 3331 3345
subst 3155 591 1 3346 1070
subst 3135 598 5 3139 3347
mp 932 1070 3348
intro 3349
mp 2797 3116 3350
intro 3351
dne 3352
intro 3353
intro 3354
gen 3355
gen 3356
mp 2534 1070 3357
mp 2549 3358 1070
intro 3359
mp 2552 2795 3360
intro 3361
mp 2555 2738 3362
intro 3363
mp 2736 2737 3364
intro 3365
intro 3366
mp 2578 1070 1070
intro 3368
intro 3369
mp 2580 1070 3370
intro 3371
dne 3372
mp 2578 3367 3373
intro 3374
mp 2549 1070 1070
intro 3376
intro 3377
mp 2580 1070 3378
intro 3379
dne 3380
mp 2549 3375 3381
intro 3382
mp 2581 3383 1070
mp 2695 1070 3384
intro 3385
gen 3386
mp 2583 1070 3387
intro 3388
dne 3389
mp 2656 1070 3390
intro 3391
gen 3392
mp 2586 2626 3393
intro 3394
dne 3395
intro 3396
mp 753 1070 1070
intro 3398
intro 3399
mp 852 1070 3400
intro 3401
dne 3402
mp 753 3397 3403
intro 3404
mp 850 1070 1070
intro 3406
intro 3407
mp 852 1070 3408
intro 3409
dne 3410
mp 850 3405 3411
intro 3412
mp 853 1070 1070
intro 3414
intro 3415
mp 855 1070 3416
intro 3417
dne 3418
mp 853 3413 3419
intro 3420
mp 235 1070 1070
intro 3422
intro 3423
mp 855 1070 3424
intro 3425
dne 3426
mp 235 3421 3427
intro 3428
mp 856 3429 1070
mp 2561 1070 3430
intro 3431
gen 3432
mp 858 1070 3433
intro 3434
dne 3435
mp 2531 1070 3436
intro 3437
gen 3438
mp 861 1070 3439
intro 3440
dne 3441
intro 3442
gen 3443
gen 3444
gen 3445
mp 905 2501 3446
intro 3447
* 382 598
s 3449
= 7 3450
imp 3451 89
all 3452
imp 3453 89
* 1 3450
+ 3455 5
= 764 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3454 3461
imp 3462 89
imp 3463 89
all 3464
imp 806 89
all 3466
imp 3467 89
= 1007 247
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 245 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
all 3478
spec 419 591 1070
spec 3479 255 3480
spec 3468 5 3481
= 169 3450
imp 3483 89
all 3484
imp 3485 89
+ 3455 17
= 764 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
imp 3486 3492
imp 3493 89
* 292 764
s 3495
= 7 3496
imp 3497 89
all 3498
imp 3499 89
* 1 3496
+ 3501 5
= 797 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3500 3507
imp 3508 89
= 169 463
imp 3510 89
all 3511
imp 3512 89
* 1 463
+ 3514 17
= 591 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3513 3520
imp 3521 89
= 7 463
imp 3523 89
all 3524
imp 3525 89
+ 3514 5
= 591 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3526 3532
imp 3533 89
* 292 591
s 3535
= 169 3536
imp 3537 89
all 3538
imp 3539 89
* 1 3536
+ 3541 17
= 598 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3540 3547
imp 3548 89
= 7 3536
imp 3550 89
all 3551
imp 3552 89
+ 3541 5
= 598 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3553 3559
imp 3560 89
imp 3561 104
imp 3549 3562
* 637 598
s 3564
= 169 3565
imp 3566 89
all 3567
imp 3568 89
* 1 3565
+ 3570 17
= 764 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3569 3576
imp 3577 89
= 7 3565
imp 3579 89
all 3580
imp 3581 89
+ 3570 5
= 764 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3582 3588
imp 3589 89
imp 3590 104
imp 3578 3591
all 3592
* 382 764
s 3594
= 169 3595
imp 3596 89
all 3597
imp 3598 89
* 1 3595
+ 3600 17
= 797 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3599 3606
imp 3607 89
= 7 3595
imp 3609 89
all 3610
imp 3611 89
+ 3600 5
= 797 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3612 3618
imp 3619 89
imp 3620 104
imp 3608 3621
all 3622
all 3623
= 1007 541
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 539 3629
imp 3630 89
= 1007 691
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 690 3636
imp 3637 89
imp 3638 104
imp 3631 3639
all 3640
all 3641
all 3642
spec 704 255 1070
spec 3643 127 3644
spec 3624 17 3645
spec 3593 1 3646
spec 3563 5 3647
= 739 127
imp 3649 89
all 3650
imp 3651 89
= 293 255
imp 3653 89
all 3654
imp 3655 89
imp 3509 3561
imp 3656 3657
imp 757 2965
all 3659
spec 3660 17 1070
spec 3658 1 3661
mp 3652 3662 1070
mp 3463 3663 1070
mp 3534 3648 3664
mp 3522 3665 1070
subst 3509 1 5 3666 1070
mp 3494 1070 3667
intro 3668
gen 3669
mp 3465 3482 3670
intro 3671
dne 3672
intro 3673
intro 3674
intro 3675
gen 3676
gen 3677
gen 3678
gen 3679
gen 3680
gen 3681
gen 3682
mp 831 3448 3683
intro 3684
imp 447 367
imp 331 3686
all 3687
+ 255 17
+ 3689 1
= 3690 5
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3688 3695
imp 3696 89
imp 3697 89
imp 331 3698
imp 3699 89
imp 3700 89
all 3701
+ 591 112
+ 3703 1
= 3704 5
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 370 3709
imp 3710 89
imp 3711 89
imp 331 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
spec 380 113 1070
spec 3717 5 3718
= 293 938
imp 3720 89
all 3721
imp 3722 89
+ 943 127
= 17 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3723 3729
imp 3730 89
imp 806 254
imp 917 3732
all 3733
all 3734
imp 3735 89
imp 3731 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 773 724
imp 757 3745
all 3746
all 3747
imp 3748 89
all 3749
= 8 255
imp 3751 89
all 3752
imp 3753 89
imp 3754 367
imp 331 3755
all 3756
= 1100 5
imp 3758 89
all 3759
imp 3760 89
imp 806 724
imp 917 3762
all 3763
all 3764
imp 3765 89
all 3766
imp 3767 89
imp 3761 3768
imp 3757 3769
imp 331 3770
= 1510 5
imp 3772 89
all 3773
imp 3774 89
imp 2964 724
imp 590 3776
all 3777
all 3778
imp 3779 89
all 3780
imp 3781 89
imp 3775 3782
imp 370 3783
imp 331 3784
all 3785
= 1791 5
imp 3787 89
all 3788
imp 3789 89
= 1108 600
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 597 3795
imp 3796 89
imp 3797 724
imp 590 3798
all 3799
all 3800
imp 3801 89
all 3802
imp 3803 89
imp 3790 3804
imp 370 3805
imp 331 3806
all 3807
all 3808
spec 737 127 1070
spec 3809 112 3810
spec 3786 17 3811
spec 3771 1 3812
mp 331 3813 1070
mp 3688 3814 1070
= 1001 3689
imp 3816 89
all 3817
imp 3818 89
= 1100 3703
imp 3820 89
all 3821
imp 3822 89
imp 3708 3761
imp 3823 3824
= 1510 17
imp 3826 89
all 3827
imp 3828 89
imp 108 3775
imp 3829 3830
all 3831
+ 127 5
spec 125 127 1070
spec 3832 3833 3834
spec 3825 1 3835
= 3833 3833
spec 3817 5 1070
refl 3833
law 3839
mp 3837 3838 3840
intro 3841
mp 3819 3836 3842
mp 3694 3843 1070
mp 1719 3815 3844
+ 637 1
= 3846 1184
imp 3847 89
all 3848
imp 3849 89
+ 1189 255
= 17 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3850 3856
imp 3857 89
imp 2964 254
imp 1179 3859
all 3860
all 3861
imp 3862 89
imp 3858 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
* 637 112
s 3872
= 293 3873
imp 3874 89
all 3875
imp 3876 89
* 1 3873
+ 3878 127
= 5 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3877 3884
imp 3885 89
= 127 2567
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 2565 3891
imp 3892 89
= 112 2567
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
imp 2565 3898
imp 3899 89
imp 3893 3900
imp 917 3901
all 3902
all 3903
imp 3904 89
imp 3886 3905
imp 3906 89
imp 3907 89
all 3908
imp 3754 495
imp 331 3910
all 3911
= 8 591
imp 3913 89
all 3914
imp 3915 89
imp 3916 576
imp 331 3917
all 3918
* 863 127
s 3920
= 169 3921
imp 3922 89
all 3923
imp 3924 89
* 1 3921
+ 3926 17
= 5 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 3925 3932
imp 3933 89
= 255 600
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 597 3939
imp 3940 89
imp 3941 614
imp 1179 3942
all 3943
all 3944
imp 3945 89
imp 3934 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 363 3951
imp 3919 3952
imp 572 3953
imp 363 451
imp 331 3955
all 3956
= 5 3515
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3513 3962
imp 3963 89
= 591 766
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 763 3969
imp 3970 89
= 112 766
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 763 3976
imp 3977 89
imp 3971 3978
imp 590 3979
all 3980
all 3981
imp 3982 89
imp 3964 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 447 3988
imp 3957 3989
imp 443 3990
all 3991
spec 630 1 1070
spec 629 5 3993
spec 3992 112 3994
spec 3954 17 3995
mp 302 3996 1070
mp 3912 3997 1070
= 3704 17
imp 3999 89
all 4000
imp 4001 89
= 113 3703
imp 4003 89
all 4004
imp 4005 89
+ 598 127
= 128 4007
imp 4008 89
all 4009
imp 4010 89
+ 4007 1
= 4012 5
imp 4013 89
all 4014
imp 4015 89
imp 4016 709
imp 4011 4017
= 1001 17
imp 4019 89
all 4020
imp 4021 89
imp 108 1719
imp 4022 4023
all 4024
spec 125 17 1070
spec 4025 3689 4026
spec 4018 5 4027
+ 17 255
= 4029 3689
spec 4004 255 1070
+ 1 112
= 113 4032
spec 15 17 1070
spec 4033 255 4034
mp 4030 4031 4035
intro 4036
mp 4006 4028 4037
mp 4002 4038 1070
mp 117 3998 4039
+ 863 1
* 1950 5
s 4042
= 4041 4043
imp 4044 89
all 4045
imp 4046 89
* 1 4043
+ 4048 591
= 17 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4047 4054
imp 4055 89
= 169 797
imp 4057 89
all 4058
imp 4059 89
imp 2987 254
imp 4060 4061
all 4062
all 4063
imp 4064 89
imp 4056 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
spec 4071 1 1070
imp 806 3900
imp 917 4075
all 4076
all 4077
imp 4078 89
imp 3886 4079
imp 4080 89
spec 3866 17 1070
mp 3886 1070 1070
= 739 764
imp 4084 89
all 4085
imp 4086 89
= 255 2882
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 2880 4092
imp 4093 89
= 127 2882
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 2880 4099
imp 4100 89
imp 4094 4101
imp 4087 4102
= 255 766
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 763 4108
imp 4109 89
imp 3971 4110
imp 4060 4111
all 4112
spec 4113 5 1070
spec 4103 1 4114
mp 917 4115 1070
* 382 797
s 4117
= 7 4118
imp 4119 89
all 4120
imp 4121 89
* 1 4118
+ 4123 5
= 1007 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 4122 4129
imp 4130 89
imp 4131 4094
imp 4087 4132
imp 2987 3971
imp 4060 4134
all 4135
spec 4136 5 1070
spec 4133 1 4137
mp 917 4138 1070
mp 806 4139 1070
mp 3893 4116 4140
intro 4141
intro 4142
gen 4143
gen 4144
mp 4078 4083 4145
intro 4146
mp 4081 4082 4147
intro 4148
mp 3868 4074 4149
intro 4150
intro 4151
mp 3904 1070 1070
intro 4153
intro 4154
mp 3906 1070 4155
intro 4156
dne 4157
mp 3904 4152 4158
intro 4159
intro 4083
intro 4161
mp 3906 1070 4162
intro 4163
dne 4164
mp 3886 4160 4165
intro 4166
mp 3907 4167 1070
mp 4073 1070 4168
intro 4169
gen 4170
mp 3909 4040 4171
intro 4172
dne 4173
mp 3871 1070 4174
intro 4175
gen 4176
mp 3750 3845 4177
intro 4178
dne 4179
intro 4180
mp 3694 1070 1070
intro 4182
intro 4183
mp 3696 1070 4184
intro 4185
dne 4186
mp 3694 4181 4187
intro 4188
mp 3688 1070 1070
intro 4190
intro 4191
mp 3696 1070 4192
intro 4193
dne 4194
mp 3688 4189 4195
intro 4196
mp 3697 1070 1070
intro 4198
intro 4199
mp 3699 1070 4200
intro 4201
dne 4202
mp 3697 4197 4203
intro 4204
mp 331 1070 1070
intro 4206
intro 4207
mp 3699 1070 4208
intro 4209
dne 4210
mp 331 4205 4211
intro 4212
mp 3700 4213 1070
mp 3744 1070 4214
intro 4215
gen 4216
mp 3702 3719 4217
intro 4218
dne 4219
gen 4220
gen 4221
gen 4222
gen 4223
mp 790 3685 4224
intro 4225
= 169 127
imp 4227 89
all 4228
imp 4229 89
imp 773 3900
imp 4230 4231
all 4232
all 4233
imp 4234 89
all 4235
imp 4236 89
imp 363 4237
all 4238
= 25 17
imp 4240 89
all 4241
imp 4242 89
spec 4238 5 1070
spec 92 5 1070
mp 4243 4244 4245
intro 4246
= 169 292
imp 4248 89
all 4249
imp 4250 89
imp 4251 4231
all 4252
all 4253
imp 4254 89
all 4255
imp 4256 89
imp 502 4257
imp 4238 4258
all 4259
= 2 17
imp 4261 89
all 4262
imp 4263 89
imp 239 725
all 4265
all 4266
imp 4267 89
all 4268
imp 4269 89
imp 4264 4270
ind 4238
= 0 247
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 245 4277
imp 4278 89
imp 2574 4279
imp 239 4280
all 4281
all 4282
spec 4268 0 1070
= 169 17
imp 4285 89
all 4286
imp 4287 89
spec 181 5 1070
= 739 0
imp 4290 89
all 4291
imp 4292 89
imp 97 1309
imp 4293 4294
= 293 17
imp 4296 89
all 4297
imp 4298 89
= 293 5
imp 4300 89
all 4301
imp 4302 89
imp 108 4303
imp 4299 4304
all 4305
spec 125 6 1070
spec 4306 0 4307
spec 4295 5 4308
mp 239 4309 1070
spec 97 5 1070
mp 4264 4310 4311
mp 4288 4289 4312
intro 4313
dne 4314
intro 4315
intro 4316
gen 4317
gen 4318
mp 4283 4284 4319
intro 4320
intro 4321
mp 4271 4272 4322
mp 363 1070 1070
= 169 637
imp 4325 89
all 4326
imp 4327 89
imp 806 614
imp 4328 4329
all 4330
all 4331
imp 4332 89
all 4333
imp 4334 89
imp 2889 89
all 4336
imp 773 89
all 4338
imp 4339 89
= 797 247
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 245 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
all 4350
spec 419 255 1070
spec 4351 127 4352
spec 4340 5 4353
imp 2964 3978
imp 867 4355
all 4356
all 4357
imp 4358 89
all 4359
imp 4360 89
* 292 255
s 4362
= 169 4363
imp 4364 89
all 4365
imp 4366 89
* 1 4363
+ 4368 17
= 5 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4367 4374
imp 4375 89
imp 4110 3978
imp 757 4377
all 4378
all 4379
imp 4380 89
imp 4376 4381
imp 4382 89
imp 4383 89
all 4384
= 298 255
imp 4386 89
all 4387
imp 4388 89
= 59 591
imp 4390 89
all 4391
imp 4392 89
imp 3754 4393
imp 331 4394
all 4395
* 637 591
s 4397
= 169 4398
imp 4399 89
all 4400
imp 4401 89
* 1 4398
+ 4403 17
= 5 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4402 4409
imp 4410 89
= 591 799
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 796 4416
imp 4417 89
= 112 799
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 796 4423
imp 4424 89
imp 4418 4425
imp 917 4426
all 4427
all 4428
imp 4429 89
imp 4411 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 3754 4435
imp 4396 4436
imp 4389 4437
= 298 591
imp 4439 89
all 4440
imp 4441 89
= 59 598
imp 4443 89
all 4444
imp 4445 89
imp 363 4446
imp 331 4447
all 4448
= 5 3487
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 3486 4454
imp 4455 89
= 598 2957
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 2955 4461
imp 4462 89
= 112 2957
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 2955 4468
imp 4469 89
imp 4463 4470
imp 590 4471
all 4472
all 4473
imp 4474 89
imp 4456 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 3916 4480
imp 4449 4481
imp 4442 4482
all 4483
= 764 600
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 597 4489
imp 4490 89
imp 4491 614
imp 590 4492
all 4493
all 4494
imp 4495 89
imp 586 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 363 4501
imp 579 4502
imp 572 4503
all 4504
all 4505
spec 630 5 1070
spec 4506 112 4507
spec 4484 17 4508
spec 4438 1 4509
mp 443 4510 1070
= 8 598
imp 4512 89
all 4513
imp 4514 89
imp 4515 4393
imp 331 4516
spec 4517 1 1070
mp 331 4518 1070
= 128 591
imp 4520 89
all 4521
imp 4522 89
= 25 255
imp 4524 89
all 4525
imp 4526 89
imp 1719 108
imp 4527 4528
spec 125 1 1070
spec 124 112 4530
spec 4529 255 4531
mp 447 4532 1070
mp 4523 4533 1070
mp 3916 4519 4534
intro 4535
intro 4536
gen 4537
mp 454 4511 4538
= 1510 127
imp 4540 89
all 4541
imp 4542 89
imp 3790 108
imp 3104 4544
spec 124 591 4530
spec 4545 112 4546
* 292 598
s 4548
= 7 4549
imp 4550 89
all 4551
imp 4552 89
* 1 4549
+ 4554 5
= 764 4555
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 4553 4560
imp 4561 89
= 8 764
imp 4563 89
all 4564
imp 4565 89
imp 4562 4566
= 8 797
imp 4568 89
all 4569
imp 4570 89
imp 806 4571
all 4572
= 8 1007
imp 4574 89
all 4575
imp 4576 89
imp 3475 4577
all 4578
all 4579
spec 635 591 1070
spec 4580 255 4581
spec 4573 17 4582
spec 4567 1 4583
mp 2889 4584 1070
mp 4515 4547 4585
mp 4543 4586 1070
mp 447 4539 4587
imp 2987 4425
imp 2073 4589
all 4590
all 4591
imp 4592 89
all 4593
imp 4594 89
spec 4593 1 1070
= 5 255
imp 4597 89
= 739 598
imp 4599 89
all 4600
imp 4601 89
= 591 3613
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
imp 3612 4607
imp 4608 89
= 127 3613
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 3612 4614
imp 4615 89
imp 4609 4616
imp 4602 4617
= 255 2957
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 2955 4623
imp 4624 89
imp 4463 4625
imp 1179 4626
all 4627
spec 4628 5 1070
spec 4618 1 4629
mp 757 4630 1070
* 382 1007
s 4632
= 7 4633
imp 4634 89
all 4635
imp 4636 89
* 1 4633
+ 4638 5
= 1108 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4637 4644
imp 4645 89
imp 4646 4609
imp 4602 4647
imp 3011 4463
imp 1179 4649
all 4650
spec 4651 5 1070
spec 4648 1 4652
mp 757 4653 1070
mp 2964 4654 1070
mp 4110 4631 4655
intro 4656
= 25 591
imp 4658 89
all 4659
imp 4660 89
spec 3107 255 3108
spec 2484 255 2485
mp 867 4663 1070
mp 4661 4662 4664
mp 4598 4665 1070
mp 757 4657 4666
mp 3978 1070 4667
intro 4668
* 6 764
s 4670
= 169 4671
imp 4672 89
all 4673
imp 4674 89
* 1 4671
+ 4676 17
= 127 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4675 4682
imp 4683 89
subst 3136 5 255 1070 3138
* 863 797
s 4686
= 7 4687
imp 4688 89
all 4689
imp 4690 89
* 1 4687
+ 4692 5
= 1007 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4691 4698
imp 4699 89
* 1950 764
s 4701
= 7 4702
imp 4703 89
all 4704
imp 4705 89
* 1 4702
+ 4707 5
= 127 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4706 4713
imp 4714 89
= 293 4687
imp 4716 89
all 4717
imp 4718 89
+ 4692 127
= 1007 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4719 4725
imp 4726 89
* 1950 1007
s 4728
= 3846 4729
imp 4730 89
all 4731
imp 4732 89
* 1 4729
+ 4734 255
= 1108 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4733 4740
imp 4741 89
= 7 4729
imp 4743 89
all 4744
imp 4745 89
+ 4734 5
= 1108 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4746 4752
imp 4753 89
= 127 1
imp 4754 4755
imp 4742 4756
* 1999 1108
s 4758
= 169 4759
imp 4760 89
all 4761
imp 4762 89
* 1 4759
+ 4764 17
= 1516 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4763 4770
imp 4771 89
= 7 4759
imp 4773 89
all 4774
imp 4775 89
+ 4764 5
= 1516 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
imp 4784 104
imp 4772 4785
all 4786
* 382 1516
s 4788
= 169 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 17
= 1799 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
= 7 4789
imp 4803 89
all 4804
imp 4805 89
+ 4794 5
= 1799 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4806 4812
imp 4813 89
imp 4814 104
imp 4802 4815
all 4816
all 4817
= 1873 541
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 539 4823
imp 4824 89
= 1873 691
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 690 4830
imp 4831 89
imp 4832 104
imp 4825 4833
all 4834
all 4835
all 4836
spec 704 797 1070
spec 4837 764 4838
spec 4818 255 4839
spec 4787 112 4840
spec 4757 1 4841
mp 4727 4842 1070
mp 4700 4843 1070
subst 4715 112 1 4844 1070
intro 4845
* 6 1007
s 4847
= 169 4848
imp 4849 89
all 4850
imp 4851 89
* 1 4848
+ 4853 17
= 1108 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4852 4859
imp 4860 89
= 1 591
refl 255
law 4863
subst 4862 255 5 4685 4864
subst 4861 5 255 4865 1070
mp 4700 4846 4866
subst 4684 255 5 4685 4867
mp 3978 1070 4868
intro 4869
mp 4598 4669 4870
intro 4871
dne 4872
intro 4873
intro 4874
gen 4875
gen 4876
mp 4358 4596 4877
intro 4878
intro 4879
mp 4380 1070 1070
intro 4881
intro 4882
mp 4382 1070 4883
intro 4884
dne 4885
mp 4380 4880 4886
intro 4887
mp 4376 1070 1070
intro 4889
intro 4890
mp 4382 1070 4891
intro 4892
dne 4893
mp 4376 4888 4894
intro 4895
mp 4383 4896 1070
mp 4595 1070 4897
intro 4898
gen 4899
mp 4385 4588 4900
intro 4901
dne 4902
mp 4361 1070 4903
intro 4904
gen 4905
mp 4337 4354 4906
intro 4907
dne 4908
mp 4335 1070 4909
intro 4910
gen 4911
mp 4236 4324 4912
intro 4913
dne 4914
intro 4915
= 25 168
imp 4917 89
all 4918
imp 4919 89
imp 186 108
imp 4920 4921
spec 124 193 4530
spec 4922 17 4923
spec 102 1 1070
mp 102 4924 4925
mp 502 4926 1070
mp 363 4916 4927
intro 4928
intro 4929
gen 4930
mp 4260 4323 4931
mp 4239 4247 4932
intro 4933
intro 4934
intro 4935
gen 4936
gen 4937
gen 4938
gen 4939
mp 738 4226 4940
intro 4941
+ 549 5
= 4943 255
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 690 4948
imp 4949 89
+ 549 17
= 4951 255
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 539 4956
imp 4957 89
= 739 4363
imp 4959 89
all 4960
imp 4961 89
* 4363 1
+ 4963 112
= 4964 591
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4962 4969
imp 4970 89
= 7 4363
imp 4972 89
all 4973
imp 4974 89
+ 4963 5
= 4976 591
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4975 4981
imp 4982 89
imp 4983 1737
imp 4971 4984
* 4398 1
+ 4986 17
= 4987 598
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4402 4992
imp 4993 89
= 7 4398
imp 4995 89
all 4996
imp 4997 89
+ 4986 5
= 4999 598
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4998 5004
imp 5005 89
imp 5006 104
imp 4994 5007
all 5008
= 661 764
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 660 5014
imp 5015 89
= 388 764
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 386 5021
imp 5022 89
imp 5023 104
imp 5016 5024
all 5025
all 5026
spec 680 127 1070
spec 5027 240 5028
spec 5009 5 5029
spec 4985 1 5030
+ 4368 5
= 591 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 4975 5037
imp 5038 89
imp 5039 4983
* 593 1
+ 5041 5
= 5042 598
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 597 5047
imp 5048 89
imp 607 5049
all 5050
= 764 247
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 245 5056
imp 5057 89
= 402 764
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 245 5063
imp 5064 89
imp 5058 5065
all 5066
all 5067
spec 685 127 1070
spec 5068 112 5069
spec 5051 17 5070
spec 5040 5 5071
mp 548 5072 1070
mp 4958 5031 5073
spec 5040 1 5071
mp 698 5075 1070
mp 4950 5074 5076
intro 5077
intro 5078
gen 5079
gen 5080
gen 5081
gen 5082
gen 5083
mp 705 4942 5084
intro 5085
mp 245 1070 1070
intro 5087
intro 5088
mp 253 1070 5089
intro 5090
dne 5091
mp 245 1070 5092
mp 251 1070 1070
intro 5094
intro 5095
mp 253 1070 5096
intro 5097
dne 5098
spec 4953 1 1070
* 507 5
+ 5101 17
= 5102 1
= 1 255
refl 127
law 5105
subst 5104 127 247 1070 5106
= 5102 42
= 549 540
spec 66 241 1070
spec 5109 1 5110
refl 402
law 5112
subst 5108 401 246 5111 5113
subst 5103 247 127 5107 5114
mp 403 5100 5115
intro 5116
mp 4955 1070 5117
intro 5118
gen 5119
mp 250 5099 5120
intro 5121
dne 5122
mp 406 5093 5123
intro 5124
intro 5125
gen 5126
gen 5127
gen 5128
gen 5129
mp 686 5086 5130
intro 5131
imp 647 89
all 5133
= 112 17
+ 642 17
= 643 5136
+ 1 127
= 5138 4032
= 127 112
imp 5139 5140
+ 1 255
= 5142 13
= 255 5
imp 5143 5144
all 5145
spec 46 112 1070
spec 5146 17 5147
spec 5141 642 5148
* 637 17
+ 5150 127
= 5151 1
= 591 1
* 637 1
+ 5154 112
+ 5150 112
= 5155 5156
imp 363 1737
imp 121 5158
spec 214 5 1070
spec 5159 1 5160
= 739 637
imp 5162 89
all 5163
imp 5164 89
= 293 863
imp 5166 89
all 5167
imp 5168 89
+ 937 112
= 5170 591
+ 5154 127
= 5172 591
imp 5173 204
imp 5171 5174
imp 5169 5175
= 3846 1950
imp 5177 89
all 5178
imp 5179 89
+ 1183 127
= 5181 598
* 863 1
+ 5183 255
= 5184 598
imp 5185 204
imp 5182 5186
imp 5180 5187
all 5188
= 4041 1999
imp 5190 89
all 5191
imp 5192 89
+ 4042 255
= 5194 764
* 1950 1
+ 5196 17
= 5197 764
imp 5198 204
imp 5195 5199
imp 5193 5200
all 5201
all 5202
= 293 1942
imp 5204 89
all 5205
imp 5206 89
* 1999 5
+ 5208 112
= 5209 797
* 1999 1
+ 5211 17
= 5212 797
imp 5213 204
imp 5210 5214
imp 5207 5215
all 5216
all 5217
all 5218
= 643 1007
= 646 1007
imp 5221 204
imp 5220 5222
imp 641 5223
all 5224
all 5225
all 5226
all 5227
spec 655 255 1070
spec 5228 127 5229
spec 5219 17 5230
spec 5203 112 5231
spec 5189 1 5232
spec 5176 5 5233
mp 5165 5234 1070
mp 647 5235 1070
mp 644 5236 1070
mp 108 5161 5237
= 3846 863
imp 5239 89
all 5240
imp 5241 89
= 5151 591
= 5155 591
imp 5244 363
imp 5243 5245
imp 5242 5246
= 4041 1950
imp 5248 89
all 5249
imp 5250 89
+ 1183 255
= 5252 598
+ 5183 127
= 5254 598
imp 5255 204
imp 5253 5256
imp 5251 5257
all 5258
= 3171 1999
imp 5260 89
all 5261
imp 5262 89
+ 4042 591
= 5264 764
imp 5265 5199
imp 5263 5266
all 5267
all 5268
spec 5219 112 5230
spec 5269 17 5270
spec 5259 5 5271
spec 5247 1 5272
mp 641 5273 1070
mp 644 5274 1070
mp 647 5275 1070
mp 204 5238 5276
subst 3136 5 1 5277 3138
subst 1739 1 5 5278 1741
refl 5136
law 5280
subst 5157 5 1 5279 5281
= 1 5170
refl 646
law 5284
subst 5283 646 255 1070 5285
subst 5153 646 5136 5282 5286
subst 5152 255 5136 5287 1070
mp 5137 5149 5288
mp 5135 1070 5289
intro 5290
gen 5291
mp 5134 1070 5292
intro 5293
dne 5294
mp 37 1070 5295
intro 5296
gen 5297
mp 664 1070 5298
intro 5299
dne 5300
intro 5301
mp 672 1070 1070
intro 5303
intro 5304
mp 674 1070 5305
intro 5306
dne 5307
mp 672 5302 5308
intro 5309
mp 386 1070 1070
intro 5311
intro 5312
mp 674 1070 5313
intro 5314
dne 5315
mp 386 5310 5316
intro 5317
mp 675 5318 1070
intro 5319
mp 665 1070 1070
intro 5321
intro 5322
mp 667 1070 5323
intro 5324
dne 5325
mp 665 5320 5326
intro 5327
mp 660 1070 1070
intro 5329
intro 5330
mp 667 1070 5331
intro 5332
dne 5333
mp 660 5328 5334
intro 5335
mp 668 5336 1070
intro 5337
intro 5338
gen 5339
gen 5340
gen 5341
gen 5342
mp 681 5132 5343
intro 5344
s 5151
+ 5346 1
= 5347 5151
imp 5348 89
all 5349
imp 5350 89
spec 181 643 1070
+ 5170 1
= 5353 5151
imp 5354 89
all 5355
imp 5356 89
= 5347 5170
imp 5358 89
all 5359
imp 5360 89
* 863 112
+ 5362 255
s 5363
+ 5364 1
* 863 17
+ 5366 127
= 5365 5367
imp 5368 89
all 5369
imp 5370 89
+ 5367 1
= 5372 5
imp 5373 89
all 5374
imp 5375 89
= 5365 5
imp 5377 89
all 5378
imp 5379 89
imp 5376 5380
imp 5371 5381
* 1950 127
+ 5383 591
s 5384
+ 5385 1
= 5386 17
imp 5387 89
all 5388
imp 5389 89
= 5386 5
imp 5391 89
all 5392
imp 5393 89
imp 108 5394
imp 5390 5395
all 5396
s 643
spec 125 5398 1070
spec 5397 646 5399
spec 5382 643 5400
+ 5150 637
+ 5402 1
= 5403 5170
imp 5404 89
all 5405
imp 5406 89
= 5347 5402
imp 5408 89
all 5409
imp 5410 89
+ 5362 863
= 5365 5412
imp 5413 89
all 5414
imp 5415 89
+ 5412 1
= 5417 5
imp 5418 89
all 5419
imp 5420 89
imp 5421 5380
imp 5416 5422
+ 642 292
spec 5397 5424 5399
spec 5423 646 5425
+ 5150 292
+ 5427 1
= 5428 5402
imp 5429 89
all 5430
imp 5431 89
= 5347 5427
imp 5433 89
all 5434
imp 5435 89
+ 5362 637
= 5365 5437
imp 5438 89
all 5439
imp 5440 89
+ 5437 1
= 5442 5
imp 5443 89
all 5444
imp 5445 89
imp 5446 5380
imp 5441 5447
+ 642 382
spec 5397 5449 5399
spec 5448 5424 5450
= 5398 5449
= 5346 1
imp 5453 5380
spec 110 5398 1070
spec 5454 5449 5455
= 1 5427
addS 642 112
law 5458
refl 5449
law 5460
subst 5457 5449 5398 5459 5461
mp 5452 5456 5462
mp 5436 5451 5463
+ 5150 1
= 5465 5150
imp 5466 89
all 5467
imp 5468 89
+ 5362 1
= 5470 5362
imp 5471 89
all 5472
imp 5473 89
= 3846 5
imp 5475 89
all 5476
imp 5477 89
+ 5362 5
= 5442 5479
imp 5480 89
all 5481
imp 5482 89
imp 5478 5483
imp 5474 5484
+ 5383 1
= 5486 5383
imp 5487 89
all 5488
imp 5489 89
+ 5383 17
+ 5491 1
+ 5383 5
= 5492 5493
imp 5494 89
all 5495
imp 5496 89
imp 108 5497
imp 5490 5498
all 5499
+ 3285 1
= 5501 112
imp 5502 89
all 5503
imp 5504 89
+ 3285 17
+ 5506 1
= 5507 135
imp 5508 89
all 5509
imp 5510 89
imp 108 5511
imp 5505 5512
all 5513
all 5514
spec 144 642 1070
spec 5515 642 5516
spec 5500 382 5517
spec 5485 292 5518
spec 92 642 1070
mp 5469 5519 5520
mp 641 5521 1070
mp 5432 5464 5522
mp 5411 5426 5523
+ 937 1
= 5525 5170
imp 5526 89
all 5527
imp 5528 89
= 5403 937
imp 5530 89
all 5531
imp 5532 89
= 5417 5366
imp 5534 89
all 5535
imp 5536 89
+ 5366 1
= 5538 5
imp 5539 89
all 5540
imp 5541 89
imp 5542 5421
imp 5537 5543
+ 5383 1950
+ 5545 1
= 5546 17
imp 5547 89
all 5548
imp 5549 89
= 5546 5
imp 5551 89
all 5552
imp 5553 89
imp 108 5554
imp 5550 5555
all 5556
spec 125 5424 1070
spec 5557 645 5558
spec 5544 646 5559
* 637 168
+ 5561 1
= 5562 937
imp 5563 89
all 5564
imp 5565 89
= 5403 5561
imp 5567 89
all 5568
imp 5569 89
* 863 382
= 5417 5571
imp 5572 89
all 5573
imp 5574 89
+ 5571 1
= 5576 5
imp 5577 89
all 5578
imp 5579 89
imp 5580 5421
imp 5575 5581
* 292 6
spec 5557 5583 5558
spec 5582 645 5584
= 5424 5583
= 5402 1
imp 5587 5421
spec 110 5424 1070
spec 5588 5583 5589
= 1 5561
mulS 292 5
law 5592
refl 5583
law 5594
subst 5591 5583 5424 5593 5595
mp 5586 5590 5596
mp 5570 5585 5597
= 3846 637
imp 5599 89
all 5600
imp 5601 89
= 4041 863
imp 5603 89
all 5604
imp 5605 89
= 5576 1183
imp 5607 89
all 5608
imp 5609 89
imp 1309 5610
imp 5606 5611
= 3171 1950
imp 5613 89
all 5614
imp 5615 89
* 1950 17
+ 5617 1
= 5618 4042
imp 5619 89
all 5620
imp 5621 89
imp 108 5622
imp 5616 5623
all 5624
= 3184 112
imp 5626 89
all 5627
imp 5628 89
* 1999 17
+ 5630 1
= 5631 148
imp 5632 89
all 5633
imp 5634 89
imp 108 5635
imp 5629 5636
all 5637
all 5638
spec 157 292 1070
spec 5639 292 5640
spec 5625 6 5641
spec 5612 1 5642
spec 92 292 1070
mp 5602 5643 5644
mp 186 5645 1070
mp 5566 5598 5646
mp 5533 5560 5647
= 646 646
spec 5527 17 1070
mp 5649 5650 5285
intro 5651
mp 5529 5648 5652
mp 5407 5524 5653
mp 5361 5401 5654
= 646 643
= 5170 1
imp 5657 5376
spec 110 646 1070
spec 5658 643 5659
= 1 5151
refl 643
law 5662
subst 5661 643 255 1070 5663
subst 5657 255 643 5664 1070
mp 5656 5660 5665
mp 5357 5655 5666
mp 5351 5352 5667
intro 5668
imp 204 89
spec 321 1 1070
spec 320 5 5671
mp 5670 5672 1070
mp 186 5669 5673
intro 5674
dne 5675
intro 5676
intro 5677
intro 5678
gen 5679
gen 5680
gen 5681
gen 5682
gen 5683
gen 5684
mp 656 5345 5685
intro 5686
+ 5 246
= 5688 127
spec 4525 246 1070
* 5 507
+ 17 5691
= 5692 1
= 25 42
spec 15 5 1070
spec 5694 246 5695
subst 5693 247 127 5107 5696
mp 5689 5690 5697
intro 5698
mp 4527 1070 5699
intro 5700
gen 5701
mp 250 5099 5702
intro 5703
dne 5704
intro 5705
gen 5706
gen 5707
gen 5708
gen 5709
mp 636 5687 5710
intro 5711
* 6 255
s 5713
* 5714 1
* 4363 17
s 5716
= 5715 5717
imp 5718 89
all 5719
imp 5720 89
imp 2472 5721
all 5722
imp 5723 89
all 5724
imp 204 451
imp 331 5726
all 5727
* 6 591
s 5729
* 5730 1
* 2876 17
s 5732
= 5731 5733
imp 5734 89
all 5735
imp 5736 89
imp 502 5737
all 5738
imp 5739 89
all 5740
imp 5741 89
imp 5728 5742
imp 443 5743
spec 521 17 1070
spec 5744 5 5745
mp 572 5746 1070
mp 579 5747 1070
+ 4368 112
= 5 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 4962 5754
imp 5755 89
imp 773 3978
imp 757 5757
all 5758
all 5759
imp 5760 89
imp 5756 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
s 5101
* 506 255
+ 5768 17
* 5767 5769
+ 255 5770
= 5771 541
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 539 5776
imp 5777 89
* 4398 112
s 5779
* 4397 598
+ 5781 127
* 5780 5782
+ 598 5783
= 5784 600
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 597 5789
imp 5790 89
imp 607 5791
imp 590 5792
all 5793
all 5794
imp 5795 89
imp 5778 5796
imp 5797 89
s 401
* 240 127
+ 5800 5
* 5799 5801
+ 127 5802
spec 5764 5803 1070
= 25 506
imp 5805 89
all 5806
imp 5807 89
imp 121 2483
spec 175 5 1070
spec 5809 240 5810
= 128 506
imp 5812 89
all 5813
imp 5814 89
= 25 127
imp 5816 89
all 5817
imp 5818 89
= 113 255
imp 5820 89
all 5821
imp 5822 89
imp 1719 121
imp 5823 5824
= 128 17
imp 5826 89
all 5827
imp 5828 89
imp 108 709
imp 5829 5830
all 5831
spec 125 5 1070
spec 5832 112 5833
spec 5825 240 5834
mp 5819 5835 1070
+ 2760 1
= 5837 506
imp 5838 89
all 5839
imp 5840 89
= 128 2760
imp 5842 89
all 5843
imp 5844 89
* 51 255
= 1001 5846
imp 5847 89
all 5848
imp 5849 89
+ 5846 1
= 5851 5
imp 5852 89
all 5853
imp 5854 89
imp 5855 1719
imp 5850 5856
= 1100 17
imp 5858 89
all 5859
imp 5860 89
imp 108 3761
imp 5861 5862
all 5863
spec 125 112 1070
spec 5864 1668 5865
spec 5857 240 5866
= 112 1668
imp 4755 1719
spec 110 112 1070
spec 5869 1668 5870
= 1 2760
spec 56 112 1070
refl 1668
law 5874
subst 5872 1668 112 5873 5875
mp 5868 5871 5876
mp 5845 5867 5877
= 128 127
imp 5879 89
all 5880
imp 5881 89
= 298 382
imp 5883 89
all 5884
imp 5885 89
= 298 292
imp 5887 89
all 5888
imp 5889 89
= 5851 642
imp 5891 89
all 5892
imp 5893 89
imp 1719 5894
imp 5890 5895
= 298 637
imp 5897 89
all 5898
imp 5899 89
+ 1590 1
= 5901 937
imp 5902 89
all 5903
imp 5904 89
imp 108 5905
imp 5900 5906
all 5907
= 5901 148
imp 5909 89
all 5910
imp 5911 89
imp 108 5912
imp 572 5913
all 5914
all 5915
spec 157 51 1070
spec 5916 168 5917
spec 5908 112 5918
spec 5896 112 5919
spec 326 17 1070
mp 5886 5920 5921
spec 92 112 1070
mp 5882 5922 5923
mp 5841 5878 5924
mp 5815 5836 5925
mp 5808 5811 5926
mp 539 1070 5927
* 1 5801
+ 5929 127
* 5930 241
+ 5931 5
= 5803 5932
spec 5773 5930 1070
s 549
* 5935 5769
+ 255 5936
* 1 5769
+ 5938 255
* 5939 507
+ 5940 17
= 5937 5941
s 4963
* 4362 591
+ 5944 5
* 5943 5945
+ 591 5946
* 1 5945
+ 5948 591
* 5949 4363
+ 5950 5
= 5947 5951
all 5952
s 4986
* 4397 17
+ 5955 5
* 5954 5956
+ 17 5957
* 1 5956
+ 5959 17
* 5960 4398
+ 5961 5
= 5958 5962
all 5963
all 5964
spec 534 240 1070
spec 5965 127 5966
spec 5953 5 5967
spec 5942 1 5968
mp 5933 5934 5969
intro 5970
mp 5775 5928 5971
intro 5972
mp 5778 1070 5973
= 5041 5783
imp 5975 89
all 5976
imp 5977 89
* 3450 1
= 5979 5
imp 5980 89
all 5981
imp 5982 89
+ 764 5
= 5984 3487
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 3486 5989
imp 5990 89
imp 5983 5991
imp 3494 5992
+ 5944 112
* 5717 5994
= 169 3496
imp 5996 89
all 5997
imp 5998 89
+ 3501 17
= 797 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5999 6005
imp 6006 89
* 3496 1
= 6008 5
imp 6009 89
all 6010
imp 6011 89
+ 797 5
= 6013 6000
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 5999 6018
imp 6019 89
imp 6012 6020
imp 6007 6021
all 6022
= 169 4118
imp 6024 89
all 6025
imp 6026 89
+ 4123 17
= 1007 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6027 6033
imp 6034 89
* 4118 1
= 6036 5
imp 6037 89
all 6038
imp 6039 89
+ 1007 5
= 6041 6028
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6027 6046
imp 6047 89
imp 6040 6048
imp 6035 6049
all 6050
all 6051
= 1108 541
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 539 6057
imp 6058 89
+ 1108 5
= 6060 541
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 539 6065
imp 6066 89
imp 553 6067
imp 6059 6068
all 6069
all 6070
all 6071
spec 567 591 1070
spec 6072 255 6073
spec 6052 5 6074
spec 6023 1 6075
spec 5993 5995 6076
mp 607 6077 1070
= 5041 5780
imp 6079 89
all 6080
imp 6081 89
* 863 598
s 6083
* 6084 127
s 6085
= 5979 6086
imp 6087 89
all 6088
imp 6089 89
* 6086 5
= 5979 6091
imp 6092 89
all 6093
imp 6094 89
imp 6090 6095
= 6008 17
imp 6097 89
all 6098
imp 6099 89
= 6008 69
imp 6101 89
all 6102
imp 6103 89
imp 6100 6104
all 6105
spec 351 5714 1070
spec 6106 5717 6107
spec 6096 5994 6108
= 7 591
imp 6110 89
all 6111
imp 6112 89
* 6 598
s 6114
* 6115 1
= 6116 6086
imp 6117 89
all 6118
imp 6119 89
imp 6113 6120
spec 6121 5 1070
mp 590 6122 1070
mp 6082 6109 6123
mp 5978 6078 6124
intro 6125
intro 6126
gen 6127
gen 6128
mp 5795 5974 6129
intro 6130
mp 5798 5804 6131
intro 6132
mp 5766 1070 6133
intro 6134
gen 6135
mp 5725 5748 6136
intro 6137
dne 6138
intro 6139
intro 6140
intro 6141
gen 6142
gen 6143
gen 6144
gen 6145
mp 631 5712 6146
intro 6147
mp 539 1070 1070
intro 6149
intro 6150
mp 547 1070 6151
intro 6152
dne 6153
mp 539 1070 6154
mp 545 1070 1070
intro 6156
intro 6157
mp 547 1070 6158
intro 6159
dne 6160
+ 591 17
= 6162 5749
imp 6163 89
all 6164
imp 6165 89
= 4963 17
imp 6167 89
all 6168
+ 598 112
+ 4403 127
= 6170 6171
imp 6172 89
all 6173
imp 6174 89
* 8 4363
+ 6176 112
= 6162 6177
spec 6173 8 1070
* 18 4398
+ 6180 127
= 4032 6181
* 5 4363
+ 6183 112
= 1 598
refl 591
law 6186
subst 6185 591 6184 1070 6187
* 17 4398
+ 6189 127
+ 6190 1
= 6191 6181
= 1 112
* 4398 5
= 1 6194
refl 4963
law 6196
subst 6195 4963 17 1070 6197
refl 17
law 6199
subst 6193 17 4963 6198 6200
+ 6190 6194
= 6202 1
* 127 255
* 1 6204
* 1 255
* 5 6204
+ 256 112
+ 6207 6208
+ 5 6209
+ 6206 6210
+ 6205 6211
+ 1 6212
= 1 6181
= 6181 1
+ 6207 256
+ 5 6216
+ 6206 6217
+ 6205 6218
+ 1 6219
+ 6220 112
* 255 591
* 5 6222
* 17 6222
* 17 591
+ 6224 6225
+ 17 6226
+ 2220 6227
+ 6223 6228
+ 5 6229
+ 6230 127
= 6231 1
+ 6219 112
+ 1 6233
+ 6229 127
+ 5 6235
= 6236 8
= 6235 1
+ 6218 112
+ 6205 6239
+ 6228 127
+ 6223 6241
+ 6223 1
= 6242 6243
= 6241 1
+ 6217 112
+ 6206 6246
+ 6227 127
+ 2220 6248
+ 2220 1
= 6249 6250
= 6248 1
+ 6216 112
+ 5 6253
+ 6226 127
+ 17 6255
= 6256 25
+ 6226 1
+ 6225 1
+ 6224 6259
= 6258 6260
* 591 598
* 112 6262
+ 6263 5
+ 6264 1
+ 6263 8
= 6265 6266
all 6267
spec 23 6207 1070
spec 6268 256 6269
spec 6261 112 6270
refl 6254
law 6272
subst 6257 6253 6209 6271 6273
+ 6227 1
+ 17 6258
= 6275 6276
+ 112 8
= 159 6278
all 6279
spec 23 5 1070
spec 6280 6216 6281
spec 6277 112 6282
subst 6252 6254 6210 6274 6283
refl 6247
law 6285
subst 6251 6246 6210 6284 6286
+ 6228 1
+ 2220 6275
= 6288 6289
* 17 598
+ 6291 5
+ 6292 1
+ 6291 8
= 6293 6294
all 6295
spec 23 6206 1070
spec 6296 6217 6297
spec 6290 112 6298
subst 6245 6247 6211 6287 6299
refl 6240
law 6301
subst 6244 6239 6211 6300 6302
+ 6229 1
+ 6223 6288
= 6304 6305
* 17 6262
+ 6307 5
+ 6308 1
+ 6307 8
= 6309 6310
all 6311
spec 23 6205 1070
spec 6312 6218 6313
spec 6306 112 6314
subst 6238 6240 6212 6303 6315
refl 6234
law 6317
subst 6237 6233 6212 6316 6318
+ 6230 1
+ 5 6304
= 6320 6321
spec 23 1 1070
spec 22 6219 6323
spec 6322 112 6324
subst 6232 6234 6213 6319 6325
= 6181 5138
= 6180 1
+ 6204 255
+ 51 6329
* 13 6330
+ 5 17
+ 6222 591
+ 51 6333
* 6332 6334
= 6335 1
+ 6205 6206
+ 1 6337
+ 6338 6217
+ 6223 2220
+ 5 6340
+ 6341 6227
= 6342 1
+ 6337 6217
+ 1 6344
+ 6340 6227
+ 5 6346
= 6347 8
+ 6340 1
+ 6223 6250
= 6349 6350
spec 6312 6206 6313
spec 6351 6217 6352
refl 6345
law 6354
subst 6348 6344 6219 6353 6355
+ 6341 1
+ 5 6349
= 6357 6358
spec 22 6337 6323
spec 6359 6217 6360
subst 6343 6345 6220 6356 6361
* 1 6330
* 5 6330
+ 6363 6364
* 5 6334
* 17 6334
+ 6366 6367
= 6368 1
+ 6338 6364
+ 6341 6367
= 6371 6357
= 6367 1
* 5 51
* 5 6329
+ 6374 6375
* 17 51
* 17 6333
+ 6377 6378
= 6379 1
+ 5 6375
+ 17 6378
= 6382 25
+ 6222 1
* 17 6384
+ 6224 70
= 6385 6386
* 112 8
+ 148 340
= 6388 6389
all 6390
spec 74 5 1070
spec 6391 6204 6392
spec 6387 255 6393
refl 6381
law 6395
subst 6383 6375 6216 6394 6396
+ 1 6378
= 6379 6398
spec 53 5 1070
refl 6376
law 6401
subst 6399 6374 5 6400 6402
subst 6380 6381 6217 6397 6403
* 17 298
+ 6377 70
= 6405 6406
spec 6391 51 6392
spec 6407 6329 6408
subst 6373 6376 6217 6404 6409
refl 6370
law 6411
subst 6372 6364 6217 6410 6412
+ 1 6367
= 6368 6414
= 6366 1
* 1 6329
+ 52 6417
* 5 6333
+ 6374 6419
= 6420 1
+ 1 6417
+ 5 6419
= 6423 8
* 5 6384
+ 6223 59
= 6425 6426
spec 74 1 1070
spec 73 6204 6428
spec 6427 255 6429
refl 6422
law 6431
subst 6424 6417 6337 6430 6432
+ 1 6419
= 6420 6434
spec 53 1 1070
refl 6418
law 6437
subst 6435 52 1 6436 6438
subst 6421 6422 6338 6433 6439
* 5 298
+ 6374 59
= 6441 6442
spec 73 51 6428
spec 6443 6329 6444
subst 6416 6418 6338 6440 6445
refl 6365
law 6447
subst 6415 6363 6338 6446 6448
subst 6369 6370 6339 6413 6449
* 6332 1
+ 59 70
= 6451 6452
spec 80 1 1070
spec 79 5 6454
spec 6453 6330 6455
subst 6336 6365 6339 6450 6456
subst 6336 6339 6220 6362 6457
* 13 4363
* 6332 4398
= 6460 6451
= 4398 1
+ 6329 51
+ 6333 51
= 6464 1
+ 51 255
+ 6204 6466
+ 6222 298
+ 51 6384
= 6468 6469
+ 6262 8
+ 6262 1
+ 5 6472
= 6471 6473
all 6474
spec 34 6204 1070
spec 6475 51 6476
spec 6470 255 6477
+ 255 51
+ 6204 6479
+ 591 51
+ 6222 6481
= 6482 6384
+ 1 591
= 1100 6484
spec 15 255 1070
spec 6485 51 6486
refl 6480
law 6488
subst 6483 6479 6466 6487 6489
+ 6333 1
+ 6222 1100
= 6491 6492
+ 6262 5
+ 6494 1
= 6495 6471
all 6496
spec 23 6204 1070
spec 6497 255 6498
spec 6493 51 6499
subst 6465 6480 6467 6490 6500
subst 6465 6467 6330 6478 6501
s 6329
= 1 6464
+ 6329 0
s 6505
+ 6333 0
s 6507
= 6508 193
add0 6329
law 6510
refl 6506
law 6512
subst 6509 6505 6329 6511 6513
addS 6329 0
law 6515
subst 6465 6506 6503 6514 6516
refl 6463
law 6518
subst 6504 6463 6503 6517 6519
= 4398 193
= 4397 1
+ 51 127
* 6523 255
* 6466 591
= 6525 1
+ 255 6204
spec 6485 6204 6486
+ 5846 6204
* 51 591
+ 6530 6222
+ 1 6222
= 6531 6532
spec 56 255 1070
refl 6529
law 6535
subst 6533 5846 255 6534 6536
* 6466 1
+ 55 1047
= 6538 6539
+ 51 5
* 6541 1
+ 55 59
= 6542 6543
all 6544
spec 80 51 1070
spec 6545 127 6546
spec 6540 255 6547
subst 6526 6529 6527 6537 6548
subst 6526 6527 6329 6528 6549
= 4397 2108
= 637 1
+ 127 51
= 1001 5142
spec 15 127 1070
spec 6554 51 6555
= 1 6479
= 6479 1
+ 127 0
s 6559
+ 255 0
s 6561
= 6562 193
add0 127
law 6564
refl 6560
law 6566
subst 6563 6559 127 6565 6567
addS 127 0
law 6569
subst 6558 6560 292 6568 6570
refl 6553
law 6572
subst 6557 6553 292 6571 6573
subst 6552 6553 6523 6556 6574
refl 4362
law 6576
subst 6551 292 6523 6575 6577
subst 6522 6524 6329 6550 6578
refl 4363
law 6580
subst 6521 4362 6329 6579 6581
subst 6462 6503 6463 6520 6582
subst 6462 6463 6330 6502 6583
refl 6459
law 6585
subst 6461 4363 6330 6584 6586
= 6180 4403
spec 5694 1 5695
refl 6176
law 6590
subst 6588 8 13 6589 6591
subst 6328 6459 6331 6587 6592
subst 6328 6331 6220 6458 6593
refl 6177
law 6595
subst 6327 6176 6220 6594 6596
subst 6215 6221 6213 6326 6597
subst 6214 6177 6213 6598 6596
+ 6210 6338
+ 6225 127
+ 6224 6601
+ 17 6602
+ 6603 6341
= 6604 1
+ 6206 6209
+ 6205 6606
+ 1 6607
+ 5 6608
+ 2220 6602
+ 6223 6610
+ 5 6611
+ 17 6612
= 6613 1
+ 5 6607
+ 1 6615
+ 17 6611
+ 5 6617
= 6618 8
= 6617 1
+ 5 6606
+ 6205 6621
+ 17 6610
+ 6223 6623
= 6624 6243
+ 17 6250
+ 2220 25
= 6626 6627
+ 5 113
= 6278 6629
all 6630
spec 34 5 1070
spec 6631 6206 6632
spec 6628 6209 6633
refl 6622
law 6635
subst 6625 6621 6211 6634 6636
+ 17 6243
+ 6223 25
= 6638 6639
spec 6631 6205 6632
spec 6640 6606 6641
subst 6620 6622 6212 6637 6642
refl 6616
law 6644
subst 6619 6615 6212 6643 6645
spec 6631 1 6632
spec 32 6607 6647
subst 6614 6616 6213 6646 6648
+ 6209 6338
+ 5 6650
+ 6602 6341
+ 17 6652
= 6653 25
= 6652 1
+ 6206 6208
+ 6205 6656
+ 1 6657
+ 6207 6658
+ 2220 6601
+ 6223 6660
+ 5 6661
+ 6224 6662
= 6663 1
+ 6207 6657
+ 1 6665
+ 6224 6661
+ 5 6667
= 6668 8
= 6667 1
+ 6207 6656
+ 6205 6671
+ 6224 6660
+ 6223 6673
= 6674 6243
+ 6224 6250
+ 6224 1
+ 2220 6677
= 6676 6678
+ 6263 1
+ 5 6680
= 6266 6681
all 6682
spec 34 6207 1070
spec 6683 6206 6684
spec 6679 6208 6685
refl 6672
law 6687
subst 6675 6671 6606 6686 6688
+ 6224 6243
+ 6223 6677
= 6690 6691
spec 6683 6205 6684
spec 6692 6656 6693
subst 6670 6672 6607 6689 6694
refl 6666
law 6696
subst 6669 6665 6607 6695 6697
+ 6224 8
+ 5 6677
= 6699 6700
spec 6683 1 6684
spec 6701 6657 6702
subst 6664 6666 6608 6698 6703
+ 6208 6338
+ 6207 6705
+ 6601 6341
+ 6224 6707
= 6708 6677
= 6707 1
+ 6206 112
+ 6205 6711
+ 1 6712
+ 256 6713
+ 2220 127
+ 6223 6715
+ 5 6716
+ 6225 6717
= 6718 1
+ 256 6712
+ 1 6720
+ 6225 6716
+ 5 6722
= 6723 8
= 6722 1
+ 256 6711
+ 6205 6726
+ 6225 6715
+ 6223 6728
= 6729 6243
+ 6225 6250
+ 2220 6259
= 6731 6732
* 112 598
+ 6734 8
+ 6734 1
+ 5 6736
= 6735 6737
all 6738
spec 34 256 1070
spec 6739 6206 6740
spec 6733 112 6741
refl 6727
law 6743
subst 6730 6726 6656 6742 6744
+ 6225 6243
+ 6223 6259
= 6746 6747
spec 6739 6205 6740
spec 6748 6711 6749
subst 6725 6727 6657 6745 6750
refl 6721
law 6752
subst 6724 6720 6657 6751 6753
+ 6225 8
+ 5 6259
= 6755 6756
spec 6739 1 6740
spec 6757 6712 6758
subst 6719 6721 6658 6754 6759
+ 112 6338
+ 256 6761
+ 127 6341
+ 6225 6763
= 6764 6259
= 6763 1
+ 112 6337
+ 1 6767
+ 127 6340
+ 5 6769
= 6770 8
= 6769 1
+ 112 6206
+ 6205 6773
+ 127 2220
+ 6223 6775
= 6776 6243
= 128 5138
spec 15 112 1070
spec 6778 6206 6779
refl 6774
law 6781
subst 6777 6773 6711 6780 6782
+ 127 6243
+ 6223 128
= 6784 6785
+ 255 8
+ 5 1001
= 6787 6788
all 6789
spec 34 112 1070
spec 6790 6205 6791
spec 6786 6206 6792
subst 6772 6774 6712 6783 6793
refl 6768
law 6795
subst 6771 6767 6712 6794 6796
+ 127 8
+ 5 128
= 6798 6799
spec 6790 1 6791
spec 6800 6337 6801
subst 6766 6768 6713 6797 6802
refl 6762
law 6804
subst 6765 6761 6713 6803 6805
+ 6601 1
+ 6225 128
= 6807 6808
+ 6734 5
+ 6810 1
= 6811 6735
all 6812
spec 23 256 1070
spec 6813 112 6814
spec 6809 6338 6815
subst 6710 6762 6714 6806 6816
subst 6710 6714 6658 6760 6817
refl 6706
law 6819
subst 6709 6705 6658 6818 6820
+ 6602 1
+ 6224 6807
= 6822 6823
spec 6268 6208 6269
spec 6824 6338 6825
subst 6655 6706 6659 6821 6826
subst 6655 6659 6608 6704 6827
refl 6651
law 6829
subst 6654 6650 6608 6828 6830
+ 6603 1
+ 17 6822
= 6832 6833
spec 6280 6209 6281
spec 6834 6338 6835
subst 6605 6651 6609 6831 6836
subst 6605 6609 6213 6649 6837
+ 6210 4963
+ 6603 6194
= 6840 6832
= 6194 1
* 6330 1
* 6334 5
= 6844 1
* 6329 1
+ 55 6846
* 6333 5
+ 221 6848
= 6849 1
+ 1 6846
+ 5 6848
= 6852 8
= 6848 1
* 6204 1
+ 6855 1047
* 6222 5
+ 6857 1693
= 6858 1
+ 6205 1047
+ 6223 1693
= 6861 6243
= 1151 2108
spec 66 255 1070
spec 6863 1 6864
refl 6860
law 6866
subst 6862 1047 6206 6865 6867
+ 1 1693
= 6858 6869
= 6857 1
* 127 6206
* 255 2220
= 6873 1
* 1 127
* 6875 255
* 256 1
* 5 1047
= 6877 6878
spec 85 127 2237
spec 6879 255 6880
* 976 255
* 1685 591
= 6883 2108
= 1047 6206
spec 66 127 1070
spec 6885 1 6886
refl 6882
law 6888
subst 6884 976 6875 6887 6889
= 1 6883
* 1685 1
* 255 59
= 6892 6893
* 1693 1
* 591 59
= 6895 6896
all 6897
spec 86 127 1070
spec 6898 1 6899
spec 6894 255 6900
subst 6891 6882 6872 6901 6889
subst 6874 6882 6876 6890 6902
subst 6874 6876 6205 6881 6903
* 127 1047
* 255 1693
= 6906 1047
refl 6905
law 6908
subst 6907 1047 6206 6865 6909
* 6222 1
* 255 1151
= 6911 6912
spec 6898 255 6899
spec 6913 1 6914
subst 6871 6905 6872 6910 6915
subst 6871 6872 6205 6904 6916
refl 6856
law 6918
subst 6870 6855 6205 6917 6919
subst 6859 6860 6337 6868 6920
* 6333 1
+ 6911 1151
= 6922 6923
* 6494 1
* 6262 1
+ 6926 59
= 6925 6927
all 6928
spec 80 6204 1070
spec 6929 255 6930
spec 6924 1 6931
subst 6854 6856 6337 6921 6932
refl 6851
law 6934
subst 6853 6846 6337 6933 6935
+ 1 6848
= 6849 6937
refl 6847
law 6939
subst 6938 55 1 1468 6940
subst 6850 6851 6338 6936 6941
* 6334 1
+ 55 6922
= 6943 6944
spec 6545 6329 6546
spec 6945 1 6946
subst 6845 6847 6338 6942 6947
= 6194 64
subst 6949 4363 6330 6584 6197
subst 6842 6843 6338 6948 6950
refl 6839
law 6952
subst 6841 4963 6338 6951 6953
+ 1 6194
= 6202 6955
= 6190 1
= 6190 5138
= 6189 1
= 6189 70
refl 6183
law 6961
subst 6960 4363 6330 6584 6962
subst 6959 6364 6217 6410 6963
refl 6184
law 6965
subst 6958 6183 6217 6964 6966
subst 6957 6246 6210 6284 6967
+ 6184 4963
refl 6969
law 6970
subst 6956 6184 6210 6968 6971
subst 6203 6839 6600 6954 6972
subst 6203 6600 6213 6838 6973
subst 6203 6213 6177 6599 6974
subst 6192 4963 17 6201 6975
subst 6182 6184 591 6188 6976
mp 6178 6179 6977
intro 6978
mp 6175 1070 6979
intro 6980
gen 6981
mp 6169 1070 6982
intro 6983
dne 6984
mp 6166 1070 6985
intro 6986
gen 6987
mp 544 6161 6988
intro 6989
dne 6990
mp 558 6155 6991
intro 6992
intro 6993
intro 6994
gen 6995
gen 6996
gen 6997
gen 6998
gen 6999
mp 568 6148 7000
intro 7001
* 127 112
+ 7003 17
* 740 7004
+ 112 7005
= 7006 1
* 5 112
* 1 7008
* 17 112
* 1 7010
* 112 112
* 17 7012
* 1 7013
+ 17 7010
+ 5 7015
+ 7014 7016
+ 7011 7017
+ 7009 7018
+ 64 7019
* 5 7004
+ 7021 112
* 7022 292
+ 7023 17
= 1 7024
= 7024 1
+ 7014 7015
+ 7011 7027
+ 7009 7028
+ 64 7029
+ 7030 5
* 5 2600
* 112 127
* 5 7033
* 127 127
* 112 7035
* 5 7036
+ 112 7033
+ 7037 7038
+ 7034 7039
+ 7032 7040
+ 2211 7041
+ 7042 17
= 7043 1
+ 7029 5
+ 64 7045
+ 7041 17
+ 2211 7047
+ 2211 1
= 7048 7049
= 7047 1
+ 7028 5
+ 7009 7052
+ 7040 17
+ 7032 7054
+ 7032 1
= 7055 7056
= 7054 1
+ 7027 5
+ 7011 7059
+ 7039 17
+ 7034 7061
+ 7034 1
= 7062 7063
= 7061 1
+ 7015 5
+ 7014 7066
+ 7038 17
+ 7037 7068
+ 7037 1
= 7069 7070
= 7068 1
+ 5 7010
+ 17 7073
+ 112 25
+ 17 113
= 7075 7076
all 6800
spec 34 17 1070
spec 7078 5 7079
spec 7077 7010 7080
+ 7010 5
+ 17 7082
+ 7033 17
+ 112 7084
= 7085 113
+ 7033 1
+ 1 7033
= 7087 7088
spec 15 7010 1070
spec 7089 5 7090
refl 7083
law 7092
subst 7086 7082 7073 7091 7093
+ 7038 1
+ 112 7087
= 7095 7096
+ 3833 1
= 7098 6798
all 7099
spec 23 17 1070
spec 7100 7010 7101
spec 7097 5 7102
subst 7072 7083 7074 7094 7103
subst 7072 7074 7016 7081 7104
refl 7067
law 7106
subst 7071 7066 7016 7105 7107
+ 7039 1
+ 7037 7095
= 7109 7110
* 255 255
* 127 7112
* 17 7113
+ 7114 5
+ 7115 1
+ 7114 8
= 7116 7117
all 7118
spec 23 7014 1070
spec 7119 7015 7120
spec 7111 5 7121
subst 7065 7067 7017 7108 7122
refl 7060
law 7124
subst 7064 7059 7017 7123 7125
+ 7040 1
+ 7034 7109
= 7127 7128
* 17 6204
+ 7130 5
+ 7131 1
+ 7130 8
= 7132 7133
all 7134
spec 23 7011 1070
spec 7135 7027 7136
spec 7129 5 7137
subst 7058 7060 7018 7126 7138
refl 7053
law 7140
subst 7057 7052 7018 7139 7141
+ 7041 1
+ 7032 7127
= 7143 7144
* 17 871
+ 7146 5
+ 7147 1
+ 7146 8
= 7148 7149
all 7150
spec 23 7009 1070
spec 7151 7028 7152
spec 7145 5 7153
subst 7051 7053 7019 7142 7154
refl 7046
law 7156
subst 7050 7045 7019 7155 7157
+ 7042 1
+ 2211 7143
= 7159 7160
+ 7082 1
+ 7010 8
= 7162 7163
all 7164
spec 23 64 1070
spec 7165 7029 7166
spec 7161 5 7167
subst 7044 7046 7020 7158 7168
= 7024 42
= 7023 1
+ 7011 17
+ 64 7172
+ 51 112
* 7173 7174
+ 7034 112
+ 2211 7176
* 7177 6523
= 7178 1
+ 64 7009
+ 7180 7028
+ 2211 7032
+ 7182 1
+ 2211 7056
= 7183 7184
spec 7165 7009 7166
spec 7185 7028 7186
* 64 7174
* 7172 7174
+ 7188 7189
* 2211 6523
* 7176 6523
+ 7191 7192
= 7193 1
+ 7180 7189
+ 7182 7192
= 7196 7183
= 7192 1
+ 7011 7014
+ 7199 7015
+ 7034 7037
+ 7201 1
+ 7034 7070
= 7202 7203
spec 7135 7014 7136
spec 7204 7015 7205
* 7011 7174
* 17 7174
+ 7207 7208
* 7034 6523
* 112 6523
+ 7210 7211
= 7212 1
+ 7199 7208
+ 7201 7211
= 7215 7202
= 7211 1
+ 6377 7010
* 112 51
+ 7219 7033
= 7220 7088
spec 53 17 1070
refl 7218
law 7223
subst 7221 6377 17 7222 7224
* 112 298
+ 7219 340
= 7226 7227
* 127 8
+ 1646 976
= 7229 7230
all 7231
spec 74 17 1070
spec 7232 51 7233
spec 7228 112 7234
subst 7217 7218 7015 7225 7235
refl 7214
law 7237
subst 7216 7208 7015 7236 7238
+ 1 7211
= 7212 7240
= 7210 1
* 7011 51
* 7011 112
+ 7243 7244
* 7034 51
* 7034 127
+ 7246 7247
= 7248 1
+ 7011 7244
+ 7034 7247
= 7251 7063
= 7247 1
* 7010 112
* 1 7254
* 7033 127
* 5 7256
= 7257 59
* 7033 1
* 112 976
= 7259 7260
* 1646 1
* 127 59
= 7262 7263
all 7264
spec 86 17 1070
spec 7265 112 7266
spec 7261 112 7267
refl 7255
law 7269
subst 7258 7254 7013 7268 7270
* 7034 1
* 5 7259
= 7272 7273
spec 85 7010 2237
spec 7274 112 7275
subst 7253 7255 7014 7271 7276
refl 7250
law 7278
subst 7252 7244 7014 7277 7279
+ 1 7247
= 7248 7281
spec 53 7011 1070
refl 7245
law 7284
subst 7282 7243 7011 7283 7285
subst 7249 7250 7199 7280 7286
* 7034 298
+ 7246 7272
= 7288 7289
* 7130 8
* 7130 5
* 7130 1
+ 7292 7293
= 7291 7294
all 7295
spec 74 7011 1070
spec 7296 51 7297
spec 7290 112 7298
subst 7242 7245 7199 7287 7299
refl 7209
law 7301
subst 7241 7207 7199 7300 7302
subst 7213 7214 7200 7239 7303
* 7176 1
+ 7272 340
= 7305 7306
* 7131 1
+ 7293 59
= 7308 7309
all 7310
spec 80 7011 1070
spec 7311 17 7312
spec 7307 7174 7313
subst 7198 7209 7200 7304 7314
subst 7198 7200 7028 7206 7315
refl 7195
law 7317
subst 7197 7189 7028 7316 7318
+ 1 7192
= 7193 7320
= 7191 1
* 64 51
* 64 112
+ 7323 7324
* 2211 51
* 2211 127
+ 7326 7327
= 7328 1
+ 64 7324
+ 2211 7327
= 7331 7049
* 2211 1
* 5 70
= 7333 7334
spec 85 5 2237
spec 7335 112 7336
refl 7330
law 7338
subst 7332 7324 7009 7337 7339
+ 1 7327
= 7328 7341
spec 53 64 1070
refl 7325
law 7344
subst 7342 7323 64 7343 7345
subst 7329 7330 7180 7340 7346
* 2211 298
+ 7326 7333
= 7348 7349
* 7010 8
* 7010 5
* 7010 1
+ 7352 7353
= 7351 7354
all 7355
spec 74 64 1070
spec 7356 51 7357
spec 7350 112 7358
subst 7322 7325 7180 7347 7359
refl 7190
law 7361
subst 7321 7188 7180 7360 7362
subst 7194 7195 7181 7319 7363
* 7177 1
+ 7333 7305
= 7365 7366
* 7082 1
+ 7353 59
= 7368 7369
all 7370
spec 80 64 1070
spec 7371 7172 7372
spec 7367 7174 7373
subst 7179 7190 7181 7364 7374
subst 7179 7181 7030 7187 7375
* 7173 382
* 7177 292
= 7378 7365
= 292 1
+ 112 51
spec 6778 51 6779
= 1 6553
= 6553 1
+ 112 0
s 7385
= 6560 193
add0 112
law 7388
refl 7386
law 7390
subst 7387 7385 112 7389 7391
addS 112 0
law 7393
subst 7384 7386 382 7392 7394
refl 7381
law 7396
subst 7383 7381 382 7395 7397
subst 7380 7381 7174 7382 7398
refl 7377
law 7400
subst 7379 382 7174 7399 7401
* 1 292
= 7023 7403
= 7022 1
+ 64 7011
+ 7406 17
+ 2211 7034
+ 7408 1
+ 2211 7063
= 7409 7410
spec 7165 7011 7166
spec 7411 17 7412
= 7022 4032
= 7021 1
* 1 7073
* 5 25
+ 2211 59
= 7417 7418
spec 73 5 6428
spec 7419 7010 7420
= 7021 59
= 7004 1
= 7004 42
= 976 6875
spec 66 112 1070
spec 7425 17 7426
refl 524
law 7428
subst 7424 432 7010 7427 7429
subst 7423 7082 7073 7091 7430
refl 527
law 7432
subst 7422 524 7073 7431 7433
subst 7415 7416 7406 7421 7434
refl 528
law 7436
subst 7414 527 7406 7435 7437
subst 7405 7407 7173 7413 7438
refl 529
law 7440
subst 7404 528 7173 7439 7441
subst 7171 7377 7175 7402 7442
subst 7171 7175 7030 7376 7443
refl 530
law 7445
subst 7170 529 7030 7444 7446
subst 7026 7031 7020 7169 7447
subst 7025 530 7020 7448 7446
+ 7014 7073
+ 7011 7450
+ 7009 7451
+ 64 7452
+ 17 7453
+ 17 7033
+ 7037 7455
+ 7034 7456
+ 7032 7457
+ 2211 7458
+ 112 7459
= 7460 1
+ 17 7452
+ 64 7462
+ 112 7458
+ 2211 7464
= 7465 7049
= 7464 1
+ 17 7451
+ 7009 7468
+ 112 7457
+ 7032 7470
= 7471 7056
= 7470 1
+ 17 7450
+ 7011 7474
+ 112 7456
+ 7034 7476
= 7477 7063
= 7476 1
+ 7014 7074
+ 112 7455
+ 7037 7481
= 7482 7070
refl 7480
law 7484
subst 7483 7074 7016 7081 7485
+ 112 7070
+ 7037 113
= 7487 7488
spec 7078 7014 7079
spec 7489 7073 7490
subst 7479 7480 7017 7486 7491
refl 7475
law 7493
subst 7478 7474 7017 7492 7494
+ 112 7063
+ 7034 113
= 7496 7497
spec 7078 7011 7079
spec 7498 7450 7499
subst 7473 7475 7018 7495 7500
refl 7469
law 7502
subst 7472 7468 7018 7501 7503
+ 112 7056
+ 7032 113
= 7505 7506
spec 7078 7009 7079
spec 7507 7451 7508
subst 7467 7469 7019 7504 7509
refl 7463
law 7511
subst 7466 7462 7019 7510 7512
+ 112 7049
+ 2211 113
= 7514 7515
spec 7078 64 7079
spec 7516 7452 7517
subst 7461 7463 7020 7513 7518
= 7006 113
= 7005 1
* 1 112
+ 1 7522
+ 51 7523
* 7524 7073
* 5 127
+ 5 7526
+ 51 7527
* 7528 7455
= 7529 1
+ 7009 7199
+ 64 7531
+ 7073 7532
+ 7032 7201
+ 2211 7534
+ 7455 7535
= 7536 1
+ 7014 7010
+ 7011 7538
+ 7009 7539
+ 64 7540
+ 5 7541
+ 7037 7033
+ 7034 7543
+ 7032 7544
+ 2211 7545
+ 17 7546
= 7547 1
+ 5 7540
+ 64 7549
+ 17 7545
+ 2211 7551
= 7552 7049
= 7551 1
+ 5 7539
+ 7009 7555
+ 17 7544
+ 7032 7557
= 7558 7056
= 7557 1
+ 5 7538
+ 7011 7561
+ 17 7543
+ 7034 7563
= 7564 7063
+ 17 7070
+ 7037 25
= 7566 7567
spec 6631 7014 6632
spec 7568 7010 7569
refl 7562
law 7571
subst 7565 7561 7450 7570 7572
+ 17 7063
+ 7034 25
= 7574 7575
spec 6631 7011 6632
spec 7576 7538 7577
subst 7560 7562 7451 7573 7578
refl 7556
law 7580
subst 7559 7555 7451 7579 7581
+ 17 7056
+ 7032 25
= 7583 7584
spec 6631 7009 6632
spec 7585 7539 7586
subst 7554 7556 7452 7582 7587
refl 7550
law 7589
subst 7553 7549 7452 7588 7590
+ 17 7049
+ 2211 25
= 7592 7593
spec 6631 64 6632
spec 7594 7540 7595
subst 7548 7550 7453 7591 7596
+ 7010 7532
+ 5 7598
+ 7033 7535
+ 17 7600
= 7601 25
= 7600 1
+ 7010 7531
+ 64 7604
+ 7033 7534
+ 2211 7606
= 7607 7049
= 7606 1
+ 7010 7199
+ 7009 7610
+ 7033 7201
+ 7032 7612
= 7613 7056
= 7612 1
+ 7010 7014
+ 7011 7616
+ 7033 7037
+ 7034 7618
= 7619 7063
spec 7089 7014 7090
refl 7617
law 7622
subst 7620 7616 7538 7621 7623
+ 7033 7063
+ 7034 7087
= 7625 7626
+ 6204 8
+ 6204 1
+ 5 7629
= 7628 7630
all 7631
spec 34 7010 1070
spec 7632 7011 7633
spec 7627 7014 7634
subst 7615 7617 7539 7624 7635
refl 7611
law 7637
subst 7614 7610 7539 7636 7638
+ 7033 7056
+ 7032 7087
= 7640 7641
spec 7632 7009 7633
spec 7642 7199 7643
subst 7609 7611 7540 7639 7644
refl 7605
law 7646
subst 7608 7604 7540 7645 7647
+ 7033 7049
+ 2211 7087
= 7649 7650
spec 7632 64 7633
spec 7651 7531 7652
subst 7603 7605 7541 7648 7653
refl 7599
law 7655
subst 7602 7598 7541 7654 7656
+ 7455 1
+ 17 7087
= 7658 7659
spec 6280 7010 6281
spec 7660 7532 7661
subst 7537 7599 7542 7657 7662
subst 7537 7542 7453 7597 7663
* 51 7073
* 7523 7073
+ 7665 7666
* 51 7455
* 7527 7455
+ 7668 7669
= 7670 1
+ 7073 7666
+ 7455 7669
= 7673 7658
= 7669 1
+ 7009 7014
+ 7406 7676
+ 7032 7037
+ 7408 7678
= 7679 1
+ 7011 7676
+ 64 7681
+ 7034 7678
+ 2211 7683
= 7684 7049
+ 7034 7056
+ 7032 7063
= 7686 7687
+ 7130 1
+ 5 7689
= 7133 7690
all 7691
spec 34 7011 1070
spec 7692 7009 7693
spec 7688 7014 7694
refl 7682
law 7696
subst 7685 7681 7531 7695 7697
spec 7411 7676 7412
subst 7680 7682 7532 7698 7699
* 7522 7073
+ 7416 7701
* 5 7455
* 7526 7455
+ 7703 7704
= 7705 1
+ 7406 7701
+ 7408 7704
= 7708 7409
= 7704 1
* 7522 5
* 7522 7010
+ 7711 7712
* 7526 17
* 7526 7033
+ 7714 7715
= 7716 1
+ 7009 7712
+ 7032 7715
= 7719 7056
= 7715 1
* 112 7010
* 1 7722
* 127 7033
* 5 7724
= 7725 59
= 7724 1
* 432 112
* 7003 127
= 7729 6875
refl 7728
law 7731
subst 7730 432 7010 7427 7732
= 1 7729
* 7003 1
* 127 340
= 7735 7736
all 6894
spec 86 112 1070
spec 7738 17 7739
spec 7737 112 7740
subst 7734 7728 7722 7741 7732
subst 7727 7728 7254 7733 7742
subst 7727 7254 7013 7268 7743
refl 7723
law 7745
subst 7726 7722 7013 7744 7746
* 7526 1
* 5 976
= 7748 7749
spec 85 112 2237
spec 7750 7010 7751
subst 7721 7723 7014 7747 7752
refl 7718
law 7754
subst 7720 7712 7014 7753 7755
+ 1 7715
= 7716 7757
= 7714 1
* 1 148
* 5 146
= 7761 59
spec 7425 5 7426
refl 7760
law 7764
subst 7762 148 7008 7763 7765
spec 7750 5 7751
subst 7759 7760 7009 7766 7767
refl 7713
law 7769
subst 7758 7711 7009 7768 7770
subst 7717 7718 7676 7756 7771
* 7526 25
+ 7714 7748
= 7773 7774
* 17 255
* 7776 8
* 7776 5
* 7776 1
+ 7778 7779
= 7777 7780
all 7781
spec 74 7522 1070
spec 7782 5 7783
spec 7775 7010 7784
subst 7710 7713 7676 7772 7785
refl 7707
law 7787
subst 7709 7701 7676 7786 7788
+ 1 7704
= 7705 7790
refl 7702
law 7792
subst 7791 7416 7406 7421 7793
subst 7706 7707 7677 7789 7794
* 7527 1
+ 59 7748
= 7796 7797
spec 79 7522 6454
spec 7798 7073 7799
subst 7675 7702 7677 7795 7800
subst 7675 7677 7532 7700 7801
refl 7672
law 7803
subst 7674 7666 7532 7802 7804
+ 1 7669
= 7670 7806
= 7668 1
* 51 7010
+ 221 7809
* 51 7033
+ 1590 7811
= 7812 1
+ 5 7809
+ 17 7811
= 7815 25
spec 56 7010 1070
refl 7814
law 7818
subst 7816 7809 7010 7817 7819
+ 1 7811
= 7812 7821
spec 56 5 1070
refl 7810
law 7824
subst 7822 221 5 7823 7825
subst 7813 7814 7073 7820 7826
* 51 25
+ 1590 55
= 7828 7829
* 51 8
+ 221 55
= 7831 7832
all 7833
spec 74 51 1070
spec 7834 5 7835
spec 7830 7010 7836
subst 7808 7810 7073 7827 7837
refl 7667
law 7839
subst 7807 7665 7073 7838 7840
subst 7671 7672 7533 7805 7841
* 7528 1
+ 55 7796
= 7843 7844
spec 6545 7523 6546
spec 7845 7073 7846
subst 7530 7667 7533 7842 7847
subst 7530 7533 7453 7664 7848
* 7524 524
* 7528 7004
= 7851 7843
refl 7850
law 7853
subst 7852 524 7073 7431 7854
* 1 7004
= 7005 7856
= 740 1
+ 7523 51
+ 7527 51
= 7860 1
+ 51 7522
+ 1 7862
+ 5 298
+ 51 8
= 7864 7865
spec 34 1 1070
spec 33 51 7867
spec 7866 7522 7868
+ 7522 51
+ 1 7870
+ 7526 51
+ 5 7872
= 7873 8
+ 7526 1
+ 1 7526
= 7875 7876
spec 15 7522 1070
spec 7877 51 7878
refl 7871
law 7880
subst 7874 7870 7862 7879 7881
+ 7527 1
+ 5 7875
= 7883 7884
spec 22 7522 6323
spec 7885 51 7886
subst 7861 7871 7863 7882 7887
subst 7861 7863 7524 7869 7888
s 7523
= 1 7860
+ 7523 0
s 7892
+ 7527 0
s 7894
= 7895 193
add0 7523
law 7897
refl 7893
law 7899
subst 7896 7892 7523 7898 7900
addS 7523 0
law 7902
subst 7861 7893 7890 7901 7903
refl 7859
law 7905
subst 7891 7859 7890 7904 7906
= 740 193
= 642 1
* 7174 1
* 6523 5
= 7911 1
+ 55 340
+ 221 1646
= 7914 1
+ 1 340
+ 5 1646
= 7917 8
spec 7425 1 7426
refl 7916
law 7920
subst 7918 340 7522 7919 7921
+ 1 1646
= 7914 7923
refl 7913
law 7925
subst 7924 55 1 1468 7926
subst 7915 7916 7523 7922 7927
* 6523 1
+ 55 976
= 7929 7930
spec 6545 112 6546
spec 7931 1 7932
subst 7912 7913 7523 7928 7933
= 642 64
refl 387
law 7936
subst 7935 382 7174 7399 7937
subst 7909 7910 7523 7934 7938
refl 523
law 7940
subst 7908 387 7523 7939 7941
subst 7858 7890 7859 7907 7942
subst 7858 7859 7524 7889 7943
refl 525
law 7945
subst 7857 523 7524 7944 7946
subst 7521 7850 7525 7855 7947
subst 7521 7525 7453 7849 7948
refl 526
law 7950
subst 7520 525 7453 7949 7951
subst 7007 7454 7020 7519 7952
subst 7007 7020 530 7449 7953
gen 7954
gen 7955
gen 7956
gen 7957
mp 535 7002 7958
intro 7959
imp 502 5721
all 7961
imp 7962 89
all 7963
imp 7964 89
imp 204 7965
all 7966
spec 7966 1 1070
mp 92 7968 1758
intro 7969
imp 386 5721
all 7971
imp 7972 89
all 7973
imp 7974 89
imp 319 7975
imp 7966 7976
all 7977
imp 1295 513
all 7979
imp 7980 89
all 7981
imp 7982 89
imp 97 7983
ind 7966
* 6 112
s 7986
* 7987 1
* 241 0
s 7989
= 7988 7990
imp 7991 89
all 7992
imp 7993 89
imp 1295 7994
all 7995
spec 7981 0 1070
mp 7996 7997 1323
intro 7998
intro 7999
mp 7984 7985 8000
spec 4922 5 4923
mp 102 8002 4925
mp 319 8003 1070
mp 204 1070 8004
= 7 292
imp 8006 89
all 8007
imp 8008 89
* 4398 17
s 8010
= 5731 8011
imp 8012 89
all 8013
imp 8014 89
imp 8009 8015
all 8016
imp 8017 89
all 8018
imp 8019 89
* 463 5
= 8021 5943
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
= 113 112
imp 8028 89
all 8029
imp 8030 89
* 593 5
= 8032 5954
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 2472 8039
imp 5882 8040
imp 4396 8041
imp 4389 8042
imp 3916 4446
imp 331 8044
all 8045
* 759 5
s 5979
= 8047 8048
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 319 8055
imp 4527 8056
imp 8046 8057
imp 4442 8058
all 8059
= 298 598
imp 8061 89
all 8062
imp 8063 89
= 59 764
imp 8065 89
all 8066
imp 8067 89
imp 447 8068
imp 331 8069
all 8070
* 792 5
* 3595 1
s 8073
= 8072 8074
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 319 8081
imp 458 8082
imp 8071 8083
imp 8064 8084
all 8085
all 8086
spec 479 112 1070
spec 8087 17 8088
spec 8060 17 8089
spec 8043 5 8090
mp 443 8091 1070
mp 454 8092 1070
spec 92 17 1070
mp 8031 8093 8094
mp 814 8095 1070
= 7 637
imp 8097 89
all 8098
imp 8099 89
* 6084 17
s 8101
= 6116 8102
imp 8103 89
all 8104
imp 8105 89
imp 8100 8106
all 8107
imp 8108 89
all 8109
imp 8110 89
= 7 863
imp 8112 89
all 8113
imp 8114 89
* 4671 1
* 4702 17
s 8117
= 8116 8118
imp 8119 89
all 8120
imp 8121 89
imp 8115 8122
all 8123
imp 8124 89
all 8125
imp 8126 89
* 127 8102
+ 8128 17
* 6084 8129
s 8130
= 6116 8131
imp 8132 89
all 8133
imp 8134 89
imp 8100 8135
all 8136
* 17 5943
+ 8138 1
spec 8125 8139 1070
* 792 1
= 8141 5
imp 8142 89
all 8143
imp 8144 89
s 6194
* 5780 8146
* 112 8146
+ 8148 5
* 4398 8149
s 8150
= 1 8131
* 6084 1
s 8153
* 127 8154
+ 8155 1
* 6084 8156
s 8157
* 6086 8154
= 8158 8159
* 4702 1
s 8161
* 5 8162
+ 8163 1
* 4702 8164
s 8165
* 4702 5
s 8167
* 8168 8162
= 8166 8169
all 8170
spec 490 4398 1070
spec 8171 112 8172
spec 8160 5 8173
refl 8151
law 8175
subst 8152 8151 8147 8174 8176
imp 2276 89
* 6086 8102
= 6116 8179
imp 8180 89
all 8181
imp 8182 89
* 4702 255
s 8184
= 8141 8185
imp 8186 89
all 8187
imp 8188 89
* 8185 5
= 8141 8190
imp 8191 89
all 8192
imp 8193 89
imp 8189 8194
= 6036 17
imp 8196 89
all 8197
imp 8198 89
= 6036 69
imp 8200 89
all 8201
imp 8202 89
imp 8199 8203
all 8204
* 193 591
s 8206
spec 351 8207 1070
spec 8205 5780 8208
spec 8195 8146 8209
= 8116 8185
imp 8211 89
all 8212
imp 8213 89
imp 6113 8214
spec 8215 1 1070
spec 210 1 1070
spec 209 127 8217
spec 217 1 1070
spec 216 127 8219
mp 8100 8220 1070
mp 3754 8218 8221
mp 8178 8222 1070
mp 1724 8216 8223
mp 6120 8210 8224
mp 8183 1070 8225
intro 8226
* 4702 112
s 8228
* 8185 8229
= 8116 8230
imp 8231 89
all 8232
imp 8233 89
subst 1739 1 127 1070 1741
* 863 764
s 8236
* 8237 1
= 8238 5
imp 8239 89
all 8240
imp 8241 89
* 8146 5780
= 1 8179
* 6086 1
* 1 6086
= 8245 8246
spec 66 5780 1070
spec 8247 8146 8248
refl 8147
law 8250
subst 8244 8147 8243 8249 8251
* 3565 1
= 8253 8102
imp 8254 89
all 8255
imp 8256 89
= 8238 8229
imp 8258 89
all 8259
imp 8260 89
* 8229 5
= 8238 8262
imp 8263 89
all 8264
imp 8265 89
imp 8261 8266
* 1950 797
s 8268
* 8269 1
= 8270 17
imp 8271 89
all 8272
imp 8273 89
= 8270 69
imp 8275 89
all 8276
imp 8277 89
imp 8274 8278
all 8279
spec 351 3536 1070
spec 8280 8146 8281
spec 8267 5780 8282
* 3536 17
= 8284 8146
spec 8255 17 1070
mp 8285 8286 1070
intro 8287
mp 8257 8283 8288
subst 8242 8243 8147 8252 8289
subst 8234 127 1 8235 8290
mp 8183 1070 8291
intro 8292
mp 8178 8227 8293
intro 8294
dne 8295
subst 8145 8147 8151 8177 8296
intro 8297
gen 8298
mp 8137 8140 8299
intro 8300
mp 8127 1070 8301
intro 8302
gen 8303
mp 8024 1070 8304
intro 8305
dne 8306
mp 8111 1070 8307
intro 8308
gen 8309
mp 8027 8096 8310
intro 8311
dne 8312
mp 8020 1070 8313
intro 8314
gen 8315
mp 7964 8005 8316
intro 8317
dne 8318
intro 8319
intro 8320
gen 8321
mp 7978 8001 8322
mp 7967 7970 8323
intro 8324
intro 8325
gen 8326
gen 8327
mp 522 7960 8328
intro 8329
s 148
* 17 8331
+ 8332 5
* 112 8333
s 8334
= 8335 1
* 17 17
* 5 8337
* 1 8338
+ 2035 2211
+ 8339 8340
+ 51 8341
s 432
* 8343 8331
= 1 8344
= 8344 1
+ 51 2211
+ 51 2035
* 8347 8348
+ 51 7010
+ 51 7008
* 8350 8351
= 8352 1
+ 8339 2211
+ 8348 8354
* 5 7013
+ 8356 7010
+ 8351 8357
= 8358 1
+ 2035 8354
+ 51 8360
+ 7008 8357
+ 51 8362
= 8363 298
+ 8356 1
+ 7008 8365
+ 7008 1
+ 8356 8367
= 8366 8368
+ 2600 8
+ 2600 1
+ 5 8371
= 8370 8372
all 8373
spec 34 2035 1070
spec 8374 8339 8375
spec 8369 2211 8376
refl 8361
law 8378
subst 8364 8360 8341 8377 8379
+ 8351 1
+ 51 8367
= 8381 8382
+ 6541 1
= 8384 7865
all 8385
spec 23 51 1070
spec 8386 2035 8387
spec 8383 8354 8388
subst 8359 8361 8342 8380 8389
* 51 8348
* 2211 8348
+ 8391 8392
* 51 8351
* 7010 8351
+ 8394 8395
= 8396 1
+ 8348 8392
+ 8351 8395
= 8399 8381
= 8395 1
+ 2211 8339
+ 7010 1
+ 1 7010
= 8403 8404
spec 15 2211 1070
spec 8405 8339 8406
* 2211 2035
+ 7326 8408
* 7010 51
* 7010 7008
+ 8410 8411
= 8412 1
+ 2211 8408
+ 7010 8411
= 8415 8403
= 8411 1
* 1 8337
* 5 8418
* 5 7012
* 17 8420
= 8421 1
* 64 8337
spec 7335 8337 7336
* 59 8337
* 69 7012
* 1 7012
= 8426 8427
= 70 2035
spec 66 5 1070
spec 8429 1 8430
refl 8425
law 8432
subst 8428 59 64 8431 8433
= 1 8426
* 148 1
* 112 59
= 8436 8437
all 8438
spec 86 5 1070
spec 8439 1 8440
spec 84 8337 8441
subst 8435 8425 8419 8442 8433
subst 8422 8425 8423 8434 8443
subst 8422 8423 8339 8424 8444
* 17 2035
* 5 8446
* 112 7008
* 17 8448
= 8449 70
= 8448 1
* 2035 17
* 7008 1
* 5 340
= 8453 8454
spec 85 17 2237
spec 8455 17 8456
* 70 17
* 148 112
= 8459 7522
= 340 7522
spec 66 17 1070
spec 8461 1 8462
refl 8458
law 8464
subst 8460 70 2035 8463 8465
= 1 8459
spec 7265 1 7266
spec 8438 17 8468
subst 8467 8458 8446 8469 8465
subst 8451 8458 8452 8466 8470
subst 8451 8452 8418 8457 8471
refl 8447
law 8473
subst 8450 8446 8418 8472 8474
* 17 340
= 7353 8476
spec 8439 17 8440
spec 8477 2035 8478
subst 8417 8447 8419 8475 8479
subst 8417 8419 8339 8445 8480
refl 8414
law 8482
subst 8416 8408 8339 8481 8483
+ 1 8411
= 8412 8485
spec 53 2211 1070
refl 8409
law 8488
subst 8486 7326 2211 8487 8489
subst 8413 8414 8402 8484 8490
* 7010 298
+ 8410 7353
= 8492 8493
* 7033 8
* 7033 5
+ 8496 7259
= 8495 8497
all 8498
spec 74 2211 1070
spec 8499 51 8500
spec 8494 2035 8501
subst 8401 8409 8402 8491 8502
subst 8401 8402 8354 8407 8503
refl 8398
law 8505
subst 8400 8392 8354 8504 8506
+ 1 8395
= 8396 8508
= 8394 1
* 51 51
* 51 2035
+ 8511 8512
* 51 7008
+ 8511 8514
= 8515 1
+ 51 8512
+ 51 8514
= 8518 298
spec 56 2035 1070
refl 8517
law 8521
subst 8519 8512 2035 8520 8522
+ 1 8514
= 8515 8524
spec 56 51 1070
refl 8513
law 8527
subst 8525 8511 51 8526 8528
subst 8516 8517 8348 8523 8529
* 51 298
+ 8511 55
= 8531 8532
spec 7834 51 7835
spec 8533 2035 8534
subst 8510 8513 8348 8530 8535
refl 8393
law 8537
subst 8509 8391 8348 8536 8538
subst 8397 8398 8355 8507 8539
* 8350 1
+ 55 7353
= 8541 8542
spec 6545 2211 6546
spec 8543 8348 8544
subst 8353 8393 8355 8540 8545
subst 8353 8355 8342 8390 8546
* 8347 481
* 8350 8331
= 8549 8541
= 8331 1
+ 2035 51
+ 1 7008
= 8367 8553
spec 15 2035 1070
spec 8554 51 8555
s 2035
+ 7008 51
= 1 8558
= 8558 1
+ 2035 0
s 8561
+ 7008 0
s 8563
= 8564 193
add0 2035
law 8566
refl 8562
law 8568
subst 8565 8561 2035 8567 8569
addS 2035 0
law 8571
subst 8560 8562 8557 8570 8572
refl 8552
law 8574
subst 8559 8552 8557 8573 8575
= 8331 193
refl 481
law 8578
subst 8577 70 2035 8463 8579
subst 8551 8557 8552 8576 8580
subst 8551 8552 8348 8556 8581
refl 8548
law 8583
subst 8550 481 8348 8582 8584
* 1 8331
= 8344 8586
= 8343 1
+ 2211 51
spec 8405 51 8406
s 2211
+ 7010 51
= 1 8592
= 8592 1
+ 2211 0
s 8595
+ 7010 0
s 8597
= 8598 193
add0 2211
law 8600
refl 8596
law 8602
subst 8599 8595 2211 8601 8603
addS 2211 0
law 8605
subst 8594 8596 8591 8604 8606
refl 8589
law 8608
subst 8593 8589 8591 8607 8609
= 8343 193
spec 8461 5 8462
refl 486
law 8613
subst 8611 69 2211 8612 8614
subst 8588 8591 8589 8610 8615
subst 8588 8589 8347 8590 8616
refl 487
law 8618
subst 8587 486 8347 8617 8619
subst 8346 8548 8349 8585 8620
subst 8346 8349 8342 8547 8621
subst 8345 487 8342 8622 8619
+ 8341 51
+ 7008 7010
+ 8356 8625
+ 8626 51
= 8627 1
+ 51 8340
+ 8339 8629
+ 8356 298
+ 51 8365
= 8631 8632
* 17 7036
+ 8634 8
+ 8634 1
+ 5 8636
= 8635 8637
all 8638
spec 34 8339 1070
spec 8639 51 8640
spec 8633 8340 8641
+ 8340 51
+ 8339 8643
+ 8625 51
+ 8356 8645
= 8646 8365
= 8645 1
+ 2035 8347
+ 7008 298
= 8650 8382
spec 8374 51 8375
spec 8651 2211 8652
+ 2035 8589
+ 7008 8592
= 8655 8367
refl 8654
law 8657
subst 8656 8589 8347 8590 8658
+ 8625 1
+ 7008 8403
= 8660 8661
+ 2600 5
+ 8663 1
= 8664 8370
all 8665
spec 23 2035 1070
spec 8666 2211 8667
spec 8662 51 8668
subst 8648 8654 8649 8659 8669
subst 8648 8649 8629 8653 8670
refl 8644
law 8672
subst 8647 8643 8629 8671 8673
+ 8626 1
+ 8356 8660
= 8675 8676
+ 8634 5
+ 8678 1
= 8679 8635
all 8680
spec 23 8339 1070
spec 8681 8340 8682
spec 8677 51 8683
subst 8628 8644 8630 8674 8684
subst 8628 8630 8342 8642 8685
s 8341
= 1 8627
+ 8341 0
s 8689
+ 8626 0
s 8691
= 8692 193
add0 8341
law 8694
refl 8690
law 8696
subst 8693 8689 8341 8695 8697
addS 8341 0
law 8699
subst 8628 8690 8687 8698 8700
refl 8624
law 8702
subst 8688 8624 8687 8701 8703
= 8335 193
= 8334 1
* 1 2211
+ 8707 5
+ 1 8708
* 17 8709
* 5 7010
+ 8711 17
+ 5 8712
* 112 8713
= 8714 1
* 17 8708
+ 70 8716
* 112 8712
+ 148 8718
= 8719 1
+ 2035 8716
+ 7008 8718
= 8722 8367
= 8718 1
* 17 8707
+ 8725 69
* 112 8711
+ 8727 432
= 8728 1
+ 8339 69
+ 8356 432
= 8731 8365
refl 8730
law 8733
subst 8732 69 2211 8612 8734
+ 1 432
= 8728 8736
= 8727 1
* 17 2211
* 1 8739
* 5 7722
= 8741 59
= 7722 1
* 2211 17
spec 8477 17 8478
* 69 17
= 7728 7522
refl 8746
law 8748
subst 8747 69 2211 8612 8749
= 1 7728
* 432 1
* 112 70
= 8752 8753
spec 7265 5 7266
spec 8754 17 8755
subst 8751 8746 8739 8756 8749
subst 8743 8746 8744 8750 8757
subst 8743 8744 8338 8745 8758
refl 8740
law 8760
subst 8742 8739 8338 8759 8761
* 2035 2211
spec 8455 2211 8456
* 70 2211
* 148 7010
= 8766 7011
refl 8765
law 8768
subst 8767 70 2035 8463 8769
= 1 8766
spec 8438 2211 8468
subst 8771 8765 8725 8772 8769
subst 8738 8765 8763 8770 8773
subst 8738 8763 8740 8764 8774
subst 8738 8740 8339 8762 8775
refl 8726
law 8777
subst 8737 8725 8339 8776 8778
subst 8729 8730 8354 8735 8779
+ 8711 1
* 112 8781
+ 8727 340
= 8782 8783
spec 7232 8707 7233
spec 8784 5 8785
subst 8724 8726 8354 8780 8786
refl 8721
law 8788
subst 8723 8716 8354 8787 8789
+ 1 8718
= 8719 8791
refl 8717
law 8793
subst 8792 70 2035 8463 8794
subst 8720 8721 8360 8790 8795
spec 7232 1 7233
spec 6390 8708 8797
subst 8715 8717 8360 8796 8798
subst 8715 8360 8341 8377 8799
= 8334 340
= 8333 1
+ 8708 1
+ 8712 5
= 8804 1
+ 8707 13
+ 8711 8
+ 5 8781
= 8807 8808
* 17 7033
+ 8810 8
+ 8810 1
+ 5 8812
= 8811 8813
all 8814
spec 34 8707 1070
spec 8815 1 8816
spec 8809 5 8817
+ 8707 8
+ 8711 18
= 8820 8781
refl 8819
law 8822
subst 8821 8 13 6589 8823
+ 8712 1
+ 8711 25
= 8825 8826
+ 8810 5
+ 8828 1
= 8829 8811
all 8830
spec 23 8707 1070
spec 8831 5 8832
spec 8827 1 8833
subst 8805 8819 8806 8824 8834
subst 8805 8806 8709 8818 8835
= 8333 13
= 8332 1
* 5 8348
* 17 8351
= 8840 1
+ 5 8707
spec 5694 8707 5695
* 5 2035
+ 6374 8844
* 17 7008
+ 6377 8846
= 8847 1
+ 5 8844
+ 17 8846
= 8850 25
= 8846 1
* 64 17
spec 7335 17 7336
* 59 17
* 69 112
= 8856 7522
refl 8855
law 8858
subst 8857 59 64 8431 8859
= 1 8856
spec 84 17 8441
subst 8861 8855 8844 8862 8859
subst 8852 8855 8853 8860 8863
subst 8852 8853 8707 8854 8864
refl 8849
law 8866
subst 8851 8844 8707 8865 8867
+ 1 8846
= 8847 8869
refl 8845
law 8871
subst 8870 6374 5 6400 8872
subst 8848 8849 8842 8868 8873
spec 6407 2035 6408
subst 8841 8845 8842 8874 8875
subst 8841 8842 8708 8843 8876
= 8332 70
refl 482
law 8879
subst 8878 481 8348 8582 8880
subst 8838 8839 8708 8877 8881
refl 483
law 8883
subst 8837 482 8708 8882 8884
subst 8802 8803 8709 8836 8885
refl 484
law 8887
subst 8801 483 8709 8886 8888
subst 8706 8710 8341 8800 8889
refl 485
law 8891
subst 8705 484 8341 8890 8892
subst 8336 8687 8624 8704 8893
subst 8336 8624 8342 8686 8894
subst 8336 8342 487 8623 8895
gen 8896
gen 8897
gen 8898
mp 491 8330 8899
intro 8900
* 2876 5
* 3536 1
s 8903
= 8902 8904
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
= 58 255
imp 8912 89
all 8913
spec 4395 193 1070
spec 326 1 1070
mp 326 8915 8916
= 113 127
imp 8918 89
all 8919
imp 8920 89
imp 709 186
imp 4230 8922
spec 1312 17 1313
spec 8923 112 8924
+ 193 5
= 8926 17
spec 500 5 1070
+ 6 17
= 8929 1
+ 51 13
+ 168 5
= 1 8932
= 8932 1
+ 51 17
+ 8935 5
= 8936 1
+ 51 18
= 8938 298
refl 7865
law 8940
subst 8939 8 13 6589 8941
+ 8935 1
+ 51 25
= 8943 8944
spec 8386 5 8387
spec 8945 1 8946
subst 8937 7865 8931 8942 8947
= 8932 13
= 168 1
spec 5694 51 5695
+ 17 51
= 1 8952
= 8952 1
+ 17 0
s 8955
= 8956 193
add0 5
law 8958
refl 1622
law 8960
subst 8957 1621 5 8959 8961
addS 5 0
law 8963
subst 8954 1622 6 8962 8964
refl 1616
law 8966
subst 8953 1616 6 8965 8967
subst 8950 1616 6541 8951 8968
refl 7
law 8970
subst 8949 6 6541 8969 8971
subst 8934 8384 8931 8948 8972
subst 8933 7 8931 8973 8971
+ 298 5
spec 8386 1 8387
spec 8385 5 8976
= 8929 42
refl 8926
law 8979
subst 8978 193 298 1642 8980
subst 8930 8975 8931 8977 8981
subst 8930 8931 7 8974 8982
subst 8930 7 17 1070 8983
mp 8927 8928 8984
intro 8985
mp 502 8925 8986
mp 8921 8987 1070
mp 2472 8917 8988
* 4549 5
s 8253
= 8990 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
* 2876 1
* 2875 2875
* 2875 9000
s 9001
= 8999 9002
imp 9003 89
all 9004
= 298 2875
imp 9006 89
all 9007
imp 9008 89
spec 430 459 1070
= 298 642
imp 9011 89
all 9012
imp 9013 89
imp 331 9014
imp 5890 9015
spec 338 168 1070
spec 9016 255 9017
mp 5886 9018 5921
mp 4442 9019 1070
mp 9009 9010 9020
* 637 764
s 9022
* 9023 5
s 8238
= 9024 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
* 292 17
* 292 4548
* 9033 9034
+ 9035 5
* 4549 9036
= 9037 8991
imp 9038 89
all 9039
imp 9040 89
* 382 5
* 382 2875
* 9042 9043
+ 9044 1
spec 9030 9045 1070
* 2876 9045
* 3536 9044
s 9048
= 9047 9049
spec 9039 9044 1070
= 9037 1
* 2876 9044
+ 9053 8999
* 4549 9035
+ 9055 8990
= 9056 1
+ 9053 9002
* 4548 4548
* 4548 9059
s 9060
+ 9055 9061
= 9062 1
* 592 9044
s 9064
+ 9053 9065
* 3449 9035
s 9067
+ 9055 9068
= 9069 1
+ 2876 592
* 9071 9044
s 9072
+ 4549 3449
* 9074 9035
s 9075
* 1 9035
s 9077
= 9076 9078
= 1 3565
= 3565 1
+ 382 168
* 9082 591
s 9083
+ 292 382
* 9085 598
s 9086
= 9087 1
+ 2875 592
s 9089
= 1 9074
+ 4549 1
+ 4548 1
s 9093
= 9092 9094
spec 11 2875 1070
spec 9095 592 9096
refl 9071
law 9098
subst 9091 9071 9090 9097 9099
= 9087 193
* 9085 1
+ 645 387
= 9102 9103
+ 637 5
* 9105 1
+ 5154 59
= 9106 9107
all 9108
spec 80 382 1070
spec 9109 168 9110
spec 9104 591 9111
refl 9084
law 9113
subst 9101 9083 9089 9112 9114
subst 9088 9090 9071 9100 9115
s 2227
= 3565 9117
+ 382 17
s 9119
= 1 9085
addS 382 17
law 9122
refl 9082
law 9124
subst 9121 9082 9120 9123 9125
= 637 193
+ 292 112
= 1 9128
refl 9119
law 9130
subst 9129 9119 127 1070 9131
refl 292
law 9133
subst 9127 127 9119 9132 9134
subst 6552 9120 9082 9126 9135
refl 3536
law 9137
subst 9118 292 9082 9136 9138
subst 9081 9084 9071 9116 9139
subst 9080 3536 9071 9140 9138
refl 9073
law 9142
subst 9079 9071 3536 9141 9143
+ 9053 9064
s 9145
+ 9055 9067
s 9147
= 9148 193
= 1 9075
* 9074 1
* 4549 1
* 3449 1
+ 9152 9153
= 9151 9154
+ 9023 5
* 9156 1
* 9023 1
+ 9158 59
= 9157 9159
all 9160
spec 80 2876 1070
spec 9161 592 9162
spec 9155 9044 9163
refl 9072
law 9165
subst 9150 9072 9145 9164 9166
refl 9146
law 9168
subst 9149 9145 9072 9167 9169
addS 9053 9064
law 9171
subst 9070 9146 9073 9170 9172
subst 9070 9073 9049 9144 9173
+ 9055 193
= 9062 9175
= 1 9067
= 9067 1
* 168 9042
* 591 9043
* 9179 9180
* 598 9034
* 1 9182
= 9183 9060
* 382 9033
= 1 9185
= 9185 1
* 168 5
* 382 9188
* 382 17
* 292 9190
= 9191 645
refl 9189
law 9193
subst 9192 9188 591 1070 9194
+ 8711 7008
+ 2211 9196
+ 5 9197
= 1 9191
= 9191 1
+ 5 2211
* 7174 9201
* 6523 7015
= 9203 1
+ 9201 9196
+ 7015 1
+ 17 8403
= 9206 9207
spec 6280 2211 6281
spec 9208 9196 9209
* 51 9201
* 112 9201
+ 9211 9212
* 51 7015
* 127 7015
+ 9214 9215
= 9216 1
+ 9201 9212
+ 7015 9215
= 9219 9206
= 9215 1
+ 7008 8711
+ 1 2600
= 8371 9223
spec 15 7008 1070
spec 9224 8711 9225
* 112 2211
+ 148 9227
* 127 7010
+ 146 9229
= 9230 1
+ 7008 9227
+ 2600 9229
= 9233 8371
= 9229 1
* 5 432
* 17 7003
= 9237 70
refl 9236
law 9239
subst 9238 432 7010 7427 9240
* 7008 17
* 2600 1
* 17 976
= 9243 9244
spec 8439 112 8440
spec 9245 17 9246
* 148 17
* 146 112
= 9249 7522
refl 9248
law 9251
subst 9250 148 7008 7763 9252
= 1 9249
* 146 1
* 127 70
= 9255 9256
spec 7738 5 7739
spec 9257 17 9258
subst 9254 9248 9227 9259 9252
subst 9235 9248 9242 9253 9260
subst 9235 9242 9236 9247 9261
subst 9235 9236 8711 9241 9262
refl 9232
law 9264
subst 9234 9227 8711 9263 9265
+ 1 9229
= 9230 9267
refl 9228
law 9269
subst 9268 148 7008 7763 9270
subst 9231 9232 9222 9266 9271
* 127 25
+ 146 976
= 9273 9274
* 255 8
+ 1685 1047
= 9276 9277
all 9278
spec 74 112 1070
spec 9279 5 9280
spec 9275 2211 9281
subst 9221 9228 9222 9272 9282
subst 9221 9222 9196 9226 9283
refl 9218
law 9285
subst 9220 9212 9196 9284 9286
+ 1 9215
= 9216 9288
= 9214 1
* 51 2211
+ 221 9291
+ 1590 7809
= 9293 1
+ 5 9291
+ 17 7809
= 9296 25
spec 56 2211 1070
refl 9295
law 9299
subst 9297 9291 2211 9298 9300
+ 1 7809
= 9293 9302
refl 9292
law 9304
subst 9303 221 5 7823 9305
subst 9294 9295 9201 9301 9306
spec 7830 2211 7836
subst 9290 9292 9201 9307 9308
refl 9213
law 9310
subst 9289 9211 9201 9309 9311
subst 9217 9218 9205 9287 9312
spec 7931 9201 7932
subst 9204 9213 9205 9313 9314
subst 9204 9205 9198 9210 9315
* 7174 9188
* 6523 9190
= 9318 7929
= 9190 1
* 8935 5
* 7174 17
= 9322 1
+ 221 69
+ 1590 432
= 9325 1
+ 5 69
+ 17 432
= 9328 25
refl 9327
law 9330
subst 9329 69 2211 8612 9331
= 9325 8736
refl 9324
law 9334
subst 9333 221 5 7823 9335
subst 9326 9327 9201 9332 9336
= 7910 7913
spec 6545 17 6546
spec 9338 5 9339
subst 9323 9324 9201 9337 9340
= 9190 2035
= 382 1
spec 4033 51 4034
= 1 7381
= 7381 1
= 7386 193
add0 17
law 9348
refl 8956
law 9350
subst 9347 8955 17 9349 9351
addS 17 0
law 9353
subst 9346 8956 168 9352 9354
refl 8952
law 9356
subst 9345 8952 168 9355 9357
subst 9343 8952 8935 9344 9358
refl 9188
law 9360
subst 9342 168 8935 9359 9361
subst 9320 9321 9201 9341 9362
refl 9317
law 9364
subst 9319 9188 9201 9363 9365
* 1 9190
= 9191 9367
subst 9368 382 7174 7399 9194
subst 9200 9317 9202 9366 9369
subst 9200 9202 9198 9316 9370
subst 9199 9189 9198 9371 9194
+ 5 7008
* 8935 9373
+ 17 2600
* 7174 9375
= 9376 1
+ 2211 8711
+ 9373 9378
+ 7010 8810
+ 9375 9380
= 9381 1
+ 7008 9378
+ 5 9383
+ 2600 9380
+ 17 9385
= 9386 25
= 9385 1
+ 2211 9222
+ 2600 8810
+ 7010 9390
= 9391 8403
refl 9389
law 9393
subst 9392 9222 9196 9226 9394
+ 2600 8403
+ 7010 8371
= 9396 9397
+ 871 8
+ 871 1
+ 5 9400
= 9399 9401
all 9402
spec 34 7008 1070
spec 9403 2211 9404
spec 9398 8711 9405
subst 9388 9389 9197 9395 9406
refl 9384
law 9408
subst 9387 9383 9197 9407 9409
+ 9375 1
+ 17 8371
= 9411 9412
spec 6280 7008 6281
spec 9413 9378 9414
subst 9382 9384 9198 9410 9415
* 51 9373
* 17 9373
+ 9417 9418
* 51 9375
* 112 9375
+ 9420 9421
= 9422 1
+ 9373 9418
+ 9375 9421
= 9425 9411
= 9421 1
+ 69 8846
* 112 2600
+ 432 9429
= 9430 1
+ 2211 8846
+ 7010 9429
= 9433 8403
= 9429 1
* 2211 112
spec 8477 112 8478
* 432 127
= 9438 6875
refl 8856
law 9440
subst 9439 69 2211 8612 9441
= 1 9438
spec 8754 112 8755
subst 9443 8856 8846 9444 9441
subst 9435 8856 9436 9442 9445
subst 9435 9436 8711 9437 9446
refl 9432
law 9448
subst 9434 8846 8711 9447 9449
+ 1 9429
= 9430 9451
refl 9428
law 9453
subst 9452 69 2211 8612 9454
subst 9431 9432 9378 9450 9455
* 112 25
+ 432 340
= 9457 9458
spec 7232 5 7233
spec 9459 7008 9460
subst 9427 9428 9378 9456 9461
refl 9424
law 9463
subst 9426 9418 9378 9462 9464
+ 1 9421
= 9422 9466
= 9420 1
+ 221 8514
* 51 2600
+ 1590 9470
= 9471 1
+ 5 8514
+ 17 9470
= 9474 25
spec 56 7008 1070
refl 9473
law 9477
subst 9475 8514 7008 9476 9478
+ 1 9470
= 9471 9480
refl 9469
law 9482
subst 9481 221 5 7823 9483
subst 9472 9473 9373 9479 9484
spec 7830 7008 7836
subst 9468 9469 9373 9485 9486
refl 9419
law 9488
subst 9467 9417 9373 9487 9489
subst 9423 9424 9379 9465 9490
spec 9338 9373 9339
subst 9377 9419 9379 9491 9492
subst 9377 9379 9198 9416 9493
* 8935 9042
* 7174 9033
= 9496 7910
= 9033 1
* 7174 5
* 6523 17
= 9500 1
+ 221 148
+ 1590 146
= 9503 1
+ 5 148
+ 17 146
= 9506 25
refl 9505
law 9508
subst 9507 148 7008 7763 9509
+ 1 146
= 9503 9511
refl 9502
law 9513
subst 9512 221 5 7823 9514
subst 9504 9505 9373 9510 9515
spec 7931 5 7932
subst 9501 9502 9373 9516 9517
= 9033 2035
refl 9042
law 9520
subst 9519 382 7174 7399 9521
subst 9498 9499 9373 9518 9522
refl 9495
law 9524
subst 9497 9042 9373 9523 9525
* 1 9033
= 9185 9527
refl 9179
law 9529
subst 9528 168 8935 9359 9530
subst 9187 9495 9374 9526 9531
subst 9187 9374 9198 9494 9532
subst 9187 9198 9189 9372 9533
subst 9187 9189 2875 9195 9534
subst 9186 9179 2875 9535 9530
* 4548 1
= 9537 9060
= 1 9182
= 9182 1
* 591 382
* 9541 2875
* 598 292
* 9543 4548
* 1 4548
= 9544 9545
spec 2228 382 2229
refl 9542
law 9548
subst 9546 9541 2875 9547 9549
= 1 9544
* 9543 1
* 598 645
= 9552 9553
spec 2256 382 2257
spec 9554 2875 9555
subst 9551 9542 9180 9556 9549
subst 9540 9542 9000 9550 9557
refl 9180
law 9559
subst 9539 9180 9000 9558 9560
refl 9001
law 9562
subst 9538 9000 9180 9561 9563
subst 9184 2875 9179 9536 9564
* 9033 1
* 3449 9566
* 9185 1556
= 9567 9568
* 3495 59
* 642 1842
= 9570 9571
all 9572
* 5150 59
* 937 70
= 9574 9575
all 9576
all 9577
spec 438 168 1070
spec 9578 591 9579
spec 9573 9042 9580
spec 9569 9043 9581
subst 9178 9181 9001 9565 9582
refl 9064
law 9584
subst 9177 9064 9001 9583 9585
refl 9058
law 9587
subst 9176 9001 9064 9586 9588
subst 9063 9066 9049 9174 9589
+ 9055 1
= 9056 9591
refl 9054
law 9593
subst 9592 8999 9002 1070 9594
subst 9057 9058 9049 9590 9595
+ 9035 1
* 4549 9597
+ 9055 9152
= 9598 9599
* 9023 8
+ 9024 9158
= 9601 9602
all 9603
spec 74 2876 1070
spec 9604 9044 9605
spec 9600 1 9606
subst 9052 9054 9049 9596 9607
mp 9050 9051 9608
intro 9609
mp 9041 9046 9610
intro 9611
mp 9032 1070 9612
intro 9613
gen 9614
mp 9005 9021 9615
intro 9616
dne 9617
mp 8998 1070 9618
intro 9619
gen 9620
mp 8914 8989 9621
intro 9622
dne 9623
mp 8911 1070 9624
intro 9625
gen 9626
mp 318 1070 9627
intro 9628
dne 9629
intro 9630
intro 9631
intro 9632
intro 9633
gen 9634
gen 9635
gen 9636
gen 9637
mp 480 8901 9638
intro 9639
* 7003 69
= 9641 1
* 112 83
* 112 69
* 127 9644
= 9645 1
* 112 7334
* 146 148
= 1 9648
spec 9257 70 9258
refl 434
law 9651
subst 9649 434 9647 9650 9652
= 9645 976
= 9644 1
* 17 148
= 1 9656
= 9656 1
= 9656 70
refl 7334
law 9660
subst 9659 70 2035 8463 9661
subst 9658 8844 8707 8865 9662
subst 9657 7334 8707 9663 9661
* 17 64
= 9227 1
* 1 69
= 9236 59
refl 9667
law 9669
subst 9668 69 2211 8612 9670
* 2035 5
spec 8455 5 8456
* 70 5
= 9248 2035
refl 9674
law 9676
subst 9675 70 2035 8463 9677
= 1 9248
spec 8438 5 8468
subst 9679 9674 9665 9680 9677
subst 9666 9674 9672 9678 9681
subst 9666 9672 9667 9673 9682
subst 9666 9667 8707 9671 9683
= 9644 340
refl 83
law 9686
subst 9685 59 64 8431 9687
subst 9655 9665 8707 9684 9688
subst 9655 8707 7334 9664 9689
refl 9643
law 9691
subst 9654 83 7334 9690 9692
subst 9646 9647 434 9653 9693
spec 7737 59 7740
subst 9642 9643 434 9694 9695
gen 9696
gen 9697
gen 9698
gen 9699
mp 439 9640 9700
intro 9701
spec 421 1 1070
mp 331 9703 1070
* 168 1
* 17 8337
s 9706
= 9705 9707
imp 9708 89
all 9709
imp 9710 89
s 59
* 6 9712
= 9713 425
spec 9709 9712 1070
s 64
* 193 9716
* 1 1
* 1 9718
s 9719
= 9717 9720
subst 3136 5 193 1070 3138
* 6 5
s 9723
* 3120 9724
= 9725 1
+ 9718 9719
+ 9718 9727
+ 9718 9728
+ 1 9729
+ 1 9730
+ 1 9731
+ 51 9732
+ 51 9733
* 193 193
* 193 9735
s 9736
* 6 6
* 6 9738
s 9739
= 1 9740
= 9740 1
+ 9733 51
+ 423 424
+ 423 9744
+ 423 9745
+ 5 9746
+ 5 9747
+ 5 9748
+ 51 9749
+ 9750 51
= 9751 1
+ 9732 51
+ 51 9753
+ 9749 51
+ 51 9755
= 9756 298
= 9755 1
+ 51 9731
+ 1 9759
spec 7866 9731 7868
+ 9731 51
+ 1 9762
+ 9748 51
+ 5 9764
= 9765 8
= 9764 1
+ 51 9730
+ 1 9768
spec 7866 9730 7868
+ 9730 51
+ 1 9771
+ 9747 51
+ 5 9773
= 9774 8
= 9773 1
+ 51 9729
+ 1 9777
spec 7866 9729 7868
+ 9729 51
+ 1 9780
+ 9746 51
+ 5 9782
= 9783 8
= 9782 1
+ 51 9728
+ 9718 9786
+ 423 298
+ 423 1
+ 51 9789
= 9788 9790
+ 8337 8
+ 8337 1
+ 5 9793
= 9792 9794
all 9795
spec 34 9718 1070
spec 9796 51 9797
spec 9791 9728 9798
+ 9728 51
+ 9718 9800
+ 9745 51
+ 423 9802
= 9803 9789
= 9802 1
+ 51 9727
+ 9718 9806
spec 9791 9727 9798
+ 9727 51
+ 9718 9809
+ 9744 51
+ 423 9811
= 9812 9789
= 9811 1
+ 51 9719
+ 9718 9815
spec 9791 9719 9798
+ 9719 51
+ 9718 9818
+ 424 51
+ 423 9820
= 9821 9789
+ 424 1
+ 1 424
= 9823 9824
spec 15 9719 1070
spec 9825 51 9826
refl 9819
law 9828
subst 9822 9818 9815 9827 9829
+ 9744 1
+ 423 9823
= 9831 9832
+ 8337 5
+ 9834 1
= 9835 9792
all 9836
spec 23 9718 1070
spec 9837 9719 9838
spec 9833 51 9839
subst 9814 9819 9816 9830 9840
subst 9814 9816 9806 9817 9841
refl 9810
law 9843
subst 9813 9809 9806 9842 9844
+ 9745 1
+ 423 9831
= 9846 9847
spec 9837 9727 9838
spec 9848 51 9849
subst 9805 9810 9807 9845 9850
subst 9805 9807 9786 9808 9851
refl 9801
law 9853
subst 9804 9800 9786 9852 9854
+ 9746 1
+ 423 9846
= 9856 9857
spec 9837 9728 9838
spec 9858 51 9859
subst 9785 9801 9787 9855 9860
subst 9785 9787 9777 9799 9861
refl 9781
law 9863
subst 9784 9780 9777 9862 9864
+ 9747 1
+ 5 9856
= 9866 9867
spec 22 9729 6323
spec 9868 51 9869
subst 9776 9781 9778 9865 9870
subst 9776 9778 9768 9779 9871
refl 9772
law 9873
subst 9775 9771 9768 9872 9874
+ 9748 1
+ 5 9866
= 9876 9877
spec 22 9730 6323
spec 9878 51 9879
subst 9767 9772 9769 9875 9880
subst 9767 9769 9759 9770 9881
refl 9763
law 9883
subst 9766 9762 9759 9882 9884
+ 9749 1
+ 5 9876
= 9886 9887
spec 22 9731 6323
spec 9888 51 9889
subst 9758 9763 9760 9885 9890
subst 9758 9760 9733 9761 9891
refl 9754
law 9893
subst 9757 9753 9733 9892 9894
+ 9750 1
+ 51 9886
= 9896 9897
spec 8386 9732 8387
spec 9898 51 9899
subst 9752 9754 9734 9895 9900
s 9733
= 1 9751
+ 9733 0
s 9904
+ 9750 0
s 9906
= 9907 193
add0 9733
law 9909
refl 9905
law 9911
subst 9908 9904 9733 9910 9912
addS 9733 0
law 9914
subst 9752 9905 9902 9913 9915
refl 9743
law 9917
subst 9903 9743 9902 9916 9918
= 9740 193
= 9739 1
+ 1 9718
+ 1 9922
+ 51 9923
* 298 9924
+ 5 423
+ 5 9926
+ 51 9927
* 6541 9928
= 9929 1
+ 1 9728
+ 9924 9931
+ 5 9745
+ 9928 9933
= 9934 1
+ 9923 9931
+ 51 9936
+ 9927 9933
+ 51 9938
= 9939 298
= 9938 1
+ 9922 9931
+ 1 9942
+ 9926 9933
+ 5 9944
= 9945 8
= 9944 1
+ 9718 9931
+ 1 9948
+ 423 9933
+ 5 9950
= 9951 8
+ 423 8
+ 5 9789
= 9953 9954
spec 9796 1 9797
spec 9955 9728 9956
refl 9949
law 9958
subst 9952 9948 9730 9957 9959
+ 9926 1
= 9961 9954
spec 22 9718 6323
spec 9962 9931 9963
subst 9947 9949 9731 9960 9964
refl 9943
law 9966
subst 9946 9942 9731 9965 9967
+ 9927 1
+ 5 9961
= 9969 9970
spec 22 9922 6323
spec 9971 9931 9972
subst 9941 9943 9732 9968 9973
refl 9937
law 9975
subst 9940 9936 9732 9974 9976
+ 9928 1
+ 51 9969
= 9978 9979
spec 8386 9923 8387
spec 9980 9931 9981
subst 9935 9937 9733 9977 9982
* 51 9924
* 1 9924
+ 9984 9985
* 51 9928
* 5 9928
+ 9987 9988
= 9989 1
+ 9924 9985
+ 9928 9988
= 9992 9978
= 9988 1
* 1 9923
+ 52 9995
* 5 9927
+ 6374 9997
= 9998 1
+ 1 9995
+ 5 9997
= 10001 8
= 9997 1
* 1 9922
+ 9718 10004
* 5 9926
+ 423 10006
= 10007 9789
* 5 8
+ 423 59
= 10009 10010
spec 73 1 6428
spec 10011 9718 10012
refl 10005
law 10014
subst 10008 10004 9727 10013 10015
spec 10011 9922 10012
subst 10003 10005 9728 10016 10017
refl 10000
law 10019
subst 10002 9995 9728 10018 10020
+ 1 9997
= 9998 10022
refl 9996
law 10024
subst 10023 52 1 6436 10025
subst 9999 10000 9931 10021 10026
spec 6443 9923 6444
subst 9994 9996 9931 10027 10028
refl 9991
law 10030
subst 9993 9985 9931 10029 10031
+ 1 9988
= 9989 10033
= 9987 1
* 51 9923
+ 8511 10036
* 51 9927
+ 8511 10038
= 10039 1
+ 51 10036
+ 51 10038
= 10042 298
= 10038 1
* 51 9922
+ 55 10045
* 51 9926
+ 221 10047
= 10048 1
+ 1 10045
+ 5 10047
= 10051 8
= 10047 1
* 51 9718
+ 55 10054
* 51 423
+ 221 10056
= 10057 1
+ 1 10054
+ 5 10056
= 10060 8
spec 56 9718 1070
refl 10059
law 10063
subst 10061 10054 9718 10062 10064
+ 1 10056
= 10057 10066
refl 10055
law 10068
subst 10067 55 1 1468 10069
subst 10058 10059 9922 10065 10070
spec 7834 1 7835
spec 7833 9718 10072
subst 10053 10055 9922 10071 10073
refl 10050
law 10075
subst 10052 10045 9922 10074 10076
+ 1 10047
= 10048 10078
refl 10046
law 10080
subst 10079 55 1 1468 10081
subst 10049 10050 9923 10077 10082
spec 7833 9922 10072
subst 10044 10046 9923 10083 10084
refl 10041
law 10086
subst 10043 10036 9923 10085 10087
+ 1 10038
= 10039 10089
refl 10037
law 10091
subst 10090 8511 51 8526 10092
subst 10040 10041 9924 10088 10093
spec 8533 9923 8534
subst 10035 10037 9924 10094 10095
refl 9986
law 10097
subst 10034 9984 9924 10096 10098
subst 9990 9991 9932 10032 10099
spec 6545 1 6546
spec 6544 9924 10101
subst 9930 9986 9932 10100 10102
subst 9930 9932 9733 9983 10103
* 298 9735
* 6541 9738
= 10106 6542
= 9738 1
* 298 298
* 6541 6541
= 10110 1
+ 298 9922
spec 8385 9922 8976
* 1 298
+ 8531 10114
* 51 6541
* 5 6541
+ 10116 10117
= 10118 1
+ 298 10114
+ 6541 10117
= 10121 8384
= 10117 1
+ 52 9718
+ 6374 423
+ 1 423
= 10125 10126
refl 10124
law 10128
subst 10127 52 1 6436 10129
spec 6443 1 6444
subst 10123 10124 9922 10130 10131
refl 10120
law 10133
subst 10122 10114 9922 10132 10134
+ 1 10117
= 10118 10136
= 10116 1
+ 8511 221
= 10139 1
+ 51 55
+ 51 221
= 10142 298
refl 10141
law 10144
subst 10143 55 1 1468 10145
+ 1 221
= 10139 10147
refl 8532
law 10149
subst 10148 8511 51 8526 10150
subst 10140 10141 298 10146 10151
spec 8533 1 8534
subst 10138 8532 298 10152 10153
refl 10115
law 10155
subst 10137 8531 298 10154 10156
subst 10119 10120 10112 10135 10157
spec 6544 298 10101
subst 10111 10115 10112 10158 10159
subst 10111 10112 9924 10113 10160
* 298 193
* 6541 6
= 10163 6542
refl 10162
law 10165
subst 10164 193 298 1642 10166
* 1 6
= 9738 10168
refl 9735
law 10170
subst 10169 193 298 1642 10171
subst 10108 10162 10109 10167 10172
subst 10108 10109 9924 10161 10173
refl 10105
law 10175
subst 10107 9735 9924 10174 10176
* 1 9738
= 9739 10178
refl 9736
law 10180
subst 10179 193 298 1642 10181
subst 9921 10105 9925 10177 10182
subst 9921 9925 9733 10104 10183
refl 9737
law 10185
subst 9920 9736 9733 10184 10186
subst 9742 9902 9743 9919 10187
subst 9742 9743 9734 9901 10188
subst 9741 9737 9734 10189 10186
+ 51 298
+ 51 9922
* 10191 10192
+ 51 6541
+ 51 9926
* 10194 10195
= 10196 1
+ 1 9931
+ 51 10198
+ 10192 10199
+ 5 9933
+ 51 10201
+ 10195 10202
= 10203 1
+ 9922 10199
+ 51 10205
+ 9926 10202
+ 51 10207
= 10208 298
= 10207 1
+ 9718 10199
+ 1 10211
+ 423 10202
+ 5 10213
= 10214 8
= 10213 1
+ 9718 10198
+ 51 10217
+ 423 10201
+ 51 10219
= 10220 298
= 10219 1
spec 9955 9931 9956
subst 10222 9949 9731 9960 10223
refl 10218
law 10225
subst 10221 10217 9731 10224 10226
spec 9791 10198 9798
subst 10216 10218 9759 10227 10228
refl 10212
law 10230
subst 10215 10211 9759 10229 10231
spec 9962 10199 9963
subst 10210 10212 9760 10232 10233
subst 10210 9760 9733 9761 10234
refl 10206
law 10236
subst 10209 10205 9733 10235 10237
+ 10195 1
+ 51 9961
= 10239 10240
spec 8386 9922 8387
spec 10241 10199 10242
subst 10204 10206 9734 10238 10243
* 51 10192
* 298 10192
+ 10245 10246
* 51 10195
* 6541 10195
+ 10248 10249
= 10250 1
+ 10192 10246
+ 10195 10249
= 10253 10239
= 10249 1
+ 1 9727
+ 10192 10256
+ 5 9744
+ 10195 10258
= 10259 1
+ 9922 10256
+ 51 10261
+ 9926 10258
+ 51 10263
= 10264 298
= 10263 1
+ 9718 10256
+ 1 10267
+ 423 10258
+ 5 10269
= 10270 8
spec 9955 9727 9956
refl 10268
law 10273
subst 10271 10267 9931 10272 10274
spec 9962 10256 9963
subst 10266 10268 10198 10275 10276
refl 10262
law 10278
subst 10265 10261 10198 10277 10279
spec 10241 10256 10242
subst 10260 10262 10199 10280 10281
* 1 10192
+ 10245 10283
* 5 10195
+ 10248 10285
= 10286 1
+ 10192 10283
+ 10195 10285
= 10289 10239
= 10285 1
+ 52 10004
+ 6374 10006
= 10293 1
+ 1 10004
+ 5 10006
= 10296 8
refl 10295
law 10298
subst 10297 10004 9727 10013 10299
+ 1 10006
= 10293 10301
refl 10292
law 10303
subst 10302 52 1 6436 10304
subst 10294 10295 10256 10300 10305
spec 6443 9922 6444
subst 10291 10292 10256 10306 10307
refl 10288
law 10309
subst 10290 10283 10256 10308 10310
+ 1 10285
= 10286 10312
= 10248 1
+ 8511 10045
+ 8511 10047
= 10316 1
+ 51 10045
+ 51 10047
= 10319 298
refl 10318
law 10321
subst 10320 10045 9922 10074 10322
= 10316 10078
refl 10315
law 10325
subst 10324 8511 51 8526 10326
subst 10317 10318 10192 10323 10327
spec 8533 9922 8534
subst 10314 10315 10192 10328 10329
refl 10284
law 10331
subst 10313 10245 10192 10330 10332
subst 10287 10288 10257 10311 10333
spec 6544 10192 10101
subst 10255 10284 10257 10334 10335
subst 10255 10257 10199 10282 10336
refl 10252
law 10338
subst 10254 10246 10199 10337 10339
+ 1 10249
= 10250 10341
refl 10247
law 10343
subst 10342 10245 10192 10330 10344
subst 10251 10252 10200 10340 10345
* 10194 1
+ 55 6542
= 10347 10348
spec 6545 298 6546
spec 10349 10192 10350
subst 10197 10247 10200 10346 10351
subst 10197 10200 9734 10244 10352
* 193 1
s 10354
* 10191 10355
* 10194 9724
= 10357 10347
= 9724 1
+ 9922 51
+ 9926 51
= 10361 1
+ 51 9718
+ 1 10363
spec 7866 9718 7868
+ 9718 51
+ 1 10366
+ 423 51
+ 5 10368
= 10369 8
= 9789 10126
spec 15 9718 1070
spec 10371 51 10372
refl 10367
law 10374
subst 10370 10366 10363 10373 10375
spec 9962 51 9963
subst 10362 10367 10364 10376 10377
subst 10362 10364 10192 10365 10378
s 9922
= 1 10361
+ 9922 0
s 10382
+ 9926 0
s 10384
= 10385 193
add0 9922
law 10387
refl 10383
law 10389
subst 10386 10382 9922 10388 10390
addS 9922 0
law 10392
subst 10362 10383 10380 10391 10393
refl 10360
law 10395
subst 10381 10360 10380 10394 10396
= 9724 193
= 9723 1
* 298 1
* 6541 5
= 10401 1
+ 55 9718
+ 221 423
= 10404 10126
refl 10403
law 10406
subst 10405 55 1 1468 10407
spec 6544 1 10101
subst 10402 10403 9922 10408 10409
= 9723 64
refl 10354
law 10412
subst 10411 193 298 1642 10413
subst 10399 10400 9922 10410 10414
refl 10355
law 10416
subst 10398 10354 9922 10415 10417
subst 10359 10380 10360 10397 10418
subst 10359 10360 10192 10379 10419
refl 10356
law 10421
subst 10358 10355 10192 10420 10422
* 1 9724
= 9725 10424
s 193
= 3120 1
+ 298 51
+ 6541 51
= 10429 1
+ 51 1613
+ 51 1616
= 10432 298
refl 10431
law 10434
subst 10433 1613 298 1615 10435
spec 8385 51 8976
subst 10430 10431 10191 10436 10437
s 298
= 1 10429
+ 298 0
s 10441
+ 6541 0
s 10443
= 10444 193
add0 298
law 10446
refl 10442
law 10448
subst 10445 10441 298 10447 10449
addS 298 0
law 10451
subst 10430 10442 10439 10450 10452
refl 10428
law 10454
subst 10440 10428 10439 10453 10455
= 3120 193
refl 10426
law 10458
subst 10457 193 298 1642 10459
subst 10427 10439 10428 10456 10460
subst 10427 10428 10191 10438 10461
* 10426 10355
refl 10463
law 10464
subst 10425 10426 10191 10462 10465
subst 9726 10356 10193 10423 10466
subst 9726 10193 9734 10353 10467
subst 9726 9734 9737 10190 10468
subst 9721 193 5 9722 10469
mp 9714 9715 10470
intro 10471
mp 9711 1070 10472
intro 10473
gen 10474
mp 196 9704 10475
intro 10476
dne 10477
intro 10478
gen 10479
mp 431 9702 10480
intro 10481
spec 198 1 1070
imp 331 1731
spec 189 0 1070
spec 10484 1 10485
mp 331 10486 1070
mp 1730 10487 1742
intro 10488
mp 192 10483 10489
intro 10490
gen 10491
mp 422 10482 10492
intro 10493
imp 409 89
all 10495
= 4943 17
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 690 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
* 193 5
spec 399 10507 1070
spec 10506 17 10508
imp 698 89
all 10510
imp 10511 89
spec 10510 1 1070
imp 4950 698
* 460 1
+ 10515 5
= 10516 591
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 2565 10521
imp 10522 89
imp 10523 2574
all 10524
= 402 598
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 245 10530
imp 10531 89
= 598 247
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 245 10537
imp 10538 89
imp 10532 10539
all 10540
all 10541
spec 413 112 1070
spec 10542 17 10543
spec 10525 5 10544
spec 10514 1 10545
mp 409 10546 1070
mp 254 10513 10547
intro 10548
mp 10512 1070 10549
intro 10550
gen 10551
mp 10496 10509 10552
intro 10553
dne 10554
gen 10555
gen 10556
gen 10557
mp 420 10494 10558
intro 10559
mp 408 1070 5089
intro 10561
dne 10562
mp 245 1070 10563
mp 406 1070 1070
intro 10565
intro 10566
mp 408 1070 10567
intro 10568
dne 10569
spec 543 1 1070
= 1 5102
subst 10572 402 127 1070 5113
subst 2274 402 247 5114 10573
mp 248 10571 10574
intro 10575
mp 545 1070 10576
intro 10577
gen 10578
mp 405 10570 10579
intro 10580
dne 10581
mp 251 10564 10582
intro 10583
intro 10584
gen 10585
gen 10586
gen 10587
gen 10588
mp 414 10560 10589
intro 10590
= 388 168
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 386 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 398 10601
all 10602
+ 9705 5
= 10604 0
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 1257 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
ind 398
+ 58 0
= 10616 0
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
imp 326 10621
imp 10622 89
spec 10612 0 1070
mp 326 1070 8916
* 193 0
+ 10626 0
= 10627 0
spec 10618 0 1070
* 6 0
+ 10630 0
= 10631 1
mul0 193
law 10633
add0 10626
law 10635
subst 10632 10626 0 10634 10636
mp 10628 10629 10637
intro 10638
mp 10620 10625 10639
intro 10640
mp 10623 10624 10641
intro 10642
mp 10614 10615 10643
+ 645 5
= 10645 382
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
imp 8009 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
mp 392 1070 1070
intro 10656
intro 10657
mp 394 1070 10658
intro 10659
dne 10660
+ 5154 5
= 10662 292
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
imp 8100 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
= 6 382
imp 10673 89
= 2813 292
imp 10675 89
all 10676
imp 10677 89
+ 645 168
= 10679 382
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 10678 10684
imp 10685 89
spec 10670 6 1070
imp 8950 89
= 2819 5
imp 10689 89
all 10690
imp 10691 89
imp 10688 10692
imp 1309 10693
spec 210 6 1070
spec 10694 382 10695
mp 4251 10696 1070
mp 10674 10697 1070
mp 10678 1070 10698
+ 387 6
= 10700 168
spec 10681 1 1070
+ 642 168
= 10703 1
s 388
s 5136
= 10706 193
refl 10705
law 10708
subst 10707 388 17 1070 10709
addS 387 5
law 10711
subst 10704 10705 168 10710 10712
mp 10701 10702 10713
intro 10714
mp 10683 10699 10715
intro 10716
mp 10686 10687 10717
intro 10718
mp 10672 1070 10719
intro 10720
+ 645 0
= 10722 382
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 5890 10727
imp 10728 89
spec 10670 0 1070
spec 326 112 1070
mp 5890 1070 10731
* 382 193
+ 10733 0
= 10734 168
spec 10724 193 1070
+ 5583 0
= 10737 1
+ 387 382
= 5424 1
+ 64 1
+ 64 168
= 10741 10742
= 1 292
= 1 168
refl 6
law 10746
subst 10745 6 382 1070 10747
refl 382
law 10749
subst 10744 382 6 10748 10750
+ 58 6
refl 10752
law 10753
subst 10743 6 382 10751 10754
subst 10740 10700 168 10713 10755
mulS 382 1
law 10757
add0 10733
law 10759
subst 10738 10733 10739 10758 10760
subst 10738 10739 168 10756 10761
mp 10735 10736 10762
intro 10763
mp 10726 10732 10764
intro 10765
mp 10729 10730 10766
intro 10767
mp 10672 1070 10768
intro 10769
mp 10674 10721 10770
intro 10771
dne 10772
mp 10672 1070 10773
intro 10774
gen 10775
mp 391 10661 10776
intro 10777
dne 10778
intro 10779
mp 394 1070 5313
intro 10781
dne 10782
mp 386 10780 10783
mp 10655 1070 10784
intro 10785
gen 10786
mp 397 1070 10787
intro 10788
dne 10789
intro 10790
gen 10791
mp 10603 10644 10792
gen 10793
mp 400 10591 10794
intro 10795
= 8 382
imp 10797 89
all 10798
imp 10799 89
imp 10800 367
imp 331 10801
all 10802
imp 10803 371
imp 10804 89
imp 10805 89
imp 331 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 379 10811
all 10812
= 8 0
imp 10814 89
all 10815
imp 10816 89
imp 10817 367
imp 331 10818
all 10819
imp 10820 200
imp 10821 89
imp 10822 89
imp 331 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
ind 379
= 59 168
imp 10830 89
all 10831
imp 10832 89
imp 10817 10833
imp 331 10834
all 10835
imp 102 89
imp 10836 10837
imp 10838 89
imp 10839 89
imp 326 10840
imp 10841 89
spec 10826 193 1070
= 298 0
imp 10844 89
all 10845
imp 10846 89
spec 181 0 1070
imp 108 331
imp 302 10849
all 10850
spec 125 51 1070
spec 10851 1 10852
spec 10850 0 10853
mp 331 10854 1070
mp 10817 10855 1070
mp 10847 10848 10856
intro 10857
dne 10858
intro 10859
intro 10860
gen 10861
mp 10836 1070 10862
mp 102 10863 4925
intro 10864
mp 10839 10625 10865
intro 10866
mp 10842 10843 10867
intro 10868
mp 10828 10829 10869
= 8 292
imp 10871 89
all 10872
imp 10873 89
imp 10874 367
imp 331 10875
all 10876
imp 709 89
imp 10877 10878
imp 10879 89
imp 10880 89
imp 331 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
* 5 168
= 298 10887
imp 10888 89
all 10889
imp 10890 89
* 17 382
= 59 10892
imp 10893 89
all 10894
imp 10895 89
imp 10800 10896
imp 331 10897
all 10898
= 113 10887
imp 10900 89
all 10901
imp 10902 89
imp 10903 89
imp 10899 10904
imp 10905 89
imp 10906 89
imp 10891 10907
imp 10908 89
spec 10884 10168 1070
= 298 168
imp 10911 89
all 10912
imp 10913 89
spec 338 1 1070
spec 337 6 10915
mp 331 10916 1070
spec 326 5 1070
mp 10914 10917 10918
mp 10891 1070 10919
imp 10745 89
= 70 112
imp 10922 89
all 10923
imp 10924 89
= 70 148
imp 10926 89
all 10927
imp 10928 89
imp 10925 10929
spec 351 1 1070
spec 350 5 10931
spec 10930 168 10932
imp 447 495
imp 331 10934
spec 10935 1 1070
mp 331 10936 1070
spec 216 17 8219
spec 209 168 8217
mp 10800 10939 1070
mp 10921 10940 1070
mp 386 10938 10941
mp 363 10937 10942
mp 367 10933 10943
mp 10896 1070 10944
intro 10945
= 64 10887
spec 10894 5 1070
= 2035 10892
subst 1739 1 168 1070 1741
* 1 382
= 387 10951
spec 66 168 1070
spec 10952 5 10953
subst 10949 168 1 10950 10954
mp 10947 10948 10955
intro 10956
mp 10896 1070 10957
intro 10958
mp 10921 10946 10959
intro 10960
dne 10961
intro 10962
intro 10963
gen 10964
mp 10899 1070 10965
= 8 10887
imp 10967 89
all 10968
imp 10969 89
spec 4025 1 4026
spec 5831 10168 10971
mp 121 10972 1070
spec 358 1 1070
spec 357 6 10974
mp 10914 10975 10918
mp 10970 10973 10976
mp 10903 10966 10977
intro 10978
mp 10906 10920 10979
intro 10980
mp 10909 10910 10981
intro 10982
intro 10983
mp 121 1070 1070
intro 10985
intro 10986
mp 372 1070 10987
intro 10988
dne 10989
mp 121 10984 10990
intro 10991
mp 370 1070 1070
intro 10993
intro 10994
mp 372 1070 10995
intro 10996
dne 10997
mp 370 10992 10998
intro 10999
mp 373 1070 1070
intro 11001
intro 11002
mp 375 1070 11003
intro 11004
dne 11005
mp 373 11000 11006
intro 11007
mp 375 1070 4208
intro 11009
dne 11010
mp 331 11008 11011
intro 11012
mp 376 11013 1070
mp 10886 1070 11014
intro 11015
gen 11016
mp 378 1070 11017
intro 11018
dne 11019
intro 11020
gen 11021
mp 10813 10870 11022
gen 11023
mp 381 10796 11024
intro 11025
+ 6377 1
= 11027 69
imp 11028 89
all 11029
imp 11030 89
= 25 6377
imp 11032 89
all 11033
imp 11034 89
= 113 7219
imp 11036 89
all 11037
imp 11038 89
+ 7219 1
= 11040 5
imp 11041 89
all 11042
imp 11043 89
imp 11044 121
imp 11039 11045
spec 5832 6374 5833
spec 11046 59 11047
= 5 6374
imp 1737 121
spec 110 5 1070
spec 11050 6374 11051
= 1 6377
refl 6374
law 11054
subst 11053 6374 5 6400 11055
mp 11049 11052 11056
mp 11035 11048 11057
= 11040 148
imp 11059 89
all 11060
imp 11061 89
imp 331 11062
imp 8031 11063
= 147 1646
imp 11065 89
all 11066
imp 11067 89
imp 108 11068
imp 5882 11069
all 11070
= 1001 112
imp 11072 89
all 11073
imp 11074 89
= 1661 148
imp 11076 89
all 11077
imp 11078 89
imp 108 11079
imp 11075 11080
all 11081
all 11082
spec 157 5 1070
spec 11083 5 11084
spec 11071 51 11085
spec 11064 1 11086
mp 4243 11087 4245
mp 331 11088 1070
mp 11031 11058 11089
intro 11090
gen 11091
gen 11092
mp 359 11026 11093
intro 11094
= 976 432
imp 11096 89
all 11097
imp 11098 89
* 112 64
= 11100 69
spec 11097 64 1070
* 127 2211
= 11103 1
* 340 5
* 1646 17
= 11106 2035
refl 11105
law 11108
subst 11107 340 17 1070 11109
= 1 11106
spec 7738 1 7739
spec 7264 5 11112
subst 11111 11105 11100 11113 11109
subst 11104 11105 69 11110 11114
mp 11101 11102 11115
intro 11116
mp 11099 1070 11117
intro 11118
gen 11119
mp 343 1070 11120
intro 11121
dne 11122
intro 11123
gen 11124
gen 11125
gen 11126
mp 352 11095 11127
intro 11128
+ 8511 1
= 11130 69
imp 11131 89
all 11132
imp 11133 89
= 298 8511
imp 11135 89
all 11136
imp 11137 89
= 11130 5
imp 11139 89
all 11140
imp 11141 89
imp 11142 331
imp 11138 11143
spec 10851 8511 10852
spec 11144 59 11145
= 51 8511
= 51 1
imp 11148 331
spec 110 51 1070
spec 11149 8511 11150
= 1 8511
refl 8511
law 11153
subst 11152 8511 51 8526 11154
mp 11147 11151 11155
mp 11138 11146 11156
= 11130 148
imp 11158 89
all 11159
imp 11160 89
imp 331 11161
imp 572 11162
= 5901 1646
imp 11164 89
all 11165
imp 11166 89
imp 108 11167
imp 443 11168
all 11169
spec 5916 5 5917
spec 11170 51 11171
spec 11163 1 11172
mp 302 11173 1070
mp 331 11174 1070
mp 11134 11157 11175
intro 11176
intro 11177
gen 11178
gen 11179
mp 339 11129 11180
intro 11181
imp 97 326
spec 175 0 1070
spec 11183 1 11184
mp 97 11185 1317
gen 11186
mp 327 11182 11187
intro 11188
imp 1739 89
spec 209 5 8217
imp 371 363
spec 206 5 1070
spec 11192 1 11193
mp 200 11194 1070
mp 204 11191 11195
spec 11050 1 11051
subst 1739 1 5 1070 1741
mp 104 11197 11198
mp 108 1070 11199
intro 11200
mp 11190 11196 11201
intro 11202
gen 11203
gen 11204
mp 322 11189 11205
intro 11206
+ 9033 1
= 11208 148
imp 11209 89
all 11210
imp 11211 89
= 304 9033
imp 11213 89
all 11214
imp 11215 89
* 255 112
s 11217
+ 11218 1
= 11219 3872
imp 11220 89
all 11221
imp 11222 89
+ 3872 1
= 11224 5
imp 11225 89
all 11226
imp 11227 89
= 11219 5
imp 11229 89
all 11230
imp 11231 89
imp 11228 11232
imp 11223 11233
* 591 127
s 11235
+ 11236 1
= 11237 17
imp 11238 89
all 11239
imp 11240 89
= 11237 5
imp 11242 89
all 11243
imp 11244 89
imp 108 11245
imp 11241 11246
all 11247
spec 125 8331 1070
spec 11248 9042 11249
spec 11234 70 11250
+ 146 51
+ 11252 1
= 11253 9033
imp 11254 89
all 11255
imp 11256 89
= 304 11252
imp 11258 89
all 11259
imp 11260 89
+ 11217 51
= 11219 11262
imp 11263 89
all 11264
imp 11265 89
+ 11262 1
= 11267 5
imp 11268 89
all 11269
imp 11270 89
imp 11271 11232
imp 11266 11272
+ 148 51
spec 11248 11274 11249
spec 11273 9042 11275
= 8331 11274
= 303 1
imp 11278 11232
spec 110 8331 1070
spec 11279 11274 11280
= 1 11252
= 11252 1
spec 9224 51 9225
= 11252 1613
refl 11274
law 11286
subst 11285 148 7008 7763 11287
subst 11283 8558 8351 11284 11288
subst 11282 11274 8351 11289 11287
s 7008
+ 2600 51
= 1 11292
= 11292 1
+ 2600 0
s 11295
= 11296 193
add0 7008
law 11298
refl 8564
law 11300
subst 11297 8563 7008 11299 11301
addS 7008 0
law 11303
subst 11294 8564 11291 11302 11304
refl 8558
law 11306
subst 11293 8558 11291 11305 11307
= 303 193
refl 8331
law 11310
subst 11309 148 7008 7763 11311
subst 11278 11291 8558 11308 11312
subst 11278 8558 8351 11284 11313
subst 11278 8351 11274 11290 11314
mp 11277 11281 11315
mp 11261 11276 11316
+ 146 17
+ 11318 1
= 11319 9033
imp 11320 89
all 11321
imp 11322 89
= 11253 11318
imp 11324 89
all 11325
imp 11326 89
+ 11217 112
= 11267 11328
imp 11329 89
all 11330
imp 11331 89
+ 11328 1
= 11333 5
imp 11334 89
all 11335
imp 11336 89
imp 11337 11271
imp 11332 11338
+ 11235 51
+ 11340 1
= 11341 17
imp 11342 89
all 11343
imp 11344 89
= 11341 5
imp 11346 89
all 11347
imp 11348 89
imp 108 11349
imp 11345 11350
all 11351
+ 148 5
spec 125 11274 1070
spec 11352 11353 11354
spec 11339 9042 11355
= 147 146
imp 11357 89
all 11358
imp 11359 89
+ 11217 1
= 11361 11217
imp 11362 89
all 11363
imp 11364 89
+ 11217 5
= 11267 11366
imp 11367 89
all 11368
imp 11369 89
imp 331 11370
imp 11365 11371
+ 11235 1
= 11373 11235
imp 11374 89
all 11375
imp 11376 89
+ 11235 17
+ 11378 1
+ 11235 5
= 11379 11380
imp 11381 89
all 11382
imp 11383 89
imp 108 11384
imp 11377 11385
all 11386
* 598 255
+ 11388 1
= 11389 112
imp 11390 89
all 11391
imp 11392 89
+ 11388 17
+ 11394 1
= 11395 135
imp 11396 89
all 11397
imp 11398 89
imp 108 11399
imp 11393 11400
all 11401
all 11402
spec 144 148 1070
spec 11403 148 11404
spec 11387 51 11405
spec 11372 5 11406
spec 92 148 1070
mp 11360 11407 11408
mp 302 11409 1070
mp 11327 11356 11410
= 11353 9042
= 11318 1
imp 11413 11337
spec 110 11353 1070
spec 11414 9042 11415
= 1 9033
subst 11417 9042 9373 9523 9521
+ 7008 5
spec 9224 5 9225
= 11318 42
refl 11353
law 11422
subst 11421 148 7008 7763 11423
subst 11413 11419 9373 11420 11424
subst 11413 9373 9042 11418 11425
mp 11412 11416 11426
mp 11323 11411 11427
mp 11257 11317 11428
mp 11216 11251 11429
= 3846 127
imp 11431 89
all 11432
imp 11433 89
= 11224 1646
imp 11435 89
all 11436
imp 11437 89
imp 121 11438
imp 11434 11439
= 4041 255
imp 11441 89
all 11442
imp 11443 89
= 5538 1685
imp 11445 89
all 11446
imp 11447 89
imp 108 11448
imp 11444 11449
all 11450
= 3171 112
imp 11452 89
all 11453
imp 11454 89
= 5618 148
imp 11456 89
all 11457
imp 11458 89
imp 108 11459
imp 11455 11460
all 11461
all 11462
spec 157 382 1070
spec 11463 17 11464
spec 11451 5 11465
spec 11440 1 11466
mp 297 11467 1070
mp 108 11468 1070
mp 11212 11430 11469
intro 11470
intro 11471
intro 11472
gen 11473
gen 11474
gen 11475
gen 11476
mp 315 11207 11477
intro 11478
= 51 228
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 226 11484
imp 11485 89
= 51 247
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
imp 245 11491
imp 11492 89
s 7526
+ 11494 1
= 11495 261
imp 11496 89
all 11497
imp 11498 89
+ 266 7526
= 51 11500
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
imp 11499 11505
imp 11506 89
imp 11493 11507
imp 239 11508
all 11509
all 11510
imp 11486 89
imp 11511 11512
imp 11513 89
imp 11514 89
imp 11486 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
spec 288 51 1070
s 8511
= 220 11522
imp 11523 89
all 11524
imp 11525 89
* 1 11522
+ 11527 51
= 51 11528
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
imp 11526 11533
imp 11534 89
* 168 51
s 11536
= 7 11537
imp 11538 89
all 11539
imp 11540 89
* 1 11537
+ 11542 5
= 51 11543
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
imp 11541 11548
imp 11549 89
+ 11291 1
* 259 51
s 11552
= 11551 11553
imp 11554 89
all 11555
imp 11556 89
* 1 11553
+ 11558 7008
= 51 11559
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
imp 11557 11564
imp 11565 89
imp 11550 11566
imp 239 11567
all 11568
all 11569
imp 11535 89
imp 11570 11571
imp 11572 89
imp 11573 89
imp 11535 11574
imp 11575 89
spec 11518 51 1070
+ 219 0
= 11578 11522
spec 11524 0 1070
= 11578 1
+ 51 51
= 1 11522
= 11522 1
= 1 11582
= 11582 1
+ 51 0
s 11587
= 11588 193
add0 51
law 11590
refl 11588
law 11592
subst 11589 11587 51 11591 11593
addS 51 0
law 11595
subst 11586 11588 219 11594 11596
refl 11582
law 11598
subst 11585 11582 219 11597 11599
= 11522 193
refl 11522
law 11602
subst 11601 8511 51 8526 11603
subst 11584 219 11582 11600 11604
subst 11583 11522 11582 11605 11603
+ 11582 0
add0 11582
law 11608
= 11578 1619
refl 11578
law 11611
subst 11610 219 11582 11600 11612
subst 11581 11607 11582 11609 11613
subst 11581 11582 11522 11606 11614
mp 11579 11580 11615
intro 11616
mp 11526 1070 11617
* 0 11522
+ 11619 51
= 51 11620
spec 11530 0 1070
= 1 11620
= 11620 1
+ 0 51
spec 3 51 1070
= 11620 1613
= 11619 1
* 0 11582
spec 49 11582 1070
= 11619 48
refl 11619
law 11632
subst 11631 11522 11582 11605 11633
subst 11628 11629 0 11630 11634
refl 11620
law 11636
subst 11627 11619 0 11635 11637
subst 11624 11625 51 11626 11638
subst 11623 11620 51 11639 11637
mp 11621 11622 11640
intro 11641
mp 11532 11618 11642
intro 11643
mp 11535 1070 11644
mp 11570 1070 4319
mp 11535 11646 11644
intro 11647
mp 11573 11645 11648
intro 11649
mp 11576 11577 11650
intro 11651
mp 11520 11521 11652
intro 11653
gen 11654
mp 291 11479 11655
intro 11656
+ 8952 1
= 11658 1616
imp 11659 89
all 11660
imp 11661 89
= 7098 18
imp 11663 89
all 11664
imp 11665 89
imp 11666 5829
all 11667
spec 166 5 1070
spec 11668 1 11669
spec 164 51 11670
= 169 1616
imp 11672 89
all 11673
imp 11674 89
= 11658 168
imp 11676 89
all 11677
imp 11678 89
+ 7381 1
= 11680 382
imp 11681 89
all 11682
imp 11683 89
= 11680 5
imp 11685 89
all 11686
imp 11687 89
imp 1309 11688
imp 11684 11689
+ 6553 1
= 11691 17
imp 11692 89
all 11693
imp 11694 89
= 11691 5
imp 11696 89
all 11697
imp 11698 89
imp 108 11699
imp 11695 11700
all 11701
spec 125 1616 1070
spec 11702 6 11703
spec 11690 1613 11704
= 1616 6
imp 8954 11688
spec 110 1616 1070
spec 11707 6 11708
subst 10745 6 6541 8969 10747
subst 8954 6541 6 11710 8951
mp 11706 11709 11711
mp 11679 11705 11712
= 7 1616
imp 11714 89
all 11715
imp 11716 89
= 739 168
imp 11718 89
all 11719
imp 11720 89
imp 186 1309
imp 11721 11722
spec 4306 193 4307
spec 11723 1613 11724
mp 173 11725 1070
= 193 1613
spec 1608 1613 1609
subst 1617 1613 298 1615 1633
subst 1607 298 1613 11729 1642
mp 11727 11728 11730
mp 11717 11726 11731
mp 11675 11713 11732
mp 11662 11671 11733
intro 11734
gen 11735
gen 11736
mp 218 11657 11737
intro 11738
spec 4306 1 4307
spec 1311 5 11740
spec 3107 1 3108
mp 108 11742 1070
mp 187 11743 1070
mp 186 11741 11744
mp 204 11745 1070
mp 4288 4289 11746
intro 11747
dne 11748
intro 11749
intro 11750
gen 11751
gen 11752
mp 215 11739 11753
intro 11754
mp 192 10483 1070
spec 295 1 1070
+ 292 5
= 11758 1
= 1 133
refl 135
law 11761
subst 11760 135 17 1070 11762
subst 6193 17 135 11763 6200
= 11758 128
+ 51 4032
+ 112 193
+ 127 6
= 1 11768
= 11768 1
+ 112 298
+ 127 6541
= 11772 1
+ 51 113
+ 51 3833
= 11775 298
spec 6778 1 6779
refl 11774
law 11778
subst 11776 113 4032 11777 11779
+ 127 298
+ 51 128
= 11781 11782
spec 6790 51 6791
spec 11783 1 11784
subst 11773 11774 11766 11780 11785
= 11768 128
refl 11767
law 11788
subst 11787 193 298 1642 11789
subst 11770 11771 11766 11786 11790
subst 11769 11767 11766 11791 11789
+ 7174 1
+ 6523 5
= 11794 1
+ 6523 1
= 11796 11782
spec 8386 112 8387
spec 11797 1 11798
subst 11795 11774 11766 11780 11799
= 11758 13
refl 739
law 11802
subst 11801 382 7174 7399 11803
subst 11759 11793 11766 11800 11804
subst 11759 11766 11767 11792 11805
subst 11765 193 5 9722 11806
subst 11759 135 17 11764 11807
mp 1302 11757 11808
intro 11809
mp 297 1070 11810
intro 11811
gen 11812
mp 196 11756 11813
intro 11814
dne 11815
mp 1305 1070 11816
intro 11817
= 112 1
= 112 113
= 1 7385
refl 8955
law 11822
subst 11821 8955 17 9349 11823
subst 11820 0 1 1742 11824
subst 11819 25 5 1070 11825
mp 37 1070 11826
intro 11827
dne 11828
mp 1305 1070 11829
intro 11830
mp 192 11818 11831
intro 11832
dne 11833
mp 1305 1070 11834
intro 11835
gen 11836
mp 107 1070 11837
intro 11838
dne 11839
intro 11840
intro 11841
gen 11842
gen 11843
mp 211 11755 11844
intro 11845
imp 186 89
= 8 168
imp 11848 89
all 11849
imp 11850 89
imp 11847 11851
all 11852
imp 206 11853
all 11854
imp 97 89
imp 11856 10817
all 11857
ind 206
mp 97 1070 1317
intro 11860
dne 11861
intro 11862
gen 11863
mp 11858 11859 11864
= 25 382
imp 11866 89
all 11867
imp 11868 89
spec 175 1 1070
spec 174 17 11870
imp 10878 447
spec 11872 1 1070
= 293 6
imp 11874 89
all 11875
imp 11876 89
imp 709 11877
spec 175 17 1070
spec 11878 1 11879
mp 121 11880 1070
subst 4303 193 5 9722 11881
mp 1305 1070 11882
intro 11883
mp 371 11873 11884
mp 363 11871 11885
subst 10874 193 5 9722 11886
mp 11869 1070 11887
intro 11888
gen 11889
mp 196 11756 11890
intro 11891
dne 11892
mp 11851 1070 11893
intro 11894
spec 97 6 1070
subst 10800 0 1 1742 11896
mp 11851 1070 11897
intro 11898
mp 192 11895 11899
intro 11900
dne 11901
intro 11902
gen 11903
intro 11904
gen 11905
mp 11855 11865 11906
mp 207 11846 11907
intro 11908
= 193 0
imp 11910 89
= 6 193
imp 11912 89
all 11913
imp 11914 89
imp 11911 11915
imp 198 11916
all 11917
imp 1335 89
= 0 193
imp 11920 89
all 11921
imp 11922 89
imp 11919 11923
ind 198
mp 1335 1070 1444
intro 11926
dne 11927
intro 11928
mp 11924 11925 11929
= 193 193
spec 11913 1 1070
refl 193
law 11933
mp 11931 11932 11934
intro 11935
intro 11936
intro 11937
gen 11938
mp 11918 11930 11939
mp 199 11909 11940
intro 11941
mp 186 11741 1070
spec 110 1 1070
spec 109 5 11944
subst 3136 5 1 1070 3138
mp 1739 11945 11946
mp 204 11943 11947
mp 4288 4289 11948
intro 11949
intro 11950
gen 11951
gen 11952
mp 190 11942 11953
intro 11954
nz 1
law 11956
+ 5 193
= 11958 1621
+ 1 6
= 11960 1619
= 6 0
imp 11961 11962
+ 1 168
= 11964 13
= 168 5
imp 11965 11966
all 11967
spec 46 193 1070
spec 11968 0 11969
spec 11963 5 11970
+ 17 6
= 11972 1
= 1 8955
refl 1621
law 11975
subst 11974 1621 5 8959 11976
subst 8934 5 1621 11977 1070
+ 17 6541
= 11979 1
+ 17 298
= 11981 8944
spec 6631 51 6632
spec 11982 1 11983
subst 11980 7865 8931 8942 11984
= 11972 25
refl 11958
law 11987
subst 11986 193 298 1642 11988
subst 11973 7864 8931 11985 11989
subst 11973 8931 7 8974 11990
subst 11973 7 1621 11978 11991
mp 11959 11971 11992
mp 11910 11957 11993
mp 89 1070 11994
intro 11995
gen 11996
mp 179 1070 11997
intro 11998
dne 11999
intro 12000
gen 12001
mp 182 11955 12002
intro 12003
spec 11719 1 1070
+ 382 5
= 12006 193
= 1 135
refl 25
law 12009
subst 12008 25 5 1070 12010
subst 3136 5 25 12011 3138
= 12006 1
+ 51 42
s 25
s 135
= 1 12016
= 12016 1
+ 42 51
+ 5 112
+ 12020 51
= 12021 1
+ 1 8935
spec 7866 17 7868
+ 1 8952
+ 5 7381
= 12026 8
refl 12025
law 12028
subst 12027 8952 8935 9344 12029
+ 12020 1
= 12031 6629
spec 22 17 6323
spec 12032 51 12033
subst 12022 12025 12023 12030 12034
subst 12022 12023 12014 12024 12035
s 42
= 1 12021
+ 42 0
s 12039
+ 12020 0
s 12041
= 12042 193
add0 42
law 12044
refl 12040
law 12046
subst 12043 12039 42 12045 12047
addS 42 0
law 12049
subst 12022 12040 12037 12048 12050
refl 12019
law 12052
subst 12038 12019 12037 12051 12053
= 12016 193
spec 4033 1 4034
refl 12015
law 12057
subst 12055 25 42 12056 12058
subst 12018 12037 12019 12054 12059
subst 12018 12019 12014 12036 12060
subst 12017 12015 12014 12061 12058
+ 7174 5
= 12063 1
+ 51 135
= 12065 298
refl 8944
law 12067
subst 12066 25 42 12056 12068
= 11793 11774
spec 8386 17 8387
spec 12070 1 12071
subst 12064 8944 12014 12069 12072
= 12006 13
refl 169
law 12075
subst 12074 168 8935 9359 12076
subst 12013 8943 12014 12073 12077
subst 12013 12014 12015 12062 12078
subst 12007 25 5 12012 12079
mp 170 12005 12080
intro 12081
mp 11721 1070 12082
intro 12083
gen 12084
mp 107 1070 12085
intro 12086
dne 12087
intro 12088
gen 12089
gen 12090
mp 176 12004 12091
intro 12092
spec 130 1 1070
+ 113 5
= 12095 18
= 7098 113
= 3833 112
imp 12097 12098
= 3690 8
= 3689 5
imp 12100 12101
all 12102
spec 40 113 1070
spec 12103 17 12104
spec 12099 5 12105
+ 3833 17
= 12107 1
+ 1 12020
+ 133 5
= 1 12110
= 12110 1
+ 17 127
+ 12113 5
= 12114 1
+ 5 4032
spec 32 112 6647
+ 17 3833
= 12118 25
refl 6629
law 12120
subst 12119 113 4032 11777 12121
+ 12113 1
+ 17 128
= 12123 12124
spec 6280 112 6281
spec 12125 1 12126
subst 12115 6629 12116 12122 12127
subst 12115 12116 12109 12117 12128
= 12110 13
spec 6778 5 6779
refl 159
law 12132
subst 12130 135 12020 12131 12133
subst 12112 12031 12109 12129 12134
subst 12111 159 12109 12135 12133
+ 4032 5
+ 5 127
+ 12138 17
= 12139 1
+ 1 135
+ 5 133
= 12142 8
refl 12141
law 12144
subst 12143 135 12020 12131 12145
+ 12138 1
= 12147 6799
spec 22 112 6323
spec 12148 5 12149
subst 12140 12141 12109 12146 12150
= 12107 42
refl 12095
law 12153
subst 12152 113 4032 11777 12154
subst 12108 12137 12109 12151 12155
subst 12108 12109 159 12136 12156
subst 12108 159 18 1070 12157
mp 12096 12106 12158
mp 114 12094 12159
intro 12160
mp 132 1070 12161
intro 12162
gen 12163
mp 162 1070 12164
intro 12165
dne 12166
intro 12167
gen 12168
gen 12169
gen 12170
mp 167 12093 12171
intro 12172
= 11361 146
imp 12174 89
all 12175
imp 12176 89
= 11373 11217
imp 12178 89
all 12179
imp 12180 89
+ 7008 976
+ 11217 12182
= 12183 146
spec 12179 12182 1070
+ 2600 64
+ 11235 12186
= 12187 7522
= 1 6162
refl 554
law 12190
subst 12189 554 127 1070 12191
subst 5104 127 554 12192 5106
* 6162 5
+ 2600 12194
+ 11235 12195
* 6162 1
= 12196 12197
= 1 3833
refl 113
law 12200
subst 12199 113 17 1070 12201
subst 6193 17 113 12202 6200
= 12196 1
+ 7008 871
+ 6206 12205
+ 64 12206
* 554 113
* 6162 3833
= 1 12209
= 12209 1
+ 5 255
* 12212 4032
+ 17 591
* 12214 12138
= 12215 1
+ 64 7008
+ 6206 871
+ 12217 12218
+ 2211 2600
+ 2220 2505
+ 12220 12221
= 12222 1
+ 7008 12218
+ 64 12224
+ 2600 12221
+ 2211 12226
= 12227 7049
+ 2600 6250
+ 2220 8371
= 12229 12230
spec 9403 6206 9404
spec 12231 871 12232
refl 12225
law 12234
subst 12228 12224 12206 12233 12235
+ 12220 1
+ 2211 8371
= 12237 12238
spec 7165 7008 7166
spec 12239 12218 12240
subst 12223 12225 12207 12236 12241
* 5 4032
* 255 4032
+ 12243 12244
* 17 12138
* 591 12138
+ 12246 12247
= 12248 1
+ 12217 12244
+ 12220 12247
= 12251 12237
= 12247 1
+ 1047 11217
+ 1693 11235
= 12255 1
+ 6206 11217
+ 2220 11235
= 12258 6250
spec 6863 112 6864
refl 12257
law 12261
subst 12259 11217 871 12260 12262
+ 1 11235
= 12255 12264
refl 12254
law 12266
subst 12265 1047 6206 6865 12267
subst 12256 12257 12218 12263 12268
* 591 8
+ 1693 1151
= 12270 12271
* 598 8
+ 2241 1556
= 12273 12274
all 12275
spec 74 255 1070
spec 12276 1 12277
spec 12272 112 12278
subst 12253 12254 12218 12269 12279
refl 12250
law 12281
subst 12252 12244 12218 12280 12282
+ 1 12247
= 12248 12284
= 12246 1
+ 59 7008
+ 69 2600
= 12288 9223
refl 12287
law 12290
subst 12289 59 64 8431 12291
spec 6391 1 6392
spec 72 112 12293
subst 12286 12287 12217 12292 12294
refl 12245
law 12296
subst 12285 12243 12217 12295 12297
subst 12249 12250 12219 12283 12298
* 12214 1
+ 70 1151
= 12300 12301
* 135 1
+ 340 59
= 12303 12304
all 12305
spec 80 5 1070
spec 12306 255 12307
spec 12302 4032 12308
subst 12216 12245 12219 12299 12309
subst 12216 12219 12207 12242 12310
* 12212 113
* 12214 3833
= 12313 12300
refl 12312
law 12315
subst 12314 113 4032 11777 12316
* 1 3833
= 12209 12318
spec 6485 5 6486
refl 12208
law 12321
subst 12319 554 12212 12320 12322
subst 12211 12312 12213 12317 12323
subst 12211 12213 12207 12311 12324
subst 12210 12208 12207 12325 12322
+ 6206 7008
+ 64 12327
+ 871 12328
+ 2220 2600
+ 2211 12330
+ 2505 12331
= 12332 1
+ 871 12327
+ 64 12334
+ 2505 12330
+ 2211 12336
= 12337 7049
= 12336 1
+ 871 7008
+ 6206 12340
+ 2505 2600
+ 2220 12342
= 12343 6250
+ 2505 1
+ 1 2505
= 12345 12346
spec 15 871 1070
spec 12347 7008 12348
refl 12341
law 12350
subst 12344 12340 12205 12349 12351
+ 2505 6250
+ 2220 12345
= 12353 12354
+ 2535 8
+ 2535 1
+ 5 12357
= 12356 12358
all 12359
spec 34 871 1070
spec 12360 6206 12361
spec 12355 7008 12362
subst 12339 12341 12206 12352 12363
refl 12335
law 12365
subst 12338 12334 12206 12364 12366
+ 2505 7049
+ 2211 12345
= 12368 12369
spec 12360 64 12361
spec 12370 12327 12371
subst 12333 12335 12207 12367 12372
* 554 1
+ 7008 12374
+ 871 12375
+ 2505 12195
= 12377 12345
= 12195 1
+ 64 6206
+ 7008 12380
+ 2211 2220
+ 2600 12382
= 12383 1
+ 7008 6206
+ 64 12385
+ 2600 2220
+ 2211 12387
= 12388 7049
spec 9224 6206 9225
refl 12386
law 12391
subst 12389 12385 12327 12390 12392
+ 2600 7049
= 12394 12238
spec 9403 64 9404
spec 12395 6206 12396
subst 12384 12386 12328 12393 12397
= 12195 8371
= 12194 1
* 12212 1
* 12214 5
= 12402 1
+ 59 1047
+ 69 1693
= 12405 1
+ 64 1047
+ 2211 1693
= 12408 7049
refl 12407
law 12410
subst 12409 1047 6206 6865 12411
= 12405 6869
refl 12404
law 12414
subst 12413 59 64 8431 12415
subst 12406 12407 12380 12412 12416
spec 12302 1 12308
subst 12403 12404 12380 12417 12418
= 12194 64
refl 12374
law 12421
subst 12420 554 12212 12320 12422
subst 12400 12401 12380 12419 12423
refl 12375
law 12425
subst 12399 12374 12380 12424 12426
subst 12379 12381 12328 12398 12427
refl 12376
law 12429
subst 12378 12375 12328 12428 12430
+ 1 12195
= 12196 12432
+ 11217 12375
refl 12434
law 12435
subst 12433 11217 871 12260 12436
subst 12204 12376 12329 12431 12437
subst 12204 12329 12207 12373 12438
subst 12204 12207 12208 12326 12439
subst 12198 113 17 12203 12440
subst 12188 554 127 12193 12441
mp 12184 12185 12442
intro 12443
mp 12181 1070 12444
intro 12445
gen 12446
mp 116 1070 12447
intro 12448
dne 12449
mp 12177 1070 12450
intro 12451
gen 12452
mp 131 1070 12453
intro 12454
dne 12455
intro 12456
intro 12457
gen 12458
gen 12459
gen 12460
gen 12461
mp 158 12173 12462
intro 12463
+ 255 112
+ 12465 1
= 12466 133
imp 12467 89
all 12468
imp 12469 89
+ 591 127
+ 12471 1
= 12472 12465
imp 12473 89
all 12474
imp 12475 89
+ 12465 8
= 12477 133
spec 12474 8 1070
+ 12471 18
= 12480 4032
+ 6162 1
= 12480 12482
= 12480 1
+ 112 255
+ 5 12485
+ 1 12486
+ 554 113
+ 6162 3833
= 1 12489
= 12489 1
+ 12212 4032
+ 12214 12138
= 12493 1
+ 1 12485
+ 5 12495
spec 32 12485 6647
+ 255 4032
+ 5 12498
+ 591 12138
+ 17 12500
= 12501 25
= 12500 1
+ 1 12465
+ 5 12471
= 12505 8
spec 6485 112 6486
refl 12504
law 12508
subst 12506 12465 12485 12507 12509
+ 591 8
+ 5 1100
= 12511 12512
+ 598 8
+ 5 1510
= 12514 12515
all 12516
spec 34 255 1070
spec 12517 1 12518
spec 12513 112 12519
subst 12503 12504 12495 12510 12520
refl 12499
law 12522
subst 12502 12498 12495 12521 12523
+ 12214 1
+ 17 1100
= 12525 12526
spec 6280 255 6281
spec 12527 4032 12528
subst 12494 12499 12496 12524 12529
subst 12494 12496 12487 12497 12530
+ 12212 113
+ 12214 3833
= 12533 12525
refl 12532
law 12535
subst 12534 113 4032 11777 12536
+ 1 3833
= 12489 12538
refl 12488
law 12540
subst 12539 554 12212 12320 12541
subst 12491 12532 12492 12537 12542
subst 12491 12492 12487 12531 12543
subst 12490 12488 12487 12544 12541
+ 12485 13
+ 127 591
+ 12547 6332
= 12548 1
+ 1 12212
+ 112 12550
+ 5 12214
+ 127 12552
= 12553 1
+ 112 12212
+ 1 12555
+ 127 12214
+ 5 12557
= 12558 8
+ 127 25
= 12560 12124
spec 6790 5 6791
spec 12561 255 12562
refl 12556
law 12564
subst 12559 12555 12486 12563 12565
spec 6800 12212 6801
subst 12554 12556 12487 12566 12567
+ 255 13
+ 112 12569
+ 591 6332
+ 127 12571
= 12572 128
= 12571 1
+ 1 554
+ 5 6162
= 12576 8
refl 12575
law 12578
subst 12577 554 12212 12320 12579
spec 12513 5 12519
subst 12574 12575 12550 12580 12581
refl 12570
law 12583
subst 12573 12569 12550 12582 12584
+ 12547 1
+ 127 1100
= 12586 12587
+ 554 1
= 12589 6787
all 12590
spec 23 112 1070
spec 12591 255 12592
spec 12588 13 12593
subst 12549 12570 12551 12585 12594
subst 12549 12551 12487 12568 12595
+ 12485 8
+ 12547 18
= 12598 12586
refl 12597
law 12600
subst 12599 8 13 6589 12601
+ 1 18
= 12480 12603
refl 12477
law 12605
subst 12604 12465 12485 12507 12606
subst 12484 12597 12546 12602 12607
subst 12484 12546 12487 12596 12608
subst 12484 12487 12488 12545 12609
subst 12483 113 17 12203 12610
subst 12481 554 127 12193 12611
mp 12478 12479 12612
intro 12613
mp 12476 1070 12614
intro 12615
gen 12616
mp 116 1070 12617
intro 12618
dne 12619
mp 12470 1070 12620
intro 12621
gen 12622
mp 131 1070 12623
intro 12624
dne 12625
intro 12626
intro 12627
gen 12628
gen 12629
gen 12630
gen 12631
mp 145 12464 12632
intro 12633
= 6798 17
spec 11073 8 1070
+ 255 18
= 12637 1
= 12637 13
= 1 3689
subst 12640 3833 112 1070 3840
subst 2276 112 3833 12641 2278
+ 1 12138
+ 3689 5
= 1 12644
= 12644 1
+ 4029 5
= 12647 1
+ 5 5138
spec 32 127 6647
+ 17 554
= 12651 25
spec 6554 1 6555
refl 6799
law 12654
subst 12652 128 5138 12653 12655
+ 4029 1
+ 17 1001
= 12657 12658
spec 6280 127 6281
spec 12659 1 12660
subst 12648 6799 12649 12656 12661
subst 12648 12649 12643 12650 12662
= 12644 13
spec 6554 5 6555
refl 7098
law 12666
subst 12664 3833 12138 12665 12667
subst 12646 12147 12643 12663 12668
subst 12645 7098 12643 12669 12667
+ 127 13
+ 255 6332
= 12672 1
+ 5 3689
= 12674 8
refl 12538
law 12676
subst 12675 3833 12138 12665 12677
all 12513
spec 34 127 1070
spec 12679 1 12680
spec 6789 5 12681
subst 12673 12538 12643 12678 12682
= 12637 1001
refl 6798
law 12685
subst 12684 8 13 6589 12686
subst 12638 12671 12643 12683 12687
subst 12638 12643 7098 12670 12688
subst 12639 3833 112 12642 12689
subst 12638 113 17 12203 12690
mp 12635 12636 12691
intro 12692
mp 11075 1070 12693
intro 12694
gen 12695
mp 116 1070 12696
intro 12697
dne 12698
mp 5829 1070 12699
intro 12700
gen 12701
mp 116 1070 12702
intro 12703
dne 12704
intro 12705
intro 12706
gen 12707
gen 12708
gen 12709
mp 126 12634 12710
intro 12711
= 1621 1
spec 106 0 1070
= 8955 1
subst 12715 5 1 1070 8959
mp 12713 12714 12716
intro 12717
intro 12718
gen 12719
gen 12720
mp 111 12712 12721
intro 12722
= 1613 193
spec 100 51 1070
= 1 6
subst 12726 193 298 1642 11934
subst 1618 298 193 12727 1615
mp 12724 12725 12728
intro 12729
gen 12730
mp 103 12723 12731
intro 12732
spec 95 1 1070
spec 3 1 1070
mp 3 12734 12735
intro 12736
gen 12737
mp 98 12733 12738
intro 12739
= 1619 1
spec 90 0 1070
mp 12741 12742 1625
intro 12743
gen 12744
mp 93 12740 12745
intro 12746
* 69 193
* 5 193
* 17 12749
= 12748 12750
imp 84 12751
all 12752
* 59 0
* 1 0
* 5 12755
= 12754 12756
ind 84
* 69 0
= 12759 1
* 5 0
* 17 0
= 12762 70
= 1 12761
mul0 1
law 12765
refl 12755
law 12767
subst 12764 12755 0 12766 12768
refl 12761
law 12770
subst 12763 0 12755 12769 12771
= 1 12762
mul0 5
law 12774
subst 12773 12761 0 12775 12771
subst 1730 12761 12756 12772 12776
mul0 59
law 12778
subst 12760 0 12756 12777 12779
mp 12757 12758 12780
* 432 6
= 12782 1
+ 82 69
* 432 5
+ 12785 432
= 12786 1
+ 83 69
+ 9644 432
= 12789 1
+ 59 5
* 17 12791
+ 69 17
* 112 12793
= 12794 340
* 17 6
= 1 12796
mulS 5 1
law 12798
refl 12749
law 12800
subst 12797 12749 12791 12799 12801
refl 12792
law 12803
subst 12795 12791 12749 12802 12804
= 1 12794
+ 69 1
* 112 12807
+ 9644 340
= 12808 12809
spec 7232 59 7233
spec 12810 5 12811
subst 12806 12792 12788 12812 12804
subst 12790 12792 12750 12805 12813
= 12786 8736
refl 12784
law 12816
subst 12815 82 83 1070 12817
subst 12787 12788 12750 12814 12818
mulS 69 1
law 12820
subst 12783 12784 12750 12819 12821
intro 12822
gen 12823
mp 12753 12781 12824
gen 12825
gen 12826
mp 87 12747 12827
intro 12828
+ 112 17
* 12830 5
= 12831 1
* 1 18
* 5 12830
= 12834 1
+ 2035 64
+ 7008 2211
= 12837 1
+ 70 64
+ 148 2211
+ 148 1
= 12840 12841
spec 66 1 1070
spec 65 5 12843
refl 12839
law 12845
subst 12842 64 59 12844 12846
+ 1 2211
= 12837 12848
spec 65 17 12843
refl 12836
law 12851
subst 12849 2035 70 12850 12852
subst 12838 12839 77 12847 12853
* 5 113
+ 7008 59
= 12855 12856
spec 73 17 6428
spec 12857 5 12858
subst 12835 12836 77 12854 12859
* 12830 1
* 1 12830
= 12861 12862
spec 66 18 1070
spec 12863 1 12864
subst 12832 12833 77 12860 12865
gen 12866
gen 12867
gen 12868
mp 81 12829 12869
intro 12870
* 17 11958
* 17 193
+ 69 12873
= 12872 12874
imp 72 12875
all 12876
* 5 1619
+ 59 12761
= 12878 12879
ind 72
* 17 1621
= 12882 1
= 69 1
+ 59 0
+ 69 0
= 12886 12807
refl 12885
law 12888
subst 12887 0 12761 12776 12889
= 1 12886
add0 59
law 12892
subst 12891 12885 59 12893 12889
subst 12884 12885 12879 12890 12894
= 12882 70
refl 12878
law 12897
subst 12896 1619 1 1625 12898
subst 12883 59 12879 12895 12899
mp 12880 12881 12900
* 112 11972
= 12902 1
* 17 9
s 18
* 112 12905
= 12906 1
+ 68 17
* 112 18
+ 12909 112
= 12910 1
+ 71 17
+ 432 148
+ 12913 112
= 12914 1
+ 70 17
+ 69 12916
+ 148 112
+ 432 12918
+ 432 1
= 12919 12920
* 112 6
= 1 12922
mulS 17 1
law 12924
refl 12873
law 12926
subst 12923 12873 12916 12925 12927
refl 12917
law 12929
subst 12921 12916 12873 12928 12930
+ 12913 1
+ 432 12841
= 12932 12933
+ 7003 5
+ 12935 1
+ 7003 8
= 12936 12937
all 12938
spec 23 69 1070
spec 12939 70 12940
spec 12934 17 12941
subst 12915 12917 12874 12931 12942
= 12910 4032
refl 12908
law 12945
subst 12944 68 71 1070 12946
subst 12911 12912 12874 12943 12947
mulS 17 8
law 12949
subst 12907 12908 12874 12948 12950
= 12902 340
addS 5 1
law 12953
refl 12872
law 12955
subst 12952 11958 9 12954 12956
subst 12903 12904 12874 12951 12957
intro 12958
gen 12959
mp 12877 12901 12960
gen 12961
gen 12962
mp 75 12871 12963
intro 12964
= 12749 10507
imp 65 12966
all 12967
= 12755 48
ind 65
= 12761 1
* 0 5
= 1 12972
spec 49 1 1070
refl 48
law 12975
subst 12973 48 0 12974 12976
subst 12971 0 48 12977 12766
mp 12969 12970 12978
= 12796 1
= 12793 1
+ 64 5
* 6 17
= 1 12983
spec 62 1 1070
spec 61 5 12985
refl 10507
law 12987
subst 12984 10507 12982 12986 12988
= 12793 42
refl 12791
law 12991
subst 12990 59 64 1070 12992
subst 12981 12982 10507 12989 12993
subst 12980 12791 10507 12994 12799
intro 12995
gen 12996
mp 12968 12979 12997
gen 12998
mp 67 12965 12999
intro 13000
* 6 193
+ 12749 193
= 13002 13003
imp 61 13004
all 13005
+ 12755 0
= 10626 13007
ind 61
= 10630 1
+ 12761 0
= 1 13011
add0 12755
law 13013
refl 13007
law 13015
subst 13012 13007 12755 13014 13016
subst 1730 12755 13007 13017 12769
subst 13010 0 13007 13018 10634
mp 13008 13009 13019
* 168 6
= 13021 1
+ 9188 168
= 13023 1
+ 60 6
+ 69 5
+ 13026 168
= 13027 1
+ 60 5
s 13029
+ 13026 17
s 13031
= 13032 1
+ 12791 1
s 13034
+ 12793 5
s 13036
= 13037 1
+ 12791 193
+ 12793 6
= 13040 11960
refl 13039
law 13042
subst 13041 12791 12749 12802 13043
= 1 13040
addS 12791 1
law 13046
subst 13045 13039 13035 13047 13043
subst 13038 13039 13003 13044 13048
= 13032 193
+ 13026 1
+ 12807 5
= 13051 13052
+ 524 1
+ 12920 5
= 13054 13055
all 13056
spec 29 59 1070
spec 13057 1 13058
spec 13053 5 13059
refl 13030
law 13061
subst 13050 13029 13034 13060 13062
subst 13033 13035 13003 13049 13063
addS 60 5
law 13065
subst 13028 13030 13003 13064 13066
= 13023 11964
subst 13068 58 60 1070 10754
subst 13024 13025 13003 13067 13069
mulS 6 1
law 13071
subst 13022 10752 13003 13070 13072
intro 13073
gen 13074
mp 13006 13020 13075
gen 13076
mp 63 13001 13077
intro 13078
* 51 193
= 13080 193
imp 56 13081
all 13082
* 51 0
= 13084 0
ind 56
mul0 51
law 13087
mp 13085 13086 13088
* 51 6
= 13090 1
+ 55 51
+ 221 51
= 13093 1
+ 55 0
s 13095
+ 221 0
s 13097
= 13098 1
subst 1635 55 1 1070 1637
= 13098 193
add0 55
law 13102
refl 13096
law 13104
subst 13101 13095 55 13103 13105
subst 13099 1603 193 13100 13106
addS 55 0
law 13108
subst 13094 13096 193 13107 13109
mulS 51 1
law 13111
subst 13091 13092 193 13110 13112
intro 13113
gen 13114
mp 13083 13089 13115
mp 57 13079 13116
intro 13117
= 6374 1
+ 12755 1
+ 12761 5
= 13121 1
= 13121 13
refl 13120
law 13124
subst 13123 12755 0 12766 13125
subst 13122 2 1 12735 13126
mulS 1 0
law 13128
subst 13119 13120 1 13127 13129
gen 13130
mp 54 13118 13131
intro 13132
* 0 193
= 13134 0
imp 49 13135
all 13136
* 0 0
= 13138 0
ind 49
mul0 0
law 13141
mp 13139 13140 13142
* 0 6
= 13144 1
+ 48 0
+ 12972 0
= 13147 1
add0 48
law 13149
subst 13148 48 0 1070 13150
mulS 0 1
law 13152
subst 13145 13146 0 13151 13153
intro 13154
gen 13155
mp 13137 13143 13156
mp 50 13133 13157
intro 13158
= 113 25
imp 13160 5135
= 128 8
= 127 5
imp 13162 13163
all 13164
spec 40 17 1070
spec 13165 5 13166
spec 13161 1 13167
= 135 1
= 12020 1
spec 14 5 1614
subst 13170 13 8 13171 1070
subst 13169 42 8 13172 12056
mp 36 13168 13173
intro 13174
gen 13175
gen 13176
gen 13177
mp 47 13159 13178
intro 13179
+ 17 193
= 13181 11958
imp 13182 37
imp 38 13183
all 13184
= 1621 1619
imp 13186 104
ind 38
subst 12715 1619 1 1625 1070
subst 1737 1621 1 13189 11977
intro 13190
mp 13187 13188 13191
= 12015 9
inj 25 8
law 13194
+ 112 6
= 13196 1
subst 13197 11958 9 12954 1070
= 1 13196
addS 17 1
law 13200
refl 13181
law 13202
subst 13199 13181 12015 13201 13203
subst 12018 13181 9 13198 13204
mp 13193 13195 13205
mp 36 1070 13206
intro 13207
intro 13208
gen 13209
mp 13185 13192 13210
gen 13211
gen 13212
mp 41 13180 13213
intro 13214
+ 112 18
= 13216 1
+ 12830 5
= 13218 1
+ 6332 1
+ 17 112
+ 13221 1
= 13222 7076
spec 6280 17 6281
spec 13223 1 13224
= 13218 13
spec 4033 5 4034
refl 19
law 13228
subst 13226 18 6332 13227 13229
subst 13219 13220 31 13225 13230
= 1 13218
+ 12830 1
= 13233 7075
spec 7100 5 7101
spec 13234 1 13235
subst 13232 19 20 13236 13229
subst 13217 19 31 13231 13237
gen 13238
gen 13239
gen 13240
mp 35 13215 13241
intro 13242
+ 17 13
+ 135 17
= 1 13245
spec 7100 1 7101
spec 6279 5 13247
refl 26
law 13249
subst 13246 26 13244 13248 13250
= 13216 113
refl 20
law 13253
subst 13252 8 13 6589 13254
subst 13217 13244 26 13251 13255
subst 13219 20 26 13256 13236
gen 13257
gen 13258
gen 13259
mp 30 13243 13260
intro 13261
+ 18 193
+ 17 11958
= 13263 13264
imp 21 13265
all 13266
+ 8 0
+ 5 1619
= 13268 13269
ind 21
+ 18 0
= 13272 1
= 18 25
= 1 1621
refl 1619
law 13276
subst 13275 1619 1 1625 13277
refl 8
law 13279
subst 13274 1 1619 13278 13280
add0 8
law 13282
subst 13273 8 13269 13281 13283
mp 13270 13271 13284
+ 12830 6
= 13286 1
s 19
s 13218
= 13289 1
s 20
s 13216
= 13292 1
+ 17 9
+ 112 12905
= 13295 113
= 1 11972
subst 13297 11958 9 12954 11988
refl 13294
law 13299
subst 13296 9 11958 13298 13300
= 1 13295
addS 17 8
law 13303
subst 13302 13294 13291 13304 13300
subst 13293 13294 13264 13301 13305
= 13289 193
refl 13288
law 13308
subst 13307 19 20 1070 13309
subst 13290 13291 13264 13306 13310
addS 18 1
law 13312
subst 13287 13288 13264 13311 13313
intro 13314
gen 13315
mp 13267 13285 13316
gen 13317
gen 13318
mp 24 13262 13319
intro 13320
= 11958 8926
imp 14 13322
all 13323
= 1619 2
ind 14
+ 0 5
= 1 13327
refl 2
law 13329
subst 13328 2 1 12735 13330
subst 12713 1 2 13331 1625
mp 13325 13326 13332
= 12905 1
s 13
= 1 8929
spec 11 1 1070
spec 10 5 13337
subst 13336 8926 13335 13338 8980
= 12905 193
refl 9
law 13341
subst 13340 8 13 1070 13342
subst 13334 13335 8926 13339 13343
subst 11973 9 8926 13344 12954
intro 13345
gen 13346
mp 13324 13333 13347
gen 13348
mp 16 13321 13349
intro 13350
+ 6 193
s 11958
= 13352 13353
imp 10 13354
all 13355
+ 193 0
= 13357 1620
ind 10
+ 6 0
= 13360 1
subst 11912 1 1619 13278 11934
add0 193
law 13363
subst 13361 193 1620 13362 13364
mp 13358 13359 13365
+ 168 6
= 13367 1
s 7
s 8932
= 13370 1
s 9
s 12905
= 13373 193
refl 13372
law 13375
subst 13374 9 11958 13298 13376
= 13370 193
refl 13369
law 13379
subst 13378 7 9 1070 13380
subst 13371 13372 13353 13377 13381
addS 6 1
law 13383
subst 13368 13369 13353 13382 13384
intro 13385
gen 13386
mp 13356 13366 13387
gen 13388
mp 12 13351 13389
intro 13390
+ 0 193
= 13392 193
imp 3 13393
all 13394
+ 0 0
= 13396 0
ind 3
add0 0
law 13399
mp 13397 13398 13400
+ 0 6
= 13402 1
s 2
s 13327
= 13405 193
refl 13404
law 13407
subst 13406 2 1 1070 13408
addS 0 1
law 13410
subst 13403 13404 193 13409 13411
intro 13412
gen 13413
mp 13395 13401 13414
mp 4 13391 13415"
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
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False)))))))))) :=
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
