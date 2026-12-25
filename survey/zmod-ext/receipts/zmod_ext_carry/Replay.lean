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
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
+ 4 2
+ 0 10
= 17 18
imp 19 6
all 20
imp 21 6
v n1
+ 0 23
v n2
+ 10 25
= 24 26
imp 22 27
+ 18 2
= 29 4
imp 30 6
all 31
imp 32 6
z
= 23 34
imp 33 35
imp 36 6
imp 28 37
imp 38 6
= 0 34
= 2 26
imp 40 41
s 34
+ 43 2
= 44 4
imp 45 6
all 46
imp 47 6
s 23
+ 49 2
= 50 4
imp 51 6
all 52
imp 53 6
* 4 2
+ 55 23
= 56 18
imp 57 6
all 58
imp 59 6
imp 60 6
imp 54 61
imp 62 6
imp 48 63
imp 64 6
imp 42 65
imp 66 6
= 2 23
imp 67 68
imp 39 69
imp 22 70
imp 16 71
imp 9 72
all 73
all 74
all 75
all 76
all 77"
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
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
+ 126 1
= 150 18
imp 151 80
all 152
imp 153 80
imp 154 108
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 80
all 162
imp 163 80
imp 99 164
all 165
all 166
= 7 5
imp 168 80
all 169
imp 170 80
imp 171 80
all 172
= 160 5
imp 174 80
all 175
imp 176 80
imp 95 80
imp 177 178
all 179
all 180
= 1 0
imp 182 80
s 1
= 5 184
imp 185 80
all 186
imp 187 80
imp 183 188
all 189
imp 99 80
= 8 17
imp 192 80
all 193
imp 194 80
imp 191 195
all 196
all 197
imp 178 177
imp 99 199
all 200
all 201
imp 195 95
imp 99 203
all 204
all 205
+ 51 1
= 207 5
imp 208 80
all 209
imp 210 80
imp 211 188
all 212
= 7 17
imp 214 80
all 215
imp 216 80
imp 191 217
all 218
all 219
s 118
+ 221 1
v n5
s 223
= 222 224
imp 225 80
all 226
imp 227 80
* 221 5
+ 229 103
= 230 223
* 221 1
+ 232 17
= 233 223
imp 234 195
imp 231 235
imp 228 236
all 237
all 238
all 239
all 240
all 241
all 242
s 103
+ 244 1
= 245 223
imp 246 80
all 247
imp 248 80
* 118 103
+ 250 17
= 251 223
imp 252 80
imp 249 253
imp 254 80
= 7 223
imp 256 80
all 257
imp 258 80
* 118 5
+ 260 1
= 261 223
imp 262 80
imp 259 263
imp 264 80
= 103 5
= 17 1
imp 267 80
imp 266 268
imp 269 80
imp 265 270
imp 255 271
all 272
all 273
all 274
all 275
all 276
all 277
= 17 0
= 5 103
imp 279 280
= 207 103
imp 282 80
all 283
imp 284 80
= 160 103
imp 286 80
all 287
imp 288 80
* 103 1
+ 290 17
= 291 118
imp 292 80
all 293
imp 294 80
imp 295 80
imp 289 296
imp 297 80
imp 285 298
imp 299 80
imp 281 300
imp 301 80
= 1 103
imp 279 303
= 7 103
imp 305 80
all 306
imp 307 80
+ 290 5
= 309 118
imp 310 80
all 311
imp 312 80
imp 313 80
imp 308 314
imp 315 80
imp 285 316
imp 317 80
imp 304 318
imp 319 80
imp 320 95
imp 302 321
all 322
all 323
all 324
all 325
s 126
+ 327 1
= 328 18
imp 329 80
all 330
imp 331 80
= 245 17
imp 333 80
all 334
imp 335 80
imp 332 336
all 337
all 338
all 339
= 222 103
imp 341 80
all 342
imp 343 80
s 124
+ 345 1
= 346 126
imp 347 80
all 348
imp 349 80
imp 99 350
imp 344 351
all 352
all 353
all 354
all 355
= 118 0
+ 103 17
= 5 358
imp 357 359
= 207 223
imp 361 80
all 362
imp 363 80
= 160 223
imp 365 80
all 366
imp 367 80
* 223 1
+ 369 17
+ 118 103
= 370 371
imp 372 80
all 373
imp 374 80
imp 375 80
imp 368 376
imp 377 80
imp 364 378
imp 379 80
imp 360 380
imp 381 80
= 1 358
imp 357 383
+ 369 5
= 385 371
imp 386 80
all 387
imp 388 80
imp 389 80
imp 259 390
imp 391 80
imp 364 392
imp 393 80
imp 384 394
imp 395 80
= 223 0
= 5 371
imp 397 398
v n6
= 207 400
imp 401 80
all 402
imp 403 80
= 160 400
imp 405 80
all 406
imp 407 80
* 400 1
+ 409 17
+ 223 118
= 410 411
imp 412 80
all 413
imp 414 80
imp 415 80
imp 408 416
imp 417 80
imp 404 418
imp 419 80
imp 399 420
imp 421 80
= 1 371
imp 397 423
= 7 400
imp 425 80
all 426
imp 427 80
+ 409 5
= 429 411
imp 430 80
all 431
imp 432 80
imp 433 80
imp 428 434
imp 435 80
imp 404 436
imp 437 80
imp 424 438
imp 439 80
imp 440 95
imp 422 441
= 400 0
= 5 411
imp 443 444
v n7
= 207 446
imp 447 80
all 448
imp 449 80
= 160 446
imp 451 80
all 452
imp 453 80
* 446 1
+ 455 17
+ 400 223
= 456 457
imp 458 80
all 459
imp 460 80
imp 461 80
imp 454 462
imp 463 80
imp 450 464
imp 465 80
imp 445 466
imp 467 80
= 1 411
imp 443 469
= 7 446
imp 471 80
all 472
imp 473 80
+ 455 5
= 475 457
imp 476 80
all 477
imp 478 80
imp 479 80
imp 474 480
imp 481 80
imp 450 482
imp 483 80
imp 470 484
imp 485 80
imp 486 95
imp 468 487
all 488
= 5 457
imp 279 490
+ 446 400
= 291 492
imp 493 80
all 494
imp 495 80
imp 496 80
imp 289 497
imp 498 80
imp 285 499
imp 500 80
imp 491 501
imp 502 80
= 1 457
imp 279 504
= 309 492
imp 506 80
all 507
imp 508 80
imp 509 80
imp 308 510
imp 511 80
imp 285 512
imp 513 80
imp 505 514
imp 515 80
imp 516 95
imp 503 517
all 518
all 519
hyp
spec 325 358 521
spec 520 118 522
spec 489 1 523
spec 442 5 524
mp 396 525 521
+ 0 5
+ 0 17
= 528 1
+ 118 5
+ 223 1
= 531 371
imp 532 80
all 533
imp 534 80
= 530 358
imp 535 536
+ 371 1
= 538 223
imp 539 80
all 540
imp 541 80
= 5 0
imp 542 543
imp 544 80
imp 537 545
mp 537 521 521
intro 547
intro 548
mp 546 521 549
intro 550
dne 551
mp 535 552 521
= 528 42
= 1 223
refl 118
law 556
subst 555 118 0 521 557
refl 527
law 559
subst 554 0 118 558 560
subst 529 530 358 553 561
= 1 528
spec 3 5 521
subst 563 527 5 564 560
subst 267 527 358 562 565
intro 566
mp 360 521 567
+ 17 223
s 569
+ 570 1
+ 223 223
= 571 572
imp 573 80
all 574
imp 575 80
+ 400 5
= 328 577
imp 578 80
all 579
imp 580 80
= 245 400
imp 582 80
all 583
imp 584 80
imp 581 585
s 530
+ 587 1
= 588 18
imp 589 80
all 590
imp 591 80
= 222 17
imp 593 80
all 594
imp 595 80
imp 592 596
all 597
spec 339 5 521
spec 598 118 599
spec 586 118 600
+ 400 400
= 7 602
imp 603 80
all 604
imp 605 80
+ 5 118
= 371 1
+ 1 223
= 531 609
spec 15 118 521
spec 610 5 611
+ 223 17
= 1 613
refl 530
law 615
subst 614 530 358 553 616
subst 608 530 607 612 617
= 104 223
imp 619 80
all 620
imp 621 80
= 222 223
imp 623 80
all 624
imp 625 80
+ 224 1
= 627 400
imp 628 80
all 629
imp 630 80
= 119 5
imp 632 80
all 633
imp 634 80
s 411
+ 636 1
= 637 577
imp 638 80
all 639
imp 640 80
imp 635 641
imp 631 642
s 400
+ 644 1
= 645 446
imp 646 80
all 647
imp 648 80
+ 400 17
s 650
+ 651 1
+ 446 5
= 652 653
imp 654 80
all 655
imp 656 80
imp 99 657
imp 649 658
all 659
s 446
+ 661 1
= 662 103
imp 663 80
all 664
imp 665 80
+ 446 17
s 667
+ 668 1
= 669 126
imp 670 80
all 671
imp 672 80
imp 99 673
imp 666 674
all 675
all 676
spec 355 103 521
spec 677 118 678
spec 660 17 679
spec 643 118 680
mp 626 681 521
= 104 244
imp 683 80
all 684
imp 685 80
= 119 221
imp 687 80
all 688
imp 689 80
= 222 5
imp 691 80
all 692
imp 693 80
imp 694 635
imp 690 695
= 531 17
imp 697 80
all 698
imp 699 80
= 531 5
imp 701 80
all 702
imp 703 80
imp 99 704
imp 700 705
all 706
spec 116 17 521
spec 707 159 708
spec 696 118 709
spec 93 17 521
mp 686 710 711
mp 249 712 521
mp 622 682 713
subst 606 358 607 618 714
mp 576 601 715
mp 368 521 716
* 118 51
+ 718 5
= 719 358
spec 373 51 521
* 223 51
+ 722 17
= 723 1
subst 614 530 607 612 616
= 723 42
spec 53 118 521
refl 719
law 728
subst 726 718 118 727 729
subst 724 530 607 612 730
subst 724 607 530 725 731
subst 724 530 358 553 732
mp 720 721 733
intro 734
mp 375 717 735
intro 736
intro 737
mp 379 568 738
intro 739
mp 382 526 740
intro 741
intro 742
intro 743
intro 744
intro 745
gen 746
gen 747
gen 748
gen 749
gen 750
intro 751
+ 221 17
+ 753 1
= 754 126
imp 755 80
all 756
imp 757 80
= 346 753
imp 759 80
all 760
imp 761 80
+ 223 103
s 763
+ 764 1
+ 224 103
= 765 766
imp 767 80
all 768
imp 769 80
+ 766 1
= 771 5
imp 772 80
all 773
imp 774 80
= 765 5
imp 776 80
all 777
imp 778 80
imp 775 779
imp 770 780
+ 400 118
s 782
+ 783 1
= 784 17
imp 785 80
all 786
imp 787 80
= 784 5
imp 789 80
all 790
imp 791 80
imp 99 792
imp 788 793
all 794
+ 244 5
spec 116 327 521
spec 795 796 797
spec 781 25 798
= 327 796
= 345 1
imp 801 779
spec 101 327 521
spec 802 796 803
= 1 753
s 119
= 222 806
spec 11 103 521
spec 807 5 808
refl 796
law 810
subst 805 796 327 809 811
mp 800 804 812
mp 762 799 813
= 627 118
imp 815 80
all 816
imp 817 80
= 771 530
imp 819 80
all 820
imp 821 80
imp 112 822
imp 818 823
= 645 223
imp 825 80
all 826
imp 827 80
+ 644 17
+ 829 1
+ 223 5
= 830 831
imp 832 80
all 833
imp 834 80
imp 99 835
imp 828 836
all 837
+ 661 17
+ 839 1
= 840 126
imp 841 80
all 842
imp 843 80
imp 99 844
imp 666 845
all 846
all 847
spec 135 244 521
spec 848 17 849
spec 838 5 850
spec 824 1 851
mp 344 852 521
mp 99 853 521
mp 758 814 854
intro 855
intro 856
gen 857
gen 858
gen 859
gen 860
mp 356 752 861
intro 862
+ 796 1
= 864 18
imp 865 80
all 866
imp 867 80
+ 221 5
+ 869 1
= 870 126
imp 871 80
all 872
imp 873 80
imp 874 344
+ 224 5
+ 876 1
= 877 18
imp 878 80
all 879
imp 880 80
= 627 17
imp 882 80
all 883
imp 884 80
imp 881 885
all 886
spec 157 159 521
spec 887 5 888
spec 875 1 889
= 864 327
imp 891 80
all 892
imp 893 80
= 754 345
imp 895 80
all 896
imp 897 80
= 346 5
imp 899 80
all 900
imp 901 80
= 754 5
imp 903 80
all 904
imp 905 80
imp 902 906
imp 898 907
= 771 17
imp 909 80
all 910
imp 911 80
imp 99 775
imp 912 913
all 914
s 25
spec 116 160 521
spec 915 916 917
spec 908 8 918
= 160 916
= 796 1
imp 921 906
spec 101 160 521
spec 922 916 923
s 104
= 245 925
spec 11 17 521
spec 926 1 927
mp 920 924 928
mp 894 919 929
mp 332 930 521
mp 868 890 931
intro 932
gen 933
gen 934
gen 935
mp 340 863 936
intro 937
imp 279 80
= 245 118
imp 940 80
all 941
imp 942 80
imp 943 293
imp 944 80
= 160 118
imp 946 80
all 947
imp 948 80
* 118 1
+ 950 17
= 951 223
imp 952 80
all 953
imp 954 80
imp 955 80
imp 949 956
imp 957 80
= 103 17
imp 249 953
imp 960 80
imp 959 80
imp 95 962
+ 260 103
= 964 223
imp 965 80
imp 626 966
imp 967 80
* 223 17
+ 969 118
= 970 400
imp 971 80
imp 631 972
imp 973 80
* 223 5
+ 975 1
= 976 400
imp 977 80
imp 428 978
imp 979 80
= 118 1
imp 981 80
imp 37 982
imp 983 80
imp 980 984
imp 974 985
* 400 103
+ 987 223
= 988 446
imp 989 80
imp 649 990
imp 991 80
* 400 5
+ 993 1
= 994 446
imp 995 80
imp 474 996
imp 997 80
= 223 1
imp 999 80
imp 266 1000
imp 1001 80
imp 998 1002
imp 992 1003
all 1004
v n8
= 245 1006
imp 1007 80
all 1008
imp 1009 80
* 446 118
+ 1011 17
= 1012 1006
imp 1013 80
imp 1010 1014
imp 1015 80
= 7 1006
imp 1017 80
all 1018
imp 1019 80
* 446 5
+ 1021 1
= 1022 1006
imp 1023 80
imp 1020 1024
imp 1025 80
= 118 5
imp 1027 268
imp 1028 80
imp 1026 1029
imp 1016 1030
all 1031
all 1032
v n9
= 245 1034
imp 1035 80
all 1036
imp 1037 80
* 1006 103
+ 1039 17
= 1040 1034
imp 1041 80
imp 1038 1042
imp 1043 80
= 7 1034
imp 1045 80
all 1046
imp 1047 80
* 1006 5
+ 1049 1
= 1050 1034
imp 1051 80
imp 1048 1052
imp 1053 80
imp 1054 270
imp 1044 1055
all 1056
all 1057
all 1058
v n10
= 251 1060
imp 1061 80
imp 249 1062
imp 1063 80
= 261 1060
imp 1065 80
imp 259 1066
imp 1067 80
imp 1068 270
imp 1064 1069
all 1070
all 1071
all 1072
all 1073
spec 277 223 521
spec 1074 118 1075
spec 1059 5 1076
spec 1033 103 1077
spec 1005 1 1078
spec 986 17 1079
mp 968 1080 521
mp 961 1081 521
mp 959 521 521
intro 1083
intro 1084
mp 963 1082 1085
intro 1086
dne 1087
intro 1088
mp 249 521 521
mp 952 1090 521
intro 1091
mp 961 1089 1092
mp 959 521 1093
intro 1094
gen 1095
mp 954 521 1096
intro 1097
dne 1098
intro 1099
mp 955 521 521
intro 1101
intro 1102
mp 957 521 1103
intro 1104
dne 1105
mp 955 1100 1106
intro 1107
mp 949 521 521
intro 1109
intro 1110
mp 957 521 1111
intro 1112
dne 1113
mp 949 1108 1114
intro 1115
= 207 118
imp 1117 80
all 1118
imp 1119 80
= 103 0
= 5 118
imp 1121 1122
imp 1120 958
imp 1124 80
imp 1123 1125
mp 1124 521 521
intro 1127
intro 1128
mp 1126 521 1129
intro 1130
dne 1131
= 0 103
imp 1133 80
= 2 118
imp 1135 80
all 1136
imp 1137 80
= 0 1
imp 1139 80
imp 1140 211
imp 88 1141
spec 201 0 521
spec 1142 103 1143
spec 88 103 521
mp 1138 1144 1145
refl 0
law 1147
subst 182 0 103 521 1148
mp 1121 521 1149
intro 1150
mp 1134 1146 1151
mp 1120 1132 1152
mp 958 1116 1153
intro 1154
mp 943 521 521
mp 292 1156 521
intro 1157
mp 945 1155 1158
mp 37 521 1159
intro 1160
gen 1161
mp 294 521 1162
intro 1163
dne 1164
intro 1165
mp 295 521 521
intro 1167
intro 1168
mp 297 521 1169
intro 1170
dne 1171
mp 295 1166 1172
intro 1173
mp 289 521 521
intro 1175
intro 1176
mp 297 521 1177
intro 1178
dne 1179
mp 289 1174 1180
intro 1181
mp 299 521 521
intro 1183
intro 1184
mp 301 521 1185
intro 1186
dne 1187
= 0 17
imp 1189 80
= 2 103
imp 1191 80
all 1192
imp 1193 80
spec 1142 17 1143
spec 88 17 521
mp 1194 1195 1196
subst 182 0 17 521 1148
mp 279 521 1198
intro 1199
mp 1190 1197 1200
mp 285 1188 1201
mp 298 1182 1202
mp 95 521 1203
intro 1204
= 1 5
mp 304 521 521
intro 1207
intro 1208
mp 319 521 1209
intro 1210
dne 1211
mp 279 1212 521
refl 1
law 1214
subst 1206 1 103 1213 1215
mp 281 521 521
intro 1217
intro 1218
mp 301 521 1219
intro 1220
dne 1221
mp 279 1222 521
subst 267 103 1 1216 1223
mp 95 521 1224
intro 1225
mp 939 1205 1226
intro 1227
dne 1228
intro 1229
intro 1230
gen 1231
gen 1232
gen 1233
gen 1234
mp 326 938 1235
intro 1236
= 223 184
imp 1238 80
all 1239
spec 212 118 521
= 207 244
imp 1242 80
all 1243
imp 1244 80
= 207 221
imp 1246 80
all 1247
imp 1248 80
imp 694 211
imp 1249 1250
= 207 17
imp 1252 80
all 1253
imp 1254 80
imp 99 211
imp 1255 1256
all 1257
spec 116 51 521
spec 1258 159 1259
spec 1251 118 1260
= 207 6
imp 1262 80
all 1263
imp 1264 80
imp 88 1265
spec 166 0 521
spec 1266 17 1267
mp 1194 1268 1196
mp 1245 1261 1269
intro 1090
intro 1271
mp 254 521 1272
intro 1273
dne 1274
mp 249 1270 1275
mp 364 1241 1276
= 118 17
imp 266 80
imp 1278 1279
imp 1280 80
= 222 6
imp 1282 80
all 1283
imp 1284 80
* 184 118
+ 1286 103
= 1287 400
imp 1288 80
imp 1285 1289
imp 1290 80
* 184 17
+ 1292 5
= 1293 400
imp 1294 80
imp 164 1295
imp 1296 80
= 531 103
imp 1298 80
all 1299
imp 1300 80
+ 400 1
= 1302 5
imp 1303 80
all 1304
imp 1305 80
= 8 400
imp 1307 80
all 1308
imp 1309 80
imp 1310 999
imp 1306 1311
spec 205 118 521
spec 1312 17 1313
= 245 159
imp 1315 80
all 1316
imp 1317 80
* 6 103
+ 1319 17
= 1320 446
+ 55 118
= 1322 446
= 8 118
imp 1324 80
all 1325
imp 1326 80
imp 1323 1327
imp 1321 1328
imp 1318 1329
= 222 244
imp 1331 80
all 1332
imp 1333 80
* 159 5
+ 1335 103
= 1336 1006
* 159 1
+ 1338 223
= 1339 1006
imp 1340 195
imp 1337 1341
imp 1334 1342
all 1343
= 627 221
imp 1345 80
all 1346
imp 1347 80
* 244 5
+ 1349 118
= 1350 1034
* 244 1
+ 1352 17
= 1353 1034
imp 1354 195
imp 1351 1355
imp 1348 1356
all 1357
all 1358
= 230 1060
= 233 1060
imp 1361 195
imp 1360 1362
imp 228 1363
all 1364
all 1365
all 1366
v n11
= 230 1368
= 233 1368
imp 1370 195
imp 1369 1371
imp 228 1372
all 1373
all 1374
all 1375
all 1376
spec 242 400 521
spec 1377 1 1378
spec 1367 5 1379
spec 1359 103 1380
spec 1344 17 1381
spec 1330 118 1382
mp 164 1383 521
mp 1294 1384 521
mp 1288 1385 521
mp 1301 1314 1386
= 627 159
imp 1388 80
all 1389
imp 1390 80
* 6 223
+ 1392 118
= 1393 446
+ 55 17
= 1395 446
imp 1396 1310
imp 1394 1397
imp 1391 1398
= 645 244
imp 1400 80
all 1401
imp 1402 80
+ 1335 223
= 1404 1006
+ 1338 103
= 1406 1006
imp 1407 195
imp 1405 1408
imp 1403 1409
all 1410
= 662 221
imp 1412 80
all 1413
imp 1414 80
+ 1349 400
= 1416 1034
imp 1417 1355
imp 1415 1418
all 1419
all 1420
spec 1367 103 1379
spec 1421 5 1422
spec 1411 118 1423
spec 1399 17 1424
mp 1285 1425 521
mp 1288 1426 521
mp 1294 1427 521
mp 622 1387 1428
mp 1278 521 1429
+ 1286 5
= 1287 1431
+ 1 118
= 1433 42
imp 1434 1278
= 609 13
= 223 5
imp 1436 1437
all 1438
spec 46 103 521
spec 1439 5 1440
spec 1435 1286 1441
= 1393 1
= 446 1
= 1320 1395
subst 555 118 17 1429 557
refl 1293
law 1447
subst 1445 17 118 1446 1448
= 1 1320
subst 1450 1293 400 521 1448
subst 1444 1293 1431 1449 1451
subst 1443 400 1431 1452 521
mp 1432 1442 1453
mp 266 1430 1454
intro 1455
intro 1456
mp 1294 521 521
intro 1458
intro 1459
mp 1296 521 1460
intro 1461
dne 1462
mp 1294 1457 1463
intro 1464
mp 164 521 521
intro 1466
intro 1467
mp 1296 521 1468
intro 1469
dne 1470
mp 164 1465 1471
intro 1472
= 245 5
imp 1474 80
all 1475
imp 1476 80
* 1 103
+ 1478 17
= 1479 446
imp 1480 80
imp 1477 1481
imp 1482 80
subst 1483 223 184 521 521
mp 1297 1473 1484
intro 1485
mp 1288 521 521
intro 1487
intro 1488
mp 1290 521 1489
intro 1490
dne 1491
mp 1288 1486 1492
intro 1493
mp 1285 521 521
intro 1495
intro 1496
mp 1290 521 1497
intro 1498
dne 1499
mp 1285 1494 1500
intro 1501
= 627 5
imp 1503 80
all 1504
imp 1505 80
* 1 223
+ 1507 118
= 1508 446
imp 1509 80
imp 1506 1510
imp 1511 80
subst 1512 223 184 521 521
mp 1291 1502 1513
mp 1281 521 1514
intro 1515
gen 1516
mp 1240 1277 1517
intro 1518
dne 1519
intro 1520
intro 1521
gen 1522
gen 1523
gen 1524
gen 1525
gen 1526
gen 1527
mp 278 1237 1528
intro 1529
* 224 17
+ 1531 118
s 1532
+ 1533 1
= 1534 1532
imp 1535 80
all 1536
imp 1537 80
spec 172 230 521
* 224 5
+ 1540 103
+ 1541 1
= 1542 1532
imp 1543 80
all 1544
imp 1545 80
= 1534 1541
imp 1547 80
all 1548
imp 1549 80
* 644 103
+ 1551 223
s 1552
+ 1553 1
* 644 17
+ 1555 118
= 1554 1556
imp 1557 80
all 1558
imp 1559 80
+ 1556 1
= 1561 5
imp 1562 80
all 1563
imp 1564 80
= 1554 5
imp 1566 80
all 1567
imp 1568 80
imp 1565 1569
imp 1560 1570
* 661 118
+ 1572 400
s 1573
+ 1574 1
= 1575 17
imp 1576 80
all 1577
imp 1578 80
= 1575 5
imp 1580 80
all 1581
imp 1582 80
imp 99 1583
imp 1579 1584
all 1585
s 230
spec 116 1587 521
spec 1586 233 1588
spec 1571 230 1589
+ 1531 224
+ 1591 1
= 1592 1541
imp 1593 80
all 1594
imp 1595 80
= 1534 1591
imp 1597 80
all 1598
imp 1599 80
+ 1551 644
= 1554 1601
imp 1602 80
all 1603
imp 1604 80
+ 1601 1
= 1606 5
imp 1607 80
all 1608
imp 1609 80
imp 1610 1569
imp 1605 1611
+ 229 221
spec 1586 1613 1588
spec 1612 233 1614
+ 1531 221
+ 1616 1
= 1617 1591
imp 1618 80
all 1619
imp 1620 80
= 1534 1616
imp 1622 80
all 1623
imp 1624 80
+ 1551 224
= 1554 1626
imp 1627 80
all 1628
imp 1629 80
+ 1626 1
= 1631 5
imp 1632 80
all 1633
imp 1634 80
imp 1635 1569
imp 1630 1636
+ 229 244
spec 1586 1638 1588
spec 1637 1613 1639
= 1587 1638
= 1533 1
imp 1642 1569
spec 101 1587 521
spec 1643 1638 1644
= 1 1616
addS 229 103
law 1647
refl 1638
law 1649
subst 1646 1638 1587 1648 1650
mp 1641 1645 1651
mp 1625 1640 1652
+ 1531 1
= 1654 1531
imp 1655 80
all 1656
imp 1657 80
+ 1551 1
= 1659 1551
imp 1660 80
all 1661
imp 1662 80
+ 1551 5
= 1631 1664
imp 1665 80
all 1666
imp 1667 80
imp 1506 1668
imp 1663 1669
+ 1572 1
= 1671 1572
imp 1672 80
all 1673
imp 1674 80
+ 1572 17
+ 1676 1
+ 1572 5
= 1677 1678
imp 1679 80
all 1680
imp 1681 80
imp 99 1682
imp 1675 1683
all 1684
s 1006
* 1686 223
+ 1687 1
= 1688 103
imp 1689 80
all 1690
imp 1691 80
+ 1687 17
+ 1693 1
= 1694 126
imp 1695 80
all 1696
imp 1697 80
imp 99 1698
imp 1692 1699
all 1700
all 1701
spec 135 229 521
spec 1702 229 1703
spec 1685 244 1704
spec 1670 221 1705
spec 83 229 521
mp 1658 1706 1707
mp 228 1708 521
mp 1621 1653 1709
mp 1600 1615 1710
+ 1540 1
= 1712 1541
imp 1713 80
all 1714
imp 1715 80
= 1592 1540
imp 1717 80
all 1718
imp 1719 80
= 1606 1555
imp 1721 80
all 1722
imp 1723 80
+ 1555 1
= 1725 5
imp 1726 80
all 1727
imp 1728 80
imp 1729 1610
imp 1724 1730
+ 1572 661
+ 1732 1
= 1733 17
imp 1734 80
all 1735
imp 1736 80
= 1733 5
imp 1738 80
all 1739
imp 1740 80
imp 99 1741
imp 1737 1742
all 1743
spec 116 1613 521
spec 1744 232 1745
spec 1731 233 1746
* 224 159
+ 1748 1
= 1749 1540
imp 1750 80
all 1751
imp 1752 80
= 1592 1748
imp 1754 80
all 1755
imp 1756 80
* 644 244
= 1606 1758
imp 1759 80
all 1760
imp 1761 80
+ 1758 1
= 1763 5
imp 1764 80
all 1765
imp 1766 80
imp 1767 1610
imp 1762 1768
* 221 6
spec 1744 1770 1745
spec 1769 232 1771
= 1613 1770
= 1591 1
imp 1774 1610
spec 101 1613 521
spec 1775 1770 1776
= 1 1748
mulS 221 5
law 1779
refl 1770
law 1781
subst 1778 1770 1613 1780 1782
mp 1773 1777 1783
mp 1757 1772 1784
= 627 224
imp 1786 80
all 1787
imp 1788 80
= 645 644
imp 1790 80
all 1791
imp 1792 80
* 644 5
= 1763 1794
imp 1795 80
all 1796
imp 1797 80
imp 1477 1798
imp 1793 1799
= 662 661
imp 1801 80
all 1802
imp 1803 80
* 661 17
+ 1805 1
* 661 5
= 1806 1807
imp 1808 80
all 1809
imp 1810 80
imp 99 1811
imp 1804 1812
all 1813
+ 1686 1
= 1815 103
imp 1816 80
all 1817
imp 1818 80
* 1686 17
+ 1820 1
= 1821 139
imp 1822 80
all 1823
imp 1824 80
imp 99 1825
imp 1819 1826
all 1827
all 1828
spec 148 221 521
spec 1829 221 1830
spec 1814 6 1831
spec 1800 1 1832
spec 83 221 521
mp 1789 1833 1834
mp 177 1835 521
mp 1753 1785 1836
mp 1720 1747 1837
= 233 233
spec 1714 17 521
refl 233
law 1841
mp 1839 1840 1842
intro 1843
mp 1716 1838 1844
mp 1596 1711 1845
mp 1550 1590 1846
= 233 230
= 1541 1
imp 1849 1565
spec 101 233 521
spec 1850 230 1851
= 1 1532
refl 230
law 1854
subst 1853 230 223 521 1855
subst 1849 223 230 1856 521
mp 1848 1852 1857
mp 1546 1847 1858
mp 1538 1539 1859
intro 1860
imp 195 80
spec 219 1 521
spec 218 5 1863
mp 1862 1864 521
mp 177 1861 1865
intro 1866
dne 1867
intro 1868
intro 1869
intro 1870
gen 1871
gen 1872
gen 1873
gen 1874
gen 1875
gen 1876
mp 243 1530 1877
intro 1878
imp 1206 80
spec 201 1 521
spec 200 5 1881
imp 112 80
= 8 103
imp 1884 80
all 1885
imp 1886 80
imp 1883 1887
spec 197 5 521
spec 1888 1 1889
mp 191 1890 521
mp 195 1882 1891
imp 267 112
spec 101 5 521
spec 1893 1 1894
subst 1206 1 5 521 1215
mp 95 1895 1896
mp 99 521 1897
intro 1898
mp 1880 1892 1899
intro 1900
gen 1901
gen 1902
mp 220 1879 1903
intro 1904
spec 189 1 521
imp 211 1140
spec 180 0 521
spec 1907 1 1908
mp 211 1909 521
subst 1206 1 0 521 1215
mp 1139 1910 1911
intro 1912
mp 183 1906 1913
intro 1914
gen 1915
mp 213 1905 1916
intro 1917
= 160 17
imp 1919 80
all 1920
imp 1921 80
spec 172 5 521
imp 99 1477
imp 336 1924
imp 99 694
imp 596 1926
all 1927
spec 116 6 521
spec 1928 1 1929
spec 1925 5 1930
imp 268 1477
imp 112 1932
spec 201 5 521
spec 1933 1 1934
mp 99 1935 521
mp 178 1936 521
mp 177 1931 1937
mp 195 1938 521
mp 1922 1923 1939
intro 1940
dne 1941
intro 1942
intro 1943
gen 1944
gen 1945
mp 206 1918 1946
intro 1947
mp 183 1906 521
spec 342 1 521
= 869 1
= 1 124
refl 126
law 1953
subst 1952 126 17 521 1954
refl 17
law 1956
subst 303 17 126 1955 1957
= 869 119
= 1 17
refl 5
law 1961
subst 1960 5 184 521 1962
+ 1 103
+ 51 1964
+ 103 184
+ 118 6
= 1 1967
= 1967 1
+ 103 207
+ 51 5
+ 118 1971
= 1972 1
+ 51 104
+ 51 530
= 1975 207
= 119 1433
spec 15 103 521
spec 1977 1 1978
refl 1974
law 1980
subst 1976 104 1964 1979 1981
+ 118 207
+ 51 119
= 1983 1984
+ 223 8
+ 5 531
= 1986 1987
all 1988
spec 34 103 521
spec 1989 51 1990
spec 1985 1 1991
subst 1973 1974 1965 1982 1992
= 1967 119
= 6 1
+ 1 51
spec 15 1 521
spec 14 51 1997
+ 5 51
= 1 1999
= 1999 1
+ 1 0
s 2002
+ 5 0
s 2004
= 2005 184
add0 1
law 2007
refl 2003
law 2009
subst 2006 2002 1 2008 2010
addS 1 0
law 2012
subst 2001 2003 184 2011 2013
refl 1996
law 2015
subst 2000 1996 184 2014 2016
subst 1995 1996 207 1998 2017
refl 1966
law 2019
subst 1994 184 207 2018 2020
subst 1969 1970 1965 1993 2021
subst 1968 1966 1965 2022 2020
+ 51 103
+ 2024 1
+ 51 118
+ 2026 5
= 2027 1
+ 2026 1
= 2029 1984
+ 1971 1
+ 51 8
= 2031 2032
all 2033
spec 23 51 521
spec 2034 103 2035
spec 2030 1 2036
subst 2028 1974 1965 1982 2037
= 869 13
= 221 1
+ 103 51
spec 1977 51 1978
+ 118 51
= 1 2043
= 2043 1
+ 103 0
s 2046
+ 118 0
s 2048
= 2049 184
add0 103
law 2051
refl 2047
law 2053
subst 2050 2046 103 2052 2054
addS 103 0
law 2056
subst 2045 2047 244 2055 2057
refl 2041
law 2059
subst 2044 2041 244 2058 2060
subst 2040 2041 2024 2042 2061
refl 245
law 2063
subst 2039 244 2024 2062 2064
subst 1951 2025 1965 2038 2065
subst 1951 1965 1966 2023 2066
subst 1959 184 5 1963 2067
subst 1951 126 17 1958 2068
mp 333 1950 2069
intro 2070
mp 344 521 2071
intro 2072
gen 2073
mp 187 1949 2074
intro 2075
dne 2076
mp 336 521 2077
intro 2078
= 103 1
= 103 104
= 1 2046
+ 17 0
add0 17
law 2084
refl 2083
law 2086
subst 2082 2083 17 2085 2087
subst 2081 0 1 1911 2088
subst 2080 25 5 521 2089
mp 37 521 2090
intro 2091
dne 2092
mp 336 521 2093
intro 2094
mp 183 2079 2095
intro 2096
dne 2097
mp 336 521 2098
intro 2099
gen 2100
mp 98 521 2101
intro 2102
dne 2103
intro 2104
intro 2105
gen 2106
gen 2107
mp 202 1948 2108
intro 2109
imp 177 80
= 8 159
imp 2112 80
all 2113
imp 2114 80
imp 2111 2115
all 2116
imp 197 2117
all 2118
imp 88 80
= 8 0
imp 2121 80
all 2122
imp 2123 80
imp 2120 2124
all 2125
ind 197
spec 88 1 521
mp 88 521 2128
intro 2129
dne 2130
intro 2131
gen 2132
mp 2126 2127 2133
= 25 244
imp 2135 80
all 2136
imp 2137 80
= 8 221
imp 2139 80
all 2140
imp 2141 80
spec 166 1 521
spec 165 17 2143
imp 635 80
imp 2145 1327
spec 2146 1 521
imp 635 1285
spec 166 17 521
spec 2148 1 2149
mp 112 2150 521
subst 694 184 5 1963 2151
mp 336 521 2152
intro 2153
mp 1883 2147 2154
mp 1887 2144 2155
subst 2142 184 5 1963 2156
mp 2138 521 2157
intro 2158
gen 2159
mp 187 1949 2160
intro 2161
dne 2162
mp 2115 521 2163
intro 2164
= 8 244
imp 2166 80
all 2167
imp 2168 80
spec 88 6 521
subst 2169 0 1 1911 2170
mp 2115 521 2171
intro 2172
mp 183 2165 2173
intro 2174
dne 2175
intro 2176
gen 2177
intro 2178
gen 2179
mp 2119 2134 2180
mp 198 2110 2181
intro 2182
= 184 0
imp 2184 80
= 6 184
imp 2186 80
all 2187
imp 2188 80
imp 2185 2189
imp 189 2190
all 2191
= 0 0
imp 2193 80
= 0 184
imp 2195 80
all 2196
imp 2197 80
imp 2194 2198
ind 189
mp 2193 521 1148
intro 2201
dne 2202
intro 2203
mp 2199 2200 2204
= 184 184
spec 2187 1 521
refl 184
law 2208
mp 2206 2207 2209
intro 2210
intro 2211
intro 2212
gen 2213
mp 2192 2205 2214
mp 190 2183 2215
intro 2216
mp 177 1931 521
spec 101 1 521
spec 100 5 2219
subst 1960 5 1 521 1962
mp 1206 2220 2221
mp 195 2218 2222
mp 1922 1923 2223
intro 2224
intro 2225
gen 2226
gen 2227
mp 181 2217 2228
intro 2229
nz 1
law 2231
+ 5 184
= 2233 2004
+ 1 6
= 2235 2002
= 6 0
imp 2236 2237
+ 1 159
= 2239 13
= 159 5
imp 2240 2241
all 2242
spec 46 184 521
spec 2243 0 2244
spec 2238 5 2245
+ 17 6
= 2247 1
+ 159 5
= 2249 1
= 1 2083
add0 5
law 2252
refl 2004
law 2254
subst 2251 2004 5 2253 2255
subst 2250 5 2004 2256 521
+ 51 13
= 1 2249
+ 51 17
+ 2260 5
= 2261 1
+ 51 18
= 2263 207
= 25 42
spec 15 5 521
spec 2265 1 2266
refl 2032
law 2268
subst 2264 8 13 2267 2269
+ 2260 1
+ 51 25
= 2271 2272
spec 2034 5 2035
spec 2273 1 2274
subst 2262 2032 2258 2270 2275
= 2249 13
= 159 1
spec 2265 51 2266
+ 17 51
= 1 2280
= 2280 1
s 2083
= 2283 184
refl 2005
law 2285
subst 2284 2004 5 2253 2286
addS 5 0
law 2288
subst 2282 2005 6 2287 2289
refl 1999
law 2291
subst 2281 1999 6 2290 2292
subst 2278 1999 1971 2279 2293
refl 7
law 2295
subst 2277 6 1971 2294 2296
subst 2250 2031 2258 2276 2297
subst 2259 7 2258 2298 2296
+ 5 207
+ 17 1971
= 2301 1
+ 17 207
= 2303 2272
+ 103 8
+ 5 104
= 2305 2306
all 2307
spec 34 5 521
spec 2308 51 2309
spec 2304 1 2310
subst 2302 2032 2258 2270 2311
= 2247 25
refl 2233
law 2314
subst 2313 184 207 2018 2315
subst 2248 2300 2258 2312 2316
subst 2248 2258 7 2299 2317
subst 2248 7 2004 2257 2318
mp 2234 2246 2319
mp 2184 2232 2320
mp 80 521 2321
intro 2322
gen 2323
mp 170 521 2324
intro 2325
dne 2326
intro 2327
gen 2328
mp 173 2230 2329
intro 2330
spec 1316 1 521
= 796 184
= 1 126
refl 25
law 2335
subst 2334 25 5 521 2336
subst 1960 5 25 2337 1962
+ 51 42
= 1 327
= 327 1
+ 42 51
+ 5 103
+ 2343 51
= 2344 1
+ 1 2260
= 2300 2032
spec 34 1 521
spec 33 51 2348
spec 2347 17 2349
+ 1 2280
+ 5 2041
= 2352 8
= 104 1964
spec 15 17 521
spec 2354 51 2355
refl 2351
law 2357
subst 2353 2280 2260 2356 2358
+ 2343 1
= 2360 2306
spec 23 1 521
spec 22 17 2362
spec 2361 51 2363
subst 2345 2351 2346 2359 2364
subst 2345 2346 2339 2350 2365
s 42
= 1 2344
+ 42 0
s 2369
+ 2343 0
s 2371
= 2372 184
add0 42
law 2374
refl 2370
law 2376
subst 2373 2369 42 2375 2377
addS 42 0
law 2379
subst 2345 2370 2367 2378 2380
refl 2342
law 2382
subst 2368 2342 2367 2381 2383
= 327 184
spec 2354 1 2355
refl 916
law 2387
subst 2385 25 42 2386 2388
subst 2341 2367 2342 2384 2389
subst 2341 2342 2339 2366 2390
subst 2340 916 2339 2391 2388
+ 2024 5
= 2393 1
+ 51 126
= 2395 207
refl 2272
law 2397
subst 2396 25 42 2386 2398
= 2025 1974
spec 2034 17 2035
spec 2400 1 2401
subst 2394 2272 2339 2399 2402
= 796 13
= 244 1
= 1 2041
= 2041 1
= 2047 184
refl 2283
law 2409
subst 2408 2083 17 2085 2410
addS 17 0
law 2412
subst 2407 2283 159 2411 2413
refl 2280
law 2415
subst 2406 2280 159 2414 2416
subst 2405 2280 2260 2356 2417
refl 160
law 2419
subst 2404 159 2260 2418 2420
subst 921 2271 2339 2403 2421
subst 921 2339 916 2392 2422
subst 2333 25 5 2338 2423
mp 161 2332 2424
intro 2425
mp 1318 521 2426
intro 2427
gen 2428
mp 98 521 2429
intro 2430
dne 2431
intro 2432
gen 2433
gen 2434
mp 167 2331 2435
intro 2436
spec 121 1 521
+ 104 5
= 2439 18
+ 530 1
= 2441 104
= 530 103
imp 2442 2443
+ 613 1
= 2445 8
= 613 5
imp 2446 2447
all 2448
spec 40 104 521
spec 2449 17 2450
spec 2444 5 2451
+ 530 17
= 2453 1
+ 1 2343
+ 124 5
= 1 2456
= 2456 1
+ 17 118
+ 2459 5
= 2460 1
+ 5 1964
spec 2308 1 2309
spec 32 103 2463
+ 17 530
= 2465 25
refl 2306
law 2467
subst 2466 104 1964 1979 2468
+ 2459 1
+ 17 119
= 2470 2471
= 150 2305
all 2473
spec 23 5 521
spec 2474 103 2475
spec 2472 1 2476
subst 2461 2306 2462 2469 2477
subst 2461 2462 2455 2464 2478
= 2456 13
spec 1977 5 1978
refl 150
law 2482
subst 2480 126 2343 2481 2483
subst 2458 2360 2455 2479 2484
subst 2457 150 2455 2485 2483
+ 1964 5
+ 607 17
= 2488 1
+ 1 126
+ 5 124
= 2491 8
refl 2490
law 2493
subst 2492 126 2343 2481 2494
+ 607 1
+ 5 119
= 2496 2497
spec 22 103 2362
spec 2498 5 2499
subst 2489 2490 2455 2495 2500
= 2453 42
refl 2439
law 2503
subst 2502 104 1964 1979 2504
subst 2454 2487 2455 2501 2505
subst 2454 2455 150 2486 2506
subst 2454 150 18 521 2507
mp 2440 2452 2508
mp 105 2438 2509
intro 2510
mp 123 521 2511
intro 2512
gen 2513
mp 153 521 2514
intro 2515
dne 2516
intro 2517
gen 2518
gen 2519
gen 2520
mp 158 2437 2521
intro 2522
* 223 103
+ 2524 1
= 2525 137
imp 2526 80
all 2527
imp 2528 80
* 400 118
+ 2530 1
= 2531 2524
imp 2532 80
all 2533
imp 2534 80
* 5 103
+ 2536 950
+ 2524 2537
= 2538 137
spec 2533 2537 521
* 17 118
+ 2541 61
+ 2530 2542
= 2543 1478
= 1 650
refl 831
law 2546
subst 2545 831 118 521 2547
subst 555 118 831 2548 557
* 650 5
+ 2541 2550
+ 2530 2551
* 650 1
= 2552 2553
= 1 530
refl 104
law 2556
subst 2555 104 17 521 2557
subst 303 17 104 2558 1957
= 2552 1
* 103 223
+ 2536 2561
+ 1507 2562
+ 61 2563
* 831 104
* 650 530
= 1 2566
= 2566 1
+ 5 223
* 2569 1964
+ 17 400
* 2571 607
= 2572 1
+ 61 2536
+ 1507 2561
+ 2574 2575
* 5 17
+ 2577 2541
* 5 400
* 118 400
+ 2579 2580
+ 2578 2581
= 2582 1
+ 2536 2575
+ 61 2584
+ 2541 2581
+ 2577 2586
+ 2577 1
= 2587 2588
+ 2579 1
+ 2541 2590
+ 2541 1
+ 2579 2592
= 2591 2593
+ 2561 8
+ 2561 1
+ 5 2596
= 2595 2597
all 2598
spec 34 2536 521
spec 2599 1507 2600
spec 2594 2561 2601
refl 2585
law 2603
subst 2589 2584 2563 2602 2604
+ 2578 1
+ 2577 2592
= 2606 2607
* 17 103
+ 2609 5
+ 2610 1
+ 2609 8
= 2611 2612
all 2613
spec 23 61 521
spec 2614 2536 2615
spec 2608 2575 2616
subst 2583 2585 2564 2605 2617
* 5 1964
* 223 1964
+ 2619 2620
* 17 607
* 400 607
+ 2622 2623
= 2624 1
+ 2574 2620
+ 2578 2623
= 2627 2606
= 2623 1
+ 369 2524
+ 993 2530
= 2631 1
+ 1507 2524
+ 2579 2530
= 2634 2590
* 1 400
= 409 2636
spec 63 223 521
spec 2637 103 2638
refl 2633
law 2640
subst 2635 2524 2561 2639 2641
+ 1 2530
= 2631 2643
spec 2637 1 2638
refl 2630
law 2646
subst 2644 369 1507 2645 2647
subst 2632 2633 2575 2642 2648
* 400 8
+ 993 409
= 2650 2651
* 446 8
+ 1021 455
= 2653 2654
all 2655
spec 71 223 521
spec 2656 1 2657
spec 2652 103 2658
subst 2629 2630 2575 2649 2659
refl 2626
law 2661
subst 2628 2620 2575 2660 2662
+ 1 2623
= 2624 2664
= 2622 1
+ 56 2536
+ 66 2541
+ 1 2541
= 2668 2669
* 1 17
= 67 2671
spec 63 5 521
spec 2672 1 2673
refl 2667
law 2675
subst 2670 56 61 2674 2676
* 103 8
+ 139 290
= 2678 2679
all 2680
spec 71 5 521
spec 2681 1 2682
spec 69 103 2683
subst 2666 2667 2574 2677 2684
refl 2621
law 2686
subst 2665 2619 2574 2685 2687
subst 2625 2626 2576 2663 2688
* 2571 1
+ 67 409
= 2690 2691
* 126 1
+ 290 56
= 2693 2694
all 2695
spec 77 5 521
spec 2696 223 2697
spec 2692 1964 2698
subst 2573 2621 2576 2689 2699
subst 2573 2576 2564 2618 2700
* 2569 104
* 2571 530
= 2703 2690
refl 2702
law 2705
subst 2704 104 1964 1979 2706
* 1 530
= 2566 2708
+ 1 400
= 1302 2710
spec 15 223 521
spec 2711 5 2712
refl 2565
law 2714
subst 2709 831 2569 2713 2715
subst 2568 2702 2570 2707 2716
subst 2568 2570 2564 2701 2717
subst 2567 2565 2564 2718 2715
+ 1507 2536
+ 61 2720
+ 2561 2721
+ 2579 2541
+ 2577 2723
+ 2580 2724
= 2725 1
+ 2561 2720
+ 61 2727
+ 2580 2723
+ 2577 2729
= 2730 2588
= 2729 1
+ 2561 2536
+ 1507 2733
+ 2580 2541
+ 2579 2735
= 2736 2590
+ 2580 1
+ 1 2580
= 2738 2739
spec 15 2561 521
spec 2740 2536 2741
refl 2734
law 2743
subst 2737 2733 2562 2742 2744
+ 2580 2590
+ 2579 2738
= 2746 2747
* 223 446
+ 2749 8
+ 2749 1
+ 5 2751
= 2750 2752
all 2753
spec 34 2561 521
spec 2754 1507 2755
spec 2748 2536 2756
subst 2732 2734 2563 2745 2757
refl 2728
law 2759
subst 2731 2727 2563 2758 2760
+ 2580 2588
+ 2577 2738
= 2762 2763
spec 2754 61 2755
spec 2764 2720 2765
subst 2726 2728 2564 2761 2766
* 831 1
+ 2536 2768
+ 2561 2769
+ 2580 2551
= 2771 2738
= 2551 1
+ 61 1507
+ 2536 2774
+ 2577 2579
+ 2541 2776
= 2777 1
+ 2536 1507
+ 61 2779
+ 2541 2579
+ 2577 2781
= 2782 2588
= 2592 2669
spec 15 2536 521
spec 2784 1507 2785
refl 2780
law 2787
subst 2783 2779 2720 2786 2788
+ 2541 2588
= 2790 2607
spec 2599 61 2600
spec 2791 1507 2792
subst 2778 2780 2721 2789 2793
= 2551 2592
= 2550 1
* 2569 1
* 2571 5
= 2798 1
+ 56 369
+ 66 993
= 2801 1
+ 61 369
+ 2577 993
= 2804 2588
refl 2803
law 2806
subst 2805 369 1507 2645 2807
+ 1 993
= 2801 2809
refl 2800
law 2811
subst 2810 56 61 2674 2812
subst 2802 2803 2774 2808 2813
spec 2692 1 2698
subst 2799 2800 2774 2814 2815
= 2550 61
refl 2768
law 2818
subst 2817 831 2569 2713 2819
subst 2796 2797 2774 2816 2820
refl 2769
law 2822
subst 2795 2768 2774 2821 2823
subst 2773 2775 2721 2794 2824
refl 2770
law 2826
subst 2772 2769 2721 2825 2827
+ 1 2551
= 2552 2829
+ 2524 2769
refl 2831
law 2832
subst 2830 2524 2561 2639 2833
subst 2560 2770 2722 2828 2834
subst 2560 2722 2564 2767 2835
subst 2560 2564 2565 2719 2836
subst 2554 104 17 2559 2837
subst 2544 831 118 2549 2838
mp 2539 2540 2839
intro 2840
mp 2535 521 2841
intro 2842
gen 2843
mp 107 521 2844
intro 2845
dne 2846
mp 2529 521 2847
intro 2848
gen 2849
mp 122 521 2850
intro 2851
dne 2852
intro 2853
intro 2854
gen 2855
gen 2856
gen 2857
gen 2858
mp 149 2523 2859
intro 2860
+ 763 1
= 2862 124
imp 2863 80
all 2864
imp 2865 80
+ 782 1
= 2867 763
imp 2868 80
all 2869
imp 2870 80
+ 763 8
= 2872 124
spec 2869 8 521
+ 782 18
= 2875 1964
+ 650 1
= 2875 2877
= 2875 1
+ 103 223
+ 5 2880
+ 1 2881
+ 831 104
+ 650 530
= 1 2884
= 2884 1
+ 2569 1964
+ 2571 607
= 2888 1
+ 1 2880
+ 5 2890
spec 32 2880 2463
+ 223 1964
+ 5 2893
+ 400 607
+ 17 2895
= 2896 25
= 2895 1
+ 1 763
+ 5 782
= 2900 8
spec 2711 103 2712
refl 2899
law 2903
subst 2901 763 2880 2902 2904
+ 400 8
+ 5 1302
= 2906 2907
+ 446 8
+ 446 1
+ 5 2910
= 2909 2911
all 2912
spec 34 223 521
spec 2913 1 2914
spec 2908 103 2915
subst 2898 2899 2890 2905 2916
refl 2894
law 2918
subst 2897 2893 2890 2917 2919
+ 2571 1
+ 17 1302
= 2921 2922
spec 2474 223 2475
spec 2923 1964 2924
subst 2889 2894 2891 2920 2925
subst 2889 2891 2882 2892 2926
+ 2569 104
+ 2571 530
= 2929 2921
refl 2928
law 2931
subst 2930 104 1964 1979 2932
+ 1 530
= 2884 2934
refl 2883
law 2936
subst 2935 831 2569 2713 2937
subst 2886 2928 2887 2933 2938
subst 2886 2887 2882 2927 2939
subst 2885 2883 2882 2940 2937
+ 2880 13
+ 118 400
+ 5 17
+ 2943 2944
= 2945 1
+ 1 2569
+ 103 2947
+ 5 2571
+ 118 2949
= 2950 1
+ 103 2569
+ 1 2952
+ 118 2571
+ 5 2954
= 2955 8
+ 118 25
= 2957 2471
spec 1989 5 1990
spec 2958 223 2959
refl 2953
law 2961
subst 2956 2952 2881 2960 2962
+ 118 8
= 2964 2497
spec 1989 1 1990
spec 2965 2569 2966
subst 2951 2953 2882 2963 2967
+ 223 13
+ 103 2969
+ 400 2944
+ 118 2971
= 2972 119
= 2971 1
+ 1 831
+ 5 650
= 2976 8
refl 2975
law 2978
subst 2977 831 2569 2713 2979
spec 2908 5 2915
subst 2974 2975 2947 2980 2981
refl 2970
law 2983
subst 2973 2969 2947 2982 2984
+ 2943 1
+ 118 1302
= 2986 2987
+ 831 1
= 2989 1986
all 2990
spec 23 103 521
spec 2991 223 2992
spec 2988 13 2993
subst 2946 2970 2948 2985 2994
subst 2946 2948 2882 2968 2995
+ 2880 8
+ 2943 18
= 2998 2986
refl 2997
law 3000
subst 2999 8 13 2267 3001
+ 1 18
= 2875 3003
refl 2872
law 3005
subst 3004 763 2880 2902 3006
subst 2879 2997 2942 3002 3007
subst 2879 2942 2882 2996 3008
subst 2879 2882 2883 2941 3009
subst 2878 104 17 2559 3010
subst 2876 831 118 2549 3011
mp 2873 2874 3012
intro 3013
mp 2871 521 3014
intro 3015
gen 3016
mp 107 521 3017
intro 3018
dne 3019
mp 2866 521 3020
intro 3021
gen 3022
mp 122 521 3023
intro 3024
dne 3025
intro 3026
intro 3027
gen 3028
gen 3029
gen 3030
gen 3031
mp 136 2861 3032
intro 3033
= 119 17
imp 3035 80
all 3036
imp 3037 80
= 2964 17
spec 1299 8 521
+ 223 18
= 3041 1
= 3041 13
= 1 118
subst 614 530 103 521 616
refl 103
law 3046
subst 3044 103 530 3045 3047
+ 1 607
+ 613 5
= 1 3050
= 3050 1
+ 569 5
= 3053 1
+ 5 1433
spec 32 118 2463
+ 17 831
= 3057 25
spec 610 1 611
refl 2497
law 3060
subst 3058 119 1433 3059 3061
+ 569 1
+ 17 531
= 3063 3064
spec 2474 118 2475
spec 3065 1 3066
subst 3054 2497 3055 3062 3067
subst 3054 3055 3049 3056 3068
= 3050 13
refl 2441
law 3071
subst 3070 530 607 612 3072
subst 3052 2496 3049 3069 3073
subst 3051 2441 3049 3074 3072
+ 118 13
+ 223 2944
= 3077 1
+ 5 613
= 3079 8
refl 2934
law 3081
subst 3080 530 607 612 3082
all 2908
spec 34 118 521
spec 3084 1 3085
spec 1988 5 3086
subst 3078 2934 3049 3083 3087
= 3041 531
refl 2964
law 3090
subst 3089 8 13 2267 3091
subst 3042 3076 3049 3088 3092
subst 3042 3049 2441 3075 3093
subst 3043 530 103 3048 3094
subst 3042 104 17 2559 3095
mp 3039 3040 3096
intro 3097
mp 1301 521 3098
intro 3099
gen 3100
mp 107 521 3101
intro 3102
dne 3103
mp 3038 521 3104
intro 3105
gen 3106
mp 107 521 3107
intro 3108
dne 3109
intro 3110
intro 3111
gen 3112
gen 3113
gen 3114
mp 117 3034 3115
intro 3116
= 2004 1
spec 97 0 521
= 2083 1
subst 3120 5 1 521 2253
mp 3118 3119 3121
intro 3122
intro 3123
gen 3124
gen 3125
mp 102 3117 3126
intro 3127
= 1996 184
spec 91 51 521
= 1 6
subst 3131 184 207 2018 2209
subst 2001 207 184 3132 1998
mp 3129 3130 3133
intro 3134
gen 3135
mp 94 3128 3136
intro 3137
spec 86 1 521
spec 3 1 521
mp 3 3139 3140
intro 3141
gen 3142
mp 89 3138 3143
intro 3144
= 2002 1
spec 81 0 521
mp 3146 3147 2008
intro 3148
gen 3149
mp 84 3145 3150
intro 3151
* 358 5
= 3153 1
* 1 18
* 5 358
= 3156 1
+ 2671 61
+ 2536 2577
= 3159 1
+ 67 61
+ 139 2577
+ 139 1
= 3162 3163
spec 63 1 521
spec 62 5 3165
refl 3161
law 3167
subst 3164 61 56 3166 3168
+ 1 2577
= 3159 3170
spec 62 17 3165
refl 3158
law 3173
subst 3171 2671 67 3172 3174
subst 3160 3161 74 3169 3175
* 5 104
+ 2536 56
= 3177 3178
spec 71 1 521
spec 70 17 3180
spec 3179 5 3181
subst 3157 3158 74 3176 3182
* 358 1
* 1 358
= 3184 3185
spec 63 18 521
spec 3186 1 3187
subst 3154 3155 74 3183 3188
gen 3189
gen 3190
gen 3191
mp 78 3152 3192
intro 3193
* 17 2233
* 17 184
+ 66 3196
= 3195 3197
imp 69 3198
all 3199
* 5 2002
* 5 0
+ 56 3202
= 3201 3203
ind 69
* 17 2004
= 3206 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3210 3211
* 17 0
= 1 3213
mul0 5
law 3215
refl 3202
law 3217
subst 3214 3202 0 3216 3218
refl 3209
law 3220
subst 3212 0 3202 3219 3221
= 1 3210
add0 56
law 3224
subst 3223 3209 56 3225 3221
subst 3208 3209 3203 3222 3226
= 3206 67
refl 3201
law 3229
subst 3228 2002 1 2008 3230
subst 3207 56 3203 3227 3231
mp 3204 3205 3232
* 103 2247
= 3234 1
* 17 9
s 18
* 103 3237
= 3238 1
+ 65 17
* 103 18
+ 3241 103
= 3242 1
+ 68 17
* 103 17
+ 3245 139
+ 3246 103
= 3247 1
+ 67 17
+ 66 3249
+ 139 103
+ 3245 3251
+ 3245 1
= 3252 3253
* 103 6
= 1 3255
mulS 17 1
law 3257
refl 3196
law 3259
subst 3256 3196 3249 3258 3260
refl 3250
law 3262
subst 3254 3249 3196 3261 3263
+ 3246 1
+ 3245 3163
= 3265 3266
+ 250 5
+ 3268 1
+ 250 8
= 3269 3270
all 3271
spec 23 66 521
spec 3272 67 3273
spec 3267 17 3274
subst 3248 3250 3197 3264 3275
= 3242 1964
refl 3240
law 3278
subst 3277 65 68 521 3279
subst 3243 3244 3197 3276 3280
mulS 17 8
law 3282
subst 3239 3240 3197 3281 3283
= 3234 290
addS 5 1
law 3286
refl 3195
law 3288
subst 3285 2233 9 3287 3289
subst 3235 3236 3197 3284 3290
intro 3291
gen 3292
mp 3200 3233 3293
gen 3294
gen 3295
mp 72 3194 3296
intro 3297
* 5 184
* 184 5
= 3299 3300
imp 62 3301
all 3302
* 1 0
= 3304 48
ind 62
= 3202 1
* 0 5
= 1 3308
spec 49 1 521
refl 48
law 3311
subst 3309 48 0 3310 3312
mul0 1
law 3314
subst 3307 0 48 3313 3315
mp 3305 3306 3316
* 17 6
= 3318 1
+ 56 5
+ 66 17
= 3321 1
+ 61 5
* 6 17
= 1 3324
spec 59 1 521
spec 58 5 3326
refl 3300
law 3328
subst 3325 3300 3323 3327 3329
= 3321 42
refl 3320
law 3332
subst 3331 56 61 521 3333
subst 3322 3323 3300 3330 3334
mulS 5 1
law 3336
subst 3319 3320 3300 3335 3337
intro 3338
gen 3339
mp 3303 3317 3340
gen 3341
mp 64 3298 3342
intro 3343
* 6 184
+ 3299 184
= 3345 3346
imp 58 3347
all 3348
* 184 0
+ 3304 0
= 3350 3351
ind 58
* 6 0
= 3354 1
+ 3202 0
= 1 3356
add0 3304
law 3358
refl 3351
law 3360
subst 3357 3351 3304 3359 3361
= 1 3202
refl 3304
law 3364
subst 3363 3304 0 3315 3365
subst 1139 3304 3351 3362 3366
mul0 184
law 3368
subst 3355 0 3351 3367 3369
mp 3352 3353 3370
* 159 6
= 3372 1
+ 55 6
+ 1335 159
= 3375 1
+ 57 6
+ 66 5
+ 3378 159
= 3379 1
+ 57 5
s 3381
+ 3378 17
s 3383
= 3384 1
+ 3320 1
s 3386
+ 3321 5
s 3388
= 3389 1
+ 3320 184
+ 3321 6
= 3392 2235
= 1 3318
refl 3299
law 3395
subst 3394 3299 3320 3337 3396
refl 3391
law 3398
subst 3393 3320 3299 3397 3399
= 1 3392
addS 3320 1
law 3402
subst 3401 3391 3387 3403 3399
subst 3390 3391 3346 3400 3404
= 3384 184
+ 3378 1
+ 3211 5
= 3407 3408
+ 3245 5
+ 3410 1
+ 3253 5
= 3411 3412
all 3413
spec 29 56 521
spec 3414 1 3415
spec 3409 5 3416
refl 3382
law 3418
subst 3406 3381 3386 3417 3419
subst 3385 3387 3346 3405 3420
addS 57 5
law 3422
subst 3380 3382 3346 3421 3423
= 3375 2239
refl 3374
law 3426
subst 3425 55 57 521 3427
subst 3376 3377 3346 3424 3428
mulS 6 1
law 3430
subst 3373 3374 3346 3429 3431
intro 3432
gen 3433
mp 3349 3371 3434
gen 3435
mp 60 3344 3436
intro 3437
* 5 51
= 3439 1
+ 3304 1
+ 3202 5
= 3442 1
= 3442 13
refl 3441
law 3445
subst 3444 3304 0 3315 3446
subst 3443 2 1 3140 3447
mulS 1 0
law 3449
subst 3440 3441 1 3448 3450
gen 3451
mp 54 3438 3452
intro 3453
* 0 184
= 3455 0
imp 49 3456
all 3457
* 0 0
= 3459 0
ind 49
mul0 0
law 3462
mp 3460 3461 3463
* 0 6
= 3465 1
+ 48 0
+ 3308 0
= 3468 1
add0 48
law 3470
subst 3469 48 0 521 3471
mulS 0 1
law 3473
subst 3466 3467 0 3472 3474
intro 3475
gen 3476
mp 3458 3464 3477
mp 50 3454 3478
intro 3479
= 104 25
imp 3481 959
= 119 8
imp 3483 1027
all 3484
spec 40 17 521
spec 3485 5 3486
spec 3482 1 3487
= 126 1
= 2343 1
spec 14 5 1997
subst 3490 13 8 3491 521
subst 3489 42 8 3492 2386
mp 36 3488 3493
intro 3494
gen 3495
gen 3496
gen 3497
mp 47 3480 3498
intro 3499
+ 17 184
= 3501 2233
imp 3502 37
imp 38 3503
all 3504
= 2004 2002
imp 3506 95
ind 38
subst 3120 2002 1 2008 521
subst 267 2004 1 3509 2256
intro 3510
mp 3507 3508 3511
= 916 9
inj 25 8
law 3514
+ 103 6
= 3516 1
subst 3517 2233 9 3287 521
= 1 3516
addS 17 1
law 3520
refl 3501
law 3522
subst 3519 3501 916 3521 3523
subst 2341 3501 9 3518 3524
mp 3513 3515 3525
mp 36 521 3526
intro 3527
intro 3528
gen 3529
mp 3505 3512 3530
gen 3531
gen 3532
mp 41 3500 3533
intro 3534
+ 103 18
= 3536 1
+ 358 5
= 3538 1
+ 2944 1
+ 17 103
+ 3541 1
+ 17 104
= 3542 3543
spec 2474 17 2475
spec 3544 1 3545
= 3538 13
spec 2354 5 2355
refl 19
law 3549
subst 3547 18 2944 3548 3550
subst 3539 3540 31 3546 3551
= 1 3538
+ 358 1
+ 103 25
= 3554 3555
= 2441 2964
all 3557
spec 23 17 521
spec 3558 5 3559
spec 3556 1 3560
subst 3553 19 20 3561 3550
subst 3537 19 31 3552 3562
gen 3563
gen 3564
gen 3565
mp 35 3535 3566
intro 3567
+ 17 13
+ 126 17
= 1 3570
spec 3558 1 3559
spec 2473 5 3572
refl 26
law 3574
subst 3571 26 3569 3573 3575
= 3536 104
refl 20
law 3578
subst 3577 8 13 2267 3579
subst 3537 3569 26 3576 3580
subst 3539 20 26 3581 3561
gen 3582
gen 3583
gen 3584
mp 30 3568 3585
intro 3586
+ 18 184
+ 17 2233
= 3588 3589
imp 21 3590
all 3591
+ 8 0
+ 5 2002
= 3593 3594
ind 21
+ 18 0
= 3597 1
= 18 25
= 1 2004
refl 2002
law 3601
subst 3600 2002 1 2008 3602
refl 8
law 3604
subst 3599 1 2002 3603 3605
add0 8
law 3607
subst 3598 8 3594 3606 3608
mp 3595 3596 3609
+ 358 6
= 3611 1
s 19
s 3538
= 3614 1
s 20
s 3536
= 3617 1
+ 17 9
+ 103 3237
= 3620 104
= 1 2247
subst 3622 2233 9 3287 2315
refl 3619
law 3624
subst 3621 9 2233 3623 3625
= 1 3620
addS 17 8
law 3628
subst 3627 3619 3616 3629 3625
subst 3618 3619 3589 3626 3630
= 3614 184
refl 3613
law 3633
subst 3632 19 20 521 3634
subst 3615 3616 3589 3631 3635
addS 18 1
law 3637
subst 3612 3613 3589 3636 3638
intro 3639
gen 3640
mp 3592 3610 3641
gen 3642
gen 3643
mp 24 3587 3644
intro 3645
+ 184 5
= 2233 3647
imp 14 3648
all 3649
= 2002 2
ind 14
= 1 527
refl 2
law 3654
subst 3653 2 1 3140 3655
subst 3118 1 2 3656 2008
mp 3651 3652 3657
= 3237 1
s 13
+ 6 17
= 1 3661
spec 11 1 521
spec 10 5 3663
refl 3647
law 3665
subst 3662 3647 3660 3664 3666
= 3237 184
refl 9
law 3669
subst 3668 8 13 521 3670
subst 3659 3660 3647 3667 3671
subst 2248 9 3647 3672 3287
intro 3673
gen 3674
mp 3650 3658 3675
gen 3676
mp 16 3646 3677
intro 3678
+ 6 184
s 2233
= 3680 3681
imp 10 3682
all 3683
+ 184 0
= 3685 2003
ind 10
+ 6 0
= 3688 1
subst 2186 1 2002 3603 2209
add0 184
law 3691
subst 3689 184 2003 3690 3692
mp 3686 3687 3693
+ 159 6
= 3695 1
s 7
s 2249
= 3698 1
s 9
s 3237
= 3701 184
refl 3700
law 3703
subst 3702 9 2233 3623 3704
= 3698 184
refl 3697
law 3707
subst 3706 7 9 521 3708
subst 3699 3700 3681 3705 3709
addS 6 1
law 3711
subst 3696 3697 3681 3710 3712
intro 3713
gen 3714
mp 3684 3694 3715
gen 3716
mp 12 3679 3717
intro 3718
+ 0 184
= 3720 184
imp 3 3721
all 3722
+ 0 0
= 3724 0
ind 3
add0 0
law 3727
mp 3725 3726 3728
+ 0 6
= 3730 1
s 2
s 527
= 3733 184
refl 3732
law 3735
subst 3734 2 1 521 3736
addS 0 1
law 3738
subst 3731 3732 184 3737 3739
intro 3740
gen 3741
mp 3723 3729 3742
mp 4 3719 3743"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n0 + n5) = (n1 + n2)) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (n1 + n2)) → False)) → False) → ((n0 + n3) = (n1 + n2))) → ((((∀ n5 : Nat, ((((n1 + n2) + n5) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → (((((n0 = 0) → (n4 = (n1 + n2))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n4) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n3))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → ((∃ n5 : Nat, ((n0 + n5) = (n1 + n2))) → ((((∃ n5 : Nat, ((n0 + n5) = (n1 + n2))) → ((n0 + n3) = (n1 + n2))) ∧ ((∃ n5 : Nat, (((n1 + n2) + n5) = n0)) → (n3 = 0))) → ((((n0 = 0) → (n4 = (n1 + n2))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n4) = (n1 + n2)))))) → (n4 = n3))))))))))) :=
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
