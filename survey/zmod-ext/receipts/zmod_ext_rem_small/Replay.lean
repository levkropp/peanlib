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
z
= 0 1
v n0
v n2
= 3 4
imp 2 5
s 1
+ 7 3
= 8 4
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
= 15 4
imp 16 10
all 17
imp 18 10
* 4 3
+ 20 0
v n3
= 21 22
imp 23 10
all 24
imp 25 10
imp 26 10
imp 19 27
imp 28 10
imp 13 29
imp 30 10
imp 6 31
imp 32 10
s 22
+ 34 3
= 35 4
imp 36 10
all 37
imp 38 10
imp 39 5
imp 33 40
all 41
all 42
all 43"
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
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 94
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 142 94
imp 269 76
all 270
imp 271 76
* 94 1
+ 273 17
= 274 109
imp 275 76
all 276
imp 277 76
imp 278 76
imp 272 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
= 1 94
imp 262 286
= 7 94
imp 288 76
all 289
imp 290 76
+ 273 5
= 292 109
imp 293 76
all 294
imp 295 76
imp 296 76
imp 291 297
imp 298 76
imp 268 299
imp 300 76
imp 287 301
imp 302 76
imp 303 86
imp 285 304
all 305
all 306
all 307
all 308
= 5 0
= 17 17
imp 310 311
= 190 17
imp 313 76
all 314
imp 315 76
= 228 17
imp 317 76
all 318
imp 319 76
+ 63 94
= 321 94
imp 322 76
all 323
imp 324 76
imp 325 76
imp 320 326
imp 327 76
imp 316 328
imp 329 76
imp 312 330
imp 331 76
= 1 17
imp 310 333
+ 63 5
= 335 94
imp 336 76
all 337
imp 338 76
imp 339 76
imp 200 340
imp 341 76
imp 316 342
imp 343 76
imp 334 344
imp 345 76
= 94 0
= 5 109
imp 347 348
= 190 109
imp 350 76
all 351
imp 352 76
= 142 109
imp 354 76
all 355
imp 356 76
* 109 1
+ 358 17
= 359 206
imp 360 76
all 361
imp 362 76
imp 363 76
imp 357 364
imp 365 76
imp 353 366
imp 367 76
imp 349 368
imp 369 76
= 1 109
imp 347 371
= 7 109
imp 373 76
all 374
imp 375 76
+ 358 5
= 377 206
imp 378 76
all 379
imp 380 76
imp 381 76
imp 376 382
imp 383 76
imp 353 384
imp 385 76
imp 372 386
imp 387 76
imp 388 86
imp 370 389
all 390
= 5 206
imp 262 392
v n6
= 274 394
imp 395 76
all 396
imp 397 76
imp 398 76
imp 272 399
imp 400 76
imp 268 401
imp 402 76
imp 393 403
imp 404 76
= 1 206
imp 262 406
= 292 394
imp 408 76
all 409
imp 410 76
imp 411 76
imp 291 412
imp 413 76
imp 268 414
imp 415 76
imp 407 416
imp 417 76
imp 418 86
imp 405 419
all 420
all 421
hyp
spec 308 17 423
spec 422 5 424
spec 391 1 425
spec 305 17 426
mp 346 427 423
refl 17
law 429
intro 430
mp 312 423 431
mp 320 423 423
* 5 0
+ 434 17
= 435 17
spec 323 0 423
* 17 0
+ 438 94
= 439 1
+ 0 17
spec 3 17 423
+ 1 94
= 439 443
mul0 5
law 445
refl 435
law 447
subst 444 434 0 446 448
subst 440 441 17 442 449
mp 436 437 450
intro 451
mp 325 433 452
intro 453
intro 454
mp 329 432 455
intro 456
mp 332 428 457
intro 458
intro 459
gen 460
gen 461
gen 462
intro 463
imp 262 76
= 228 109
imp 466 76
all 467
imp 468 76
imp 469 276
imp 470 76
= 94 17
imp 232 361
imp 473 76
imp 472 76
imp 86 475
= 205 206
imp 477 76
all 478
imp 479 76
+ 243 94
= 481 206
imp 482 76
imp 480 483
imp 484 76
+ 207 1
= 486 394
imp 487 76
all 488
imp 489 76
* 206 17
+ 491 109
= 492 394
imp 493 76
imp 490 494
imp 495 76
= 7 394
imp 497 76
all 498
imp 499 76
* 206 5
+ 501 1
= 502 394
imp 503 76
imp 500 504
imp 505 76
= 109 1
imp 507 76
imp 37 508
imp 509 76
imp 506 510
imp 496 511
s 394
+ 513 1
v n7
= 514 515
imp 516 76
all 517
imp 518 76
* 394 94
+ 520 206
= 521 515
imp 522 76
imp 519 523
imp 524 76
= 7 515
imp 526 76
all 527
imp 528 76
* 394 5
+ 530 1
= 531 515
imp 532 76
imp 529 533
imp 534 76
= 206 1
imp 536 76
imp 249 537
imp 538 76
imp 535 539
imp 525 540
all 541
v n8
= 228 543
imp 544 76
all 545
imp 546 76
* 515 109
+ 548 17
= 549 543
imp 550 76
imp 547 551
imp 552 76
= 7 543
imp 554 76
all 555
imp 556 76
* 515 5
+ 558 1
= 559 543
imp 560 76
imp 557 561
imp 562 76
= 109 5
imp 564 251
imp 565 76
imp 563 566
imp 553 567
all 568
all 569
v n9
= 228 571
imp 572 76
all 573
imp 574 76
* 543 94
+ 576 17
= 577 571
imp 578 76
imp 575 579
imp 580 76
= 7 571
imp 582 76
all 583
imp 584 76
* 543 5
+ 586 1
= 587 571
imp 588 76
imp 585 589
imp 590 76
imp 591 253
imp 581 592
all 593
all 594
all 595
v n10
= 234 597
imp 598 76
imp 232 599
imp 600 76
= 244 597
imp 602 76
imp 242 603
imp 604 76
imp 605 253
imp 601 606
all 607
all 608
all 609
all 610
spec 260 206 423
spec 611 109 612
spec 596 5 613
spec 570 94 614
spec 542 1 615
spec 512 17 616
mp 485 617 423
mp 474 618 423
mp 472 423 423
intro 620
intro 621
mp 476 619 622
intro 623
dne 624
intro 625
mp 232 423 423
mp 360 627 423
intro 628
mp 474 626 629
mp 472 423 630
intro 631
gen 632
mp 362 423 633
intro 634
dne 635
intro 636
mp 363 423 423
intro 638
intro 639
mp 365 423 640
intro 641
dne 642
mp 363 637 643
intro 644
mp 357 423 423
intro 646
intro 647
mp 365 423 648
intro 649
dne 650
mp 357 645 651
intro 652
mp 367 423 423
intro 654
intro 655
mp 369 423 656
intro 657
dne 658
= 0 94
imp 660 76
= 2 109
imp 662 76
all 663
imp 664 76
= 0 1
imp 666 76
imp 667 194
imp 84 668
spec 183 0 423
spec 669 94 670
spec 84 94 423
mp 665 671 672
refl 0
law 674
subst 164 0 94 423 675
mp 347 423 676
intro 677
mp 661 673 678
mp 353 659 679
mp 366 653 680
intro 681
mp 469 423 423
mp 275 683 423
intro 684
mp 471 682 685
mp 37 423 686
intro 687
gen 688
mp 277 423 689
intro 690
dne 691
intro 692
mp 278 423 423
intro 694
intro 695
mp 280 423 696
intro 697
dne 698
mp 278 693 699
intro 700
mp 272 423 423
intro 702
intro 703
mp 280 423 704
intro 705
dne 706
mp 272 701 707
intro 708
mp 282 423 423
intro 710
intro 711
mp 284 423 712
intro 713
dne 714
= 0 17
imp 716 76
= 2 94
imp 718 76
all 719
imp 720 76
spec 669 17 670
spec 84 17 423
mp 721 722 723
subst 164 0 17 423 675
mp 262 423 725
intro 726
mp 717 724 727
mp 268 715 728
mp 281 709 729
mp 86 423 730
intro 731
= 1 5
mp 287 423 423
intro 734
intro 735
mp 302 423 736
intro 737
dne 738
mp 262 739 423
refl 1
law 741
subst 733 1 94 740 742
mp 264 423 423
intro 744
intro 745
mp 284 423 746
intro 747
dne 748
mp 262 749 423
subst 250 94 1 743 750
mp 86 423 751
intro 752
mp 465 732 753
intro 754
dne 755
intro 756
intro 757
gen 758
gen 759
gen 760
gen 761
mp 309 464 762
intro 763
= 206 166
imp 765 76
all 766
= 190 206
imp 768 76
all 769
imp 770 76
spec 195 109 423
= 190 227
imp 773 76
all 774
imp 775 76
= 190 204
imp 777 76
all 778
imp 779 76
= 205 5
imp 781 76
all 782
imp 783 76
imp 784 194
imp 780 785
imp 90 194
imp 316 787
all 788
spec 107 189 423
spec 789 141 790
spec 786 109 791
= 190 6
imp 793 76
all 794
imp 795 76
imp 84 796
spec 148 0 423
spec 797 17 798
mp 721 799 723
mp 776 792 800
intro 627
intro 802
mp 237 423 803
intro 804
dne 805
mp 232 801 806
mp 771 772 807
= 109 17
imp 249 76
imp 809 810
imp 811 76
= 205 6
imp 813 76
all 814
imp 815 76
* 166 109
+ 817 94
= 818 394
imp 819 76
imp 816 820
imp 821 76
* 166 17
+ 823 5
= 824 394
imp 825 76
imp 146 826
imp 827 76
= 95 206
imp 829 76
all 830
imp 831 76
+ 206 1
= 833 94
imp 834 76
all 835
imp 836 76
+ 394 1
= 838 5
imp 839 76
all 840
imp 841 76
= 8 394
imp 843 76
all 844
imp 845 76
imp 846 536
imp 842 847
spec 187 109 423
spec 848 17 849
= 228 141
imp 851 76
all 852
imp 853 76
* 6 94
+ 855 17
= 856 515
+ 51 109
= 858 515
= 8 109
imp 860 76
all 861
imp 862 76
imp 859 863
imp 857 864
imp 854 865
= 205 227
imp 867 76
all 868
imp 869 76
* 141 5
+ 871 94
= 872 543
* 141 1
+ 874 206
= 875 543
imp 876 177
imp 873 877
imp 870 878
all 879
= 486 204
imp 881 76
all 882
imp 883 76
* 227 5
+ 885 109
= 886 571
* 227 1
+ 888 17
= 889 571
imp 890 177
imp 887 891
imp 884 892
all 893
all 894
= 213 597
= 216 597
imp 897 177
imp 896 898
imp 211 899
all 900
all 901
all 902
v n11
= 213 904
= 216 904
imp 906 177
imp 905 907
imp 211 908
all 909
all 910
all 911
all 912
spec 225 394 423
spec 913 1 914
spec 903 5 915
spec 895 94 916
spec 880 17 917
spec 866 109 918
mp 146 919 423
mp 825 920 423
mp 819 921 423
mp 837 850 922
= 486 141
imp 924 76
all 925
imp 926 76
* 6 206
+ 928 109
= 929 515
+ 51 17
= 931 515
imp 932 846
imp 930 933
imp 927 934
= 514 227
imp 936 76
all 937
imp 938 76
+ 871 206
= 940 543
+ 874 94
= 942 543
imp 943 177
imp 941 944
imp 939 945
all 946
s 515
+ 948 1
= 949 204
imp 950 76
all 951
imp 952 76
+ 885 394
= 954 571
imp 955 891
imp 953 956
all 957
all 958
spec 903 94 915
spec 959 5 960
spec 947 109 961
spec 935 17 962
mp 816 963 423
mp 819 964 423
mp 825 965 423
mp 832 923 966
mp 809 423 967
+ 817 5
= 818 969
+ 1 109
= 971 42
imp 972 809
+ 1 206
= 974 13
= 206 5
imp 975 976
all 977
spec 46 94 423
spec 978 5 979
spec 973 817 980
= 929 1
= 515 1
= 856 931
refl 109
law 985
subst 406 109 17 967 986
refl 824
law 988
subst 984 17 109 987 989
= 1 856
subst 991 824 394 423 989
subst 983 824 969 990 992
subst 982 394 969 993 423
mp 970 981 994
mp 249 968 995
intro 996
intro 997
mp 825 423 423
intro 999
intro 1000
mp 827 423 1001
intro 1002
dne 1003
mp 825 998 1004
intro 1005
mp 146 423 423
intro 1007
intro 1008
mp 827 423 1009
intro 1010
dne 1011
mp 146 1006 1012
intro 1013
= 228 5
imp 1015 76
all 1016
imp 1017 76
* 1 94
+ 1019 17
= 1020 515
imp 1021 76
imp 1018 1022
imp 1023 76
subst 1024 206 166 423 423
mp 828 1014 1025
intro 1026
mp 819 423 423
intro 1028
intro 1029
mp 821 423 1030
intro 1031
dne 1032
mp 819 1027 1033
intro 1034
mp 816 423 423
intro 1036
intro 1037
mp 821 423 1038
intro 1039
dne 1040
mp 816 1035 1041
intro 1042
= 486 5
imp 1044 76
all 1045
imp 1046 76
* 1 206
+ 1048 109
= 1049 515
imp 1050 76
imp 1047 1051
imp 1052 76
subst 1053 206 166 423 423
mp 822 1043 1054
mp 812 423 1055
intro 1056
gen 1057
mp 767 808 1058
intro 1059
dne 1060
intro 1061
intro 1062
gen 1063
gen 1064
gen 1065
gen 1066
gen 1067
gen 1068
mp 261 764 1069
intro 1070
* 207 17
+ 1072 109
s 1073
+ 1074 1
= 1075 1073
imp 1076 76
all 1077
imp 1078 76
spec 154 213 423
* 207 5
+ 1081 94
+ 1082 1
= 1083 1073
imp 1084 76
all 1085
imp 1086 76
= 1075 1082
imp 1088 76
all 1089
imp 1090 76
* 513 94
+ 1092 206
s 1093
+ 1094 1
* 513 17
+ 1096 109
= 1095 1097
imp 1098 76
all 1099
imp 1100 76
+ 1097 1
= 1102 5
imp 1103 76
all 1104
imp 1105 76
= 1095 5
imp 1107 76
all 1108
imp 1109 76
imp 1106 1110
imp 1101 1111
* 948 109
+ 1113 394
s 1114
+ 1115 1
= 1116 17
imp 1117 76
all 1118
imp 1119 76
= 1116 5
imp 1121 76
all 1122
imp 1123 76
imp 90 1124
imp 1120 1125
all 1126
s 213
spec 107 1128 423
spec 1127 216 1129
spec 1112 213 1130
+ 1072 207
+ 1132 1
= 1133 1082
imp 1134 76
all 1135
imp 1136 76
= 1075 1132
imp 1138 76
all 1139
imp 1140 76
+ 1092 513
= 1095 1142
imp 1143 76
all 1144
imp 1145 76
+ 1142 1
= 1147 5
imp 1148 76
all 1149
imp 1150 76
imp 1151 1110
imp 1146 1152
+ 212 204
spec 1127 1154 1129
spec 1153 216 1155
+ 1072 204
+ 1157 1
= 1158 1132
imp 1159 76
all 1160
imp 1161 76
= 1075 1157
imp 1163 76
all 1164
imp 1165 76
+ 1092 207
= 1095 1167
imp 1168 76
all 1169
imp 1170 76
+ 1167 1
= 1172 5
imp 1173 76
all 1174
imp 1175 76
imp 1176 1110
imp 1171 1177
+ 212 227
spec 1127 1179 1129
spec 1178 1154 1180
= 1128 1179
= 1074 1
imp 1183 1110
spec 92 1128 423
spec 1184 1179 1185
= 1 1157
addS 212 94
law 1188
refl 1179
law 1190
subst 1187 1179 1128 1189 1191
mp 1182 1186 1192
mp 1166 1181 1193
+ 1072 1
= 1195 1072
imp 1196 76
all 1197
imp 1198 76
+ 1092 1
= 1200 1092
imp 1201 76
all 1202
imp 1203 76
+ 1092 5
= 1172 1205
imp 1206 76
all 1207
imp 1208 76
imp 1047 1209
imp 1204 1210
+ 1113 1
= 1212 1113
imp 1213 76
all 1214
imp 1215 76
+ 1113 17
+ 1217 1
+ 1113 5
= 1218 1219
imp 1220 76
all 1221
imp 1222 76
imp 90 1223
imp 1216 1224
all 1225
s 543
* 1227 206
+ 1228 1
= 1229 94
imp 1230 76
all 1231
imp 1232 76
+ 1228 17
+ 1234 1
= 1235 117
imp 1236 76
all 1237
imp 1238 76
imp 90 1239
imp 1233 1240
all 1241
all 1242
spec 126 212 423
spec 1243 212 1244
spec 1226 227 1245
spec 1211 204 1246
spec 79 212 423
mp 1199 1247 1248
mp 211 1249 423
mp 1162 1194 1250
mp 1141 1156 1251
+ 1081 1
= 1253 1082
imp 1254 76
all 1255
imp 1256 76
= 1133 1081
imp 1258 76
all 1259
imp 1260 76
= 1147 1096
imp 1262 76
all 1263
imp 1264 76
+ 1096 1
= 1266 5
imp 1267 76
all 1268
imp 1269 76
imp 1270 1151
imp 1265 1271
+ 1113 948
+ 1273 1
= 1274 17
imp 1275 76
all 1276
imp 1277 76
= 1274 5
imp 1279 76
all 1280
imp 1281 76
imp 90 1282
imp 1278 1283
all 1284
spec 107 1154 423
spec 1285 215 1286
spec 1272 216 1287
* 207 141
+ 1289 1
= 1290 1081
imp 1291 76
all 1292
imp 1293 76
= 1133 1289
imp 1295 76
all 1296
imp 1297 76
* 513 227
= 1147 1299
imp 1300 76
all 1301
imp 1302 76
+ 1299 1
= 1304 5
imp 1305 76
all 1306
imp 1307 76
imp 1308 1151
imp 1303 1309
* 204 6
spec 1285 1311 1286
spec 1310 215 1312
= 1154 1311
= 1132 1
imp 1315 1151
spec 92 1154 423
spec 1316 1311 1317
= 1 1289
mulS 204 5
law 1320
refl 1311
law 1322
subst 1319 1311 1154 1321 1323
mp 1314 1318 1324
mp 1298 1313 1325
= 486 207
imp 1327 76
all 1328
imp 1329 76
= 514 513
imp 1331 76
all 1332
imp 1333 76
* 513 5
= 1304 1335
imp 1336 76
all 1337
imp 1338 76
imp 1018 1339
imp 1334 1340
= 949 948
imp 1342 76
all 1343
imp 1344 76
* 948 17
+ 1346 1
* 948 5
= 1347 1348
imp 1349 76
all 1350
imp 1351 76
imp 90 1352
imp 1345 1353
all 1354
+ 1227 1
= 1356 94
imp 1357 76
all 1358
imp 1359 76
* 1227 17
+ 1361 1
= 1362 130
imp 1363 76
all 1364
imp 1365 76
imp 90 1366
imp 1360 1367
all 1368
all 1369
spec 139 204 423
spec 1370 204 1371
spec 1355 6 1372
spec 1341 1 1373
spec 79 204 423
mp 1330 1374 1375
mp 159 1376 423
mp 1294 1326 1377
mp 1261 1288 1378
= 216 216
spec 1255 17 423
refl 216
law 1382
mp 1380 1381 1383
intro 1384
mp 1257 1379 1385
mp 1137 1252 1386
mp 1091 1131 1387
= 216 213
= 1082 1
imp 1390 1106
spec 92 216 423
spec 1391 213 1392
= 1 1073
refl 213
law 1395
subst 1394 213 206 423 1396
subst 1390 206 213 1397 423
mp 1389 1393 1398
mp 1087 1388 1399
mp 1079 1080 1400
intro 1401
imp 177 76
spec 202 1 423
spec 201 5 1404
mp 1403 1405 423
mp 159 1402 1406
intro 1407
dne 1408
intro 1409
intro 1410
intro 1411
gen 1412
gen 1413
gen 1414
gen 1415
gen 1416
gen 1417
mp 226 1071 1418
intro 1419
imp 733 76
spec 183 1 423
spec 182 5 1422
imp 103 76
= 8 94
imp 1425 76
all 1426
imp 1427 76
imp 1424 1428
spec 179 5 423
spec 1429 1 1430
mp 173 1431 423
mp 177 1423 1432
imp 250 103
spec 92 5 423
spec 1434 1 1435
subst 733 1 5 423 742
mp 86 1436 1437
mp 90 423 1438
intro 1439
mp 1421 1433 1440
intro 1441
gen 1442
gen 1443
mp 203 1420 1444
intro 1445
spec 171 1 423
imp 194 667
spec 162 0 423
spec 1448 1 1449
mp 194 1450 423
subst 733 1 0 423 742
mp 666 1451 1452
intro 1453
mp 165 1447 1454
intro 1455
gen 1456
mp 196 1446 1457
intro 1458
= 142 17
imp 1460 76
all 1461
imp 1462 76
spec 154 5 423
imp 90 1018
imp 320 1465
= 205 17
imp 1467 76
all 1468
imp 1469 76
imp 90 784
imp 1470 1471
all 1472
spec 107 6 423
spec 1473 1 1474
spec 1466 5 1475
imp 251 1018
imp 103 1477
spec 183 5 423
spec 1478 1 1479
mp 90 1480 423
mp 160 1481 423
mp 159 1476 1482
mp 177 1483 423
mp 1463 1464 1484
intro 1485
dne 1486
intro 1487
intro 1488
gen 1489
gen 1490
mp 188 1459 1491
intro 1492
mp 165 1447 423
= 205 94
imp 1495 76
all 1496
imp 1497 76
spec 1496 1 423
+ 204 5
= 1500 1
= 1 115
refl 117
law 1503
subst 1502 117 17 423 1504
subst 286 17 117 1505 430
= 1500 110
refl 5
law 1508
subst 333 5 166 423 1509
+ 189 443
+ 94 166
+ 109 6
= 1 1513
= 1513 1
+ 94 190
+ 189 5
+ 109 1517
= 1518 1
+ 189 95
+ 109 5
+ 189 1521
= 1522 190
= 110 971
spec 15 94 423
spec 1524 1 1525
refl 1520
law 1527
subst 1523 95 443 1526 1528
+ 109 190
+ 189 110
= 1530 1531
+ 206 8
+ 5 833
= 1533 1534
all 1535
spec 34 94 423
spec 1536 189 1537
spec 1532 1 1538
subst 1519 1520 1511 1529 1539
= 1513 110
= 6 1
+ 1 189
spec 15 1 423
spec 14 189 1544
+ 5 189
= 1 1546
= 1546 1
+ 1 0
s 1549
+ 5 0
s 1551
= 1552 166
add0 1
law 1554
refl 1550
law 1556
subst 1553 1549 1 1555 1557
addS 1 0
law 1559
subst 1548 1550 166 1558 1560
refl 1543
law 1562
subst 1547 1543 166 1561 1563
subst 1542 1543 190 1545 1564
refl 1512
law 1566
subst 1541 166 190 1565 1567
subst 1515 1516 1511 1540 1568
subst 1514 1512 1511 1569 1567
+ 189 94
+ 1571 1
+ 189 109
+ 1573 5
= 1574 1
+ 1573 1
= 1576 1531
+ 1517 1
+ 189 8
= 1578 1579
all 1580
spec 23 189 423
spec 1581 94 1582
spec 1577 1 1583
subst 1575 1520 1511 1529 1584
= 1500 13
= 204 1
+ 94 189
spec 1524 189 1525
+ 109 189
= 1 1590
= 1590 1
+ 94 0
s 1593
+ 109 0
s 1595
= 1596 166
add0 94
law 1598
refl 1594
law 1600
subst 1597 1593 94 1599 1601
addS 94 0
law 1603
subst 1592 1594 227 1602 1604
refl 1588
law 1606
subst 1591 1588 227 1605 1607
subst 1587 1588 1571 1589 1608
refl 228
law 1610
subst 1586 227 1571 1609 1611
subst 1501 1572 1511 1585 1612
subst 1501 1511 1512 1570 1613
subst 1507 166 5 1510 1614
subst 1501 117 17 1506 1615
mp 317 1499 1616
intro 1617
mp 1498 423 1618
intro 1619
gen 1620
mp 169 1494 1621
intro 1622
dne 1623
mp 320 423 1624
intro 1625
= 94 1
= 94 95
= 1 1593
+ 17 0
add0 17
law 1631
refl 1630
law 1633
subst 1629 1630 17 1632 1634
subst 1628 0 1 1452 1635
subst 1627 25 5 423 1636
mp 37 423 1637
intro 1638
dne 1639
mp 320 423 1640
intro 1641
mp 165 1626 1642
intro 1643
dne 1644
mp 320 423 1645
intro 1646
gen 1647
mp 89 423 1648
intro 1649
dne 1650
intro 1651
intro 1652
gen 1653
gen 1654
mp 184 1493 1655
intro 1656
imp 159 76
= 8 141
imp 1659 76
all 1660
imp 1661 76
imp 1658 1662
all 1663
imp 179 1664
all 1665
imp 84 76
= 8 0
imp 1668 76
all 1669
imp 1670 76
imp 1667 1671
all 1672
ind 179
spec 84 1 423
mp 84 423 1675
intro 1676
dne 1677
intro 1678
gen 1679
mp 1673 1674 1680
= 25 227
imp 1682 76
all 1683
imp 1684 76
= 8 204
imp 1686 76
all 1687
imp 1688 76
spec 148 1 423
spec 147 17 1690
= 110 5
imp 1692 76
all 1693
imp 1694 76
imp 1695 76
imp 1696 863
spec 1697 1 423
imp 1695 816
spec 148 17 423
spec 1699 1 1700
mp 103 1701 423
subst 784 166 5 1510 1702
mp 320 423 1703
intro 1704
mp 1424 1698 1705
mp 1428 1691 1706
subst 1689 166 5 1510 1707
mp 1685 423 1708
intro 1709
gen 1710
mp 169 1494 1711
intro 1712
dne 1713
mp 1662 423 1714
intro 1715
= 8 227
imp 1717 76
all 1718
imp 1719 76
spec 84 6 423
subst 1720 0 1 1452 1721
mp 1662 423 1722
intro 1723
mp 165 1716 1724
intro 1725
dne 1726
intro 1727
gen 1728
intro 1729
gen 1730
mp 1666 1681 1731
mp 180 1657 1732
intro 1733
= 166 0
imp 1735 76
= 6 166
imp 1737 76
all 1738
imp 1739 76
imp 1736 1740
imp 171 1741
all 1742
= 0 0
imp 1744 76
= 0 166
imp 1746 76
all 1747
imp 1748 76
imp 1745 1749
ind 171
mp 1744 423 675
intro 1752
dne 1753
intro 1754
mp 1750 1751 1755
= 166 166
spec 1738 1 423
refl 166
law 1759
mp 1757 1758 1760
intro 1761
intro 1762
intro 1763
gen 1764
mp 1743 1756 1765
mp 172 1734 1766
intro 1767
mp 159 1476 423
spec 92 1 423
spec 91 5 1770
subst 333 5 1 423 1509
mp 733 1771 1772
mp 177 1769 1773
mp 1463 1464 1774
intro 1775
intro 1776
gen 1777
gen 1778
mp 163 1768 1779
intro 1780
nz 1
law 1782
+ 5 166
= 1784 1551
+ 1 6
= 1786 1549
= 6 0
imp 1787 1788
+ 1 141
= 1790 13
= 141 5
imp 1791 1792
all 1793
spec 46 166 423
spec 1794 0 1795
spec 1789 5 1796
+ 17 6
= 1798 1
+ 141 5
= 1800 1
= 1 1630
add0 5
law 1803
refl 1551
law 1805
subst 1802 1551 5 1804 1806
subst 1801 5 1551 1807 423
+ 189 13
= 1 1800
+ 189 17
+ 1811 5
= 1812 1
+ 189 18
= 1814 190
= 25 42
spec 15 5 423
spec 1816 1 1817
refl 1579
law 1819
subst 1815 8 13 1818 1820
+ 1811 1
+ 189 25
= 1822 1823
spec 1581 5 1582
spec 1824 1 1825
subst 1813 1579 1809 1821 1826
= 1800 13
= 141 1
spec 1816 189 1817
+ 17 189
= 1 1831
= 1831 1
s 1630
= 1834 166
refl 1552
law 1836
subst 1835 1551 5 1804 1837
addS 5 0
law 1839
subst 1833 1552 6 1838 1840
refl 1546
law 1842
subst 1832 1546 6 1841 1843
subst 1829 1546 1517 1830 1844
refl 7
law 1846
subst 1828 6 1517 1845 1847
subst 1801 1578 1809 1827 1848
subst 1810 7 1809 1849 1847
+ 5 190
+ 17 1517
= 1852 1
+ 17 190
= 1854 1823
+ 94 8
+ 5 95
= 1856 1857
all 1858
spec 34 5 423
spec 1859 189 1860
spec 1855 1 1861
subst 1853 1579 1809 1821 1862
= 1798 25
refl 1784
law 1865
subst 1864 166 190 1565 1866
subst 1799 1851 1809 1863 1867
subst 1799 1809 7 1850 1868
subst 1799 7 1551 1808 1869
mp 1785 1797 1870
mp 1735 1783 1871
mp 76 423 1872
intro 1873
gen 1874
mp 152 423 1875
intro 1876
dne 1877
intro 1878
gen 1879
mp 155 1781 1880
intro 1881
spec 852 1 423
+ 227 5
= 1884 166
= 1 117
refl 25
law 1887
subst 1886 25 5 423 1888
subst 333 5 25 1889 1509
= 1884 1
+ 189 42
s 25
s 117
= 1 1894
= 1894 1
+ 42 189
+ 5 94
+ 1898 189
= 1899 1
+ 1 1811
= 1851 1579
spec 34 1 423
spec 33 189 1903
spec 1902 17 1904
+ 1 1831
+ 5 1588
= 1907 8
= 95 443
spec 15 17 423
spec 1909 189 1910
refl 1906
law 1912
subst 1908 1831 1811 1911 1913
+ 1898 1
= 1915 1857
spec 23 1 423
spec 22 17 1917
spec 1916 189 1918
subst 1900 1906 1901 1914 1919
subst 1900 1901 1892 1905 1920
s 42
= 1 1899
+ 42 0
s 1924
+ 1898 0
s 1926
= 1927 166
add0 42
law 1929
refl 1925
law 1931
subst 1928 1924 42 1930 1932
addS 42 0
law 1934
subst 1900 1925 1922 1933 1935
refl 1897
law 1937
subst 1923 1897 1922 1936 1938
= 1894 166
spec 1909 1 1910
refl 1893
law 1942
subst 1940 25 42 1941 1943
subst 1896 1922 1897 1939 1944
subst 1896 1897 1892 1921 1945
subst 1895 1893 1892 1946 1943
+ 1571 5
= 1948 1
+ 189 117
= 1950 190
refl 1823
law 1952
subst 1951 25 42 1941 1953
= 1572 1520
spec 1581 17 1582
spec 1955 1 1956
subst 1949 1823 1892 1954 1957
= 1884 13
= 227 1
= 1 1588
= 1588 1
= 1594 166
refl 1834
law 1964
subst 1963 1630 17 1632 1965
addS 17 0
law 1967
subst 1962 1834 141 1966 1968
refl 1831
law 1970
subst 1961 1831 141 1969 1971
subst 1960 1831 1811 1911 1972
refl 142
law 1974
subst 1959 141 1811 1973 1975
subst 1891 1822 1892 1958 1976
subst 1891 1892 1893 1947 1977
subst 1885 25 5 1890 1978
mp 143 1883 1979
intro 1980
mp 854 423 1981
intro 1982
gen 1983
mp 89 423 1984
intro 1985
dne 1986
intro 1987
gen 1988
gen 1989
mp 149 1882 1990
intro 1991
* 206 94
+ 1993 1
= 1994 128
imp 1995 76
all 1996
imp 1997 76
* 394 109
+ 1999 1
= 2000 1993
imp 2001 76
all 2002
imp 2003 76
* 5 94
+ 2005 358
+ 1993 2006
= 2007 128
spec 2002 2006 423
* 17 109
+ 2010 57
+ 1999 2011
= 2012 1019
+ 206 5
+ 394 17
= 1 2015
refl 2014
law 2017
subst 2016 2014 109 423 2018
subst 406 109 2014 2019 986
* 2015 5
+ 2010 2021
+ 1999 2022
* 2015 1
= 2023 2024
= 1 1521
refl 95
law 2027
subst 2026 95 17 423 2028
subst 286 17 95 2029 430
= 2023 1
* 94 206
+ 2005 2032
+ 1048 2033
+ 57 2034
* 2014 95
* 2015 1521
= 1 2037
= 2037 1
+ 5 206
* 2040 443
+ 17 394
+ 5 109
* 2042 2043
= 2044 1
+ 57 2005
+ 1048 2032
+ 2046 2047
* 5 17
+ 2049 2010
* 5 394
* 109 394
+ 2051 2052
+ 2050 2053
= 2054 1
+ 2005 2047
+ 57 2056
+ 2010 2053
+ 2049 2058
+ 2049 1
= 2059 2060
+ 2051 1
+ 2010 2062
+ 2010 1
+ 2051 2064
= 2063 2065
+ 2032 8
+ 2032 1
+ 5 2068
= 2067 2069
all 2070
spec 34 2005 423
spec 2071 1048 2072
spec 2066 2032 2073
refl 2057
law 2075
subst 2061 2056 2034 2074 2076
+ 2050 1
+ 2049 2064
= 2078 2079
* 17 94
+ 2081 5
+ 2082 1
+ 2081 8
= 2083 2084
all 2085
spec 23 57 423
spec 2086 2005 2087
spec 2080 2047 2088
subst 2055 2057 2035 2077 2089
* 5 443
* 206 443
+ 2091 2092
* 17 2043
* 394 2043
+ 2094 2095
= 2096 1
+ 2046 2092
+ 2050 2095
= 2099 2078
= 2095 1
* 206 1
+ 2102 1993
+ 530 1999
= 2104 1
+ 1048 1993
+ 2051 1999
= 2107 2062
* 394 1
* 1 394
= 2109 2110
spec 59 206 423
spec 2111 94 2112
refl 2106
law 2114
subst 2108 1993 2032 2113 2115
+ 1 1999
= 2104 2117
spec 2111 1 2112
refl 2103
law 2120
subst 2118 2102 1048 2119 2121
subst 2105 2106 2047 2116 2122
* 394 8
+ 530 2109
= 2124 2125
* 515 8
* 515 1
+ 558 2128
= 2127 2129
all 2130
spec 67 206 423
spec 2131 1 2132
spec 2126 94 2133
subst 2101 2103 2047 2123 2134
refl 2098
law 2136
subst 2100 2092 2047 2135 2137
+ 1 2095
= 2096 2139
= 2094 1
+ 52 2005
+ 62 2010
+ 1 2010
= 2143 2144
* 1 17
= 63 2146
spec 59 5 423
spec 2147 1 2148
refl 2142
law 2150
subst 2145 52 57 2149 2151
* 94 8
+ 130 273
= 2153 2154
all 2155
spec 67 5 423
spec 2156 1 2157
spec 65 94 2158
subst 2141 2142 2046 2152 2159
refl 2093
law 2161
subst 2140 2091 2046 2160 2162
subst 2097 2098 2048 2138 2163
* 2042 1
+ 63 2109
= 2165 2166
* 117 1
+ 273 52
= 2168 2169
all 2170
spec 73 5 423
spec 2171 206 2172
spec 2167 443 2173
subst 2045 2093 2048 2164 2174
subst 2045 2048 2035 2090 2175
* 2040 95
* 2042 1521
= 2178 2165
refl 2177
law 2180
subst 2179 95 443 1526 2181
* 1 1521
= 2037 2183
+ 1 394
= 838 2185
spec 15 206 423
spec 2186 5 2187
refl 2036
law 2189
subst 2184 2014 2040 2188 2190
subst 2039 2177 2041 2182 2191
subst 2039 2041 2035 2176 2192
subst 2038 2036 2035 2193 2190
+ 1048 2005
+ 57 2195
+ 2032 2196
+ 2051 2010
+ 2049 2198
+ 2052 2199
= 2200 1
+ 2032 2195
+ 57 2202
+ 2052 2198
+ 2049 2204
= 2205 2060
= 2204 1
+ 2032 2005
+ 1048 2208
+ 2052 2010
+ 2051 2210
= 2211 2062
+ 2052 1
+ 1 2052
= 2213 2214
spec 15 2032 423
spec 2215 2005 2216
refl 2209
law 2218
subst 2212 2208 2033 2217 2219
+ 2052 2062
+ 2051 2213
= 2221 2222
* 206 515
+ 2224 8
+ 2224 1
+ 5 2226
= 2225 2227
all 2228
spec 34 2032 423
spec 2229 1048 2230
spec 2223 2005 2231
subst 2207 2209 2034 2220 2232
refl 2203
law 2234
subst 2206 2202 2034 2233 2235
+ 2052 2060
+ 2049 2213
= 2237 2238
spec 2229 57 2230
spec 2239 2195 2240
subst 2201 2203 2035 2236 2241
* 2014 1
+ 2005 2243
+ 2032 2244
+ 2052 2022
= 2246 2213
= 2022 1
+ 57 1048
+ 2005 2249
+ 2049 2051
+ 2010 2251
= 2252 1
+ 2005 1048
+ 57 2254
+ 2010 2051
+ 2049 2256
= 2257 2060
= 2064 2144
spec 15 2005 423
spec 2259 1048 2260
refl 2255
law 2262
subst 2258 2254 2195 2261 2263
+ 2010 2060
= 2265 2079
spec 2071 57 2072
spec 2266 1048 2267
subst 2253 2255 2196 2264 2268
= 2022 2064
= 2021 1
* 2040 1
* 2042 5
= 2273 1
+ 52 2102
+ 62 530
= 2276 1
+ 57 2102
+ 2049 530
= 2279 2060
refl 2278
law 2281
subst 2280 2102 1048 2119 2282
+ 1 530
= 2276 2284
refl 2275
law 2286
subst 2285 52 57 2149 2287
subst 2277 2278 2249 2283 2288
spec 2167 1 2173
subst 2274 2275 2249 2289 2290
= 2021 57
refl 2243
law 2293
subst 2292 2014 2040 2188 2294
subst 2271 2272 2249 2291 2295
refl 2244
law 2297
subst 2270 2243 2249 2296 2298
subst 2248 2250 2196 2269 2299
refl 2245
law 2301
subst 2247 2244 2196 2300 2302
+ 1 2022
= 2023 2304
+ 1993 2244
refl 2306
law 2307
subst 2305 1993 2032 2113 2308
subst 2031 2245 2197 2303 2309
subst 2031 2197 2035 2242 2310
subst 2031 2035 2036 2194 2311
subst 2025 95 17 2030 2312
subst 2013 2014 109 2020 2313
mp 2008 2009 2314
intro 2315
mp 2004 423 2316
intro 2317
gen 2318
mp 98 423 2319
intro 2320
dne 2321
mp 1998 423 2322
intro 2323
gen 2324
mp 113 423 2325
intro 2326
dne 2327
intro 2328
intro 2329
gen 2330
gen 2331
gen 2332
gen 2333
mp 140 1992 2334
intro 2335
+ 206 94
+ 2337 1
= 2338 115
imp 2339 76
all 2340
imp 2341 76
+ 394 109
+ 2343 1
= 2344 2337
imp 2345 76
all 2346
imp 2347 76
+ 2337 8
= 2349 115
spec 2346 8 423
+ 2343 18
= 2352 443
+ 2015 1
= 2352 2354
= 2352 1
+ 94 206
+ 5 2357
+ 1 2358
+ 2014 95
+ 2015 1521
= 1 2361
= 2361 1
+ 2040 443
+ 2042 2043
= 2365 1
+ 1 2357
+ 5 2367
spec 1859 1 1860
spec 32 2357 2369
+ 206 443
+ 5 2371
+ 394 2043
+ 17 2373
= 2374 25
= 2373 1
+ 1 2337
+ 5 2343
= 2378 8
spec 2186 94 2187
refl 2377
law 2381
subst 2379 2337 2357 2380 2382
+ 394 8
+ 5 838
= 2384 2385
+ 515 8
+ 515 1
+ 5 2388
= 2387 2389
all 2390
spec 34 206 423
spec 2391 1 2392
spec 2386 94 2393
subst 2376 2377 2367 2383 2394
refl 2372
law 2396
subst 2375 2371 2367 2395 2397
+ 2042 1
+ 17 838
= 2399 2400
+ 117 1
= 2402 1856
all 2403
spec 23 5 423
spec 2404 206 2405
spec 2401 443 2406
subst 2366 2372 2368 2398 2407
subst 2366 2368 2359 2370 2408
+ 2040 95
+ 2042 1521
= 2411 2399
refl 2410
law 2413
subst 2412 95 443 1526 2414
+ 1 1521
= 2361 2416
refl 2360
law 2418
subst 2417 2014 2040 2188 2419
subst 2363 2410 2364 2415 2420
subst 2363 2364 2359 2409 2421
subst 2362 2360 2359 2422 2419
+ 2357 13
+ 109 394
+ 5 17
+ 2425 2426
= 2427 1
+ 1 2040
+ 94 2429
+ 5 2042
+ 109 2431
= 2432 1
+ 94 2040
+ 1 2434
+ 109 2042
+ 5 2436
= 2437 8
+ 109 25
+ 17 110
= 2439 2440
spec 1536 5 1537
spec 2441 206 2442
refl 2435
law 2444
subst 2438 2434 2358 2443 2445
+ 109 8
+ 5 110
= 2447 2448
spec 1536 1 1537
spec 2449 2040 2450
subst 2433 2435 2359 2446 2451
+ 206 13
+ 94 2453
+ 394 2426
+ 109 2455
= 2456 110
= 2455 1
+ 1 2014
+ 5 2015
= 2460 8
refl 2459
law 2462
subst 2461 2014 2040 2188 2463
spec 2386 5 2393
subst 2458 2459 2429 2464 2465
refl 2454
law 2467
subst 2457 2453 2429 2466 2468
+ 2425 1
+ 109 838
= 2470 2471
+ 2014 1
= 2473 1533
all 2474
spec 23 94 423
spec 2475 206 2476
spec 2472 13 2477
subst 2428 2454 2430 2469 2478
subst 2428 2430 2359 2452 2479
+ 2357 8
+ 2425 18
= 2482 2470
refl 2481
law 2484
subst 2483 8 13 1818 2485
+ 1 18
= 2352 2487
refl 2349
law 2489
subst 2488 2337 2357 2380 2490
subst 2356 2481 2424 2486 2491
subst 2356 2424 2359 2480 2492
subst 2356 2359 2360 2423 2493
subst 2355 95 17 2030 2494
subst 2353 2014 109 2020 2495
mp 2350 2351 2496
intro 2497
mp 2348 423 2498
intro 2499
gen 2500
mp 98 423 2501
intro 2502
dne 2503
mp 2342 423 2504
intro 2505
gen 2506
mp 113 423 2507
intro 2508
dne 2509
intro 2510
intro 2511
gen 2512
gen 2513
gen 2514
gen 2515
mp 127 2336 2516
intro 2517
= 110 17
imp 2519 76
all 2520
imp 2521 76
= 2447 17
spec 835 8 423
+ 206 18
= 2525 1
= 2525 13
+ 206 17
= 1 2528
refl 1521
law 2530
subst 2529 1521 94 423 2531
refl 94
law 2533
subst 371 94 1521 2532 2534
+ 1 2043
+ 1521 1
+ 2528 5
= 1 2538
= 2538 1
+ 2043 1
+ 17 206
+ 2542 5
= 2543 1
+ 5 971
spec 32 109 2369
+ 17 2014
= 2547 25
= 833 974
spec 15 109 423
spec 2549 1 2550
refl 2448
law 2552
subst 2548 110 971 2551 2553
+ 2542 1
+ 17 833
= 2555 2556
spec 2404 109 2405
spec 2557 1 2558
subst 2544 2448 2545 2554 2559
subst 2544 2545 2536 2546 2560
= 2538 13
spec 2549 5 2550
refl 2537
law 2564
subst 2562 1521 2043 2563 2565
subst 2540 2541 2536 2561 2566
subst 2539 2537 2536 2567 2565
+ 109 13
+ 206 2426
= 2570 1
+ 5 2528
= 2572 8
refl 2416
law 2574
subst 2573 1521 2043 2563 2575
all 2386
spec 34 109 423
spec 2577 1 2578
spec 1535 5 2579
subst 2571 2416 2536 2576 2580
= 2525 833
refl 2447
law 2583
subst 2582 8 13 1818 2584
subst 2526 2569 2536 2581 2585
subst 2526 2536 2537 2568 2586
subst 2527 1521 94 2535 2587
subst 2526 95 17 2030 2588
mp 2523 2524 2589
intro 2590
mp 837 423 2591
intro 2592
gen 2593
mp 98 423 2594
intro 2595
dne 2596
mp 2522 423 2597
intro 2598
gen 2599
mp 98 423 2600
intro 2601
dne 2602
intro 2603
intro 2604
gen 2605
gen 2606
gen 2607
mp 108 2518 2608
intro 2609
= 1551 1
spec 88 0 423
= 1630 1
subst 2613 5 1 423 1804
mp 2611 2612 2614
intro 2615
intro 2616
gen 2617
gen 2618
mp 93 2610 2619
intro 2620
spec 82 1 423
spec 3 1 423
mp 3 2622 2623
intro 2624
gen 2625
mp 85 2621 2626
intro 2627
= 1549 1
spec 77 0 423
mp 2629 2630 1555
intro 2631
gen 2632
mp 80 2628 2633
intro 2634
+ 94 17
* 2636 5
= 2637 1
* 1 18
* 5 2636
= 2640 1
+ 2146 57
+ 2005 2049
= 2643 1
+ 63 57
+ 130 2049
+ 130 1
= 2646 2647
spec 59 1 423
spec 58 5 2649
refl 2645
law 2651
subst 2648 57 52 2650 2652
+ 1 2049
= 2643 2654
spec 58 17 2649
refl 2642
law 2657
subst 2655 2146 63 2656 2658
subst 2644 2645 70 2653 2659
* 5 95
+ 2005 52
= 2661 2662
spec 67 1 423
spec 66 17 2664
spec 2663 5 2665
subst 2641 2642 70 2660 2666
* 2636 1
* 1 2636
= 2668 2669
spec 59 18 423
spec 2670 1 2671
subst 2638 2639 70 2667 2672
gen 2673
gen 2674
gen 2675
mp 74 2635 2676
intro 2677
* 17 1784
* 17 166
+ 62 2680
= 2679 2681
imp 65 2682
all 2683
* 5 1549
+ 52 434
= 2685 2686
ind 65
* 17 1551
= 2689 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2693 2694
= 1 438
refl 434
law 2697
subst 2696 434 0 446 2698
refl 2692
law 2700
subst 2695 0 434 2699 2701
= 1 2693
add0 52
law 2704
subst 2703 2692 52 2705 2701
subst 2691 2692 2686 2702 2706
= 2689 63
refl 2685
law 2709
subst 2708 1549 1 1555 2710
subst 2690 52 2686 2707 2711
mp 2687 2688 2712
* 94 1798
= 2714 1
* 17 9
s 18
* 94 2717
= 2718 1
+ 61 17
* 94 18
+ 2721 94
= 2722 1
+ 64 17
* 94 17
+ 2725 130
+ 2726 94
= 2727 1
+ 63 17
+ 62 2729
+ 130 94
+ 2725 2731
+ 2725 1
= 2732 2733
* 94 6
= 1 2735
mulS 17 1
law 2737
refl 2680
law 2739
subst 2736 2680 2729 2738 2740
refl 2730
law 2742
subst 2734 2729 2680 2741 2743
+ 2726 1
+ 2725 2647
= 2745 2746
+ 233 5
+ 2748 1
+ 233 8
= 2749 2750
all 2751
spec 23 62 423
spec 2752 63 2753
spec 2747 17 2754
subst 2728 2730 2681 2744 2755
= 2722 443
refl 2720
law 2758
subst 2757 61 64 423 2759
subst 2723 2724 2681 2756 2760
mulS 17 8
law 2762
subst 2719 2720 2681 2761 2763
= 2714 273
addS 5 1
law 2766
refl 2679
law 2768
subst 2765 1784 9 2767 2769
subst 2715 2716 2681 2764 2770
intro 2771
gen 2772
mp 2684 2713 2773
gen 2774
gen 2775
mp 68 2678 2776
intro 2777
* 5 166
* 166 5
= 2779 2780
imp 58 2781
all 2782
* 1 0
= 2784 48
ind 58
= 434 1
* 0 5
= 1 2788
spec 49 1 423
refl 48
law 2791
subst 2789 48 0 2790 2792
mul0 1
law 2794
subst 2787 0 48 2793 2795
mp 2785 2786 2796
* 17 6
= 2798 1
+ 52 5
+ 62 17
= 2801 1
+ 57 5
* 6 17
= 1 2804
spec 55 1 423
spec 54 5 2806
refl 2780
law 2808
subst 2805 2780 2803 2807 2809
= 2801 42
refl 2800
law 2812
subst 2811 52 57 423 2813
subst 2802 2803 2780 2810 2814
mulS 5 1
law 2816
subst 2799 2800 2780 2815 2817
intro 2818
gen 2819
mp 2783 2797 2820
gen 2821
mp 60 2778 2822
intro 2823
* 6 166
+ 2779 166
= 2825 2826
imp 54 2827
all 2828
* 166 0
+ 2784 0
= 2830 2831
ind 54
* 6 0
= 2834 1
+ 434 0
= 1 2836
add0 2784
law 2838
refl 2831
law 2840
subst 2837 2831 2784 2839 2841
= 1 434
refl 2784
law 2844
subst 2843 2784 0 2795 2845
subst 666 2784 2831 2842 2846
mul0 166
law 2848
subst 2835 0 2831 2847 2849
mp 2832 2833 2850
* 141 6
= 2852 1
+ 51 6
+ 871 141
= 2855 1
+ 53 6
+ 62 5
+ 2858 141
= 2859 1
+ 53 5
s 2861
+ 2858 17
s 2863
= 2864 1
+ 2800 1
s 2866
+ 2801 5
s 2868
= 2869 1
+ 2800 166
+ 2801 6
= 2872 1786
= 1 2798
refl 2779
law 2875
subst 2874 2779 2800 2817 2876
refl 2871
law 2878
subst 2873 2800 2779 2877 2879
= 1 2872
addS 2800 1
law 2882
subst 2881 2871 2867 2883 2879
subst 2870 2871 2826 2880 2884
= 2864 166
+ 2858 1
+ 2694 5
= 2887 2888
+ 2725 5
+ 2890 1
+ 2733 5
= 2891 2892
all 2893
spec 29 52 423
spec 2894 1 2895
spec 2889 5 2896
refl 2862
law 2898
subst 2886 2861 2866 2897 2899
subst 2865 2867 2826 2885 2900
addS 53 5
law 2902
subst 2860 2862 2826 2901 2903
= 2855 1790
refl 2854
law 2906
subst 2905 51 53 423 2907
subst 2856 2857 2826 2904 2908
mulS 6 1
law 2910
subst 2853 2854 2826 2909 2911
intro 2912
gen 2913
mp 2829 2851 2914
gen 2915
mp 56 2824 2916
intro 2917
* 0 166
= 2919 0
imp 49 2920
all 2921
* 0 0
= 2923 0
ind 49
mul0 0
law 2926
mp 2924 2925 2927
* 0 6
= 2929 1
+ 48 0
+ 2788 0
= 2932 1
add0 48
law 2934
subst 2933 48 0 423 2935
mulS 0 1
law 2937
subst 2930 2931 0 2936 2938
intro 2939
gen 2940
mp 2922 2928 2941
mp 50 2918 2942
intro 2943
= 95 25
imp 2945 472
= 110 8
imp 2947 564
all 2948
spec 40 17 423
spec 2949 5 2950
spec 2946 1 2951
= 117 1
= 1898 1
spec 14 5 1544
subst 2954 13 8 2955 423
subst 2953 42 8 2956 1941
mp 36 2952 2957
intro 2958
gen 2959
gen 2960
gen 2961
mp 47 2944 2962
intro 2963
+ 17 166
= 2965 1784
imp 2966 37
imp 38 2967
all 2968
= 1551 1549
imp 2970 86
ind 38
subst 2613 1549 1 1555 423
subst 250 1551 1 2973 1807
intro 2974
mp 2971 2972 2975
= 1893 9
inj 25 8
law 2978
+ 94 6
= 2980 1
subst 2981 1784 9 2767 423
= 1 2980
addS 17 1
law 2984
refl 2965
law 2986
subst 2983 2965 1893 2985 2987
subst 1896 2965 9 2982 2988
mp 2977 2979 2989
mp 36 423 2990
intro 2991
intro 2992
gen 2993
mp 2969 2976 2994
gen 2995
gen 2996
mp 41 2964 2997
intro 2998
+ 94 18
= 3000 1
+ 2636 5
= 3002 1
+ 2426 1
+ 17 94
+ 3005 1
+ 17 95
= 3006 3007
spec 2404 17 2405
spec 3008 1 3009
= 3002 13
spec 1909 5 1910
refl 19
law 3013
subst 3011 18 2426 3012 3014
subst 3003 3004 31 3010 3015
= 1 3002
+ 2636 1
+ 94 25
= 3018 3019
= 2537 2447
all 3021
spec 23 17 423
spec 3022 5 3023
spec 3020 1 3024
subst 3017 19 20 3025 3014
subst 3001 19 31 3016 3026
gen 3027
gen 3028
gen 3029
mp 35 2999 3030
intro 3031
+ 17 13
+ 117 17
= 1 3034
spec 3022 1 3023
spec 2403 5 3036
refl 26
law 3038
subst 3035 26 3033 3037 3039
= 3000 95
refl 20
law 3042
subst 3041 8 13 1818 3043
subst 3001 3033 26 3040 3044
subst 3003 20 26 3045 3025
gen 3046
gen 3047
gen 3048
mp 30 3032 3049
intro 3050
+ 18 166
+ 17 1784
= 3052 3053
imp 21 3054
all 3055
+ 8 0
+ 5 1549
= 3057 3058
ind 21
+ 18 0
= 3061 1
= 18 25
= 1 1551
refl 1549
law 3065
subst 3064 1549 1 1555 3066
refl 8
law 3068
subst 3063 1 1549 3067 3069
add0 8
law 3071
subst 3062 8 3058 3070 3072
mp 3059 3060 3073
+ 2636 6
= 3075 1
s 19
s 3002
= 3078 1
s 20
s 3000
= 3081 1
+ 17 9
+ 94 2717
= 3084 95
= 1 1798
subst 3086 1784 9 2767 1866
refl 3083
law 3088
subst 3085 9 1784 3087 3089
= 1 3084
addS 17 8
law 3092
subst 3091 3083 3080 3093 3089
subst 3082 3083 3053 3090 3094
= 3078 166
refl 3077
law 3097
subst 3096 19 20 423 3098
subst 3079 3080 3053 3095 3099
addS 18 1
law 3101
subst 3076 3077 3053 3100 3102
intro 3103
gen 3104
mp 3056 3074 3105
gen 3106
gen 3107
mp 24 3051 3108
intro 3109
+ 166 5
= 1784 3111
imp 14 3112
all 3113
= 1549 2
ind 14
+ 0 5
= 1 3117
refl 2
law 3119
subst 3118 2 1 2623 3120
subst 2611 1 2 3121 1555
mp 3115 3116 3122
= 2717 1
s 13
+ 6 17
= 1 3126
spec 11 1 423
spec 10 5 3128
refl 3111
law 3130
subst 3127 3111 3125 3129 3131
= 2717 166
refl 9
law 3134
subst 3133 8 13 423 3135
subst 3124 3125 3111 3132 3136
subst 1799 9 3111 3137 2767
intro 3138
gen 3139
mp 3114 3123 3140
gen 3141
mp 16 3110 3142
intro 3143
+ 6 166
s 1784
= 3145 3146
imp 10 3147
all 3148
+ 166 0
= 3150 1550
ind 10
+ 6 0
= 3153 1
subst 1737 1 1549 3067 1760
add0 166
law 3156
subst 3154 166 1550 3155 3157
mp 3151 3152 3158
+ 141 6
= 3160 1
s 7
s 1800
= 3163 1
s 9
s 2717
= 3166 166
refl 3165
law 3168
subst 3167 9 1784 3087 3169
= 3163 166
refl 3162
law 3172
subst 3171 7 9 423 3173
subst 3164 3165 3146 3170 3174
addS 6 1
law 3176
subst 3161 3162 3146 3175 3177
intro 3178
gen 3179
mp 3149 3159 3180
gen 3181
mp 12 3144 3182
intro 3183
+ 0 166
= 3185 166
imp 3 3186
all 3187
+ 0 0
= 3189 0
ind 3
add0 0
law 3192
mp 3190 3191 3193
+ 0 6
= 3195 1
s 2
s 3117
= 3198 166
refl 3197
law 3200
subst 3199 2 1 423 3201
addS 0 1
law 3203
subst 3196 3197 166 3202 3204
intro 3205
gen 3206
mp 3188 3194 3207
mp 4 3184 3208"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0)))))) :=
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
