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
  peanis_table% "v n10
v n3
z
v n7
* 2 3
v n8
v n6
* 5 6
+ 4 7
+ 1 8
* 0 9
v n2
* 5 3
* 2 6
+ 12 13
+ 11 14
* 2 15
+ 10 16
v n9
v n1
v n5
* 2 20
v n4
* 5 22
+ 21 23
+ 19 24
* 18 25
v n0
* 5 20
* 2 22
+ 28 29
+ 27 30
* 2 31
+ 26 32
+ 17 33
* 2 1
* 0 11
+ 35 36
* 2 19
* 18 27
+ 38 39
+ 37 40
* 0 3
+ 42 13
* 18 20
+ 44 29
+ 43 45
* 5 46
* 0 6
+ 4 48
* 18 22
+ 21 50
+ 49 51
* 2 52
+ 47 53
+ 41 54
+ 34 55
* 2 9
* 0 15
+ 57 58
* 2 25
* 18 31
+ 60 61
+ 59 62
* 0 1
* 2 11
+ 64 65
* 18 19
* 2 27
+ 67 68
+ 66 69
* 2 46
* 5 52
+ 71 72
+ 70 73
+ 63 74
= 56 75
all 76
all 77
all 78
all 79
all 80
all 81
all 82
all 83
all 84
all 85
all 86"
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
* 0 1
= 36 0
all 37
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
* 50 1
* 17 40
= 57 58
all 59
all 60
all 61
v n11
v n4
v n8
* 0 65
v n9
v n7
* 67 68
+ 66 69
+ 64 70
* 63 71
v n3
* 67 65
* 0 68
+ 74 75
+ 73 76
* 0 77
+ 72 78
v n10
v n6
* 0 81
v n5
* 67 83
+ 82 84
+ 17 85
* 80 86
* 67 81
* 0 83
+ 88 89
+ 5 90
* 0 91
+ 87 92
+ 79 93
* 0 64
* 63 73
+ 95 96
* 0 17
* 80 5
+ 98 99
+ 97 100
* 63 65
+ 102 75
* 80 81
+ 104 89
+ 103 105
* 67 106
* 63 68
+ 66 108
* 80 83
+ 82 110
+ 109 111
* 0 112
+ 107 113
+ 101 114
+ 94 115
= 116 1
* 1 67
* 5 67
* 17 80
* 73 80
* 65 67
* 64 122
* 83 122
* 65 80
* 81 125
* 68 125
+ 126 127
+ 124 128
+ 123 129
+ 121 130
+ 120 131
+ 119 132
+ 118 133
* 65 81
+ 75 135
+ 73 136
* 0 137
* 65 68
+ 139 82
+ 17 140
* 80 141
+ 138 142
* 65 64
+ 89 144
+ 5 145
* 0 146
* 65 83
+ 148 95
+ 1 149
* 67 150
+ 147 151
+ 143 152
* 80 73
+ 154 98
* 67 5
+ 156 36
+ 155 157
* 80 68
+ 159 82
+ 84 95
+ 160 161
* 0 162
+ 75 104
* 67 64
+ 89 165
+ 164 166
* 65 167
+ 163 168
+ 158 169
+ 153 170
* 0 71
* 63 77
+ 172 173
* 0 86
* 80 91
+ 175 176
+ 174 177
* 63 64
* 0 73
+ 179 180
* 80 17
* 0 5
+ 182 183
+ 181 184
* 0 106
* 67 112
+ 186 187
+ 185 188
+ 178 189
= 1 190
= 190 1
+ 124 127
+ 120 193
+ 118 194
+ 123 126
+ 121 196
+ 119 197
+ 195 198
* 5 80
* 73 63
* 67 80
* 81 202
* 67 63
* 65 204
+ 203 205
+ 201 206
+ 200 207
* 64 63
* 83 202
* 68 204
+ 210 211
+ 209 212
+ 120 213
+ 208 214
= 215 1
+ 194 198
+ 118 217
+ 207 214
+ 200 219
+ 200 1
= 220 221
= 219 1
+ 119 131
+ 120 224
+ 120 1
+ 201 226
+ 201 1
+ 120 228
= 227 229
v n12
* 64 231
+ 232 8
+ 232 1
+ 5 234
= 233 235
all 236
hyp
spec 34 120 238
spec 237 119 239
spec 230 131 240
+ 193 198
+ 120 242
+ 206 214
+ 201 244
= 245 228
= 244 1
+ 123 128
+ 121 248
+ 119 249
+ 124 250
+ 211 205
+ 210 252
+ 209 253
+ 120 254
+ 203 255
= 256 1
+ 124 249
+ 119 258
+ 203 254
+ 120 260
= 261 226
= 260 1
+ 124 248
+ 121 264
+ 203 253
+ 209 266
+ 209 1
= 267 268
+ 210 1
+ 203 270
+ 203 1
+ 210 272
= 271 273
* 80 63
* 68 275
+ 276 8
+ 276 1
+ 5 278
= 277 279
all 280
spec 34 124 238
spec 281 123 282
spec 274 128 283
refl 265
law 285
subst 269 264 130 284 286
+ 203 268
+ 209 272
= 288 289
spec 281 121 282
spec 290 248 291
subst 263 265 131 287 292
refl 259
law 294
subst 262 258 131 293 295
+ 203 226
+ 120 272
= 297 298
spec 281 119 282
spec 299 249 300
subst 257 259 224 296 301
+ 127 198
+ 124 303
+ 205 214
+ 203 305
= 306 272
= 305 1
+ 127 197
+ 119 309
+ 205 213
+ 120 311
= 312 226
= 311 1
+ 127 196
+ 121 315
+ 205 212
+ 209 317
= 318 268
= 317 1
+ 127 126
+ 123 321
+ 205 211
+ 210 323
= 324 270
+ 205 1
+ 1 205
= 326 327
spec 15 127 238
spec 328 126 329
refl 322
law 331
subst 325 321 128 330 332
+ 205 270
+ 210 326
= 334 335
* 80 231
* 67 337
+ 338 8
+ 338 1
+ 5 340
= 339 341
all 342
spec 34 127 238
spec 343 123 344
spec 336 126 345
subst 320 322 248 333 346
refl 316
law 348
subst 319 315 248 347 349
+ 205 268
+ 209 326
= 351 352
spec 343 121 344
spec 353 196 354
subst 314 316 249 350 355
refl 310
law 357
subst 313 309 249 356 358
+ 205 226
+ 120 326
= 360 361
spec 343 119 344
spec 362 197 363
subst 308 310 250 359 364
refl 304
law 366
subst 307 303 250 365 367
+ 206 1
+ 203 326
= 369 370
+ 276 5
+ 372 1
= 373 277
all 374
spec 23 124 238
spec 375 127 376
spec 371 198 377
subst 247 304 251 368 378
subst 247 251 224 302 379
refl 243
law 381
subst 246 242 224 380 382
+ 207 1
+ 201 369
= 384 385
+ 232 5
+ 387 1
= 388 233
all 389
spec 23 120 238
spec 390 193 391
spec 386 198 392
subst 223 243 225 383 393
subst 223 225 133 241 394
refl 218
law 396
subst 222 217 133 395 397
+ 208 1
+ 200 384
= 399 400
* 17 63
+ 402 5
+ 403 1
+ 402 8
= 404 405
all 406
spec 23 118 238
spec 407 194 408
spec 401 198 409
subst 216 218 134 398 410
+ 195 170
+ 208 189
= 413 399
= 189 1
+ 119 121
+ 416 196
+ 120 209
+ 418 1
+ 120 268
= 419 420
+ 201 5
+ 422 1
+ 201 8
= 423 424
all 425
spec 23 119 238
spec 426 121 427
spec 421 196 428
+ 416 169
+ 418 188
= 431 419
= 188 1
+ 0 196
spec 3 196 238
+ 0 168
+ 0 187
= 437 2
= 187 1
* 64 67
* 81 80
+ 440 441
* 65 442
* 83 80
* 68 63
+ 444 445
* 67 446
= 447 1
* 65 440
* 65 441
+ 449 450
* 67 444
* 67 445
+ 452 453
= 454 1
+ 123 450
+ 210 453
= 457 270
= 453 1
* 81 65
* 460 80
* 68 67
* 462 1
* 67 1
* 68 464
= 463 465
* 65 5
* 467 1
* 65 40
= 468 469
all 470
spec 61 81 238
spec 471 65 472
spec 466 80 473
* 135 80
* 69 63
* 1 63
= 476 477
= 464 118
spec 47 65 238
spec 479 81 480
refl 475
law 482
subst 478 135 460 481 483
= 1 476
* 69 1
* 68 1
* 67 487
= 486 488
* 99 1
* 80 40
= 490 491
all 492
spec 61 65 238
spec 493 81 494
spec 489 80 495
subst 485 475 450 496 483
subst 459 475 461 484 497
subst 459 461 126 474 498
refl 456
law 500
subst 458 450 126 499 501
+ 1 453
= 454 503
= 452 1
* 64 65
* 506 67
* 83 67
* 508 1
* 83 464
= 509 510
* 81 5
* 512 1
* 81 40
= 513 514
all 515
spec 61 64 238
spec 516 65 517
spec 511 67 518
* 144 67
* 84 80
* 1 80
= 521 522
spec 479 64 480
refl 520
law 525
subst 523 144 506 524 526
= 1 521
* 84 1
* 83 1
* 67 530
= 529 531
spec 493 64 494
spec 532 67 533
subst 528 520 449 534 526
subst 505 520 507 527 535
subst 505 507 123 519 536
refl 451
law 538
subst 504 449 123 537 539
subst 455 456 196 502 540
+ 444 1
* 67 542
+ 452 464
= 543 544
* 80 8
* 80 1
+ 99 547
= 546 548
all 549
spec 55 65 238
spec 550 440 551
spec 545 441 552
subst 448 451 196 541 553
= 187 464
= 112 1
+ 441 440
+ 445 1
+ 1 445
= 558 559
spec 15 441 238
spec 560 440 561
+ 441 166
+ 445 111
= 564 558
= 111 1
+ 0 440
spec 3 440 238
+ 0 165
+ 0 110
= 570 2
= 547 522
spec 47 67 238
spec 572 64 573
refl 569
law 575
subst 571 165 440 574 576
+ 1 110
= 111 578
spec 37 83 238
refl 166
law 581
subst 579 89 0 580 582
subst 566 569 567 577 583
subst 566 567 440 568 584
refl 563
law 586
subst 565 166 440 585 587
+ 1 111
= 112 589
= 109 1
+ 0 441
spec 3 441 238
+ 0 104
+ 0 108
= 595 2
* 63 1
= 597 477
spec 47 80 238
spec 598 81 599
refl 594
law 601
subst 596 104 441 600 602
+ 1 108
= 109 604
spec 37 68 238
refl 164
law 607
subst 605 75 0 606 608
subst 591 594 592 603 609
subst 591 592 441 593 610
refl 167
law 612
subst 590 164 441 611 613
subst 556 563 557 588 614
subst 556 557 442 562 615
refl 168
law 617
subst 555 167 442 616 618
subst 439 443 196 554 619
refl 436
law 621
subst 438 168 196 620 622
+ 1 187
= 188 624
= 186 1
* 68 80
+ 508 627
* 0 628
spec 37 628 238
= 186 36
= 106 1
+ 627 508
* 65 63
+ 634 1
+ 1 634
= 635 636
spec 15 627 238
spec 637 508 638
+ 627 161
+ 634 105
= 641 635
= 105 1
+ 508 0
add0 508
law 645
+ 508 95
+ 441 89
+ 441 1
= 648 649
spec 37 64 238
refl 647
law 652
subst 650 95 0 651 653
+ 1 89
= 105 655
spec 572 83 573
refl 161
law 658
subst 656 84 508 657 659
subst 643 647 644 654 660
subst 643 644 508 646 661
refl 640
law 663
subst 642 161 508 662 664
+ 1 105
= 106 666
= 103 1
+ 627 0
add0 627
law 670
+ 627 82
+ 634 75
= 673 635
spec 37 81 238
refl 672
law 676
subst 674 82 0 675 677
+ 1 75
= 103 679
spec 598 68 599
refl 160
law 682
subst 680 159 627 681 683
subst 668 672 669 678 684
subst 668 669 627 671 685
refl 162
law 687
subst 667 160 627 686 688
subst 632 640 633 665 689
subst 632 633 628 639 690
refl 163
law 692
subst 631 162 628 691 693
subst 626 629 0 630 694
refl 169
law 696
subst 625 163 0 695 697
subst 433 436 434 623 698
subst 433 434 196 435 699
refl 430
law 701
subst 432 169 196 700 702
+ 1 188
= 189 704
= 185 1
+ 121 119
+ 1 209
= 268 708
spec 15 121 238
spec 709 119 710
+ 121 157
+ 209 184
= 713 268
= 184 1
+ 119 0
add0 119
law 717
+ 119 36
+ 120 183
= 720 226
spec 37 1 238
refl 719
law 723
subst 721 36 0 722 724
+ 1 183
= 184 726
spec 572 5 573
refl 157
law 729
subst 727 156 119 728 730
subst 715 719 716 725 731
subst 715 716 119 718 732
refl 712
law 734
subst 714 157 119 733 735
+ 1 184
= 185 737
= 181 1
+ 121 0
add0 121
law 741
+ 121 98
+ 209 180
= 744 268
spec 37 17 238
refl 743
law 747
subst 745 98 0 746 748
+ 1 180
= 181 750
spec 598 73 599
refl 155
law 753
subst 751 154 121 752 754
subst 739 743 740 749 755
subst 739 740 121 742 756
refl 158
law 758
subst 738 155 121 757 759
subst 706 712 707 736 760
subst 706 707 416 711 761
refl 170
law 763
subst 705 158 416 762 764
subst 415 430 417 703 765
subst 415 417 198 429 766
refl 412
law 768
subst 414 170 198 767 769
+ 1 189
= 190 771
= 178 1
+ 120 127
+ 118 124
+ 774 775
+ 201 205
+ 200 203
+ 777 778
= 779 1
+ 118 193
+ 120 781
+ 201 221
+ 200 228
= 783 784
spec 237 118 239
spec 785 193 786
+ 127 775
+ 120 788
+ 205 778
+ 201 790
= 791 228
= 790 1
+ 127 124
+ 118 794
+ 205 203
+ 200 796
= 797 221
spec 328 124 329
refl 795
law 800
subst 798 794 193 799 801
+ 205 221
+ 200 326
= 803 804
spec 343 118 344
spec 805 124 806
subst 793 795 781 802 807
refl 789
law 809
subst 792 788 781 808 810
+ 777 1
+ 201 326
= 812 813
spec 390 127 391
spec 814 775 815
subst 780 789 782 811 816
subst 780 782 195 787 817
+ 774 152
+ 777 177
= 820 812
= 177 1
+ 0 775
spec 3 775 238
+ 0 151
+ 0 176
= 826 2
= 176 1
* 83 65
+ 1 829
* 67 830
* 81 67
+ 5 832
* 80 833
= 834 1
* 67 829
+ 464 836
* 80 832
+ 99 838
= 839 1
+ 118 836
+ 200 838
= 842 221
= 838 1
* 83 74
* 80 67
* 81 846
* 81 1
= 847 848
spec 572 65 573
refl 845
law 851
subst 849 74 122 850 852
* 508 65
* 441 1
* 81 547
= 855 856
* 68 5
* 858 1
* 68 40
= 859 860
all 861
spec 61 83 238
spec 862 67 863
spec 857 65 864
* 84 65
* 104 67
= 867 118
refl 866
law 869
subst 868 84 508 657 870
= 1 867
* 104 1
* 80 848
= 873 874
* 63 5
* 876 1
* 63 40
= 877 878
all 879
spec 61 67 238
spec 880 83 881
spec 875 65 882
subst 872 866 836 883 870
subst 844 866 854 871 884
subst 844 854 845 865 885
subst 844 845 124 853 886
refl 841
law 888
subst 843 836 124 887 889
+ 1 838
= 839 891
spec 572 1 573
refl 837
law 894
subst 892 464 118 893 895
subst 840 841 775 890 896
* 63 8
+ 876 597
= 898 899
all 900
spec 55 67 238
spec 901 1 902
spec 549 829 903
subst 835 837 775 897 904
= 176 547
= 91 8
= 90 1
+ 829 0
add0 829
law 910
+ 829 95
+ 832 89
+ 832 1
= 913 914
refl 912
law 916
subst 915 95 0 651 917
= 90 655
spec 479 83 480
refl 149
law 921
subst 919 148 829 920 922
subst 908 912 909 918 923
subst 908 909 829 911 924
refl 150
law 926
subst 907 149 829 925 927
refl 151
law 929
subst 906 150 830 928 930
subst 828 831 775 905 931
refl 825
law 933
subst 827 151 775 932 934
+ 1 176
= 177 936
= 175 1
+ 5 506
* 0 939
spec 37 939 238
= 175 36
= 86 25
= 85 1
+ 0 506
spec 3 506 238
+ 0 144
+ 0 84
= 948 2
refl 947
law 950
subst 949 144 506 524 951
+ 1 84
= 85 953
refl 145
law 955
subst 954 89 0 580 956
subst 944 947 945 952 957
subst 944 945 506 946 958
refl 146
law 960
subst 943 145 506 959 961
refl 147
law 963
subst 942 146 939 962 964
subst 938 940 0 941 965
refl 152
law 967
subst 937 147 0 966 968
subst 822 825 823 935 969
subst 822 823 775 824 970
refl 819
law 972
subst 821 152 775 971 973
+ 1 177
= 178 975
= 174 1
+ 0 774
spec 3 774 238
+ 0 142
+ 0 173
= 981 2
= 173 1
* 68 65
+ 17 984
* 80 985
+ 73 122
* 63 987
= 988 1
* 80 984
+ 182 990
* 63 122
+ 96 992
= 993 1
+ 120 990
+ 201 992
= 996 228
= 992 1
* 80 65
* 68 999
* 63 67
* 65 1001
* 65 1
= 1002 1003
spec 598 65 599
refl 1000
law 1006
subst 1004 999 125 1005 1007
* 627 65
* 634 1
* 65 597
= 1010 1011
* 156 1
* 67 40
= 1013 1014
all 1015
spec 61 68 238
spec 1016 80 1017
spec 1012 65 1018
* 159 65
* 102 67
= 1021 118
refl 1020
law 1023
subst 1022 159 627 681 1024
= 1 1021
* 102 1
* 63 1003
= 1027 1028
* 231 5
* 1030 1
* 231 40
= 1031 1032
all 1033
spec 61 80 238
spec 1034 68 1035
spec 1029 65 1036
subst 1026 1020 990 1037 1024
subst 998 1020 1009 1025 1038
subst 998 1009 1000 1019 1039
subst 998 1000 127 1008 1040
refl 995
law 1042
subst 997 990 127 1041 1043
+ 1 992
= 993 1045
spec 598 17 599
refl 991
law 1048
subst 1046 182 120 1047 1049
subst 994 995 774 1044 1050
+ 73 1
* 63 1052
+ 96 597
= 1053 1054
* 231 8
* 231 1
+ 1030 1057
= 1056 1058
all 1059
spec 55 80 238
spec 1060 17 1061
spec 1055 984 1062
subst 989 991 774 1051 1063
= 173 597
= 77 1052
= 76 1
+ 984 0
add0 984
law 1069
+ 984 82
+ 122 75
+ 122 1
= 1072 1073
refl 1071
law 1075
subst 1074 82 0 675 1076
= 76 679
spec 479 68 480
refl 140
law 1080
subst 1078 139 984 1079 1081
subst 1067 1071 1068 1077 1082
subst 1067 1068 984 1070 1083
refl 141
law 1085
subst 1066 140 984 1084 1086
refl 142
law 1088
subst 1065 141 985 1087 1089
subst 983 986 774 1064 1090
refl 980
law 1092
subst 982 142 774 1091 1093
+ 1 173
= 174 1095
= 172 1
+ 73 460
* 0 1098
spec 37 1098 238
= 172 36
+ 64 1
= 71 1102
= 70 1
+ 0 460
spec 3 460 238
+ 0 135
+ 0 69
= 1108 2
refl 1107
law 1110
subst 1109 135 460 481 1111
+ 1 69
= 70 1113
refl 136
law 1115
subst 1114 75 0 606 1116
subst 1104 1107 1105 1112 1117
subst 1104 1105 460 1106 1118
refl 137
law 1120
subst 1103 136 460 1119 1121
refl 138
law 1123
subst 1101 137 1098 1122 1124
subst 1097 1099 0 1100 1125
refl 143
law 1127
subst 1096 138 0 1126 1128
subst 977 980 978 1094 1129
subst 977 978 774 979 1130
refl 153
law 1132
subst 976 143 774 1131 1133
subst 773 819 776 974 1134
subst 773 776 195 818 1135
refl 171
law 1137
subst 772 153 195 1136 1138
subst 192 412 199 770 1139
subst 192 199 134 411 1140
subst 191 171 134 1141 1138
+ 198 195
+ 214 208
= 1144 1
+ 118 132
+ 119 1146
+ 120 221
+ 200 226
= 1148 1149
+ 5 228
= 424 1151
all 1152
spec 34 119 238
spec 1153 118 1154
spec 1150 132 1155
+ 197 195
+ 119 1157
+ 213 208
+ 120 1159
= 1160 226
= 1159 1
+ 120 130
+ 118 1163
+ 121 1164
+ 203 252
+ 210 1166
+ 201 1167
+ 200 1168
+ 209 1169
= 1170 1
+ 121 1163
+ 118 1172
+ 209 1168
+ 200 1174
= 1175 221
+ 209 228
+ 201 268
= 1177 1178
* 83 231
+ 1180 8
+ 1180 1
+ 5 1182
= 1181 1183
all 1184
spec 34 121 238
spec 1185 120 1186
spec 1179 130 1187
refl 1173
law 1189
subst 1176 1172 132 1188 1190
+ 209 221
+ 200 268
= 1192 1193
spec 1185 118 1186
spec 1194 1163 1195
subst 1171 1173 1146 1191 1196
+ 196 195
+ 121 1198
+ 212 208
+ 209 1200
= 1201 268
= 1200 1
+ 120 129
+ 118 1204
+ 123 1205
+ 201 1166
+ 200 1207
+ 210 1208
= 1209 1
+ 123 1204
+ 118 1211
+ 210 1207
+ 200 1213
= 1214 221
+ 210 228
+ 201 270
= 1216 1217
* 81 275
+ 1219 8
+ 1219 1
+ 5 1221
= 1220 1222
all 1223
spec 34 123 238
spec 1224 120 1225
spec 1218 129 1226
refl 1212
law 1228
subst 1215 1211 1163 1227 1229
+ 210 221
+ 200 270
= 1231 1232
spec 1224 118 1225
spec 1233 1204 1234
subst 1210 1212 1164 1230 1235
+ 126 195
+ 123 1237
+ 211 208
+ 210 1239
= 1240 270
= 1239 1
+ 126 194
+ 118 1243
+ 211 207
+ 200 1245
= 1246 221
= 1245 1
+ 126 193
+ 120 1249
+ 211 206
+ 201 1251
= 1252 228
+ 211 272
+ 211 1
+ 203 1255
= 1254 1256
* 65 337
+ 1258 8
+ 1258 1
+ 5 1260
= 1259 1261
all 1262
spec 34 126 238
spec 1263 124 1264
spec 1257 127 1265
refl 1250
law 1267
subst 1253 1249 129 1266 1268
+ 211 228
+ 201 1255
= 1270 1271
spec 1263 120 1264
spec 1272 193 1273
subst 1248 1250 1204 1269 1274
refl 1244
law 1276
subst 1247 1243 1204 1275 1277
+ 211 221
+ 200 1255
= 1279 1280
spec 1263 118 1264
spec 1281 194 1282
subst 1242 1244 1205 1278 1283
refl 1238
law 1285
subst 1241 1237 1205 1284 1286
+ 212 1
+ 210 1255
= 1288 1289
+ 1219 5
+ 1291 1
= 1292 1220
all 1293
spec 23 123 238
spec 1294 126 1295
spec 1290 195 1296
subst 1203 1238 1206 1287 1297
subst 1203 1206 1164 1236 1298
refl 1199
law 1300
subst 1202 1198 1164 1299 1301
+ 213 1
+ 209 1288
= 1303 1304
+ 1180 5
+ 1306 1
= 1307 1181
all 1308
spec 23 121 238
spec 1309 196 1310
spec 1305 195 1311
subst 1162 1199 1165 1302 1312
subst 1162 1165 1146 1197 1313
refl 1158
law 1315
subst 1161 1157 1146 1314 1316
+ 214 1
+ 120 1303
= 1318 1319
spec 426 197 427
spec 1320 195 1321
subst 1145 1158 1147 1317 1322
subst 1145 1147 134 1156 1323
+ 180 182
+ 183 464
+ 1325 1326
* 65 162
* 0 167
+ 1328 1329
+ 1327 1330
+ 198 1331
+ 214 115
= 1333 1318
= 115 1
+ 118 120
+ 1336 193
+ 200 201
+ 1338 1
= 1339 784
spec 407 120 408
spec 1340 193 1341
+ 1336 1330
+ 1338 114
= 1344 1339
= 114 1
+ 193 0
add0 193
law 1348
+ 193 1329
+ 206 113
= 1351 369
= 113 1
* 0 442
spec 37 442 238
= 113 36
refl 1329
law 1357
subst 1356 167 442 616 1358
subst 1353 1354 0 1355 1359
refl 1350
law 1361
subst 1352 1329 0 1360 1362
+ 1 113
= 114 1364
= 107 1
* 65 628
+ 441 634
* 67 1368
= 1369 1
* 65 508
* 65 627
+ 1371 1372
* 67 441
* 67 634
+ 1374 1375
= 1376 1
+ 124 1372
+ 203 1375
= 1379 272
= 1375 1
* 984 80
* 122 1
* 65 464
= 1383 1384
spec 1016 65 1017
spec 1385 80 1386
* 139 80
* 74 63
= 1389 477
refl 1388
law 1391
subst 1390 139 984 1079 1392
= 1 1389
* 74 1
* 67 1003
= 1395 1396
spec 493 68 494
spec 1397 80 1398
subst 1394 1388 1372 1399 1392
subst 1381 1388 1382 1393 1400
subst 1381 1382 127 1387 1401
refl 1378
law 1403
subst 1380 1372 127 1402 1404
+ 1 1375
= 1376 1406
= 1374 1
* 829 67
* 832 1
* 81 464
= 1410 1411
spec 862 65 863
spec 1412 67 1413
* 148 67
* 88 80
= 1416 522
refl 1415
law 1418
subst 1417 148 829 920 1419
= 1 1416
* 88 1
* 67 848
= 1422 1423
spec 493 83 494
spec 1424 67 1425
subst 1421 1415 1371 1426 1419
subst 1408 1415 1409 1420 1427
subst 1408 1409 124 1414 1428
refl 1373
law 1430
subst 1407 1371 124 1429 1431
subst 1377 1378 193 1405 1432
* 67 649
+ 1374 464
= 1434 1435
spec 550 508 551
spec 1436 627 1437
subst 1370 1373 193 1433 1438
= 107 464
refl 1328
law 1441
subst 1440 162 628 691 1442
subst 1366 1367 193 1439 1443
refl 1330
law 1445
subst 1365 1328 193 1444 1446
subst 1346 1350 1347 1363 1447
subst 1346 1347 193 1349 1448
refl 1343
law 1450
subst 1345 1330 193 1449 1451
+ 1 114
= 115 1453
= 101 1
+ 120 118
+ 1 201
= 228 1457
spec 15 120 238
spec 1458 118 1459
+ 120 1326
+ 201 100
= 1462 228
= 100 1
+ 0 118
spec 3 118 238
+ 0 464
+ 0 99
= 1468 2
refl 1467
law 1470
subst 1469 464 118 893 1471
+ 1 99
= 100 1473
spec 37 5 238
refl 1326
law 1476
subst 1474 183 0 1475 1477
subst 1464 1467 1465 1472 1478
subst 1464 1465 118 1466 1479
refl 1461
law 1481
subst 1463 1326 118 1480 1482
+ 1 100
= 101 1484
= 97 1
+ 0 120
spec 3 120 238
+ 0 182
+ 0 96
= 1490 2
refl 1489
law 1492
subst 1491 182 120 1047 1493
+ 1 96
= 97 1495
spec 37 73 238
refl 1325
law 1498
subst 1496 180 0 1497 1499
subst 1486 1489 1487 1494 1500
subst 1486 1487 120 1488 1501
refl 1327
law 1503
subst 1485 1325 120 1502 1504
subst 1455 1461 1456 1483 1505
subst 1455 1456 1336 1460 1506
refl 1331
law 1508
subst 1454 1327 1336 1507 1509
subst 1335 1343 1337 1452 1510
subst 1335 1337 195 1342 1511
refl 1332
law 1513
subst 1334 1331 195 1512 1514
+ 1 115
= 116 1516
* 80 137
* 0 141
+ 1518 1519
* 67 146
* 0 150
+ 1521 1522
+ 1520 1523
= 94 1
+ 121 126
+ 119 123
+ 1526 1527
+ 209 211
+ 120 210
+ 1529 1530
= 1531 1
+ 119 196
+ 121 1533
+ 209 226
= 1535 420
spec 1185 119 1186
spec 1536 196 1537
+ 126 1527
+ 121 1539
+ 211 1530
+ 209 1541
= 1542 268
= 1541 1
+ 126 123
+ 119 1545
+ 211 210
+ 120 1547
= 1548 226
+ 1 211
= 1255 1550
spec 15 126 238
spec 1551 123 1552
refl 1546
law 1554
subst 1549 1545 196 1553 1555
+ 211 226
+ 120 1255
= 1557 1558
spec 1263 119 1264
spec 1559 123 1560
subst 1544 1546 1533 1556 1561
refl 1540
law 1563
subst 1543 1539 1533 1562 1564
+ 1529 1
+ 209 1255
= 1566 1567
spec 1309 126 1310
spec 1568 1527 1569
subst 1532 1540 1534 1565 1570
subst 1532 1534 198 1538 1571
+ 1526 1523
+ 1529 93
= 1574 1566
= 93 1
+ 1527 0
add0 1527
law 1578
+ 1527 1522
+ 1530 92
+ 1530 1
= 1581 1582
= 92 1
* 0 830
spec 37 830 238
= 92 36
refl 1522
law 1588
subst 1587 150 830 928 1589
subst 1584 1585 0 1586 1590
refl 1580
law 1592
subst 1583 1522 0 1591 1593
+ 1 92
= 93 1595
= 87 1
* 67 939
+ 17 508
* 80 1599
= 1600 1
* 67 506
+ 156 1602
* 80 508
+ 182 1604
= 1605 1
+ 119 1602
+ 120 1604
= 1608 226
= 1604 1
* 64 74
* 83 846
= 1612 530
refl 1611
law 1614
subst 1613 74 122 850 1615
* 440 65
* 444 1
* 83 547
= 1618 1619
spec 516 67 517
spec 1620 65 1621
* 165 65
* 110 67
= 1624 118
refl 1623
law 1626
subst 1625 165 440 574 1627
= 1 1624
* 110 1
* 80 530
= 1630 1631
spec 880 64 881
spec 1632 65 1633
subst 1629 1623 1602 1634 1627
subst 1610 1623 1617 1628 1635
subst 1610 1617 1611 1622 1636
subst 1610 1611 123 1616 1637
refl 1607
law 1639
subst 1609 1602 123 1638 1640
+ 1 1604
= 1605 1642
refl 1603
law 1644
subst 1643 156 119 728 1645
subst 1606 1607 1527 1641 1646
* 80 25
+ 182 547
= 1648 1649
spec 901 5 902
spec 1650 506 1651
subst 1601 1603 1527 1647 1652
= 87 547
refl 1521
law 1655
subst 1654 146 939 962 1656
subst 1597 1598 1527 1653 1657
refl 1523
law 1659
subst 1596 1521 1527 1658 1660
subst 1576 1580 1577 1594 1661
subst 1576 1577 1527 1579 1662
refl 1573
law 1664
subst 1575 1523 1527 1663 1665
+ 1 93
= 94 1667
= 79 1
+ 1526 0
add0 1526
law 1671
+ 1526 1519
+ 1529 78
= 1674 1566
= 78 1
* 0 985
spec 37 985 238
= 78 36
refl 1519
law 1680
subst 1679 141 985 1087 1681
subst 1676 1677 0 1678 1682
refl 1673
law 1684
subst 1675 1519 0 1683 1685
+ 1 78
= 79 1687
= 72 1
* 80 1098
+ 64 462
* 63 1691
= 1692 1
* 80 460
+ 154 1694
* 63 462
+ 179 1696
= 1697 1
+ 121 1694
+ 209 1696
= 1700 268
= 1696 1
* 81 999
* 68 1001
= 1704 487
refl 1703
law 1706
subst 1705 999 125 1005 1707
* 441 65
* 445 1
* 68 597
= 1710 1711
spec 471 80 472
spec 1712 65 1713
* 104 65
* 108 67
= 1716 118
refl 1715
law 1718
subst 1717 104 441 600 1719
= 1 1716
* 108 1
* 63 487
= 1722 1723
spec 1034 81 1035
spec 1724 65 1725
subst 1721 1715 1694 1726 1719
subst 1702 1715 1709 1720 1727
subst 1702 1709 1703 1714 1728
subst 1702 1703 126 1708 1729
refl 1699
law 1731
subst 1701 1694 126 1730 1732
+ 1 1696
= 1697 1734
refl 1695
law 1736
subst 1735 154 121 752 1737
subst 1698 1699 1526 1733 1738
* 63 1102
+ 179 597
= 1740 1741
spec 1060 73 1061
spec 1742 460 1743
subst 1693 1695 1526 1739 1744
= 72 597
refl 1518
law 1747
subst 1746 137 1098 1122 1748
subst 1689 1690 1526 1745 1749
refl 1520
law 1751
subst 1688 1518 1526 1750 1752
subst 1669 1673 1670 1686 1753
subst 1669 1670 1526 1672 1754
refl 1524
law 1756
subst 1668 1520 1526 1755 1757
subst 1525 1573 1528 1666 1758
subst 1525 1528 198 1572 1759
+ 1524 1331
refl 1761
law 1762
subst 1517 1524 198 1760 1763
subst 117 1332 1143 1515 1764
subst 117 1143 134 1324 1765
subst 117 134 171 1142 1766
gen 1767
gen 1768
gen 1769
gen 1770
gen 1771
gen 1772
gen 1773
gen 1774
gen 1775
gen 1776
gen 1777
intro 1778
s 1
* 50 1780
* 5 1780
* 17 1782
= 1781 1783
imp 59 1784
all 1785
* 40 0
* 1 0
* 5 1788
= 1787 1789
ind 59
* 50 0
= 1792 1
= 0 1
* 5 0
* 17 0
= 1796 51
= 1 1795
mul0 1
law 1799
refl 1788
law 1801
subst 1798 1788 0 1800 1802
refl 1795
law 1804
subst 1797 0 1788 1803 1805
= 1 1796
mul0 5
law 1808
subst 1807 1795 0 1809 1805
subst 1794 1795 1789 1806 1810
mul0 40
law 1812
subst 1793 0 1789 1811 1813
mp 1790 1791 1814
* 73 17
* 1816 6
= 1817 1
+ 57 50
* 1816 5
+ 1820 1816
= 1821 1
+ 58 50
* 73 50
+ 1824 1816
= 1825 1
+ 40 5
* 17 1827
+ 50 17
* 73 1829
* 73 1
= 1830 1831
* 17 6
= 1 1833
mulS 5 1
law 1835
refl 1782
law 1837
subst 1834 1782 1827 1836 1838
refl 1828
law 1840
subst 1832 1827 1782 1839 1841
= 1 1830
+ 50 1
* 73 1844
+ 1824 1831
= 1845 1846
* 64 8
* 64 5
* 64 1
+ 1849 1850
= 1848 1851
all 1852
spec 55 17 238
spec 1853 40 1854
spec 1847 5 1855
subst 1843 1828 1823 1856 1841
subst 1826 1828 1783 1842 1857
+ 1 1816
= 1821 1859
refl 1819
law 1861
subst 1860 57 58 238 1862
subst 1822 1823 1783 1858 1863
mulS 50 1
law 1865
subst 1818 1819 1783 1864 1866
intro 1867
gen 1868
mp 1786 1815 1869
gen 1870
gen 1871
mp 62 1779 1872
intro 1873
+ 5 1780
* 17 1875
* 17 1780
+ 50 1877
= 1876 1878
imp 53 1879
all 1880
+ 1 0
* 5 1882
+ 40 1795
= 1883 1884
ind 53
+ 5 0
* 17 1887
= 1888 1
= 50 1
+ 40 0
+ 50 0
= 1892 1844
refl 1891
law 1894
subst 1893 0 1795 1810 1895
= 1 1892
add0 40
law 1898
subst 1897 1891 40 1899 1895
subst 1890 1891 1884 1896 1900
= 1888 51
add0 1
law 1903
refl 1883
law 1905
subst 1902 1882 1 1904 1906
subst 1889 40 1884 1901 1907
mp 1885 1886 1908
+ 17 6
* 73 1910
= 1911 1
* 17 9
s 18
* 73 1914
= 1915 1
+ 49 17
* 73 18
+ 1918 73
= 1919 1
+ 52 17
* 73 5
+ 1816 1922
+ 1923 73
= 1924 1
+ 51 17
+ 50 1926
+ 1922 73
+ 1816 1928
+ 1816 1
= 1929 1930
* 73 6
= 1 1932
mulS 17 1
law 1934
refl 1877
law 1936
subst 1933 1877 1926 1935 1937
refl 1927
law 1939
subst 1931 1926 1877 1938 1940
+ 1923 1
+ 1922 1
+ 1816 1943
= 1942 1944
* 64 73
+ 1946 5
+ 1947 1
+ 1946 8
= 1948 1949
all 1950
spec 23 50 238
spec 1951 51 1952
spec 1945 17 1953
subst 1925 1927 1878 1941 1954
+ 1 73
= 1919 1956
refl 1917
law 1958
subst 1957 49 52 238 1959
subst 1920 1921 1878 1955 1960
mulS 17 8
law 1962
subst 1916 1917 1878 1961 1963
= 1911 1831
addS 5 1
law 1966
refl 1876
law 1968
subst 1965 1875 9 1967 1969
subst 1912 1913 1878 1964 1970
intro 1971
gen 1972
mp 1881 1909 1973
gen 1974
gen 1975
mp 56 1874 1976
intro 1977
* 1780 5
= 1782 1979
imp 46 1980
all 1981
= 1788 36
ind 46
= 1795 1
= 1 183
refl 36
law 1987
subst 1986 36 0 722 1988
subst 1985 0 36 1989 1800
mp 1983 1984 1990
= 1833 1
= 1829 1
+ 45 5
* 6 17
= 1 1995
spec 43 1 238
spec 42 5 1997
refl 1979
law 1999
subst 1996 1979 1994 1998 2000
+ 1 17
= 1829 2002
refl 1827
law 2004
subst 2003 40 45 238 2005
subst 1993 1994 1979 2001 2006
subst 1992 1827 1979 2007 1836
intro 2008
gen 2009
mp 1982 1991 2010
gen 2011
mp 48 1978 2012
intro 2013
* 6 1780
+ 1782 1780
= 2015 2016
imp 42 2017
all 2018
* 1780 0
+ 1788 0
= 2020 2021
ind 42
* 6 0
= 2024 1
+ 1795 0
= 1 2026
add0 1788
law 2028
refl 2021
law 2030
subst 2027 2021 1788 2029 2031
subst 1794 1788 2021 2032 1803
mul0 1780
law 2034
subst 2025 0 2021 2033 2035
mp 2022 2023 2036
s 17
* 2038 6
= 2039 1
+ 39 6
* 2038 5
+ 2042 2038
= 2043 1
+ 41 6
+ 50 5
+ 2046 2038
= 2047 1
+ 41 5
s 2049
+ 2046 17
s 2051
= 2052 1
+ 1827 1
s 2054
+ 1829 5
s 2056
= 2057 1
+ 1827 1780
+ 1829 6
+ 1 6
= 2060 2061
refl 2059
law 2063
subst 2062 1827 1782 1839 2064
= 1 2060
addS 1827 1
law 2067
subst 2066 2059 2055 2068 2064
subst 2058 2059 2016 2065 2069
= 2052 1780
+ 2046 1
+ 1844 5
= 2072 2073
+ 1816 5
+ 2075 1
+ 1930 5
= 2076 2077
all 2078
spec 29 40 238
spec 2079 1 2080
spec 2074 5 2081
refl 2050
law 2083
subst 2071 2049 2054 2082 2084
subst 2053 2055 2016 2070 2085
addS 41 5
law 2087
subst 2048 2050 2016 2086 2088
+ 1 2038
= 2043 2090
refl 2041
law 2092
subst 2091 39 41 238 2093
subst 2044 2045 2016 2089 2094
mulS 6 1
law 2096
subst 2040 2041 2016 2095 2097
intro 2098
gen 2099
mp 2019 2037 2100
gen 2101
mp 44 2014 2102
intro 2103
* 0 1780
= 2105 0
imp 37 2106
all 2107
* 0 0
= 2109 0
ind 37
mul0 0
law 2112
mp 2110 2111 2113
* 0 6
= 2115 1
+ 36 0
+ 183 0
= 2118 1
add0 36
law 2120
subst 2119 36 0 238 2121
mulS 0 1
law 2123
subst 2116 2117 0 2122 2124
intro 2125
gen 2126
mp 2108 2114 2127
mp 38 2104 2128
intro 2129
+ 73 18
= 2131 1
+ 73 17
+ 2133 5
= 2134 1
+ 5 17
+ 2136 1
+ 17 73
+ 2138 1
+ 17 1052
= 2139 2140
+ 73 5
+ 2142 1
+ 73 8
= 2143 2144
all 2145
spec 23 5 238
spec 2146 17 2147
spec 2141 1 2148
= 2134 13
= 1052 1956
spec 15 17 238
spec 2151 5 2152
refl 19
law 2154
subst 2150 18 2136 2153 2155
subst 2135 2137 31 2149 2156
= 1 2134
+ 2133 1
+ 73 25
= 2159 2160
+ 64 5
+ 2162 1
+ 64 8
= 2163 2164
all 2165
spec 23 17 238
spec 2166 5 2167
spec 2161 1 2168
subst 2158 19 20 2169 2155
subst 2132 19 31 2157 2170
gen 2171
gen 2172
gen 2173
mp 35 2130 2174
intro 2175
+ 17 13
+ 2142 17
= 1 2178
spec 2166 1 2167
spec 2145 5 2180
refl 26
law 2182
subst 2179 26 2177 2181 2183
= 2131 1052
= 25 2002
spec 15 5 238
spec 2186 1 2187
refl 20
law 2189
subst 2185 8 13 2188 2190
subst 2132 2177 26 2184 2191
subst 2135 20 26 2192 2169
gen 2193
gen 2194
gen 2195
mp 30 2176 2196
intro 2197
+ 18 1780
+ 17 1875
= 2199 2200
imp 21 2201
all 2202
+ 8 0
+ 5 1882
= 2204 2205
ind 21
+ 18 0
= 2208 1
= 18 25
= 1 1887
refl 1882
law 2212
subst 2211 1882 1 1904 2213
refl 8
law 2215
subst 2210 1 1882 2214 2216
add0 8
law 2218
subst 2209 8 2205 2217 2219
mp 2206 2207 2220
+ 2133 6
= 2222 1
s 19
s 2134
= 2225 1
s 20
s 2131
= 2228 1
+ 17 9
+ 73 1914
= 2231 1052
= 1 1910
refl 1875
law 2234
subst 2233 1875 9 1967 2235
refl 2230
law 2237
subst 2232 9 1875 2236 2238
= 1 2231
addS 17 8
law 2241
subst 2240 2230 2227 2242 2238
subst 2229 2230 2200 2239 2243
= 2225 1780
refl 2224
law 2246
subst 2245 19 20 238 2247
subst 2226 2227 2200 2244 2248
addS 18 1
law 2250
subst 2223 2224 2200 2249 2251
intro 2252
gen 2253
mp 2203 2221 2254
gen 2255
gen 2256
mp 24 2198 2257
intro 2258
+ 1780 5
= 1875 2260
imp 14 2261
all 2262
= 1882 2
ind 14
= 1887 1
+ 0 5
= 1 2267
spec 3 1 238
refl 2
law 2270
subst 2268 2 1 2269 2271
subst 2266 1 2 2272 1904
mp 2264 2265 2273
= 1910 1
= 1914 1
s 13
+ 6 17
= 1 2278
spec 11 1 238
spec 10 5 2280
refl 2260
law 2282
subst 2279 2260 2277 2281 2283
= 1914 1780
refl 9
law 2286
subst 2285 8 13 238 2287
subst 2276 2277 2260 2284 2288
subst 2275 9 2260 2289 1967
intro 2290
gen 2291
mp 2263 2274 2292
gen 2293
mp 16 2259 2294
intro 2295
+ 6 1780
s 1875
= 2297 2298
imp 10 2299
all 2300
+ 1780 0
s 1882
= 2302 2303
ind 10
+ 6 0
= 2306 1
= 6 1780
refl 1780
law 2309
subst 2308 1 1882 2214 2310
add0 1780
law 2312
subst 2307 1780 2303 2311 2313
mp 2304 2305 2314
+ 2038 6
= 2316 1
s 7
+ 2038 5
s 2319
= 2320 1
s 9
s 1914
= 2323 1780
refl 2322
law 2325
subst 2324 9 1875 2236 2326
= 2320 1780
refl 2318
law 2329
subst 2328 7 9 238 2330
subst 2321 2322 2298 2327 2331
addS 6 1
law 2333
subst 2317 2318 2298 2332 2334
intro 2335
gen 2336
mp 2301 2315 2337
gen 2338
mp 12 2296 2339
intro 2340
+ 0 1780
= 2342 1780
imp 3 2343
all 2344
+ 0 0
= 2346 0
ind 3
add0 0
law 2349
mp 2347 2348 2350
+ 0 6
= 2352 1
s 2
s 2267
= 2355 1780
refl 2354
law 2357
subst 2356 2 1 238 2358
addS 0 1
law 2360
subst 2353 2354 1780 2359 2361
intro 2362
gen 2363
mp 2345 2351 2364
mp 4 2341 2365"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((((n0 * (n7 + ((0 * n3) + (n2 * n4)))) + (0 * (n8 + ((n2 * n3) + (0 * n4))))) + ((n1 * (n9 + ((0 * n5) + (n2 * n6)))) + (0 * (n10 + ((n2 * n5) + (0 * n6)))))) + ((((0 * n7) + (n0 * n8)) + ((0 * n9) + (n1 * n10))) + ((n2 * (((n0 * n3) + (0 * n4)) + ((n1 * n5) + (0 * n6)))) + (0 * (((0 * n3) + (n0 * n4)) + ((0 * n5) + (n1 * n6))))))) = ((((0 * (n7 + ((0 * n3) + (n2 * n4)))) + (n0 * (n8 + ((n2 * n3) + (0 * n4))))) + ((0 * (n9 + ((0 * n5) + (n2 * n6)))) + (n1 * (n10 + ((n2 * n5) + (0 * n6)))))) + ((((n0 * n7) + (0 * n8)) + ((n1 * n9) + (0 * n10))) + ((0 * (((n0 * n3) + (0 * n4)) + ((n1 * n5) + (0 * n6)))) + (n2 * (((0 * n3) + (n0 * n4)) + ((0 * n5) + (n1 * n6))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((((n0 * (n7 + ((0 * n3) + (n2 * n4)))) + (0 * (n8 + ((n2 * n3) + (0 * n4))))) + ((n1 * (n9 + ((0 * n5) + (n2 * n6)))) + (0 * (n10 + ((n2 * n5) + (0 * n6)))))) + ((((0 * n7) + (n0 * n8)) + ((0 * n9) + (n1 * n10))) + ((n2 * (((n0 * n3) + (0 * n4)) + ((n1 * n5) + (0 * n6)))) + (0 * (((0 * n3) + (n0 * n4)) + ((0 * n5) + (n1 * n6))))))) = ((((0 * (n7 + ((0 * n3) + (n2 * n4)))) + (n0 * (n8 + ((n2 * n3) + (0 * n4))))) + ((0 * (n9 + ((0 * n5) + (n2 * n6)))) + (n1 * (n10 + ((n2 * n5) + (0 * n6)))))) + ((((n0 * n7) + (0 * n8)) + ((n1 * n9) + (0 * n10))) + ((0 * (((n0 * n3) + (0 * n4)) + ((n1 * n5) + (0 * n6)))) + (n2 * (((0 * n3) + (n0 * n4)) + ((0 * n5) + (n1 * n6))))))))))))))))))) :=
  exportedNegative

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
