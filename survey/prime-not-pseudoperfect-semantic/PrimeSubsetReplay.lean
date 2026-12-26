-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact PrimeSubsetReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PrimeSubsetKernel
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

end PrimeSubsetKernel



namespace PrimeSubsetKernel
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

end PrimeSubsetKernel



namespace PrimeSubsetKernel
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

end PrimeSubsetKernel



namespace PrimeSubsetKernel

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

end PrimeSubsetKernel



namespace PrimeSubsetKernel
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

end PrimeSubsetKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PrimeSubsetKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PrimeSubsetKernel.Term.var
  | "z" => some ``PrimeSubsetKernel.Term.zero
  | "s" => some ``PrimeSubsetKernel.Term.succ
  | "+" => some ``PrimeSubsetKernel.Term.add
  | "*" => some ``PrimeSubsetKernel.Term.mul
  | "bot" => some ``PrimeSubsetKernel.Form.bot
  | "=" => some ``PrimeSubsetKernel.Form.eq
  | "in" => some ``PrimeSubsetKernel.Form.mem
  | "imp" => some ``PrimeSubsetKernel.Form.imp
  | "all" => some ``PrimeSubsetKernel.Form.allN
  | "allS" => some ``PrimeSubsetKernel.Form.allS
  | "refl" => some ``PrimeSubsetKernel.Law.refl
  | "inj" => some ``PrimeSubsetKernel.Law.injective
  | "nz" => some ``PrimeSubsetKernel.Law.nonzero
  | "add0" => some ``PrimeSubsetKernel.Law.addZero
  | "addS" => some ``PrimeSubsetKernel.Law.addSucc
  | "mul0" => some ``PrimeSubsetKernel.Law.mulZero
  | "mulS" => some ``PrimeSubsetKernel.Law.mulSucc
  | "?" => some ``PrimeSubsetKernel.Proof.hole
  | "hyp" => some ``PrimeSubsetKernel.Proof.hyp
  | "law" => some ``PrimeSubsetKernel.Proof.law
  | "intro" => some ``PrimeSubsetKernel.Proof.intro
  | "mp" => some ``PrimeSubsetKernel.Proof.app
  | "dne" => some ``PrimeSubsetKernel.Proof.dne
  | "gen" => some ``PrimeSubsetKernel.Proof.genN
  | "genS" => some ``PrimeSubsetKernel.Proof.genS
  | "spec" => some ``PrimeSubsetKernel.Proof.specN
  | "specS" => some ``PrimeSubsetKernel.Proof.specS
  | "subst" => some ``PrimeSubsetKernel.Proof.subst
  | "ind" => some ``PrimeSubsetKernel.Proof.ind
  | "comp" => some ``PrimeSubsetKernel.Proof.comp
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

end PrimeSubsetKernel.Export



namespace PrimeSubsetMeta.Direct
open PrimeSubsetKernel Lean
set_option maxRecDepth 16384
set_option genInjectivity false

-- Only data constructors are recognized, never arbitrary computation/evaluation.
inductive Tag where
  | termVar | termZero | termSucc | termAdd | termMul
  | formBot | formEq | formMem | formImp | formAllN | formAllS
  | lawRefl | lawInjective | lawNonzero | lawAddZero | lawAddSucc | lawMulZero | lawMulSucc
  | proofHole | proofHyp | proofLaw | proofIntro | proofApp | proofDne | proofGenN | proofGenS
  | proofSpecN | proofSpecS | proofSubst | proofInd | proofComp
  deriving DecidableEq, Repr
def tagOf (n : Name) : Option Tag :=
  [(``Term.var,.termVar),(``Term.zero,.termZero),(``Term.succ,.termSucc),(``Term.add,.termAdd),(``Term.mul,.termMul),
    (``Form.bot,.formBot),(``Form.eq,.formEq),(``Form.mem,.formMem),(``Form.imp,.formImp),(``Form.allN,.formAllN),(``Form.allS,.formAllS),
    (``Law.refl,.lawRefl),(``Law.injective,.lawInjective),(``Law.nonzero,.lawNonzero),(``Law.addZero,.lawAddZero),(``Law.addSucc,.lawAddSucc),(``Law.mulZero,.lawMulZero),(``Law.mulSucc,.lawMulSucc),
    (``Proof.hole,.proofHole),(``Proof.hyp,.proofHyp),(``Proof.law,.proofLaw),(``Proof.intro,.proofIntro),(``Proof.app,.proofApp),(``Proof.dne,.proofDne),(``Proof.genN,.proofGenN),(``Proof.genS,.proofGenS),(``Proof.specN,.proofSpecN),(``Proof.specS,.proofSpecS),(``Proof.subst,.proofSubst),(``Proof.ind,.proofInd),(``Proof.comp,.proofComp)]
    |>.findSome? fun (k,t) => if k == n then some t else none

def arity : Tag → Nat
  | .termZero | .formBot | .proofHole | .proofHyp => 0
  | .termVar | .termSucc | .formAllN | .formAllS | .lawRefl | .lawNonzero
  | .lawAddZero | .lawMulZero | .proofLaw | .proofIntro | .proofDne | .proofGenN
  | .proofGenS | .proofInd | .proofComp => 1
  | .termAdd | .termMul | .formEq | .formMem | .formImp | .lawInjective
  | .lawAddSucc | .lawMulSucc => 2
  | .proofApp | .proofSpecN | .proofSpecS => 3
  | .proofSubst => 5

inductive Value where
  | nat (n : Nat)
  | term (t : PrimeSubsetKernel.Term)
  | form (p : Form)
  | law (l : Law)
  | proof (d : Proof)
  | pending (t : Tag) (args : List Value)

def construct : Tag → List Value → Option Value
  | .termVar,[.nat n] => some (.term (.var n))
  | .termZero,[] => some (.term .zero)
  | .termSucc,[.term a] => some (.term (.succ a))
  | .termAdd,[.term a,.term b] => some (.term (.add a b))
  | .termMul,[.term a,.term b] => some (.term (.mul a b))
  | .formBot,[] => some (.form .bot)
  | .formEq,[.term a,.term b] => some (.form (.eq a b))
  | .formMem,[.term a,.nat i] => some (.form (.mem a i))
  | .formImp,[.form a,.form b] => some (.form (.imp a b))
  | .formAllN,[.form p] => some (.form (.allN p))
  | .formAllS,[.form p] => some (.form (.allS p))
  | .lawRefl,[.term a] => some (.law (.refl a))
  | .lawInjective,[.term a,.term b] => some (.law (.injective a b))
  | .lawNonzero,[.term a] => some (.law (.nonzero a))
  | .lawAddZero,[.term a] => some (.law (.addZero a))
  | .lawAddSucc,[.term a,.term b] => some (.law (.addSucc a b))
  | .lawMulZero,[.term a] => some (.law (.mulZero a))
  | .lawMulSucc,[.term a,.term b] => some (.law (.mulSucc a b))
  | .proofHole,[] => some (.proof .hole)
  | .proofHyp,[] => some (.proof .hyp)
  | .proofLaw,[.law l] => some (.proof (.law l))
  | .proofIntro,[.proof d] => some (.proof (.intro d))
  | .proofApp,[.form a,.proof f,.proof x] => some (.proof (.app a f x))
  | .proofDne,[.proof d] => some (.proof (.dne d))
  | .proofGenN,[.proof d] => some (.proof (.genN d))
  | .proofGenS,[.proof d] => some (.proof (.genS d))
  | .proofSpecN,[.form p,.term t,.proof d] => some (.proof (.specN p t d))
  | .proofSpecS,[.form p,.nat i,.proof d] => some (.proof (.specS p i d))
  | .proofSubst,[.form p,.term a,.term b,.proof e,.proof d] => some (.proof (.subst p a b e d))
  | .proofInd,[.form p] => some (.proof (.ind p))
  | .proofComp,[.form p] => some (.proof (.comp p))
  | _,_ => none

def makeConst (t : Tag) : Option Value :=
  if arity t == 0 then construct t [] else some (.pending t [])

def apply : Value → Value → Option Value
  | .pending t as,a =>
    let args := as ++ [a]
    if args.length < arity t then some (.pending t args)
    else if args.length == arity t then construct t args else none
  | _,_ => none


abbrev DecodeM := StateM (Std.HashMap Expr (Option Value))

def decodeExpr : Expr → DecodeM (Option Value)
  | e => do
    let cache ← get
    if let some v := cache[e]? then return v
    let v ← match _he : e with
      | .const n us => pure (if us.isEmpty then (tagOf n).bind makeConst else none)
      | .app f a =>
        let fv ← decodeExpr f
        let av ← decodeExpr a
        pure (do apply (← fv) (← av))
      | .lit (.natVal n) => pure (some (.nat n))
      | _ => pure none
    modify (·.insert e v)
    return v
termination_by e => sizeOf e
decreasing_by
  all_goals
    simp_wf
    change _ < sizeOf e
    rw [_he]
    simp
    omega

def decode (e : Expr) : Option Value := (decodeExpr e).run' {}

def c (n : Name) (us : List Level := []) : Expr := .const n us
def a (n : Name) (xs : Array Expr) (us : List Level := []) : Expr := mkAppN (c n us) xs
def pa : Expr := c ``Theory.pa
def qNil : Expr := a ``List.nil #[c ``Form] [.zero]
def reflTrue : Expr := a ``Eq.refl #[c ``Bool,c ``Bool.true] [.succ .zero]
def deriveType (g p : Expr) : Expr := a ``Derives #[pa,g,p]

-- The emitter is an untrusted proof-term producer. Only the stock kernel
-- declaration gate below grants theorem acceptance.
abbrev M := StateT (Std.HashMap Expr Expr) Option

def intern (e : Expr) : M Expr := do
  let s ← get
  match s[e]? with
  | some old => return old
  | none => set (s.insert e e); return e

def cM (n : Name) (us : List Level := []) : M Expr := intern (.const n us)
def aM (n : Name) (xs : Array Expr) (us : List Level := []) : M Expr := do
  let f ← cM n us
  xs.foldlM (fun f x => intern (.app f x)) f
def natM (n : Nat) : M Expr := intern (.lit (.natVal n))

def termM : PrimeSubsetKernel.Term → M Expr
  | .var n => do aM ``PrimeSubsetKernel.Term.var #[← natM n]
  | .zero => cM ``PrimeSubsetKernel.Term.zero
  | .succ x => do aM ``PrimeSubsetKernel.Term.succ #[← termM x]
  | .add x y => do aM ``PrimeSubsetKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``PrimeSubsetKernel.Term.mul #[← termM x,← termM y]
def formM : Form → M Expr
  | .bot => cM ``Form.bot
  | .eq x y => do aM ``Form.eq #[← termM x,← termM y]
  | .mem x i => do aM ``Form.mem #[← termM x,← natM i]
  | .imp p q => do aM ``Form.imp #[← formM p,← formM q]
  | .allN p => do aM ``Form.allN #[← formM p]
  | .allS p => do aM ``Form.allS #[← formM p]
def lawM : Law → M Expr
  | .refl t => do aM ``Law.refl #[← termM t]
  | .injective x y => do aM ``Law.injective #[← termM x,← termM y]
  | .nonzero t => do aM ``Law.nonzero #[← termM t]
  | .addZero t => do aM ``Law.addZero #[← termM t]
  | .addSucc x y => do aM ``Law.addSucc #[← termM x,← termM y]
  | .mulZero t => do aM ``Law.mulZero #[← termM t]
  | .mulSucc x y => do aM ``Law.mulSucc #[← termM x,← termM y]

/-- Reify every certificate constructor exactly, using the same shared
expression representation as the direct emitter. -/
def proofM : Proof → M Expr
  | .hole => cM ``Proof.hole
  | .hyp => cM ``Proof.hyp
  | .law l => do aM ``Proof.law #[← lawM l]
  | .intro d => do aM ``Proof.intro #[← proofM d]
  | .app q f x => do aM ``Proof.app #[← formM q,← proofM f,← proofM x]
  | .dne d => do aM ``Proof.dne #[← proofM d]
  | .genN d => do aM ``Proof.genN #[← proofM d]
  | .genS d => do aM ``Proof.genS #[← proofM d]
  | .specN p t d => do aM ``Proof.specN #[← formM p,← termM t,← proofM d]
  | .specS p i d => do aM ``Proof.specS #[← formM p,← natM i,← proofM d]
  | .subst p a b e d => do aM ``Proof.subst #[← formM p,← termM a,← termM b,← proofM e,← proofM d]
  | .ind p => do aM ``Proof.ind #[← formM p]
  | .comp p => do aM ``Proof.comp #[← formM p]

def reifyInputs (p : Form) (d : Proof) : Option (Expr × Expr) := do
  let act : M (Expr × Expr) := do
    let pe ← formM p
    let de ← proofM d
    return (pe,de)
  let (pair,_) ← act.run {}
  return pair
/-- Keep exact contexts and all tail expressions shared. Membership traversal
never reconstructs lists or formula quotation. -/
structure Ctx where
  forms : List Form
  cells : List (Form × Expr × Expr)
  expr : Expr

def nilM : M Ctx := do
  let e ← aM ``List.nil #[← cM ``Form] [.zero]
  return ⟨[],[],e⟩
def consM (p : Form) (pe : Expr) (g : Ctx) : M Ctx := do
  let e ← aM ``List.cons #[← cM ``Form,pe,g.expr] [.zero]
  return ⟨p::g.forms,(p,pe,g.expr)::g.cells,e⟩
def ctxM : List Form → M Ctx
  | [] => nilM
  | p::ps => do consM p (← formM p) (← ctxM ps)

def memberM (p : Form) (pe : Expr) : List (Form × Expr × Expr) → M Expr
  | [] => failure
  | (q,qe,tail)::qs => do
    if p == q then
      aM ``List.Mem.head #[← cM ``Form,pe,tail] [.zero]
    else
      aM ``List.Mem.tail #[← cM ``Form,pe,qe,tail,← memberM p pe qs] [.zero]

def emitM (g : Ctx) (p : Form) (pe : Expr) :
    Proof → M Expr
  | .hole => failure
  | .hyp => do aM ``Derives.hyp #[pa,g.expr,pe,← memberM p pe g.cells]
  | .law l => do
    if p == l.claim then aM ``Derives.law #[pa,g.expr,← lawM l] else failure
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let re ← formM r
      let h ← emitM (← consM q qe g) r re d
      aM ``Derives.intro #[pa,qe,g.expr,re,reflTrue,h]
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let hf ← emitM g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let hx ← emitM g q qe x
      aM ``Derives.app #[pa,qe,g.expr,pe,reflTrue,hf,hx]
  | .dne d => do
    let q := p.neg.neg
    let h ← emitM g q (← formM q) d
    aM ``Derives.dne #[pa,g.expr,pe,h]
  | .genN d => do
    let .allN q := p | failure
    let qg := g.forms.map Form.upN
    let qe ← formM q
    let h ← emitM (← ctxM qg) q qe d
    aM ``Derives.genN #[pa,qe,g.expr,h]
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else do
      let qe ← formM q
      let h ← emitM g (.allN q) (← aM ``Form.allN #[qe]) d
      aM ``Derives.specN #[pa,qe,g.expr,← termM t,reflTrue,h]
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else do
      let eq := Form.eq x y
      let src := q.atN x
      let h₁ ← emitM g eq (← aM ``Form.eq #[← termM x,← termM y]) e
      let h₂ ← emitM g src (← formM src) d
      aM ``Derives.subst #[pa,g.expr,← termM x,← termM y,← formM q,reflTrue,h₁,h₂]
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      aM ``Derives.ind #[pa,g.expr,← formM q,reflTrue,reflTrue]
    else failure
  | .comp _ => failure

def run (p : Form) (d : Proof) : Option ((Expr × Expr) × Nat) := do
  let action : M (Expr × Expr) := do
    let pe ← formM p
    let g ← nilM
    let pr ← emitM g p pe d
    return (deriveType g.expr pe,pr)
  let (res,cache) ← action.run {}
  return (res,cache.size)

def readDataDef (env : Environment) (n ty : Name) : Except String (Expr × Value) := do
  let some (.defnInfo d) := env.find? n | throw s!"missing data definition {n}"
  if !d.levelParams.isEmpty || d.type != .const ty [] || d.safety != .safe then
    throw s!"not a safe monomorphic data definition {n}"
  let some v := decode d.value | throw s!"unsupported constructor data {n}"
  return (d.value,v)

/-- Build a closed direct PA proof for precisely the actual elaborated target
definition. Stock Kernel.isDefEq compares emitter type to actual target,
then official addDecl checks emitted proof value. The zero-axiom audit is
separate. No compiled Boolean result is used as a proof. -/
def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := readDataDef env target ``Form | throwError "direct verifier: malformed target data"
  let .ok (rawCert,.proof d) := readDataDef env cert ``Proof | throwError "direct verifier: malformed proof data"
  let some (targetData,certData) := reifyInputs p d | throwError "direct verifier: could not reify exact inputs"
  unless targetData == rawTarget && certData == rawCert do
    throwError "direct verifier: data roundtrip mismatch"
  let some ((ty,value),_) := run p d | throwError "direct verifier: no PA derivation"
  let expected := deriveType qNil (.const target [])
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "direct verifier: exact target type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "direct verifier: unexpected proof axiom"

end PrimeSubsetMeta.Direct

open PrimeSubsetKernel Lean
namespace PrimeSubsetMeta.Checked
open PrimeSubsetMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (PrimeSubsetKernel.decHyp p g) h

theorem lawOk (g : List Form) (l : Law) : check .pa g l.claim (.law l) = true := by
  unfold check
  exact decide_eq_true rfl

theorem introOk (g : List Form) (q p : Form) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa (q :: g) p d = true) :
    check .pa g (.imp q p) (.intro d) = true := both hq h

theorem appOk (g : List Form) (q p : Form) (f x : Proof)
    (hq : Theory.pa.permits q = true) (hf : check .pa g (.imp q p) f = true)
    (hx : check .pa g q x = true) :
    check .pa g p (.app q f x) = true := both (both hq hf) hx

theorem dneOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa g p.neg.neg d = true) : check .pa g p (.dne d) = true := h

theorem genOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa (g.map Form.upN) p d = true) : check .pa g (.allN p) (.genN d) = true := h

theorem specOk (g : List Form) (q : Form) (t : PrimeSubsetKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : PrimeSubsetKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PrimeSubsetMeta.Checked

namespace PrimeSubsetMeta.Checked
open PrimeSubsetKernel Lean Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- The certificate-specific checker proof producer. Returns the exact
constructor certificate alongside a proof of check pa g p cert = true. -/
def emit (g : Ctx) (p : Form) (pe : Expr) : Proof → M (Expr × Expr)
  | .hole => failure
  | .hyp => do
    let d ← cM ``Proof.hyp
    let h ← aM ``hypOk #[g.expr,pe,← memberM p pe g.cells]
    pure (d,h)
  | .law l => do
    if p != l.claim then failure else
      let le ← lawM l
      pure (← aM ``Proof.law #[le],← aM ``lawOk #[g.expr,le])
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let re ← formM r
      let (de,h) ← emit (← consM q qe g) r re d
      pure (← aM ``Proof.intro #[de],← aM ``introOk #[g.expr,qe,re,de,reflTrue,h])
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let (fe,hf) ← emit g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let (xe,hx) ← emit g q qe x
      pure (← aM ``Proof.app #[qe,fe,xe],← aM ``appOk #[g.expr,qe,pe,fe,xe,reflTrue,hf,hx])
  | .dne d => do
    let q := p.neg.neg
    let (de,h) ← emit g q (← formM q) d
    pure (← aM ``Proof.dne #[de],← aM ``dneOk #[g.expr,pe,de,h])
  | .genN d => do
    let .allN q := p | failure
    let qe ← formM q
    let (de,h) ← emit (← ctxM (g.forms.map Form.upN)) q qe d
    pure (← aM ``Proof.genN #[de],← aM ``genOk #[g.expr,qe,de,h])
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else
      let qe ← formM q
      let te ← termM t
      let (de,h) ← emit g (.allN q) (← aM ``Form.allN #[qe]) d
      pure (← aM ``Proof.specN #[qe,te,de],← aM ``specOk #[g.expr,qe,te,de,reflTrue,h])
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else
      let qe ← formM q
      let xe ← termM x
      let ye ← termM y
      let (ee,he) ← emit g (.eq x y) (← aM ``Form.eq #[xe,ye]) e
      let src := q.atN x
      let (de,hd) ← emit g src (← formM src) d
      pure (← aM ``Proof.subst #[qe,xe,ye,ee,de],← aM ``substOk #[g.expr,qe,xe,ye,ee,de,reflTrue,he,hd])
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      let qe ← formM q
      pure (← aM ``Proof.ind #[qe],← aM ``indOk #[g.expr,qe,reflTrue,reflTrue])
    else failure
  | .comp _ => failure

def checkedType (p d : Expr) : Expr :=
  a ``Eq #[c ``Bool, a ``accept #[pa,p,d],c ``Bool.true] [.succ .zero]

def run (p : Form) (d : Proof) : Option ((Expr × Expr × Expr) × Nat) := do
  if !(p.scoped 0 0) || !(Theory.pa.permits p) then failure else
    let action : M (Expr × Expr × Expr) := do
      let pe ← formM p
      let (de,h) ← emit (← nilM) p pe d
      return (pe,de,← aM ``acceptOk #[pe,de,reflTrue,reflTrue,h])
    let (res,cache) ← action.run {}
    return (res,cache.size)

def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := Direct.readDataDef env target ``Form | throwError "malformed target data"
  let .ok (rawCert,.proof d) := Direct.readDataDef env cert ``Proof | throwError "malformed cert data"
  let some ((te,de,value),_) := run p d | throwError "no certificate-specific proof"
  unless te == rawTarget && de == rawCert do throwError "exact constructor-data mismatch"
  let expected := checkedType (.const target []) (.const cert [])
  let ty := checkedType te de
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "certificate-specific type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "unexpected proof axiom"
end PrimeSubsetMeta.Checked



namespace PrimeSubsetReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PrimeSubsetKernel.Form :=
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
* 1 4
s 10
= 3 11
imp 12 6
all 13
imp 14 6
v n2
* 2 11
+ 17 0
= 16 18
imp 19 6
all 20
imp 21 6
imp 22 6
imp 15 23
imp 24 6
v n3
s 26
+ 27 2
v n6
= 28 29
imp 30 6
all 31
imp 32 6
s 16
+ 34 2
v n4
* 27 36
s 37
= 35 38
imp 39 6
all 40
imp 41 6
v n5
* 2 38
+ 44 16
= 43 45
imp 46 6
all 47
imp 48 6
imp 49 6
imp 42 50
imp 51 6
s 4
+ 53 2
s 27
* 55 36
s 56
= 54 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 4
= 43 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
= 3 26
imp 71 6
all 72
imp 73 6
* 26 2
= 75 29
imp 76 6
all 77
imp 78 6
imp 79 6
imp 74 80
imp 81 6
+ 4 16
= 2 83
imp 82 84
imp 82 6
= 2 4
imp 86 87
imp 88 6
imp 85 89
imp 90 6
imp 70 91
imp 52 92
imp 33 93
all 94
all 95
all 96
* 27 4
s 98
= 28 99
imp 100 6
all 101
imp 102 6
* 2 99
+ 104 26
= 16 105
imp 106 6
all 107
imp 108 6
imp 109 6
imp 103 110
imp 111 6
imp 112 6
imp 97 113
imp 114 6
imp 115 6
imp 25 116
imp 117 6
imp 118 6
all 119
imp 120 6
imp 121 6
all 122
imp 123 6
imp 124 6
imp 9 125
imp 126 6
imp 87 6
imp 84 6
imp 79 129
imp 130 6
imp 131 6
imp 74 132
imp 133 6
imp 128 134
imp 70 135
imp 52 136
imp 33 137
all 138
all 139
all 140
imp 141 113
imp 142 6
imp 143 6
imp 25 144
imp 145 6
imp 146 6
all 147
imp 148 6
imp 149 6
all 150
imp 151 6
imp 152 6
imp 9 153
imp 154 6
imp 127 155
all 156
s 1
+ 158 2
= 159 4
imp 160 6
all 161
imp 162 6
* 4 2
= 164 16
imp 165 6
all 166
imp 167 6
= 2 1
imp 169 6
imp 170 87
imp 168 171
all 172
imp 173 6
imp 163 174
imp 175 6
imp 155 6
imp 176 177
all 178
v n7
= 28 180
imp 181 6
all 182
imp 183 6
= 75 180
imp 185 6
all 186
imp 187 6
imp 188 6
imp 74 189
imp 190 6
imp 191 84
imp 191 6
imp 193 87
imp 194 6
imp 192 195
imp 196 6
imp 70 197
imp 52 198
imp 184 199
all 200
all 201
all 202
s 36
* 204 4
s 205
= 28 206
imp 207 6
all 208
imp 209 6
* 2 206
+ 211 26
= 16 212
imp 213 6
all 214
imp 215 6
imp 216 6
imp 210 217
imp 218 6
imp 219 6
imp 203 220
imp 221 6
imp 222 6
imp 25 223
imp 224 6
imp 225 6
all 226
imp 227 6
imp 228 6
all 229
imp 230 6
= 35 4
imp 232 6
all 233
imp 234 6
imp 235 6
imp 231 236
imp 237 6
imp 238 6
all 239
imp 240 6
imp 177 6
imp 241 242
imp 243 6
imp 244 6
imp 176 245
all 246
= 35 29
imp 248 6
all 249
imp 250 6
* 34 180
s 252
= 54 253
imp 254 6
all 255
imp 256 6
v n8
* 2 253
+ 259 4
= 258 260
imp 261 6
all 262
imp 263 6
imp 264 6
imp 257 265
imp 266 6
* 34 26
s 268
= 54 269
imp 270 6
all 271
imp 272 6
* 2 269
+ 274 4
= 36 275
imp 276 6
all 277
imp 278 6
imp 279 6
imp 273 280
imp 281 6
imp 267 282
imp 251 283
all 284
all 285
imp 286 6
imp 219 287
imp 288 6
imp 289 6
all 290
imp 291 6
imp 292 6
all 293
imp 294 6
all 295
all 296
all 297
all 298
imp 299 6
imp 247 300
imp 301 6
imp 302 6
imp 179 303
imp 304 6
imp 305 6
imp 157 306
imp 307 6"
noncomputable def certificate : PrimeSubsetKernel.Proof :=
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
s 112
+ 216 1
v n6
= 217 218
imp 219 89
all 220
imp 221 89
* 216 127
s 223
= 169 224
imp 225 89
all 226
imp 227 89
v n5
* 1 224
+ 230 17
= 229 231
imp 232 89
all 233
imp 234 89
imp 235 89
imp 228 236
imp 237 89
s 216
* 239 127
s 240
= 7 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 5
= 229 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
+ 51 1
= 255 112
imp 256 89
all 257
imp 258 89
* 112 1
= 260 218
imp 261 89
all 262
imp 263 89
imp 264 89
imp 259 265
imp 266 89
+ 5 17
= 1 268
imp 267 269
imp 267 89
= 1 5
imp 271 272
imp 273 89
imp 270 274
imp 275 89
imp 254 276
imp 238 277
imp 222 278
all 279
all 280
all 281
imp 272 89
imp 269 89
imp 264 284
imp 285 89
imp 286 89
imp 259 287
imp 288 89
imp 283 289
imp 254 290
imp 238 291
imp 222 292
all 293
all 294
all 295
imp 282 296
all 297
all 298
all 299
* 51 5
s 301
= 255 302
imp 303 89
all 304
imp 305 89
* 1 302
+ 307 0
= 17 308
imp 309 89
all 310
imp 311 89
imp 312 89
imp 306 313
imp 314 89
v n7
= 217 316
imp 317 89
all 318
imp 319 89
= 260 316
imp 321 89
all 322
imp 323 89
imp 324 89
imp 259 325
imp 326 89
imp 327 269
imp 327 89
imp 329 272
imp 330 89
imp 328 331
imp 332 89
imp 254 333
imp 238 334
imp 320 335
all 336
all 337
all 338
s 127
* 340 5
s 341
= 217 342
imp 343 89
all 344
imp 345 89
* 1 342
+ 347 112
= 17 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 346 353
imp 354 89
imp 355 89
imp 339 356
imp 357 89
imp 358 89
imp 315 359
imp 360 89
imp 361 89
all 362
imp 363 89
imp 364 89
all 365
imp 366 89
imp 324 284
imp 368 89
imp 369 89
imp 259 370
imp 371 89
imp 283 372
imp 254 373
imp 238 374
imp 320 375
all 376
all 377
all 378
imp 379 356
imp 380 89
imp 381 89
imp 315 382
imp 383 89
imp 384 89
all 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 367 390
all 391
all 392
= 255 5
imp 394 89
all 395
imp 396 89
* 216 5
s 398
= 217 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 112
= 17 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 412 89
imp 282 413
imp 414 89
imp 415 89
imp 315 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
imp 424 89
imp 397 425
imp 426 89
imp 296 413
imp 428 89
imp 429 89
imp 315 430
imp 431 89
imp 432 89
all 433
imp 434 89
imp 435 89
all 436
imp 437 89
imp 438 89
imp 397 439
imp 440 89
imp 427 441
all 442
= 7 17
imp 444 89
all 445
imp 446 89
imp 200 447
all 448
all 449
+ 340 1
s 229
= 451 452
imp 453 89
all 454
imp 455 89
+ 341 112
= 457 229
* 340 1
+ 459 17
= 460 229
imp 461 204
imp 458 462
imp 456 463
all 464
all 465
all 466
all 467
all 468
all 469
= 169 216
imp 471 89
all 472
imp 473 89
* 216 1
+ 475 17
= 476 127
imp 477 89
all 478
imp 479 89
imp 480 89
imp 474 481
imp 482 89
= 7 216
imp 484 89
all 485
imp 486 89
+ 475 5
= 488 127
imp 489 89
all 490
imp 491 89
imp 492 89
imp 487 493
imp 494 89
imp 495 104
imp 483 496
all 497
all 498
all 499
all 500
* 168 112
s 502
= 7 503
imp 504 89
all 505
imp 506 89
* 1 503
+ 508 5
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 507 514
imp 515 89
* 503 1
+ 517 5
= 518 127
imp 519 89
all 520
imp 521 89
imp 522 89
imp 507 523
imp 524 89
imp 516 525
all 526
all 527
all 528
all 529
= 7 224
imp 531 89
all 532
imp 533 89
+ 230 5
= 229 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 534 540
imp 541 89
imp 542 104
imp 238 543
all 544
all 545
all 546
all 547
all 548
= 255 6
imp 550 89
all 551
imp 552 89
all 553
= 488 17
imp 555 89
all 556
imp 557 89
imp 558 89
imp 487 559
imp 560 89
imp 561 89
all 562
imp 563 89
all 564
all 565
imp 525 516
all 567
all 568
all 569
all 570
imp 516 89
all 572
imp 573 89
all 574
all 575
all 576
s 51
+ 578 1
= 579 112
imp 580 89
all 581
imp 582 89
= 59 127
imp 584 89
all 585
imp 586 89
= 1 51
imp 588 89
= 1 112
imp 589 590
imp 587 591
all 592
imp 593 89
imp 583 594
imp 595 89
= 25 229
imp 597 89
all 598
imp 599 89
= 8 51
imp 601 89
all 602
imp 603 89
= 25 51
imp 605 89
all 606
imp 607 89
imp 608 191
imp 609 89
imp 604 610
imp 611 89
imp 516 612
imp 600 613
all 614
all 615
imp 296 616
imp 315 617
imp 596 618
all 619
all 620
all 621
= 579 17
imp 623 89
all 624
imp 625 89
= 59 112
imp 627 89
all 628
imp 629 89
= 1 17
imp 589 631
imp 630 632
all 633
imp 634 89
imp 626 635
imp 636 89
imp 390 604
imp 637 638
all 639
all 640
= 579 5
imp 642 89
all 643
imp 644 89
= 59 17
imp 646 89
all 647
imp 648 89
imp 589 272
imp 649 650
all 651
imp 652 89
imp 645 653
imp 654 89
imp 441 89
imp 655 656
all 657
imp 186 89
imp 367 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 656 89
imp 664 665
imp 666 89
imp 667 89
imp 655 668
all 669
= 255 17
imp 671 89
all 672
imp 673 89
= 255 69
imp 675 89
all 676
imp 677 89
imp 397 678
imp 674 679
all 680
all 681
= 260 17
imp 683 89
all 684
imp 685 89
= 260 69
imp 687 89
all 688
imp 689 89
imp 686 690
all 691
all 692
all 693
imp 173 108
all 695
all 696
= 25 69
imp 698 89
all 699
imp 700 89
imp 397 701
all 702
all 703
= 8 112
imp 705 89
all 706
imp 707 89
imp 708 649
imp 397 709
all 710
imp 121 89
imp 711 712
imp 713 89
imp 714 89
imp 397 715
imp 716 89
imp 717 89
all 718
imp 719 89
all 720
all 721
imp 397 197
all 723
* 5 5
* 5 725
s 726
= 58 727
imp 728 89
all 729
imp 730 89
imp 397 731
all 732
* 112 17
* 734 59
* 148 70
= 735 736
all 737
all 738
all 739
all 740
= 255 127
imp 742 89
all 743
imp 744 89
= 8 127
imp 746 89
all 747
imp 748 89
= 59 229
imp 750 89
all 751
imp 752 89
imp 749 753
imp 397 754
all 755
= 25 112
imp 757 89
all 758
imp 759 89
* 168 229
s 761
* 762 5
* 216 229
s 764
* 765 1
s 766
= 763 767
imp 768 89
all 769
imp 770 89
imp 771 89
all 772
imp 773 89
imp 447 774
imp 760 775
imp 756 776
imp 745 777
all 778
all 779
all 780
all 781
s 70
* 5 783
+ 784 1
* 17 785
s 786
s 69
* 788 783
= 787 789
all 790
all 791
all 792
imp 204 630
imp 397 794
all 795
= 7 112
imp 797 89
all 798
imp 799 89
* 6 127
s 801
* 802 1
* 224 17
s 804
= 803 805
imp 806 89
all 807
imp 808 89
imp 800 809
all 810
imp 811 89
all 812
imp 813 89
imp 796 814
imp 674 815
all 816
all 817
s 475
+ 734 5
* 819 820
+ 17 821
* 1 820
+ 823 17
* 824 216
+ 825 5
= 822 826
all 827
all 828
all 829
all 830
* 224 1
= 832 5
imp 833 89
all 834
imp 835 89
+ 229 5
= 837 231
imp 838 89
all 839
imp 840 89
imp 841 89
imp 228 842
imp 843 89
imp 836 844
imp 238 845
all 846
all 847
all 848
all 849
all 850
imp 708 587
imp 397 852
all 853
= 5 231
imp 855 89
all 856
imp 857 89
imp 858 89
imp 228 859
imp 860 89
= 169 229
imp 862 89
all 863
imp 864 89
* 168 218
s 866
= 7 867
imp 868 89
all 869
imp 870 89
* 1 867
+ 872 5
= 316 873
imp 874 89
all 875
imp 876 89
imp 877 89
imp 871 878
imp 879 89
= 112 873
imp 881 89
all 882
imp 883 89
imp 884 89
imp 871 885
imp 886 89
imp 880 887
imp 865 888
all 889
all 890
imp 891 89
imp 861 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 708 897
imp 854 898
imp 259 899
all 900
all 901
all 902
all 903
imp 516 749
all 905
all 906
all 907
all 908
= 128 5
imp 910 89
all 911
imp 912 89
* 168 127
s 914
= 7 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 5
= 112 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
imp 880 928
imp 865 929
all 930
all 931
imp 932 89
all 933
imp 934 89
imp 913 935
imp 711 936
imp 397 937
all 938
all 939
all 940
all 941
= 169 218
imp 943 89
all 944
imp 945 89
* 168 316
s 947
= 7 948
imp 949 89
all 950
imp 951 89
v n8
* 1 948
+ 954 5
= 953 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 952 960
imp 961 89
imp 962 516
imp 946 963
all 964
all 965
imp 966 89
imp 355 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
all 975
all 976
all 977
all 978
imp 979 89
imp 670 980
imp 981 89
imp 982 89
imp 658 983
imp 984 89
hyp
mp 443 986 986
mp 658 986 986
mp 670 986 986
mp 979 989 986
intro 990
mp 982 988 991
intro 992
mp 985 987 993
intro 994
intro 995
imp 749 649
imp 397 997
all 998
+ 229 17
+ 1000 1
= 1001 5
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 999 1006
imp 1007 89
imp 1008 89
imp 397 1009
imp 1010 89
imp 1011 89
all 1012
+ 218 112
+ 1014 1
= 1015 5
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 711 1020
imp 1021 89
imp 1022 89
imp 397 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
spec 721 113 986
spec 1028 5 1029
* 452 5
s 1031
= 451 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 127
= 17 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
= 169 316
imp 1046 89
all 1047
imp 1048 89
* 168 953
s 1050
= 7 1051
imp 1052 89
all 1053
imp 1054 89
v n9
* 1 1051
+ 1057 5
= 1056 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1055 1063
imp 1064 89
imp 1065 516
imp 1049 1066
all 1067
all 1068
imp 1069 89
imp 1045 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 962 928
imp 946 1079
all 1080
all 1081
imp 1082 89
all 1083
+ 229 1
= 1085 5
imp 1086 89
all 1087
imp 1088 89
= 8 229
imp 1090 89
all 1091
imp 1092 89
imp 1093 649
imp 397 1094
all 1095
+ 218 1
= 1097 5
imp 1098 89
all 1099
imp 1100 89
imp 1065 928
imp 1049 1102
all 1103
all 1104
imp 1105 89
all 1106
imp 1107 89
imp 1101 1108
imp 1096 1109
imp 397 1110
+ 316 1
= 1112 5
imp 1113 89
all 1114
imp 1115 89
* 168 1056
s 1117
= 7 1118
imp 1119 89
all 1120
imp 1121 89
v n10
* 1 1118
+ 1124 5
= 1123 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1122 1130
imp 1131 89
imp 1132 928
imp 865 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1116 1139
imp 711 1140
imp 397 1141
all 1142
+ 953 1
= 1144 5
imp 1145 89
all 1146
imp 1147 89
v n11
= 1149 873
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 871 1154
imp 1155 89
imp 1156 928
imp 865 1157
all 1158
all 1159
imp 1160 89
all 1161
imp 1162 89
imp 1148 1163
imp 711 1164
imp 397 1165
all 1166
all 1167
spec 941 127 986
spec 1168 112 1169
spec 1143 17 1170
spec 1111 1 1171
mp 397 1172 986
mp 999 1173 986
= 1085 1000
imp 1175 89
all 1176
imp 1177 89
= 1097 1014
imp 1179 89
all 1180
imp 1181 89
imp 1019 1101
imp 1182 1183
= 1112 17
imp 1185 89
all 1186
imp 1187 89
imp 108 1116
imp 1188 1189
all 1190
+ 127 5
spec 125 127 986
spec 1191 1192 1193
spec 1184 1 1194
= 1192 1192
spec 1176 5 986
refl 1192
law 1198
mp 1196 1197 1199
intro 1200
mp 1178 1195 1201
mp 1005 1202 986
mp 1089 1174 1203
+ 452 1
s 218
* 1206 5
s 1207
= 1205 1208
imp 1209 89
all 1210
imp 1211 89
* 1 1208
+ 1213 229
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1212 1219
imp 1220 89
= 169 953
imp 1222 89
all 1223
imp 1224 89
imp 1132 516
imp 1225 1226
all 1227
all 1228
imp 1229 89
imp 1221 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
* 452 112
s 1239
= 451 1240
imp 1241 89
all 1242
imp 1243 89
* 1 1240
+ 1245 127
= 5 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1244 1251
imp 1252 89
= 7 762
imp 1254 89
all 1255
imp 1256 89
* 1 762
+ 1258 5
= 127 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1257 1264
imp 1265 89
= 112 1259
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 1257 1271
imp 1272 89
imp 1266 1273
imp 1049 1274
all 1275
all 1276
imp 1277 89
imp 1253 1278
imp 1279 89
imp 1280 89
all 1281
imp 1093 630
imp 397 1283
all 1284
= 8 218
imp 1286 89
all 1287
imp 1288 89
imp 1289 587
imp 397 1290
all 1291
* 1206 127
s 1293
= 169 1294
imp 1295 89
all 1296
imp 1297 89
* 1 1294
+ 1299 17
= 5 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1298 1305
imp 1306 89
= 229 873
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 871 1312
imp 1313 89
imp 1314 887
imp 1225 1315
all 1316
all 1317
imp 1318 89
imp 1307 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 708 1324
imp 1292 1325
imp 259 1326
imp 708 753
imp 397 1328
all 1329
= 169 765
imp 1331 89
all 1332
imp 1333 89
* 1 765
+ 1335 17
= 5 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1334 1341
imp 1342 89
= 218 955
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 952 1348
imp 1349 89
= 112 955
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 952 1355
imp 1356 89
imp 1350 1357
imp 865 1358
all 1359
all 1360
imp 1361 89
imp 1343 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 749 1367
imp 1330 1368
imp 745 1369
all 1370
spec 903 1 986
spec 902 5 1372
spec 1371 112 1373
spec 1327 17 1374
mp 674 1375 986
mp 1285 1376 986
= 1015 17
imp 1378 89
all 1379
imp 1380 89
= 113 1014
imp 1382 89
all 1383
imp 1384 89
+ 316 127
= 128 1386
imp 1387 89
all 1388
imp 1389 89
+ 1386 1
= 1391 5
imp 1392 89
all 1393
imp 1394 89
imp 1395 913
imp 1390 1396
= 1085 17
imp 1398 89
all 1399
imp 1400 89
imp 108 1089
imp 1401 1402
all 1403
spec 125 17 986
spec 1404 1000 1405
spec 1397 5 1406
+ 17 229
= 1408 1000
spec 1383 229 986
+ 1 112
= 113 1411
spec 15 17 986
spec 1412 229 1413
mp 1409 1410 1414
intro 1415
mp 1385 1407 1416
mp 1381 1417 986
mp 117 1377 1418
+ 1206 1
s 316
* 1421 5
s 1422
= 1420 1423
imp 1424 89
all 1425
imp 1426 89
* 1 1423
+ 1428 218
= 17 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1427 1434
imp 1435 89
= 169 1056
imp 1437 89
all 1438
imp 1439 89
* 168 1123
s 1441
= 7 1442
imp 1443 89
all 1444
imp 1445 89
* 1 1442
+ 1447 5
= 1149 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1446 1453
imp 1454 89
imp 1455 516
imp 1440 1456
all 1457
all 1458
imp 1459 89
imp 1436 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
spec 1466 1 986
imp 1065 1273
imp 1049 1470
all 1471
all 1472
imp 1473 89
imp 1253 1474
imp 1475 89
spec 1233 17 986
mp 1253 986 986
= 217 953
imp 1479 89
all 1480
imp 1481 89
* 216 218
s 1483
= 7 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 5
= 229 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
= 127 1490
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1488 1502
imp 1503 89
imp 1497 1504
imp 1482 1505
= 229 955
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 952 1511
imp 1512 89
imp 1350 1513
imp 1440 1514
all 1515
spec 1516 5 986
spec 1506 1 1517
mp 1049 1518 986
* 216 1056
s 1520
= 7 1521
imp 1522 89
all 1523
imp 1524 89
* 1 1521
+ 1526 5
= 1123 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1525 1532
imp 1533 89
imp 1534 1497
imp 1482 1535
imp 1455 1350
imp 1440 1537
all 1538
spec 1539 5 986
spec 1536 1 1540
mp 1049 1541 986
mp 1065 1542 986
mp 1266 1519 1543
intro 1544
intro 1545
gen 1546
gen 1547
mp 1473 1478 1548
intro 1549
mp 1476 1477 1550
intro 1551
mp 1235 1469 1552
intro 1553
intro 1554
mp 1277 986 986
intro 1556
intro 1557
mp 1279 986 1558
intro 1559
dne 1560
mp 1277 1555 1561
intro 1562
intro 1478
intro 1564
mp 1279 986 1565
intro 1566
dne 1567
mp 1253 1563 1568
intro 1569
mp 1280 1570 986
mp 1468 986 1571
intro 1572
gen 1573
mp 1282 1419 1574
intro 1575
dne 1576
mp 1238 986 1577
intro 1578
gen 1579
mp 1084 1204 1580
intro 1581
dne 1582
intro 1583
mp 1005 986 986
intro 1585
intro 1586
mp 1007 986 1587
intro 1588
dne 1589
mp 1005 1584 1590
intro 1591
mp 999 986 986
intro 1593
intro 1594
mp 1007 986 1595
intro 1596
dne 1597
mp 999 1592 1598
intro 1599
mp 1008 986 986
intro 1601
intro 1602
mp 1010 986 1603
intro 1604
dne 1605
mp 1008 1600 1606
intro 1607
mp 397 986 986
intro 1609
intro 1610
mp 1010 986 1611
intro 1612
dne 1613
mp 397 1608 1614
intro 1615
mp 1011 1616 986
mp 1078 986 1617
intro 1618
gen 1619
mp 1013 1030 1620
intro 1621
dne 1622
gen 1623
gen 1624
gen 1625
gen 1626
mp 979 996 1627
intro 1628
= 169 127
imp 1630 89
all 1631
imp 1632 89
imp 962 1273
imp 1633 1634
all 1635
all 1636
imp 1637 89
all 1638
imp 1639 89
imp 708 1640
all 1641
= 25 17
imp 1643 89
all 1644
imp 1645 89
spec 1641 5 986
spec 92 5 986
mp 1646 1647 1648
intro 1649
= 169 340
imp 1651 89
all 1652
imp 1653 89
imp 1654 1634
all 1655
all 1656
imp 1657 89
all 1658
imp 1659 89
imp 800 1660
imp 1641 1661
all 1662
= 2 17
imp 1664 89
all 1665
imp 1666 89
= 169 0
imp 1668 89
all 1669
imp 1670 89
imp 1671 929
all 1672
all 1673
imp 1674 89
all 1675
imp 1676 89
imp 1667 1677
ind 1641
= 218 1259
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1257 1684
imp 1685 89
= 0 509
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 507 1691
imp 1692 89
imp 1686 1693
imp 1671 1694
all 1695
all 1696
spec 1675 0 986
= 169 17
imp 1699 89
all 1700
imp 1701 89
spec 181 5 986
= 217 0
imp 1704 89
all 1705
imp 1706 89
= 217 5
imp 1708 89
all 1709
imp 1710 89
imp 97 1711
imp 1707 1712
= 451 17
imp 1714 89
all 1715
imp 1716 89
= 451 5
imp 1718 89
all 1719
imp 1720 89
imp 108 1721
imp 1717 1722
all 1723
spec 125 6 986
spec 1724 0 1725
spec 1713 5 1726
mp 1671 1727 986
spec 97 5 986
mp 1667 1728 1729
mp 1702 1703 1730
intro 1731
dne 1732
intro 1733
intro 1734
gen 1735
gen 1736
mp 1697 1698 1737
intro 1738
intro 1739
mp 1678 1679 1740
mp 708 986 986
= 169 452
imp 1743 89
all 1744
imp 1745 89
imp 1065 887
imp 1746 1747
all 1748
all 1749
imp 1750 89
all 1751
imp 1752 89
= 316 1490
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1488 1758
imp 1759 89
imp 1760 89
all 1761
imp 962 89
all 1763
imp 1764 89
= 1056 509
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 507 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
all 1775
spec 576 229 986
spec 1776 127 1777
spec 1765 5 1778
= 169 1206
imp 1780 89
all 1781
imp 1782 89
imp 1132 1357
imp 1783 1784
all 1785
all 1786
imp 1787 89
all 1788
imp 1789 89
* 340 229
s 1791
= 169 1792
imp 1793 89
all 1794
imp 1795 89
* 1 1792
+ 1797 17
= 5 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1796 1803
imp 1804 89
imp 1513 1357
imp 946 1806
all 1807
all 1808
imp 1809 89
imp 1805 1810
imp 1811 89
imp 1812 89
all 1813
= 255 229
imp 1815 89
all 1816
imp 1817 89
= 59 218
imp 1819 89
all 1820
imp 1821 89
imp 1093 1822
imp 397 1823
all 1824
* 452 218
s 1826
= 169 1827
imp 1828 89
all 1829
imp 1830 89
* 1 1827
+ 1832 17
= 5 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1831 1838
imp 1839 89
= 218 1058
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1055 1845
imp 1846 89
= 112 1058
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1055 1852
imp 1853 89
imp 1847 1854
imp 1049 1855
all 1856
all 1857
imp 1858 89
imp 1840 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1093 1864
imp 1825 1865
imp 1818 1866
= 255 218
imp 1868 89
all 1869
imp 1870 89
= 59 316
imp 1872 89
all 1873
imp 1874 89
imp 708 1875
imp 397 1876
all 1877
* 216 316
s 1879
= 169 1880
imp 1881 89
all 1882
imp 1883 89
* 1 1880
+ 1885 17
= 5 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1884 1891
imp 1892 89
= 316 1125
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1122 1898
imp 1899 89
= 112 1125
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1122 1905
imp 1906 89
imp 1900 1907
imp 865 1908
all 1909
all 1910
imp 1911 89
imp 1893 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1289 1917
imp 1878 1918
imp 1871 1919
all 1920
= 953 873
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 871 1926
imp 1927 89
imp 1928 887
imp 865 1929
all 1930
all 1931
imp 1932 89
imp 861 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 708 1938
imp 854 1939
imp 259 1940
all 1941
all 1942
spec 903 5 986
spec 1943 112 1944
spec 1921 17 1945
spec 1867 1 1946
mp 745 1947 986
= 8 316
imp 1949 89
all 1950
imp 1951 89
imp 1952 1822
imp 397 1953
spec 1954 1 986
mp 397 1955 986
= 128 218
imp 1957 89
all 1958
imp 1959 89
imp 1089 108
imp 600 1961
spec 125 1 986
spec 124 112 1963
spec 1962 229 1964
mp 749 1965 986
mp 1960 1966 986
mp 1289 1956 1967
intro 1968
intro 1969
gen 1970
mp 756 1948 1971
= 1112 127
imp 1973 89
all 1974
imp 1975 89
= 25 953
imp 1977 89
all 1978
imp 1979 89
imp 1148 108
imp 1980 1981
spec 124 218 1963
spec 1982 112 1983
* 340 316
s 1985
= 7 1986
imp 1987 89
all 1988
imp 1989 89
* 1 1986
+ 1991 5
= 953 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1990 1997
imp 1998 89
= 8 953
imp 2000 89
all 2001
imp 2002 89
imp 1999 2003
= 8 1056
imp 2005 89
all 2006
imp 2007 89
imp 1065 2008
all 2009
= 1123 509
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 507 2015
imp 2016 89
= 8 1123
imp 2018 89
all 2019
imp 2020 89
imp 2017 2021
all 2022
all 2023
spec 908 218 986
spec 2024 229 2025
spec 2010 17 2026
spec 2004 1 2027
mp 1760 2028 986
mp 1952 1984 2029
mp 1976 2030 986
mp 749 1972 2031
= 169 1421
imp 2033 89
all 2034
imp 2035 89
imp 1455 1854
imp 2036 2037
all 2038
all 2039
imp 2040 89
all 2041
imp 2042 89
spec 2041 1 986
= 5 229
imp 2045 89
* 216 953
s 2047
= 7 2048
imp 2049 89
all 2050
imp 2051 89
* 1 2048
+ 2053 5
= 218 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2052 2059
imp 2060 89
= 127 2054
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2052 2066
imp 2067 89
imp 2061 2068
imp 320 2069
= 229 1125
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 1122 2075
imp 2076 89
imp 1900 2077
imp 1225 2078
all 2079
spec 2080 5 986
spec 2070 1 2081
mp 946 2082 986
* 216 1123
s 2084
= 7 2085
imp 2086 89
all 2087
imp 2088 89
* 1 2085
+ 2090 5
= 1149 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2089 2096
imp 2097 89
imp 2098 2061
imp 320 2099
* 168 1149
s 2101
= 7 2102
imp 2103 89
all 2104
imp 2105 89
v n12
* 1 2102
+ 2108 5
= 2107 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2106 2114
imp 2115 89
imp 2116 1900
imp 1225 2117
all 2118
spec 2119 5 986
spec 2100 1 2120
mp 946 2121 986
mp 1132 2122 986
mp 1513 2083 2123
intro 2124
= 25 218
imp 2126 89
all 2127
imp 2128 89
= 17 1
imp 2130 89
imp 2131 1711
imp 121 2132
spec 210 5 986
spec 2133 229 2134
= 217 6
imp 2136 89
all 2137
imp 2138 89
imp 2139 121
spec 696 5 986
spec 2140 229 2141
mp 1783 2142 986
mp 2129 2135 2143
mp 2046 2144 986
mp 946 2125 2145
mp 1357 986 2146
intro 2147
* 6 953
s 2149
= 169 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 17
= 127 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
refl 5
law 2164
subst 631 5 229 986 2165
* 1206 1056
s 2167
= 7 2168
imp 2169 89
all 2170
imp 2171 89
* 1 2168
+ 2173 5
= 1123 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2172 2179
imp 2180 89
* 1421 953
s 2182
= 7 2183
imp 2184 89
all 2185
imp 2186 89
* 1 2183
+ 2188 5
= 127 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2187 2194
imp 2195 89
= 451 2168
imp 2197 89
all 2198
imp 2199 89
+ 2173 127
= 1123 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
* 1421 1123
s 2209
= 1205 2210
imp 2211 89
all 2212
imp 2213 89
* 1 2210
+ 2215 229
= 1149 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2214 2221
imp 2222 89
= 7 2210
imp 2224 89
all 2225
imp 2226 89
+ 2215 5
= 1149 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2227 2233
imp 2234 89
= 127 1
imp 2235 2236
imp 2223 2237
s 953
* 2239 1149
s 2240
= 169 2241
imp 2242 89
all 2243
imp 2244 89
* 1 2241
+ 2246 17
= 2107 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2245 2252
imp 2253 89
= 7 2241
imp 2255 89
all 2256
imp 2257 89
+ 2246 5
= 2107 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2258 2264
imp 2265 89
imp 2266 104
imp 2254 2267
all 2268
* 216 2107
s 2270
= 169 2271
imp 2272 89
all 2273
imp 2274 89
v n13
* 1 2271
+ 2277 17
= 2276 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2275 2283
imp 2284 89
= 7 2271
imp 2286 89
all 2287
imp 2288 89
+ 2277 5
= 2276 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2289 2295
imp 2296 89
imp 2297 104
imp 2285 2298
all 2299
all 2300
v n14
= 2302 231
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 228 2307
imp 2308 89
= 2302 535
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 534 2314
imp 2315 89
imp 2316 104
imp 2309 2317
all 2318
all 2319
all 2320
spec 548 1056 986
spec 2321 953 2322
spec 2301 229 2323
spec 2269 112 2324
spec 2238 1 2325
mp 2208 2326 986
mp 2181 2327 986
subst 2196 112 1 2328 986
intro 2329
* 6 1123
s 2331
= 169 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 17
= 1149 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
= 1 218
refl 229
law 2347
subst 2346 229 5 2166 2348
subst 2345 5 229 2349 986
mp 2181 2330 2350
subst 2163 229 5 2166 2351
mp 1357 986 2352
intro 2353
mp 2046 2148 2354
intro 2355
dne 2356
intro 2357
intro 2358
gen 2359
gen 2360
mp 1787 2044 2361
intro 2362
intro 2363
mp 1809 986 986
intro 2365
intro 2366
mp 1811 986 2367
intro 2368
dne 2369
mp 1809 2364 2370
intro 2371
mp 1805 986 986
intro 2373
intro 2374
mp 1811 986 2375
intro 2376
dne 2377
mp 1805 2372 2378
intro 2379
mp 1812 2380 986
mp 2043 986 2381
intro 2382
gen 2383
mp 1814 2032 2384
intro 2385
dne 2386
mp 1790 986 2387
intro 2388
gen 2389
mp 1762 1779 2390
intro 2391
dne 2392
mp 1753 986 2393
intro 2394
gen 2395
mp 1639 1742 2396
intro 2397
dne 2398
intro 2399
= 25 168
imp 2401 89
all 2402
imp 2403 89
imp 186 108
imp 2404 2405
spec 124 193 1963
spec 2406 17 2407
spec 102 1 986
mp 102 2408 2409
mp 800 2410 986
mp 708 2400 2411
intro 2412
intro 2413
gen 2414
mp 1663 1741 2415
mp 1642 1650 2416
intro 2417
intro 2418
intro 2419
gen 2420
gen 2421
gen 2422
gen 2423
mp 942 1629 2424
intro 2425
mp 513 986 986
intro 2427
intro 2428
mp 515 986 2429
intro 2430
dne 2431
+ 5 508
= 2433 127
spec 598 508 986
* 5 224
+ 17 2436
= 2437 1
= 1 229
refl 127
law 2440
subst 2439 127 509 986 2441
= 25 42
spec 15 5 986
spec 2443 508 2444
subst 2438 509 127 2442 2445
mp 2434 2435 2446
intro 2447
mp 600 986 2448
intro 2449
gen 2450
mp 512 2432 2451
intro 2452
dne 2453
intro 2454
gen 2455
gen 2456
gen 2457
gen 2458
mp 909 2426 2459
intro 2460
= 7 127
imp 2462 89
all 2463
imp 2464 89
* 6 229
s 2466
* 2467 1
* 1792 17
s 2469
= 2468 2470
imp 2471 89
all 2472
imp 2473 89
imp 2465 2474
all 2475
imp 2476 89
all 2477
imp 204 753
imp 397 2479
all 2480
* 6 218
s 2482
* 2483 1
* 1484 17
s 2485
= 2484 2486
imp 2487 89
all 2488
imp 2489 89
imp 800 2490
all 2491
imp 2492 89
all 2493
imp 2494 89
imp 2481 2495
imp 745 2496
spec 817 17 986
spec 2497 5 2498
mp 259 2499 986
mp 854 2500 986
= 217 1792
imp 2502 89
all 2503
imp 2504 89
+ 1797 112
= 5 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2505 2511
imp 2512 89
imp 962 1357
imp 946 2514
all 2515
all 2516
imp 2517 89
imp 2513 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
* 224 5
s 2524
* 223 229
+ 2526 17
* 2525 2527
+ 229 2528
= 2529 231
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 228 2534
imp 2535 89
* 1827 112
s 2537
* 1826 316
+ 2539 127
* 2538 2540
+ 316 2541
= 2542 873
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 871 2547
imp 2548 89
imp 880 2549
imp 865 2550
all 2551
all 2552
imp 2553 89
imp 2536 2554
imp 2555 89
s 517
* 502 127
+ 2558 5
* 2557 2559
+ 127 2560
spec 2521 2561 986
= 25 223
imp 2563 89
all 2564
imp 2565 89
imp 121 2139
spec 175 5 986
spec 2567 502 2568
= 128 223
imp 2570 89
all 2571
imp 2572 89
= 25 127
imp 2574 89
all 2575
imp 2576 89
= 113 229
imp 2578 89
all 2579
imp 2580 89
imp 1089 121
imp 2581 2582
= 128 17
imp 2584 89
all 2585
imp 2586 89
imp 108 913
imp 2587 2588
all 2589
spec 125 5 986
spec 2590 112 2591
spec 2583 502 2592
mp 2577 2593 986
* 51 127
+ 2595 1
= 2596 223
imp 2597 89
all 2598
imp 2599 89
= 128 2595
imp 2601 89
all 2602
imp 2603 89
* 51 229
= 1085 2605
imp 2606 89
all 2607
imp 2608 89
+ 2605 1
= 2610 5
imp 2611 89
all 2612
imp 2613 89
imp 2614 1089
imp 2609 2615
= 1097 17
imp 2617 89
all 2618
imp 2619 89
imp 108 1101
imp 2620 2621
all 2622
* 51 112
spec 125 112 986
spec 2623 2624 2625
spec 2616 502 2626
= 112 2624
imp 2236 1089
spec 110 112 986
spec 2629 2624 2630
= 1 2595
spec 56 112 986
refl 2624
law 2634
subst 2632 2624 112 2633 2635
mp 2628 2631 2636
mp 2604 2627 2637
= 128 127
imp 2639 89
all 2640
imp 2641 89
= 255 216
imp 2643 89
all 2644
imp 2645 89
= 255 340
imp 2647 89
all 2648
imp 2649 89
= 2610 341
imp 2651 89
all 2652
imp 2653 89
imp 1089 2654
imp 2650 2655
= 255 452
imp 2657 89
all 2658
imp 2659 89
* 51 17
+ 2661 1
= 2662 1031
imp 2663 89
all 2664
imp 2665 89
imp 108 2666
imp 2660 2667
all 2668
= 2662 148
imp 2670 89
all 2671
imp 2672 89
imp 108 2673
imp 259 2674
all 2675
all 2676
spec 157 51 986
spec 2677 168 2678
spec 2669 112 2679
spec 2656 112 2680
spec 553 17 986
mp 2646 2681 2682
spec 92 112 986
mp 2642 2683 2684
mp 2600 2638 2685
mp 2573 2594 2686
mp 2566 2569 2687
mp 228 986 2688
* 1 2559
+ 2690 127
* 2691 503
+ 2692 5
= 2561 2693
spec 2531 2691 986
s 832
* 2696 2527
+ 229 2697
* 1 2527
+ 2699 229
* 2700 224
+ 2701 17
= 2698 2702
* 1792 1
s 2704
* 1791 218
+ 2706 5
* 2705 2707
+ 218 2708
* 1 2707
+ 2710 218
* 2711 1792
+ 2712 5
= 2709 2713
all 2714
* 1827 1
s 2716
* 1826 17
+ 2718 5
* 2717 2719
+ 17 2720
* 1 2719
+ 2722 17
* 2723 1827
+ 2724 5
= 2721 2725
all 2726
all 2727
spec 830 502 986
spec 2728 127 2729
spec 2715 5 2730
spec 2703 1 2731
mp 2694 2695 2732
intro 2733
mp 2533 2689 2734
intro 2735
mp 2536 986 2736
* 867 1
= 2738 2541
imp 2739 89
all 2740
imp 2741 89
= 953 1886
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 1884 2747
imp 2748 89
* 1880 1
= 2750 5
imp 2751 89
all 2752
imp 2753 89
+ 953 5
= 2755 1886
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 1884 2760
imp 2761 89
imp 2754 2762
imp 2749 2763
+ 2706 112
* 2470 2765
* 340 953
s 2767
= 169 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 17
= 1056 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2772 2779
imp 2780 89
* 2768 1
= 2782 5
imp 2783 89
all 2784
imp 2785 89
+ 1056 5
= 2787 2774
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2772 2792
imp 2793 89
imp 2786 2794
imp 2781 2795
all 2796
= 169 1521
imp 2798 89
all 2799
imp 2800 89
+ 1526 17
= 1123 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2801 2807
imp 2808 89
* 1521 1
= 2810 5
imp 2811 89
all 2812
imp 2813 89
+ 1123 5
= 2815 2802
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2801 2820
imp 2821 89
imp 2814 2822
imp 2809 2823
all 2824
all 2825
= 1149 231
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 228 2831
imp 2832 89
+ 1149 5
= 2834 231
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 228 2839
imp 2840 89
imp 836 2841
imp 2833 2842
all 2843
all 2844
all 2845
spec 850 218 986
spec 2846 229 2847
spec 2826 5 2848
spec 2797 1 2849
spec 2764 2766 2850
mp 880 2851 986
= 2738 2538
imp 2853 89
all 2854
imp 2855 89
* 1206 316
s 2857
* 2858 127
s 2859
= 2750 2860
imp 2861 89
all 2862
imp 2863 89
* 2860 5
= 2750 2865
imp 2866 89
all 2867
imp 2868 89
imp 2864 2869
= 2782 17
imp 2871 89
all 2872
imp 2873 89
= 2782 69
imp 2875 89
all 2876
imp 2877 89
imp 2874 2878
all 2879
spec 693 2467 986
spec 2880 2470 2881
spec 2870 2765 2882
= 7 218
imp 2884 89
all 2885
imp 2886 89
* 6 316
s 2888
* 2889 1
= 2890 2860
imp 2891 89
all 2892
imp 2893 89
imp 2887 2894
spec 2895 5 986
mp 865 2896 986
mp 2856 2883 2897
mp 2742 2852 2898
intro 2899
intro 2900
gen 2901
gen 2902
mp 2553 2737 2903
intro 2904
mp 2556 2562 2905
intro 2906
mp 2523 986 2907
intro 2908
gen 2909
mp 2478 2501 2910
intro 2911
dne 2912
intro 2913
intro 2914
intro 2915
gen 2916
gen 2917
gen 2918
gen 2919
mp 904 2461 2920
intro 2921
mp 228 986 986
intro 2923
intro 2924
mp 237 986 2925
intro 2926
dne 2927
mp 228 986 2928
mp 235 986 986
intro 2930
intro 2931
mp 237 986 2932
intro 2933
dne 2934
+ 218 17
= 2936 2506
imp 2937 89
all 2938
imp 2939 89
= 2704 17
imp 2941 89
all 2942
+ 316 112
+ 1832 127
= 2944 2945
imp 2946 89
all 2947
imp 2948 89
* 8 1792
+ 2950 112
= 2936 2951
spec 2947 8 986
* 18 1827
+ 2954 127
= 1411 2955
* 5 1792
+ 2957 112
= 1 316
refl 218
law 2960
subst 2959 218 2958 986 2961
* 17 1827
+ 2963 127
+ 2964 1
= 2965 2955
* 1827 5
= 1 2967
refl 2704
law 2969
subst 2968 2704 17 986 2970
refl 17
law 2972
subst 590 17 2704 2971 2973
+ 2964 2967
= 2975 1
* 127 229
* 1 2977
* 1 229
* 5 2977
* 5 229
+ 2981 112
+ 2980 2982
+ 5 2983
+ 2979 2984
+ 2978 2985
+ 1 2986
= 1 2955
= 2955 1
+ 2980 2981
+ 5 2990
+ 2979 2991
+ 2978 2992
+ 1 2993
+ 2994 112
* 229 218
* 5 2996
* 5 218
* 17 2996
* 17 218
+ 2999 3000
+ 17 3001
+ 2998 3002
+ 2997 3003
+ 5 3004
+ 3005 127
= 3006 1
+ 2993 112
+ 1 3008
+ 3004 127
+ 5 3010
= 3011 8
= 3010 1
+ 2992 112
+ 2978 3014
+ 3003 127
+ 2997 3016
+ 2997 1
= 3017 3018
= 3016 1
+ 2991 112
+ 2979 3021
+ 3002 127
+ 2998 3023
+ 2998 1
= 3024 3025
= 3023 1
+ 2990 112
+ 5 3028
+ 3001 127
+ 17 3030
= 3031 25
+ 3001 1
+ 3000 1
+ 2999 3034
= 3033 3035
* 218 316
* 112 3037
+ 3038 5
+ 3039 1
+ 3038 8
= 3040 3041
all 3042
spec 23 2980 986
spec 3043 2981 3044
spec 3036 112 3045
refl 3029
law 3047
subst 3032 3028 2983 3046 3048
+ 3002 1
+ 17 3033
= 3050 3051
+ 112 8
= 159 3053
all 3054
spec 23 5 986
spec 3055 2990 3056
spec 3052 112 3057
subst 3027 3029 2984 3049 3058
refl 3022
law 3060
subst 3026 3021 2984 3059 3061
+ 3003 1
+ 2998 3050
= 3063 3064
* 17 316
+ 3066 5
+ 3067 1
+ 3066 8
= 3068 3069
all 3070
spec 23 2979 986
spec 3071 2991 3072
spec 3065 112 3073
subst 3020 3022 2985 3062 3074
refl 3015
law 3076
subst 3019 3014 2985 3075 3077
+ 3004 1
+ 2997 3063
= 3079 3080
* 17 3037
+ 3082 5
+ 3083 1
+ 3082 8
= 3084 3085
all 3086
spec 23 2978 986
spec 3087 2992 3088
spec 3081 112 3089
subst 3013 3015 2986 3078 3090
refl 3009
law 3092
subst 3012 3008 2986 3091 3093
+ 3005 1
+ 5 3079
= 3095 3096
spec 23 1 986
spec 22 2993 3098
spec 3097 112 3099
subst 3007 3009 2987 3094 3100
+ 1 127
= 2955 3102
= 2954 1
+ 2977 229
+ 51 3105
* 13 3106
+ 2996 218
+ 51 3108
* 268 3109
= 3110 1
+ 2978 2979
+ 1 3112
+ 3113 2991
+ 2997 2998
+ 5 3115
+ 3116 3002
= 3117 1
+ 3112 2991
+ 1 3119
+ 3115 3002
+ 5 3121
= 3122 8
+ 3115 1
+ 2997 3025
= 3124 3125
spec 3087 2979 3088
spec 3126 2991 3127
refl 3120
law 3129
subst 3123 3119 2993 3128 3130
+ 3116 1
+ 5 3124
= 3132 3133
spec 22 3112 3098
spec 3134 2991 3135
subst 3118 3120 2994 3131 3136
* 1 3106
* 5 3106
+ 3138 3139
* 5 3109
* 17 3109
+ 3141 3142
= 3143 1
+ 3113 3139
+ 3116 3142
= 3146 3132
= 3142 1
* 5 51
* 5 3105
+ 3149 3150
* 17 51
* 17 3108
+ 3152 3153
= 3154 1
+ 5 3150
+ 17 3153
= 3157 25
+ 2996 1
* 17 3159
+ 2999 70
= 3160 3161
* 112 8
+ 148 260
= 3163 3164
all 3165
spec 74 5 986
spec 3166 2977 3167
spec 3162 229 3168
refl 3156
law 3170
subst 3158 3150 2990 3169 3171
+ 1 3153
= 3154 3173
spec 53 5 986
refl 3151
law 3176
subst 3174 3149 5 3175 3177
subst 3155 3156 2991 3172 3178
* 17 255
+ 3152 70
= 3180 3181
spec 3166 51 3167
spec 3182 3105 3183
subst 3148 3151 2991 3179 3184
refl 3145
law 3186
subst 3147 3139 2991 3185 3187
+ 1 3142
= 3143 3189
= 3141 1
* 1 3105
+ 52 3192
* 5 3108
+ 3149 3194
= 3195 1
+ 1 3192
+ 5 3194
= 3198 8
* 5 3159
+ 2997 59
= 3200 3201
spec 74 1 986
spec 73 2977 3203
spec 3202 229 3204
refl 3197
law 3206
subst 3199 3192 3112 3205 3207
+ 1 3194
= 3195 3209
spec 53 1 986
refl 3193
law 3212
subst 3210 52 1 3211 3213
subst 3196 3197 3113 3208 3214
* 5 255
+ 3149 59
= 3216 3217
spec 73 51 3203
spec 3218 3105 3219
subst 3191 3193 3113 3215 3220
refl 3140
law 3222
subst 3190 3138 3113 3221 3223
subst 3144 3145 3114 3188 3224
* 268 1
+ 59 70
= 3226 3227
spec 80 1 986
spec 79 5 3229
spec 3228 3106 3230
subst 3111 3140 3114 3225 3231
subst 3111 3114 2994 3137 3232
* 13 1792
* 268 1827
= 3235 3226
= 1827 1
+ 3105 51
+ 3108 51
= 3239 1
+ 51 229
+ 2977 3241
+ 2996 255
+ 51 3159
= 3243 3244
+ 3037 8
+ 3037 1
+ 5 3247
= 3246 3248
all 3249
spec 34 2977 986
spec 3250 51 3251
spec 3245 229 3252
+ 229 51
+ 2977 3254
+ 218 51
+ 2996 3256
= 3257 3159
+ 1 218
= 1097 3259
spec 15 229 986
spec 3260 51 3261
refl 3255
law 3263
subst 3258 3254 3241 3262 3264
+ 3108 1
+ 2996 1097
= 3266 3267
+ 3037 5
+ 3269 1
= 3270 3246
all 3271
spec 23 2977 986
spec 3272 229 3273
spec 3268 51 3274
subst 3240 3255 3242 3265 3275
subst 3240 3242 3106 3253 3276
s 3105
= 1 3239
+ 3105 0
s 3280
+ 3108 0
s 3282
= 3283 193
add0 3105
law 3285
refl 3281
law 3287
subst 3284 3280 3105 3286 3288
addS 3105 0
law 3290
subst 3240 3281 3278 3289 3291
refl 3238
law 3293
subst 3279 3238 3278 3292 3294
= 1827 193
= 1826 1
+ 51 127
* 3298 229
* 3241 218
= 3300 1
+ 229 2977
spec 3260 2977 3261
+ 2605 2977
* 51 218
+ 3305 2996
+ 1 2996
= 3306 3307
spec 56 229 986
refl 3304
law 3310
subst 3308 2605 229 3309 3311
* 3241 1
* 229 1
+ 55 3314
= 3313 3315
+ 51 5
* 3317 1
+ 55 59
= 3318 3319
all 3320
spec 80 51 986
spec 3321 127 3322
spec 3316 229 3323
subst 3301 3304 3302 3312 3324
subst 3301 3302 3105 3303 3325
* 1 218
= 1826 3327
= 452 1
+ 127 51
+ 1 229
= 1085 3331
spec 15 127 986
spec 3332 51 3333
= 1 3254
= 3254 1
+ 127 0
s 3337
+ 229 0
s 3339
= 3340 193
add0 127
law 3342
refl 3338
law 3344
subst 3341 3337 127 3343 3345
addS 127 0
law 3347
subst 3336 3338 340 3346 3348
refl 3330
law 3350
subst 3335 3330 340 3349 3351
subst 3329 3330 3298 3334 3352
refl 1791
law 3354
subst 3328 340 3298 3353 3355
subst 3297 3299 3105 3326 3356
refl 1792
law 3358
subst 3296 1791 3105 3357 3359
subst 3237 3278 3238 3295 3360
subst 3237 3238 3106 3277 3361
refl 3234
law 3363
subst 3236 1792 3106 3362 3364
= 2954 1832
spec 2443 1 2444
refl 2950
law 3368
subst 3366 8 13 3367 3369
subst 3104 3234 3107 3365 3370
subst 3104 3107 2994 3233 3371
refl 2951
law 3373
subst 3103 2950 2994 3372 3374
subst 2989 2995 2987 3101 3375
subst 2988 2951 2987 3376 3374
+ 2984 3113
+ 3000 127
+ 2999 3379
+ 17 3380
+ 3381 3116
= 3382 1
+ 2979 2983
+ 2978 3384
+ 1 3385
+ 5 3386
+ 2998 3380
+ 2997 3388
+ 5 3389
+ 17 3390
= 3391 1
+ 5 3385
+ 1 3393
+ 17 3389
+ 5 3395
= 3396 8
= 3395 1
+ 5 3384
+ 2978 3399
+ 17 3388
+ 2997 3401
= 3402 3018
+ 17 3025
+ 2998 25
= 3404 3405
+ 5 113
= 3053 3407
all 3408
spec 34 5 986
spec 3409 2979 3410
spec 3406 2983 3411
refl 3400
law 3413
subst 3403 3399 2985 3412 3414
+ 17 3018
+ 2997 25
= 3416 3417
spec 3409 2978 3410
spec 3418 3384 3419
subst 3398 3400 2986 3415 3420
refl 3394
law 3422
subst 3397 3393 2986 3421 3423
spec 3409 1 3410
spec 32 3385 3425
subst 3392 3394 2987 3424 3426
+ 2983 3113
+ 5 3428
+ 3380 3116
+ 17 3430
= 3431 25
= 3430 1
+ 2979 2982
+ 2978 3434
+ 1 3435
+ 2980 3436
+ 2998 3379
+ 2997 3438
+ 5 3439
+ 2999 3440
= 3441 1
+ 2980 3435
+ 1 3443
+ 2999 3439
+ 5 3445
= 3446 8
= 3445 1
+ 2980 3434
+ 2978 3449
+ 2999 3438
+ 2997 3451
= 3452 3018
+ 2999 3025
+ 2999 1
+ 2998 3455
= 3454 3456
+ 3038 1
+ 5 3458
= 3041 3459
all 3460
spec 34 2980 986
spec 3461 2979 3462
spec 3457 2982 3463
refl 3450
law 3465
subst 3453 3449 3384 3464 3466
+ 2999 3018
+ 2997 3455
= 3468 3469
spec 3461 2978 3462
spec 3470 3434 3471
subst 3448 3450 3385 3467 3472
refl 3444
law 3474
subst 3447 3443 3385 3473 3475
+ 2999 8
+ 5 3455
= 3477 3478
spec 3461 1 3462
spec 3479 3435 3480
subst 3442 3444 3386 3476 3481
+ 2982 3113
+ 2980 3483
+ 3379 3116
+ 2999 3485
= 3486 3455
= 3485 1
+ 2979 112
+ 2978 3489
+ 1 3490
+ 2981 3491
+ 2998 127
+ 2997 3493
+ 5 3494
+ 3000 3495
= 3496 1
+ 2981 3490
+ 1 3498
+ 3000 3494
+ 5 3500
= 3501 8
= 3500 1
+ 2981 3489
+ 2978 3504
+ 3000 3493
+ 2997 3506
= 3507 3018
+ 3000 3025
+ 2998 3034
= 3509 3510
* 112 316
+ 3512 8
+ 3512 1
+ 5 3514
= 3513 3515
all 3516
spec 34 2981 986
spec 3517 2979 3518
spec 3511 112 3519
refl 3505
law 3521
subst 3508 3504 3434 3520 3522
+ 3000 3018
+ 2997 3034
= 3524 3525
spec 3517 2978 3518
spec 3526 3489 3527
subst 3503 3505 3435 3523 3528
refl 3499
law 3530
subst 3502 3498 3435 3529 3531
+ 3000 8
+ 5 3034
= 3533 3534
spec 3517 1 3518
spec 3535 3490 3536
subst 3497 3499 3436 3532 3537
+ 112 3113
+ 2981 3539
+ 127 3116
+ 3000 3541
= 3542 3034
= 3541 1
+ 112 3112
+ 1 3545
+ 127 3115
+ 5 3547
= 3548 8
= 3547 1
+ 112 2979
+ 2978 3551
+ 127 2998
+ 2997 3553
= 3554 3018
= 128 3102
spec 15 112 986
spec 3556 2979 3557
refl 3552
law 3559
subst 3555 3551 3489 3558 3560
+ 127 3018
+ 2997 128
= 3562 3563
+ 229 8
+ 5 1085
= 3565 3566
all 3567
spec 34 112 986
spec 3568 2978 3569
spec 3564 2979 3570
subst 3550 3552 3490 3561 3571
refl 3546
law 3573
subst 3549 3545 3490 3572 3574
+ 127 8
+ 5 128
= 3576 3577
spec 3568 1 3569
spec 3578 3112 3579
subst 3544 3546 3491 3575 3580
refl 3540
law 3582
subst 3543 3539 3491 3581 3583
+ 3379 1
+ 3000 128
= 3585 3586
+ 3512 5
+ 3588 1
= 3589 3513
all 3590
spec 23 2981 986
spec 3591 112 3592
spec 3587 3113 3593
subst 3488 3540 3492 3584 3594
subst 3488 3492 3436 3538 3595
refl 3484
law 3597
subst 3487 3483 3436 3596 3598
+ 3380 1
+ 2999 3585
= 3600 3601
spec 3043 2982 3044
spec 3602 3113 3603
subst 3433 3484 3437 3599 3604
subst 3433 3437 3386 3482 3605
refl 3429
law 3607
subst 3432 3428 3386 3606 3608
+ 3381 1
+ 17 3600
= 3610 3611
spec 3055 2983 3056
spec 3612 3113 3613
subst 3383 3429 3387 3609 3614
subst 3383 3387 2987 3427 3615
+ 2984 2704
+ 3381 2967
= 3618 3610
= 2967 1
* 3106 1
* 3109 5
= 3622 1
* 3105 1
+ 55 3624
* 3108 5
+ 301 3626
= 3627 1
+ 1 3624
+ 5 3626
= 3630 8
= 3626 1
* 2977 1
+ 3633 3314
* 2996 5
* 218 5
+ 3635 3636
= 3637 1
+ 2978 3314
+ 2997 3636
= 3640 3018
* 218 1
= 3642 3327
spec 66 229 986
spec 3643 1 3644
refl 3639
law 3646
subst 3641 3314 2979 3645 3647
+ 1 3636
= 3637 3649
= 3635 1
* 127 2979
* 229 2998
= 3653 1
* 1 127
* 3655 229
* 2981 1
* 5 3314
= 3657 3658
spec 86 1 986
spec 85 127 3660
spec 3659 229 3661
* 127 1
* 3663 229
* 229 5
* 3665 218
= 3666 3327
= 3314 2979
spec 66 127 986
spec 3668 1 3669
refl 3664
law 3671
subst 3667 3663 3655 3670 3672
= 1 3666
* 3665 1
* 229 59
= 3675 3676
* 3636 1
* 218 59
= 3678 3679
all 3680
spec 86 127 986
spec 3681 1 3682
spec 3677 229 3683
subst 3674 3664 3652 3684 3672
subst 3654 3664 3656 3673 3685
subst 3654 3656 2978 3662 3686
* 127 3314
* 229 3636
= 3689 3314
refl 3688
law 3691
subst 3690 3314 2979 3645 3692
* 2996 1
* 229 3642
= 3694 3695
spec 3681 229 3682
spec 3696 1 3697
subst 3651 3688 3652 3693 3698
subst 3651 3652 2978 3687 3699
refl 3634
law 3701
subst 3650 3633 2978 3700 3702
subst 3638 3639 3112 3648 3703
* 3108 1
+ 3694 3642
= 3705 3706
* 3269 1
* 3037 1
+ 3709 59
= 3708 3710
all 3711
spec 80 2977 986
spec 3712 229 3713
spec 3707 1 3714
subst 3632 3634 3112 3704 3715
refl 3629
law 3717
subst 3631 3624 3112 3716 3718
+ 1 3626
= 3627 3720
spec 56 1 986
refl 3625
law 3723
subst 3721 55 1 3722 3724
subst 3628 3629 3113 3719 3725
* 3109 1
+ 55 3705
= 3727 3728
spec 3321 3105 3322
spec 3729 1 3730
subst 3623 3625 3113 3726 3731
= 2967 64
subst 3733 1792 3106 3362 2970
subst 3620 3621 3113 3732 3734
refl 3617
law 3736
subst 3619 2704 3113 3735 3737
+ 1 2967
= 2975 3739
= 2964 1
= 2964 3102
= 2963 1
= 2963 70
refl 2957
law 3745
subst 3744 1792 3106 3362 3746
subst 3743 3139 2991 3185 3747
refl 2958
law 3749
subst 3742 2957 2991 3748 3750
subst 3741 3021 2984 3059 3751
+ 2958 2704
refl 3753
law 3754
subst 3740 2958 2984 3752 3755
subst 2976 3617 3378 3738 3756
subst 2976 3378 2987 3616 3757
subst 2976 2987 2951 3377 3758
subst 2966 2704 17 2974 3759
subst 2956 2958 218 2962 3760
mp 2952 2953 3761
intro 3762
mp 2949 986 3763
intro 3764
gen 3765
mp 2943 986 3766
intro 3767
dne 3768
mp 2940 986 3769
intro 3770
gen 3771
mp 234 2935 3772
intro 3773
dne 3774
mp 841 2929 3775
intro 3776
intro 3777
intro 3778
gen 3779
gen 3780
gen 3781
gen 3782
gen 3783
mp 851 2922 3784
intro 3785
* 127 112
+ 3787 17
* 342 3788
+ 112 3789
= 3790 1
* 5 112
* 1 3792
* 17 112
* 1 3794
* 112 112
* 17 3796
* 1 3797
+ 17 3794
+ 5 3799
+ 3798 3800
+ 3795 3801
+ 3793 3802
+ 64 3803
* 5 3788
+ 3805 112
* 3806 340
+ 3807 17
= 1 3808
= 3808 1
+ 3798 3799
+ 3795 3811
+ 3793 3812
+ 64 3813
+ 3814 5
* 5 17
* 17 127
* 5 3817
* 112 127
* 5 3819
* 127 127
* 112 3821
* 5 3822
+ 112 3819
+ 3823 3824
+ 3820 3825
+ 3818 3826
+ 3816 3827
+ 3828 17
= 3829 1
+ 3813 5
+ 64 3831
+ 3827 17
+ 3816 3833
+ 3816 1
= 3834 3835
= 3833 1
+ 3812 5
+ 3793 3838
+ 3826 17
+ 3818 3840
+ 3818 1
= 3841 3842
= 3840 1
+ 3811 5
+ 3795 3845
+ 3825 17
+ 3820 3847
+ 3820 1
= 3848 3849
= 3847 1
+ 3799 5
+ 3798 3852
+ 3824 17
+ 3823 3854
+ 3823 1
= 3855 3856
= 3854 1
+ 5 3794
+ 17 3859
+ 112 25
+ 17 113
= 3861 3862
all 3578
spec 34 17 986
spec 3864 5 3865
spec 3863 3794 3866
+ 3794 5
+ 17 3868
+ 3819 17
+ 112 3870
= 3871 113
+ 3819 1
+ 1 3819
= 3873 3874
spec 15 3794 986
spec 3875 5 3876
refl 3869
law 3878
subst 3872 3868 3859 3877 3879
+ 3824 1
+ 112 3873
= 3881 3882
+ 1192 1
= 3884 3576
all 3885
spec 23 17 986
spec 3886 3794 3887
spec 3883 5 3888
subst 3858 3869 3860 3880 3889
subst 3858 3860 3800 3867 3890
refl 3853
law 3892
subst 3857 3852 3800 3891 3893
+ 3825 1
+ 3823 3881
= 3895 3896
* 229 229
* 127 3898
* 17 3899
+ 3900 5
+ 3901 1
+ 3900 8
= 3902 3903
all 3904
spec 23 3798 986
spec 3905 3799 3906
spec 3897 5 3907
subst 3851 3853 3801 3894 3908
refl 3846
law 3910
subst 3850 3845 3801 3909 3911
+ 3826 1
+ 3820 3895
= 3913 3914
* 17 2977
+ 3916 5
+ 3917 1
+ 3916 8
= 3918 3919
all 3920
spec 23 3795 986
spec 3921 3811 3922
spec 3915 5 3923
subst 3844 3846 3802 3912 3924
refl 3839
law 3926
subst 3843 3838 3802 3925 3927
+ 3827 1
+ 3818 3913
= 3929 3930
* 112 229
* 17 3932
+ 3933 5
+ 3934 1
+ 3933 8
= 3935 3936
all 3937
spec 23 3793 986
spec 3938 3812 3939
spec 3931 5 3940
subst 3837 3839 3803 3928 3941
refl 3832
law 3943
subst 3836 3831 3803 3942 3944
+ 3828 1
+ 3816 3929
= 3946 3947
+ 3868 1
+ 3794 8
= 3949 3950
all 3951
spec 23 64 986
spec 3952 3813 3953
spec 3948 5 3954
subst 3830 3832 3804 3945 3955
= 3808 42
= 3807 1
+ 3795 17
+ 64 3959
+ 51 112
* 3960 3961
+ 3820 112
+ 3816 3963
* 3964 3298
= 3965 1
+ 64 3793
+ 3967 3812
+ 3816 3818
+ 3969 1
+ 3816 3842
= 3970 3971
spec 3952 3793 3953
spec 3972 3812 3973
* 64 3961
* 3959 3961
+ 3975 3976
* 3816 3298
* 3963 3298
+ 3978 3979
= 3980 1
+ 3967 3976
+ 3969 3979
= 3983 3970
= 3979 1
+ 3795 3798
+ 3986 3799
+ 3820 3823
+ 3988 1
+ 3820 3856
= 3989 3990
spec 3921 3798 3922
spec 3991 3799 3992
* 3795 3961
* 17 3961
+ 3994 3995
* 3820 3298
* 112 3298
+ 3997 3998
= 3999 1
+ 3986 3995
+ 3988 3998
= 4002 3989
= 3998 1
+ 3152 3794
* 112 51
+ 4006 3819
= 4007 3874
spec 53 17 986
refl 4005
law 4010
subst 4008 3152 17 4009 4011
* 112 255
+ 4006 260
= 4013 4014
* 127 8
* 127 5
+ 4017 3663
= 4016 4018
all 4019
spec 74 17 986
spec 4020 51 4021
spec 4015 112 4022
subst 4004 4005 3799 4012 4023
refl 4001
law 4025
subst 4003 3995 3799 4024 4026
+ 1 3998
= 3999 4028
= 3997 1
* 3795 51
* 3795 112
+ 4031 4032
* 3820 51
* 3820 127
+ 4034 4035
= 4036 1
+ 3795 4032
+ 3820 4035
= 4039 3849
= 4035 1
* 3794 112
* 1 4042
* 3819 127
* 5 4044
= 4045 59
* 3819 1
* 112 3663
= 4047 4048
* 4017 1
* 127 59
= 4050 4051
all 4052
spec 86 17 986
spec 4053 112 4054
spec 4049 112 4055
refl 4043
law 4057
subst 4046 4042 3797 4056 4058
* 3820 1
* 5 4047
= 4060 4061
spec 85 3794 3660
spec 4062 112 4063
subst 4041 4043 3798 4059 4064
refl 4038
law 4066
subst 4040 4032 3798 4065 4067
+ 1 4035
= 4036 4069
spec 53 3795 986
refl 4033
law 4072
subst 4070 4031 3795 4071 4073
subst 4037 4038 3986 4068 4074
* 3820 255
+ 4034 4060
= 4076 4077
* 3916 8
* 3916 5
* 3916 1
+ 4080 4081
= 4079 4082
all 4083
spec 74 3795 986
spec 4084 51 4085
spec 4078 112 4086
subst 4030 4033 3986 4075 4087
refl 3996
law 4089
subst 4029 3994 3986 4088 4090
subst 4000 4001 3987 4027 4091
* 3963 1
+ 4060 260
= 4093 4094
* 3917 1
+ 4081 59
= 4096 4097
all 4098
spec 80 3795 986
spec 4099 17 4100
spec 4095 3961 4101
subst 3985 3996 3987 4092 4102
subst 3985 3987 3812 3993 4103
refl 3982
law 4105
subst 3984 3976 3812 4104 4106
+ 1 3979
= 3980 4108
= 3978 1
* 64 51
* 64 112
+ 4111 4112
* 3816 51
* 3816 127
+ 4114 4115
= 4116 1
+ 64 4112
+ 3816 4115
= 4119 3835
* 3816 1
* 5 70
= 4121 4122
spec 85 5 3660
spec 4123 112 4124
refl 4118
law 4126
subst 4120 4112 3793 4125 4127
+ 1 4115
= 4116 4129
spec 53 64 986
refl 4113
law 4132
subst 4130 4111 64 4131 4133
subst 4117 4118 3967 4128 4134
* 3816 255
+ 4114 4121
= 4136 4137
* 3794 8
* 3794 5
* 3794 1
+ 4140 4141
= 4139 4142
all 4143
spec 74 64 986
spec 4144 51 4145
spec 4138 112 4146
subst 4110 4113 3967 4135 4147
refl 3977
law 4149
subst 4109 3975 3967 4148 4150
subst 3981 3982 3968 4107 4151
* 3964 1
+ 4121 4093
= 4153 4154
* 3868 1
+ 4141 59
= 4156 4157
all 4158
spec 80 64 986
spec 4159 3959 4160
spec 4155 3961 4161
subst 3966 3977 3968 4152 4162
subst 3966 3968 3814 3974 4163
* 3960 216
* 3964 340
= 4166 4153
= 340 1
+ 112 51
spec 3556 51 3557
= 1 3330
= 3330 1
+ 112 0
s 4173
= 3338 193
add0 112
law 4176
refl 4174
law 4178
subst 4175 4173 112 4177 4179
addS 112 0
law 4181
subst 4172 4174 216 4180 4182
refl 4169
law 4184
subst 4171 4169 216 4183 4185
subst 4168 4169 3961 4170 4186
refl 4165
law 4188
subst 4167 216 3961 4187 4189
* 1 340
= 3807 4191
= 3806 1
+ 64 3795
+ 4194 17
+ 3816 3820
+ 4196 1
+ 3816 3849
= 4197 4198
spec 3952 3795 3953
spec 4199 17 4200
= 3806 1411
= 3805 1
* 1 3859
* 5 25
+ 3816 59
= 4205 4206
spec 73 5 3203
spec 4207 3794 4208
= 3805 59
= 3788 1
= 3788 42
= 3663 3655
spec 66 112 986
spec 4213 17 4214
refl 820
law 4216
subst 4212 734 3794 4215 4217
subst 4211 3868 3859 3877 4218
refl 823
law 4220
subst 4210 820 3859 4219 4221
subst 4203 4204 4194 4209 4222
refl 824
law 4224
subst 4202 823 4194 4223 4225
subst 4193 4195 3960 4201 4226
refl 825
law 4228
subst 4192 824 3960 4227 4229
subst 3958 4165 3962 4190 4230
subst 3958 3962 3814 4164 4231
refl 826
law 4233
subst 3957 825 3814 4232 4234
subst 3810 3815 3804 3956 4235
subst 3809 826 3804 4236 4234
+ 3798 3859
+ 3795 4238
+ 3793 4239
+ 64 4240
+ 17 4241
+ 17 3819
+ 3823 4243
+ 3820 4244
+ 3818 4245
+ 3816 4246
+ 112 4247
= 4248 1
+ 17 4240
+ 64 4250
+ 112 4246
+ 3816 4252
= 4253 3835
= 4252 1
+ 17 4239
+ 3793 4256
+ 112 4245
+ 3818 4258
= 4259 3842
= 4258 1
+ 17 4238
+ 3795 4262
+ 112 4244
+ 3820 4264
= 4265 3849
= 4264 1
+ 3798 3860
+ 112 4243
+ 3823 4269
= 4270 3856
refl 4268
law 4272
subst 4271 3860 3800 3867 4273
+ 112 3856
+ 3823 113
= 4275 4276
spec 3864 3798 3865
spec 4277 3859 4278
subst 4267 4268 3801 4274 4279
refl 4263
law 4281
subst 4266 4262 3801 4280 4282
+ 112 3849
+ 3820 113
= 4284 4285
spec 3864 3795 3865
spec 4286 4238 4287
subst 4261 4263 3802 4283 4288
refl 4257
law 4290
subst 4260 4256 3802 4289 4291
+ 112 3842
+ 3818 113
= 4293 4294
spec 3864 3793 3865
spec 4295 4239 4296
subst 4255 4257 3803 4292 4297
refl 4251
law 4299
subst 4254 4250 3803 4298 4300
+ 112 3835
+ 3816 113
= 4302 4303
spec 3864 64 3865
spec 4304 4240 4305
subst 4249 4251 3804 4301 4306
= 3790 113
= 3789 1
* 1 112
+ 1 4310
+ 51 4311
* 4312 3859
* 5 127
+ 5 4314
+ 51 4315
* 4316 4243
= 4317 1
+ 3793 3986
+ 64 4319
+ 3859 4320
+ 3818 3988
+ 3816 4322
+ 4243 4323
= 4324 1
+ 3798 3794
+ 3795 4326
+ 3793 4327
+ 64 4328
+ 5 4329
+ 3823 3819
+ 3820 4331
+ 3818 4332
+ 3816 4333
+ 17 4334
= 4335 1
+ 5 4328
+ 64 4337
+ 17 4333
+ 3816 4339
= 4340 3835
= 4339 1
+ 5 4327
+ 3793 4343
+ 17 4332
+ 3818 4345
= 4346 3842
= 4345 1
+ 5 4326
+ 3795 4349
+ 17 4331
+ 3820 4351
= 4352 3849
+ 17 3856
+ 3823 25
= 4354 4355
spec 3409 3798 3410
spec 4356 3794 4357
refl 4350
law 4359
subst 4353 4349 4238 4358 4360
+ 17 3849
+ 3820 25
= 4362 4363
spec 3409 3795 3410
spec 4364 4326 4365
subst 4348 4350 4239 4361 4366
refl 4344
law 4368
subst 4347 4343 4239 4367 4369
+ 17 3842
+ 3818 25
= 4371 4372
spec 3409 3793 3410
spec 4373 4327 4374
subst 4342 4344 4240 4370 4375
refl 4338
law 4377
subst 4341 4337 4240 4376 4378
+ 17 3835
+ 3816 25
= 4380 4381
spec 3409 64 3410
spec 4382 4328 4383
subst 4336 4338 4241 4379 4384
+ 3794 4320
+ 5 4386
+ 3819 4323
+ 17 4388
= 4389 25
= 4388 1
+ 3794 4319
+ 64 4392
+ 3819 4322
+ 3816 4394
= 4395 3835
= 4394 1
+ 3794 3986
+ 3793 4398
+ 3819 3988
+ 3818 4400
= 4401 3842
= 4400 1
+ 3794 3798
+ 3795 4404
+ 3819 3823
+ 3820 4406
= 4407 3849
spec 3875 3798 3876
refl 4405
law 4410
subst 4408 4404 4326 4409 4411
+ 3819 3849
+ 3820 3873
= 4413 4414
+ 2977 8
+ 2977 1
+ 5 4417
= 4416 4418
all 4419
spec 34 3794 986
spec 4420 3795 4421
spec 4415 3798 4422
subst 4403 4405 4327 4412 4423
refl 4399
law 4425
subst 4402 4398 4327 4424 4426
+ 3819 3842
+ 3818 3873
= 4428 4429
spec 4420 3793 4421
spec 4430 3986 4431
subst 4397 4399 4328 4427 4432
refl 4393
law 4434
subst 4396 4392 4328 4433 4435
+ 3819 3835
+ 3816 3873
= 4437 4438
spec 4420 64 4421
spec 4439 4319 4440
subst 4391 4393 4329 4436 4441
refl 4387
law 4443
subst 4390 4386 4329 4442 4444
+ 4243 1
+ 17 3873
= 4446 4447
spec 3055 3794 3056
spec 4448 4320 4449
subst 4325 4387 4330 4445 4450
subst 4325 4330 4241 4385 4451
* 51 3859
* 4311 3859
+ 4453 4454
* 51 4243
* 4315 4243
+ 4456 4457
= 4458 1
+ 3859 4454
+ 4243 4457
= 4461 4446
= 4457 1
+ 3793 3798
+ 4194 4464
+ 3818 3823
+ 4196 4466
= 4467 1
+ 3795 4464
+ 64 4469
+ 3820 4466
+ 3816 4471
= 4472 3835
+ 3820 3842
+ 3818 3849
= 4474 4475
+ 3916 1
+ 5 4477
= 3919 4478
all 4479
spec 34 3795 986
spec 4480 3793 4481
spec 4476 3798 4482
refl 4470
law 4484
subst 4473 4469 4319 4483 4485
spec 4199 4464 4200
subst 4468 4470 4320 4486 4487
* 4310 3859
+ 4204 4489
* 5 4243
* 4314 4243
+ 4491 4492
= 4493 1
+ 4194 4489
+ 4196 4492
= 4496 4197
= 4492 1
* 4310 5
* 4310 3794
+ 4499 4500
* 4314 17
* 4314 3819
+ 4502 4503
= 4504 1
+ 3793 4500
+ 3818 4503
= 4507 3842
= 4503 1
* 112 3794
* 1 4510
* 127 3819
* 5 4512
= 4513 59
= 4512 1
* 734 112
* 3787 127
= 4517 3655
refl 4516
law 4519
subst 4518 734 3794 4215 4520
= 1 4517
* 3787 1
* 127 260
= 4523 4524
all 3677
spec 86 112 986
spec 4526 17 4527
spec 4525 112 4528
subst 4522 4516 4510 4529 4520
subst 4515 4516 4042 4521 4530
subst 4515 4042 3797 4056 4531
refl 4511
law 4533
subst 4514 4510 3797 4532 4534
* 4314 1
* 5 3663
= 4536 4537
spec 85 112 3660
spec 4538 3794 4539
subst 4509 4511 3798 4535 4540
refl 4506
law 4542
subst 4508 4500 3798 4541 4543
+ 1 4503
= 4504 4545
= 4502 1
* 1 148
* 5 146
= 4549 59
spec 4213 5 4214
refl 4548
law 4552
subst 4550 148 3792 4551 4553
spec 4538 5 4539
subst 4547 4548 3793 4554 4555
refl 4501
law 4557
subst 4546 4499 3793 4556 4558
subst 4505 4506 4464 4544 4559
* 4314 25
+ 4502 4536
= 4561 4562
* 17 229
* 4564 8
* 4564 5
* 4564 1
+ 4566 4567
= 4565 4568
all 4569
spec 74 4310 986
spec 4570 5 4571
spec 4563 3794 4572
subst 4498 4501 4464 4560 4573
refl 4495
law 4575
subst 4497 4489 4464 4574 4576
+ 1 4492
= 4493 4578
refl 4490
law 4580
subst 4579 4204 4194 4209 4581
subst 4494 4495 4465 4577 4582
* 4315 1
+ 59 4536
= 4584 4585
spec 79 4310 3229
spec 4586 3859 4587
subst 4463 4490 4465 4583 4588
subst 4463 4465 4320 4488 4589
refl 4460
law 4591
subst 4462 4454 4320 4590 4592
+ 1 4457
= 4458 4594
= 4456 1
* 51 3794
+ 301 4597
* 51 3819
+ 2661 4599
= 4600 1
+ 5 4597
+ 17 4599
= 4603 25
spec 56 3794 986
refl 4602
law 4606
subst 4604 4597 3794 4605 4607
+ 1 4599
= 4600 4609
spec 56 5 986
refl 4598
law 4612
subst 4610 301 5 4611 4613
subst 4601 4602 3859 4608 4614
* 51 25
+ 2661 55
= 4616 4617
* 51 8
+ 301 55
= 4619 4620
all 4621
spec 74 51 986
spec 4622 5 4623
spec 4618 3794 4624
subst 4596 4598 3859 4615 4625
refl 4455
law 4627
subst 4595 4453 3859 4626 4628
subst 4459 4460 4321 4593 4629
* 4316 1
+ 55 4584
= 4631 4632
spec 3321 4311 3322
spec 4633 3859 4634
subst 4318 4455 4321 4630 4635
subst 4318 4321 4241 4452 4636
* 4312 820
* 4316 3788
= 4639 4631
refl 4638
law 4641
subst 4640 820 3859 4219 4642
* 1 3788
= 3789 4644
= 342 1
+ 4311 51
+ 4315 51
= 4648 1
+ 51 4310
+ 1 4650
+ 5 255
+ 51 8
= 4652 4653
spec 34 1 986
spec 33 51 4655
spec 4654 4310 4656
+ 4310 51
+ 1 4658
+ 4314 51
+ 5 4660
= 4661 8
+ 4314 1
+ 1 4314
= 4663 4664
spec 15 4310 986
spec 4665 51 4666
refl 4659
law 4668
subst 4662 4658 4650 4667 4669
+ 4315 1
+ 5 4663
= 4671 4672
spec 22 4310 3098
spec 4673 51 4674
subst 4649 4659 4651 4670 4675
subst 4649 4651 4312 4657 4676
s 4311
= 1 4648
+ 4311 0
s 4680
+ 4315 0
s 4682
= 4683 193
add0 4311
law 4685
refl 4681
law 4687
subst 4684 4680 4311 4686 4688
addS 4311 0
law 4690
subst 4649 4681 4678 4689 4691
refl 4647
law 4693
subst 4679 4647 4678 4692 4694
= 342 193
= 341 1
* 3961 1
* 3298 5
= 4699 1
+ 55 260
+ 301 4017
= 4702 1
+ 1 260
+ 5 4017
= 4705 8
spec 4213 1 4214
refl 4704
law 4708
subst 4706 260 4310 4707 4709
+ 1 4017
= 4702 4711
refl 4701
law 4713
subst 4712 55 1 3722 4714
subst 4703 4704 4311 4710 4715
* 3298 1
+ 55 3663
= 4717 4718
spec 3321 112 3322
spec 4719 1 4720
subst 4700 4701 4311 4716 4721
= 341 64
refl 475
law 4724
subst 4723 216 3961 4187 4725
subst 4697 4698 4311 4722 4726
refl 819
law 4728
subst 4696 475 4311 4727 4729
subst 4646 4678 4647 4695 4730
subst 4646 4647 4312 4677 4731
refl 821
law 4733
subst 4645 819 4312 4732 4734
subst 4309 4638 4313 4643 4735
subst 4309 4313 4241 4637 4736
refl 822
law 4738
subst 4308 821 4241 4737 4739
subst 3791 4242 3804 4307 4740
subst 3791 3804 826 4237 4741
gen 4742
gen 4743
gen 4744
gen 4745
mp 831 3786 4746
intro 4747
imp 800 2474
all 4749
imp 4750 89
all 4751
imp 4752 89
imp 204 4753
all 4754
spec 4754 1 986
spec 92 1 986
mp 92 4756 4757
intro 4758
imp 487 2474
all 4760
imp 4761 89
all 4762
imp 4763 89
imp 447 4764
imp 4754 4765
all 4766
= 7 0
imp 4768 89
all 4769
imp 4770 89
imp 4771 809
all 4772
imp 4773 89
all 4774
imp 4775 89
imp 97 4776
ind 4754
* 6 112
s 4779
* 4780 1
* 503 0
s 4782
= 4781 4783
imp 4784 89
all 4785
imp 4786 89
imp 4771 4787
all 4788
spec 4774 0 986
spec 181 1 986
imp 97 186
imp 1671 4792
= 217 17
imp 4794 89
all 4795
imp 4796 89
imp 108 1711
imp 4797 4798
all 4799
spec 125 193 986
spec 4800 0 4801
spec 4793 1 4802
mp 4771 4803 986
spec 97 1 986
mp 97 4804 4805
mp 180 4791 4806
intro 4807
dne 4808
intro 4809
gen 4810
mp 4789 4790 4811
intro 4812
intro 4813
mp 4777 4778 4814
spec 2406 5 2407
mp 102 4816 2409
mp 447 4817 986
mp 204 986 4818
= 7 340
imp 4820 89
all 4821
imp 4822 89
* 1827 17
s 4824
= 2484 4825
imp 4826 89
all 4827
imp 4828 89
imp 4823 4829
all 4830
imp 4831 89
all 4832
imp 4833 89
* 765 5
= 4835 2705
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
= 169 112
imp 4842 89
all 4843
imp 4844 89
= 113 112
imp 4846 89
all 4847
imp 4848 89
* 867 5
= 4850 2717
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 2465 4857
imp 2642 4858
imp 1825 4859
imp 1818 4860
imp 1289 1875
imp 397 4862
all 4863
* 948 5
s 2750
= 4865 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 447 4873
imp 600 4874
imp 4864 4875
imp 1871 4876
all 4877
= 255 316
imp 4879 89
all 4880
imp 4881 89
= 59 953
imp 4883 89
all 4884
imp 4885 89
imp 749 4886
imp 397 4887
all 4888
* 1051 5
* 2048 1
s 4891
= 4890 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 447 4899
imp 760 4900
imp 4889 4901
imp 4882 4902
all 4903
all 4904
spec 781 112 986
spec 4905 17 4906
spec 4878 17 4907
spec 4861 5 4908
mp 745 4909 986
mp 756 4910 986
spec 92 17 986
mp 4849 4911 4912
mp 4845 4913 986
= 7 452
imp 4915 89
all 4916
imp 4917 89
* 2858 17
s 4919
= 2890 4920
imp 4921 89
all 4922
imp 4923 89
imp 4918 4924
all 4925
imp 4926 89
all 4927
imp 4928 89
= 7 1206
imp 4930 89
all 4931
imp 4932 89
* 2150 1
* 2183 17
s 4935
= 4934 4936
imp 4937 89
all 4938
imp 4939 89
imp 4933 4940
all 4941
imp 4942 89
all 4943
imp 4944 89
* 127 4920
+ 4946 17
* 2858 4947
s 4948
= 2890 4949
imp 4950 89
all 4951
imp 4952 89
imp 4918 4953
all 4954
* 17 2705
+ 4956 1
spec 4943 4957 986
* 1051 1
= 4959 5
imp 4960 89
all 4961
imp 4962 89
s 2967
* 2538 4964
* 112 4964
+ 4966 5
* 1827 4967
s 4968
= 1 4949
* 2858 1
s 4971
* 127 4972
+ 4973 1
* 2858 4974
s 4975
* 2860 4972
= 4976 4977
* 2183 1
s 4979
* 5 4980
+ 4981 1
* 2183 4982
s 4983
* 2183 5
s 4985
* 4986 4980
= 4984 4987
all 4988
spec 792 1827 986
spec 4989 112 4990
spec 4978 5 4991
refl 4969
law 4993
subst 4970 4969 4965 4992 4994
= 1 127
imp 4996 89
* 2860 4920
= 2890 4998
imp 4999 89
all 5000
imp 5001 89
* 2183 229
s 5003
= 4959 5004
imp 5005 89
all 5006
imp 5007 89
* 5004 5
= 4959 5009
imp 5010 89
all 5011
imp 5012 89
imp 5008 5013
= 2810 17
imp 5015 89
all 5016
imp 5017 89
= 2810 69
imp 5019 89
all 5020
imp 5021 89
imp 5018 5022
all 5023
* 193 218
s 5025
spec 693 5026 986
spec 5024 2538 5027
spec 5014 4964 5028
= 7 229
imp 5030 89
all 5031
imp 5032 89
= 4934 5004
imp 5034 89
all 5035
imp 5036 89
imp 2887 5037
spec 5038 1 986
spec 210 1 986
spec 209 127 5040
spec 696 1 986
spec 695 127 5042
mp 4918 5043 986
mp 1093 5041 5044
mp 4997 5045 986
mp 5033 5039 5046
mp 2894 5029 5047
mp 5002 986 5048
intro 5049
* 2183 112
s 5051
* 5004 5052
= 4934 5053
imp 5054 89
all 5055
imp 5056 89
refl 1
law 5058
subst 272 1 127 986 5059
* 1206 953
s 5061
* 5062 1
= 5063 5
imp 5064 89
all 5065
imp 5066 89
* 4964 2538
= 1 4998
* 2860 1
* 1 2860
= 5070 5071
spec 66 2538 986
spec 5072 4964 5073
refl 4965
law 5075
subst 5069 4965 5068 5074 5076
* 452 316
s 5078
* 5079 1
= 5080 4920
imp 5081 89
all 5082
imp 5083 89
= 5063 5052
imp 5085 89
all 5086
imp 5087 89
* 5052 5
= 5063 5089
imp 5090 89
all 5091
imp 5092 89
imp 5088 5093
* 1421 1056
s 5095
* 5096 1
= 5097 17
imp 5098 89
all 5099
imp 5100 89
= 5097 69
imp 5102 89
all 5103
imp 5104 89
imp 5101 5105
all 5106
* 340 218
s 5108
spec 693 5109 986
spec 5107 4964 5110
spec 5094 2538 5111
* 5109 17
= 5113 4964
spec 5082 17 986
mp 5114 5115 986
intro 5116
mp 5084 5112 5117
subst 5067 5068 4965 5077 5118
subst 5057 127 1 5060 5119
mp 5002 986 5120
intro 5121
mp 4997 5050 5122
intro 5123
dne 5124
subst 4963 4965 4969 4995 5125
intro 5126
gen 5127
mp 4955 4958 5128
intro 5129
mp 4945 986 5130
intro 5131
gen 5132
mp 4838 986 5133
intro 5134
dne 5135
mp 4929 986 5136
intro 5137
gen 5138
mp 4841 4914 5139
intro 5140
dne 5141
mp 4834 986 5142
intro 5143
gen 5144
mp 4752 4819 5145
intro 5146
dne 5147
intro 5148
intro 5149
gen 5150
mp 4767 4815 5151
mp 4755 4759 5152
intro 5153
intro 5154
gen 5155
gen 5156
mp 818 4748 5157
intro 5158
s 148
* 17 5160
+ 5161 5
* 112 5162
s 5163
= 5164 1
* 17 17
* 5 5166
* 1 5167
* 1 17
+ 5169 3816
+ 5168 5170
+ 51 5171
s 734
* 5173 5160
= 1 5174
= 5174 1
+ 51 3816
+ 51 5169
* 5177 5178
+ 51 3794
+ 51 3792
* 5180 5181
= 5182 1
+ 5168 3816
+ 5178 5184
* 5 3797
+ 5186 3794
+ 5181 5187
= 5188 1
+ 5169 5184
+ 51 5190
+ 3792 5187
+ 51 5192
= 5193 255
+ 5186 1
+ 3792 5195
+ 3792 1
+ 5186 5197
= 5196 5198
+ 3817 8
+ 3817 1
+ 5 5201
= 5200 5202
all 5203
spec 34 5169 986
spec 5204 5168 5205
spec 5199 3816 5206
refl 5191
law 5208
subst 5194 5190 5171 5207 5209
+ 5181 1
+ 51 5197
= 5211 5212
+ 3317 1
= 5214 4653
all 5215
spec 23 51 986
spec 5216 5169 5217
spec 5213 5184 5218
subst 5189 5191 5172 5210 5219
* 51 5178
* 3816 5178
+ 5221 5222
* 51 5181
* 3794 5181
+ 5224 5225
= 5226 1
+ 5178 5222
+ 5181 5225
= 5229 5211
= 5225 1
+ 3816 5168
+ 3794 1
+ 1 3794
= 5233 5234
spec 15 3816 986
spec 5235 5168 5236
* 3816 5169
+ 4114 5238
* 3794 51
* 3794 3792
+ 5240 5241
= 5242 1
+ 3816 5238
+ 3794 5241
= 5245 5233
= 5241 1
* 1 5166
* 5 5248
* 5 3796
* 17 5250
= 5251 1
* 64 5166
spec 4123 5166 4124
* 59 5166
* 69 3796
* 1 3796
= 5256 5257
= 70 5169
spec 66 5 986
spec 5259 1 5260
refl 5255
law 5262
subst 5258 59 64 5261 5263
= 1 5256
* 148 1
* 112 59
= 5266 5267
all 5268
spec 86 5 986
spec 5269 1 5270
spec 84 5166 5271
subst 5265 5255 5249 5272 5263
subst 5252 5255 5253 5264 5273
subst 5252 5253 5168 5254 5274
* 17 5169
* 5 5276
* 112 3792
* 17 5278
= 5279 70
= 5278 1
* 5169 17
* 3792 1
* 5 260
= 5283 5284
spec 85 17 3660
spec 5285 17 5286
* 70 17
* 148 112
= 5289 4310
= 260 4310
spec 66 17 986
spec 5291 1 5292
refl 5288
law 5294
subst 5290 70 5169 5293 5295
= 1 5289
spec 4053 1 4054
spec 5268 17 5298
subst 5297 5288 5276 5299 5295
subst 5281 5288 5282 5296 5300
subst 5281 5282 5248 5287 5301
refl 5277
law 5303
subst 5280 5276 5248 5302 5304
* 17 260
= 4141 5306
spec 5269 17 5270
spec 5307 5169 5308
subst 5247 5277 5249 5305 5309
subst 5247 5249 5168 5275 5310
refl 5244
law 5312
subst 5246 5238 5168 5311 5313
+ 1 5241
= 5242 5315
spec 53 3816 986
refl 5239
law 5318
subst 5316 4114 3816 5317 5319
subst 5243 5244 5232 5314 5320
* 3794 255
+ 5240 4141
= 5322 5323
* 3819 8
* 3819 5
+ 5326 4047
= 5325 5327
all 5328
spec 74 3816 986
spec 5329 51 5330
spec 5324 5169 5331
subst 5231 5239 5232 5321 5332
subst 5231 5232 5184 5237 5333
refl 5228
law 5335
subst 5230 5222 5184 5334 5336
+ 1 5225
= 5226 5338
= 5224 1
* 51 51
* 51 5169
+ 5341 5342
* 51 3792
+ 5341 5344
= 5345 1
+ 51 5342
+ 51 5344
= 5348 255
spec 56 5169 986
refl 5347
law 5351
subst 5349 5342 5169 5350 5352
+ 1 5344
= 5345 5354
spec 56 51 986
refl 5343
law 5357
subst 5355 5341 51 5356 5358
subst 5346 5347 5178 5353 5359
* 51 255
+ 5341 55
= 5361 5362
spec 4622 51 4623
spec 5363 5169 5364
subst 5340 5343 5178 5360 5365
refl 5223
law 5367
subst 5339 5221 5178 5366 5368
subst 5227 5228 5185 5337 5369
* 5180 1
+ 55 4141
= 5371 5372
spec 3321 3816 3322
spec 5373 5178 5374
subst 5183 5223 5185 5370 5375
subst 5183 5185 5172 5220 5376
* 5177 783
* 5180 5160
= 5379 5371
= 5160 1
+ 5169 51
+ 1 3792
= 5197 5383
spec 15 5169 986
spec 5384 51 5385
s 5169
+ 3792 51
= 1 5388
= 5388 1
+ 5169 0
s 5391
+ 3792 0
s 5393
= 5394 193
add0 5169
law 5396
refl 5392
law 5398
subst 5395 5391 5169 5397 5399
addS 5169 0
law 5401
subst 5390 5392 5387 5400 5402
refl 5382
law 5404
subst 5389 5382 5387 5403 5405
= 5160 193
refl 783
law 5408
subst 5407 70 5169 5293 5409
subst 5381 5387 5382 5406 5410
subst 5381 5382 5178 5386 5411
refl 5378
law 5413
subst 5380 783 5178 5412 5414
* 1 5160
= 5174 5416
= 5173 1
+ 3816 51
spec 5235 51 5236
s 3816
+ 3794 51
= 1 5422
= 5422 1
+ 3816 0
s 5425
+ 3794 0
s 5427
= 5428 193
add0 3816
law 5430
refl 5426
law 5432
subst 5429 5425 3816 5431 5433
addS 3816 0
law 5435
subst 5424 5426 5421 5434 5436
refl 5419
law 5438
subst 5423 5419 5421 5437 5439
= 5173 193
spec 5291 5 5292
refl 788
law 5443
subst 5441 69 3816 5442 5444
subst 5418 5421 5419 5440 5445
subst 5418 5419 5177 5420 5446
refl 789
law 5448
subst 5417 788 5177 5447 5449
subst 5176 5378 5179 5415 5450
subst 5176 5179 5172 5377 5451
subst 5175 789 5172 5452 5449
+ 5171 51
+ 3792 3794
+ 5186 5455
+ 5456 51
= 5457 1
+ 51 5170
+ 5168 5459
+ 5186 255
+ 51 5195
= 5461 5462
* 17 3822
+ 5464 8
+ 5464 1
+ 5 5466
= 5465 5467
all 5468
spec 34 5168 986
spec 5469 51 5470
spec 5463 5170 5471
+ 5170 51
+ 5168 5473
+ 5455 51
+ 5186 5475
= 5476 5195
= 5475 1
+ 5169 5177
+ 3792 255
= 5480 5212
spec 5204 51 5205
spec 5481 3816 5482
+ 5169 5419
+ 3792 5422
= 5485 5197
refl 5484
law 5487
subst 5486 5419 5177 5420 5488
+ 5455 1
+ 3792 5233
= 5490 5491
+ 3817 5
+ 5493 1
= 5494 5200
all 5495
spec 23 5169 986
spec 5496 3816 5497
spec 5492 51 5498
subst 5478 5484 5479 5489 5499
subst 5478 5479 5459 5483 5500
refl 5474
law 5502
subst 5477 5473 5459 5501 5503
+ 5456 1
+ 5186 5490
= 5505 5506
+ 5464 5
+ 5508 1
= 5509 5465
all 5510
spec 23 5168 986
spec 5511 5170 5512
spec 5507 51 5513
subst 5458 5474 5460 5504 5514
subst 5458 5460 5172 5472 5515
s 5171
= 1 5457
+ 5171 0
s 5519
+ 5456 0
s 5521
= 5522 193
add0 5171
law 5524
refl 5520
law 5526
subst 5523 5519 5171 5525 5527
addS 5171 0
law 5529
subst 5458 5520 5517 5528 5530
refl 5454
law 5532
subst 5518 5454 5517 5531 5533
= 5164 193
= 5163 1
* 1 3816
+ 5537 5
+ 1 5538
* 17 5539
* 5 3794
+ 5541 17
+ 5 5542
* 112 5543
= 5544 1
* 17 5538
+ 70 5546
* 112 5542
+ 148 5548
= 5549 1
+ 5169 5546
+ 3792 5548
= 5552 5197
= 5548 1
* 17 5537
+ 5555 69
* 112 5541
+ 5557 734
= 5558 1
+ 5168 69
+ 5186 734
= 5561 5195
refl 5560
law 5563
subst 5562 69 3816 5442 5564
+ 1 734
= 5558 5566
= 5557 1
* 17 3816
* 1 5569
* 5 4510
= 5571 59
= 4510 1
* 3816 17
spec 5307 17 5308
* 69 17
= 4516 4310
refl 5576
law 5578
subst 5577 69 3816 5442 5579
= 1 4516
* 734 1
* 112 70
= 5582 5583
spec 4053 5 4054
spec 5584 17 5585
subst 5581 5576 5569 5586 5579
subst 5573 5576 5574 5580 5587
subst 5573 5574 5167 5575 5588
refl 5570
law 5590
subst 5572 5569 5167 5589 5591
* 5169 3816
spec 5285 3816 5286
* 70 3816
* 148 3794
= 5596 3795
refl 5595
law 5598
subst 5597 70 5169 5293 5599
= 1 5596
spec 5268 3816 5298
subst 5601 5595 5555 5602 5599
subst 5568 5595 5593 5600 5603
subst 5568 5593 5570 5594 5604
subst 5568 5570 5168 5592 5605
refl 5556
law 5607
subst 5567 5555 5168 5606 5608
subst 5559 5560 5184 5565 5609
+ 5541 1
* 112 5611
+ 5557 260
= 5612 5613
spec 4020 5537 4021
spec 5614 5 5615
subst 5554 5556 5184 5610 5616
refl 5551
law 5618
subst 5553 5546 5184 5617 5619
+ 1 5548
= 5549 5621
refl 5547
law 5623
subst 5622 70 5169 5293 5624
subst 5550 5551 5190 5620 5625
spec 4020 1 4021
spec 3165 5538 5627
subst 5545 5547 5190 5626 5628
subst 5545 5190 5171 5207 5629
= 5163 260
= 5162 1
+ 5538 1
+ 5542 5
= 5634 1
+ 5537 13
+ 5541 8
+ 5 5611
= 5637 5638
* 17 3819
+ 5640 8
+ 5640 1
+ 5 5642
= 5641 5643
all 5644
spec 34 5537 986
spec 5645 1 5646
spec 5639 5 5647
+ 5537 8
+ 5541 18
= 5650 5611
refl 5649
law 5652
subst 5651 8 13 3367 5653
+ 5542 1
+ 5541 25
= 5655 5656
+ 5640 5
+ 5658 1
= 5659 5641
all 5660
spec 23 5537 986
spec 5661 5 5662
spec 5657 1 5663
subst 5635 5649 5636 5654 5664
subst 5635 5636 5539 5648 5665
= 5162 13
= 5161 1
* 5 5178
* 17 5181
= 5670 1
+ 5 5537
spec 2443 5537 2444
* 5 5169
+ 3149 5674
* 17 3792
+ 3152 5676
= 5677 1
+ 5 5674
+ 17 5676
= 5680 25
= 5676 1
* 64 17
spec 4123 17 4124
* 59 17
* 69 112
= 5686 4310
refl 5685
law 5688
subst 5687 59 64 5261 5689
= 1 5686
spec 84 17 5271
subst 5691 5685 5674 5692 5689
subst 5682 5685 5683 5690 5693
subst 5682 5683 5537 5684 5694
refl 5679
law 5696
subst 5681 5674 5537 5695 5697
+ 1 5676
= 5677 5699
refl 5675
law 5701
subst 5700 3149 5 3175 5702
subst 5678 5679 5672 5698 5703
spec 3182 5169 3183
subst 5671 5675 5672 5704 5705
subst 5671 5672 5538 5673 5706
= 5161 70
refl 784
law 5709
subst 5708 783 5178 5412 5710
subst 5668 5669 5538 5707 5711
refl 785
law 5713
subst 5667 784 5538 5712 5714
subst 5632 5633 5539 5666 5715
refl 786
law 5717
subst 5631 785 5539 5716 5718
subst 5536 5540 5171 5630 5719
refl 787
law 5721
subst 5535 786 5171 5720 5722
subst 5165 5517 5454 5534 5723
subst 5165 5454 5172 5516 5724
subst 5165 5172 789 5453 5725
gen 5726
gen 5727
gen 5728
mp 793 5159 5729
intro 5730
* 1484 5
* 5109 1
s 5733
= 5732 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
= 58 229
imp 5742 89
all 5743
spec 1824 193 986
spec 553 1 986
mp 553 5745 5746
= 113 127
imp 5748 89
all 5749
imp 5750 89
imp 913 186
imp 1633 5752
spec 4800 17 4801
spec 5753 112 5754
+ 193 5
= 5756 17
spec 798 5 986
+ 6 17
= 5759 1
+ 51 13
+ 168 5
= 1 5762
= 5762 1
+ 51 17
+ 5765 5
= 5766 1
+ 51 18
= 5768 255
refl 4653
law 5770
subst 5769 8 13 3367 5771
+ 5765 1
+ 51 25
= 5773 5774
spec 5216 5 5217
spec 5775 1 5776
subst 5767 4653 5761 5772 5777
= 5762 13
= 168 1
+ 5 51
spec 2443 51 2444
+ 17 51
= 1 5783
= 5783 1
+ 5 0
s 5786
+ 17 0
s 5788
= 5789 193
add0 5
law 5791
refl 5787
law 5793
subst 5790 5786 5 5792 5794
addS 5 0
law 5796
subst 5785 5787 6 5795 5797
refl 5781
law 5799
subst 5784 5781 6 5798 5800
subst 5780 5781 3317 5782 5801
refl 7
law 5803
subst 5779 6 3317 5802 5804
subst 5764 5214 5761 5778 5805
subst 5763 7 5761 5806 5804
+ 255 5
spec 5216 1 5217
spec 5215 5 5809
= 5759 42
= 6 1
+ 1 51
spec 15 1 986
spec 14 51 5814
= 1 5781
= 5781 1
+ 1 0
s 5818
= 5787 193
add0 1
law 5821
refl 5819
law 5823
subst 5820 5818 1 5822 5824
addS 1 0
law 5826
subst 5817 5819 193 5825 5827
refl 5813
law 5829
subst 5816 5813 193 5828 5830
subst 5812 5813 255 5815 5831
refl 5756
law 5833
subst 5811 193 255 5832 5834
subst 5760 5808 5761 5810 5835
subst 5760 5761 7 5807 5836
subst 5760 7 17 986 5837
mp 5757 5758 5838
intro 5839
mp 800 5755 5840
mp 5751 5841 986
mp 2465 5747 5842
* 1986 5
s 5080
= 5844 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
* 1484 1
* 1483 1483
* 1483 5854
s 5855
= 5853 5856
imp 5857 89
all 5858
= 255 1483
imp 5860 89
all 5861
imp 5862 89
spec 732 761 986
= 255 341
imp 5865 89
all 5866
imp 5867 89
imp 397 5868
imp 2650 5869
spec 681 168 986
spec 5870 229 5871
mp 2646 5872 2682
mp 1871 5873 986
mp 5863 5864 5874
* 452 953
s 5876
* 5877 5
s 5063
= 5878 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
* 340 17
* 340 1985
* 5887 5888
+ 5889 5
* 1986 5890
= 5891 5845
imp 5892 89
all 5893
imp 5894 89
* 216 1483
* 398 5896
+ 5897 1
spec 5884 5898 986
* 1484 5898
* 5109 5897
s 5901
= 5900 5902
spec 5893 5897 986
= 5891 1
* 1484 5897
+ 5906 5853
* 1986 5889
+ 5908 5844
= 5909 1
+ 5906 5856
* 1985 1985
* 1985 5912
s 5913
+ 5908 5914
= 5915 1
* 866 5897
s 5917
+ 5906 5918
* 1879 5889
s 5920
+ 5908 5921
= 5922 1
+ 1484 866
* 5924 5897
s 5925
+ 1986 1879
* 5927 5889
s 5928
* 1 5889
s 5930
= 5929 5931
= 1 5079
= 5079 1
+ 216 168
* 5935 218
s 5936
+ 340 216
* 5938 316
s 5939
= 5940 1
+ 1483 866
s 5942
= 1 5927
+ 1986 1
+ 1985 1
s 5946
= 5945 5947
spec 11 1483 986
spec 5948 866 5949
refl 5924
law 5951
subst 5944 5924 5943 5950 5952
= 5940 193
* 5938 1
+ 459 475
= 5955 5956
+ 452 5
* 5958 1
* 452 1
+ 5960 59
= 5959 5961
all 5962
spec 80 216 986
spec 5963 168 5964
spec 5957 218 5965
refl 5937
law 5967
subst 5954 5936 5942 5966 5968
subst 5941 5943 5924 5953 5969
* 1 316
s 5971
= 5079 5972
+ 216 17
s 5974
= 1 5938
addS 216 17
law 5977
refl 5935
law 5979
subst 5976 5935 5975 5978 5980
= 452 193
+ 340 112
= 1 5983
refl 5974
law 5985
subst 5984 5974 127 986 5986
refl 340
law 5988
subst 5982 127 5974 5987 5989
subst 3329 5975 5935 5981 5990
refl 5109
law 5992
subst 5973 340 5935 5991 5993
subst 5934 5937 5924 5970 5994
subst 5933 5109 5924 5995 5993
refl 5926
law 5997
subst 5932 5924 5109 5996 5998
+ 5906 5917
s 6000
+ 5908 5920
s 6002
= 6003 193
= 1 5928
* 5927 1
* 1986 1
* 1879 1
+ 6007 6008
= 6006 6009
+ 5877 5
* 6011 1
* 5877 1
+ 6013 59
= 6012 6014
all 6015
spec 80 1484 986
spec 6016 866 6017
spec 6010 5897 6018
refl 5925
law 6020
subst 6005 5925 6000 6019 6021
refl 6001
law 6023
subst 6004 6000 5925 6022 6024
addS 5906 5917
law 6026
subst 5923 6001 5926 6025 6027
subst 5923 5926 5902 5999 6028
+ 5908 193
= 5915 6030
= 1 5920
= 5920 1
* 168 398
* 218 5896
* 6034 6035
* 316 5888
* 1 6037
= 6038 5913
* 216 5887
= 1 6040
= 6040 1
* 168 5
* 216 6043
* 216 17
* 340 6045
= 6046 459
refl 6044
law 6048
subst 6047 6043 218 986 6049
+ 5541 3792
+ 3816 6051
+ 5 6052
= 1 6046
= 6046 1
+ 5 3816
* 3961 6056
* 3298 3799
= 6058 1
+ 6056 6051
+ 3799 1
+ 17 5233
= 6061 6062
spec 3055 3816 3056
spec 6063 6051 6064
* 51 6056
* 112 6056
+ 6066 6067
* 51 3799
* 127 3799
+ 6069 6070
= 6071 1
+ 6056 6067
+ 3799 6070
= 6074 6061
= 6070 1
+ 3792 5541
+ 1 3817
= 5201 6078
spec 15 3792 986
spec 6079 5541 6080
* 112 3816
+ 148 6082
* 127 3794
+ 146 6084
= 6085 1
+ 3792 6082
+ 3817 6084
= 6088 5201
= 6084 1
* 5 734
* 17 3787
= 6092 70
refl 6091
law 6094
subst 6093 734 3794 4215 6095
* 3792 17
* 3817 1
* 17 3663
= 6098 6099
spec 5269 112 5270
spec 6100 17 6101
* 148 17
* 146 112
= 6104 4310
refl 6103
law 6106
subst 6105 148 3792 4551 6107
= 1 6104
* 146 1
* 127 70
= 6110 6111
spec 4526 5 4527
spec 6112 17 6113
subst 6109 6103 6082 6114 6107
subst 6090 6103 6097 6108 6115
subst 6090 6097 6091 6102 6116
subst 6090 6091 5541 6096 6117
refl 6087
law 6119
subst 6089 6082 5541 6118 6120
+ 1 6084
= 6085 6122
refl 6083
law 6124
subst 6123 148 3792 4551 6125
subst 6086 6087 6077 6121 6126
* 127 25
+ 146 3663
= 6128 6129
* 229 8
+ 3665 3314
= 6131 6132
all 6133
spec 74 112 986
spec 6134 5 6135
spec 6130 3816 6136
subst 6076 6083 6077 6127 6137
subst 6076 6077 6051 6081 6138
refl 6073
law 6140
subst 6075 6067 6051 6139 6141
+ 1 6070
= 6071 6143
= 6069 1
* 51 3816
+ 301 6146
+ 2661 4597
= 6148 1
+ 5 6146
+ 17 4597
= 6151 25
spec 56 3816 986
refl 6150
law 6154
subst 6152 6146 3816 6153 6155
+ 1 4597
= 6148 6157
refl 6147
law 6159
subst 6158 301 5 4611 6160
subst 6149 6150 6056 6156 6161
spec 4618 3816 4624
subst 6145 6147 6056 6162 6163
refl 6068
law 6165
subst 6144 6066 6056 6164 6166
subst 6072 6073 6060 6142 6167
spec 4719 6056 4720
subst 6059 6068 6060 6168 6169
subst 6059 6060 6053 6065 6170
* 3961 6043
* 3298 6045
= 6173 4717
= 6045 1
* 5765 5
* 3961 17
= 6177 1
+ 301 69
+ 2661 734
= 6180 1
+ 5 69
+ 17 734
= 6183 25
refl 6182
law 6185
subst 6184 69 3816 5442 6186
= 6180 5566
refl 6179
law 6189
subst 6188 301 5 4611 6190
subst 6181 6182 6056 6187 6191
= 4698 4701
spec 3321 17 3322
spec 6193 5 6194
subst 6178 6179 6056 6192 6195
= 6045 5169
= 216 1
spec 1412 51 1413
= 1 4169
= 4169 1
= 4174 193
add0 17
law 6203
refl 5789
law 6205
subst 6202 5788 17 6204 6206
addS 17 0
law 6208
subst 6201 5789 168 6207 6209
refl 5783
law 6211
subst 6200 5783 168 6210 6212
subst 6198 5783 5765 6199 6213
refl 6043
law 6215
subst 6197 168 5765 6214 6216
subst 6175 6176 6056 6196 6217
refl 6172
law 6219
subst 6174 6043 6056 6218 6220
* 1 6045
= 6046 6222
subst 6223 216 3961 4187 6049
subst 6055 6172 6057 6221 6224
subst 6055 6057 6053 6171 6225
subst 6054 6044 6053 6226 6049
+ 5 3792
* 5765 6228
+ 17 3817
* 3961 6230
= 6231 1
+ 3816 5541
+ 6228 6233
+ 3794 5640
+ 6230 6235
= 6236 1
+ 3792 6233
+ 5 6238
+ 3817 6235
+ 17 6240
= 6241 25
= 6240 1
+ 3816 6077
+ 3817 5640
+ 3794 6245
= 6246 5233
refl 6244
law 6248
subst 6247 6077 6051 6081 6249
+ 3817 5233
+ 3794 5201
= 6251 6252
+ 3932 8
+ 3932 1
+ 5 6255
= 6254 6256
all 6257
spec 34 3792 986
spec 6258 3816 6259
spec 6253 5541 6260
subst 6243 6244 6052 6250 6261
refl 6239
law 6263
subst 6242 6238 6052 6262 6264
+ 6230 1
+ 17 5201
= 6266 6267
spec 3055 3792 3056
spec 6268 6233 6269
subst 6237 6239 6053 6265 6270
* 51 6228
* 17 6228
+ 6272 6273
* 51 6230
* 112 6230
+ 6275 6276
= 6277 1
+ 6228 6273
+ 6230 6276
= 6280 6266
= 6276 1
+ 69 5676
* 112 3817
+ 734 6284
= 6285 1
+ 3816 5676
+ 3794 6284
= 6288 5233
= 6284 1
* 3816 112
spec 5307 112 5308
* 734 127
= 6293 3655
refl 5686
law 6295
subst 6294 69 3816 5442 6296
= 1 6293
spec 5584 112 5585
subst 6298 5686 5676 6299 6296
subst 6290 5686 6291 6297 6300
subst 6290 6291 5541 6292 6301
refl 6287
law 6303
subst 6289 5676 5541 6302 6304
+ 1 6284
= 6285 6306
refl 6283
law 6308
subst 6307 69 3816 5442 6309
subst 6286 6287 6233 6305 6310
* 112 25
+ 734 260
= 6312 6313
spec 4020 5 4021
spec 6314 3792 6315
subst 6282 6283 6233 6311 6316
refl 6279
law 6318
subst 6281 6273 6233 6317 6319
+ 1 6276
= 6277 6321
= 6275 1
+ 301 5344
* 51 3817
+ 2661 6325
= 6326 1
+ 5 5344
+ 17 6325
= 6329 25
spec 56 3792 986
refl 6328
law 6332
subst 6330 5344 3792 6331 6333
+ 1 6325
= 6326 6335
refl 6324
law 6337
subst 6336 301 5 4611 6338
subst 6327 6328 6228 6334 6339
spec 4618 3792 4624
subst 6323 6324 6228 6340 6341
refl 6274
law 6343
subst 6322 6272 6228 6342 6344
subst 6278 6279 6234 6320 6345
spec 6193 6228 6194
subst 6232 6274 6234 6346 6347
subst 6232 6234 6053 6271 6348
* 5765 398
* 3961 5887
= 6351 4698
= 5887 1
* 3961 5
* 3298 17
= 6355 1
+ 301 148
+ 2661 146
= 6358 1
+ 5 148
+ 17 146
= 6361 25
refl 6360
law 6363
subst 6362 148 3792 4551 6364
+ 1 146
= 6358 6366
refl 6357
law 6368
subst 6367 301 5 4611 6369
subst 6359 6360 6228 6365 6370
spec 4719 5 4720
subst 6356 6357 6228 6371 6372
= 5887 5169
refl 398
law 6375
subst 6374 216 3961 4187 6376
subst 6353 6354 6228 6373 6377
refl 6350
law 6379
subst 6352 398 6228 6378 6380
* 1 5887
= 6040 6382
refl 6034
law 6384
subst 6383 168 5765 6214 6385
subst 6042 6350 6229 6381 6386
subst 6042 6229 6053 6349 6387
subst 6042 6053 6044 6227 6388
subst 6042 6044 1483 6050 6389
subst 6041 6034 1483 6390 6385
* 1985 1
= 6392 5913
= 1 6037
= 6037 1
* 218 216
* 6396 1483
* 316 340
* 6398 1985
* 1 1985
= 6399 6400
* 316 1
= 6402 5971
spec 66 218 986
spec 6403 216 6404
refl 6397
law 6406
subst 6401 6396 1483 6405 6407
= 1 6399
* 6398 1
* 316 459
= 6410 6411
* 953 5
* 6413 1
* 953 59
= 6414 6415
all 6416
spec 86 218 986
spec 6417 216 6418
spec 6412 1483 6419
subst 6409 6397 6035 6420 6407
subst 6395 6397 5854 6408 6421
refl 6035
law 6423
subst 6394 6035 5854 6422 6424
refl 5855
law 6426
subst 6393 5854 6035 6425 6427
subst 6039 1483 6034 6391 6428
* 5887 1
* 1879 6430
* 6040 6402
= 6431 6432
* 2767 59
* 953 1
* 341 6435
= 6434 6436
all 6437
* 452 17
* 6439 59
* 1031 70
= 6440 6441
all 6442
all 6443
spec 740 168 986
spec 6444 218 6445
spec 6438 398 6446
spec 6433 5896 6447
subst 6033 6036 5855 6429 6448
refl 5917
law 6450
subst 6032 5917 5855 6449 6451
refl 5911
law 6453
subst 6031 5855 5917 6452 6454
subst 5916 5919 5902 6029 6455
+ 5908 1
= 5909 6457
refl 5907
law 6459
subst 6458 5853 5856 986 6460
subst 5910 5911 5902 6456 6461
+ 5889 1
* 1986 6463
+ 5908 6007
= 6464 6465
* 5877 8
+ 5878 6013
= 6467 6468
all 6469
spec 74 1484 986
spec 6470 5897 6471
spec 6466 1 6472
subst 5905 5907 5902 6462 6473
mp 5903 5904 6474
intro 6475
mp 5895 5899 6476
intro 6477
mp 5886 986 6478
intro 6479
gen 6480
mp 5859 5875 6481
intro 6482
dne 6483
mp 5852 986 6484
intro 6485
gen 6486
mp 5744 5843 6487
intro 6488
dne 6489
mp 5741 986 6490
intro 6491
gen 6492
mp 446 986 6493
intro 6494
dne 6495
intro 6496
intro 6497
intro 6498
intro 6499
gen 6500
gen 6501
gen 6502
gen 6503
mp 782 5731 6504
intro 6505
* 3787 69
= 6507 1
* 112 83
* 112 69
* 127 6510
= 6511 1
* 112 4122
* 146 148
= 1 6514
spec 6112 70 6113
refl 736
law 6517
subst 6515 736 6513 6516 6518
= 6511 3663
= 6510 1
* 17 148
= 1 6522
= 6522 1
= 6522 70
refl 4122
law 6526
subst 6525 70 5169 5293 6527
subst 6524 5674 5537 5695 6528
subst 6523 4122 5537 6529 6527
* 17 64
= 6082 1
* 1 69
= 6091 59
refl 6533
law 6535
subst 6534 69 3816 5442 6536
* 5169 5
spec 5285 5 5286
* 70 5
= 6103 5169
refl 6540
law 6542
subst 6541 70 5169 5293 6543
= 1 6103
spec 5268 5 5298
subst 6545 6540 6531 6546 6543
subst 6532 6540 6538 6544 6547
subst 6532 6538 6533 6539 6548
subst 6532 6533 5537 6537 6549
= 6510 260
refl 83
law 6552
subst 6551 59 64 5261 6553
subst 6521 6531 5537 6550 6554
subst 6521 5537 4122 6530 6555
refl 6509
law 6557
subst 6520 83 4122 6556 6558
subst 6512 6513 736 6519 6559
spec 4525 59 4528
subst 6508 6509 736 6560 6561
gen 6562
gen 6563
gen 6564
gen 6565
mp 741 6506 6566
intro 6567
spec 723 1 986
mp 397 6569 986
* 168 1
* 17 5166
s 6572
= 6571 6573
imp 6574 89
all 6575
imp 6576 89
s 59
* 6 6578
= 6579 727
spec 6575 6578 986
s 64
* 193 6582
* 1 1
* 1 6584
s 6585
= 6583 6586
subst 631 5 193 986 2165
s 6
* 6 5
s 6590
* 6589 6591
= 6592 1
+ 6584 6585
+ 6584 6594
+ 6584 6595
+ 1 6596
+ 1 6597
+ 1 6598
+ 51 6599
+ 51 6600
* 193 193
* 193 6602
s 6603
* 6 6
* 6 6605
s 6606
= 1 6607
= 6607 1
+ 6600 51
+ 725 726
+ 725 6611
+ 725 6612
+ 5 6613
+ 5 6614
+ 5 6615
+ 51 6616
+ 6617 51
= 6618 1
+ 6599 51
+ 51 6620
+ 6616 51
+ 51 6622
= 6623 255
= 6622 1
+ 51 6598
+ 1 6626
spec 4654 6598 4656
+ 6598 51
+ 1 6629
+ 6615 51
+ 5 6631
= 6632 8
= 6631 1
+ 51 6597
+ 1 6635
spec 4654 6597 4656
+ 6597 51
+ 1 6638
+ 6614 51
+ 5 6640
= 6641 8
= 6640 1
+ 51 6596
+ 1 6644
spec 4654 6596 4656
+ 6596 51
+ 1 6647
+ 6613 51
+ 5 6649
= 6650 8
= 6649 1
+ 51 6595
+ 6584 6653
+ 725 255
+ 725 1
+ 51 6656
= 6655 6657
+ 5166 8
+ 5166 1
+ 5 6660
= 6659 6661
all 6662
spec 34 6584 986
spec 6663 51 6664
spec 6658 6595 6665
+ 6595 51
+ 6584 6667
+ 6612 51
+ 725 6669
= 6670 6656
= 6669 1
+ 51 6594
+ 6584 6673
spec 6658 6594 6665
+ 6594 51
+ 6584 6676
+ 6611 51
+ 725 6678
= 6679 6656
= 6678 1
+ 51 6585
+ 6584 6682
spec 6658 6585 6665
+ 6585 51
+ 6584 6685
+ 726 51
+ 725 6687
= 6688 6656
+ 726 1
+ 1 726
= 6690 6691
spec 15 6585 986
spec 6692 51 6693
refl 6686
law 6695
subst 6689 6685 6682 6694 6696
+ 6611 1
+ 725 6690
= 6698 6699
+ 5166 5
+ 6701 1
= 6702 6659
all 6703
spec 23 6584 986
spec 6704 6585 6705
spec 6700 51 6706
subst 6681 6686 6683 6697 6707
subst 6681 6683 6673 6684 6708
refl 6677
law 6710
subst 6680 6676 6673 6709 6711
+ 6612 1
+ 725 6698
= 6713 6714
spec 6704 6594 6705
spec 6715 51 6716
subst 6672 6677 6674 6712 6717
subst 6672 6674 6653 6675 6718
refl 6668
law 6720
subst 6671 6667 6653 6719 6721
+ 6613 1
+ 725 6713
= 6723 6724
spec 6704 6595 6705
spec 6725 51 6726
subst 6652 6668 6654 6722 6727
subst 6652 6654 6644 6666 6728
refl 6648
law 6730
subst 6651 6647 6644 6729 6731
+ 6614 1
+ 5 6723
= 6733 6734
spec 22 6596 3098
spec 6735 51 6736
subst 6643 6648 6645 6732 6737
subst 6643 6645 6635 6646 6738
refl 6639
law 6740
subst 6642 6638 6635 6739 6741
+ 6615 1
+ 5 6733
= 6743 6744
spec 22 6597 3098
spec 6745 51 6746
subst 6634 6639 6636 6742 6747
subst 6634 6636 6626 6637 6748
refl 6630
law 6750
subst 6633 6629 6626 6749 6751
+ 6616 1
+ 5 6743
= 6753 6754
spec 22 6598 3098
spec 6755 51 6756
subst 6625 6630 6627 6752 6757
subst 6625 6627 6600 6628 6758
refl 6621
law 6760
subst 6624 6620 6600 6759 6761
+ 6617 1
+ 51 6753
= 6763 6764
spec 5216 6599 5217
spec 6765 51 6766
subst 6619 6621 6601 6762 6767
s 6600
= 1 6618
+ 6600 0
s 6771
+ 6617 0
s 6773
= 6774 193
add0 6600
law 6776
refl 6772
law 6778
subst 6775 6771 6600 6777 6779
addS 6600 0
law 6781
subst 6619 6772 6769 6780 6782
refl 6610
law 6784
subst 6770 6610 6769 6783 6785
= 6607 193
= 6606 1
+ 1 6584
+ 1 6789
+ 51 6790
* 255 6791
+ 5 725
+ 5 6793
+ 51 6794
* 3317 6795
= 6796 1
+ 1 6595
+ 6791 6798
+ 5 6612
+ 6795 6800
= 6801 1
+ 6790 6798
+ 51 6803
+ 6794 6800
+ 51 6805
= 6806 255
= 6805 1
+ 6789 6798
+ 1 6809
+ 6793 6800
+ 5 6811
= 6812 8
= 6811 1
+ 6584 6798
+ 1 6815
+ 725 6800
+ 5 6817
= 6818 8
+ 725 8
+ 5 6656
= 6820 6821
spec 6663 1 6664
spec 6822 6595 6823
refl 6816
law 6825
subst 6819 6815 6597 6824 6826
+ 6793 1
= 6828 6821
spec 22 6584 3098
spec 6829 6798 6830
subst 6814 6816 6598 6827 6831
refl 6810
law 6833
subst 6813 6809 6598 6832 6834
+ 6794 1
+ 5 6828
= 6836 6837
spec 22 6789 3098
spec 6838 6798 6839
subst 6808 6810 6599 6835 6840
refl 6804
law 6842
subst 6807 6803 6599 6841 6843
+ 6795 1
+ 51 6836
= 6845 6846
spec 5216 6790 5217
spec 6847 6798 6848
subst 6802 6804 6600 6844 6849
* 51 6791
* 1 6791
+ 6851 6852
* 51 6795
* 5 6795
+ 6854 6855
= 6856 1
+ 6791 6852
+ 6795 6855
= 6859 6845
= 6855 1
* 1 6790
+ 52 6862
* 5 6794
+ 3149 6864
= 6865 1
+ 1 6862
+ 5 6864
= 6868 8
= 6864 1
* 1 6789
+ 6584 6871
* 5 6793
+ 725 6873
= 6874 6656
* 5 8
+ 725 59
= 6876 6877
spec 73 1 3203
spec 6878 6584 6879
refl 6872
law 6881
subst 6875 6871 6594 6880 6882
spec 6878 6789 6879
subst 6870 6872 6595 6883 6884
refl 6867
law 6886
subst 6869 6862 6595 6885 6887
+ 1 6864
= 6865 6889
refl 6863
law 6891
subst 6890 52 1 3211 6892
subst 6866 6867 6798 6888 6893
spec 3218 6790 3219
subst 6861 6863 6798 6894 6895
refl 6858
law 6897
subst 6860 6852 6798 6896 6898
+ 1 6855
= 6856 6900
= 6854 1
* 51 6790
+ 5341 6903
* 51 6794
+ 5341 6905
= 6906 1
+ 51 6903
+ 51 6905
= 6909 255
= 6905 1
* 51 6789
+ 55 6912
* 51 6793
+ 301 6914
= 6915 1
+ 1 6912
+ 5 6914
= 6918 8
= 6914 1
* 51 6584
+ 55 6921
* 51 725
+ 301 6923
= 6924 1
+ 1 6921
+ 5 6923
= 6927 8
spec 56 6584 986
refl 6926
law 6930
subst 6928 6921 6584 6929 6931
+ 1 6923
= 6924 6933
refl 6922
law 6935
subst 6934 55 1 3722 6936
subst 6925 6926 6789 6932 6937
spec 4622 1 4623
spec 4621 6584 6939
subst 6920 6922 6789 6938 6940
refl 6917
law 6942
subst 6919 6912 6789 6941 6943
+ 1 6914
= 6915 6945
refl 6913
law 6947
subst 6946 55 1 3722 6948
subst 6916 6917 6790 6944 6949
spec 4621 6789 6939
subst 6911 6913 6790 6950 6951
refl 6908
law 6953
subst 6910 6903 6790 6952 6954
+ 1 6905
= 6906 6956
refl 6904
law 6958
subst 6957 5341 51 5356 6959
subst 6907 6908 6791 6955 6960
spec 5363 6790 5364
subst 6902 6904 6791 6961 6962
refl 6853
law 6964
subst 6901 6851 6791 6963 6965
subst 6857 6858 6799 6899 6966
spec 3321 1 3322
spec 3320 6791 6968
subst 6797 6853 6799 6967 6969
subst 6797 6799 6600 6850 6970
* 255 6602
* 3317 6605
= 6973 3318
= 6605 1
* 255 255
* 3317 3317
= 6977 1
+ 255 6789
spec 5215 6789 5809
* 1 255
+ 5361 6981
* 51 3317
* 5 3317
+ 6983 6984
= 6985 1
+ 255 6981
+ 3317 6984
= 6988 5214
= 6984 1
+ 52 6584
+ 3149 725
+ 1 725
= 6992 6993
refl 6991
law 6995
subst 6994 52 1 3211 6996
spec 3218 1 3219
subst 6990 6991 6789 6997 6998
refl 6987
law 7000
subst 6989 6981 6789 6999 7001
+ 1 6984
= 6985 7003
= 6983 1
+ 5341 301
= 7006 1
+ 51 55
+ 51 301
= 7009 255
refl 7008
law 7011
subst 7010 55 1 3722 7012
+ 1 301
= 7006 7014
refl 5362
law 7016
subst 7015 5341 51 5356 7017
subst 7007 7008 255 7013 7018
spec 5363 1 5364
subst 7005 5362 255 7019 7020
refl 6982
law 7022
subst 7004 5361 255 7021 7023
subst 6986 6987 6979 7002 7024
spec 3320 255 6968
subst 6978 6982 6979 7025 7026
subst 6978 6979 6791 6980 7027
* 255 193
* 3317 6
= 7030 3318
refl 7029
law 7032
subst 7031 193 255 5832 7033
* 1 6
= 6605 7035
refl 6602
law 7037
subst 7036 193 255 5832 7038
subst 6975 7029 6976 7034 7039
subst 6975 6976 6791 7028 7040
refl 6972
law 7042
subst 6974 6602 6791 7041 7043
* 1 6605
= 6606 7045
refl 6603
law 7047
subst 7046 193 255 5832 7048
subst 6788 6972 6792 7044 7049
subst 6788 6792 6600 6971 7050
refl 6604
law 7052
subst 6787 6603 6600 7051 7053
subst 6609 6769 6610 6786 7054
subst 6609 6610 6601 6768 7055
subst 6608 6604 6601 7056 7053
+ 51 255
+ 51 6789
* 7058 7059
+ 51 3317
+ 51 6793
* 7061 7062
= 7063 1
+ 1 6798
+ 51 7065
+ 7059 7066
+ 5 6800
+ 51 7068
+ 7062 7069
= 7070 1
+ 6789 7066
+ 51 7072
+ 6793 7069
+ 51 7074
= 7075 255
= 7074 1
+ 6584 7066
+ 1 7078
+ 725 7069
+ 5 7080
= 7081 8
= 7080 1
+ 6584 7065
+ 51 7084
+ 725 7068
+ 51 7086
= 7087 255
= 7086 1
spec 6822 6798 6823
subst 7089 6816 6598 6827 7090
refl 7085
law 7092
subst 7088 7084 6598 7091 7093
spec 6658 7065 6665
subst 7083 7085 6626 7094 7095
refl 7079
law 7097
subst 7082 7078 6626 7096 7098
spec 6829 7066 6830
subst 7077 7079 6627 7099 7100
subst 7077 6627 6600 6628 7101
refl 7073
law 7103
subst 7076 7072 6600 7102 7104
+ 7062 1
+ 51 6828
= 7106 7107
spec 5216 6789 5217
spec 7108 7066 7109
subst 7071 7073 6601 7105 7110
* 51 7059
* 255 7059
+ 7112 7113
* 51 7062
* 3317 7062
+ 7115 7116
= 7117 1
+ 7059 7113
+ 7062 7116
= 7120 7106
= 7116 1
+ 1 6594
+ 7059 7123
+ 5 6611
+ 7062 7125
= 7126 1
+ 6789 7123
+ 51 7128
+ 6793 7125
+ 51 7130
= 7131 255
= 7130 1
+ 6584 7123
+ 1 7134
+ 725 7125
+ 5 7136
= 7137 8
spec 6822 6594 6823
refl 7135
law 7140
subst 7138 7134 6798 7139 7141
spec 6829 7123 6830
subst 7133 7135 7065 7142 7143
refl 7129
law 7145
subst 7132 7128 7065 7144 7146
spec 7108 7123 7109
subst 7127 7129 7066 7147 7148
* 1 7059
+ 7112 7150
* 5 7062
+ 7115 7152
= 7153 1
+ 7059 7150
+ 7062 7152
= 7156 7106
= 7152 1
+ 52 6871
+ 3149 6873
= 7160 1
+ 1 6871
+ 5 6873
= 7163 8
refl 7162
law 7165
subst 7164 6871 6594 6880 7166
+ 1 6873
= 7160 7168
refl 7159
law 7170
subst 7169 52 1 3211 7171
subst 7161 7162 7123 7167 7172
spec 3218 6789 3219
subst 7158 7159 7123 7173 7174
refl 7155
law 7176
subst 7157 7150 7123 7175 7177
+ 1 7152
= 7153 7179
= 7115 1
+ 5341 6912
+ 5341 6914
= 7183 1
+ 51 6912
+ 51 6914
= 7186 255
refl 7185
law 7188
subst 7187 6912 6789 6941 7189
= 7183 6945
refl 7182
law 7192
subst 7191 5341 51 5356 7193
subst 7184 7185 7059 7190 7194
spec 5363 6789 5364
subst 7181 7182 7059 7195 7196
refl 7151
law 7198
subst 7180 7112 7059 7197 7199
subst 7154 7155 7124 7178 7200
spec 3320 7059 6968
subst 7122 7151 7124 7201 7202
subst 7122 7124 7066 7149 7203
refl 7119
law 7205
subst 7121 7113 7066 7204 7206
+ 1 7116
= 7117 7208
refl 7114
law 7210
subst 7209 7112 7059 7197 7211
subst 7118 7119 7067 7207 7212
* 7061 1
+ 55 3318
= 7214 7215
spec 3321 255 3322
spec 7216 7059 7217
subst 7064 7114 7067 7213 7218
subst 7064 7067 6601 7111 7219
* 193 1
s 7221
* 7058 7222
* 7061 6591
= 7224 7214
= 6591 1
+ 6789 51
+ 6793 51
= 7228 1
+ 51 6584
+ 1 7230
spec 4654 6584 4656
+ 6584 51
+ 1 7233
+ 725 51
+ 5 7235
= 7236 8
= 6656 6993
spec 15 6584 986
spec 7238 51 7239
refl 7234
law 7241
subst 7237 7233 7230 7240 7242
spec 6829 51 6830
subst 7229 7234 7231 7243 7244
subst 7229 7231 7059 7232 7245
s 6789
= 1 7228
+ 6789 0
s 7249
+ 6793 0
s 7251
= 7252 193
add0 6789
law 7254
refl 7250
law 7256
subst 7253 7249 6789 7255 7257
addS 6789 0
law 7259
subst 7229 7250 7247 7258 7260
refl 7227
law 7262
subst 7248 7227 7247 7261 7263
= 6591 193
= 6590 1
* 255 1
* 3317 5
= 7268 1
+ 55 6584
+ 301 725
= 7271 6993
refl 7270
law 7273
subst 7272 55 1 3722 7274
spec 3320 1 6968
subst 7269 7270 6789 7275 7276
= 6590 64
refl 7221
law 7279
subst 7278 193 255 5832 7280
subst 7266 7267 6789 7277 7281
refl 7222
law 7283
subst 7265 7221 6789 7282 7284
subst 7226 7247 7227 7264 7285
subst 7226 7227 7059 7246 7286
refl 7223
law 7288
subst 7225 7222 7059 7287 7289
* 1 6591
= 6592 7291
s 193
= 6589 1
+ 255 51
+ 3317 51
= 7296 1
+ 51 5813
+ 51 5781
= 7299 255
refl 7298
law 7301
subst 7300 5813 255 5815 7302
spec 5215 51 5809
subst 7297 7298 7058 7303 7304
s 255
= 1 7296
+ 255 0
s 7308
+ 3317 0
s 7310
= 7311 193
add0 255
law 7313
refl 7309
law 7315
subst 7312 7308 255 7314 7316
addS 255 0
law 7318
subst 7297 7309 7306 7317 7319
refl 7295
law 7321
subst 7307 7295 7306 7320 7322
= 6589 193
refl 7293
law 7325
subst 7324 193 255 5832 7326
subst 7294 7306 7295 7323 7327
subst 7294 7295 7058 7305 7328
* 7293 7222
refl 7330
law 7331
subst 7292 7293 7058 7329 7332
subst 6593 7223 7060 7290 7333
subst 6593 7060 6601 7220 7334
subst 6593 6601 6604 7057 7335
subst 6587 193 5 6588 7336
mp 6580 6581 7337
intro 7338
mp 6577 986 7339
intro 7340
gen 7341
mp 196 6570 7342
intro 7343
dne 7344
intro 7345
gen 7346
mp 733 6568 7347
intro 7348
spec 198 1 986
= 0 1
imp 7351 89
imp 397 7352
spec 189 0 986
spec 7353 1 7354
mp 397 7355 986
subst 272 1 0 986 5059
mp 7351 7356 7357
intro 7358
mp 192 7350 7359
intro 7360
gen 7361
mp 724 7349 7362
intro 7363
= 8 216
imp 7365 89
all 7366
imp 7367 89
imp 7368 649
imp 397 7369
all 7370
imp 7371 712
imp 7372 89
imp 7373 89
imp 397 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 720 7379
all 7380
= 8 0
imp 7382 89
all 7383
imp 7384 89
imp 7385 649
imp 397 7386
all 7387
imp 7388 200
imp 7389 89
imp 7390 89
imp 397 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
ind 720
= 59 168
imp 7398 89
all 7399
imp 7400 89
imp 7385 7401
imp 397 7402
all 7403
imp 102 89
imp 7404 7405
imp 7406 89
imp 7407 89
imp 553 7408
imp 7409 89
spec 7394 193 986
mp 553 986 5746
= 255 0
imp 7413 89
all 7414
imp 7415 89
spec 181 0 986
imp 108 397
imp 674 7418
all 7419
spec 125 51 986
spec 7420 1 7421
spec 7419 0 7422
mp 397 7423 986
mp 7385 7424 986
mp 7416 7417 7425
intro 7426
dne 7427
intro 7428
intro 7429
gen 7430
mp 7404 986 7431
mp 102 7432 2409
intro 7433
mp 7407 7412 7434
intro 7435
mp 7410 7411 7436
intro 7437
mp 7396 7397 7438
= 8 340
imp 7440 89
all 7441
imp 7442 89
imp 7443 649
imp 397 7444
all 7445
imp 913 89
imp 7446 7447
imp 7448 89
imp 7449 89
imp 397 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
* 5 168
= 255 7456
imp 7457 89
all 7458
imp 7459 89
* 17 216
= 59 7461
imp 7462 89
all 7463
imp 7464 89
imp 7368 7465
imp 397 7466
all 7467
= 113 7456
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 7468 7473
imp 7474 89
imp 7475 89
imp 7460 7476
imp 7477 89
spec 7453 7035 986
= 255 168
imp 7480 89
all 7481
imp 7482 89
spec 681 1 986
spec 680 6 7484
mp 397 7485 986
spec 553 5 986
mp 7483 7486 7487
mp 7460 986 7488
= 1 168
imp 7490 89
= 70 112
imp 7492 89
all 7493
imp 7494 89
= 70 148
imp 7496 89
all 7497
imp 7498 89
imp 7495 7499
spec 693 1 986
spec 692 5 7501
spec 7500 168 7502
imp 749 630
imp 397 7504
spec 7505 1 986
mp 397 7506 986
spec 695 17 5042
spec 209 168 5040
mp 7368 7509 986
mp 7491 7510 986
mp 487 7508 7511
mp 708 7507 7512
mp 649 7503 7513
mp 7465 986 7514
intro 7515
= 64 7456
spec 7463 5 986
= 5169 7461
subst 272 1 168 986 5059
* 1 216
= 475 7521
spec 66 168 986
spec 7522 5 7523
subst 7519 168 1 7520 7524
mp 7517 7518 7525
intro 7526
mp 7465 986 7527
intro 7528
mp 7491 7516 7529
intro 7530
dne 7531
intro 7532
intro 7533
gen 7534
mp 7468 986 7535
= 8 7456
imp 7537 89
all 7538
imp 7539 89
spec 1404 1 1405
spec 2589 7035 7541
mp 121 7542 986
spec 703 1 986
spec 702 6 7544
mp 7483 7545 7487
mp 7540 7543 7546
mp 7472 7536 7547
intro 7548
mp 7475 7489 7549
intro 7550
mp 7478 7479 7551
intro 7552
intro 7553
mp 121 986 986
intro 7555
intro 7556
mp 713 986 7557
intro 7558
dne 7559
mp 121 7554 7560
intro 7561
mp 711 986 986
intro 7563
intro 7564
mp 713 986 7565
intro 7566
dne 7567
mp 711 7562 7568
intro 7569
mp 714 986 986
intro 7571
intro 7572
mp 716 986 7573
intro 7574
dne 7575
mp 714 7570 7576
intro 7577
mp 716 986 1611
intro 7579
dne 7580
mp 397 7578 7581
intro 7582
mp 717 7583 986
mp 7455 986 7584
intro 7585
gen 7586
mp 719 986 7587
intro 7588
dne 7589
intro 7590
gen 7591
mp 7381 7439 7592
gen 7593
mp 722 7364 7594
intro 7595
+ 3152 1
= 7597 69
imp 7598 89
all 7599
imp 7600 89
= 25 3152
imp 7602 89
all 7603
imp 7604 89
= 113 4006
imp 7606 89
all 7607
imp 7608 89
+ 4006 1
= 7610 5
imp 7611 89
all 7612
imp 7613 89
imp 7614 121
imp 7609 7615
spec 2590 3149 2591
spec 7616 59 7617
= 5 3149
imp 2130 121
spec 110 5 986
spec 7620 3149 7621
= 1 3152
refl 3149
law 7624
subst 7623 3149 5 3175 7625
mp 7619 7622 7626
mp 7605 7618 7627
= 7610 148
imp 7629 89
all 7630
imp 7631 89
imp 397 7632
imp 4849 7633
= 147 4017
imp 7635 89
all 7636
imp 7637 89
imp 108 7638
imp 2642 7639
all 7640
= 1085 112
imp 7642 89
all 7643
imp 7644 89
* 229 17
+ 7646 1
= 7647 148
imp 7648 89
all 7649
imp 7650 89
imp 108 7651
imp 7645 7652
all 7653
all 7654
spec 157 5 986
spec 7655 5 7656
spec 7641 51 7657
spec 7634 1 7658
mp 1646 7659 1648
mp 397 7660 986
mp 7601 7628 7661
intro 7662
gen 7663
gen 7664
mp 704 7596 7665
intro 7666
+ 5783 1
= 7668 5781
imp 7669 89
all 7670
imp 7671 89
= 3884 18
imp 7673 89
all 7674
imp 7675 89
imp 7676 2587
all 7677
spec 166 5 986
spec 7678 1 7679
spec 164 51 7680
= 169 5781
imp 7682 89
all 7683
imp 7684 89
= 7668 168
imp 7686 89
all 7687
imp 7688 89
+ 4169 1
= 7690 216
imp 7691 89
all 7692
imp 7693 89
= 7690 5
imp 7695 89
all 7696
imp 7697 89
imp 1711 7698
imp 7694 7699
+ 3330 1
= 7701 17
imp 7702 89
all 7703
imp 7704 89
= 7701 5
imp 7706 89
all 7707
imp 7708 89
imp 108 7709
imp 7705 7710
all 7711
spec 125 5781 986
spec 7712 6 7713
spec 7700 5813 7714
= 5781 6
imp 5785 7698
spec 110 5781 986
spec 7717 6 7718
refl 6
law 7720
subst 7490 6 3317 5802 7721
subst 5785 3317 6 7722 5782
mp 7716 7719 7723
mp 7689 7715 7724
= 7 5781
imp 7726 89
all 7727
imp 7728 89
= 217 168
imp 7730 89
all 7731
imp 7732 89
imp 186 1711
imp 7733 7734
spec 1724 193 1725
spec 7735 5813 7736
mp 173 7737 986
= 193 5813
imp 5812 186
spec 110 193 986
spec 7740 5813 7741
subst 5816 5813 255 5815 5830
subst 5812 255 5813 7743 5832
mp 7739 7742 7744
mp 7729 7738 7745
mp 7685 7725 7746
mp 7672 7681 7747
intro 7748
gen 7749
gen 7750
mp 697 7667 7751
intro 7752
= 3663 734
imp 7754 89
all 7755
imp 7756 89
* 112 64
= 7758 69
spec 7755 64 986
* 127 3816
= 7761 1
* 260 5
* 4017 17
= 7764 5169
refl 7763
law 7766
subst 7765 260 17 986 7767
= 1 7764
spec 4526 1 4527
spec 4052 5 7770
subst 7769 7763 7758 7771 7767
subst 7762 7763 69 7768 7772
mp 7759 7760 7773
intro 7774
mp 7757 986 7775
intro 7776
gen 7777
mp 685 986 7778
intro 7779
dne 7780
intro 7781
gen 7782
gen 7783
gen 7784
mp 694 7753 7785
intro 7786
+ 5341 1
= 7788 69
imp 7789 89
all 7790
imp 7791 89
= 255 5341
imp 7793 89
all 7794
imp 7795 89
= 7788 5
imp 7797 89
all 7798
imp 7799 89
imp 7800 397
imp 7796 7801
spec 7420 5341 7421
spec 7802 59 7803
= 51 5341
= 51 1
imp 7806 397
spec 110 51 986
spec 7807 5341 7808
= 1 5341
refl 5341
law 7811
subst 7810 5341 51 5356 7812
mp 7805 7809 7813
mp 7796 7804 7814
= 7788 148
imp 7816 89
all 7817
imp 7818 89
imp 397 7819
imp 259 7820
= 2662 4017
imp 7822 89
all 7823
imp 7824 89
imp 108 7825
imp 745 7826
all 7827
spec 2677 5 2678
spec 7828 51 7829
spec 7821 1 7830
mp 674 7831 986
mp 397 7832 986
mp 7792 7815 7833
intro 7834
intro 7835
gen 7836
gen 7837
mp 682 7787 7838
intro 7839
mp 664 986 986
intro 7841
intro 7842
mp 666 986 7843
intro 7844
dne 7845
= 579 51
imp 7847 89
all 7848
imp 7849 89
spec 181 51 986
imp 108 645
imp 626 7852
all 7853
spec 125 578 986
spec 7854 1 7855
spec 7853 51 7856
imp 121 645
imp 583 7858
spec 7854 5 7855
spec 7859 1 7860
mp 626 986 986
intro 7862
intro 7863
mp 636 986 7864
intro 7865
dne 7866
mp 626 7861 7867
= 113 216
imp 7869 89
all 7870
imp 7871 89
imp 1711 121
imp 7872 7873
spec 2590 6 2591
spec 7874 1 7875
spec 102 5 986
mp 2404 7876 7877
mp 186 7878 986
mp 108 7868 7879
mp 645 7857 7880
= 260 953
imp 7882 89
all 7883
imp 7884 89
imp 7885 284
imp 7886 89
imp 7887 89
imp 259 7888
imp 7889 89
imp 283 7890
imp 254 7891
imp 238 7892
imp 1482 7893
all 7894
all 7895
all 7896
= 217 1032
imp 7898 89
all 7899
imp 7900 89
+ 1037 112
= 17 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 7901 7907
imp 7908 89
imp 7909 89
imp 7897 7910
imp 7911 89
imp 7912 89
imp 315 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 604
imp 596 7922
spec 640 5 986
spec 7923 1 7924
mp 637 7925 986
imp 7885 89
imp 259 7927
imp 7928 89
imp 7929 269
imp 7929 89
imp 7931 272
imp 7932 89
imp 7930 7933
imp 7934 89
imp 254 7935
imp 238 7936
imp 1482 7937
all 7938
all 7939
all 7940
imp 7941 7910
imp 7942 89
imp 7943 89
imp 315 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 7921
spec 392 5 986
spec 7953 1 7954
mp 367 7955 986
mp 390 7926 7956
mp 604 7881 7957
mp 7850 7851 7958
intro 7959
mp 186 986 986
intro 7961
intro 7962
mp 660 986 7963
intro 7964
dne 7965
mp 186 7960 7966
intro 7967
mp 367 986 986
intro 7969
intro 7970
mp 660 986 7971
intro 7972
dne 7973
mp 367 7968 7974
intro 7975
mp 661 7976 986
mp 89 986 7977
intro 7978
gen 7979
mp 663 7846 7980
intro 7981
dne 7982
intro 7983
intro 7984
gen 7985
mp 670 7840 7986
intro 7987
mp 645 986 986
intro 7989
intro 7990
mp 654 986 7991
intro 7992
dne 7993
mp 645 7857 7994
spec 640 1 986
spec 639 1 7996
mp 655 7997 986
mp 438 986 986
intro 7999
intro 8000
mp 440 986 8001
intro 8002
dne 8003
mp 438 7998 8004
mp 604 7995 8005
mp 7850 7851 8006
intro 8007
intro 8008
gen 8009
mp 658 7988 8010
intro 8011
= 113 51
imp 8013 89
all 8014
imp 8015 89
= 128 51
imp 8017 89
all 8018
imp 8019 89
= 17 0
imp 8020 8021
imp 8022 89
imp 8016 8023
= 1085 229
imp 8025 89
all 8026
imp 8027 89
s 6439
= 7 8029
imp 8030 89
all 8031
imp 8032 89
* 1 8029
+ 8034 5
= 112 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8033 8040
imp 8041 89
= 1085 51
imp 8043 89
all 8044
imp 8045 89
imp 8046 191
imp 8047 89
imp 604 8048
imp 8049 89
imp 8042 8050
imp 8028 8051
imp 2129 613
all 8053
= 579 127
imp 8055 89
all 8056
imp 8057 89
imp 589 4996
imp 753 8059
all 8060
imp 8061 89
imp 8058 8062
imp 8063 89
= 579 229
imp 8065 89
all 8066
imp 8067 89
imp 589 2439
imp 1822 8069
all 8070
imp 8071 89
imp 8068 8072
imp 8073 89
= 112 308
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 306 8079
imp 8080 89
= 218 231
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 228 8086
imp 8087 89
= 218 247
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 245 8093
imp 8094 89
imp 8095 7891
imp 8088 8096
imp 1482 8097
all 8098
all 8099
all 8100
= 25 316
imp 8102 89
all 8103
imp 8104 89
= 229 509
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 507 8110
imp 8111 89
imp 8112 612
imp 8105 8113
all 8114
all 8115
imp 8101 8116
imp 8081 8117
imp 8074 8118
= 579 218
imp 8120 89
all 8121
imp 8122 89
imp 589 2346
imp 1875 8124
all 8125
imp 8126 89
imp 8123 8127
imp 8128 89
= 217 1056
imp 8130 89
all 8131
imp 8132 89
= 260 1056
imp 8134 89
all 8135
imp 8136 89
imp 8137 284
imp 8138 89
imp 8139 89
imp 259 8140
imp 8141 89
imp 283 8142
imp 254 8143
imp 238 8144
imp 8133 8145
all 8146
all 8147
all 8148
imp 1980 613
all 8150
all 8151
imp 8149 8152
imp 315 8153
imp 8129 8154
all 8155
spec 621 112 986
spec 8156 5 8157
spec 8119 1 8158
mp 8064 8159 986
mp 315 8160 986
mp 379 8161 986
spec 8054 112 8162
spec 8052 17 8163
mp 2642 8164 2684
mp 355 8165 986
mp 8016 986 986
intro 8167
intro 8168
mp 8024 8166 8169
intro 8170
dne 8171
intro 8172
mp 355 986 986
intro 8174
intro 8175
mp 380 986 8176
intro 8177
dne 8178
mp 355 8173 8179
intro 8180
mp 379 986 986
intro 8182
intro 8183
mp 380 986 8184
intro 8185
dne 8186
mp 379 8181 8187
intro 8188
mp 381 986 986
intro 8190
intro 8191
mp 383 986 8192
intro 8193
dne 8194
mp 381 8189 8195
intro 8196
mp 315 986 986
intro 8198
intro 8199
mp 383 986 8200
intro 8201
dne 8202
mp 315 8197 8203
intro 8204
mp 384 8205 986
mp 8016 986 8206
intro 8207
gen 8208
mp 386 986 8209
intro 8210
dne 8211
mp 608 986 8212
intro 8213
gen 8214
mp 389 986 8215
intro 8216
dne 8217
intro 8218
intro 8219
gen 8220
gen 8221
mp 641 8012 8222
intro 8223
s 168
* 8225 112
s 8226
= 7 8227
imp 8228 89
all 8229
imp 8230 89
* 1 8227
+ 8232 5
= 127 8233
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
imp 8231 8238
imp 8239 89
= 169 51
imp 8241 89
all 8242
imp 8243 89
imp 8244 191
imp 8245 89
imp 604 8246
imp 8247 89
imp 8240 8248
imp 865 8249
all 8250
imp 615 8251
all 8252
= 2 127
imp 8254 89
all 8255
imp 8256 89
s 2661
= 7 8258
imp 8259 89
all 8260
imp 8261 89
* 1 8258
+ 8263 5
= 112 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8262 8269
imp 8270 89
= 2 51
imp 8272 89
all 8273
imp 8274 89
imp 8275 191
imp 8276 89
imp 604 8277
imp 8278 89
imp 8271 8279
imp 8257 8280
all 8281
ind 615
spec 97 51 986
subst 604 0 1 7357 8284
mp 604 986 8285
intro 986
mp 8276 8286 8287
intro 8288
intro 8289
= 255 8258
imp 8291 89
all 8292
imp 8293 89
+ 8263 0
= 112 8295
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 8294 8300
imp 8301 89
s 2624
= 169 8303
imp 8304 89
all 8305
imp 8306 89
* 1 8303
+ 8308 17
= 127 8309
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 8307 8314
imp 8315 89
= 7 8303
imp 8317 89
all 8318
imp 8319 89
+ 8308 5
= 127 8321
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 8320 8326
imp 8327 89
imp 8328 104
imp 8316 8329
s 2595
= 169 8331
imp 8332 89
all 8333
imp 8334 89
* 1 8331
+ 8336 17
= 229 8337
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
imp 8335 8342
imp 8343 89
= 7 8331
imp 8345 89
all 8346
imp 8347 89
+ 8336 5
= 229 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 8348 8354
imp 8355 89
imp 8356 104
imp 8344 8357
all 8358
= 218 1336
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 1334 8364
imp 8365 89
= 7 765
imp 8367 89
all 8368
imp 8369 89
+ 1335 5
= 218 8371
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
imp 8370 8376
imp 8377 89
imp 8378 104
imp 8366 8379
all 8380
all 8381
= 316 231
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 228 8387
imp 8388 89
= 316 535
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 534 8394
imp 8395 89
imp 8396 104
imp 8389 8397
all 8398
all 8399
all 8400
spec 548 17 986
spec 8401 5 8402
spec 8382 0 8403
spec 8359 1 8404
spec 8330 0 8405
mp 8271 8406 986
mp 8302 8407 986
mp 191 8290 8408
intro 8409
intro 8410
gen 8411
mp 8282 8283 8412
imp 542 89
all 8414
imp 1686 89
all 8416
imp 8417 89
= 316 509
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
imp 507 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
all 8428
spec 576 112 986
spec 8429 17 8430
spec 8418 5 8431
= 217 51
imp 8433 89
all 8434
imp 8435 89
= 5 0
imp 8436 8437
imp 8438 89
imp 608 8439
imp 8440 89
imp 8016 191
imp 8442 89
imp 604 8443
imp 8444 89
= 5 42
imp 8446 89
imp 264 8447
imp 8448 89
imp 8449 89
imp 259 8450
imp 8451 89
imp 187 8452
= 17 51
= 5 51
spec 7620 51 7621
mp 8455 8456 986
mp 608 986 8457
= 255 51
imp 8459 89
all 8460
imp 8461 89
imp 397 645
imp 7850 8463
spec 7854 51 7855
spec 8464 51 8465
= 7 51
imp 8467 89
all 8468
imp 8469 89
subst 8470 17 51 986 986
mp 7850 8466 8471
spec 92 51 986
mp 8462 8472 8473
mp 7850 7851 8474
intro 8475
dne 8476
intro 8477
mp 8438 8458 8478
intro 8479
intro 8480
+ 5 112
= 8482 1
+ 0 17
+ 0 112
= 8485 1
spec 3 17 986
subst 8486 17 51 986 8487
= 8482 1411
refl 42
law 8490
subst 8489 1 0 986 8491
subst 8483 8484 51 8488 8492
subst 2130 42 51 8493 986
mp 8455 8481 8494
intro 8495
= 112 1
imp 8497 913
spec 110 17 986
spec 8498 51 8499
mp 8454 8500 986
mp 8016 986 8501
mp 191 8496 8502
intro 8503
= 17 229
imp 8497 89
imp 1721 8506
spec 189 17 986
spec 8507 229 8508
mp 222 8509 986
imp 8454 89
mp 8126 986 986
intro 8512
intro 8513
mp 8128 986 8514
intro 8515
dne 8516
spec 8125 17 8517
mp 264 8518 986
mp 8511 8519 986
mp 8505 8510 8520
intro 8521
dne 8522
mp 8454 8504 8523
intro 8524
mp 8446 986 986
intro 8526
intro 8527
mp 8448 986 8528
intro 8529
dne 8530
mp 8446 8525 8531
intro 8532
mp 264 986 986
intro 8534
intro 8535
mp 8448 986 8536
intro 8537
dne 8538
mp 264 8533 8539
intro 8540
mp 8449 986 986
intro 8542
intro 8543
mp 8451 986 8544
intro 8545
dne 8546
mp 8449 8541 8547
intro 8548
mp 259 986 986
intro 8550
intro 8551
mp 8451 986 8552
intro 8553
dne 8554
mp 259 8549 8555
intro 8556
mp 187 986 986
mp 8452 8557 8558
mp 8441 986 8559
intro 8560
= 451 51
imp 8562 89
all 8563
imp 8564 89
imp 8565 191
imp 8566 89
imp 604 8567
imp 8568 89
subst 631 5 1 986 2165
imp 8436 191
mp 604 986 986
= 128 340
imp 8573 89
all 8574
imp 8575 89
imp 1721 913
imp 8576 8577
spec 1404 168 1405
spec 8578 51 8579
spec 102 17 986
mp 7872 8580 8581
mp 8436 8582 986
mp 8016 986 8583
intro 8584
mp 8571 8572 8585
intro 8586
subst 8569 1 5 8570 8587
mp 8441 986 8588
intro 8589
mp 187 8561 8590
intro 8591
dne 8592
intro 8593
= 169 241
imp 8595 89
all 8596
imp 8597 89
+ 246 17
= 229 8599
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
imp 8598 8604
imp 8605 89
= 451 316
imp 8607 89
all 8608
imp 8609 89
= 218 1798
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 1796 8615
imp 8616 89
s 340
* 8618 229
s 8619
= 7 8620
imp 8621 89
all 8622
imp 8623 89
* 1 8620
+ 8625 5
= 218 8626
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 8624 8631
imp 8632 89
= 3663 316
imp 8634 89
all 8635
imp 8636 89
= 1 8482
imp 8638 89
imp 8637 8639
imp 8640 89
imp 8641 89
imp 745 8642
imp 8643 89
imp 283 8644
imp 8633 8645
imp 8617 8646
imp 8610 8647
= 1205 953
imp 8649 89
all 8650
imp 8651 89
= 316 1833
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 1831 8657
imp 8658 89
s 452
* 8660 218
s 8661
= 7 8662
imp 8663 89
all 8664
imp 8665 89
* 1 8662
+ 8667 5
= 316 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 8666 8673
imp 8674 89
= 3314 953
imp 8676 89
all 8677
imp 8678 89
+ 5 127
= 1 8680
imp 8681 89
imp 8679 8682
imp 8683 89
imp 8684 89
imp 1818 8685
imp 8686 89
imp 283 8687
imp 8675 8688
imp 8659 8689
imp 8652 8690
all 8691
* 239 316
s 8693
= 7 8694
imp 8695 89
all 8696
imp 8697 89
* 1 8694
+ 8699 5
= 953 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8698 8705
imp 8706 89
imp 8707 8143
imp 2749 8708
imp 8133 8709
all 8710
all 8711
spec 8712 17 986
spec 8692 1 8713
spec 8648 5 8714
mp 222 8715 986
mp 542 8716 986
mp 8606 8717 986
mp 8453 8594 8718
intro 8719
mp 8442 986 986
intro 8721
intro 8722
mp 8444 986 8723
intro 8724
dne 8725
mp 8442 8720 8726
intro 8727
intro 8572
intro 8729
mp 8444 986 8730
intro 8731
dne 8732
mp 604 8728 8733
intro 8734
= 113 218
imp 8736 89
all 8737
imp 8738 89
= 128 316
imp 8740 89
all 8741
imp 8742 89
= 7 1792
imp 8744 89
all 8745
imp 8746 89
+ 1797 5
= 218 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 8747 8753
imp 8754 89
imp 8020 191
imp 8756 89
imp 604 8757
imp 8758 89
imp 8755 8759
imp 8743 8760
spec 8761 1 986
spec 8578 229 8579
mp 7872 8763 8581
mp 222 8764 986
mp 8739 8762 8765
mp 542 8766 986
mp 8445 8735 8767
mp 8441 986 8768
intro 8769
gen 8770
mp 8415 8432 8771
intro 8772
dne 8773
intro 8774
mp 865 8775 986
intro 8776
intro 8777
gen 8778
intro 8779
gen 8780
mp 8253 8413 8781
intro 8782
intro 8783
intro 8784
gen 8785
gen 8786
gen 8787
mp 622 8224 8788
intro 8789
imp 525 89
all 8791
+ 832 5
= 8793 17
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 534 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
* 193 5
spec 565 8804 986
spec 8803 17 8805
imp 8415 89
spec 8414 1 986
= 8793 229
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 534 8813
imp 8814 89
imp 8815 542
* 762 1
+ 8817 5
= 8818 218
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
imp 1257 8823
imp 8824 89
imp 8825 1686
all 8826
= 518 316
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 507 8832
imp 8833 89
imp 8834 8425
all 8835
all 8836
spec 570 112 986
spec 8837 17 8838
spec 8827 5 8839
spec 8816 1 8840
mp 525 8841 986
mp 516 8808 8842
intro 8843
mp 8807 986 8844
intro 8845
gen 8846
mp 8792 8806 8847
intro 8848
dne 8849
gen 8850
gen 8851
gen 8852
mp 577 8790 8853
intro 8854
mp 507 986 986
intro 8856
intro 8857
mp 524 986 8858
intro 8859
dne 8860
mp 507 986 8861
mp 522 986 986
intro 8863
intro 8864
mp 524 986 8865
intro 8866
dne 8867
spec 233 1 986
= 229 1
+ 2524 17
= 8871 42
= 832 230
spec 66 503 986
spec 8873 1 8874
refl 518
law 8876
subst 8872 517 508 8875 8877
= 1 8871
subst 8879 518 127 986 8877
subst 8870 518 509 8878 8880
mp 510 8869 8881
intro 8882
mp 235 986 8883
intro 8884
gen 8885
mp 521 8868 8886
intro 8887
dne 8888
mp 513 8862 8889
intro 8890
intro 8891
gen 8892
gen 8893
gen 8894
gen 8895
mp 571 8855 8896
intro 8897
= 488 168
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
imp 487 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 564 8908
all 8909
= 7 168
imp 8911 89
all 8912
imp 8913 89
+ 6571 5
= 8915 0
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 8914 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
ind 564
+ 58 0
= 8927 0
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 553 8932
imp 8933 89
spec 8923 0 986
* 193 0
+ 8936 0
= 8937 0
spec 8929 0 986
* 6 0
+ 8940 0
= 8941 1
mul0 193
law 8943
add0 8936
law 8945
subst 8942 8936 0 8944 8946
mp 8938 8939 8947
intro 8948
mp 8931 7412 8949
intro 8950
mp 8934 8935 8951
intro 8952
mp 8925 8926 8953
+ 459 5
= 8955 216
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
imp 4823 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
mp 558 986 986
intro 8966
intro 8967
mp 560 986 8968
intro 8969
dne 8970
+ 5960 5
= 8972 340
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 4918 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
= 6 216
imp 8983 89
+ 8225 1
= 8985 340
imp 8986 89
all 8987
imp 8988 89
+ 459 168
= 8990 216
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
imp 8989 8995
imp 8996 89
spec 8980 6 986
imp 5780 89
+ 239 1
= 9000 5
imp 9001 89
all 9002
imp 9003 89
imp 8999 9004
imp 1711 9005
spec 210 6 986
spec 9006 216 9007
mp 1654 9008 986
mp 8984 9009 986
mp 8989 986 9010
+ 475 6
= 9012 168
spec 8992 1 986
+ 341 168
= 9015 1
s 488
+ 341 17
s 9018
= 9019 193
refl 9017
law 9021
subst 9020 488 17 986 9022
addS 475 5
law 9024
subst 9016 9017 168 9023 9025
mp 9013 9014 9026
intro 9027
mp 8994 9011 9028
intro 9029
mp 8997 8998 9030
intro 9031
mp 8982 986 9032
intro 9033
+ 459 0
= 9035 216
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 2650 9040
imp 9041 89
spec 8980 0 986
spec 553 112 986
mp 2650 986 9044
* 216 193
+ 9046 0
= 9047 168
spec 9037 193 986
* 340 6
+ 9050 0
= 9051 1
+ 475 216
+ 341 340
= 9054 1
+ 64 1
+ 64 168
= 9056 9057
= 1 340
subst 7490 6 216 986 7721
refl 216
law 9061
subst 9059 216 6 9060 9062
+ 58 6
refl 9064
law 9065
subst 9058 6 216 9063 9066
subst 9055 9012 168 9026 9067
mulS 216 1
law 9069
add0 9046
law 9071
subst 9052 9046 9053 9070 9072
subst 9052 9053 168 9068 9073
mp 9048 9049 9074
intro 9075
mp 9039 9045 9076
intro 9077
mp 9042 9043 9078
intro 9079
mp 8982 986 9080
intro 9081
mp 8984 9034 9082
intro 9083
dne 9084
mp 8982 986 9085
intro 9086
gen 9087
mp 557 8971 9088
intro 9089
dne 9090
intro 9091
mp 487 986 986
intro 9093
intro 9094
mp 560 986 9095
intro 9096
dne 9097
mp 487 9092 9098
mp 8965 986 9099
intro 9100
gen 9101
mp 563 986 9102
intro 9103
dne 9104
intro 9105
gen 9106
mp 8910 8954 9107
gen 9108
mp 566 8898 9109
intro 9110
imp 97 553
spec 175 0 986
spec 9112 1 9113
mp 97 9114 4805
gen 9115
mp 554 9111 9116
intro 9117
+ 832 17
= 9119 229
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
imp 228 9124
imp 9125 89
+ 2704 112
= 9127 218
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 2505 9132
imp 9133 89
+ 2704 5
= 9135 218
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
imp 8747 9140
imp 9141 89
imp 9142 2130
imp 9134 9143
+ 2716 17
= 9145 316
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 1831 9150
imp 9151 89
= 7 1827
imp 9153 89
all 9154
imp 9155 89
+ 2716 5
= 9157 316
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 9156 9162
imp 9163 89
imp 9164 104
imp 9152 9165
all 9166
= 476 953
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 474 9172
imp 9173 89
= 488 953
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 487 9179
imp 9180 89
imp 9181 104
imp 9174 9182
all 9183
all 9184
spec 500 127 986
spec 9185 502 9186
spec 9167 5 9187
spec 9144 1 9188
imp 8755 9142
+ 2738 5
= 9191 316
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 871 9196
imp 9197 89
imp 880 9198
all 9199
= 953 509
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 507 9205
imp 9206 89
= 518 953
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
imp 507 9212
imp 9213 89
imp 9207 9214
all 9215
all 9216
spec 529 127 986
spec 9217 112 9218
spec 9200 17 9219
spec 9190 5 9220
mp 238 9221 986
mp 9126 9189 9222
spec 9190 1 9220
mp 542 9224 986
mp 8815 9223 9225
intro 9226
intro 9227
gen 9228
gen 9229
gen 9230
gen 9231
gen 9232
mp 549 9118 9233
intro 9234
mp 515 986 8858
intro 9236
dne 9237
mp 507 986 9238
spec 9121 1 986
= 8871 1
subst 9241 509 127 2442 8878
mp 519 9240 9242
intro 9243
mp 9123 986 9244
intro 9245
gen 9246
mp 512 2432 9247
intro 9248
dne 9249
mp 522 9239 9250
intro 9251
intro 9252
gen 9253
gen 9254
gen 9255
gen 9256
mp 530 9235 9257
intro 9258
imp 461 89
all 9260
= 112 17
= 457 9018
= 3102 1411
= 127 112
imp 9264 9265
= 3331 13
= 229 5
imp 9267 9268
all 9269
spec 46 112 986
spec 9270 17 9271
spec 9266 341 9272
+ 6439 127
= 9274 1
= 218 1
+ 5960 112
+ 6439 112
= 9277 9278
imp 708 2130
imp 121 9280
spec 214 5 986
spec 9281 1 9282
= 217 452
imp 9284 89
all 9285
imp 9286 89
= 451 1206
imp 9288 89
all 9289
imp 9290 89
+ 1031 112
= 9292 218
+ 5960 127
= 9294 218
imp 9295 204
imp 9293 9296
imp 9291 9297
= 1205 1421
imp 9299 89
all 9300
imp 9301 89
+ 1207 127
= 9303 316
* 1206 1
+ 9305 229
= 9306 316
imp 9307 204
imp 9304 9308
imp 9302 9309
all 9310
= 1420 2239
imp 9312 89
all 9313
imp 9314 89
+ 1422 229
= 9316 953
* 1421 1
+ 9318 17
= 9319 953
imp 9320 204
imp 9317 9321
imp 9315 9322
all 9323
all 9324
s 1056
= 451 9326
imp 9327 89
all 9328
imp 9329 89
* 2239 5
+ 9331 112
= 9332 1056
* 2239 1
+ 9334 17
= 9335 1056
imp 9336 204
imp 9333 9337
imp 9330 9338
all 9339
all 9340
all 9341
= 457 1123
= 460 1123
imp 9344 204
imp 9343 9345
imp 456 9346
all 9347
all 9348
all 9349
all 9350
spec 469 229 986
spec 9351 127 9352
spec 9342 17 9353
spec 9325 112 9354
spec 9311 1 9355
spec 9298 5 9356
mp 9287 9357 986
mp 461 9358 986
mp 458 9359 986
mp 108 9283 9360
= 1205 1206
imp 9362 89
all 9363
imp 9364 89
= 9274 218
= 9277 218
imp 9367 708
imp 9366 9368
imp 9365 9369
= 1420 1421
imp 9371 89
all 9372
imp 9373 89
+ 1207 229
= 9375 316
+ 9305 127
= 9377 316
imp 9378 204
imp 9376 9379
imp 9374 9380
all 9381
+ 1421 1
= 9383 2239
imp 9384 89
all 9385
imp 9386 89
+ 1422 218
= 9388 953
imp 9389 9321
imp 9387 9390
all 9391
all 9392
spec 9342 112 9353
spec 9393 17 9394
spec 9382 5 9395
spec 9370 1 9396
mp 456 9397 986
mp 458 9398 986
mp 461 9399 986
mp 204 9361 9400
subst 631 5 1 9401 2165
subst 272 1 5 9402 5059
refl 9018
law 9404
subst 9279 5 1 9403 9405
= 1 9292
refl 460
law 9408
subst 9407 460 229 986 9409
subst 9276 460 9018 9406 9410
subst 9275 229 9018 9411 986
mp 9263 9273 9412
mp 9262 986 9413
intro 9414
gen 9415
mp 9261 986 9416
intro 9417
dne 9418
mp 37 986 9419
intro 9420
gen 9421
mp 479 986 9422
intro 9423
dne 9424
intro 9425
mp 492 986 986
intro 9427
intro 9428
mp 494 986 9429
intro 9430
dne 9431
mp 492 9426 9432
intro 9433
mp 494 986 9095
intro 9435
dne 9436
mp 487 9434 9437
intro 9438
mp 495 9439 986
intro 9440
mp 480 986 986
intro 9442
intro 9443
mp 482 986 9444
intro 9445
dne 9446
mp 480 9441 9447
intro 9448
mp 474 986 986
intro 9450
intro 9451
mp 482 986 9452
intro 9453
dne 9454
mp 474 9449 9455
intro 9456
mp 483 9457 986
intro 9458
intro 9459
gen 9460
gen 9461
gen 9462
gen 9463
mp 501 9259 9464
intro 9465
s 9274
+ 9467 1
= 9468 9274
imp 9469 89
all 9470
imp 9471 89
spec 181 457 986
+ 9292 1
= 9474 9274
imp 9475 89
all 9476
imp 9477 89
= 9468 9292
imp 9479 89
all 9480
imp 9481 89
* 1206 112
+ 9483 229
s 9484
+ 9485 1
* 1206 17
+ 9487 127
= 9486 9488
imp 9489 89
all 9490
imp 9491 89
+ 9488 1
= 9493 5
imp 9494 89
all 9495
imp 9496 89
= 9486 5
imp 9498 89
all 9499
imp 9500 89
imp 9497 9501
imp 9492 9502
* 1421 127
+ 9504 218
s 9505
+ 9506 1
= 9507 17
imp 9508 89
all 9509
imp 9510 89
= 9507 5
imp 9512 89
all 9513
imp 9514 89
imp 108 9515
imp 9511 9516
all 9517
s 457
spec 125 9519 986
spec 9518 460 9520
spec 9503 457 9521
+ 6439 452
+ 9523 1
= 9524 9292
imp 9525 89
all 9526
imp 9527 89
= 9468 9523
imp 9529 89
all 9530
imp 9531 89
+ 9483 1206
= 9486 9533
imp 9534 89
all 9535
imp 9536 89
+ 9533 1
= 9538 5
imp 9539 89
all 9540
imp 9541 89
imp 9542 9501
imp 9537 9543
spec 9518 9054 9520
spec 9544 460 9545
+ 6439 340
+ 9547 1
= 9548 9523
imp 9549 89
all 9550
imp 9551 89
= 9468 9547
imp 9553 89
all 9554
imp 9555 89
+ 9483 452
= 9486 9557
imp 9558 89
all 9559
imp 9560 89
+ 9557 1
= 9562 5
imp 9563 89
all 9564
imp 9565 89
imp 9566 9501
imp 9561 9567
+ 341 216
spec 9518 9569 9520
spec 9568 9054 9570
= 9519 9569
= 9467 1
imp 9573 9501
spec 110 9519 986
spec 9574 9569 9575
= 1 9547
addS 341 112
law 9578
refl 9569
law 9580
subst 9577 9569 9519 9579 9581
mp 9572 9576 9582
mp 9556 9571 9583
+ 6439 1
= 9585 6439
imp 9586 89
all 9587
imp 9588 89
+ 9483 1
= 9590 9483
imp 9591 89
all 9592
imp 9593 89
= 1205 5
imp 9595 89
all 9596
imp 9597 89
+ 9483 5
= 9562 9599
imp 9600 89
all 9601
imp 9602 89
imp 9598 9603
imp 9594 9604
+ 9504 1
= 9606 9504
imp 9607 89
all 9608
imp 9609 89
+ 9504 17
+ 9611 1
+ 9504 5
= 9612 9613
imp 9614 89
all 9615
imp 9616 89
imp 108 9617
imp 9610 9618
all 9619
* 2239 229
+ 9621 1
= 9622 112
imp 9623 89
all 9624
imp 9625 89
+ 9621 17
+ 9627 1
= 9628 135
imp 9629 89
all 9630
imp 9631 89
imp 108 9632
imp 9626 9633
all 9634
all 9635
spec 144 341 986
spec 9636 341 9637
spec 9620 216 9638
spec 9605 340 9639
spec 92 341 986
mp 9589 9640 9641
mp 456 9642 986
mp 9552 9584 9643
mp 9532 9546 9644
+ 1031 1
= 9646 9292
imp 9647 89
all 9648
imp 9649 89
= 9524 1031
imp 9651 89
all 9652
imp 9653 89
= 9538 9487
imp 9655 89
all 9656
imp 9657 89
+ 9487 1
= 9659 5
imp 9660 89
all 9661
imp 9662 89
imp 9663 9542
imp 9658 9664
+ 9504 1421
+ 9666 1
= 9667 17
imp 9668 89
all 9669
imp 9670 89
= 9667 5
imp 9672 89
all 9673
imp 9674 89
imp 108 9675
imp 9671 9676
all 9677
spec 125 9054 986
spec 9678 459 9679
spec 9665 460 9680
* 452 168
+ 9682 1
= 9683 1031
imp 9684 89
all 9685
imp 9686 89
= 9524 9682
imp 9688 89
all 9689
imp 9690 89
* 1206 216
= 9538 9692
imp 9693 89
all 9694
imp 9695 89
+ 9692 1
= 9697 5
imp 9698 89
all 9699
imp 9700 89
imp 9701 9542
imp 9696 9702
spec 9678 9050 9679
spec 9703 459 9704
= 9054 9050
= 9523 1
imp 9707 9542
spec 110 9054 986
spec 9708 9050 9709
= 1 9682
mulS 340 5
law 9712
refl 9050
law 9714
subst 9711 9050 9054 9713 9715
mp 9706 9710 9716
mp 9691 9705 9717
= 1205 452
imp 9719 89
all 9720
imp 9721 89
= 1420 1206
imp 9723 89
all 9724
imp 9725 89
= 9697 1207
imp 9727 89
all 9728
imp 9729 89
imp 1711 9730
imp 9726 9731
= 9383 1421
imp 9733 89
all 9734
imp 9735 89
* 1421 17
+ 9737 1
= 9738 1422
imp 9739 89
all 9740
imp 9741 89
imp 108 9742
imp 9736 9743
all 9744
+ 2239 1
= 9746 112
imp 9747 89
all 9748
imp 9749 89
* 2239 17
+ 9751 1
= 9752 148
imp 9753 89
all 9754
imp 9755 89
imp 108 9756
imp 9750 9757
all 9758
all 9759
spec 157 340 986
spec 9760 340 9761
spec 9745 6 9762
spec 9732 1 9763
spec 92 340 986
mp 9722 9764 9765
mp 186 9766 986
mp 9687 9718 9767
mp 9654 9681 9768
= 460 460
spec 9648 17 986
mp 9770 9771 9409
intro 9772
mp 9650 9769 9773
mp 9528 9645 9774
mp 9482 9522 9775
= 460 457
= 9292 1
imp 9778 9497
spec 110 460 986
spec 9779 457 9780
= 1 9274
refl 457
law 9783
subst 9782 457 229 986 9784
subst 9778 229 457 9785 986
mp 9777 9781 9786
mp 9478 9776 9787
mp 9472 9473 9788
intro 9789
imp 204 89
spec 449 1 986
spec 448 5 9792
mp 9791 9793 986
mp 186 9790 9794
intro 9795
dne 9796
intro 9797
intro 9798
intro 9799
gen 9800
gen 9801
gen 9802
gen 9803
gen 9804
gen 9805
mp 470 9466 9806
intro 9807
spec 209 5 5040
imp 712 708
spec 206 5 986
spec 9810 1 9811
mp 200 9812 986
mp 204 9809 9813
spec 7620 1 7621
subst 272 1 5 986 5059
mp 104 9815 9816
mp 108 986 9817
intro 9818
mp 283 9814 9819
intro 9820
gen 9821
gen 9822
mp 450 9808 9823
intro 9824
mp 426 986 1611
intro 9826
dne 9827
mp 397 986 9828
spec 392 1 986
spec 391 1 9830
mp 424 986 986
intro 9832
intro 9833
mp 426 986 9834
intro 9835
dne 9836
mp 424 9831 9837
mp 438 9829 9838
intro 9839
intro 9840
gen 9841
mp 443 9825 9842
intro 9843
imp 1045 89
imp 7897 9845
imp 9846 89
imp 9847 89
imp 315 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 1221 89
imp 8149 9857
imp 9858 89
imp 9859 89
imp 315 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
= 112 1038
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
imp 1036 9873
imp 9874 89
imp 9875 89
imp 8101 9876
imp 9877 89
imp 9878 89
imp 8081 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
spec 9866 5 986
spec 9882 1 986
imp 8095 7935
imp 8088 9887
imp 1482 9888
all 9889
all 9890
all 9891
imp 9892 8101
imp 8137 89
imp 259 9894
imp 9895 89
imp 9896 269
imp 9896 89
imp 9898 272
imp 9899 89
imp 9897 9900
imp 9901 89
imp 254 9902
imp 238 9903
imp 8133 9904
all 9905
all 9906
all 9907
imp 9908 8149
all 9909
spec 299 112 986
spec 9910 5 9911
spec 9893 1 9912
mp 339 9913 986
mp 379 986 9914
mp 355 9915 986
intro 9916
mp 381 8198 9917
intro 9918
mp 384 9886 9919
intro 9920
mp 9884 9885 9921
intro 9922
intro 9923
mp 357 986 8176
intro 9925
dne 9926
mp 355 9924 9927
intro 9928
mp 339 986 986
intro 9930
intro 9931
mp 357 986 9932
intro 9933
dne 9934
mp 339 9929 9935
intro 9936
mp 358 986 986
intro 9938
intro 9939
mp 360 986 9940
intro 9941
dne 9942
mp 358 9937 9943
intro 9944
mp 360 986 8200
intro 9946
dne 9947
mp 315 9945 9948
intro 9949
mp 361 9950 986
mp 9868 986 9951
intro 9952
gen 9953
mp 363 986 9954
intro 9955
dne 9956
mp 9856 986 9957
intro 9958
gen 9959
mp 366 986 9960
intro 9961
dne 9962
intro 9963
gen 9964
gen 9965
mp 393 9844 9966
intro 9967
mp 273 986 986
intro 9969
intro 9970
mp 275 986 9971
intro 9972
dne 9973
mp 271 9974 986
mp 272 986 9975
intro 9976
dne 9977
mp 289 986 9978
intro 9979
mp 270 986 986
intro 9981
intro 9982
mp 275 986 9983
intro 9984
dne 9985
mp 267 9986 986
mp 269 8534 9987
intro 9988
mp 286 8550 9989
intro 9990
intro 9991
mp 266 986 8536
intro 9993
dne 9994
mp 264 9992 9995
intro 9996
mp 266 986 8552
intro 9998
dne 9999
mp 259 9997 10000
intro 10001
mp 267 10002 986
mp 289 986 10003
intro 10004
mp 271 9980 10005
intro 10006
dne 10007
intro 10008
intro 10009
= 218 2506
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 2505 10015
imp 10016 89
imp 8637 89
imp 745 10018
imp 10019 89
+ 17 112
= 1 10021
imp 10020 10022
imp 10020 89
imp 10024 631
imp 10025 89
imp 10023 10026
imp 10027 89
imp 8633 10028
imp 10017 10029
imp 8610 10030
imp 8679 89
imp 1818 10032
imp 10033 89
imp 10034 8681
imp 10034 89
imp 10036 272
imp 10037 89
imp 10035 10038
imp 10039 89
imp 8675 10040
imp 8659 10041
imp 8652 10042
all 10043
imp 8707 9902
imp 2749 10045
imp 8133 10046
all 10047
all 10048
spec 10049 17 986
spec 10044 5 10050
spec 10031 1 10051
mp 222 10052 986
mp 238 10053 986
mp 254 10054 986
mp 276 10010 10055
intro 10056
intro 10057
intro 10058
gen 10059
gen 10060
gen 10061
intro 10062
gen 10063
gen 10064
gen 10065
mp 300 9968 10066
intro 10067
spec 1724 1 1725
spec 4799 5 10069
spec 2133 1 2134
mp 108 10071 986
mp 187 10072 986
mp 186 10070 10073
mp 204 10074 986
mp 1702 1703 10075
intro 10076
dne 10077
intro 10078
intro 10079
gen 10080
gen 10081
mp 215 10068 10082
intro 10083
mp 192 7350 986
= 451 112
imp 10086 89
all 10087
imp 10088 89
spec 10087 1 986
+ 340 5
= 10091 1
= 1 133
refl 135
law 10094
subst 10093 135 17 986 10095
subst 590 17 135 10096 2973
= 10091 128
+ 51 1411
+ 112 193
+ 127 6
= 1 10101
= 10101 1
+ 112 255
+ 127 3317
= 10105 1
+ 51 113
+ 51 1192
= 10108 255
spec 3556 1 3557
refl 10107
law 10111
subst 10109 113 1411 10110 10112
+ 127 255
+ 51 128
= 10114 10115
spec 3568 51 3569
spec 10116 1 10117
subst 10106 10107 10099 10113 10118
= 10101 128
refl 10100
law 10121
subst 10120 193 255 5832 10122
subst 10103 10104 10099 10119 10123
subst 10102 10100 10099 10124 10122
+ 3961 1
+ 3298 5
= 10127 1
+ 3298 1
= 10129 10115
spec 5216 112 5217
spec 10130 1 10131
subst 10128 10107 10099 10113 10132
= 10091 13
refl 217
law 10135
subst 10134 216 3961 4187 10136
subst 10092 10126 10099 10133 10137
subst 10092 10099 10100 10125 10138
subst 10098 193 5 6588 10139
subst 10092 135 17 10097 10140
mp 4794 10090 10141
intro 10142
mp 10089 986 10143
intro 10144
gen 10145
mp 196 10085 10146
intro 10147
dne 10148
mp 4797 986 10149
intro 10150
= 112 113
= 1 4173
refl 5788
law 10154
subst 10153 5788 17 6204 10155
subst 10152 0 1 7357 10156
subst 8497 25 5 986 10157
mp 37 986 10158
intro 10159
dne 10160
mp 4797 986 10161
intro 10162
mp 192 10151 10163
intro 10164
dne 10165
mp 4797 986 10166
intro 10167
gen 10168
mp 107 986 10169
intro 10170
dne 10171
intro 10172
intro 10173
gen 10174
gen 10175
mp 211 10084 10176
intro 10177
= 8 168
imp 10179 89
all 10180
imp 10181 89
imp 659 10182
all 10183
imp 206 10184
all 10185
imp 97 89
imp 10187 7385
all 10188
ind 206
mp 97 986 4805
intro 10191
dne 10192
intro 10193
gen 10194
mp 10189 10190 10195
= 25 216
imp 10197 89
all 10198
imp 10199 89
spec 175 1 986
spec 174 17 10201
imp 7447 749
spec 10203 1 986
= 451 6
imp 10205 89
all 10206
imp 10207 89
imp 913 10208
spec 175 17 986
spec 10209 1 10210
mp 121 10211 986
subst 1721 193 5 6588 10212
mp 4797 986 10213
intro 10214
mp 712 10204 10215
mp 708 10202 10216
subst 7443 193 5 6588 10217
mp 10200 986 10218
intro 10219
gen 10220
mp 196 10085 10221
intro 10222
dne 10223
mp 10182 986 10224
intro 10225
spec 97 6 986
subst 7368 0 1 7357 10227
mp 10182 986 10228
intro 10229
mp 192 10226 10230
intro 10231
dne 10232
intro 10233
gen 10234
intro 10235
gen 10236
mp 10186 10196 10237
mp 207 10178 10238
intro 10239
= 193 0
imp 10241 89
= 6 193
imp 10243 89
all 10244
imp 10245 89
imp 10242 10246
imp 198 10247
all 10248
= 0 0
imp 10250 89
= 0 193
imp 10252 89
all 10253
imp 10254 89
imp 10251 10255
ind 198
refl 0
law 10258
mp 10250 986 10259
intro 10260
dne 10261
intro 10262
mp 10256 10257 10263
= 193 193
spec 10244 1 986
refl 193
law 10267
mp 10265 10266 10268
intro 10269
intro 10270
intro 10271
gen 10272
mp 10249 10264 10273
mp 199 10240 10274
intro 10275
mp 186 10070 986
spec 110 1 986
spec 109 5 10278
mp 272 10279 8570
mp 204 10277 10280
mp 1702 1703 10281
intro 10282
intro 10283
gen 10284
gen 10285
mp 190 10276 10286
intro 10287
nz 1
law 10289
+ 5 193
= 10291 5786
+ 1 6
= 10293 5818
= 6 0
imp 10294 10295
+ 1 168
= 10297 13
= 168 5
imp 10298 10299
all 10300
spec 46 193 986
spec 10301 0 10302
spec 10296 5 10303
+ 17 6
= 10305 1
= 1 5788
refl 5786
law 10308
subst 10307 5786 5 5792 10309
subst 5764 5 5786 10310 986
+ 17 3317
= 10312 1
+ 17 255
= 10314 5774
spec 3409 51 3410
spec 10315 1 10316
subst 10313 4653 5761 5772 10317
= 10305 25
refl 10291
law 10320
subst 10319 193 255 5832 10321
subst 10306 4652 5761 10318 10322
subst 10306 5761 7 5807 10323
subst 10306 7 5786 10311 10324
mp 10292 10304 10325
mp 10241 10290 10326
mp 89 986 10327
intro 10328
gen 10329
mp 179 986 10330
intro 10331
dne 10332
intro 10333
gen 10334
mp 182 10288 10335
intro 10336
spec 7731 1 986
+ 216 5
= 10339 193
= 1 135
refl 25
law 10342
subst 10341 25 5 986 10343
subst 631 5 25 10344 2165
= 10339 1
+ 51 42
s 25
s 135
= 1 10349
= 10349 1
+ 42 51
+ 8482 51
= 10353 1
+ 1 5765
spec 4654 17 4656
+ 1 5783
+ 5 4169
= 10358 8
refl 10357
law 10360
subst 10359 5783 5765 6199 10361
+ 8482 1
= 10363 3407
spec 22 17 3098
spec 10364 51 10365
subst 10354 10357 10355 10362 10366
subst 10354 10355 10347 10356 10367
s 42
= 1 10353
+ 42 0
s 10371
+ 8482 0
s 10373
= 10374 193
add0 42
law 10376
refl 10372
law 10378
subst 10375 10371 42 10377 10379
addS 42 0
law 10381
subst 10354 10372 10369 10380 10382
refl 10352
law 10384
subst 10370 10352 10369 10383 10385
= 10349 193
spec 1412 1 1413
refl 10348
law 10389
subst 10387 25 42 10388 10390
subst 10351 10369 10352 10386 10391
subst 10351 10352 10347 10368 10392
subst 10350 10348 10347 10393 10390
+ 3961 5
= 10395 1
+ 51 135
= 10397 255
refl 5774
law 10399
subst 10398 25 42 10388 10400
= 10126 10107
spec 5216 17 5217
spec 10402 1 10403
subst 10396 5774 10347 10401 10404
= 10339 13
refl 169
law 10407
subst 10406 168 5765 6214 10408
subst 10346 5773 10347 10405 10409
subst 10346 10347 10348 10394 10410
subst 10340 25 5 10345 10411
mp 170 10338 10412
intro 10413
mp 7733 986 10414
intro 10415
gen 10416
mp 107 986 10417
intro 10418
dne 10419
intro 10420
gen 10421
gen 10422
mp 176 10337 10423
intro 10424
spec 130 1 986
+ 113 5
= 10427 18
= 3884 113
= 1192 112
imp 10429 10430
= 1001 8
= 1000 5
imp 10432 10433
all 10434
spec 40 113 986
spec 10435 17 10436
spec 10431 5 10437
+ 1192 17
= 10439 1
+ 1 8482
+ 133 5
= 1 10442
= 10442 1
+ 17 127
+ 10445 5
= 10446 1
+ 5 1411
spec 32 112 3425
+ 17 1192
= 10450 25
refl 3407
law 10452
subst 10451 113 1411 10110 10453
+ 10445 1
+ 17 128
= 10455 10456
spec 3055 112 3056
spec 10457 1 10458
subst 10447 3407 10448 10454 10459
subst 10447 10448 10441 10449 10460
= 10442 13
spec 3556 5 3557
refl 159
law 10464
subst 10462 135 8482 10463 10465
subst 10444 10363 10441 10461 10466
subst 10443 159 10441 10467 10465
+ 1411 5
+ 8680 17
= 10470 1
+ 1 135
+ 5 133
= 10473 8
refl 10472
law 10475
subst 10474 135 8482 10463 10476
+ 8680 1
= 10478 3577
spec 22 112 3098
spec 10479 5 10480
subst 10471 10472 10441 10477 10481
= 10439 42
refl 10427
law 10484
subst 10483 113 1411 10110 10485
subst 10440 10469 10441 10482 10486
subst 10440 10441 159 10468 10487
subst 10440 159 18 986 10488
mp 10428 10438 10489
mp 114 10426 10490
intro 10491
mp 132 986 10492
intro 10493
gen 10494
mp 162 986 10495
intro 10496
dne 10497
intro 10498
gen 10499
gen 10500
gen 10501
mp 167 10425 10502
intro 10503
* 229 112
+ 10505 1
= 10506 146
imp 10507 89
all 10508
imp 10509 89
* 218 127
+ 10511 1
= 10512 10505
imp 10513 89
all 10514
imp 10515 89
+ 3792 3663
+ 10505 10517
= 10518 146
spec 10514 10517 986
+ 3817 64
+ 10511 10521
= 10522 4310
= 1 2936
refl 837
law 10525
subst 10524 837 127 986 10526
subst 2439 127 837 10527 2441
* 2936 5
+ 3817 10529
+ 10511 10530
* 2936 1
= 10531 10532
= 1 1192
refl 113
law 10535
subst 10534 113 17 986 10536
subst 590 17 113 10537 2973
= 10531 1
+ 3792 3932
+ 2979 10540
+ 64 10541
* 837 113
* 2936 1192
= 1 10544
= 10544 1
+ 5 229
* 10547 1411
+ 17 218
* 10549 8680
= 10550 1
+ 64 3792
+ 2979 3932
+ 10552 10553
+ 3816 3817
* 127 218
+ 2998 10556
+ 10555 10557
= 10558 1
+ 3792 10553
+ 64 10560
+ 3817 10557
+ 3816 10562
= 10563 3835
+ 3817 3025
+ 2998 5201
= 10565 10566
spec 6258 2979 6259
spec 10567 3932 10568
refl 10561
law 10570
subst 10564 10560 10541 10569 10571
+ 10555 1
+ 3816 5201
= 10573 10574
spec 3952 3792 3953
spec 10575 10553 10576
subst 10559 10561 10542 10572 10577
* 5 1411
* 229 1411
+ 10579 10580
* 17 8680
* 218 8680
+ 10582 10583
= 10584 1
+ 10552 10580
+ 10555 10583
= 10587 10573
= 10583 1
+ 3314 10505
+ 3636 10511
= 10591 1
+ 2979 10505
+ 2998 10511
= 10594 3025
spec 3643 112 3644
refl 10593
law 10597
subst 10595 10505 3932 10596 10598
+ 1 10511
= 10591 10600
refl 10590
law 10602
subst 10601 3314 2979 3645 10603
subst 10592 10593 10553 10599 10604
* 218 8
+ 3636 3642
= 10606 10607
* 316 8
* 316 5
+ 10610 6402
= 10609 10611
all 10612
spec 74 229 986
spec 10613 1 10614
spec 10608 112 10615
subst 10589 10590 10553 10605 10616
refl 10586
law 10618
subst 10588 10580 10553 10617 10619
+ 1 10583
= 10584 10621
= 10582 1
+ 59 3792
+ 69 3817
= 10625 6078
refl 10624
law 10627
subst 10626 59 64 5261 10628
spec 3166 1 3167
spec 72 112 10630
subst 10623 10624 10552 10629 10631
refl 10581
law 10633
subst 10622 10579 10552 10632 10634
subst 10585 10586 10554 10620 10635
* 10549 1
+ 70 3642
= 10637 10638
* 135 1
+ 260 59
= 10640 10641
all 10642
spec 80 5 986
spec 10643 229 10644
spec 10639 1411 10645
subst 10551 10581 10554 10636 10646
subst 10551 10554 10542 10578 10647
* 10547 113
* 10549 1192
= 10650 10637
refl 10649
law 10652
subst 10651 113 1411 10110 10653
* 1 1192
= 10544 10655
spec 3260 5 3261
refl 10543
law 10658
subst 10656 837 10547 10657 10659
subst 10546 10649 10548 10654 10660
subst 10546 10548 10542 10648 10661
subst 10545 10543 10542 10662 10659
+ 2979 3792
+ 64 10664
+ 3932 10665
+ 2998 3817
+ 3816 10667
+ 10556 10668
= 10669 1
+ 3932 10664
+ 64 10671
+ 10556 10667
+ 3816 10673
= 10674 3835
= 10673 1
+ 3932 3792
+ 2979 10677
+ 10556 3817
+ 2998 10679
= 10680 3025
+ 10556 1
+ 1 10556
= 10682 10683
spec 15 3932 986
spec 10684 3792 10685
refl 10678
law 10687
subst 10681 10677 10540 10686 10688
+ 10556 3025
+ 2998 10682
= 10690 10691
* 229 316
+ 10693 8
+ 10693 1
+ 5 10695
= 10694 10696
all 10697
spec 34 3932 986
spec 10698 2979 10699
spec 10692 3792 10700
subst 10676 10678 10541 10689 10701
refl 10672
law 10703
subst 10675 10671 10541 10702 10704
+ 10556 3835
+ 3816 10682
= 10706 10707
spec 10698 64 10699
spec 10708 10664 10709
subst 10670 10672 10542 10705 10710
* 837 1
+ 3792 10712
+ 3932 10713
+ 10556 10530
= 10715 10682
= 10530 1
+ 64 2979
+ 3792 10718
+ 3816 2998
+ 3817 10720
= 10721 1
+ 3792 2979
+ 64 10723
+ 3817 2998
+ 3816 10725
= 10726 3835
spec 6079 2979 6080
refl 10724
law 10729
subst 10727 10723 10664 10728 10730
+ 3817 3835
= 10732 10574
spec 6258 64 6259
spec 10733 2979 10734
subst 10722 10724 10665 10731 10735
= 10530 5201
= 10529 1
* 10547 1
* 10549 5
= 10740 1
+ 59 3314
+ 69 3636
= 10743 1
+ 64 3314
+ 3816 3636
= 10746 3835
refl 10745
law 10748
subst 10747 3314 2979 3645 10749
= 10743 3649
refl 10742
law 10752
subst 10751 59 64 5261 10753
subst 10744 10745 10718 10750 10754
spec 10639 1 10645
subst 10741 10742 10718 10755 10756
= 10529 64
refl 10712
law 10759
subst 10758 837 10547 10657 10760
subst 10738 10739 10718 10757 10761
refl 10713
law 10763
subst 10737 10712 10718 10762 10764
subst 10717 10719 10665 10736 10765
refl 10714
law 10767
subst 10716 10713 10665 10766 10768
+ 1 10530
= 10531 10770
+ 10505 10713
refl 10772
law 10773
subst 10771 10505 3932 10596 10774
subst 10539 10714 10666 10769 10775
subst 10539 10666 10542 10711 10776
subst 10539 10542 10543 10663 10777
subst 10533 113 17 10538 10778
subst 10523 837 127 10528 10779
mp 10519 10520 10780
intro 10781
mp 10516 986 10782
intro 10783
gen 10784
mp 116 986 10785
intro 10786
dne 10787
mp 10510 986 10788
intro 10789
gen 10790
mp 131 986 10791
intro 10792
dne 10793
intro 10794
intro 10795
gen 10796
gen 10797
gen 10798
gen 10799
mp 158 10504 10800
intro 10801
+ 229 112
+ 10803 1
= 10804 133
imp 10805 89
all 10806
imp 10807 89
+ 218 127
+ 10809 1
= 10810 10803
imp 10811 89
all 10812
imp 10813 89
+ 10803 8
= 10815 133
spec 10812 8 986
+ 10809 18
= 10818 1411
+ 2936 1
= 10818 10820
= 10818 1
+ 112 229
+ 5 10823
+ 1 10824
+ 837 113
+ 2936 1192
= 1 10827
= 10827 1
+ 10547 1411
+ 10549 8680
= 10831 1
+ 1 10823
+ 5 10833
spec 32 10823 3425
+ 229 1411
+ 5 10836
+ 218 8680
+ 17 10838
= 10839 25
= 10838 1
+ 1 10803
+ 5 10809
= 10843 8
spec 3260 112 3261
refl 10842
law 10846
subst 10844 10803 10823 10845 10847
+ 218 8
+ 5 1097
= 10849 10850
+ 316 8
+ 5 1112
= 10852 10853
all 10854
spec 34 229 986
spec 10855 1 10856
spec 10851 112 10857
subst 10841 10842 10833 10848 10858
refl 10837
law 10860
subst 10840 10836 10833 10859 10861
+ 10549 1
+ 17 1097
= 10863 10864
spec 3055 229 3056
spec 10865 1411 10866
subst 10832 10837 10834 10862 10867
subst 10832 10834 10825 10835 10868
+ 10547 113
+ 10549 1192
= 10871 10863
refl 10870
law 10873
subst 10872 113 1411 10110 10874
+ 1 1192
= 10827 10876
refl 10826
law 10878
subst 10877 837 10547 10657 10879
subst 10829 10870 10830 10875 10880
subst 10829 10830 10825 10869 10881
subst 10828 10826 10825 10882 10879
+ 10823 13
+ 127 218
+ 10885 268
= 10886 1
+ 1 10547
+ 112 10888
+ 5 10549
+ 127 10890
= 10891 1
+ 112 10547
+ 1 10893
+ 127 10549
+ 5 10895
= 10896 8
+ 127 25
= 10898 10456
spec 3568 5 3569
spec 10899 229 10900
refl 10894
law 10902
subst 10897 10893 10824 10901 10903
spec 3578 10547 3579
subst 10892 10894 10825 10904 10905
+ 229 13
+ 112 10907
+ 218 268
+ 127 10909
= 10910 128
= 10909 1
+ 1 837
+ 5 2936
= 10914 8
refl 10913
law 10916
subst 10915 837 10547 10657 10917
spec 10851 5 10857
subst 10912 10913 10888 10918 10919
refl 10908
law 10921
subst 10911 10907 10888 10920 10922
+ 10885 1
+ 127 1097
= 10924 10925
+ 837 1
= 10927 3565
all 10928
spec 23 112 986
spec 10929 229 10930
spec 10926 13 10931
subst 10887 10908 10889 10923 10932
subst 10887 10889 10825 10906 10933
+ 10823 8
+ 10885 18
= 10936 10924
refl 10935
law 10938
subst 10937 8 13 3367 10939
+ 1 18
= 10818 10941
refl 10815
law 10943
subst 10942 10803 10823 10845 10944
subst 10822 10935 10884 10940 10945
subst 10822 10884 10825 10934 10946
subst 10822 10825 10826 10883 10947
subst 10821 113 17 10538 10948
subst 10819 837 127 10528 10949
mp 10816 10817 10950
intro 10951
mp 10814 986 10952
intro 10953
gen 10954
mp 116 986 10955
intro 10956
dne 10957
mp 10808 986 10958
intro 10959
gen 10960
mp 131 986 10961
intro 10962
dne 10963
intro 10964
intro 10965
gen 10966
gen 10967
gen 10968
gen 10969
mp 145 10802 10970
intro 10971
= 3576 17
spec 7643 8 986
+ 229 18
= 10975 1
= 10975 13
= 1 1000
subst 10978 1192 112 986 1199
refl 112
law 10980
subst 4996 112 1192 10979 10981
+ 1 8680
+ 1000 5
= 1 10984
= 10984 1
+ 1408 5
= 10987 1
+ 5 3102
spec 32 127 3425
+ 17 837
= 10991 25
spec 3332 1 3333
refl 3577
law 10994
subst 10992 128 3102 10993 10995
+ 1408 1
+ 17 1085
= 10997 10998
spec 3055 127 3056
spec 10999 1 11000
subst 10988 3577 10989 10996 11001
subst 10988 10989 10983 10990 11002
= 10984 13
spec 3332 5 3333
refl 3884
law 11006
subst 11004 1192 8680 11005 11007
subst 10986 10478 10983 11003 11008
subst 10985 3884 10983 11009 11007
+ 127 13
+ 229 268
= 11012 1
+ 5 1000
= 11014 8
refl 10876
law 11016
subst 11015 1192 8680 11005 11017
all 10851
spec 34 127 986
spec 11019 1 11020
spec 3567 5 11021
subst 11013 10876 10983 11018 11022
= 10975 1085
refl 3576
law 11025
subst 11024 8 13 3367 11026
subst 10976 11011 10983 11023 11027
subst 10976 10983 3884 11010 11028
subst 10977 1192 112 10982 11029
subst 10976 113 17 10538 11030
mp 10973 10974 11031
intro 11032
mp 7645 986 11033
intro 11034
gen 11035
mp 116 986 11036
intro 11037
dne 11038
mp 2587 986 11039
intro 11040
gen 11041
mp 116 986 11042
intro 11043
dne 11044
intro 11045
intro 11046
gen 11047
gen 11048
gen 11049
mp 126 10972 11050
intro 11051
= 5786 1
spec 106 0 986
= 5788 1
subst 11055 5 1 986 5792
mp 11053 11054 11056
intro 11057
intro 11058
gen 11059
gen 11060
mp 111 11052 11061
intro 11062
= 5813 193
spec 100 51 986
= 1 6
subst 11066 193 255 5832 10268
subst 5817 255 193 11067 5815
mp 11064 11065 11068
intro 11069
gen 11070
mp 103 11063 11071
intro 11072
spec 95 1 986
spec 3 1 986
mp 3 11074 11075
intro 11076
gen 11077
mp 98 11073 11078
intro 11079
= 5818 1
spec 90 0 986
mp 11081 11082 5822
intro 11083
gen 11084
mp 93 11080 11085
intro 11086
* 69 193
* 5 193
* 17 11089
= 11088 11090
imp 84 11091
all 11092
* 59 0
* 1 0
* 5 11095
= 11094 11096
ind 84
* 69 0
= 11099 1
* 5 0
* 17 0
= 11102 70
= 1 11101
mul0 1
law 11105
refl 11095
law 11107
subst 11104 11095 0 11106 11108
refl 11101
law 11110
subst 11103 0 11095 11109 11111
= 1 11102
mul0 5
law 11114
subst 11113 11101 0 11115 11111
subst 7351 11101 11096 11112 11116
mul0 59
law 11118
subst 11100 0 11096 11117 11119
mp 11097 11098 11120
* 734 6
= 11122 1
+ 82 69
* 734 5
+ 11125 734
= 11126 1
+ 83 69
+ 6510 734
= 11129 1
+ 59 5
* 17 11131
+ 69 17
* 112 11133
= 11134 260
* 17 6
= 1 11136
mulS 5 1
law 11138
refl 11089
law 11140
subst 11137 11089 11131 11139 11141
refl 11132
law 11143
subst 11135 11131 11089 11142 11144
= 1 11134
+ 69 1
* 112 11147
+ 6510 260
= 11148 11149
spec 4020 59 4021
spec 11150 5 11151
subst 11146 11132 11128 11152 11144
subst 11130 11132 11090 11145 11153
= 11126 5566
refl 11124
law 11156
subst 11155 82 83 986 11157
subst 11127 11128 11090 11154 11158
mulS 69 1
law 11160
subst 11123 11124 11090 11159 11161
intro 11162
gen 11163
mp 11093 11121 11164
gen 11165
gen 11166
mp 87 11087 11167
intro 11168
+ 112 17
* 11170 5
= 11171 1
* 1 18
* 5 11170
= 11174 1
+ 5169 64
+ 3792 3816
= 11177 1
+ 70 64
+ 148 3816
+ 148 1
= 11180 11181
spec 66 1 986
spec 65 5 11183
refl 11179
law 11185
subst 11182 64 59 11184 11186
+ 1 3816
= 11177 11188
spec 65 17 11183
refl 11176
law 11191
subst 11189 5169 70 11190 11192
subst 11178 11179 77 11187 11193
* 5 113
+ 3792 59
= 11195 11196
spec 73 17 3203
spec 11197 5 11198
subst 11175 11176 77 11194 11199
* 11170 1
* 1 11170
= 11201 11202
spec 66 18 986
spec 11203 1 11204
subst 11172 11173 77 11200 11205
gen 11206
gen 11207
gen 11208
mp 81 11169 11209
intro 11210
* 17 10291
* 17 193
+ 69 11213
= 11212 11214
imp 72 11215
all 11216
* 5 5818
+ 59 11101
= 11218 11219
ind 72
* 17 5786
= 11222 1
= 69 1
+ 59 0
+ 69 0
= 11226 11147
refl 11225
law 11228
subst 11227 0 11101 11116 11229
= 1 11226
add0 59
law 11232
subst 11231 11225 59 11233 11229
subst 11224 11225 11219 11230 11234
= 11222 70
refl 11218
law 11237
subst 11236 5818 1 5822 11238
subst 11223 59 11219 11235 11239
mp 11220 11221 11240
* 112 10305
= 11242 1
* 17 9
s 18
* 112 11245
= 11246 1
+ 68 17
* 112 18
+ 11249 112
= 11250 1
+ 71 17
+ 734 148
+ 11253 112
= 11254 1
+ 70 17
+ 69 11256
+ 148 112
+ 734 11258
+ 734 1
= 11259 11260
* 112 6
= 1 11262
mulS 17 1
law 11264
refl 11213
law 11266
subst 11263 11213 11256 11265 11267
refl 11257
law 11269
subst 11261 11256 11213 11268 11270
+ 11253 1
+ 734 11181
= 11272 11273
+ 3787 5
+ 11275 1
+ 3787 8
= 11276 11277
all 11278
spec 23 69 986
spec 11279 70 11280
spec 11274 17 11281
subst 11255 11257 11214 11271 11282
= 11250 1411
refl 11248
law 11285
subst 11284 68 71 986 11286
subst 11251 11252 11214 11283 11287
mulS 17 8
law 11289
subst 11247 11248 11214 11288 11290
= 11242 260
addS 5 1
law 11293
refl 11212
law 11295
subst 11292 10291 9 11294 11296
subst 11243 11244 11214 11291 11297
intro 11298
gen 11299
mp 11217 11241 11300
gen 11301
gen 11302
mp 75 11211 11303
intro 11304
= 11089 8804
imp 65 11306
all 11307
= 11095 48
ind 65
= 11101 1
* 0 5
= 1 11312
spec 49 1 986
refl 48
law 11315
subst 11313 48 0 11314 11316
subst 11311 0 48 11317 11106
mp 11309 11310 11318
= 11136 1
= 11133 1
+ 64 5
* 6 17
= 1 11323
spec 62 1 986
spec 61 5 11325
refl 8804
law 11327
subst 11324 8804 11322 11326 11328
= 11133 42
refl 11131
law 11331
subst 11330 59 64 986 11332
subst 11321 11322 8804 11329 11333
subst 11320 11131 8804 11334 11139
intro 11335
gen 11336
mp 11308 11319 11337
gen 11338
mp 67 11305 11339
intro 11340
* 6 193
+ 11089 193
= 11342 11343
imp 61 11344
all 11345
+ 11095 0
= 8936 11347
ind 61
= 8940 1
+ 11101 0
= 1 11351
add0 11095
law 11353
refl 11347
law 11355
subst 11352 11347 11095 11354 11356
subst 7351 11095 11347 11357 11109
subst 11350 0 11347 11358 8944
mp 11348 11349 11359
* 168 6
= 11361 1
+ 6043 168
= 11363 1
+ 60 6
+ 69 5
+ 11366 168
= 11367 1
+ 60 5
s 11369
+ 11366 17
s 11371
= 11372 1
+ 11131 1
s 11374
+ 11133 5
s 11376
= 11377 1
+ 11131 193
+ 11133 6
= 11380 10293
refl 11379
law 11382
subst 11381 11131 11089 11142 11383
= 1 11380
addS 11131 1
law 11386
subst 11385 11379 11375 11387 11383
subst 11378 11379 11343 11384 11388
= 11372 193
+ 11366 1
+ 11147 5
= 11391 11392
+ 820 1
+ 11260 5
= 11394 11395
all 11396
spec 29 59 986
spec 11397 1 11398
spec 11393 5 11399
refl 11370
law 11401
subst 11390 11369 11374 11400 11402
subst 11373 11375 11343 11389 11403
addS 60 5
law 11405
subst 11368 11370 11343 11404 11406
= 11363 10297
subst 11408 58 60 986 9066
subst 11364 11365 11343 11407 11409
mulS 6 1
law 11411
subst 11362 9064 11343 11410 11412
intro 11413
gen 11414
mp 11346 11360 11415
gen 11416
mp 63 11341 11417
intro 11418
* 51 193
= 11420 193
imp 56 11421
all 11422
* 51 0
= 11424 0
ind 56
mul0 51
law 11427
mp 11425 11426 11428
* 51 6
= 11430 1
+ 55 51
+ 301 51
= 11433 1
+ 55 0
s 11435
+ 301 0
s 11437
= 11438 1
s 55
= 302 193
refl 11440
law 11442
subst 11441 55 1 986 11443
= 11438 193
add0 55
law 11446
refl 11436
law 11448
subst 11445 11435 55 11447 11449
subst 11439 11440 193 11444 11450
addS 55 0
law 11452
subst 11434 11436 193 11451 11453
mulS 51 1
law 11455
subst 11431 11432 193 11454 11456
intro 11457
gen 11458
mp 11423 11429 11459
mp 57 11419 11460
intro 11461
= 3149 1
+ 11095 1
+ 11101 5
= 11465 1
= 11465 13
refl 11464
law 11468
subst 11467 11095 0 11106 11469
subst 11466 2 1 11075 11470
mulS 1 0
law 11472
subst 11463 11464 1 11471 11473
gen 11474
mp 54 11462 11475
intro 11476
* 0 193
= 11478 0
imp 49 11479
all 11480
* 0 0
= 11482 0
ind 49
mul0 0
law 11485
mp 11483 11484 11486
* 0 6
= 11488 1
+ 48 0
+ 11312 0
= 11491 1
add0 48
law 11493
subst 11492 48 0 986 11494
mulS 0 1
law 11496
subst 11489 11490 0 11495 11497
intro 11498
gen 11499
mp 11481 11487 11500
mp 50 11477 11501
intro 11502
= 113 25
imp 11504 9262
= 128 8
= 127 5
imp 11506 11507
all 11508
spec 40 17 986
spec 11509 5 11510
spec 11505 1 11511
= 135 1
spec 14 5 5814
subst 8483 13 8 11514 986
subst 11513 42 8 11515 10388
mp 36 11512 11516
intro 11517
gen 11518
gen 11519
gen 11520
mp 47 11503 11521
intro 11522
+ 17 193
= 11524 10291
imp 11525 37
imp 38 11526
all 11527
= 5786 5818
imp 11529 104
ind 38
subst 11055 5818 1 5822 986
subst 2130 5786 1 11532 10310
intro 11533
mp 11530 11531 11534
= 10348 9
inj 25 8
law 11537
+ 112 6
= 11539 1
subst 11540 10291 9 11294 986
= 1 11539
addS 17 1
law 11543
refl 11524
law 11545
subst 11542 11524 10348 11544 11546
subst 10351 11524 9 11541 11547
mp 11536 11538 11548
mp 36 986 11549
intro 11550
intro 11551
gen 11552
mp 11528 11535 11553
gen 11554
gen 11555
mp 41 11523 11556
intro 11557
+ 112 18
= 11559 1
+ 11170 5
= 11561 1
+ 268 1
+ 10021 1
= 11564 3862
spec 3055 17 3056
spec 11565 1 11566
= 11561 13
spec 1412 5 1413
refl 19
law 11570
subst 11568 18 268 11569 11571
subst 11562 11563 31 11567 11572
= 1 11561
+ 11170 1
= 11575 3861
spec 3886 5 3887
spec 11576 1 11577
subst 11574 19 20 11578 11571
subst 11560 19 31 11573 11579
gen 11580
gen 11581
gen 11582
mp 35 11558 11583
intro 11584
+ 17 13
+ 135 17
= 1 11587
spec 3886 1 3887
spec 3054 5 11589
refl 26
law 11591
subst 11588 26 11586 11590 11592
= 11559 113
refl 20
law 11595
subst 11594 8 13 3367 11596
subst 11560 11586 26 11593 11597
subst 11562 20 26 11598 11578
gen 11599
gen 11600
gen 11601
mp 30 11585 11602
intro 11603
+ 18 193
+ 17 10291
= 11605 11606
imp 21 11607
all 11608
+ 8 0
+ 5 5818
= 11610 11611
ind 21
+ 18 0
= 11614 1
= 18 25
= 1 5786
refl 5818
law 11618
subst 11617 5818 1 5822 11619
refl 8
law 11621
subst 11616 1 5818 11620 11622
add0 8
law 11624
subst 11615 8 11611 11623 11625
mp 11612 11613 11626
+ 11170 6
= 11628 1
s 19
s 11561
= 11631 1
s 20
s 11559
= 11634 1
+ 17 9
+ 112 11245
= 11637 113
= 1 10305
subst 11639 10291 9 11294 10321
refl 11636
law 11641
subst 11638 9 10291 11640 11642
= 1 11637
addS 17 8
law 11645
subst 11644 11636 11633 11646 11642
subst 11635 11636 11606 11643 11647
= 11631 193
refl 11630
law 11650
subst 11649 19 20 986 11651
subst 11632 11633 11606 11648 11652
addS 18 1
law 11654
subst 11629 11630 11606 11653 11655
intro 11656
gen 11657
mp 11609 11627 11658
gen 11659
gen 11660
mp 24 11604 11661
intro 11662
= 10291 5756
imp 14 11664
all 11665
= 5818 2
ind 14
+ 0 5
= 1 11669
refl 2
law 11671
subst 11670 2 1 11075 11672
subst 11053 1 2 11673 5822
mp 11667 11668 11674
= 11245 1
s 13
= 1 5759
spec 11 1 986
spec 10 5 11679
subst 11678 5756 11677 11680 5834
= 11245 193
refl 9
law 11683
subst 11682 8 13 986 11684
subst 11676 11677 5756 11681 11685
subst 10306 9 5756 11686 11294
intro 11687
gen 11688
mp 11666 11675 11689
gen 11690
mp 16 11663 11691
intro 11692
+ 6 193
s 10291
= 11694 11695
imp 10 11696
all 11697
+ 193 0
= 11699 5819
ind 10
+ 6 0
= 11702 1
subst 10243 1 5818 11620 10268
add0 193
law 11705
subst 11703 193 5819 11704 11706
mp 11700 11701 11707
+ 168 6
= 11709 1
s 7
s 5762
= 11712 1
s 9
s 11245
= 11715 193
refl 11714
law 11717
subst 11716 9 10291 11640 11718
= 11712 193
refl 11711
law 11721
subst 11720 7 9 986 11722
subst 11713 11714 11695 11719 11723
addS 6 1
law 11725
subst 11710 11711 11695 11724 11726
intro 11727
gen 11728
mp 11698 11708 11729
gen 11730
mp 12 11693 11731
intro 11732
+ 0 193
= 11734 193
imp 3 11735
all 11736
+ 0 0
= 11738 0
ind 3
add0 0
law 11741
mp 11739 11740 11742
+ 0 6
= 11744 1
s 2
s 11669
= 11747 193
refl 11746
law 11749
subst 11748 2 1 986 11750
addS 0 1
law 11752
subst 11745 11746 193 11751 11753
intro 11754
gen 11755
mp 11737 11743 11756
mp 4 11733 11757"
run_cmd PrimeSubsetMeta.Checked.install ``target ``certificate `PrimeSubsetReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ PrimeSubsetKernel.Derives .pa [] target :=
  (PrimeSubsetKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : PrimeSubsetKernel.Env) : PrimeSubsetKernel.Holds ρ target :=
  PrimeSubsetKernel.accept_sound verified ρ
theorem paConsistent : ¬ PrimeSubsetKernel.Derives .pa [] .bot := PrimeSubsetKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n3 * n6) = n0) → False)) → False) → False)) → False) → (n5 = (n4 + n3))) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n3 * n6) = n0) → False)) → False) → False)) → False) → False) → (n5 = n4)) → False)) → False))))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → (((n5 = n4) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((((∀ n6 : Nat, (((n3 * n6) = n0) → False)) → False) → ((n5 = (n4 + n3)) → False)) → False) → False)) → False)))))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → (((n5 = n4) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((((∀ n6 : Nat, (((n3 * n6) = n0) → False)) → False) → ((n5 = (n4 + n3)) → False)) → False) → False)) → False)))))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((((∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n4 * n7) = n0) → False)) → False) → False)) → False) → (n6 = (n5 + n4))) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n4 * n7) = n0) → False)) → False) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → (((n5 = n4) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((((∀ n6 : Nat, (((n3 * n6) = n0) → False)) → False) → ((n5 = (n4 + n3)) → False)) → False) → False)) → False)))))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → False)) → False) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) :=
  PrimeSubsetKernel.export_negative verified PrimeSubsetKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ (∃ n6 : Nat, ((n3 * n6) = n0))) → (n5 = (n4 + n3))) ∧ ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ (∃ n6 : Nat, ((n3 * n6) = n0))) → False) → (n5 = n4))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0))))))))) → ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → (((n5 = n4) → False) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ ((∃ n6 : Nat, ((n3 * n6) = n0)) ∧ (n5 = (n4 + n3))))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → (((n5 = n4) → False) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ ((∃ n6 : Nat, ((n3 * n6) = n0)) ∧ (n5 = (n4 + n3))))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0))))))))) → False))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((∃ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) ∧ (∃ n7 : Nat, ((n4 * n7) = n0))) → (n6 = (n5 + n4))) ∧ ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) ∧ (∃ n7 : Nat, ((n4 * n7) = n0))) → False) → (n6 = n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))) ∧ (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → (((n5 = n4) → False) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ ((∃ n6 : Nat, ((n3 * n6) = n0)) ∧ (n5 = (n4 + n3))))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0))))))))) → False)) → False))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))))))))))))))))) :=
  PrimeSubsetKernel.export_correct verified PrimeSubsetKernel.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end PrimeSubsetReplay
