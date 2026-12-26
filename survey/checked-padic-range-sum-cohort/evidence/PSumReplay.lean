-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact PSumReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PSumKernel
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

end PSumKernel



namespace PSumKernel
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

end PSumKernel



namespace PSumKernel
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

end PSumKernel



namespace PSumKernel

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

end PSumKernel



namespace PSumKernel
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

end PSumKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PSumKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PSumKernel.Term.var
  | "z" => some ``PSumKernel.Term.zero
  | "s" => some ``PSumKernel.Term.succ
  | "+" => some ``PSumKernel.Term.add
  | "*" => some ``PSumKernel.Term.mul
  | "bot" => some ``PSumKernel.Form.bot
  | "=" => some ``PSumKernel.Form.eq
  | "in" => some ``PSumKernel.Form.mem
  | "imp" => some ``PSumKernel.Form.imp
  | "all" => some ``PSumKernel.Form.allN
  | "allS" => some ``PSumKernel.Form.allS
  | "refl" => some ``PSumKernel.Law.refl
  | "inj" => some ``PSumKernel.Law.injective
  | "nz" => some ``PSumKernel.Law.nonzero
  | "add0" => some ``PSumKernel.Law.addZero
  | "addS" => some ``PSumKernel.Law.addSucc
  | "mul0" => some ``PSumKernel.Law.mulZero
  | "mulS" => some ``PSumKernel.Law.mulSucc
  | "?" => some ``PSumKernel.Proof.hole
  | "hyp" => some ``PSumKernel.Proof.hyp
  | "law" => some ``PSumKernel.Proof.law
  | "intro" => some ``PSumKernel.Proof.intro
  | "mp" => some ``PSumKernel.Proof.app
  | "dne" => some ``PSumKernel.Proof.dne
  | "gen" => some ``PSumKernel.Proof.genN
  | "genS" => some ``PSumKernel.Proof.genS
  | "spec" => some ``PSumKernel.Proof.specN
  | "specS" => some ``PSumKernel.Proof.specS
  | "subst" => some ``PSumKernel.Proof.subst
  | "ind" => some ``PSumKernel.Proof.ind
  | "comp" => some ``PSumKernel.Proof.comp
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

end PSumKernel.Export



namespace PSumMeta.Direct
open PSumKernel Lean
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
  | term (t : PSumKernel.Term)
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

def termM : PSumKernel.Term → M Expr
  | .var n => do aM ``PSumKernel.Term.var #[← natM n]
  | .zero => cM ``PSumKernel.Term.zero
  | .succ x => do aM ``PSumKernel.Term.succ #[← termM x]
  | .add x y => do aM ``PSumKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``PSumKernel.Term.mul #[← termM x,← termM y]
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

end PSumMeta.Direct

open PSumKernel Lean
namespace PSumMeta.Checked
open PSumMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (PSumKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : PSumKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : PSumKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PSumMeta.Checked

namespace PSumMeta.Checked
open PSumKernel Lean Direct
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
end PSumMeta.Checked



namespace PSumReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PSumKernel.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n6
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n7
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n4
v n3
* 27 28
= 29 0
v n5
+ 5 31
= 12 32
imp 33 7
all 34
imp 35 7
= 12 27
imp 37 7
all 38
imp 39 7
imp 40 18
imp 36 41
all 42
imp 43 7
imp 30 44
imp 45 7
+ 13 3
= 47 1
imp 48 7
all 49
imp 50 7
v n2
= 52 0
imp 51 53
+ 31 27
= 55 0
imp 56 53
* 1 11
s 58
= 4 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 1
= 52 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
s 52
+ 73 3
v n8
= 74 75
imp 76 7
all 77
imp 78 7
s 11
+ 80 3
* 73 28
s 82
= 81 83
imp 84 7
all 85
imp 86 7
* 3 83
+ 88 11
= 27 89
imp 90 7
all 91
imp 92 7
imp 93 7
imp 87 94
imp 95 7
v n12
* 11 97
s 98
+ 99 3
s 73
* 101 28
s 102
= 100 103
imp 104 7
all 105
imp 106 7
* 3 103
+ 108 98
= 27 109
imp 110 7
all 111
imp 112 7
imp 113 7
imp 107 114
imp 115 7
imp 96 116
imp 79 117
all 118
all 119
s 28
+ 121 3
s 5
* 123 11
s 124
= 122 125
imp 126 7
all 127
imp 128 7
* 3 125
+ 130 28
= 52 131
imp 132 7
all 133
imp 134 7
imp 135 7
imp 129 136
imp 137 7
imp 138 7
imp 120 139
imp 140 7
imp 141 7
imp 72 142
imp 143 7
imp 144 7
all 145
imp 146 7
imp 147 7
all 148
imp 149 7
* 3 11
= 151 32
imp 152 7
imp 150 153
imp 154 7
imp 155 7
all 156
imp 157 7
= 4 13
imp 159 7
all 160
imp 161 7
imp 56 7
* 13 3
= 164 11
imp 165 7
all 166
imp 167 7
imp 168 7
imp 163 169
imp 162 170
imp 171 7
imp 158 172
imp 173 7
imp 174 7
imp 57 175
imp 176 7
imp 177 7
imp 54 178
imp 179 7
imp 180 7
all 181
imp 182 7
= 11 0
imp 51 184
= 28 0
imp 186 184
= 74 13
imp 188 7
all 189
imp 190 7
imp 191 117
all 192
all 193
s 31
* 195 11
s 196
= 122 197
imp 198 7
all 199
imp 200 7
* 3 197
+ 202 28
= 52 203
imp 204 7
all 205
imp 206 7
imp 207 7
imp 201 208
imp 209 7
imp 210 7
imp 194 211
imp 212 7
imp 213 7
imp 72 214
imp 215 7
imp 216 7
all 217
imp 218 7
imp 219 7
all 220
imp 221 7
= 151 27
imp 223 7
imp 222 224
imp 225 7
imp 226 7
all 227
imp 228 7
imp 186 7
imp 230 169
imp 162 231
imp 232 7
imp 229 233
imp 234 7
imp 235 7
imp 187 236
imp 237 7
imp 238 7
imp 185 239
imp 240 7
imp 241 7
all 242
imp 243 7
= 81 52
imp 245 7
all 246
imp 247 7
* 5 3
= 249 31
imp 250 7
all 251
imp 252 7
= 249 27
imp 254 7
all 255
imp 256 7
= 249 28
imp 258 7
all 259
imp 260 7
imp 261 7
imp 262 7
imp 257 263
imp 264 7
imp 265 7
imp 253 266
imp 267 7
imp 248 268
imp 244 269
imp 183 270
imp 46 271
imp 26 272
all 273
all 274
all 275
all 276
all 277
all 278
+ 27 28
= 280 0
imp 281 7
imp 244 248
imp 183 283
imp 282 284
imp 268 285
imp 26 286
all 287
all 288
all 289
all 290
all 291
all 292
v n17
= 4 294
imp 295 7
all 296
imp 297 7
v n18
= 12 299
imp 300 7
all 301
imp 302 7
= 3 294
imp 19 304
imp 303 305
all 306
imp 307 7
imp 298 308
imp 309 7
+ 1 3
v n16
s 312
* 313 75
s 314
= 311 315
imp 316 7
all 317
imp 318 7
v n9
* 3 315
+ 321 0
= 320 322
imp 323 7
all 324
imp 325 7
imp 326 7
imp 319 327
imp 328 7
* 313 5
s 330
= 311 331
imp 332 7
all 333
imp 334 7
* 3 331
+ 336 0
= 13 337
imp 338 7
all 339
imp 340 7
imp 341 7
imp 335 342
imp 343 7
* 313 27
s 345
= 4 346
imp 347 7
all 348
imp 349 7
* 3 346
+ 351 1
= 31 352
imp 353 7
all 354
imp 355 7
imp 356 7
imp 350 357
imp 358 7
s 27
+ 360 3
v n20
= 361 362
imp 363 7
all 364
imp 365 7
* 360 299
s 367
= 122 368
imp 369 7
all 370
imp 371 7
v n19
* 3 368
+ 374 28
= 373 375
imp 376 7
all 377
imp 378 7
imp 379 7
imp 372 380
imp 381 7
* 360 312
s 383
= 74 384
imp 385 7
all 386
imp 387 7
* 3 384
+ 389 52
= 294 390
imp 391 7
all 392
imp 393 7
imp 394 7
imp 388 395
imp 396 7
v n14
* 360 398
s 399
= 81 400
imp 401 7
all 402
imp 403 7
v n15
* 3 400
+ 406 11
= 405 407
imp 408 7
all 409
imp 410 7
imp 411 7
imp 404 412
imp 413 7
v n21
* 415 3
= 416 28
imp 417 7
all 418
imp 419 7
= 416 52
imp 421 7
all 422
imp 423 7
= 416 11
imp 425 7
all 426
imp 427 7
imp 428 7
imp 429 7
imp 424 430
imp 431 7
imp 432 7
imp 420 433
imp 434 7
imp 414 435
imp 397 436
imp 382 437
imp 366 438
all 439
all 440
all 441
all 442
v n10
s 444
+ 445 3
v n26
= 446 447
imp 448 7
all 449
imp 450 7
s 320
+ 452 3
s 445
* 454 299
s 455
= 453 456
imp 457 7
all 458
imp 459 7
* 3 456
+ 461 320
= 373 462
imp 463 7
all 464
imp 465 7
imp 466 7
imp 460 467
imp 468 7
s 75
+ 470 3
* 454 312
s 472
= 471 473
imp 474 7
all 475
imp 476 7
* 3 473
+ 478 75
= 294 479
imp 480 7
all 481
imp 482 7
imp 483 7
imp 477 484
imp 485 7
s 13
+ 487 3
* 454 398
s 489
= 488 490
imp 491 7
all 492
imp 493 7
* 3 490
+ 495 13
= 405 496
imp 497 7
all 498
imp 499 7
imp 500 7
imp 494 501
imp 502 7
+ 123 3
v n24
* 445 505
s 506
= 504 507
imp 508 7
all 509
imp 510 7
v n25
* 3 507
+ 513 5
= 512 514
imp 515 7
all 516
imp 517 7
imp 518 7
imp 511 519
imp 520 7
+ 195 3
v n22
* 445 523
s 524
= 522 525
imp 526 7
all 527
imp 528 7
v n23
* 3 525
+ 531 31
= 530 532
imp 533 7
all 534
imp 535 7
imp 536 7
imp 529 537
imp 538 7
* 445 362
s 540
= 361 541
imp 542 7
all 543
imp 544 7
* 3 541
+ 546 27
= 415 547
imp 548 7
all 549
imp 550 7
imp 551 7
imp 545 552
imp 553 7
* 445 299
s 555
= 122 556
imp 557 7
all 558
imp 559 7
* 3 556
+ 561 28
= 373 562
imp 563 7
all 564
imp 565 7
imp 566 7
imp 560 567
imp 568 7
* 445 312
s 570
= 74 571
imp 572 7
all 573
imp 574 7
* 3 571
+ 576 52
= 294 577
imp 578 7
all 579
imp 580 7
imp 581 7
imp 575 582
imp 583 7
* 445 398
s 585
= 81 586
imp 587 7
all 588
imp 589 7
* 3 586
+ 591 11
= 405 592
imp 593 7
all 594
imp 595 7
imp 596 7
imp 590 597
imp 598 7
* 52 11
= 600 0
= 12 280
imp 602 7
all 603
imp 604 7
= 12 52
imp 606 7
all 607
imp 608 7
imp 609 18
imp 605 610
all 611
imp 612 7
imp 601 613
imp 614 7
* 5 28
* 52 616
* 28 3
* 13 618
* 27 249
+ 619 620
+ 617 621
* 11 616
* 75 618
* 31 249
+ 624 625
+ 623 626
= 622 627
imp 628 7
imp 615 629
imp 630 7
imp 599 631
imp 584 632
imp 569 633
imp 554 634
imp 539 635
imp 521 636
imp 503 637
imp 486 638
imp 469 639
imp 451 640
all 641
all 642
all 643
all 644
all 645
all 646
all 647
all 648
all 649
all 650
* 1 75
s 652
= 122 653
imp 654 7
all 655
imp 656 7
* 3 653
+ 658 28
= 320 659
imp 660 7
all 661
imp 662 7
imp 663 7
imp 657 664
imp 665 7
* 1 5
s 667
= 74 668
imp 669 7
all 670
imp 671 7
* 3 668
+ 673 52
= 13 674
imp 675 7
all 676
imp 677 7
imp 678 7
imp 672 679
imp 680 7
* 1 27
s 682
= 81 683
imp 684 7
all 685
imp 686 7
* 3 683
+ 688 11
= 31 689
imp 690 7
all 691
imp 692 7
imp 693 7
imp 687 694
imp 695 7
* 294 3
= 697 28
imp 698 7
all 699
imp 700 7
= 697 52
imp 702 7
all 703
imp 704 7
= 697 11
imp 706 7
all 707
imp 708 7
imp 709 7
imp 710 7
imp 705 711
imp 712 7
imp 713 7
imp 701 714
imp 715 7
imp 696 716
imp 681 717
imp 666 718
imp 651 719
imp 443 720
imp 359 721
imp 344 722
imp 329 723
imp 310 724
all 725
all 726
all 727
all 728
all 729
all 730
all 731
all 732
all 733
all 734
all 735
all 736
all 737
all 738
all 739
all 740
all 741
* 360 11
s 743
= 122 744
imp 745 7
all 746
imp 747 7
* 3 744
+ 749 28
= 52 750
imp 751 7
all 752
imp 753 7
imp 754 7
imp 748 755
imp 756 7
= 74 5
imp 758 7
all 759
imp 760 7
* 73 13
s 762
= 81 763
imp 764 7
all 765
imp 766 7
* 3 763
+ 768 11
= 75 769
imp 770 7
all 771
imp 772 7
imp 773 7
imp 767 774
imp 775 7
imp 776 96
imp 761 777
all 778
all 779
imp 780 7
imp 757 781
imp 782 7
imp 783 7
all 784
imp 785 7
imp 786 7
all 787
imp 788 7
all 789
all 790
all 791
all 792
imp 793 7
imp 742 794
imp 795 7
imp 796 7
imp 293 797
imp 798 7
imp 799 7
imp 279 800
imp 801 7"
noncomputable def certificate : PSumKernel.Proof :=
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 281
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 262 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 70 5
imp 924 89
all 925
imp 926 89
= 341 5
imp 928 89
all 929
imp 930 89
imp 927 931
imp 345 932
all 933
all 934
all 935
* 5 599
s 937
+ 938 1
= 939 288
imp 940 89
all 941
imp 942 89
+ 293 937
= 142 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 281 951
imp 266 952
all 953
all 954
= 752 249
imp 956 89
all 957
imp 958 89
+ 254 127
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 955 968
imp 969 89
imp 970 89
imp 262 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 1 51
imp 979 980
all 981
all 982
= 752 889
imp 984 89
all 985
imp 986 89
+ 894 127
= 17 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 995 89
imp 883 996
imp 997 89
imp 998 89
imp 262 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 184 606
imp 1008 89
all 1009
imp 1010 89
* 5 777
s 1012
+ 1013 1
= 1014 288
imp 1015 89
all 1016
imp 1017 89
+ 293 1012
= 142 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1018 1024
imp 1025 89
imp 281 1026
imp 1011 1027
all 1028
all 1029
* 650 5
s 1031
= 752 1032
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
imp 1045 89
imp 1030 1046
imp 1047 89
imp 1048 89
imp 262 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
* 1 127
= 5 1058
imp 1059 89
imp 1057 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1007 1065
all 1066
all 1067
all 1068
= 649 1032
imp 1070 89
all 1071
imp 1072 89
+ 1037 142
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 89
imp 1030 1082
imp 1083 89
imp 1084 89
imp 262 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1057 119
imp 1093 1094
all 1095
all 1096
all 1097
all 1098
* 5 810
s 1100
+ 1101 1
= 1102 288
imp 1103 89
all 1104
imp 1105 89
+ 293 1100
= 142 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 281 1114
imp 770 1115
all 1116
all 1117
imp 1118 864
imp 1119 89
imp 1120 89
imp 262 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
+ 777 599
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 1115
all 1135
all 1136
* 282 127
s 1138
+ 1139 1
+ 599 142
s 1141
* 1142 5
s 1143
= 1140 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 1138
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1137 1158
imp 1159 89
imp 1160 89
imp 262 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1129 1169
all 1170
all 1171
imp 875 1172
all 1173
all 1174
all 1175
= 184 777
imp 1177 89
all 1178
imp 1179 89
imp 1180 1115
all 1181
all 1182
* 876 5
s 1184
= 649 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 142
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1183 1199
imp 1200 89
imp 1201 89
imp 262 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1011 1115
all 1211
all 1212
imp 1213 1046
imp 1214 89
imp 1215 89
imp 262 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 927
imp 1210 1225
imp 147 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 17 0
imp 1233 89
* 436 1
= 1235 163
imp 1236 89
all 1237
imp 1238 89
imp 1239 927
imp 1234 1240
all 1241
all 1242
all 1243
= 247 282
imp 1245 89
all 1246
imp 1247 89
v n10
* 5 1249
s 1250
+ 1251 1
= 1252 288
imp 1253 89
all 1254
imp 1255 89
+ 293 1250
= 142 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 281 1264
imp 1011 1265
all 1266
all 1267
imp 1268 1046
imp 1269 89
imp 1270 89
imp 262 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
= 64 127
imp 1279 1280
all 1281
* 282 1
= 1283 5
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
= 184 810
imp 1289 89
all 1290
imp 1291 89
imp 1292 1265
all 1293
all 1294
s 606
* 1296 5
s 1297
= 752 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 262 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 584
all 1324
= 143 17
imp 1326 89
all 1327
imp 1328 89
imp 1325 1329
imp 1329 1325
imp 1331 89
imp 1330 1332
imp 1333 89
imp 1288 1334
imp 1282 1335
imp 1234 1336
imp 1248 1337
all 1338
all 1339
all 1340
all 1341
all 1342
+ 282 1
= 1344 51
imp 1345 89
all 1346
imp 1347 89
imp 1348 1233
= 127 0
imp 1350 1233
imp 1180 1265
all 1352
all 1353
= 752 1185
imp 1355 89
all 1356
imp 1357 89
+ 1190 127
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1354 1367
imp 1368 89
imp 1369 89
imp 262 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
* 1 17
= 1379 142
imp 1380 89
imp 1378 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1350 89
= 1283 17
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1387 1392
imp 1248 1393
imp 1394 89
imp 1386 1395
imp 1396 89
imp 1397 89
imp 1351 1398
imp 1399 89
imp 1400 89
imp 1349 1401
imp 1402 89
imp 1224 1280
imp 1403 1404
all 1405
all 1406
all 1407
all 1408
all 1409
= 143 51
imp 1411 89
all 1412
imp 1413 89
= 5 0
imp 1414 1415
imp 1233 1415
imp 1280 89
imp 1224 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
= 247 142
imp 1424 89
all 1425
imp 1426 89
* 142 1
= 1428 5
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1234 1433
imp 1427 1434
imp 1435 89
imp 1423 1436
imp 1437 89
imp 1438 89
imp 1417 1439
imp 1440 89
imp 1441 89
imp 1416 1442
imp 1443 89
all 1404
imp 1444 1445
all 1446
all 1447
all 1448
all 1449
imp 1444 1435
all 1451
all 1452
all 1453
all 1454
imp 1224 584
all 1456
imp 1444 1457
all 1458
all 1459
all 1460
all 1461
= 128 51
imp 1463 89
all 1464
imp 1465 89
imp 1466 1415
= 0 0
imp 1468 1415
= 64 0
imp 1470 89
imp 1057 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 247 127
imp 1477 89
all 1478
imp 1479 89
imp 1468 89
imp 931 89
imp 1481 1482
imp 1480 1483
imp 1484 89
imp 1476 1485
imp 1486 89
imp 1487 89
imp 1469 1488
imp 1489 89
imp 1490 89
imp 1467 1491
imp 1492 89
imp 1493 1415
all 1494
all 1495
all 1496
imp 1444 1416
all 1498
all 1499
all 1500
all 1501
+ 599 1
= 1503 51
imp 1504 89
all 1505
imp 1506 89
imp 1507 1350
= 142 0
imp 1509 1350
v n11
* 5 1511
s 1512
+ 1513 1
= 1514 288
imp 1515 89
all 1516
imp 1517 89
+ 293 1512
= 142 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 281 1526
imp 1292 1527
all 1528
all 1529
imp 1530 1312
imp 1531 89
imp 1532 89
imp 262 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 1058 282
imp 1542 89
imp 1541 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 247 599
imp 1549 89
all 1550
imp 1551 89
imp 1509 89
* 599 1
= 1554 127
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1552 1560
imp 1561 89
imp 1548 1562
imp 1563 89
imp 1564 89
imp 1510 1565
imp 1566 89
imp 1567 89
imp 1508 1568
imp 1569 89
imp 1507 1415
imp 1509 1415
imp 1011 1527
all 1573
all 1574
imp 1575 1046
imp 1576 89
imp 1577 89
imp 262 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 64 282
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 1554 5
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1553 1598
imp 1552 1599
imp 1600 89
imp 1593 1601
imp 1602 89
imp 1603 89
imp 1572 1604
imp 1605 89
imp 1606 89
imp 1571 1607
imp 1608 89
= 127 5
imp 1609 1610
imp 1570 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
imp 927 89
imp 1444 89
all 1620
imp 1621 89
imp 1622 206
all 1623
imp 1619 1624
all 1625
all 1626
imp 980 89
= 1 142
imp 1628 1629
imp 455 1630
all 1631
imp 1632 89
imp 1427 1633
imp 1634 89
= 64 142
imp 1636 89
imp 1378 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1387 1288
imp 1248 1643
imp 1644 89
imp 1642 1645
imp 1646 89
imp 1647 89
imp 1351 1648
imp 1649 89
imp 1650 89
imp 1349 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
= 1428 127
imp 1657 89
all 1658
imp 1659 89
imp 466 1660
imp 1656 1661
imp 1635 1662
all 1663
all 1664
all 1665
all 1666
= 341 18
imp 1668 89
all 1669
imp 1670 89
imp 931 1671
imp 345 1672
all 1673
all 1674
all 1675
+ 142 127
= 59 1677
imp 1678 89
all 1679
imp 1680 89
imp 371 980
imp 1681 1682
all 1683
= 1428 17
imp 1685 89
all 1686
imp 1687 89
imp 1688 1433
imp 1660 1689
imp 1684 1690
imp 1635 1691
all 1692
all 1693
all 1694
all 1695
= 59 606
imp 1697 89
all 1698
imp 1699 89
= 1 599
imp 1628 1701
imp 1700 1702
all 1703
imp 1704 89
imp 1552 1705
imp 1706 89
* 142 127
= 1708 0
+ 599 282
= 59 1710
imp 1711 89
all 1712
imp 1713 89
imp 584 980
imp 1714 1715
all 1716
imp 1717 89
imp 1709 1718
imp 1719 89
+ 606 1
= 1721 51
imp 1722 89
all 1723
imp 1724 89
imp 1725 1233
+ 282 142
= 1727 0
imp 1728 1233
v n12
* 5 1730
s 1731
+ 1732 1
= 1733 288
imp 1734 89
all 1735
imp 1736 89
+ 293 1731
= 142 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1737 1743
imp 1744 89
imp 281 1745
imp 1180 1746
all 1747
all 1748
imp 1749 1367
imp 1750 89
imp 1751 89
imp 262 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
= 64 1710
imp 1761 89
imp 1760 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
= 247 606
imp 1768 89
all 1769
imp 1770 89
imp 1728 89
* 606 1
= 1773 5
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1772 1778
imp 1771 1779
imp 1780 89
imp 1767 1781
imp 1782 89
imp 1783 89
imp 1729 1784
imp 1785 89
imp 1786 89
imp 1726 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1725 1415
imp 1350 1415
imp 1011 1746
all 1795
all 1796
imp 1797 1046
imp 1798 89
imp 1799 89
imp 262 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 1637
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1387 1778
imp 1771 1814
imp 1815 89
imp 1813 1816
imp 1817 89
imp 1818 89
imp 1794 1819
imp 1820 89
imp 1821 89
imp 1793 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 1554 282
imp 1828 89
all 1829
imp 1830 89
= 1554 142
imp 1832 89
all 1833
imp 1834 89
imp 1559 89
imp 1835 1836
imp 1837 89
imp 1838 89
imp 1831 1839
imp 1840 89
imp 466 1841
imp 1827 1842
imp 1792 1843
imp 1720 1844
imp 1707 1845
all 1846
all 1847
all 1848
all 1849
all 1850
all 1851
= 649 127
imp 1853 89
all 1854
imp 1855 89
s 161
+ 1857 1
= 1858 163
imp 1859 89
all 1860
imp 1861 89
imp 123 1862
imp 328 1863
imp 1856 1864
all 1865
all 1866
all 1867
all 1868
imp 1622 89
all 1870
imp 1871 89
all 1872
all 1873
imp 1057 371
all 1875
imp 1348 1415
imp 1279 1418
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1234 1288
imp 1248 1883
imp 1884 89
imp 1882 1885
imp 1886 89
imp 1887 89
imp 1417 1888
imp 1889 89
imp 1890 89
imp 1877 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 136
all 1897
imp 1876 1898
imp 1898 1876
imp 1900 89
imp 1899 1901
imp 1902 89
imp 207 1903
imp 1480 1904
all 1905
all 1906
all 1907
= 1 127
imp 1628 1909
imp 584 1910
all 1911
imp 1912 89
imp 1480 1913
imp 1914 89
imp 1415 89
imp 770 1027
all 1917
all 1918
imp 1919 864
imp 1920 89
imp 1921 89
imp 262 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 503
all 1931
imp 1279 1637
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 1645
imp 1938 89
imp 1939 89
imp 1794 1940
imp 1941 89
imp 1942 89
imp 1877 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 123
all 1949
imp 1932 1950
imp 1950 1932
imp 1952 89
imp 1951 1953
imp 1954 89
imp 1916 1955
imp 1915 1956
all 1957
all 1958
all 1959
= 184 51
imp 1961 89
all 1962
imp 1963 89
imp 1964 302
all 1965
all 1966
* 246 5
s 1968
= 752 1969
imp 1970 89
all 1971
imp 1972 89
* 1 1969
+ 1974 127
= 17 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1973 1980
imp 1981 89
imp 1982 89
imp 1967 1983
imp 1984 89
imp 1985 89
imp 262 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
all 1994
imp 345 332
imp 1622 1996
imp 1916 1997
imp 1915 1998
all 1999
all 2000
all 2001
= 1677 0
imp 2003 89
imp 1827 466
imp 1792 2005
imp 2004 2006
imp 1841 2007
imp 1707 2008
all 2009
all 2010
all 2011
all 2012
all 2013
all 2014
imp 207 123
imp 927 2016
all 2017
all 2018
= 247 5
imp 2020 89
all 2021
imp 2022 89
= 1 5
imp 1628 2024
imp 371 2025
all 2026
imp 2027 89
imp 2023 2028
imp 2029 89
= 59 51
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2035 89
imp 102 2036
imp 2037 89
imp 2038 89
imp 102 2039
imp 2040 89
imp 2030 2041
all 2042
imp 231 89
all 2044
imp 2045 89
imp 2046 206
all 2047
imp 371 371
imp 102 2049
all 2050
imp 2051 89
imp 92 2052
imp 2053 89
imp 2054 89
imp 102 2055
imp 2056 89
all 2057
+ 69 1
= 2059 127
imp 2060 89
imp 510 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 332 2069
all 2070
all 2071
imp 1233 1909
+ 341 5
= 2074 142
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 510 2079
imp 2080 89
imp 580 2081
imp 2082 89
imp 2073 2083
imp 2084 89
imp 2063 2085
all 2086
all 2087
all 2088
all 2089
= 1 17
imp 1415 2091
+ 70 5
= 2093 127
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 466 2098
imp 2099 89
imp 328 2100
imp 2101 89
imp 2092 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
all 2107
all 2108
imp 503 371
imp 584 2110
all 2111
imp 2112 89
imp 371 2113
imp 2114 89
imp 2115 89
imp 503 2116
imp 2117 89
imp 584 371
imp 503 2119
all 2120
imp 2121 89
imp 503 2122
imp 2123 89
imp 2124 89
imp 371 2125
imp 2126 89
imp 2118 2127
all 2128
all 2129
all 2130
imp 1671 931
imp 345 2132
all 2133
all 2134
all 2135
imp 1671 345
imp 931 2137
all 2138
all 2139
all 2140
+ 17 163
+ 0 341
= 2142 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 927
all 2151
all 2152
* 282 5
+ 142 2154
+ 127 1283
= 2155 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
+ 127 2154
+ 17 1283
= 2164 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
= 2155 2165
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2172 2179
imp 2163 2180
all 2181
all 2182
all 2183
all 2184
* 142 5
+ 127 2186
+ 17 1428
= 2187 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
+ 17 2186
+ 127 1428
= 2196 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2195 2204
all 2205
all 2206
all 2207
imp 2195 2172
imp 1660 2209
all 2210
all 2211
all 2212
all 2213
imp 927 2150
all 2215
all 2216
imp 455 371
imp 584 2218
all 2219
imp 2220 89
imp 584 2221
imp 2222 89
imp 2223 89
imp 503 2224
imp 2225 89
imp 503 2218
all 2227
imp 2228 89
imp 584 2229
imp 2230 89
imp 2231 89
imp 371 2232
imp 2233 89
imp 2226 2234
imp 2163 2235
all 2236
all 2237
all 2238
all 2239
= 7 142
imp 2241 89
all 2242
imp 2243 89
+ 436 1
= 2245 142
imp 2246 89
imp 2244 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 580 2252
imp 2253 89
imp 1417 2254
imp 2255 89
imp 2063 2256
all 2257
all 2258
all 2259
all 2260
imp 1415 206
imp 328 2066
imp 2263 89
imp 2262 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
all 2269
all 2270
= 752 282
imp 2272 89
all 2273
imp 2274 89
+ 1708 17
= 2276 282
imp 2277 89
imp 2275 2278
imp 2279 89
= 7 282
imp 2281 89
all 2282
imp 2283 89
+ 2186 1
= 2285 282
imp 2286 89
imp 2284 2287
imp 2288 89
= 17 1
imp 2290 89
imp 1610 2291
imp 2292 89
imp 2289 2293
imp 2280 2294
all 2295
all 2296
all 2297
all 2298
all 2299
all 2300
imp 2085 2063
imp 2256 2302
imp 580 2303
all 2304
all 2305
all 2306
all 2307
imp 2085 2060
imp 2256 2309
all 2310
all 2311
all 2312
all 2313
+ 142 341
= 2142 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2104 2322
all 2323
all 2324
all 2325
= 5 17
imp 1350 2327
= 184 142
imp 2329 89
all 2330
imp 2331 89
+ 1428 17
= 2333 127
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2332 2338
imp 2339 89
imp 447 2340
imp 2341 89
imp 2328 2342
imp 2343 89
imp 455 2119
all 2345
imp 2346 89
imp 503 2347
imp 2348 89
imp 2349 89
imp 584 2350
imp 2351 89
imp 2234 2352
imp 2344 2353
all 2354
all 2355
all 2356
all 2357
imp 2118 89
all 2359
imp 2360 89
imp 462 2361
all 2362
all 2363
all 2364
all 2361
all 2366
imp 927 1239
all 2368
all 2369
all 2370
= 341 282
imp 2372 89
all 2373
imp 2374 89
= 341 142
imp 2376 89
all 2377
imp 2378 89
= 59 599
imp 2380 89
all 2381
imp 2382 89
imp 455 584
imp 2383 2384
all 2385
imp 2386 89
imp 2379 2387
imp 2388 89
imp 2389 89
imp 2375 2390
imp 2391 89
* 17 282
= 59 2393
imp 2394 89
all 2395
imp 2396 89
* 17 142
= 59 2398
imp 2399 89
all 2400
imp 2401 89
* 17 127
= 59 2403
imp 2404 89
all 2405
imp 2406 89
imp 2402 2407
imp 2397 2408
imp 2392 2409
all 2410
all 2411
all 2412
all 2413
all 2414
imp 119 927
all 2416
all 2417
imp 503 1682
all 2419
= 55 17
imp 2421 89
all 2422
imp 2423 89
imp 371 2034
imp 503 2425
all 2426
imp 2427 89
imp 97 2428
imp 2429 89
imp 2430 89
imp 2424 2431
imp 2432 89
imp 2420 2433
all 2434
all 2435
imp 503 980
imp 371 2437
all 2438
= 59 436
imp 2440 89
all 2441
imp 2442 89
imp 2443 503
imp 503 2443
imp 2445 89
imp 2444 2446
imp 2447 89
imp 2439 2448
all 2449
all 2450
all 2451
imp 371 1715
all 2453
imp 2443 371
imp 371 2443
imp 2456 89
imp 2455 2457
imp 2458 89
imp 2454 2459
all 2460
all 2461
all 2462
imp 345 89
imp 349 89
imp 1482 2465
imp 2464 2466
imp 1915 2467
all 2468
all 2469
all 2470
= 247 1249
imp 2472 89
all 2473
imp 2474 89
= 59 1511
imp 2476 89
all 2477
imp 2478 89
= 1 1249
imp 1628 2480
imp 2479 2481
all 2482
imp 2483 89
imp 2475 2484
imp 2485 89
* 1249 1
= 2487 810
imp 2488 89
all 2489
imp 2490 89
= 2487 777
imp 2492 89
all 2493
imp 2494 89
= 2487 606
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2500 89
imp 2495 2501
imp 2502 89
imp 2503 89
imp 2491 2504
imp 2505 89
= 2487 599
imp 2507 89
all 2508
imp 2509 89
= 2487 282
imp 2511 89
all 2512
imp 2513 89
= 2487 142
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2519 89
imp 2514 2520
imp 2521 89
imp 2522 89
imp 2510 2523
imp 2524 89
= 69 0
imp 1684 89
imp 2526 2527
imp 2528 89
* 599 127
* 17 2530
* 606 341
* 142 1554
+ 2532 2533
+ 2531 2534
* 5 2530
* 777 341
* 282 1554
+ 2537 2538
+ 2536 2539
= 2535 2540
= 2487 127
imp 2542 89
all 2543
imp 2544 89
= 2487 17
imp 2546 89
all 2547
imp 2548 89
= 2487 5
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2554 89
imp 2549 2555
imp 2556 89
imp 2557 89
imp 2545 2558
imp 2559 89
imp 2541 2560
imp 2529 2561
imp 2525 2562
imp 2506 2563
imp 2486 2564
all 2565
all 2566
all 2567
all 2568
all 2569
all 2570
all 2571
all 2572
all 2573
all 2574
v n14
= 247 2576
imp 2577 89
all 2578
imp 2579 89
v n15
= 59 2581
imp 2582 89
all 2583
imp 2584 89
= 1 2576
imp 1628 2586
imp 2585 2587
all 2588
imp 2589 89
imp 2580 2590
imp 2591 89
v n13
s 2593
* 2594 282
s 2595
= 319 2596
imp 2597 89
all 2598
imp 2599 89
* 1 2596
+ 2601 0
= 599 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2600 2607
imp 2608 89
* 2594 127
s 2610
= 319 2611
imp 2612 89
all 2613
imp 2614 89
* 1 2611
+ 2616 0
= 142 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2615 2622
imp 2623 89
* 2594 5
s 2625
= 247 2626
imp 2627 89
all 2628
imp 2629 89
* 1 2626
+ 2631 51
= 17 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2630 2637
imp 2638 89
v n17
= 649 2640
imp 2641 89
all 2642
imp 2643 89
* 648 2581
s 2645
= 752 2646
imp 2647 89
all 2648
imp 2649 89
v n16
* 1 2646
+ 2652 127
= 2651 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2650 2658
imp 2659 89
* 648 2593
s 2661
= 184 2662
imp 2663 89
all 2664
imp 2665 89
* 1 2662
+ 2667 17
= 2576 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2666 2673
imp 2674 89
* 648 1511
s 2676
= 7 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 5
= 1730 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
v n18
* 2691 1
= 2692 127
imp 2693 89
all 2694
imp 2695 89
= 2692 17
imp 2697 89
all 2698
imp 2699 89
= 2692 5
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
imp 2708 89
imp 2696 2709
imp 2710 89
imp 2690 2711
imp 2675 2712
imp 2660 2713
imp 2644 2714
all 2715
all 2716
all 2717
all 2718
s 1249
+ 2720 1
v n23
= 2721 2722
imp 2723 89
all 2724
imp 2725 89
s 810
+ 2727 1
s 2720
* 2729 2581
s 2730
= 2728 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 810
= 2651 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
s 777
+ 2745 1
* 2729 2593
s 2747
= 2746 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 777
= 2576 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
+ 1296 1
* 2729 1511
s 2763
= 2762 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 606
= 1730 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
+ 876 1
v n21
* 2720 2779
s 2780
= 2778 2781
imp 2782 89
all 2783
imp 2784 89
v n22
* 1 2781
+ 2787 599
= 2786 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2785 2793
imp 2794 89
+ 650 1
v n19
* 2720 2797
s 2798
= 2796 2799
imp 2800 89
all 2801
imp 2802 89
v n20
* 1 2799
+ 2805 282
= 2804 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2803 2811
imp 2812 89
* 2720 2640
s 2814
= 649 2815
imp 2816 89
all 2817
imp 2818 89
* 1 2815
+ 2820 142
= 2691 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2819 2826
imp 2827 89
* 2720 2581
s 2829
= 752 2830
imp 2831 89
all 2832
imp 2833 89
* 1 2830
+ 2835 127
= 2651 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2834 2841
imp 2842 89
* 2720 2593
s 2844
= 184 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 17
= 2576 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
* 2720 1511
s 2859
= 7 2860
imp 2861 89
all 2862
imp 2863 89
* 1 2860
+ 2865 5
= 1730 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2864 2871
imp 2872 89
imp 2541 89
imp 2529 2874
imp 2875 89
imp 2873 2876
imp 2858 2877
imp 2843 2878
imp 2828 2879
imp 2813 2880
imp 2795 2881
imp 2777 2882
imp 2761 2883
imp 2744 2884
imp 2726 2885
all 2886
all 2887
all 2888
all 2889
all 2890
all 2891
all 2892
all 2893
all 2894
all 2895
+ 127 142
= 2897 2640
* 648 1249
s 2899
= 752 2900
imp 2901 89
all 2902
imp 2903 89
* 1 2900
+ 2905 127
= 1511 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2904 2911
imp 2912 89
* 648 777
s 2914
= 184 2915
imp 2916 89
all 2917
imp 2918 89
* 1 2915
+ 2920 17
= 810 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2919 2926
imp 2927 89
* 648 599
s 2929
= 7 2930
imp 2931 89
all 2932
imp 2933 89
* 1 2930
+ 2935 5
= 606 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2934 2941
imp 2942 89
* 2797 1
= 2944 127
imp 2945 89
all 2946
imp 2947 89
= 2944 17
imp 2949 89
all 2950
imp 2951 89
= 2944 5
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2957 89
imp 2952 2958
imp 2959 89
imp 2960 89
imp 2948 2961
imp 2962 89
imp 2943 2963
imp 2928 2964
imp 2913 2965
imp 2898 2966
all 2967
all 2968
all 2969
all 2970
all 2971
imp 2896 2972
imp 2719 2973
imp 2639 2974
imp 2624 2975
imp 2609 2976
imp 2592 2977
all 2978
all 2979
all 2980
all 2981
all 2982
all 2983
all 2984
all 2985
all 2986
all 2987
all 2988
all 2989
all 2990
all 2991
= 247 2640
imp 2993 89
all 2994
imp 2995 89
= 59 2691
imp 2997 89
all 2998
imp 2999 89
= 1 2640
imp 1628 3001
imp 3000 3002
all 3003
imp 3004 89
imp 2996 3005
imp 3006 89
s 2651
* 3008 777
s 3009
= 319 3010
imp 3011 89
all 3012
imp 3013 89
* 1 3010
+ 3015 0
= 810 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3014 3021
imp 3022 89
* 3008 599
s 3024
= 319 3025
imp 3026 89
all 3027
imp 3028 89
* 1 3025
+ 3030 0
= 606 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3029 3036
imp 3037 89
* 3008 142
s 3039
= 247 3040
imp 3041 89
all 3042
imp 3043 89
* 1 3040
+ 3045 51
= 282 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
= 649 2804
imp 3054 89
all 3055
imp 3056 89
* 648 2691
s 3058
= 752 3059
imp 3060 89
all 3061
imp 3062 89
* 1 3059
+ 3064 127
= 2797 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 3063 3070
imp 3071 89
* 648 2651
s 3073
= 184 3074
imp 3075 89
all 3076
imp 3077 89
* 1 3074
+ 3079 17
= 2640 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 3078 3085
imp 3086 89
* 648 2576
s 3088
= 7 3089
imp 3090 89
all 3091
imp 3092 89
* 1 3089
+ 3094 5
= 2581 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3093 3100
imp 3101 89
* 2779 1
= 3103 127
imp 3104 89
all 3105
imp 3106 89
= 3103 17
imp 3108 89
all 3109
imp 3110 89
= 3103 5
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3116 89
imp 3111 3117
imp 3118 89
imp 3119 89
imp 3107 3120
imp 3121 89
imp 3102 3122
imp 3087 3123
imp 3072 3124
imp 3057 3125
all 3126
all 3127
all 3128
all 3129
v n26
= 2721 3131
imp 3132 89
all 3133
imp 3134 89
* 2729 2691
s 3136
= 2728 3137
imp 3138 89
all 3139
imp 3140 89
* 1 3137
+ 3142 810
= 2797 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3141 3148
imp 3149 89
* 2729 2651
s 3151
= 2746 3152
imp 3153 89
all 3154
imp 3155 89
* 1 3152
+ 3157 777
= 2640 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3156 3163
imp 3164 89
* 2729 2576
s 3166
= 2762 3167
imp 3168 89
all 3169
imp 3170 89
* 1 3167
+ 3172 606
= 2581 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 3171 3178
imp 3179 89
v n24
* 2720 3181
s 3182
= 2778 3183
imp 3184 89
all 3185
imp 3186 89
v n25
* 1 3183
+ 3189 599
= 3188 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3187 3195
imp 3196 89
* 2720 2786
s 3198
= 2796 3199
imp 3200 89
all 3201
imp 3202 89
* 1 3199
+ 3204 282
= 2722 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3203 3210
imp 3211 89
* 2720 2804
s 3213
= 649 3214
imp 3215 89
all 3216
imp 3217 89
* 1 3214
+ 3219 142
= 2779 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3218 3225
imp 3226 89
* 2720 2691
s 3228
= 752 3229
imp 3230 89
all 3231
imp 3232 89
* 1 3229
+ 3234 127
= 2797 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3233 3240
imp 3241 89
* 2720 2651
s 3243
= 184 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 17
= 2640 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
* 2720 2576
s 3258
= 7 3259
imp 3260 89
all 3261
imp 3262 89
* 1 3259
+ 3264 5
= 2581 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3263 3270
imp 3271 89
imp 3272 2876
imp 3257 3273
imp 3242 3274
imp 3227 3275
imp 3212 3276
imp 3197 3277
imp 3180 3278
imp 3165 3279
imp 3150 3280
imp 3135 3281
all 3282
all 3283
all 3284
all 3285
all 3286
all 3287
all 3288
all 3289
all 3290
all 3291
* 51 777
s 3293
= 752 3294
imp 3295 89
all 3296
imp 3297 89
* 1 3294
+ 3299 127
= 810 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 3298 3305
imp 3306 89
* 51 599
s 3308
= 184 3309
imp 3310 89
all 3311
imp 3312 89
* 1 3309
+ 3314 17
= 606 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3313 3320
imp 3321 89
* 51 142
s 3323
= 7 3324
imp 3325 89
all 3326
imp 3327 89
* 1 3324
+ 3329 5
= 282 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3328 3335
imp 3336 89
* 2640 1
= 3338 127
imp 3339 89
all 3340
imp 3341 89
= 3338 17
imp 3343 89
all 3344
imp 3345 89
= 3338 5
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3351 89
imp 3346 3352
imp 3353 89
imp 3354 89
imp 3342 3355
imp 3356 89
imp 3337 3357
imp 3322 3358
imp 3307 3359
imp 3292 3360
imp 3130 3361
imp 3053 3362
imp 3038 3363
imp 3023 3364
imp 3007 3365
all 3366
all 3367
all 3368
all 3369
all 3370
all 3371
all 3372
all 3373
all 3374
all 3375
all 3376
all 3377
all 3378
all 3379
all 3380
all 3381
all 3382
imp 803 89
imp 3383 3384
imp 3385 89
imp 3386 89
imp 2015 3387
imp 3388 89
hyp
mp 1852 3390 3390
mp 2015 3390 3390
mp 3383 3390 3390
mp 803 3393 3390
intro 3394
mp 3386 3392 3395
intro 3396
mp 3389 3391 3397
intro 3398
intro 3399
+ 0 2581
= 3401 2581
+ 0 2651
= 3403 2651
* 51 810
s 3405
= 649 3406
imp 3407 89
all 3408
imp 3409 89
* 1 3406
+ 3411 142
= 1249 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3410 3417
imp 3418 89
* 51 606
s 3420
= 752 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 127
= 777 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
* 51 282
s 3435
= 7 3436
imp 3437 89
all 3438
imp 3439 89
* 1 3436
+ 3441 5
= 599 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3440 3447
imp 3448 89
= 2692 142
imp 3450 89
all 3451
imp 3452 89
imp 2696 2706
imp 3454 89
imp 3455 89
imp 3453 3456
imp 3457 89
imp 3449 3458
imp 3434 3459
imp 3419 3460
imp 3404 3461
+ 0 2640
= 3463 2640
* 51 1249
s 3465
= 2796 3466
imp 3467 89
all 3468
imp 3469 89
* 1 3466
+ 3471 282
= 1511 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
= 184 3294
imp 3480 89
all 3481
imp 3482 89
+ 3299 17
= 810 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3483 3489
imp 3490 89
= 7 3309
imp 3492 89
all 3493
imp 3494 89
+ 3314 5
= 606 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3495 3501
imp 3502 89
= 2944 282
imp 3504 89
all 3505
imp 3506 89
imp 3507 2961
imp 3508 89
imp 3503 3509
imp 3491 3510
imp 3479 3511
imp 3464 3512
all 3513
+ 0 2691
= 3515 2691
* 51 1511
s 3517
= 752 3518
imp 3519 89
all 3520
imp 3521 89
* 1 3518
+ 3523 127
= 1730 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 3522 3529
imp 3530 89
= 184 3406
imp 3532 89
all 3533
imp 3534 89
+ 3411 17
= 1249 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3535 3541
imp 3542 89
= 7 3421
imp 3544 89
all 3545
imp 3546 89
+ 3426 5
= 777 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3547 3553
imp 3554 89
* 2804 1
= 3556 127
imp 3557 89
all 3558
imp 3559 89
= 3556 17
imp 3561 89
all 3562
imp 3563 89
= 3556 5
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3569 89
imp 3564 3570
imp 3571 89
imp 3572 89
imp 3560 3573
imp 3574 89
imp 3555 3575
imp 3543 3576
imp 3531 3577
imp 3516 3578
all 3579
all 3580
+ 127 2797
= 3582 2797
* 648 1730
s 3584
= 752 3585
imp 3586 89
all 3587
imp 3588 89
* 1 3585
+ 3590 127
= 2593 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3589 3596
imp 3597 89
= 184 2900
imp 3599 89
all 3600
imp 3601 89
+ 2905 17
= 1511 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3602 3608
imp 3609 89
= 7 2915
imp 3611 89
all 3612
imp 3613 89
+ 2920 5
= 810 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3614 3620
imp 3621 89
imp 3622 3122
imp 3610 3623
imp 3598 3624
imp 3583 3625
all 3626
all 3627
all 3628
= 2897 2804
= 752 2662
imp 3631 89
all 3632
imp 3633 89
+ 2667 127
= 2576 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3634 3640
imp 3641 89
= 184 2677
imp 3643 89
all 3644
imp 3645 89
+ 2682 17
= 1730 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3646 3652
imp 3653 89
* 648 810
s 3655
= 7 3656
imp 3657 89
all 3658
imp 3659 89
* 1 3656
+ 3661 5
= 1249 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3660 3667
imp 3668 89
* 2786 1
= 3670 127
imp 3671 89
all 3672
imp 3673 89
= 3670 17
imp 3675 89
all 3676
imp 3677 89
= 3670 5
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3683 89
imp 3678 3684
imp 3685 89
imp 3686 89
imp 3674 3687
imp 3688 89
imp 3669 3689
imp 3654 3690
imp 3642 3691
imp 3630 3692
all 3693
all 3694
all 3695
all 3696
= 247 2691
imp 3698 89
all 3699
imp 3700 89
= 59 2797
imp 3702 89
all 3703
imp 3704 89
= 1 2691
imp 1628 3706
imp 3705 3707
all 3708
imp 3709 89
imp 3701 3710
imp 3711 89
s 2640
* 3713 810
s 3714
= 319 3715
imp 3716 89
all 3717
imp 3718 89
* 1 3715
+ 3720 0
= 1249 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
* 3713 606
s 3729
= 319 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 0
= 777 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
* 3713 5
s 3744
= 247 3745
imp 3746 89
all 3747
imp 3748 89
* 1 3745
+ 3750 51
= 599 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3749 3756
imp 3757 89
= 649 2779
imp 3759 89
all 3760
imp 3761 89
* 648 2797
s 3763
= 752 3764
imp 3765 89
all 3766
imp 3767 89
* 1 3764
+ 3769 127
= 2804 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3768 3775
imp 3776 89
* 648 2640
s 3778
= 184 3779
imp 3780 89
all 3781
imp 3782 89
* 1 3779
+ 3784 17
= 2691 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3783 3790
imp 3791 89
= 7 2646
imp 3793 89
all 3794
imp 3795 89
+ 2652 5
= 2651 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 3796 3802
imp 3803 89
imp 3804 3689
imp 3792 3805
imp 3777 3806
imp 3762 3807
all 3808
all 3809
all 3810
all 3811
v n27
= 2721 3813
imp 3814 89
all 3815
imp 3816 89
* 2729 2797
s 3818
= 2728 3819
imp 3820 89
all 3821
imp 3822 89
* 1 3819
+ 3824 810
= 2804 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3823 3830
imp 3831 89
* 2729 2640
s 3833
= 2746 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 777
= 2691 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
= 2651 2770
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 2768 3852
imp 3853 89
* 2720 3188
s 3855
= 2778 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 599
= 3131 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
* 2720 2722
s 3870
= 2796 3871
imp 3872 89
all 3873
imp 3874 89
* 1 3871
+ 3876 282
= 3181 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3875 3882
imp 3883 89
= 649 2781
imp 3885 89
all 3886
imp 3887 89
+ 2787 142
= 2786 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3888 3894
imp 3895 89
= 752 2799
imp 3897 89
all 3898
imp 3899 89
+ 2805 127
= 2804 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3900 3906
imp 3907 89
= 184 2815
imp 3909 89
all 3910
imp 3911 89
+ 2820 17
= 2691 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3912 3918
imp 3919 89
= 2651 2866
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 2864 3925
imp 3926 89
imp 3927 2876
imp 3920 3928
imp 3908 3929
imp 3896 3930
imp 3884 3931
imp 3869 3932
imp 3854 3933
imp 3847 3934
imp 3832 3935
imp 3817 3936
all 3937
all 3938
all 3939
all 3940
all 3941
all 3942
all 3943
all 3944
all 3945
all 3946
= 2897 2779
= 752 3089
imp 3949 89
all 3950
imp 3951 89
+ 3094 127
= 2581 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3952 3958
imp 3959 89
= 184 3585
imp 3961 89
all 3962
imp 3963 89
+ 3590 17
= 2593 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
imp 3964 3970
imp 3971 89
= 1511 2936
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 2934 3977
imp 3978 89
* 2722 1
= 3980 127
imp 3981 89
all 3982
imp 3983 89
= 3980 17
imp 3985 89
all 3986
imp 3987 89
= 3980 5
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3993 89
imp 3988 3994
imp 3995 89
imp 3996 89
imp 3984 3997
imp 3998 89
imp 3979 3999
imp 3972 4000
imp 3960 4001
imp 3948 4002
all 4003
all 4004
all 4005
all 4006
all 4007
imp 3947 4008
imp 3812 4009
imp 3758 4010
imp 3743 4011
imp 3728 4012
imp 3712 4013
= 247 2797
imp 4015 89
all 4016
imp 4017 89
= 59 2804
imp 4019 89
all 4020
imp 4021 89
= 1 2797
imp 1628 4023
imp 4022 4024
all 4025
imp 4026 89
imp 4018 4027
imp 4028 89
s 2691
* 4030 1249
s 4031
= 319 4032
imp 4033 89
all 4034
imp 4035 89
* 1 4032
+ 4037 0
= 1511 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4036 4043
imp 4044 89
* 4030 777
s 4046
= 319 4047
imp 4048 89
all 4049
imp 4050 89
* 1 4047
+ 4052 0
= 810 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4051 4058
imp 4059 89
* 4030 5
s 4061
= 247 4062
imp 4063 89
all 4064
imp 4065 89
* 1 4062
+ 4067 51
= 17 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4066 4073
imp 4074 89
= 649 2786
imp 4076 89
all 4077
imp 4078 89
* 648 2804
s 4080
= 752 4081
imp 4082 89
all 4083
imp 4084 89
* 1 4081
+ 4086 127
= 2779 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 4085 4092
imp 4093 89
= 184 3059
imp 4095 89
all 4096
imp 4097 89
+ 3064 17
= 2797 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4098 4104
imp 4105 89
= 7 3074
imp 4107 89
all 4108
imp 4109 89
+ 3079 5
= 2640 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4110 4116
imp 4117 89
imp 4118 3999
imp 4106 4119
imp 4094 4120
imp 4079 4121
all 4122
all 4123
all 4124
all 4125
v n28
= 2721 4127
imp 4128 89
all 4129
imp 4130 89
* 2729 2804
s 4132
= 2728 4133
imp 4134 89
all 4135
imp 4136 89
* 1 4133
+ 4138 810
= 2779 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4137 4144
imp 4145 89
= 2746 3137
imp 4147 89
all 4148
imp 4149 89
+ 3142 777
= 2797 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4150 4156
imp 4157 89
* 2720 3131
s 4159
= 2778 4160
imp 4161 89
all 4162
imp 4163 89
* 1 4160
+ 4165 599
= 3813 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4164 4171
imp 4172 89
= 2796 3183
imp 4174 89
all 4175
imp 4176 89
+ 3189 282
= 3188 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4177 4183
imp 4184 89
= 649 3199
imp 4186 89
all 4187
imp 4188 89
+ 3204 142
= 2722 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4189 4195
imp 4196 89
= 752 3214
imp 4198 89
all 4199
imp 4200 89
+ 3219 127
= 2779 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 4201 4207
imp 4208 89
= 184 3229
imp 4210 89
all 4211
imp 4212 89
+ 3234 17
= 2797 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4213 4219
imp 4220 89
imp 4221 2877
imp 4209 4222
imp 4197 4223
imp 4185 4224
imp 4173 4225
imp 2777 4226
imp 4158 4227
imp 4146 4228
imp 4131 4229
all 4230
all 4231
all 4232
all 4233
all 4234
all 4235
all 4236
all 4237
all 4238
all 4239
= 2897 2786
* 3181 1
= 4242 127
imp 4243 89
all 4244
imp 4245 89
= 4242 17
imp 4247 89
all 4248
imp 4249 89
= 4242 5
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4255 89
imp 4250 4256
imp 4257 89
imp 4258 89
imp 4246 4259
imp 4260 89
imp 2943 4261
imp 2675 4262
imp 2660 4263
imp 4241 4264
all 4265
all 4266
all 4267
all 4268
all 4269
imp 4240 4270
imp 4126 4271
imp 4075 4272
imp 4060 4273
imp 4045 4274
imp 4029 4275
all 4276
= 247 2804
imp 4278 89
all 4279
imp 4280 89
= 59 2779
imp 4282 89
all 4283
imp 4284 89
= 1 2804
imp 1628 4286
imp 4285 4287
all 4288
imp 4289 89
imp 4281 4290
imp 4291 89
s 2797
* 4293 1511
s 4294
= 319 4295
imp 4296 89
all 4297
imp 4298 89
* 1 4295
+ 4300 0
= 1730 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4299 4306
imp 4307 89
* 4293 127
s 4309
= 319 4310
imp 4311 89
all 4312
imp 4313 89
* 1 4310
+ 4315 0
= 1249 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4314 4321
imp 4322 89
* 4293 5
s 4324
= 247 4325
imp 4326 89
all 4327
imp 4328 89
* 1 4325
+ 4330 51
= 17 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4329 4336
imp 4337 89
= 649 2722
imp 4339 89
all 4340
imp 4341 89
* 648 2779
s 4343
= 752 4344
imp 4345 89
all 4346
imp 4347 89
* 1 4344
+ 4349 127
= 2786 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4348 4355
imp 4356 89
= 184 3764
imp 4358 89
all 4359
imp 4360 89
+ 3769 17
= 2804 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4361 4367
imp 4368 89
= 7 3779
imp 4370 89
all 4371
imp 4372 89
+ 3784 5
= 2691 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4373 4379
imp 4380 89
imp 4381 4261
imp 4369 4382
imp 4357 4383
imp 4342 4384
all 4385
all 4386
all 4387
all 4388
v n29
= 2721 4390
imp 4391 89
all 4392
imp 4393 89
* 2729 2779
s 4395
= 2728 4396
imp 4397 89
all 4398
imp 4399 89
* 1 4396
+ 4401 810
= 2786 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4400 4407
imp 4408 89
= 2804 2754
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 2752 4414
imp 4415 89
* 2720 3813
s 4417
= 2778 4418
imp 4419 89
all 4420
imp 4421 89
* 1 4418
+ 4423 599
= 4127 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4422 4429
imp 4430 89
= 2796 3856
imp 4432 89
all 4433
imp 4434 89
+ 3861 282
= 3131 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4435 4441
imp 4442 89
= 649 3871
imp 4444 89
all 4445
imp 4446 89
+ 3876 142
= 3181 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 4447 4453
imp 4454 89
= 752 2781
imp 4456 89
all 4457
imp 4458 89
+ 2787 127
= 2786 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4459 4465
imp 4466 89
= 2804 2851
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 2849 4472
imp 4473 89
imp 4474 2877
imp 4467 4475
imp 4455 4476
imp 4443 4477
imp 4431 4478
imp 2777 4479
imp 4416 4480
imp 4409 4481
imp 4394 4482
all 4483
all 4484
all 4485
all 4486
all 4487
all 4488
all 4489
all 4490
all 4491
all 4492
= 2897 2722
= 752 3074
imp 4495 89
all 4496
imp 4497 89
+ 3079 127
= 2640 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4498 4504
imp 4505 89
= 2581 2921
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 2919 4511
imp 4512 89
* 3188 1
= 4514 127
imp 4515 89
all 4516
imp 4517 89
= 4514 17
imp 4519 89
all 4520
imp 4521 89
= 4514 5
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4527 89
imp 4522 4528
imp 4529 89
imp 4530 89
imp 4518 4531
imp 4532 89
imp 2943 4533
imp 4513 4534
imp 4506 4535
imp 4494 4536
all 4537
all 4538
all 4539
all 4540
all 4541
imp 4493 4542
imp 4389 4543
imp 4338 4544
imp 4323 4545
imp 4308 4546
imp 4292 4547
all 4548
all 4549
= 247 2779
imp 4551 89
all 4552
imp 4553 89
= 59 2786
imp 4555 89
all 4556
imp 4557 89
= 1 2779
imp 1628 4559
imp 4558 4560
all 4561
imp 4562 89
imp 4554 4563
imp 4564 89
s 2804
* 4566 1730
s 4567
= 319 4568
imp 4569 89
all 4570
imp 4571 89
* 1 4568
+ 4573 0
= 2593 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4572 4579
imp 4580 89
* 4566 127
s 4582
= 319 4583
imp 4584 89
all 4585
imp 4586 89
* 1 4583
+ 4588 0
= 142 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4587 4594
imp 4595 89
* 4566 5
s 4597
= 247 4598
imp 4599 89
all 4600
imp 4601 89
* 1 4598
+ 4603 51
= 17 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4602 4609
imp 4610 89
= 649 3181
imp 4612 89
all 4613
imp 4614 89
* 648 2786
s 4616
= 752 4617
imp 4618 89
all 4619
imp 4620 89
* 1 4617
+ 4622 127
= 2722 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4621 4628
imp 4629 89
= 184 4081
imp 4631 89
all 4632
imp 4633 89
+ 4086 17
= 2779 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4634 4640
imp 4641 89
= 7 3059
imp 4643 89
all 4644
imp 4645 89
+ 3064 5
= 2797 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4646 4652
imp 4653 89
imp 4654 4533
imp 4642 4655
imp 4630 4656
imp 4615 4657
all 4658
all 4659
all 4660
all 4661
v n30
= 2721 4663
imp 4664 89
all 4665
imp 4666 89
* 2729 2786
s 4668
= 2728 4669
imp 4670 89
all 4671
imp 4672 89
* 1 4669
+ 4674 810
= 2722 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4673 4680
imp 4681 89
* 2720 4127
s 4683
= 2778 4684
imp 4685 89
all 4686
imp 4687 89
* 1 4684
+ 4689 599
= 4390 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4688 4695
imp 4696 89
= 2796 4160
imp 4698 89
all 4699
imp 4700 89
+ 4165 282
= 3813 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 4701 4707
imp 4708 89
= 649 3183
imp 4710 89
all 4711
imp 4712 89
+ 3189 142
= 3188 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4713 4719
imp 4720 89
= 752 3199
imp 4722 89
all 4723
imp 4724 89
+ 3204 127
= 2722 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
imp 4733 2878
imp 4721 4734
imp 4709 4735
imp 4697 4736
imp 2777 4737
imp 2761 4738
imp 4682 4739
imp 4667 4740
all 4741
all 4742
all 4743
all 4744
all 4745
all 4746
all 4747
all 4748
all 4749
all 4750
= 2897 3181
= 752 3779
imp 4753 89
all 4754
imp 4755 89
+ 3784 127
= 2691 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4756 4762
imp 4763 89
* 3131 1
= 4765 127
imp 4766 89
all 4767
imp 4768 89
= 4765 17
imp 4770 89
all 4771
imp 4772 89
= 4765 5
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4778 89
imp 4773 4779
imp 4780 89
imp 4781 89
imp 4769 4782
imp 4783 89
imp 2943 4784
imp 2928 4785
imp 4764 4786
imp 4752 4787
all 4788
all 4789
all 4790
all 4791
all 4792
imp 4751 4793
imp 4662 4794
imp 4611 4795
imp 4596 4796
imp 4581 4797
imp 4565 4798
all 4799
all 4800
all 4801
= 247 2786
imp 4803 89
all 4804
imp 4805 89
= 59 2722
imp 4807 89
all 4808
imp 4809 89
= 1 2786
imp 1628 4811
imp 4810 4812
all 4813
imp 4814 89
imp 4806 4815
imp 4816 89
s 2779
* 4818 282
s 4819
= 319 4820
imp 4821 89
all 4822
imp 4823 89
* 1 4820
+ 4825 0
= 2576 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4824 4831
imp 4832 89
* 4818 127
s 4834
= 319 4835
imp 4836 89
all 4837
imp 4838 89
* 1 4835
+ 4840 0
= 142 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4839 4846
imp 4847 89
* 4818 5
s 4849
= 247 4850
imp 4851 89
all 4852
imp 4853 89
* 1 4850
+ 4855 51
= 17 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4854 4861
imp 4862 89
= 649 3188
imp 4864 89
all 4865
imp 4866 89
* 648 2722
s 4868
= 752 4869
imp 4870 89
all 4871
imp 4872 89
* 1 4869
+ 4874 127
= 3181 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4873 4880
imp 4881 89
= 184 4344
imp 4883 89
all 4884
imp 4885 89
+ 4349 17
= 2786 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4886 4892
imp 4893 89
= 7 3764
imp 4895 89
all 4896
imp 4897 89
+ 3769 5
= 2804 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 4898 4904
imp 4905 89
imp 4906 4784
imp 4894 4907
imp 4882 4908
imp 4867 4909
all 4910
all 4911
all 4912
all 4913
v n31
= 2721 4915
imp 4916 89
all 4917
imp 4918 89
= 3181 2737
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
imp 2735 4924
imp 4925 89
* 2720 4390
s 4927
= 2778 4928
imp 4929 89
all 4930
imp 4931 89
* 1 4928
+ 4933 599
= 4663 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4932 4939
imp 4940 89
= 2796 4418
imp 4942 89
all 4943
imp 4944 89
+ 4423 282
= 4127 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4945 4951
imp 4952 89
= 649 3856
imp 4954 89
all 4955
imp 4956 89
+ 3861 142
= 3131 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 4957 4963
imp 4964 89
= 3181 2836
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 2834 4970
imp 4971 89
imp 4972 2878
imp 4965 4973
imp 4953 4974
imp 4941 4975
imp 2777 4976
imp 2761 4977
imp 4926 4978
imp 4919 4979
all 4980
all 4981
all 4982
all 4983
all 4984
all 4985
all 4986
all 4987
all 4988
all 4989
= 2897 3188
= 2797 2906
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 2904 4996
imp 4997 89
* 3813 1
= 4999 127
imp 5000 89
all 5001
imp 5002 89
= 4999 17
imp 5004 89
all 5005
imp 5006 89
= 4999 5
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5012 89
imp 5007 5013
imp 5014 89
imp 5015 89
imp 5003 5016
imp 5017 89
imp 2943 5018
imp 2928 5019
imp 4998 5020
imp 4991 5021
all 5022
all 5023
all 5024
all 5025
all 5026
imp 4990 5027
imp 4914 5028
imp 4863 5029
imp 4848 5030
imp 4833 5031
imp 4817 5032
all 5033
all 5034
all 5035
all 5036
= 247 2722
imp 5038 89
all 5039
imp 5040 89
= 59 3181
imp 5042 89
all 5043
imp 5044 89
= 1 2722
imp 1628 5046
imp 5045 5047
all 5048
imp 5049 89
imp 5041 5050
imp 5051 89
s 2786
* 5053 282
s 5054
= 319 5055
imp 5056 89
all 5057
imp 5058 89
* 1 5055
+ 5060 0
= 599 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5059 5066
imp 5067 89
* 5053 127
s 5069
= 319 5070
imp 5071 89
all 5072
imp 5073 89
* 1 5070
+ 5075 0
= 142 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5074 5081
imp 5082 89
* 5053 5
s 5084
= 247 5085
imp 5086 89
all 5087
imp 5088 89
* 1 5085
+ 5090 51
= 17 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5089 5096
imp 5097 89
= 649 3131
imp 5099 89
all 5100
imp 5101 89
* 648 3181
s 5103
= 752 5104
imp 5105 89
all 5106
imp 5107 89
* 1 5104
+ 5109 127
= 3188 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5108 5115
imp 5116 89
= 184 4617
imp 5118 89
all 5119
imp 5120 89
+ 4622 17
= 2722 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5121 5127
imp 5128 89
= 7 4081
imp 5130 89
all 5131
imp 5132 89
+ 4086 5
= 2779 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 5141 5018
imp 5129 5142
imp 5117 5143
imp 5102 5144
all 5145
all 5146
all 5147
all 5148
v n32
= 2721 5150
imp 5151 89
all 5152
imp 5153 89
* 2720 4663
s 5155
= 2778 5156
imp 5157 89
all 5158
imp 5159 89
* 1 5156
+ 5161 599
= 4915 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5160 5167
imp 5168 89
= 2796 4684
imp 5170 89
all 5171
imp 5172 89
+ 4689 282
= 4390 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5173 5179
imp 5180 89
= 649 4160
imp 5182 89
all 5183
imp 5184 89
+ 4165 142
= 3813 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5185 5191
imp 5192 89
imp 5193 2879
imp 5181 5194
imp 5169 5195
imp 2777 5196
imp 2761 5197
imp 2744 5198
imp 5154 5199
all 5200
all 5201
all 5202
all 5203
all 5204
all 5205
all 5206
all 5207
all 5208
all 5209
= 2897 3131
* 4127 1
= 5212 127
imp 5213 89
all 5214
imp 5215 89
= 5212 17
imp 5217 89
all 5218
imp 5219 89
= 5212 5
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5225 89
imp 5220 5226
imp 5227 89
imp 5228 89
imp 5216 5229
imp 5230 89
imp 2943 5231
imp 2928 5232
imp 2913 5233
imp 5211 5234
all 5235
all 5236
all 5237
all 5238
all 5239
imp 5210 5240
imp 5149 5241
imp 5098 5242
imp 5083 5243
imp 5068 5244
imp 5052 5245
all 5246
all 5247
all 5248
all 5249
all 5250
= 247 3181
imp 5252 89
all 5253
imp 5254 89
= 59 3188
imp 5256 89
all 5257
imp 5258 89
= 1 3181
imp 1628 5260
imp 5259 5261
all 5262
imp 5263 89
imp 5255 5264
imp 5265 89
s 2722
* 5267 282
s 5268
= 319 5269
imp 5270 89
all 5271
imp 5272 89
* 1 5269
+ 5274 0
= 599 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5273 5280
imp 5281 89
* 5267 127
s 5283
= 319 5284
imp 5285 89
all 5286
imp 5287 89
* 1 5284
+ 5289 0
= 142 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5288 5295
imp 5296 89
* 5267 5
s 5298
= 247 5299
imp 5300 89
all 5301
imp 5302 89
* 1 5299
+ 5304 51
= 17 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5303 5310
imp 5311 89
= 649 3813
imp 5313 89
all 5314
imp 5315 89
* 648 3188
s 5317
= 752 5318
imp 5319 89
all 5320
imp 5321 89
* 1 5318
+ 5323 127
= 3131 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5322 5329
imp 5330 89
= 184 4869
imp 5332 89
all 5333
imp 5334 89
+ 4874 17
= 3181 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5335 5341
imp 5342 89
= 2786 2683
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 2681 5348
imp 5349 89
imp 5350 5231
imp 5343 5351
imp 5331 5352
imp 5316 5353
all 5354
all 5355
all 5356
all 5357
v n33
= 2721 5359
imp 5360 89
all 5361
imp 5362 89
* 2720 4915
s 5364
= 2778 5365
imp 5366 89
all 5367
imp 5368 89
* 1 5365
+ 5370 599
= 5150 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5369 5376
imp 5377 89
= 2796 4928
imp 5379 89
all 5380
imp 5381 89
+ 4933 282
= 4663 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5382 5388
imp 5389 89
= 4127 2821
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 2819 5395
imp 5396 89
imp 5397 2879
imp 5390 5398
imp 5378 5399
imp 2777 5400
imp 2761 5401
imp 2744 5402
imp 5363 5403
all 5404
all 5405
all 5406
all 5407
all 5408
all 5409
all 5410
all 5411
all 5412
all 5413
= 2897 3813
* 4390 1
= 5416 127
imp 5417 89
all 5418
imp 5419 89
= 5416 17
imp 5421 89
all 5422
imp 5423 89
= 5416 5
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5429 89
imp 5424 5430
imp 5431 89
imp 5432 89
imp 5420 5433
imp 5434 89
imp 2943 5435
imp 2928 5436
imp 2913 5437
imp 5415 5438
all 5439
all 5440
all 5441
all 5442
all 5443
imp 5414 5444
imp 5358 5445
imp 5312 5446
imp 5297 5447
imp 5282 5448
imp 5266 5449
all 5450
all 5451
all 5452
all 5453
all 5454
all 5455
= 247 3188
imp 5457 89
all 5458
imp 5459 89
= 59 3131
imp 5461 89
all 5462
imp 5463 89
= 1 3188
imp 1628 5465
imp 5464 5466
all 5467
imp 5468 89
imp 5460 5469
imp 5470 89
s 3181
* 5472 282
s 5473
= 319 5474
imp 5475 89
all 5476
imp 5477 89
* 1 5474
+ 5479 0
= 599 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 5478 5485
imp 5486 89
* 5472 127
s 5488
= 319 5489
imp 5490 89
all 5491
imp 5492 89
* 1 5489
+ 5494 0
= 142 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5493 5500
imp 5501 89
* 5472 5
s 5503
= 247 5504
imp 5505 89
all 5506
imp 5507 89
* 1 5504
+ 5509 51
= 17 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5508 5515
imp 5516 89
= 649 4127
imp 5518 89
all 5519
imp 5520 89
* 648 3131
s 5522
= 752 5523
imp 5524 89
all 5525
imp 5526 89
* 1 5523
+ 5528 127
= 3813 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5527 5534
imp 5535 89
= 184 5104
imp 5537 89
all 5538
imp 5539 89
+ 5109 17
= 3188 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5540 5546
imp 5547 89
imp 2690 5435
imp 5548 5549
imp 5536 5550
imp 5521 5551
all 5552
all 5553
all 5554
all 5555
v n34
= 2721 5557
imp 5558 89
all 5559
imp 5560 89
* 2720 5150
s 5562
= 2778 5563
imp 5564 89
all 5565
imp 5566 89
* 1 5563
+ 5568 599
= 5359 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5567 5574
imp 5575 89
= 2796 5156
imp 5577 89
all 5578
imp 5579 89
+ 5161 282
= 4915 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5580 5586
imp 5587 89
imp 5588 2880
imp 5576 5589
imp 2777 5590
imp 2761 5591
imp 2744 5592
imp 5561 5593
all 5594
all 5595
all 5596
all 5597
all 5598
all 5599
all 5600
all 5601
all 5602
all 5603
= 2897 4127
* 4663 1
= 5606 127
imp 5607 89
all 5608
imp 5609 89
= 5606 17
imp 5611 89
all 5612
imp 5613 89
= 5606 5
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5619 89
imp 5614 5620
imp 5621 89
imp 5622 89
imp 5610 5623
imp 5624 89
imp 2943 5625
imp 2928 5626
imp 2913 5627
imp 5605 5628
all 5629
all 5630
all 5631
all 5632
all 5633
imp 5604 5634
imp 5556 5635
imp 5517 5636
imp 5502 5637
imp 5487 5638
imp 5471 5639
all 5640
all 5641
all 5642
all 5643
all 5644
all 5645
all 5646
= 247 3131
imp 5648 89
all 5649
imp 5650 89
= 59 3813
imp 5652 89
all 5653
imp 5654 89
= 1 3131
imp 1628 5656
imp 5655 5657
all 5658
imp 5659 89
imp 5651 5660
imp 5661 89
s 3188
* 5663 282
s 5664
= 319 5665
imp 5666 89
all 5667
imp 5668 89
* 1 5665
+ 5670 0
= 599 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5669 5676
imp 5677 89
* 5663 127
s 5679
= 319 5680
imp 5681 89
all 5682
imp 5683 89
* 1 5680
+ 5685 0
= 142 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5684 5691
imp 5692 89
* 5663 5
s 5694
= 247 5695
imp 5696 89
all 5697
imp 5698 89
* 1 5695
+ 5700 51
= 17 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
imp 5699 5706
imp 5707 89
= 649 4390
imp 5709 89
all 5710
imp 5711 89
* 648 3813
s 5713
= 752 5714
imp 5715 89
all 5716
imp 5717 89
* 1 5714
+ 5719 127
= 4127 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5718 5725
imp 5726 89
= 3131 2668
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 2666 5732
imp 5733 89
imp 2690 5625
imp 5734 5735
imp 5727 5736
imp 5712 5737
all 5738
all 5739
all 5740
all 5741
v n35
= 2721 5743
imp 5744 89
all 5745
imp 5746 89
* 2720 5359
s 5748
= 2778 5749
imp 5750 89
all 5751
imp 5752 89
* 1 5749
+ 5754 599
= 5557 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5753 5760
imp 5761 89
= 5150 2806
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 2803 5767
imp 5768 89
imp 5769 2880
imp 5762 5770
imp 2777 5771
imp 2761 5772
imp 2744 5773
imp 5747 5774
all 5775
all 5776
all 5777
all 5778
all 5779
all 5780
all 5781
all 5782
all 5783
all 5784
= 2897 4390
* 4915 1
= 5787 127
imp 5788 89
all 5789
imp 5790 89
= 5787 17
imp 5792 89
all 5793
imp 5794 89
= 5787 5
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5800 89
imp 5795 5801
imp 5802 89
imp 5803 89
imp 5791 5804
imp 5805 89
imp 2943 5806
imp 2928 5807
imp 2913 5808
imp 5786 5809
all 5810
all 5811
all 5812
all 5813
all 5814
imp 5785 5815
imp 5742 5816
imp 5708 5817
imp 5693 5818
imp 5678 5819
imp 5662 5820
all 5821
all 5822
all 5823
all 5824
all 5825
all 5826
all 5827
all 5828
= 247 3813
imp 5830 89
all 5831
imp 5832 89
= 59 4127
imp 5834 89
all 5835
imp 5836 89
= 1 3813
imp 1628 5838
imp 5837 5839
all 5840
imp 5841 89
imp 5833 5842
imp 5843 89
s 3131
* 5845 282
s 5846
= 319 5847
imp 5848 89
all 5849
imp 5850 89
* 1 5847
+ 5852 0
= 599 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 5851 5858
imp 5859 89
* 5845 127
s 5861
= 319 5862
imp 5863 89
all 5864
imp 5865 89
* 1 5862
+ 5867 0
= 142 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5866 5873
imp 5874 89
* 5845 5
s 5876
= 247 5877
imp 5878 89
all 5879
imp 5880 89
* 1 5877
+ 5882 51
= 17 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
= 649 4663
imp 5891 89
all 5892
imp 5893 89
* 648 4127
s 5895
= 752 5896
imp 5897 89
all 5898
imp 5899 89
* 1 5896
+ 5901 127
= 4390 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 5900 5907
imp 5908 89
imp 2690 5806
imp 2675 5910
imp 5909 5911
imp 5894 5912
all 5913
all 5914
all 5915
all 5916
v n36
= 2721 5918
imp 5919 89
all 5920
imp 5921 89
* 2720 5557
s 5923
= 2778 5924
imp 5925 89
all 5926
imp 5927 89
* 1 5924
+ 5929 599
= 5743 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5928 5935
imp 5936 89
imp 5937 2881
imp 2777 5938
imp 2761 5939
imp 2744 5940
imp 5922 5941
all 5942
all 5943
all 5944
all 5945
all 5946
all 5947
all 5948
all 5949
all 5950
all 5951
= 2897 4663
* 5150 1
= 5954 127
imp 5955 89
all 5956
imp 5957 89
= 5954 17
imp 5959 89
all 5960
imp 5961 89
= 5954 5
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5967 89
imp 5962 5968
imp 5969 89
imp 5970 89
imp 5958 5971
imp 5972 89
imp 2943 5973
imp 2928 5974
imp 2913 5975
imp 5953 5976
all 5977
all 5978
all 5979
all 5980
all 5981
imp 5952 5982
imp 5917 5983
imp 5890 5984
imp 5875 5985
imp 5860 5986
imp 5844 5987
all 5988
all 5989
all 5990
all 5991
all 5992
all 5993
all 5994
all 5995
all 5996
= 247 4127
imp 5998 89
all 5999
imp 6000 89
= 59 4390
imp 6002 89
all 6003
imp 6004 89
= 1 4127
imp 1628 6006
imp 6005 6007
all 6008
imp 6009 89
imp 6001 6010
imp 6011 89
s 3813
* 6013 282
s 6014
= 319 6015
imp 6016 89
all 6017
imp 6018 89
* 1 6015
+ 6020 0
= 599 6021
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 6019 6026
imp 6027 89
* 6013 127
s 6029
= 319 6030
imp 6031 89
all 6032
imp 6033 89
* 1 6030
+ 6035 0
= 142 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6034 6041
imp 6042 89
* 6013 5
s 6044
= 247 6045
imp 6046 89
all 6047
imp 6048 89
* 1 6045
+ 6050 51
= 17 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6049 6056
imp 6057 89
= 649 4915
imp 6059 89
all 6060
imp 6061 89
= 4663 2653
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 2650 6067
imp 6068 89
imp 2690 5973
imp 2675 6070
imp 6069 6071
imp 6062 6072
all 6073
all 6074
all 6075
all 6076
v n37
= 2721 6078
imp 6079 89
all 6080
imp 6081 89
= 5918 2788
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 2785 6087
imp 6088 89
imp 6089 2881
imp 2777 6090
imp 2761 6091
imp 2744 6092
imp 6082 6093
all 6094
all 6095
all 6096
all 6097
all 6098
all 6099
all 6100
all 6101
all 6102
all 6103
= 2897 4915
* 5359 1
= 6106 127
imp 6107 89
all 6108
imp 6109 89
= 6106 17
imp 6111 89
all 6112
imp 6113 89
= 6106 5
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6119 89
imp 6114 6120
imp 6121 89
imp 6122 89
imp 6110 6123
imp 6124 89
imp 2943 6125
imp 2928 6126
imp 2913 6127
imp 6105 6128
all 6129
all 6130
all 6131
all 6132
all 6133
imp 6104 6134
imp 6077 6135
imp 6058 6136
imp 6043 6137
imp 6028 6138
imp 6012 6139
all 6140
all 6141
all 6142
all 6143
all 6144
all 6145
all 6146
all 6147
all 6148
all 6149
= 247 4390
imp 6151 89
all 6152
imp 6153 89
= 59 4663
imp 6155 89
all 6156
imp 6157 89
= 1 4390
imp 1628 6159
imp 6158 6160
all 6161
imp 6162 89
imp 6154 6163
imp 6164 89
s 4127
* 6166 282
s 6167
= 319 6168
imp 6169 89
all 6170
imp 6171 89
* 1 6168
+ 6173 0
= 599 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 6172 6179
imp 6180 89
* 6166 127
s 6182
= 319 6183
imp 6184 89
all 6185
imp 6186 89
* 1 6183
+ 6188 0
= 142 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6187 6194
imp 6195 89
* 6166 5
s 6197
= 247 6198
imp 6199 89
all 6200
imp 6201 89
* 1 6198
+ 6203 51
= 17 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6202 6209
imp 6210 89
= 649 5150
imp 6212 89
all 6213
imp 6214 89
imp 2690 6125
imp 2675 6216
imp 2660 6217
imp 6215 6218
all 6219
all 6220
all 6221
all 6222
v n38
= 2721 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 2885
all 6229
all 6230
all 6231
all 6232
all 6233
all 6234
all 6235
all 6236
all 6237
all 6238
= 2897 5150
* 5557 1
= 6241 127
imp 6242 89
all 6243
imp 6244 89
= 6241 17
imp 6246 89
all 6247
imp 6248 89
= 6241 5
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6254 89
imp 6249 6255
imp 6256 89
imp 6257 89
imp 6245 6258
imp 6259 89
imp 2943 6260
imp 2928 6261
imp 2913 6262
imp 6240 6263
all 6264
all 6265
all 6266
all 6267
all 6268
imp 6239 6269
imp 6223 6270
imp 6211 6271
imp 6196 6272
imp 6181 6273
imp 6165 6274
all 6275
all 6276
all 6277
all 6278
all 6279
all 6280
all 6281
all 6282
all 6283
all 6284
all 6285
= 247 4663
imp 6287 89
all 6288
imp 6289 89
= 59 4915
imp 6291 89
all 6292
imp 6293 89
= 1 4663
imp 1628 6295
imp 6294 6296
all 6297
imp 6298 89
imp 6290 6299
imp 6300 89
imp 2690 6260
imp 2675 6302
imp 2660 6303
imp 2644 6304
all 6305
all 6306
all 6307
all 6308
* 5743 1
= 6310 127
imp 6311 89
all 6312
imp 6313 89
= 6310 17
imp 6315 89
all 6316
imp 6317 89
= 6310 5
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6323 89
imp 6318 6324
imp 6325 89
imp 6326 89
imp 6314 6327
imp 6328 89
imp 2943 6329
imp 2928 6330
imp 2913 6331
imp 2898 6332
all 6333
all 6334
all 6335
all 6336
all 6337
imp 2896 6338
imp 6309 6339
imp 2639 6340
imp 2624 6341
imp 2609 6342
imp 6301 6343
all 6344
all 6345
all 6346
all 6347
all 6348
all 6349
all 6350
all 6351
all 6352
all 6353
all 6354
all 6355
spec 2991 2651 3390
spec 6356 2581 6357
spec 6286 2576 6358
spec 6150 2593 6359
spec 5997 1730 6360
spec 5829 1511 6361
spec 5647 1249 6362
spec 5456 810 6363
spec 5251 777 6364
spec 5037 606 6365
spec 4802 599 6366
spec 4550 282 6367
spec 4277 142 6368
spec 4014 127 6369
mp 3007 6370 3390
mp 3023 6371 3390
mp 3038 6372 3390
mp 3053 6373 3390
mp 3130 6374 3390
mp 3292 6375 3390
spec 3697 2581 6376
spec 3629 0 6377
spec 3581 17 6378
spec 3514 5 6379
spec 3462 1 6380
spec 3 2581 3390
mp 3402 6381 6382
mp 3307 6383 3390
mp 3322 6384 3390
mp 3337 6385 3390
intro 6386
intro 6387
intro 6388
intro 6389
intro 6390
intro 6391
intro 6392
intro 6393
intro 6394
gen 6395
gen 6396
gen 6397
gen 6398
gen 6399
gen 6400
gen 6401
gen 6402
gen 6403
gen 6404
gen 6405
gen 6406
gen 6407
gen 6408
gen 6409
gen 6410
gen 6411
mp 3383 3400 6412
intro 6413
+ 127 648
= 6415 2640
imp 6416 2966
all 6417
all 6418
all 6419
all 6420
imp 2971 6421
all 6422
+ 127 0
= 6424 2651
= 752 3656
imp 6426 89
all 6427
imp 6428 89
+ 3661 127
= 1249 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6429 6435
imp 6436 89
* 648 606
s 6438
= 184 6439
imp 6440 89
all 6441
imp 6442 89
* 1 6439
+ 6444 17
= 777 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6443 6450
imp 6451 89
* 648 282
s 6453
= 7 6454
imp 6455 89
all 6456
imp 6457 89
* 1 6454
+ 6459 5
= 599 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6458 6465
imp 6466 89
imp 6467 2711
imp 6452 6468
imp 6437 6469
imp 6425 6470
all 6471
all 6472
all 6473
all 6474
ind 2971
= 2944 142
imp 6477 89
all 6478
imp 6479 89
imp 2948 2958
imp 6481 89
imp 6482 89
imp 6480 6483
imp 6484 89
* 3713 282
s 6486
= 247 6487
imp 6488 89
all 6489
imp 6490 89
* 1 6487
+ 6492 51
= 599 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6491 6498
imp 6499 89
= 7 6487
imp 6501 89
all 6502
imp 6503 89
+ 6492 5
= 599 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 6504 6510
imp 6511 89
* 4030 599
s 6513
= 184 6514
imp 6515 89
all 6516
imp 6517 89
* 1 6514
+ 6519 17
= 606 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6518 6525
imp 6526 89
= 7 6514
imp 6528 89
all 6529
imp 6530 89
+ 6519 5
= 606 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6531 6537
imp 6538 89
imp 6539 119
imp 6527 6540
* 4293 606
s 6542
= 184 6543
imp 6544 89
all 6545
imp 6546 89
* 1 6543
+ 6548 17
= 777 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6547 6554
imp 6555 89
= 7 6543
imp 6557 89
all 6558
imp 6559 89
+ 6548 5
= 777 6561
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 6560 6566
imp 6567 89
imp 6568 119
imp 6556 6569
all 6570
* 386 777
s 6572
= 184 6573
imp 6574 89
all 6575
imp 6576 89
* 1 6573
+ 6578 17
= 810 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6577 6584
imp 6585 89
= 7 6573
imp 6587 89
all 6588
imp 6589 89
+ 6578 5
= 810 6591
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 6590 6596
imp 6597 89
imp 6598 119
imp 6586 6599
all 6600
all 6601
= 1249 549
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 547 6607
imp 6608 89
= 1249 704
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 703 6614
imp 6615 89
imp 6616 119
imp 6609 6617
all 6618
all 6619
all 6620
spec 717 282 3390
spec 6621 142 6622
spec 6602 2651 6623
spec 6571 1 6624
spec 6541 51 6625
* 6 599
s 6627
= 184 6628
imp 6629 89
all 6630
imp 6631 89
* 1 6628
+ 6633 17
= 606 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6632 6639
imp 6640 89
= 142 1
+ 142 0
= 1 6643
add0 127
law 6645
refl 6424
law 6647
subst 6644 6424 127 6646 6648
subst 6642 6424 2651 3390 6649
subst 6641 127 2651 6650 3390
mp 6512 6626 6651
mp 6500 6652 3390
refl 1
law 6654
subst 2024 1 51 6653 6655
= 2944 51
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6661 89
imp 2956 6662
imp 6663 89
imp 6664 89
imp 6480 6665
imp 6666 89
= 184 3730
imp 6668 89
all 6669
imp 6670 89
+ 3735 17
= 777 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6671 6677
imp 6678 89
= 752 4047
imp 6680 89
all 6681
imp 6682 89
+ 4052 127
= 810 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6683 6689
imp 6690 89
= 7 4047
imp 6692 89
all 6693
imp 6694 89
+ 4052 5
= 810 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6695 6701
imp 6702 89
imp 6703 2290
imp 6691 6704
* 4293 810
s 6706
= 184 6707
imp 6708 89
all 6709
imp 6710 89
* 1 6707
+ 6712 17
= 1249 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6711 6718
imp 6719 89
= 7 6707
imp 6721 89
all 6722
imp 6723 89
+ 6712 5
= 1249 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6724 6730
imp 6731 89
imp 6732 119
imp 6720 6733
all 6734
* 386 1249
s 6736
= 184 6737
imp 6738 89
all 6739
imp 6740 89
* 1 6737
+ 6742 17
= 1511 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6741 6748
imp 6749 89
= 7 6737
imp 6751 89
all 6752
imp 6753 89
+ 6742 5
= 1511 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6754 6760
imp 6761 89
imp 6762 119
imp 6750 6763
all 6764
all 6765
= 1730 549
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 547 6771
imp 6772 89
= 1730 704
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 703 6778
imp 6779 89
imp 6780 119
imp 6773 6781
all 6782
all 6783
all 6784
spec 717 606 3390
spec 6785 599 6786
spec 6766 2651 6787
spec 6735 5 6788
spec 6705 0 6789
* 6 777
s 6791
= 752 6792
imp 6793 89
all 6794
imp 6795 89
* 1 6792
+ 6797 127
= 810 6798
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 6796 6803
imp 6804 89
subst 6805 127 2651 6650 3390
mp 6679 6790 6806
mp 3743 6807 3390
refl 5
law 6809
subst 2091 5 0 6808 6810
= 2944 0
imp 6812 89
all 6813
imp 6814 89
imp 6815 6662
imp 6816 89
imp 6817 89
imp 2956 6818
imp 6819 89
= 752 3715
imp 6821 89
all 6822
imp 6823 89
+ 3720 127
= 1249 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 6824 6830
imp 6831 89
= 649 4032
imp 6833 89
all 6834
imp 6835 89
+ 4037 142
= 1511 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6836 6842
imp 6843 89
= 7 4032
imp 6845 89
all 6846
imp 6847 89
+ 4037 5
= 1511 6849
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6848 6854
imp 6855 89
= 127 1
imp 6856 6857
imp 6844 6858
= 184 4295
imp 6860 89
all 6861
imp 6862 89
+ 4300 17
= 1730 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 6863 6869
imp 6870 89
= 7 4295
imp 6872 89
all 6873
imp 6874 89
+ 4300 5
= 1730 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 6875 6881
imp 6882 89
imp 6883 119
imp 6871 6884
all 6885
* 386 1730
s 6887
= 184 6888
imp 6889 89
all 6890
imp 6891 89
* 1 6888
+ 6893 17
= 2593 6894
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 6892 6899
imp 6900 89
= 7 6888
imp 6902 89
all 6903
imp 6904 89
+ 6893 5
= 2593 6906
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 6905 6911
imp 6912 89
imp 6913 119
imp 6901 6914
all 6915
all 6916
= 2576 549
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 547 6922
imp 6923 89
= 2576 704
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 703 6929
imp 6930 89
imp 6931 119
imp 6924 6932
all 6933
all 6934
all 6935
spec 717 810 3390
spec 6936 777 6937
spec 6917 2651 6938
spec 6886 17 6939
spec 6859 0 6940
* 6 1249
s 6942
= 649 6943
imp 6944 89
all 6945
imp 6946 89
* 1 6943
+ 6948 142
= 1511 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6947 6954
imp 6955 89
subst 6956 127 2651 6650 3390
mp 6832 6941 6957
mp 3728 6958 3390
refl 17
law 6960
subst 1909 17 0 6959 6961
spec 2042 2640 3390
mp 3712 6963 3390
subst 6820 0 17 6962 6964
subst 6667 0 5 6811 6965
subst 6485 51 1 6656 6966
intro 6967
intro 6968
intro 6969
intro 6970
gen 6971
gen 6972
gen 6973
gen 6974
mp 6475 6476 6975
s 650
* 6977 1511
s 6978
= 7 6979
imp 6980 89
all 6981
imp 6982 89
* 1 6979
+ 6984 5
= 1730 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6983 6990
imp 6991 89
imp 6992 89
all 6993
* 183 1730
s 6995
= 7 6996
imp 6997 89
all 6998
imp 6999 89
* 1 6996
+ 7001 5
= 2593 7002
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 7000 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
= 2576 274
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 272 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
all 7022
spec 423 1249 3390
spec 7023 810 7024
spec 7012 386 7025
= 3556 142
imp 7027 89
all 7028
imp 7029 89
imp 3564 89
imp 7031 89
imp 3560 7032
imp 7033 89
imp 7034 89
imp 7030 7035
imp 7036 89
s 876
* 7038 1249
s 7039
= 7 7040
imp 7041 89
all 7042
imp 7043 89
* 1 7040
+ 7045 5
= 1511 7046
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 7044 7051
imp 7052 89
imp 7053 89
all 7054
* 183 1511
s 7056
= 7 7057
imp 7058 89
all 7059
imp 7060 89
* 1 7057
+ 7062 5
= 1730 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 7061 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
= 2593 274
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 272 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
all 7083
spec 423 810 3390
spec 7084 777 7085
spec 7073 648 7086
= 3103 282
imp 7088 89
all 7089
imp 7090 89
= 3103 142
imp 7092 89
all 7093
imp 7094 89
imp 3107 89
imp 7096 89
imp 7095 7097
imp 7098 89
imp 7099 89
imp 7091 7100
imp 7101 89
s 1296
* 7103 810
s 7104
= 7 7105
imp 7106 89
all 7107
imp 7108 89
* 1 7105
+ 7110 5
= 1249 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
imp 7109 7116
imp 7117 89
imp 7118 89
all 7119
* 183 1249
s 7121
= 7 7122
imp 7123 89
all 7124
imp 7125 89
* 1 7122
+ 7127 5
= 1511 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7126 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
= 1730 274
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 272 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
all 7148
spec 423 777 3390
spec 7149 606 7150
spec 7138 650 7151
= 3670 599
imp 7153 89
all 7154
imp 7155 89
= 3670 282
imp 7157 89
all 7158
imp 7159 89
= 3670 142
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7165 89
imp 7160 7166
imp 7167 89
imp 7168 89
imp 7156 7169
imp 7170 89
* 2745 2804
s 7172
= 7 7173
imp 7174 89
all 7175
imp 7176 89
* 1 7173
+ 7178 5
= 2779 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7177 7184
imp 7185 89
imp 7186 89
all 7187
* 183 2779
s 7189
= 7 7190
imp 7191 89
all 7192
imp 7193 89
* 1 7190
+ 7195 5
= 2786 7196
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 7194 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
= 2722 274
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 272 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
all 7216
spec 423 2797 3390
spec 7217 2691 7218
spec 7206 599 7219
= 3980 606
imp 7221 89
all 7222
imp 7223 89
= 3980 599
imp 7225 89
all 7226
imp 7227 89
= 3980 282
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
imp 7236 89
imp 7224 7237
imp 7238 89
* 2727 2797
s 7240
= 7 7241
imp 7242 89
all 7243
imp 7244 89
* 1 7241
+ 7246 5
= 2804 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7245 7252
imp 7253 89
imp 7254 89
all 7255
* 183 2804
s 7257
= 7 7258
imp 7259 89
all 7260
imp 7261 89
* 1 7258
+ 7263 5
= 2779 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7262 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
= 2786 274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 272 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
all 7284
spec 423 2691 3390
spec 7285 2640 7286
spec 7274 606 7287
= 4242 777
imp 7289 89
all 7290
imp 7291 89
= 4242 606
imp 7293 89
all 7294
imp 7295 89
= 4242 599
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 7301 89
imp 7296 7302
imp 7303 89
imp 7304 89
imp 7292 7305
imp 7306 89
= 7 3229
imp 7308 89
all 7309
imp 7310 89
+ 3234 5
= 2797 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7311 7317
imp 7318 89
imp 7319 89
all 7320
* 183 2797
s 7322
= 7 7323
imp 7324 89
all 7325
imp 7326 89
* 1 7323
+ 7328 5
= 2804 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
imp 7327 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
= 2779 274
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 272 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
all 7349
spec 423 2640 3390
spec 7350 2651 7351
spec 7339 777 7352
= 4514 810
imp 7354 89
all 7355
imp 7356 89
= 4514 777
imp 7358 89
all 7359
imp 7360 89
= 4514 606
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 7366 89
imp 7361 7367
imp 7368 89
imp 7369 89
imp 7357 7370
imp 7371 89
* 777 606
= 7373 0
+ 1249 810
= 59 7375
imp 7376 89
all 7377
imp 7378 89
= 59 777
imp 7380 89
all 7381
imp 7382 89
imp 7383 980
imp 7379 7384
all 7385
imp 7386 89
imp 7374 7387
imp 7388 89
* 1 599
* 142 7390
* 127 599
* 5 7392
+ 7391 7393
+ 2537 7394
* 282 7390
* 17 7392
+ 7396 7397
+ 2532 7398
= 7395 7399
imp 7400 89
imp 7389 7401
imp 7402 89
= 4514 599
imp 7404 89
all 7405
imp 7406 89
= 4514 282
imp 7408 89
all 7409
imp 7410 89
= 4514 142
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 7416 89
imp 7411 7417
imp 7418 89
imp 7419 89
imp 7407 7420
imp 7421 89
= 4765 606
imp 7423 89
all 7424
imp 7425 89
= 4765 599
imp 7427 89
all 7428
imp 7429 89
= 4765 282
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7435 89
imp 7430 7436
imp 7437 89
imp 7438 89
imp 7426 7439
imp 7440 89
= 4765 142
imp 7442 89
all 7443
imp 7444 89
imp 4773 89
imp 7446 89
imp 4769 7447
imp 7448 89
imp 7449 89
imp 7445 7450
imp 7451 89
* 810 777
= 7453 0
+ 1511 1249
= 59 7455
imp 7456 89
all 7457
imp 7458 89
imp 7459 1682
all 7460
imp 7461 89
imp 7454 7462
imp 7463 89
* 810 2186
* 282 59
* 17 1428
+ 7466 7467
+ 7465 7468
* 777 2186
* 599 59
* 127 1428
+ 7471 7472
+ 7470 7473
= 7469 7474
= 4765 1249
imp 7476 89
all 7477
imp 7478 89
= 4765 810
imp 7480 89
all 7481
imp 7482 89
imp 7483 4779
imp 7484 89
imp 7485 89
imp 7479 7486
imp 7487 89
imp 7475 7488
imp 7464 7489
imp 7452 7490
imp 7441 7491
imp 5662 7492
= 4999 777
imp 7494 89
all 7495
imp 7496 89
= 4999 606
imp 7498 89
all 7499
imp 7500 89
= 4999 599
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 7506 89
imp 7501 7507
imp 7508 89
imp 7509 89
imp 7497 7510
imp 7511 89
= 4999 282
imp 7513 89
all 7514
imp 7515 89
= 4999 142
imp 7517 89
all 7518
imp 7519 89
imp 5003 89
imp 7521 89
imp 7520 7522
imp 7523 89
imp 7524 89
imp 7516 7525
imp 7526 89
* 1249 5
= 7528 0
+ 1730 127
= 59 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 1682
all 7535
imp 7536 89
imp 7529 7537
imp 7538 89
* 282 17
* 1249 7540
* 599 70
* 127 1283
+ 7542 7543
+ 7541 7544
* 5 7540
* 606 70
* 142 1283
+ 7547 7548
+ 7546 7549
= 7545 7550
= 4999 1511
imp 7552 89
all 7553
imp 7554 89
imp 7555 5016
imp 7556 89
imp 7551 7557
imp 7539 7558
imp 7527 7559
imp 7512 7560
imp 5844 7561
all 7562
= 5212 810
imp 7564 89
all 7565
imp 7566 89
= 5212 777
imp 7568 89
all 7569
imp 7570 89
= 5212 606
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7576 89
imp 7571 7577
imp 7578 89
imp 7579 89
imp 7567 7580
imp 7581 89
= 5212 599
imp 7583 89
all 7584
imp 7585 89
= 5212 282
imp 7587 89
all 7588
imp 7589 89
= 5212 142
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
imp 7595 89
imp 7590 7596
imp 7597 89
imp 7598 89
imp 7586 7599
imp 7600 89
imp 2541 5231
imp 2529 7602
imp 7601 7603
imp 7582 7604
imp 6012 7605
all 7606
all 7607
= 5416 1249
imp 7609 89
all 7610
imp 7611 89
= 5416 810
imp 7613 89
all 7614
imp 7615 89
= 5416 777
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 7621 89
imp 7616 7622
imp 7623 89
imp 7624 89
imp 7612 7625
imp 7626 89
= 5416 606
imp 7628 89
all 7629
imp 7630 89
= 5416 599
imp 7632 89
all 7633
imp 7634 89
= 5416 142
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 7640 89
imp 7635 7641
imp 7642 89
imp 7643 89
imp 7631 7644
imp 7645 89
* 606 127
* 17 7647
* 282 1773
+ 2537 7649
+ 7648 7650
* 5 7647
* 810 341
* 599 1773
+ 7653 7654
+ 7652 7655
= 7651 7656
imp 7657 5435
imp 2529 7658
imp 7646 7659
imp 7627 7660
imp 6165 7661
all 7662
all 7663
all 7664
= 5606 1511
imp 7666 89
all 7667
imp 7668 89
= 5606 1249
imp 7670 89
all 7671
imp 7672 89
= 5606 810
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
imp 7678 89
imp 7673 7679
imp 7680 89
imp 7681 89
imp 7669 7682
imp 7683 89
= 5606 777
imp 7685 89
all 7686
imp 7687 89
= 5606 282
imp 7689 89
all 7690
imp 7691 89
= 5606 142
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7697 89
imp 7692 7698
imp 7699 89
imp 7700 89
imp 7688 7701
imp 7702 89
* 777 127
* 17 7704
* 777 1
* 142 7706
+ 7653 7707
+ 7705 7708
* 5 7704
* 1249 341
* 606 7706
+ 7711 7712
+ 7710 7713
= 7709 7714
imp 7715 5625
imp 2529 7716
imp 7703 7717
imp 7684 7718
imp 6301 7719
all 7720
all 7721
all 7722
all 7723
= 247 4915
imp 7725 89
all 7726
imp 7727 89
= 59 5150
imp 7729 89
all 7730
imp 7731 89
= 1 4915
imp 1628 7733
imp 7732 7734
all 7735
imp 7736 89
imp 7728 7737
imp 7738 89
= 5787 1730
imp 7740 89
all 7741
imp 7742 89
= 5787 1511
imp 7744 89
all 7745
imp 7746 89
= 5787 1249
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 7752 89
imp 7747 7753
imp 7754 89
imp 7755 89
imp 7743 7756
imp 7757 89
= 5787 599
imp 7759 89
all 7760
imp 7761 89
= 5787 282
imp 7763 89
all 7764
imp 7765 89
= 5787 142
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7771 89
imp 7766 7772
imp 7773 89
imp 7774 89
imp 7762 7775
imp 7776 89
* 810 127
* 17 7778
* 810 1
* 142 7780
+ 7711 7781
+ 7779 7782
* 5 7778
* 1511 341
* 282 7780
+ 7785 7786
+ 7784 7787
= 7783 7788
imp 7789 5806
imp 2529 7790
imp 7777 7791
imp 7758 7792
imp 7739 7793
all 7794
all 7795
all 7796
all 7797
all 7798
= 247 5150
imp 7800 89
all 7801
imp 7802 89
= 59 5359
imp 7804 89
all 7805
imp 7806 89
= 1 5150
imp 1628 7808
imp 7807 7809
all 7810
imp 7811 89
imp 7803 7812
imp 7813 89
= 5954 2593
imp 7815 89
all 7816
imp 7817 89
= 5954 1730
imp 7819 89
all 7820
imp 7821 89
= 5954 606
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 7827 89
imp 7822 7828
imp 7829 89
imp 7830 89
imp 7818 7831
imp 7832 89
= 5954 599
imp 7834 89
all 7835
imp 7836 89
= 5954 282
imp 7838 89
all 7839
imp 7840 89
= 5954 142
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 7846 89
imp 7841 7847
imp 7848 89
imp 7849 89
imp 7837 7850
imp 7851 89
+ 7785 2533
+ 2531 7853
* 1730 341
+ 7855 2538
+ 2536 7856
= 7854 7857
imp 7858 5973
imp 2529 7859
imp 7852 7860
imp 7833 7861
imp 7814 7862
all 7863
all 7864
all 7865
all 7866
all 7867
all 7868
= 247 5359
imp 7870 89
all 7871
imp 7872 89
= 59 5557
imp 7874 89
all 7875
imp 7876 89
= 1 5359
imp 1628 7878
imp 7877 7879
all 7880
imp 7881 89
imp 7873 7882
imp 7883 89
= 6106 2576
imp 7885 89
all 7886
imp 7887 89
= 6106 777
imp 7889 89
all 7890
imp 7891 89
= 6106 606
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7897 89
imp 7892 7898
imp 7899 89
imp 7900 89
imp 7888 7901
imp 7902 89
= 6106 599
imp 7904 89
all 7905
imp 7906 89
= 6106 282
imp 7908 89
all 7909
imp 7910 89
= 6106 142
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
imp 7916 89
imp 7911 7917
imp 7918 89
imp 7919 89
imp 7907 7920
imp 7921 89
* 2593 341
+ 7923 2538
+ 2536 7924
= 2535 7925
imp 7926 6125
imp 2529 7927
imp 7922 7928
imp 7903 7929
imp 7884 7930
all 7931
all 7932
all 7933
all 7934
all 7935
all 7936
all 7937
= 247 5557
imp 7939 89
all 7940
imp 7941 89
= 59 5743
imp 7943 89
all 7944
imp 7945 89
= 1 5557
imp 1628 7947
imp 7946 7948
all 7949
imp 7950 89
imp 7942 7951
imp 7952 89
= 6241 810
imp 7954 89
all 7955
imp 7956 89
= 6241 777
imp 7958 89
all 7959
imp 7960 89
= 6241 606
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
imp 7969 89
imp 7957 7970
imp 7971 89
= 6241 599
imp 7973 89
all 7974
imp 7975 89
= 6241 282
imp 7977 89
all 7978
imp 7979 89
= 6241 142
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7985 89
imp 7980 7986
imp 7987 89
imp 7988 89
imp 7976 7989
imp 7990 89
imp 2541 6260
imp 2529 7992
imp 7991 7993
imp 7972 7994
imp 7953 7995
all 7996
all 7997
all 7998
all 7999
all 8000
all 8001
all 8002
all 8003
spec 2574 3181 3390
spec 8004 282 8005
spec 7938 142 8006
spec 7869 127 8007
spec 7799 17 8008
spec 7724 5 8009
spec 7665 1 8010
spec 7608 777 8011
spec 7563 606 8012
spec 7493 599 8013
mp 5471 8014 3390
* 2729 1730
s 8016
= 649 8017
imp 8018 89
all 8019
imp 8020 89
* 1 8017
+ 8022 142
= 2593 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8021 8028
imp 8029 89
= 2796 3167
imp 8031 89
all 8032
imp 8033 89
+ 3172 282
= 2581 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8034 8040
imp 8041 89
= 2778 3152
imp 8043 89
all 8044
imp 8045 89
+ 3157 599
= 2640 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 8046 8052
imp 8053 89
+ 2727 1249
= 8055 2722
+ 2720 1511
= 8057 3181
s 1511
s 8059
* 8060 2640
s 8061
= 2762 8062
imp 8063 89
all 8064
imp 8065 89
* 1 8062
+ 8067 606
= 2691 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8066 8073
imp 8074 89
* 8060 2581
s 8076
= 2778 8077
imp 8078 89
all 8079
imp 8080 89
* 1 8077
+ 8082 599
= 2651 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8081 8088
imp 8089 89
* 8060 2593
s 8091
= 7 8092
imp 8093 89
all 8094
imp 8095 89
* 1 8092
+ 8097 5
= 2576 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8096 8103
imp 8104 89
imp 7430 4779
imp 8106 89
imp 8107 89
imp 7426 8108
imp 8109 89
imp 8105 8110
imp 8090 8111
imp 8075 8112
imp 8058 8113
+ 8059 1730
= 8115 3188
s 1730
s 8117
* 8118 2691
s 8119
= 2746 8120
imp 8121 89
all 8122
imp 8123 89
* 1 8120
+ 8125 777
= 2797 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8124 8131
imp 8132 89
* 8118 2651
s 8134
= 184 8135
imp 8136 89
all 8137
imp 8138 89
* 1 8135
+ 8140 17
= 2640 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8139 8146
imp 8147 89
* 8118 2576
s 8149
= 7 8150
imp 8151 89
all 8152
imp 8153 89
* 1 8150
+ 8155 5
= 2581 8156
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
imp 8154 8161
imp 8162 89
imp 7497 5016
imp 8164 89
imp 8163 8165
imp 8148 8166
imp 8133 8167
imp 8116 8168
all 8169
+ 8117 2593
= 8171 3131
s 2594
* 8173 2797
s 8174
= 752 8175
imp 8176 89
all 8177
imp 8178 89
* 1 8175
+ 8180 127
= 2804 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8179 8186
imp 8187 89
* 8173 2640
s 8189
= 184 8190
imp 8191 89
all 8192
imp 8193 89
* 1 8190
+ 8195 17
= 2691 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 8194 8201
imp 8202 89
* 8173 2581
s 8204
= 7 8205
imp 8206 89
all 8207
imp 8208 89
* 1 8205
+ 8210 5
= 2651 8211
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
imp 8209 8216
imp 8217 89
imp 8218 5231
imp 8203 8219
imp 8188 8220
imp 8172 8221
all 8222
all 8223
+ 127 2576
= 8225 3813
imp 4118 5435
imp 4106 8227
imp 4094 8228
imp 8226 8229
all 8230
all 8231
all 8232
spec 8233 2727 3390
spec 8224 282 8234
spec 8170 142 8235
spec 8114 127 8236
= 8057 1
+ 810 2720
+ 810 1249
+ 51 8240
+ 1249 8059
= 1 8242
= 8242 1
+ 51 1249
+ 810 8245
+ 1249 319
+ 1249 1
+ 51 8248
= 8247 8249
+ 1511 8
+ 1511 1
+ 5 8252
= 8251 8253
all 8254
spec 34 810 3390
spec 8255 51 8256
spec 8250 1249 8257
= 8242 8248
= 8059 1
+ 1249 51
+ 1 1511
= 8252 8262
spec 15 1249 3390
spec 8263 51 8264
+ 1511 51
= 1 8266
= 8266 1
+ 1249 0
s 8269
+ 1511 0
s 8271
= 8272 208
add0 1249
law 8274
refl 8270
law 8276
subst 8273 8269 1249 8275 8277
addS 1249 0
law 8279
subst 8268 8270 2720 8278 8280
refl 8261
law 8282
subst 8267 8261 2720 8281 8283
subst 8260 8261 8245 8265 8284
refl 8239
law 8286
subst 8259 2720 8245 8285 8287
subst 8244 8246 8241 8258 8288
subst 8243 8239 8241 8289 8287
+ 51 810
+ 8291 1249
+ 8245 1
= 8293 8249
+ 51 5
+ 8295 1
+ 51 8
= 8296 8297
all 8298
spec 23 51 3390
spec 8299 810 8300
spec 8294 1249 8301
= 8057 8262
= 2720 1
+ 810 51
+ 1 1249
= 8248 8306
spec 15 810 3390
spec 8307 51 8308
= 1 8261
= 8261 1
+ 810 0
s 8312
= 8270 208
add0 810
law 8315
refl 8313
law 8317
subst 8314 8312 810 8316 8318
addS 810 0
law 8320
subst 8311 8313 2727 8319 8321
refl 8305
law 8323
subst 8310 8305 2727 8322 8324
subst 8304 8305 8291 8309 8325
refl 8055
law 8327
subst 8303 2727 8291 8326 8328
subst 8238 8292 8241 8302 8329
subst 8238 8241 8239 8290 8330
subst 8238 8239 2722 3390 8331
mp 8056 8237 8332
mp 8054 8333 3390
mp 8042 8334 3390
mp 8030 8335 3390
mp 7422 8015 8336
= 184 3214
imp 8338 89
all 8339
imp 8340 89
+ 3219 17
= 2779 8342
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 8341 8347
imp 8348 89
= 2721 3181
imp 8350 89
all 8351
imp 8352 89
+ 8059 1
= 8354 3188
imp 8355 89
all 8356
imp 8357 89
* 8059 2722
s 8359
= 649 8360
imp 8361 89
all 8362
imp 8363 89
* 1 8360
+ 8365 142
= 3181 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8364 8371
imp 8372 89
* 8059 2779
s 8374
= 752 8375
imp 8376 89
all 8377
imp 8378 89
* 1 8375
+ 8380 127
= 2786 8381
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 8379 8386
imp 8387 89
* 8059 2797
s 8389
= 7 8390
imp 8391 89
all 8392
imp 8393 89
* 1 8390
+ 8395 5
= 2804 8396
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 8394 8401
imp 8402 89
imp 4769 4779
imp 8404 89
imp 8405 89
imp 7445 8406
imp 8407 89
imp 8403 8408
imp 8388 8409
imp 8373 8410
imp 8358 8411
+ 8117 1
= 8413 3131
imp 8414 89
all 8415
imp 8416 89
* 8117 3181
s 8418
= 2796 8419
imp 8420 89
all 8421
imp 8422 89
* 1 8419
+ 8424 282
= 3188 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8423 8430
imp 8431 89
* 8117 2786
s 8433
= 184 8434
imp 8435 89
all 8436
imp 8437 89
* 1 8434
+ 8439 17
= 2722 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 8438 8445
imp 8446 89
* 8117 2804
s 8448
= 7 8449
imp 8450 89
all 8451
imp 8452 89
* 1 8449
+ 8454 5
= 2779 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 8453 8460
imp 8461 89
imp 7516 5016
imp 8463 89
imp 8462 8464
imp 8447 8465
imp 8432 8466
imp 8417 8467
all 8468
+ 2594 1
= 8470 3813
imp 8471 89
all 8472
imp 8473 89
* 2594 3188
s 8475
= 752 8476
imp 8477 89
all 8478
imp 8479 89
* 1 8476
+ 8481 127
= 3131 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 8480 8487
imp 8488 89
* 2594 2722
s 8490
= 184 8491
imp 8492 89
all 8493
imp 8494 89
* 1 8491
+ 8496 17
= 3181 8497
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 8495 8502
imp 8503 89
* 2594 2779
s 8505
= 7 8506
imp 8507 89
all 8508
imp 8509 89
* 1 8506
+ 8511 5
= 2786 8512
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
imp 8510 8517
imp 8518 89
imp 8519 5231
imp 8504 8520
imp 8489 8521
imp 8474 8522
all 8523
all 8524
= 7 4617
imp 8526 89
all 8527
imp 8528 89
+ 4622 5
= 2722 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8529 8535
imp 8536 89
imp 8537 5435
imp 5548 8538
imp 5536 8539
imp 5521 8540
all 8541
all 8542
all 8543
spec 8544 810 3390
spec 8525 17 8545
spec 8469 5 8546
spec 8412 1 8547
spec 8351 1249 3390
mp 8056 8549 8332
intro 8550
mp 8353 8548 8551
mp 4733 8552 3390
mp 8349 8553 3390
mp 7319 8554 3390
mp 4533 8337 8555
mp 7389 8556 3390
mp 7400 8557 3390
intro 8558
mp 7400 3390 3390
intro 8560
intro 8561
mp 7402 3390 8562
intro 8563
dne 8564
mp 7400 8559 8565
intro 8566
mp 7389 3390 3390
intro 8568
intro 8569
mp 7402 3390 8570
intro 8571
dne 8572
mp 7389 8567 8573
intro 8574
* 2720 1730
s 8576
= 2762 8577
imp 8578 89
all 8579
imp 8580 89
* 1 8577
+ 8582 606
= 2593 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8581 8588
imp 8589 89
= 2746 3259
imp 8591 89
all 8592
imp 8593 89
+ 3264 777
= 2581 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8594 8600
imp 8601 89
= 2728 3244
imp 8603 89
all 8604
imp 8605 89
+ 3249 810
= 2640 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 8606 8612
imp 8613 89
= 2796 8092
imp 8615 89
all 8616
imp 8617 89
+ 8097 282
= 2576 8619
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
imp 8618 8624
imp 8625 89
= 184 8390
imp 8627 89
all 8628
imp 8629 89
+ 8395 17
= 2804 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 8630 8636
imp 8637 89
* 8059 2640
s 8639
= 2721 8640
imp 8641 89
all 8642
imp 8643 89
* 1 8640
+ 8645 1249
= 2691 8646
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
imp 8644 8651
imp 8652 89
* 8059 2581
s 8654
= 2728 8655
imp 8656 89
all 8657
imp 8658 89
* 1 8655
+ 8660 810
= 2651 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8659 8666
imp 8667 89
* 8059 2593
s 8669
= 7 8670
imp 8671 89
all 8672
imp 8673 89
* 1 8670
+ 8675 5
= 2576 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 8674 8681
imp 8682 89
imp 7475 89
imp 7464 8684
imp 8685 89
imp 8683 8686
imp 8668 8687
imp 8653 8688
imp 8638 8689
imp 8388 8690
imp 8373 8691
imp 8626 8692
imp 8090 8693
imp 8075 8694
imp 8358 8695
= 2762 8135
imp 8697 89
all 8698
imp 8699 89
+ 8140 606
= 2640 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 8700 8706
imp 8707 89
= 2778 8150
imp 8709 89
all 8710
imp 8711 89
+ 8155 599
= 2581 8713
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
imp 8712 8718
imp 8719 89
= 649 8434
imp 8721 89
all 8722
imp 8723 89
+ 8439 142
= 2722 8725
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
imp 8724 8730
imp 8731 89
= 752 8449
imp 8733 89
all 8734
imp 8735 89
+ 8454 127
= 2779 8737
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 8736 8742
imp 8743 89
* 8117 2691
s 8745
= 8354 8746
imp 8747 89
all 8748
imp 8749 89
* 1 8746
+ 8751 1511
= 2797 8752
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 8750 8757
imp 8758 89
* 8117 2651
s 8760
= 184 8761
imp 8762 89
all 8763
imp 8764 89
* 1 8761
+ 8766 17
= 2640 8767
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8765 8772
imp 8773 89
* 8117 2576
s 8775
= 7 8776
imp 8777 89
all 8778
imp 8779 89
* 1 8776
+ 8781 5
= 2581 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8780 8787
imp 8788 89
imp 7551 89
imp 7539 8790
imp 8791 89
imp 8789 8792
imp 8774 8793
imp 8759 8794
imp 8744 8795
imp 8732 8796
imp 8432 8797
imp 8720 8798
imp 8708 8799
imp 8133 8800
imp 8417 8801
all 8802
= 2728 8175
imp 8804 89
all 8805
imp 8806 89
+ 8180 810
= 2804 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8807 8813
imp 8814 89
= 2746 8190
imp 8816 89
all 8817
imp 8818 89
+ 8195 777
= 2691 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 8819 8825
imp 8826 89
= 2762 8205
imp 8828 89
all 8829
imp 8830 89
+ 8210 606
= 2651 8832
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
imp 8831 8837
imp 8838 89
= 2778 8476
imp 8840 89
all 8841
imp 8842 89
+ 8481 599
= 3131 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 8843 8849
imp 8850 89
= 2796 8491
imp 8852 89
all 8853
imp 8854 89
+ 8496 282
= 3181 8856
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 8855 8861
imp 8862 89
= 649 8506
imp 8864 89
all 8865
imp 8866 89
+ 8511 142
= 2786 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 8867 8873
imp 8874 89
* 2594 2797
s 8876
= 752 8877
imp 8878 89
all 8879
imp 8880 89
* 1 8877
+ 8882 127
= 2804 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8881 8888
imp 8889 89
* 2594 2640
s 8891
= 184 8892
imp 8893 89
all 8894
imp 8895 89
* 1 8892
+ 8897 17
= 2691 8898
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
imp 8896 8903
imp 8904 89
* 2594 2581
s 8906
= 7 8907
imp 8908 89
all 8909
imp 8910 89
* 1 8907
+ 8912 5
= 2651 8913
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
imp 8911 8918
imp 8919 89
imp 8920 2876
imp 8905 8921
imp 8890 8922
imp 8875 8923
imp 8863 8924
imp 8851 8925
imp 8839 8926
imp 8827 8927
imp 8815 8928
imp 8474 8929
all 8930
all 8931
s 2576
+ 8933 1
= 8934 4127
imp 8935 89
all 8936
imp 8937 89
s 8933
* 8939 2804
s 8940
= 2721 8941
imp 8942 89
all 8943
imp 8944 89
* 1 8941
+ 8946 1249
= 2779 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 8945 8952
imp 8953 89
* 8939 2691
s 8955
= 2728 8956
imp 8957 89
all 8958
imp 8959 89
* 1 8956
+ 8961 810
= 2797 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8960 8967
imp 8968 89
* 8939 2651
s 8970
= 2746 8971
imp 8972 89
all 8973
imp 8974 89
* 1 8971
+ 8976 777
= 2640 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8975 8982
imp 8983 89
* 8933 3131
s 8985
= 2762 8986
imp 8987 89
all 8988
imp 8989 89
* 1 8986
+ 8991 606
= 3813 8992
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 8990 8997
imp 8998 89
* 8933 3181
s 9000
= 2778 9001
imp 9002 89
all 9003
imp 9004 89
* 1 9001
+ 9006 599
= 3188 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9005 9012
imp 9013 89
* 8933 2786
s 9015
= 649 9016
imp 9017 89
all 9018
imp 9019 89
* 1 9016
+ 9021 142
= 2722 9022
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
imp 9020 9027
imp 9028 89
* 8933 2804
s 9030
= 752 9031
imp 9032 89
all 9033
imp 9034 89
* 1 9031
+ 9036 127
= 2779 9037
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 9035 9042
imp 9043 89
* 8933 2691
s 9045
= 184 9046
imp 9047 89
all 9048
imp 9049 89
* 1 9046
+ 9051 17
= 2797 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9050 9057
imp 9058 89
* 8933 2651
s 9060
= 7 9061
imp 9062 89
all 9063
imp 9064 89
* 1 9061
+ 9066 5
= 2640 9067
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
imp 9065 9072
imp 9073 89
imp 7657 89
imp 2529 9075
imp 9076 89
imp 9074 9077
imp 9059 9078
imp 9044 9079
imp 9029 9080
imp 9014 9081
imp 8999 9082
imp 8984 9083
imp 8969 9084
imp 8954 9085
imp 8938 9086
all 9087
all 9088
all 9089
s 2581
+ 9091 1
= 9092 4390
imp 9093 89
all 9094
imp 9095 89
s 9091
* 9097 2779
s 9098
= 8354 9099
imp 9100 89
all 9101
imp 9102 89
* 1 9099
+ 9104 1511
= 2786 9105
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
imp 9103 9110
imp 9111 89
* 9097 2797
s 9113
= 2721 9114
imp 9115 89
all 9116
imp 9117 89
* 1 9114
+ 9119 1249
= 2804 9120
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 9118 9125
imp 9126 89
* 9097 2640
s 9128
= 2728 9129
imp 9130 89
all 9131
imp 9132 89
* 1 9129
+ 9134 810
= 2691 9135
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
imp 9133 9140
imp 9141 89
* 9091 3813
s 9143
= 2746 9144
imp 9145 89
all 9146
imp 9147 89
* 1 9144
+ 9149 777
= 4127 9150
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
imp 9148 9155
imp 9156 89
* 9091 3188
s 9158
= 2796 9159
imp 9160 89
all 9161
imp 9162 89
* 1 9159
+ 9164 282
= 3131 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9163 9170
imp 9171 89
* 9091 2722
s 9173
= 649 9174
imp 9175 89
all 9176
imp 9177 89
* 1 9174
+ 9179 142
= 3181 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9178 9185
imp 9186 89
* 9091 2779
s 9188
= 752 9189
imp 9190 89
all 9191
imp 9192 89
* 1 9189
+ 9194 127
= 2786 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
imp 9193 9200
imp 9201 89
* 9091 2797
s 9203
= 184 9204
imp 9205 89
all 9206
imp 9207 89
* 1 9204
+ 9209 17
= 2804 9210
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 9208 9215
imp 9216 89
* 9091 2640
s 9218
= 7 9219
imp 9220 89
all 9221
imp 9222 89
* 1 9219
+ 9224 5
= 2691 9225
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
imp 9223 9230
imp 9231 89
imp 7715 89
imp 2529 9233
imp 9234 89
imp 9232 9235
imp 9217 9236
imp 9202 9237
imp 9187 9238
imp 9172 9239
imp 9157 9240
imp 9142 9241
imp 9127 9242
imp 9112 9243
imp 9096 9244
all 9245
all 9246
all 9247
all 9248
+ 3008 1
= 9250 4663
imp 9251 89
all 9252
imp 9253 89
s 3008
* 9255 2786
s 9256
= 8413 9257
imp 9258 89
all 9259
imp 9260 89
* 1 9257
+ 9262 1730
= 2722 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 9261 9268
imp 9269 89
* 9255 2804
s 9271
= 8354 9272
imp 9273 89
all 9274
imp 9275 89
* 1 9272
+ 9277 1511
= 2779 9278
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
imp 9276 9283
imp 9284 89
* 9255 2691
s 9286
= 2721 9287
imp 9288 89
all 9289
imp 9290 89
* 1 9287
+ 9292 1249
= 2797 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 9291 9298
imp 9299 89
* 3008 4127
s 9301
= 2778 9302
imp 9303 89
all 9304
imp 9305 89
* 1 9302
+ 9307 599
= 4390 9308
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 9306 9313
imp 9314 89
* 3008 3131
s 9316
= 2796 9317
imp 9318 89
all 9319
imp 9320 89
* 1 9317
+ 9322 282
= 3813 9323
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 9321 9328
imp 9329 89
* 3008 3181
s 9331
= 649 9332
imp 9333 89
all 9334
imp 9335 89
* 1 9332
+ 9337 142
= 3188 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
imp 9336 9343
imp 9344 89
* 3008 2786
s 9346
= 752 9347
imp 9348 89
all 9349
imp 9350 89
* 1 9347
+ 9352 127
= 2722 9353
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 9351 9358
imp 9359 89
* 3008 2804
s 9361
= 184 9362
imp 9363 89
all 9364
imp 9365 89
* 1 9362
+ 9367 17
= 2779 9368
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 9366 9373
imp 9374 89
* 3008 2691
s 9376
= 7 9377
imp 9378 89
all 9379
imp 9380 89
* 1 9377
+ 9382 5
= 2797 9383
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
imp 9381 9388
imp 9389 89
imp 7789 89
imp 2529 9391
imp 9392 89
imp 9390 9393
imp 9375 9394
imp 9360 9395
imp 9345 9396
imp 9330 9397
imp 9315 9398
imp 9300 9399
imp 9285 9400
imp 9270 9401
imp 9254 9402
all 9403
all 9404
all 9405
all 9406
all 9407
+ 3713 1
= 9409 4915
imp 9410 89
all 9411
imp 9412 89
s 3713
* 9414 2722
s 9415
= 8470 9416
imp 9417 89
all 9418
imp 9419 89
* 1 9416
+ 9421 2593
= 3181 9422
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 9420 9427
imp 9428 89
* 9414 2779
s 9430
= 8413 9431
imp 9432 89
all 9433
imp 9434 89
* 1 9431
+ 9436 1730
= 2786 9437
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
imp 9435 9442
imp 9443 89
* 9414 2797
s 9445
= 2762 9446
imp 9447 89
all 9448
imp 9449 89
* 1 9446
+ 9451 606
= 2804 9452
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 9450 9457
imp 9458 89
* 3713 4390
s 9460
= 2778 9461
imp 9462 89
all 9463
imp 9464 89
* 1 9461
+ 9466 599
= 4663 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9465 9472
imp 9473 89
* 3713 3813
s 9475
= 2796 9476
imp 9477 89
all 9478
imp 9479 89
* 1 9476
+ 9481 282
= 4127 9482
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 9480 9487
imp 9488 89
* 3713 3188
s 9490
= 649 9491
imp 9492 89
all 9493
imp 9494 89
* 1 9491
+ 9496 142
= 3131 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 9495 9502
imp 9503 89
* 3713 2722
s 9505
= 752 9506
imp 9507 89
all 9508
imp 9509 89
* 1 9506
+ 9511 127
= 3181 9512
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 9510 9517
imp 9518 89
* 3713 2779
s 9520
= 184 9521
imp 9522 89
all 9523
imp 9524 89
* 1 9521
+ 9526 17
= 2786 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 9525 9532
imp 9533 89
* 3713 2797
s 9535
= 7 9536
imp 9537 89
all 9538
imp 9539 89
* 1 9536
+ 9541 5
= 2804 9542
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
imp 9540 9547
imp 9548 89
imp 7858 89
imp 2529 9550
imp 9551 89
imp 9549 9552
imp 9534 9553
imp 9519 9554
imp 9504 9555
imp 9489 9556
imp 9474 9557
imp 9459 9558
imp 9444 9559
imp 9429 9560
imp 9413 9561
all 9562
all 9563
all 9564
all 9565
all 9566
all 9567
+ 4030 1
= 9569 5150
imp 9570 89
all 9571
imp 9572 89
s 4030
* 9574 3181
s 9575
= 8934 9576
imp 9577 89
all 9578
imp 9579 89
* 1 9576
+ 9581 2576
= 3188 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 9580 9587
imp 9588 89
* 9574 2786
s 9590
= 2746 9591
imp 9592 89
all 9593
imp 9594 89
* 1 9591
+ 9596 777
= 2722 9597
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 9595 9602
imp 9603 89
* 9574 2804
s 9605
= 2762 9606
imp 9607 89
all 9608
imp 9609 89
* 1 9606
+ 9611 606
= 2779 9612
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 9610 9617
imp 9618 89
* 4030 4663
s 9620
= 2778 9621
imp 9622 89
all 9623
imp 9624 89
* 1 9621
+ 9626 599
= 4915 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9625 9632
imp 9633 89
* 4030 4127
s 9635
= 2796 9636
imp 9637 89
all 9638
imp 9639 89
* 1 9636
+ 9641 282
= 4390 9642
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
imp 9640 9647
imp 9648 89
* 4030 3131
s 9650
= 649 9651
imp 9652 89
all 9653
imp 9654 89
* 1 9651
+ 9656 142
= 3813 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9655 9662
imp 9663 89
* 4030 3181
s 9665
= 752 9666
imp 9667 89
all 9668
imp 9669 89
* 1 9666
+ 9671 127
= 3188 9672
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 9670 9677
imp 9678 89
* 4030 2786
s 9680
= 184 9681
imp 9682 89
all 9683
imp 9684 89
* 1 9681
+ 9686 17
= 2722 9687
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 9685 9692
imp 9693 89
* 4030 2804
s 9695
= 7 9696
imp 9697 89
all 9698
imp 9699 89
* 1 9696
+ 9701 5
= 2779 9702
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
imp 9700 9707
imp 9708 89
imp 7926 89
imp 2529 9710
imp 9711 89
imp 9709 9712
imp 9694 9713
imp 9679 9714
imp 9664 9715
imp 9649 9716
imp 9634 9717
imp 9619 9718
imp 9604 9719
imp 9589 9720
imp 9573 9721
all 9722
all 9723
all 9724
all 9725
all 9726
all 9727
all 9728
+ 4293 1
= 9730 5359
imp 9731 89
all 9732
imp 9733 89
s 4293
* 9735 3188
s 9736
= 2728 9737
imp 9738 89
all 9739
imp 9740 89
* 1 9737
+ 9742 810
= 3131 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9741 9748
imp 9749 89
* 9735 2722
s 9751
= 2746 9752
imp 9753 89
all 9754
imp 9755 89
* 1 9752
+ 9757 777
= 3181 9758
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 9756 9763
imp 9764 89
* 9735 2779
s 9766
= 2762 9767
imp 9768 89
all 9769
imp 9770 89
* 1 9767
+ 9772 606
= 2786 9773
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 9771 9778
imp 9779 89
* 4293 4915
s 9781
= 2778 9782
imp 9783 89
all 9784
imp 9785 89
* 1 9782
+ 9787 599
= 5150 9788
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
imp 9786 9793
imp 9794 89
* 4293 4390
s 9796
= 2796 9797
imp 9798 89
all 9799
imp 9800 89
* 1 9797
+ 9802 282
= 4663 9803
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 9801 9808
imp 9809 89
* 4293 3813
s 9811
= 649 9812
imp 9813 89
all 9814
imp 9815 89
* 1 9812
+ 9817 142
= 4127 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9816 9823
imp 9824 89
* 4293 3188
s 9826
= 752 9827
imp 9828 89
all 9829
imp 9830 89
* 1 9827
+ 9832 127
= 3131 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9831 9838
imp 9839 89
* 4293 2722
s 9841
= 184 9842
imp 9843 89
all 9844
imp 9845 89
* 1 9842
+ 9847 17
= 3181 9848
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 9846 9853
imp 9854 89
* 4293 2779
s 9856
= 7 9857
imp 9858 89
all 9859
imp 9860 89
* 1 9857
+ 9862 5
= 2786 9863
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 9861 9868
imp 9869 89
imp 9870 2876
imp 9855 9871
imp 9840 9872
imp 9825 9873
imp 9810 9874
imp 9795 9875
imp 9780 9876
imp 9765 9877
imp 9750 9878
imp 9734 9879
all 9880
all 9881
all 9882
all 9883
all 9884
all 9885
all 9886
all 9887
* 2729 3131
s 9889
= 2728 9890
imp 9891 89
all 9892
imp 9893 89
* 1 9890
+ 9895 810
= 3813 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9894 9901
imp 9902 89
* 2729 3181
s 9904
= 2746 9905
imp 9906 89
all 9907
imp 9908 89
* 1 9905
+ 9910 777
= 3188 9911
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9909 9916
imp 9917 89
= 2762 4669
imp 9919 89
all 9920
imp 9921 89
+ 4674 606
= 2722 9923
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 9922 9928
imp 9929 89
= 649 4684
imp 9931 89
all 9932
imp 9933 89
+ 4689 142
= 4390 9935
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
imp 9934 9940
imp 9941 89
= 752 4160
imp 9943 89
all 9944
imp 9945 89
+ 4165 127
= 3813 9947
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9946 9952
imp 9953 89
= 184 3183
imp 9955 89
all 9956
imp 9957 89
+ 3189 17
= 3188 9959
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 9958 9964
imp 9965 89
= 7 3199
imp 9967 89
all 9968
imp 9969 89
+ 3204 5
= 2722 9971
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
imp 9970 9976
imp 9977 89
imp 9978 2876
imp 9966 9979
imp 9954 9980
imp 9942 9981
imp 5588 9982
imp 5576 9983
imp 9930 9984
imp 9918 9985
imp 9903 9986
imp 5561 9987
all 9988
all 9989
all 9990
all 9991
all 9992
all 9993
all 9994
all 9995
all 9996
spec 9997 810 3390
spec 9888 282 9998
spec 9729 142 9999
spec 9568 127 10000
spec 9408 17 10001
spec 9249 5 10002
spec 9090 1 10003
spec 8932 777 10004
spec 8803 606 10005
spec 8696 599 10006
mp 8353 10007 8551
mp 8054 10008 3390
mp 8042 10009 3390
mp 8030 10010 3390
mp 4733 10011 3390
mp 8349 10012 3390
mp 7319 10013 3390
mp 8614 10014 3390
mp 8602 10015 3390
mp 8590 10016 3390
mp 7403 8575 10017
mp 7372 3390 10018
intro 10019
gen 10020
mp 7321 7353 10021
intro 10022
dne 10023
mp 7307 3390 10024
intro 10025
gen 10026
mp 7256 7288 10027
intro 10028
dne 10029
mp 7239 3390 10030
intro 10031
gen 10032
mp 7188 7220 10033
intro 10034
dne 10035
mp 7171 3390 10036
intro 10037
gen 10038
mp 7120 7152 10039
intro 10040
dne 10041
mp 7102 3390 10042
intro 10043
gen 10044
mp 7055 7087 10045
intro 10046
dne 10047
mp 7037 3390 10048
intro 10049
gen 10050
mp 6994 7026 10051
intro 10052
dne 10053
intro 10054
intro 10055
intro 10056
intro 10057
gen 10058
gen 10059
gen 10060
gen 10061
intro 10062
gen 10063
mp 6423 6976 10064
intro 10065
intro 10066
intro 10067
intro 10068
intro 10069
intro 10070
gen 10071
gen 10072
gen 10073
gen 10074
gen 10075
gen 10076
gen 10077
gen 10078
gen 10079
gen 10080
gen 10081
gen 10082
gen 10083
gen 10084
mp 2992 6414 10085
intro 10086
mp 2545 3390 3390
mp 2549 3390 3390
= 247 1511
imp 10090 89
all 10091
imp 10092 89
= 59 1730
imp 10094 89
all 10095
imp 10096 89
= 1 1511
imp 1628 10098
imp 10097 10099
all 10100
imp 10101 89
imp 10093 10102
imp 10103 89
= 59 1727
imp 10105 89
all 10106
imp 10107 89
imp 10108 1682
all 10109
* 1511 1
= 10111 142
imp 10112 89
all 10113
imp 10114 89
= 10111 127
imp 10116 89
all 10117
imp 10118 89
= 10111 5
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
imp 10119 10124
imp 10115 10125
imp 10110 10126
imp 10104 10127
= 247 1730
imp 10129 89
all 10130
imp 10131 89
= 59 2593
imp 10133 89
all 10134
imp 10135 89
= 1 1730
imp 1628 10137
imp 10136 10138
all 10139
imp 10140 89
imp 10132 10141
imp 10142 89
+ 599 127
= 59 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 1682
all 10149
* 1730 1
= 10151 282
imp 10152 89
all 10153
imp 10154 89
= 10151 17
imp 10156 89
all 10157
imp 10158 89
= 10151 5
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
imp 10159 10164
imp 10155 10165
imp 10150 10166
imp 10143 10167
all 10168
= 247 2593
imp 10170 89
all 10171
imp 10172 89
= 59 2576
imp 10174 89
all 10175
imp 10176 89
= 1 2593
imp 1628 10178
imp 10177 10179
all 10180
imp 10181 89
imp 10173 10182
imp 10183 89
* 2593 1
= 10185 127
imp 10186 89
all 10187
imp 10188 89
= 10185 17
imp 10190 89
all 10191
imp 10192 89
= 10185 5
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
imp 10193 10198
imp 10189 10199
imp 1684 10200
imp 10184 10201
all 10202
all 10203
spec 1695 810 3390
spec 10204 17 10205
spec 10169 5 10206
spec 10128 1 10207
mp 2486 10208 3390
mp 1684 10209 3390
mp 2545 10210 3390
mp 2549 10211 3390
mp 2554 10089 10212
intro 10213
mp 2557 10088 10214
intro 10215
intro 10216
* 606 142
* 127 10218
= 2487 10219
imp 10220 89
all 10221
imp 10222 89
= 2487 10218
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
imp 2545 89
imp 10115 89
= 10111 2186
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10124 10235
imp 10230 10236
imp 10104 10237
imp 10159 89
= 10151 69
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 10164 10244
imp 10239 10245
imp 10143 10246
all 10247
spec 2470 810 3390
spec 10248 17 10249
spec 10238 2530 10250
mp 2486 10251 3390
mp 10229 10252 3390
= 10111 777
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
* 777 5
= 10111 10259
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
imp 10124 10264
imp 10258 10265
imp 10104 10266
spec 10248 599 10249
spec 10267 127 10268
mp 2486 10269 3390
mp 2500 10270 3390
mp 2519 10271 3390
mp 10228 10253 10272
* 606 5
* 282 10274
+ 7470 10275
+ 10219 10276
= 2487 10277
imp 10278 89
all 10279
imp 10280 89
= 2487 10276
imp 10282 89
all 10283
imp 10284 89
* 777 282
* 142 10286
+ 10287 5
= 10111 10288
imp 10289 89
all 10290
imp 10291 89
= 10111 10287
imp 10293 89
all 10294
imp 10295 89
imp 10292 10296
imp 10123 10297
= 10151 18
imp 10299 89
all 10300
imp 10301 89
imp 10302 10159
imp 10163 10303
all 10304
spec 2140 810 3390
spec 10305 2531 10306
spec 10298 2534 10307
= 2487 10275
imp 10309 89
all 10310
imp 10311 89
= 2487 7470
imp 10313 89
all 10314
imp 10315 89
* 810 7540
= 10111 10317
imp 10318 89
all 10319
imp 10320 89
+ 10317 5
= 10111 10322
imp 10323 89
all 10324
imp 10325 89
imp 10123 10326
imp 10321 10327
imp 10163 10302
imp 10159 10329
all 10330
spec 1675 810 3390
spec 10331 2532 10332
spec 10328 2533 10333
= 10111 810
imp 10335 89
all 10336
imp 10337 89
* 810 5
= 10111 10339
imp 10340 89
all 10341
imp 10342 89
imp 10338 10343
imp 10159 10243
all 10345
spec 352 810 3390
spec 10346 606 10347
spec 10344 341 10348
mp 2495 10349 3390
mp 10316 10334 10350
= 10111 599
imp 10352 89
all 10353
imp 10354 89
* 599 5
= 10111 10356
imp 10357 89
all 10358
imp 10359 89
imp 10355 10360
spec 10346 142 10347
spec 10361 1554 10362
mp 2514 10363 3390
mp 10312 10351 10364
mp 10285 10308 10365
= 1 10277
refl 2535
law 10368
subst 10367 2535 2540 3390 10369
* 5 10286
* 777 17
* 606 10372
+ 7541 10373
+ 10371 10374
= 10111 10375
imp 10376 89
all 10377
imp 10378 89
subst 2091 5 0 3390 6810
* 0 2530
+ 10381 2539
* 599 10274
+ 7465 10383
= 10384 1
* 127 777
* 1 10386
* 282 599
* 1 10388
+ 10387 10389
* 0 10218
+ 10391 10384
= 1 10392
= 10392 1
+ 0 10390
spec 3 10390 3390
+ 0 2539
+ 0 10384
= 10398 2
+ 10387 2538
* 142 810
* 5 10401
+ 10402 10383
+ 10402 1
= 10403 10404
= 10383 1
* 599 845
= 10407 1
* 1 282
* 10409 599
* 937 1
* 5 1554
= 10411 10412
spec 86 1 3390
spec 85 282 10414
spec 10413 599 10415
* 1283 599
* 10356 606
* 1 606
= 10418 10419
= 1554 7390
spec 66 282 3390
spec 10421 1 10422
refl 10417
law 10424
subst 10420 1283 10409 10423 10425
= 1 10418
* 10356 1
= 10428 7471
* 10274 1
* 606 59
= 10430 10431
all 10432
spec 86 282 3390
spec 10433 1 10434
spec 10429 599 10435
subst 10427 10417 7396 10436 10425
subst 10408 10417 10410 10426 10437
subst 10408 10410 10389 10416 10438
= 10383 1554
= 1773 10419
spec 66 599 3390
spec 10441 1 10442
refl 2538
law 10444
subst 10440 1554 7390 10443 10445
subst 10406 7396 10389 10439 10446
refl 10400
law 10448
subst 10405 2538 10389 10447 10449
+ 1 10383
= 10384 10451
= 7465 1
* 777 1058
* 5 142
* 810 10455
= 10456 1
* 1 7704
* 810 142
* 5 10459
= 10460 59
* 1 810
= 7780 10462
spec 66 777 3390
spec 10463 127 10464
refl 10458
law 10466
subst 10461 7704 10386 10465 10467
* 1 777
* 10469 127
* 1100 1
* 5 7780
= 10471 10472
spec 85 777 10414
spec 10473 127 10474
* 7706 127
* 10339 142
* 1 142
= 10477 10478
spec 10463 1 10464
refl 10476
law 10481
subst 10479 7706 10469 10480 10482
= 1 10477
* 10339 1
* 810 59
= 10485 10486
* 7528 1
* 1249 59
= 10488 10489
all 10490
spec 86 777 3390
spec 10491 1 10492
spec 10487 127 10493
subst 10484 10476 10454 10494 10482
subst 10457 10476 10470 10483 10495
subst 10457 10470 10458 10475 10496
subst 10457 10458 10387 10468 10497
= 7465 7780
= 1428 10478
spec 66 127 3390
spec 10500 1 10501
refl 2537
law 10503
subst 10499 341 1058 10502 10504
subst 10453 10454 10387 10498 10505
refl 2539
law 10507
subst 10452 2537 10387 10506 10508
subst 10385 10400 10390 10450 10509
refl 10397
law 10511
subst 10399 2539 10390 10510 10512
+ 1 10384
= 10392 10514
= 10391 1
* 0 7392
spec 49 7392 3390
= 10391 48
spec 10441 127 10442
refl 10381
law 10521
subst 10519 2530 7392 10520 10522
subst 10516 10517 0 10518 10523
refl 10382
law 10525
subst 10515 10381 0 10524 10526
subst 10394 10397 10395 10513 10527
subst 10394 10395 10390 10396 10528
subst 10393 10382 10390 10529 10526
subst 10385 10390 10382 10530 10510
= 2487 10383
imp 10532 89
all 10533
imp 10534 89
= 2487 7465
imp 10536 89
all 10537
imp 10538 89
= 10111 7541
imp 10540 89
all 10541
imp 10542 89
+ 7541 5
= 10111 10544
imp 10545 89
all 10546
imp 10547 89
imp 10123 10548
imp 10543 10549
spec 10331 2537 10332
spec 10550 2538 10551
= 10111 1249
imp 10553 89
all 10554
imp 10555 89
= 10111 7528
imp 10557 89
all 10558
imp 10559 89
imp 10556 10560
spec 10346 777 10347
spec 10561 341 10562
mp 2491 10563 3390
mp 10539 10552 10564
= 10111 606
imp 10566 89
all 10567
imp 10568 89
= 10111 10274
imp 10570 89
all 10571
imp 10572 89
imp 10569 10573
spec 10346 282 10347
spec 10574 1554 10575
mp 2510 10576 3390
mp 10535 10565 10577
subst 10123 2539 10382 10531 10578
subst 10379 0 5 10380 10579
subst 10123 2540 2535 10370 10580
mp 10281 10366 10581
mp 10223 10273 10582
intro 10583
dne 10584
mp 2545 10217 10585
intro 10586
spec 102 810 3390
subst 10123 0 5 10380 10588
mp 2549 10587 10589
intro 10590
= 0 69
= 319 436
imp 10593 89
all 10594
imp 10595 89
= 0 1
imp 10597 89
imp 332 10598
spec 204 0 3390
spec 10599 69 10600
= 319 2186
imp 10602 89
all 10603
imp 10604 89
imp 332 10605
imp 447 10606
spec 339 17 3390
spec 10607 5 10608
= 0 17
imp 10610 89
= 2 127
imp 10612 89
all 10613
imp 10614 89
imp 10598 332
imp 112 10616
spec 225 0 3390
spec 10617 17 10618
spec 112 17 3390
mp 10615 10619 10620
refl 0
law 10622
subst 206 0 17 3390 10623
mp 1233 3390 10624
intro 10625
mp 10611 10621 10626
mp 580 10609 10627
= 0 5
imp 10629 89
= 2 17
imp 10631 89
all 10632
imp 10633 89
spec 10617 5 10618
spec 112 5 3390
mp 10634 10635 10636
subst 206 0 5 3390 10623
mp 1415 3390 10638
intro 10639
mp 10630 10637 10640
mp 328 10628 10641
mp 10596 10601 10642
= 1 436
refl 69
law 10645
subst 10644 69 0 3390 10646
mp 10592 10643 10647
intro 10648
dne 10649
mp 1415 10591 10650
mp 2560 3390 10651
intro 10652
* 17 10218
= 2487 10654
imp 10655 89
all 10656
imp 10657 89
imp 2549 89
imp 10119 89
= 10111 163
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
imp 10124 10665
imp 10660 10666
imp 10104 10667
spec 10248 5 10249
spec 10668 2530 10669
mp 2486 10670 3390
mp 10659 10671 3390
mp 10228 10672 10272
+ 10654 10384
= 2487 10674
imp 10675 89
all 10676
imp 10677 89
= 2487 10384
imp 10679 89
all 10680
imp 10681 89
* 127 10286
+ 10683 5
= 10111 10684
imp 10685 89
all 10686
imp 10687 89
= 10111 10683
imp 10689 89
all 10690
imp 10691 89
imp 10688 10692
imp 10123 10693
spec 10305 2536 10306
spec 10694 2539 10695
mp 10682 10696 10578
* 599 10372
+ 10317 10698
+ 10371 10699
= 10111 10700
imp 10701 89
all 10702
imp 10703 89
subst 1909 17 0 3390 6961
+ 10381 2534
= 10276 1
* 127 606
* 1 10708
* 142 599
* 1 10710
+ 10709 10711
+ 10391 10276
= 1 10713
= 10713 1
+ 0 10712
spec 3 10712 3390
+ 0 2534
+ 0 10276
= 10719 2
+ 10709 2533
* 142 777
* 5 10722
+ 10723 10275
+ 10723 1
= 10724 10725
= 10275 1
* 282 845
= 10728 1
* 10478 599
* 283 1
* 5 1283
= 10731 10732
spec 85 142 10414
spec 10733 599 10734
* 1428 599
* 2154 606
= 10737 10419
= 1283 10409
spec 66 142 3390
spec 10739 1 10740
refl 10736
law 10742
subst 10738 1428 10478 10741 10743
= 1 10737
* 2154 1
= 10746 7466
all 10429
spec 86 142 3390
spec 10748 1 10749
spec 10747 599 10750
subst 10745 10736 7391 10751 10743
subst 10729 10736 10730 10744 10752
subst 10729 10730 10711 10735 10753
= 10275 1283
refl 2533
law 10756
subst 10755 1554 7390 10443 10757
subst 10727 7391 10711 10754 10758
refl 10721
law 10760
subst 10726 2533 10711 10759 10761
+ 1 10275
= 10276 10763
= 7470 1
* 606 1058
* 777 10455
= 10767 1
* 1 7647
* 777 142
* 5 10770
= 10771 59
= 7706 10469
spec 66 606 3390
spec 10773 127 10774
refl 10769
law 10776
subst 10772 7647 10708 10775 10777
* 10419 127
* 1012 1
* 5 7706
= 10780 10781
spec 85 606 10414
spec 10782 127 10783
* 1773 127
* 10259 142
= 10786 10478
spec 10773 1 10774
refl 10785
law 10789
subst 10787 1773 10419 10788 10790
= 1 10786
* 10259 1
* 777 59
= 10793 10794
all 10487
spec 86 606 3390
spec 10796 1 10797
spec 10795 127 10798
subst 10792 10785 10766 10799 10790
subst 10768 10785 10779 10791 10800
subst 10768 10779 10769 10784 10801
subst 10768 10769 10709 10778 10802
= 7470 7706
refl 2532
law 10805
subst 10804 341 1058 10502 10806
subst 10765 10766 10709 10803 10807
refl 2534
law 10809
subst 10764 2532 10709 10808 10810
subst 10707 10721 10712 10762 10811
refl 10718
law 10813
subst 10720 2534 10712 10812 10814
+ 1 10276
= 10713 10816
refl 10706
law 10818
subst 10817 10381 0 10524 10819
subst 10715 10718 10716 10815 10820
subst 10715 10716 10712 10717 10821
subst 10714 10706 10712 10822 10819
subst 10707 10712 10706 10823 10812
subst 10123 2534 10706 10824 10365
subst 10704 0 17 10705 10825
subst 10123 2535 2540 3390 10826
mp 10678 10697 10827
mp 10658 10673 10828
intro 10829
dne 10830
mp 2549 10217 10831
intro 10832
subst 10123 0 17 10705 10588
mp 2545 10833 10834
mp 2560 3390 10835
intro 10836
mp 1234 10653 10837
intro 10838
dne 10839
intro 10840
mp 1684 3390 3390
intro 10842
intro 10843
mp 2528 3390 10844
intro 10845
dne 10846
mp 1684 10841 10847
intro 10848
mp 2526 3390 3390
intro 10850
intro 10851
mp 2528 3390 10852
intro 10853
dne 10854
mp 2526 10849 10855
intro 10856
mp 2529 10857 3390
intro 10858
mp 2519 3390 3390
intro 10860
intro 10861
mp 2521 3390 10862
intro 10863
dne 10864
mp 2519 10859 10865
intro 10866
mp 2514 3390 3390
intro 10868
intro 10869
mp 2521 3390 10870
intro 10871
dne 10872
mp 2514 10867 10873
intro 10874
mp 2522 3390 3390
intro 10876
intro 10877
mp 2524 3390 10878
intro 10879
dne 10880
mp 2522 10875 10881
intro 10882
mp 2510 3390 3390
intro 10884
intro 10885
mp 2524 3390 10886
intro 10887
dne 10888
mp 2510 10883 10889
intro 10890
mp 2525 10891 3390
intro 10892
mp 2500 3390 3390
intro 10894
intro 10895
mp 2502 3390 10896
intro 10897
dne 10898
mp 2500 10893 10899
intro 10900
mp 2495 3390 3390
intro 10902
intro 10903
mp 2502 3390 10904
intro 10905
dne 10906
mp 2495 10901 10907
intro 10908
mp 2503 3390 3390
intro 10910
intro 10911
mp 2505 3390 10912
intro 10913
dne 10914
mp 2503 10909 10915
intro 10916
mp 2491 3390 3390
intro 10918
intro 10919
mp 2505 3390 10920
intro 10921
dne 10922
mp 2491 10917 10923
intro 10924
mp 2506 10925 3390
intro 10926
intro 10927
intro 10928
intro 10929
intro 10930
gen 10931
gen 10932
gen 10933
gen 10934
gen 10935
gen 10936
gen 10937
gen 10938
gen 10939
gen 10940
mp 2575 10087 10941
intro 10942
imp 349 931
imp 931 349
imp 10945 89
imp 10944 10946
imp 584 2437
all 10948
imp 455 980
imp 371 10950
all 10951
= 59 161
imp 10953 89
all 10954
imp 10955 89
imp 10956 371
imp 371 10956
imp 10958 89
imp 10957 10959
imp 10960 89
imp 10952 10961
all 10962
spec 2462 5 3390
spec 10963 1 10964
spec 2460 17 10965
mp 1632 3390 3390
intro 10967
intro 10968
mp 1634 3390 10969
intro 10970
dne 10971
spec 1631 1 10972
mp 584 10973 3390
mp 1628 10974 3390
subst 584 1 127 10975 3390
mp 1660 3390 10976
intro 10977
dne 10978
intro 10979
intro 10980
gen 10981
mp 10949 10966 10982
mp 10944 3390 3390
intro 10984
intro 10985
mp 10947 10983 10986
intro 10987
dne 10988
mp 349 10989 3390
mp 931 3390 10990
intro 10991
intro 10992
intro 10993
intro 10994
gen 10995
gen 10996
gen 10997
mp 2471 10943 10998
intro 10999
imp 2407 371
imp 371 2407
imp 11002 89
imp 11001 11003
* 127 142
= 59 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 503
imp 503 11009
imp 11011 89
imp 11010 11012
imp 11013 89
imp 10952 11014
imp 10956 584
imp 584 10956
imp 11017 89
imp 11016 11018
imp 11019 89
imp 2439 11020
all 11021
spec 2451 5 3390
spec 11022 17 11023
spec 11015 1 11024
mp 2454 11025 3390
mp 11001 3390 3390
intro 11027
intro 11028
mp 11004 11026 11029
intro 11030
dne 11031
* 5 17
= 341 1058
spec 66 17 3390
spec 11034 5 11035
subst 927 69 11033 11036 3390
mp 2407 11032 11037
intro 11038
mp 2455 3390 11039
subst 10644 69 11033 11036 10646
= 70 127
imp 11042 89
all 11043
imp 11044 89
= 70 163
imp 11046 89
all 11047
imp 11048 89
imp 11045 11049
spec 352 1 3390
spec 351 5 11051
spec 11050 17 11052
mp 371 11053 3390
subst 927 11033 69 11041 11054
intro 11055
mp 2456 11040 11056
intro 11057
intro 11058
gen 11059
gen 11060
gen 11061
mp 2463 11000 11062
intro 11063
* 17 51
spec 53 17 3390
= 59 163
imp 11067 89
all 11068
imp 11069 89
imp 503 2034
imp 371 11071
all 11072
imp 11073 89
imp 2424 11074
imp 11075 89
imp 11076 89
imp 97 11077
imp 11078 89
= 55 127
imp 11080 89
all 11081
imp 11082 89
imp 584 2034
imp 503 11084
all 11085
imp 11086 89
imp 11083 11087
imp 11088 89
imp 11089 89
imp 2424 11090
imp 11091 89
= 59 1708
imp 11093 89
all 11094
imp 11095 89
* 142 51
= 59 11097
imp 11098 89
all 11099
imp 11100 89
imp 11096 11101
imp 10956 11102
imp 11092 11103
= 55 142
imp 11105 89
all 11106
imp 11107 89
imp 455 2034
imp 584 11109
all 11110
imp 11111 89
imp 11108 11112
imp 11113 89
imp 11114 89
imp 11083 11115
imp 11116 89
= 59 11065
imp 11118 89
all 11119
imp 11120 89
imp 2402 11121
imp 2407 11122
imp 11117 11123
all 11124
imp 2383 584
imp 455 11126
all 11127
imp 11128 89
imp 2375 11129
imp 11130 89
imp 11131 89
imp 2379 11132
imp 11133 89
imp 2397 2407
imp 2402 11135
imp 11134 11136
all 11137
all 11138
spec 2414 1 3390
spec 2413 5 11140
spec 11139 51 11141
spec 11125 17 11142
spec 11104 1 11143
spec 2435 1 3390
spec 2434 5 11145
mp 2439 11146 3390
mp 11079 11144 11147
= 1379 70
spec 11068 17 3390
= 1 163
spec 11034 1 11035
refl 70
law 11153
subst 11151 70 1379 11152 11154
mp 11149 11150 11155
intro 11156
mp 11070 11148 11157
mp 2443 11158 3390
subst 927 11065 17 11066 11159
intro 11160
mp 2444 3390 11161
= 70 142
imp 11163 89
all 11164
imp 11165 89
= 70 2186
imp 11167 89
all 11168
imp 11169 89
imp 11166 11170
spec 351 17 11051
spec 11171 5 11172
mp 503 11173 3390
intro 11174
mp 2445 11162 11175
intro 11176
intro 11177
gen 11178
gen 11179
gen 11180
mp 2452 11064 11181
intro 11182
spec 97 5 3390
mp 2424 3390 11184
spec 97 1 3390
mp 97 3390 11186
spec 2417 1 3390
spec 2416 51 11188
spec 10948 1 3390
mp 503 11190 3390
mp 371 11191 3390
mp 980 11189 11192
intro 11193
intro 11194
gen 11195
mp 2427 11187 11196
intro 11197
mp 2430 11185 11198
intro 11199
intro 11200
gen 11201
gen 11202
mp 2436 11183 11203
intro 11204
spec 92 5 3390
subst 931 5 1 3390 11206
intro 11207
gen 11208
gen 11209
mp 2418 11205 11210
intro 11211
= 59 7392
imp 11213 89
all 11214
imp 11215 89
= 59 884
imp 11217 89
all 11218
imp 11219 89
* 142 606
= 59 11221
imp 11222 89
all 11223
imp 11224 89
= 59 10710
imp 11226 89
all 11227
imp 11228 89
imp 11229 371
imp 11225 11230
all 11231
imp 11232 89
imp 11220 11233
imp 11234 89
imp 11235 89
imp 11216 11236
imp 11237 89
imp 11238 89
all 11239
* 282 777
= 59 11241
imp 11242 89
all 11243
imp 11244 89
imp 11245 2110
all 11246
imp 11247 89
imp 371 11248
imp 11249 89
imp 11250 89
imp 11225 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
* 5 127
spec 2366 10455 3390
spec 11256 11257 11258
= 70 11005
imp 11260 89
all 11261
imp 11262 89
= 341 884
imp 11264 89
all 11265
imp 11266 89
= 341 7392
imp 11268 89
all 11269
imp 11270 89
mp 11235 3390 3390
intro 11272
intro 11273
mp 11237 3390 11274
intro 11275
dne 11276
mp 11232 3390 3390
intro 11278
intro 11279
mp 11234 11277 11280
intro 11281
dne 11282
spec 11231 17 11283
= 2393 2393
spec 11269 282 3390
refl 2393
law 11287
mp 11285 11286 11288
intro 11289
mp 11271 11284 11290
= 2398 2398
spec 11265 142 3390
refl 2398
law 11294
mp 11292 11293 11295
intro 11296
mp 11267 11291 11297
* 142 282
= 341 11299
imp 11300 89
all 11301
imp 11302 89
= 70 11299
imp 11304 89
all 11305
imp 11306 89
imp 931 1432
imp 1660 11308
imp 927 1287
imp 1391 11310
all 11311
spec 935 17 3390
spec 11312 5 11313
spec 11309 11005 11314
= 341 10710
imp 11316 89
all 11317
imp 11318 89
= 341 11221
imp 11320 89
all 11321
imp 11322 89
* 282 606
= 59 11324
imp 11325 89
all 11326
imp 11327 89
imp 11328 503
imp 11245 11329
= 70 10710
imp 11331 89
all 11332
imp 11333 89
all 11330
imp 11335 89
imp 11334 11336
= 70 11221
imp 11338 89
all 11339
imp 11340 89
imp 11337 89
imp 11342 89
imp 11341 11343
mp 11342 3390 3390
intro 11345
intro 11346
mp 11344 3390 11347
intro 11348
dne 11349
mp 11335 3390 3390
intro 11351
intro 11352
mp 11337 11350 11353
intro 11354
dne 11355
spec 11330 17 11356
mp 11323 11357 3390
mp 11319 11358 3390
mp 345 11315 11359
= 59 10388
imp 11361 89
all 11362
imp 11363 89
* 7540 1
= 11365 2154
imp 11366 89
all 11367
imp 11368 89
imp 927 11369
* 599 17
* 11371 1
= 11372 10356
imp 11373 89
all 11374
imp 11375 89
imp 927 11376
all 11377
spec 2370 127 3390
spec 11378 1 11379
spec 11370 142 11380
imp 1700 2383
imp 7383 11382
= 1283 599
imp 11384 89
all 11385
imp 11386 89
all 11383
imp 11388 89
imp 11387 11389
= 1283 606
imp 11391 89
all 11392
imp 11393 89
imp 11390 89
imp 11395 89
imp 11394 11396
mp 11395 3390 3390
intro 11398
intro 11399
mp 11397 3390 11400
intro 11401
dne 11402
mp 11388 3390 3390
intro 11404
intro 11405
mp 11390 11403 11406
intro 11407
dne 11408
spec 11383 1 11409
* 2186 1
= 11411 11221
imp 11412 89
all 11413
imp 11414 89
imp 11369 927
imp 1553 11416
= 282 0
imp 11418 89
imp 11376 927
imp 11419 11420
all 11421
spec 1243 127 3390
spec 11422 1 11423
spec 11417 599 11424
mp 1387 11425 3390
= 1 2186
refl 341
law 11428
subst 11427 341 5 3390 11429
mp 11341 3390 3390
intro 11431
intro 11432
mp 11344 3390 11433
intro 11434
dne 11435
subst 11245 5 341 11430 11436
mp 11415 11426 11437
mp 1700 11410 11438
= 11411 10710
imp 11440 89
all 11441
imp 11442 89
spec 11417 282 11424
mp 1387 11444 3390
mp 11334 3390 3390
intro 11446
intro 11447
mp 11337 11350 11448
intro 11449
dne 11450
subst 11328 5 341 11430 11451
mp 11443 11445 11452
mp 2383 11439 11453
mp 455 11381 11454
subst 11364 341 5 3390 11455
mp 11307 11360 11456
mp 11303 3390 11457
intro 11458
gen 11459
mp 930 11298 11460
intro 11461
dne 11462
mp 11263 3390 11463
intro 11464
gen 11465
mp 11240 11259 11466
intro 11467
dne 11468
mp 2407 3390 11469
intro 11470
= 1 2403
= 1058 0
spec 49 17 3390
subst 11473 0 5 10380 11474
refl 11033
law 11476
subst 11472 11033 0 11475 11477
spec 102 1 3390
subst 927 0 11033 11478 11479
mp 2407 3390 11480
intro 11481
mp 1916 11471 11482
intro 11483
dne 11484
intro 11485
intro 11486
intro 11487
gen 11488
gen 11489
gen 11490
gen 11491
gen 11492
mp 2415 11212 11493
intro 11494
* 1708 1
= 11496 161
imp 11497 89
all 11498
imp 11499 89
spec 11498 1 3390
* 1708 5
= 11502 1
* 127 70
* 142 163
= 11505 1428
refl 11504
law 11507
subst 11506 70 5 3390 11508
* 1 2403
= 1 11505
= 11505 1
* 127 1379
* 142 11257
= 11514 1
* 1 436
* 5 1708
= 11517 59
spec 10500 17 10501
refl 11516
law 11520
subst 11518 436 2403 11519 11521
* 1058 17
* 10455 1
* 5 1428
= 11524 11525
spec 85 127 10414
spec 11526 17 11527
* 341 17
* 2186 127
= 11530 1058
refl 11529
law 11532
subst 11531 341 1058 10502 11533
= 1 11530
* 142 59
= 11411 11536
all 10747
spec 86 127 3390
spec 11538 1 11539
spec 11537 17 11540
subst 11535 11529 11513 11541 11533
subst 11515 11529 11523 11534 11542
subst 11515 11523 11516 11528 11543
subst 11515 11516 11510 11522 11544
subst 11506 70 1379 11152 11508
subst 11512 11513 11510 11545 11546
subst 11511 11504 11510 11547 11508
* 2403 1
* 11005 5
= 11550 1
* 17 1058
* 127 10455
= 11553 1
* 1379 127
* 11257 1
* 5 341
= 11556 11557
spec 85 17 10414
spec 11558 127 11559
* 70 127
* 163 142
= 11562 10478
refl 11561
law 11564
subst 11563 70 1379 11152 11565
= 1 11562
* 163 1
* 127 59
= 11568 11569
all 11537
spec 86 17 3390
spec 11571 1 11572
spec 11570 127 11573
subst 11567 11561 11552 11574 11565
subst 11554 11561 11555 11566 11575
subst 11554 11555 11510 11560 11576
* 17 341
* 127 2186
= 11579 341
refl 11578
law 11581
subst 11580 341 1058 10502 11582
* 11005 1
= 11584 7472
spec 11571 127 11572
spec 11585 1 11586
subst 11551 11578 11552 11583 11587
subst 11551 11552 11510 11577 11588
= 11502 64
refl 1235
law 11591
subst 11590 436 2403 11519 11592
subst 11503 11549 11510 11589 11593
subst 11503 11510 11504 11548 11594
subst 11503 11504 163 11509 11595
mp 1236 11501 11596
intro 11597
mp 11500 3390 11598
intro 11599
gen 11600
mp 926 3390 11601
intro 11602
dne 11603
intro 11604
gen 11605
gen 11606
gen 11607
mp 2371 11495 11608
intro 11609
= 25 17
imp 11611 89
all 11612
imp 11613 89
= 128 127
imp 11615 89
all 11616
imp 11617 89
imp 455 2110
all 11619
imp 11620 89
imp 371 11621
imp 11622 89
imp 11623 89
imp 584 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 11618 11629
= 25 142
imp 11631 89
all 11632
imp 11633 89
imp 11634 2361
all 11635
spec 2364 5 3390
spec 11636 5 11637
spec 11630 1 11638
spec 107 5 3390
mp 11614 11639 11640
gen 11641
gen 11642
mp 2367 11610 11643
intro 11644
= 25 386
imp 11646 89
all 11647
imp 11648 89
imp 11649 2361
all 11650
all 11651
imp 2364 11652
all 11653
= 25 0
imp 11655 89
all 11656
imp 11657 89
imp 11658 2361
all 11659
all 11660
ind 2364
imp 503 2049
all 11663
imp 11664 89
imp 92 11665
imp 11666 89
imp 11667 89
imp 371 11668
imp 11669 89
spec 2359 1 3390
= 70 17
imp 11672 89
all 11673
imp 11674 89
imp 503 503
imp 371 11676
all 11677
imp 11678 89
imp 11675 11679
imp 11680 89
imp 11681 89
imp 927 11682
imp 11683 89
spec 2047 5 3390
mp 11658 11685 3390
subst 2091 5 0 11686 6810
spec 2057 1 3390
subst 11684 0 5 11687 11688
mp 11670 11671 11689
intro 11690
intro 11691
gen 11692
gen 11693
mp 11661 11662 11694
imp 1233 2024
= 2074 17
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 510 11701
imp 11702 89
imp 580 11703
imp 11704 89
imp 11696 11705
imp 11706 89
imp 11707 89
all 11708
spec 2108 1 3390
spec 2107 5 11710
imp 2352 89
all 11712
imp 11713 89
imp 2234 89
all 11715
= 25 282
imp 11717 89
all 11718
imp 11719 89
imp 11720 2361
= 25 599
imp 11722 89
all 11723
imp 11724 89
imp 11725 2361
all 11726
spec 11727 1 3390
spec 11721 17 11728
= 7 648
imp 11730 89
all 11731
imp 11732 89
spec 355 1 3390
spec 354 127 11734
= 128 648
imp 11736 89
all 11737
imp 11738 89
imp 722 201
imp 2332 11740
= 752 17
imp 11742 89
all 11743
imp 11744 89
= 752 5
imp 11746 89
all 11747
imp 11748 89
imp 123 11749
imp 11745 11750
all 11751
spec 140 208 3390
spec 11752 17 11753
spec 11741 386 11754
mp 11704 3390 3390
intro 11756
intro 11757
mp 11706 3390 11758
intro 11759
dne 11760
mp 580 11761 10627
mp 510 3390 3390
intro 11763
intro 11764
mp 11702 11762 11765
intro 11766
dne 11767
mp 510 11755 11768
mp 11739 11769 3390
mp 11733 11735 11770
mp 451 11729 11771
imp 2383 2218
all 11773
imp 11774 89
imp 584 11775
imp 11776 89
imp 11777 89
imp 455 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
spec 11781 1 3390
= 17 127
imp 1509 11785
= 319 282
imp 11787 89
all 11788
imp 11789 89
+ 1283 127
= 11791 142
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 2275 11796
imp 11797 89
imp 11790 11798
imp 11799 89
imp 11786 11800
imp 11801 89
imp 2383 371
imp 584 11803
all 11804
imp 11805 89
imp 455 11806
imp 11807 89
imp 11808 89
imp 503 11809
imp 11810 89
imp 11811 11780
imp 11802 11812
= 5 142
imp 11418 11814
= 319 599
imp 11816 89
all 11817
imp 11818 89
+ 1554 17
= 11820 282
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
imp 770 11825
imp 11826 89
imp 11819 11827
imp 11828 89
imp 11815 11829
imp 11830 89
imp 1700 371
imp 503 11832
all 11833
imp 11834 89
imp 2383 11835
imp 11836 89
imp 11837 89
imp 371 11838
imp 11839 89
imp 1700 11803
all 11841
imp 11842 89
imp 455 11843
imp 11844 89
imp 11845 89
imp 2383 11846
imp 11847 89
imp 11840 11848
imp 11831 11849
all 11850
= 599 0
imp 11852 2327
= 319 606
imp 11854 89
all 11855
imp 11856 89
+ 1773 17
= 11858 127
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
imp 1011 11863
imp 11864 89
imp 11857 11865
imp 11866 89
imp 11853 11867
imp 11868 89
imp 7383 371
imp 503 11870
all 11871
imp 11872 89
imp 1700 11873
imp 11874 89
imp 11875 89
imp 371 11876
imp 11877 89
imp 7383 2119
all 11879
imp 11880 89
imp 503 11881
imp 11882 89
imp 11883 89
imp 1700 11884
imp 11885 89
imp 11878 11886
imp 11869 11887
all 11888
all 11889
spec 2357 127 3390
spec 11890 17 11891
spec 11851 5 11892
spec 11813 1 11893
mp 2344 11894 3390
mp 2234 11895 3390
mp 2352 11784 11896
intro 11897
mp 11783 3390 11898
intro 11899
gen 11900
mp 11716 11772 11901
intro 11902
dne 11903
mp 11714 3390 11904
intro 11905
gen 11906
mp 11709 11711 11907
intro 11908
dne 11909
mp 2361 3390 11910
intro 11911
subst 11684 0 5 10380 11688
mp 11670 11671 11913
intro 11914
mp 2361 3390 11915
intro 11916
mp 1916 11912 11917
intro 11918
dne 11919
intro 11920
gen 11921
gen 11922
intro 11923
gen 11924
mp 11654 11695 11925
mp 2365 11645 11926
intro 11927
imp 455 11803
all 11929
imp 11930 89
imp 455 11931
imp 11932 89
imp 11933 89
imp 584 11934
imp 11935 89
imp 11936 11780
imp 2383 2110
all 11938
imp 11939 89
imp 371 11940
imp 11941 89
imp 11942 89
imp 455 11943
imp 11944 89
imp 503 11803
all 11946
imp 11947 89
imp 455 11948
imp 11949 89
imp 11950 89
imp 371 11951
imp 11952 89
imp 11945 11953
all 11954
spec 2130 17 3390
spec 11955 127 11956
spec 11937 1 11957
+ 142 1283
= 2164 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
+ 142 10356
+ 282 1554
= 11967 11968
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11811 11936
imp 11975 11976
+ 282 10274
+ 127 1773
= 11978 11979
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 455 11832
all 11987
imp 11988 89
imp 2383 11989
imp 11990 89
imp 11991 89
imp 584 11992
imp 11993 89
imp 11994 11840
imp 11986 11995
all 11996
+ 142 10259
+ 127 7706
= 11998 11999
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 584 11870
all 12007
imp 12008 89
imp 1700 12009
imp 12010 89
imp 12011 89
imp 503 12012
imp 12013 89
imp 12014 11878
imp 12006 12015
all 12016
all 12017
spec 2239 127 3390
spec 12018 5 12019
spec 11997 17 12020
spec 11977 1 12021
imp 1509 1909
+ 1283 5
= 12024 142
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
imp 2284 12029
imp 12030 89
imp 11790 12031
imp 12032 89
imp 12023 12033
imp 12034 89
+ 17 10356
= 12036 11968
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
imp 12035 12043
imp 1415 1629
= 2093 282
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
imp 466 12050
imp 12051 89
imp 328 12052
imp 12053 89
imp 12045 12054
imp 12055 89
+ 599 341
= 2142 12057
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12056 12064
all 12065
spec 2325 17 3390
spec 12066 127 12067
spec 12044 5 12068
mp 2344 12069 3390
mp 11966 12022 12070
mp 2234 12071 3390
mp 2226 11958 12072
intro 12073
intro 12074
gen 12075
gen 12076
gen 12077
gen 12078
mp 2358 11928 12079
intro 12080
imp 1233 206
+ 163 1
= 12083 142
imp 12084 89
imp 2244 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 580 12090
imp 12091 89
imp 12082 12092
imp 12093 89
imp 12094 89
all 12095
= 2059 282
imp 12097 89
imp 510 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 328 12103
imp 12104 89
imp 2262 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
spec 2270 17 3390
spec 12110 5 12111
+ 282 1428
= 2187 12113
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
spec 12118 1 3390
+ 5 70
* 17 0
+ 127 12123
= 12122 12124
spec 2317 0 3390
= 2142 1
+ 163 17
= 12128 1
* 127 0
+ 142 12130
= 1 12131
= 12131 1
= 12131 143
mul0 17
law 12135
refl 12124
law 12137
subst 12134 12123 0 12136 12138
subst 12133 6424 127 6646 12139
subst 12132 12124 127 12140 12138
= 5 127
imp 1233 12142
+ 341 17
= 12144 142
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 827 12149
imp 12150 89
imp 580 12151
imp 12152 89
imp 12143 12153
imp 12154 89
= 162 282
imp 12156 89
imp 2284 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 447 12162
imp 12163 89
imp 1794 12164
imp 12165 89
imp 1350 1629
+ 1428 5
= 12168 282
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 2244 12173
imp 12174 89
imp 447 12175
imp 12176 89
imp 12167 12177
imp 12178 89
imp 12179 12084
imp 12166 12180
= 7 599
imp 12182 89
all 12183
imp 12184 89
+ 7540 1
= 12186 599
imp 12187 89
imp 12185 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 11790 12193
imp 12194 89
imp 1572 12195
imp 12196 89
= 1 282
imp 1509 12198
= 12024 599
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 2284 12204
imp 12205 89
imp 11790 12206
imp 12207 89
imp 12199 12208
imp 12209 89
imp 12210 2286
imp 12197 12211
all 12212
= 2245 606
imp 12214 89
imp 2244 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 580 12220
imp 12221 89
imp 1417 12222
imp 12223 89
imp 1233 1701
= 2074 606
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 510 12230
imp 12231 89
imp 580 12232
imp 12233 89
imp 12225 12234
imp 12235 89
= 2059 599
imp 12236 12237
imp 12224 12238
all 12239
all 12240
spec 2313 127 3390
spec 12241 17 12242
spec 12213 1 12243
spec 12181 5 12244
mp 12094 12245 3390
mp 12155 12246 3390
subst 12129 127 12124 12141 12247
+ 1379 5
= 1 12128
= 12128 42
refl 2093
law 12252
subst 12251 70 1379 11152 12253
subst 12250 2093 12249 12254 12253
+ 5 1379
= 25 42
spec 15 5 3390
spec 12257 1379 12258
= 2142 25
refl 12122
law 12261
subst 12260 70 1379 11152 12262
subst 12127 12256 12249 12259 12263
subst 12127 12249 2093 12255 12264
subst 12127 2093 12124 12248 12265
mp 12125 12126 12266
intro 12267
mp 2319 12121 12268
intro 12269
mp 12120 3390 12270
intro 12271
gen 12272
mp 12096 12112 12273
intro 12274
dne 12275
intro 12276
gen 12277
gen 12278
gen 12279
mp 2326 12081 12280
intro 12281
+ 1708 1
= 12283 282
imp 12284 89
imp 2284 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 447 12290
imp 12291 89
imp 1351 12292
imp 12293 89
imp 12179 2249
imp 12294 12295
imp 447 12296
imp 12210 2289
imp 12197 12298
imp 11790 12299
all 12300
imp 12237 89
imp 510 12302
imp 12303 89
imp 12236 12304
imp 12224 12305
imp 580 12306
all 12307
all 12308
spec 2307 127 3390
spec 12309 17 12310
spec 12301 5 12311
spec 12297 1 12312
mp 580 12313 10627
mp 2256 12314 3390
mp 2085 12315 3390
mp 2060 3390 3390
intro 12317
intro 12318
mp 2062 12316 12319
intro 12320
dne 12321
mp 2060 3390 12322
intro 12323
= 532 1
mp 2073 3390 3390
intro 12326
intro 12327
mp 2084 3390 12328
intro 12329
dne 12330
mp 1233 12331 3390
spec 3 1 3390
= 532 13
= 436 1
* 0 5
spec 49 5 3390
= 436 1379
subst 12338 17 0 3390 10646
subst 12335 12336 0 12337 12339
refl 2059
law 12341
subst 12334 69 0 12340 12342
subst 12325 2 1 12333 12343
subst 12325 1 127 12332 12344
mp 2060 3390 12345
intro 12346
mp 1234 12324 12347
intro 12348
dne 12349
intro 12350
intro 12351
gen 12352
gen 12353
gen 12354
gen 12355
mp 2314 12282 12356
intro 12357
mp 2253 3390 3390
intro 12359
intro 12360
mp 2255 3390 12361
intro 12362
dne 12363
mp 580 12364 3390
= 532 142
imp 12366 89
imp 2332 12367
imp 12368 89
= 2333 282
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
imp 2332 12374
imp 12375 89
imp 2275 12371
imp 12377 89
* 282 142
+ 12379 1
= 12380 599
imp 12381 89
imp 12185 12382
imp 12383 89
imp 2327 89
imp 6857 12385
+ 1708 5
= 12387 282
imp 12388 89
imp 598 12389
imp 12390 89
= 752 599
imp 12392 89
all 12393
imp 12394 89
+ 12379 17
= 12396 599
imp 12397 89
imp 12395 12398
imp 12399 89
+ 2154 1
= 12401 599
imp 12402 89
imp 12185 12403
imp 12404 89
= 142 5
imp 12406 2291
imp 12407 89
imp 12405 12408
imp 12400 12409
= 649 606
imp 12411 89
all 12412
imp 12413 89
* 599 282
+ 12415 127
= 12416 606
imp 12417 89
imp 12414 12418
imp 12419 89
= 7 606
imp 12421 89
all 12422
imp 12423 89
+ 10356 1
= 12425 606
imp 12426 89
imp 12424 12427
imp 12428 89
= 282 5
imp 6857 89
imp 12430 12431
imp 12432 89
imp 12429 12433
imp 12420 12434
all 12435
= 752 777
imp 12437 89
all 12438
imp 12439 89
* 606 599
+ 12441 17
= 12442 777
imp 12443 89
imp 12440 12444
imp 12445 89
= 7 777
imp 12447 89
all 12448
imp 12449 89
+ 10274 1
= 12451 777
imp 12452 89
imp 12450 12453
imp 12454 89
= 599 5
imp 12456 2291
imp 12457 89
imp 12455 12458
imp 12446 12459
all 12460
all 12461
= 752 810
imp 12463 89
all 12464
imp 12465 89
+ 7704 17
= 12467 810
imp 12468 89
imp 12466 12469
imp 12470 89
= 7 810
imp 12472 89
all 12473
imp 12474 89
+ 10259 1
= 12476 810
imp 12477 89
imp 12475 12478
imp 12479 89
imp 12480 2293
imp 12471 12481
all 12482
all 12483
all 12484
= 2276 1249
imp 12486 89
imp 2275 12487
imp 12488 89
= 2285 1249
imp 12490 89
imp 2284 12491
imp 12492 89
imp 12493 2293
imp 12489 12494
all 12495
all 12496
all 12497
all 12498
spec 2300 282 3390
spec 12499 142 12500
spec 12485 127 12501
spec 12462 5 12502
spec 12436 1 12503
spec 12410 17 12504
mp 12391 12505 3390
mp 12378 12506 3390
mp 2327 3390 3390
intro 12508
intro 12509
mp 12386 12507 12510
intro 12511
dne 12512
subst 12384 5 17 12513 3390
intro 12514
mp 2275 3390 3390
mp 12370 12516 3390
intro 12517
mp 12378 12515 12518
mp 2280 3390 12519
intro 12520
gen 12521
mp 12372 3390 12522
intro 12523
dne 12524
intro 12525
mp 12373 3390 3390
intro 12527
intro 12528
mp 12375 3390 12529
intro 12530
dne 12531
mp 12373 12526 12532
intro 12533
mp 2332 3390 3390
intro 12535
intro 12536
mp 12375 3390 12537
intro 12538
dne 12539
mp 2332 12534 12540
intro 12541
imp 1350 11814
imp 447 12376
imp 12544 89
imp 12543 12545
mp 12544 3390 3390
intro 12547
intro 12548
mp 12546 3390 12549
intro 12550
dne 12551
mp 447 12552 3390
mp 12376 12542 12553
intro 12554
mp 2246 3390 3390
intro 12556
intro 12557
mp 2248 3390 12558
intro 12559
dne 12560
mp 2246 12555 12561
intro 12562
mp 2244 3390 3390
intro 12564
intro 12565
mp 2248 3390 12566
intro 12567
dne 12568
mp 2244 12563 12569
intro 12570
mp 2249 12571 3390
mp 12369 3390 12572
intro 12573
gen 12574
mp 2251 12365 12575
intro 12576
dne 12577
intro 12578
intro 12579
intro 12580
gen 12581
gen 12582
gen 12583
gen 12584
mp 2308 12358 12585
intro 12586
= 282 208
imp 12588 89
all 12589
spec 425 142 3390
= 319 386
imp 12592 89
all 12593
imp 12594 89
= 319 648
imp 12596 89
all 12597
imp 12598 89
= 649 5
imp 12600 89
all 12601
imp 12602 89
imp 12603 332
imp 12599 12604
imp 123 332
imp 328 12606
all 12607
spec 140 51 3390
spec 12608 183 12609
spec 12605 142 12610
imp 112 323
spec 190 0 3390
spec 12612 17 12613
mp 10615 12614 10620
mp 12595 12611 12615
intro 12516
intro 12617
mp 2279 3390 12618
intro 12619
dne 12620
mp 2275 12616 12621
mp 11790 12591 12622
= 142 17
imp 1610 89
imp 12624 12625
imp 12626 89
= 649 6
imp 12628 89
all 12629
imp 12630 89
* 208 142
+ 12632 127
= 12633 599
imp 12634 89
imp 12631 12635
imp 12636 89
* 208 17
+ 12638 5
= 12639 599
imp 12640 89
imp 188 12641
imp 12642 89
= 128 282
imp 12644 89
all 12645
imp 12646 89
= 1344 127
imp 12648 89
all 12649
imp 12650 89
= 1503 5
imp 12652 89
all 12653
imp 12654 89
= 8 599
imp 12656 89
all 12657
imp 12658 89
= 282 1
imp 12659 12660
imp 12655 12661
spec 229 142 3390
spec 12662 17 12663
= 752 183
imp 12665 89
all 12666
imp 12667 89
* 6 127
+ 12669 17
= 12670 606
+ 58 142
= 12672 606
imp 12673 451
imp 12671 12674
imp 12668 12675
= 649 386
imp 12677 89
all 12678
imp 12679 89
* 183 5
+ 12681 127
= 12682 777
* 183 1
+ 12684 282
= 12685 777
imp 12686 219
imp 12683 12687
imp 12680 12688
all 12689
= 2796 648
imp 12691 89
all 12692
imp 12693 89
* 386 5
+ 12695 142
= 12696 810
= 674 810
imp 12698 219
imp 12697 12699
imp 12694 12700
all 12701
all 12702
= 656 1249
= 659 1249
imp 12705 219
imp 12704 12706
imp 654 12707
all 12708
all 12709
all 12710
= 656 1511
= 659 1511
imp 12713 219
imp 12712 12714
imp 654 12715
all 12716
all 12717
all 12718
all 12719
spec 668 599 3390
spec 12720 1 12721
spec 12711 5 12722
spec 12703 127 12723
spec 12690 17 12724
spec 12676 142 12725
mp 188 12726 3390
mp 12640 12727 3390
mp 12634 12728 3390
mp 12651 12664 12729
= 2796 183
imp 12731 89
all 12732
imp 12733 89
* 6 282
+ 12735 142
= 12736 606
+ 58 17
= 12738 606
imp 12739 12659
imp 12737 12740
imp 12734 12741
= 2778 386
imp 12743 89
all 12744
imp 12745 89
+ 12681 282
= 12747 777
+ 12684 127
= 12749 777
imp 12750 219
imp 12748 12751
imp 12746 12752
all 12753
= 2762 648
imp 12755 89
all 12756
imp 12757 89
+ 12695 599
= 12759 810
imp 12760 12699
imp 12758 12761
all 12762
all 12763
spec 12711 127 12722
spec 12764 5 12765
spec 12754 142 12766
spec 12742 17 12767
mp 12631 12768 3390
mp 12634 12769 3390
mp 12640 12770 3390
mp 12647 12730 12771
mp 12624 3390 12772
+ 12632 5
= 12633 12774
+ 1 142
= 12776 42
imp 12777 12624
+ 1 282
= 12779 13
imp 12780 12430
all 12781
spec 46 127 3390
spec 12782 5 12783
spec 12778 12632 12784
= 12736 1
= 606 1
= 12670 12738
refl 142
law 12789
subst 12198 142 17 12772 12790
refl 12639
law 12792
subst 12788 17 142 12791 12793
= 1 12670
subst 12795 12639 599 3390 12793
subst 12787 12639 12774 12794 12796
subst 12786 599 12774 12797 3390
mp 12775 12785 12798
mp 1610 12773 12799
intro 12800
intro 12801
mp 12640 3390 3390
intro 12803
intro 12804
mp 12642 3390 12805
intro 12806
dne 12807
mp 12640 12802 12808
intro 12809
mp 188 3390 3390
intro 12811
intro 12812
mp 12642 3390 12813
intro 12814
dne 12815
mp 188 12810 12816
intro 12817
+ 1058 17
= 12819 606
imp 12820 89
imp 11749 12821
imp 12822 89
subst 12823 282 208 3390 3390
mp 12643 12818 12824
intro 12825
mp 12634 3390 3390
intro 12827
intro 12828
mp 12636 3390 12829
intro 12830
dne 12831
mp 12634 12826 12832
intro 12833
mp 12631 3390 3390
intro 12835
intro 12836
mp 12636 3390 12837
intro 12838
dne 12839
mp 12631 12834 12840
intro 12841
= 2796 5
imp 12843 89
all 12844
imp 12845 89
+ 10409 142
= 12847 606
imp 12848 89
imp 12846 12849
imp 12850 89
subst 12851 282 208 3390 3390
mp 12637 12842 12852
mp 12627 3390 12853
intro 12854
gen 12855
mp 12590 12623 12856
intro 12857
dne 12858
intro 12859
intro 12860
gen 12861
gen 12862
gen 12863
gen 12864
gen 12865
gen 12866
mp 2301 12587 12867
intro 12868
= 2059 142
imp 12870 89
imp 510 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 332 12879
spec 2071 5 3390
spec 12880 1 12881
spec 10617 1 10618
spec 112 1 3390
mp 112 12883 12884
subst 206 0 1 3390 10623
mp 206 3390 12886
intro 12887
mp 10598 12885 12888
mp 332 12882 12889
imp 12096 89
imp 1350 206
imp 2289 89
all 12893
imp 12894 89
imp 447 12895
imp 12896 89
imp 12892 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
spec 12900 5 3390
imp 2249 12294
imp 2289 12197
all 12905
imp 12304 12224
all 12907
all 12908
spec 2260 127 3390
spec 12909 17 12910
spec 12906 5 12911
spec 12904 1 12912
mp 2063 12913 3390
mp 2256 12903 12914
intro 12915
mp 12902 3390 12916
intro 12917
gen 12918
mp 2065 3390 12919
intro 12920
dne 12921
mp 12891 3390 12922
intro 12923
gen 12924
mp 2068 12890 12925
intro 12926
dne 12927
mp 2269 3390 12928
intro 12929
imp 206 1468
* 5 0
+ 12932 1
= 12933 17
imp 12934 89
imp 466 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 332 12940
imp 12941 89
imp 12931 12942
imp 12943 89
spec 2267 0 3390
intro 10623
mp 12931 3390 12946
spec 10599 1 10600
mp 332 12948 3390
subst 2024 1 0 3390 6655
mp 10597 12949 12950
intro 12951
dne 12952
intro 12953
mp 12941 12947 12954
intro 12955
mp 12944 12945 12956
intro 12957
mp 2269 3390 12958
intro 12959
mp 207 12930 12960
intro 12961
dne 12962
gen 12963
gen 12964
mp 2271 12869 12965
intro 12966
spec 10599 17 10600
= 319 183
imp 12969 89
all 12970
imp 12971 89
imp 201 332
imp 12972 12973
spec 12608 208 12609
spec 12974 17 12975
spec 12612 1 12613
mp 112 12977 12884
mp 323 12976 12978
mp 2062 3390 11765
intro 12980
dne 12981
mp 510 12979 12982
mp 580 12968 12983
mp 10610 12984 10705
intro 12985
dne 12986
intro 12987
mp 1417 3390 12988
spec 2250 1 3390
mp 2063 12990 3390
intro 12991
intro 12992
mp 2253 12989 12993
intro 12994
intro 12995
gen 12996
gen 12997
gen 12998
gen 12999
mp 2261 12967 13000
intro 13001
+ 127 69
+ 0 70
= 13003 13004
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
spec 2152 1 3390
spec 2151 5 13012
+ 142 69
= 13014 13004
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
+ 142 70
= 13003 13022
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
+ 142 163
+ 282 341
= 13030 13031
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
all 13036
imp 13037 89
+ 282 163
+ 17 341
= 13039 13040
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
= 13030 13040
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
imp 13047 13054
imp 13038 13055
+ 282 2186
= 13057 2197
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
= 13057 2188
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 2195 13071
imp 13064 13072
all 13073
spec 2184 1 3390
spec 2183 5 13075
spec 13074 17 13076
spec 13056 0 13077
+ 127 70
= 13014 13079
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
= 2142 13031
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13047 13093
spec 2207 1 3390
spec 2206 17 13095
spec 13094 5 13096
= 70 282
imp 13098 89
all 13099
imp 13100 89
+ 282 10356
+ 17 1554
= 13102 13103
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 13110 13047
imp 13101 13111
= 341 599
imp 13113 89
all 13114
imp 13115 89
+ 127 10274
+ 17 1773
= 13117 13118
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13125 2195
imp 13116 13126
all 13127
spec 2213 1 3390
spec 2212 127 13129
spec 13128 17 13130
spec 13112 5 13131
mp 2223 3390 3390
intro 13133
intro 13134
mp 2225 3390 13135
intro 13136
dne 13137
mp 584 3390 3390
intro 13139
intro 13140
mp 2222 13138 13141
intro 13142
dne 13143
mp 584 13132 13144
mp 2163 13145 3390
mp 13086 13097 13146
mp 13029 13078 13147
spec 2216 1 3390
spec 2215 17 13149
mp 503 3390 3390
intro 13151
intro 13152
mp 2225 3390 13153
intro 13154
dne 13155
mp 503 13150 13156
mp 13021 13148 13157
mp 13011 13013 13158
mp 371 3390 13159
mp 584 3390 13144
imp 2383 503
imp 455 13162
all 13163
imp 13164 89
imp 13101 13165
imp 13166 89
imp 13167 89
imp 11166 13168
mp 13167 3390 3390
intro 13170
intro 13171
mp 13169 3390 13172
intro 13173
dne 13174
mp 13164 3390 3390
intro 13176
intro 13177
mp 13166 13175 13178
intro 13179
dne 13180
spec 13163 1 13181
+ 282 69
= 13183 13004
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
spec 2151 127 13012
= 13183 13022
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
+ 599 163
= 13199 13031
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
= 13199 13040
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13047 13213
imp 13206 13214
+ 606 2186
= 13216 2197
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
= 13216 2188
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 2195 13230
imp 13223 13231
all 13232
spec 2183 127 13075
spec 13233 17 13234
spec 13215 0 13235
+ 282 70
= 13014 13237
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
spec 13094 127 13096
= 70 599
imp 13246 89
all 13247
imp 13248 89
= 11978 13118
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
imp 13256 13047
imp 13249 13257
= 341 606
imp 13259 89
all 13260
imp 13261 89
+ 127 10259
+ 17 7706
= 13263 13264
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 2195
imp 13262 13272
all 13273
spec 2212 142 13129
spec 13274 17 13275
spec 13258 127 13276
mp 455 13277 3390
+ 142 1554
= 13102 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
+ 599 10274
= 13287 13118
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
+ 17 10274
+ 599 1773
= 13295 13296
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 13294 13303
+ 17 10259
= 13305 11999
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
imp 13271 13312
all 13313
spec 2207 142 3390
spec 13314 127 13315
spec 13304 17 13316
mp 13286 13317 3390
mp 11975 13278 13318
mp 13244 13245 13319
mp 13198 13236 13320
mp 503 13150 3390
mp 13021 13321 13322
mp 13190 13191 13323
mp 584 13182 13324
mp 455 13325 3390
intro 13326
intro 13327
gen 13328
mp 2228 13161 13329
intro 13330
mp 2231 13160 13331
intro 13332
intro 13333
intro 13334
gen 13335
gen 13336
gen 13337
gen 13338
mp 2240 13002 13339
intro 13340
+ 0 1428
= 2187 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
+ 17 12130
= 13350 2143
imp 13351 89
all 13352
imp 13353 89
spec 13347 0 3390
+ 5 12123
= 13356 13004
spec 13352 1 3390
= 13350 1
= 163 1
+ 0 163
= 1 13361
= 13361 1
+ 0 1379
spec 3 1379 3390
= 13361 2
refl 13004
law 13367
subst 13366 70 1379 11152 13368
subst 13363 13364 1379 13365 13369
subst 13362 13004 1379 13370 13368
subst 13360 1379 13004 13371 11152
subst 11151 70 5 3390 11154
subst 2290 70 13004 13372 13373
+ 5 0
add0 5
law 13376
= 13350 25
refl 13356
law 13379
subst 13378 12123 0 12136 13380
subst 13359 13375 5 13377 13381
subst 13359 5 13004 13374 13382
mp 13357 13358 13383
intro 13384
mp 13354 13355 13385
intro 13386
mp 13349 3390 13387
intro 13388
gen 13389
mp 926 3390 13390
intro 13391
dne 13392
intro 13393
gen 13394
gen 13395
mp 2217 13341 13396
intro 13397
+ 127 1554
= 11967 13399
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
+ 142 1773
= 11978 13407
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
+ 599 10259
+ 282 7706
= 13415 13416
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
* 606 436
+ 282 13424
= 13425 13407
imp 13426 89
all 13427
imp 13428 89
spec 13421 69 3390
* 599 69
+ 142 13431
+ 127 7542
= 13432 13433
spec 13427 70 3390
= 13425 1
* 11371 5
+ 142 13437
* 7647 17
+ 282 13439
= 13440 1
+ 282 11371
= 13442 1
= 11967 1
+ 127 11372
* 7647 5
+ 142 13446
= 13447 1
* 17 599
* 1 13449
+ 13450 127
* 606 163
+ 142 13452
= 1 13453
= 13453 1
+ 127 13450
= 143 12776
spec 15 127 3390
spec 13457 13450 13458
= 13453 143
= 13452 1
* 599 1379
* 606 11257
= 13463 1
* 1 11371
= 7652 59
spec 10441 17 10442
refl 13465
law 13468
subst 13466 11371 13449 13467 13469
* 7390 17
* 845 1
* 5 1773
= 13472 13473
spec 85 599 10414
spec 13474 17 13475
* 1554 17
* 10274 127
= 13478 1058
refl 13477
law 13480
subst 13479 1554 7390 10443 13481
= 1 13478
all 10795
spec 86 599 3390
spec 13484 1 13485
spec 10432 17 13486
subst 13483 13477 13462 13487 13481
subst 13464 13477 13471 13482 13488
subst 13464 13471 13465 13476 13489
subst 13464 13465 13450 13470 13490
= 13452 1773
refl 7542
law 13493
subst 13492 70 1379 11152 13494
subst 13461 13462 13450 13491 13495
refl 13433
law 13497
subst 13460 7542 13450 13496 13498
subst 13455 13456 13451 13459 13499
subst 13454 13433 13451 13500 13498
= 13447 143
= 13446 1
* 13449 1
* 10708 5
= 13505 1
* 17 7390
* 127 845
= 13508 1
* 1379 599
spec 11558 599 11559
* 70 599
* 163 606
= 13513 10419
refl 13512
law 13515
subst 13514 70 1379 11152 13516
= 1 13513
spec 11570 599 11573
subst 13518 13512 13507 13519 13516
subst 13509 13512 13510 13517 13520
subst 13509 13510 13450 13511 13521
* 17 1554
* 127 10274
= 13524 341
refl 13523
law 13526
subst 13525 1554 7390 10443 13527
* 10708 1
* 127 1773
= 13529 13530
spec 11571 599 11572
spec 13531 1 13532
subst 13506 13523 13507 13528 13533
subst 13506 13507 13450 13522 13534
= 13446 64
refl 11372
law 13537
subst 13536 11371 13449 13467 13538
subst 13503 13504 13450 13535 13539
refl 13445
law 13541
subst 13502 11372 13450 13540 13542
subst 13448 13456 13451 13459 13543
subst 13448 13451 13433 13501 13544
+ 142 64
= 11967 13546
= 1 7647
refl 11371
law 13549
subst 13548 11371 282 3390 13550
refl 2156
law 13552
subst 13547 282 11371 13551 13553
subst 13444 13445 13433 13545 13554
subst 13443 2156 13433 13555 3390
+ 282 1379
= 13440 13557
refl 13438
law 13559
subst 13558 11371 282 3390 13560
subst 13441 2155 13433 13556 13561
* 5 13449
+ 13563 142
= 1 13440
+ 142 13563
= 1344 12779
spec 15 142 3390
spec 13567 13563 13568
= 13440 1344
= 13439 1
* 13449 5
* 10708 17
= 13573 1
* 17 937
* 17 606
* 127 13576
= 13577 1
* 11033 599
= 11549 11578
all 11570
spec 86 5 3390
spec 13581 17 13582
spec 13580 599 13583
* 69 599
* 436 606
= 13586 10419
refl 13585
law 13588
subst 13587 69 11033 11036 13589
= 1 13586
= 1235 11504
spec 11571 5 11572
spec 13592 599 13593
subst 13591 13585 13575 13594 13589
subst 13578 13585 13579 13590 13595
subst 13578 13579 13563 13584 13596
* 17 10356
* 606 17
* 127 13599
= 13600 341
spec 10441 5 10442
refl 13598
law 13603
subst 13601 10356 937 13602 13604
spec 13531 5 13532
subst 13574 13598 13575 13605 13606
subst 13574 13575 13563 13597 13607
= 13439 1379
refl 13437
law 13610
subst 13609 11371 13449 13467 13611
subst 13571 13572 13563 13608 13612
subst 13570 13437 13563 13613 13560
subst 13441 13566 13564 13569 13614
subst 13565 13438 13564 13615 13560
= 13425 1344
= 13424 1
* 599 11033
* 606 2403
= 13620 1
* 5 11371
= 7648 70
refl 13622
law 13624
subst 13623 11371 13449 13467 13625
* 937 17
* 13576 1
* 17 1773
= 13628 13629
spec 13581 599 13582
spec 13630 17 13631
* 10356 17
* 13599 127
= 13634 1058
refl 13633
law 13636
subst 13635 10356 937 13602 13637
= 1 13634
* 13599 1
= 13640 7547
spec 13484 5 13485
spec 13641 17 13642
subst 13639 13633 13619 13643 13637
subst 13621 13633 13627 13638 13644
subst 13621 13627 13622 13632 13645
subst 13621 13622 13563 13626 13646
= 13424 1773
refl 13431
law 13649
subst 13648 69 11033 11036 13650
subst 13618 13619 13563 13647 13651
refl 13432
law 13653
subst 13617 13431 13563 13652 13654
subst 13436 13566 13564 13569 13655
subst 13436 13564 13438 13616 13656
subst 13436 13438 13433 13562 13657
mp 13434 13435 13658
intro 13659
mp 13429 13430 13660
intro 13661
mp 13423 3390 13662
intro 13663
gen 13664
mp 2159 3390 13665
intro 13666
dne 13667
mp 13414 3390 13668
intro 13669
gen 13670
mp 2162 3390 13671
intro 13672
dne 13673
mp 13406 3390 13674
intro 13675
gen 13676
mp 1659 3390 13677
intro 13678
dne 13679
intro 13680
intro 13681
gen 13682
gen 13683
gen 13684
gen 13685
mp 2214 13398 13686
intro 13687
spec 11973 1 3390
= 2188 2187
spec 11961 5 3390
+ 142 7540
= 1 13692
refl 2187
law 13694
subst 13693 2187 2188 3390 13695
mp 13690 13691 13696
intro 13697
mp 11963 13689 13698
intro 13699
mp 11975 3390 13700
intro 13701
gen 13702
mp 2191 3390 13703
intro 13704
dne 13705
mp 11966 3390 13706
intro 13707
gen 13708
mp 2194 3390 13709
intro 13710
dne 13711
intro 13712
gen 13713
gen 13714
gen 13715
mp 2208 13688 13716
intro 13717
= 13102 13399
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
= 13287 13407
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
+ 606 10259
= 13733 13416
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
+ 777 10339
+ 599 7780
= 13741 13742
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
* 777 148
+ 606 13750
= 13751 13416
imp 13752 89
all 13753
imp 13754 89
spec 13747 150 3390
* 606 150
+ 599 13757
* 606 25
+ 142 13759
= 13758 13760
spec 13753 25 3390
= 13751 1
+ 599 7647
+ 13764 10274
+ 606 10770
+ 13766 10372
= 13767 1
+ 282 13599
+ 13769 10274
+ 599 7704
+ 13771 10372
= 13772 1
+ 11978 13599
+ 599 10372
+ 13775 7704
= 13776 1
+ 13407 13599
+ 282 10259
+ 13779 7704
= 13780 1
+ 13576 142
+ 10419 13782
* 777 150
+ 282 13784
= 1 13785
= 13785 1
+ 10419 13576
+ 142 13788
+ 1012 10386
+ 282 13790
= 13791 1
+ 142 13576
+ 10419 13793
+ 282 10386
+ 1012 13795
+ 1012 1
= 13796 13797
spec 13567 13576 13568
refl 13794
law 13800
subst 13798 13793 13782 13799 13801
+ 282 13797
+ 1012 1344
= 13803 13804
+ 599 8
+ 5 1503
= 13806 13807
all 13808
spec 34 142 3390
spec 13809 10419 13810
spec 13805 13576 13811
subst 13792 13794 13783 13802 13812
= 13785 1344
= 13784 1
* 606 42
+ 5 127
* 777 13817
= 13818 1
+ 1773 13599
+ 10259 7704
= 13821 1
+ 10419 13599
+ 1012 7704
= 13824 13797
spec 10773 17 10774
refl 13823
law 13827
subst 13825 13599 13576 13826 13828
+ 1 7704
= 13821 13830
refl 13820
law 13832
subst 13831 1773 10419 10788 13833
subst 13822 13823 13788 13829 13834
* 777 8
+ 10259 7706
= 13836 13837
* 810 8
+ 10339 7780
= 13839 13840
all 13841
spec 74 606 3390
spec 13842 1 13843
spec 13838 17 13844
subst 13819 13820 13788 13835 13845
= 13784 7706
+ 1 127
= 128 13848
spec 15 17 3390
spec 13849 1 13850
refl 13759
law 13852
subst 13847 25 42 13851 13853
subst 13815 13816 13788 13846 13854
refl 13760
law 13856
subst 13814 13759 13788 13855 13857
subst 13787 13789 13783 13813 13858
subst 13786 13760 13783 13859 13857
+ 10419 142
+ 13861 13576
+ 1012 282
+ 13863 10386
= 13864 1
+ 13863 1
= 13866 13804
* 17 810
+ 13868 5
+ 13869 1
+ 13868 8
= 13870 13871
all 13872
spec 23 10419 3390
spec 13873 142 13874
spec 13867 13576 13875
subst 13865 13794 13783 13802 13876
+ 13861 13599
+ 13863 7704
= 13879 13866
refl 13878
law 13881
subst 13880 13599 13576 13826 13882
= 13780 13830
= 13779 1
+ 142 10419
spec 13567 10419 13568
= 13779 1344
refl 13407
law 13889
subst 13888 1773 10419 10788 13890
subst 13885 13886 13861 13887 13891
refl 13778
law 13893
subst 13884 13407 13861 13892 13894
subst 13781 13878 13862 13883 13895
subst 13781 13862 13783 13877 13896
subst 13781 13783 13760 13860 13897
= 13776 13830
refl 13774
law 13900
subst 13899 11978 13407 3390 13901
subst 13777 13778 13760 13898 13902
+ 13576 282
+ 845 13904
= 1 13776
+ 845 282
+ 13907 13576
* 17 777
+ 13909 599
+ 13910 10386
= 13911 1
+ 282 13576
+ 845 13913
+ 599 10386
+ 13909 13915
+ 13909 1
= 13916 13917
+ 1 599
= 1503 13919
spec 15 282 3390
spec 13920 13576 13921
refl 13914
law 13923
subst 13918 13913 13904 13922 13924
+ 13910 1
+ 13909 1503
= 13926 13927
* 127 810
+ 13929 5
+ 13930 1
+ 13929 8
= 13931 13932
all 13933
spec 23 845 3390
spec 13934 282 13935
spec 13928 13576 13936
subst 13912 13914 13905 13925 13937
+ 13907 13599
+ 13910 7704
= 13940 13926
refl 13939
law 13942
subst 13941 13599 13576 13826 13943
= 13775 1
+ 282 845
spec 13920 845 13921
= 13775 1503
spec 10773 5 10774
refl 11978
law 13950
subst 13948 10274 845 13949 13951
subst 13945 13946 13907 13947 13952
subst 13899 11978 13907 13953 13901
subst 13777 13939 13908 13944 13954
subst 13777 13908 13905 13938 13955
subst 13906 13774 13905 13956 13901
+ 13904 845
+ 10386 599
+ 13959 13909
= 13960 1
+ 13576 13907
+ 10386 13917
+ 10386 1
+ 13909 13964
= 13963 13965
+ 10401 8
+ 10401 1
+ 5 13968
= 13967 13969
all 13970
spec 34 13576 3390
spec 13971 845 13972
spec 13966 282 13973
+ 13576 13946
+ 599 13909
+ 10386 13976
= 13977 13964
refl 13975
law 13979
subst 13978 13946 13907 13947 13980
+ 13959 1
+ 10386 1503
= 13982 13983
+ 10401 5
+ 13985 1
= 13986 13967
all 13987
spec 23 13576 3390
spec 13988 282 13989
spec 13984 845 13990
subst 13961 13975 13962 13981 13991
subst 13961 13962 13905 13974 13992
+ 13904 10274
+ 13959 10372
= 13995 13982
refl 13994
law 13997
subst 13996 10274 845 13949 13998
+ 1 10372
= 13772 14000
= 13771 1
= 13771 1503
refl 13769
law 14004
subst 14003 13599 13576 13826 14005
subst 14002 13913 13904 13922 14006
refl 13770
law 14008
subst 14001 13769 13904 14007 14009
subst 13773 13994 13958 13999 14010
subst 13773 13958 13905 13993 14011
subst 13773 13905 13774 13957 14012
subst 13773 13774 13760 13903 14013
= 13767 14000
refl 13765
law 14016
subst 14015 13764 13769 3390 14017
subst 13768 13770 13760 14014 14018
+ 10708 599
+ 845 14020
= 1 13767
+ 14020 845
+ 10722 606
+ 14024 13909
= 14025 1
+ 845 599
+ 10708 14027
+ 10722 13917
+ 10722 1
+ 13909 14030
= 14029 14031
* 282 810
+ 14033 8
+ 14033 1
+ 5 14035
= 14034 14036
all 14037
spec 34 10708 3390
spec 14038 845 14039
spec 14032 599 14040
+ 599 845
+ 10708 14042
+ 606 13909
+ 10722 14044
= 14045 14030
+ 1 606
= 1721 14047
spec 15 599 3390
spec 14048 845 14049
refl 14043
law 14051
subst 14046 14042 14027 14050 14052
+ 14024 1
+ 10722 1721
= 14054 14055
+ 14033 5
+ 14057 1
= 14058 14034
all 14059
spec 23 10708 3390
spec 14060 599 14061
spec 14056 845 14062
subst 14026 14043 14028 14053 14063
subst 14026 14028 14021 14041 14064
+ 14020 10274
+ 14024 10372
= 14067 14054
refl 14066
law 14069
subst 14068 10274 845 13949 14070
= 13766 1
+ 599 10708
spec 14048 10708 14049
= 13766 1721
refl 13764
law 14076
subst 14075 7647 10708 10775 14077
subst 14072 14073 14020 14074 14078
subst 14015 13764 14020 14079 14017
subst 13768 14066 14023 14071 14080
subst 13768 14023 14021 14065 14081
subst 14022 13765 14021 14082 14017
+ 845 10708
+ 599 14084
+ 13909 10722
+ 606 14086
= 14087 1
+ 845 14073
+ 606 10722
+ 13909 14090
= 14091 13917
refl 14089
law 14093
subst 14092 14073 14020 14074 14094
+ 606 13917
+ 13909 1721
= 14096 14097
+ 777 8
+ 777 1
+ 5 14100
= 14099 14101
all 14102
spec 34 599 3390
spec 14103 845 14104
spec 14098 10708 14105
subst 14088 14089 14021 14095 14106
= 13751 1721
= 13750 1
* 606 13817
+ 17 142
* 777 14111
= 14112 1
+ 10274 7647
+ 10372 10770
= 14115 1
+ 845 7647
+ 13909 10770
= 14118 13917
refl 14117
law 14120
subst 14119 7647 10708 10775 14121
+ 1 10770
= 14115 14123
refl 14114
law 14125
subst 14124 10274 845 13949 14126
subst 14116 14117 14084 14122 14127
* 777 25
+ 10372 7706
= 14129 14130
spec 13842 5 13843
spec 14131 127 14132
subst 14113 14114 14084 14128 14133
= 13750 7706
spec 13457 5 13458
refl 13757
law 14137
subst 14135 150 13817 14136 14138
subst 14109 14110 14084 14134 14139
refl 13758
law 14141
subst 14108 13757 14084 14140 14142
subst 13763 14085 14021 14107 14143
subst 13763 14021 13765 14083 14144
subst 13763 13765 13760 14019 14145
mp 13761 13762 14146
intro 14147
mp 13755 13756 14148
intro 14149
mp 13749 3390 14150
intro 14151
gen 14152
mp 13410 3390 14153
intro 14154
dne 14155
mp 13740 3390 14156
intro 14157
gen 14158
mp 13413 3390 14159
intro 14160
dne 14161
mp 13732 3390 14162
intro 14163
gen 14164
mp 2159 3390 14165
intro 14166
dne 14167
mp 13725 3390 14168
intro 14169
gen 14170
mp 2162 3390 14171
intro 14172
dne 14173
intro 14174
intro 14175
gen 14176
gen 14177
gen 14178
gen 14179
mp 2185 13718 14180
intro 14181
+ 127 161
= 1428 14183
imp 14184 89
all 14185
imp 14186 89
= 1428 161
imp 14188 89
all 14189
imp 14190 89
+ 142 5
= 1283 14192
imp 14193 89
all 14194
imp 14195 89
= 1283 142
imp 14197 89
all 14198
imp 14199 89
imp 14196 14200
imp 1287 14201
= 1554 18
imp 14203 89
all 14204
imp 14205 89
= 1554 17
imp 14207 89
all 14208
imp 14209 89
imp 14206 14210
imp 1597 14211
all 14212
spec 2140 127 3390
spec 14213 17 14214
spec 14202 163 14215
= 163 163
spec 14189 5 3390
refl 163
law 14219
mp 14217 14218 14220
intro 14221
mp 14191 14216 14222
= 341 2142
spec 14185 1 3390
= 2186 1
= 1 14183
refl 2142
law 14228
subst 14227 2142 2143 3390 14229
+ 0 2186
= 1 14231
= 14231 1
+ 0 1058
spec 3 1058 3390
= 14231 2
refl 2143
law 14237
subst 14236 341 1058 10502 14238
subst 14233 14234 1058 14235 14239
subst 14232 2143 1058 14240 14238
subst 14226 1058 2143 14241 10502
subst 14226 2143 2142 14230 14242
mp 14224 14225 14243
intro 14244
mp 14187 14223 14245
mp 1660 3390 14246
intro 14247
gen 14248
mp 2146 3390 14249
intro 14250
dne 14251
mp 345 3390 14252
intro 14253
gen 14254
mp 2149 3390 14255
intro 14256
dne 14257
intro 14258
gen 14259
gen 14260
mp 2153 14182 14261
intro 14262
+ 5 17
= 341 14264
imp 14265 89
all 14266
imp 14267 89
= 1428 18
imp 14269 89
all 14270
imp 14271 89
imp 14272 1432
imp 1688 14273
= 1283 18
imp 14275 89
all 14276
imp 14277 89
imp 14278 1287
imp 1391 14279
all 14280
spec 2135 17 3390
spec 14281 1 14282
spec 14274 5 14283
mp 931 14284 3390
spec 12257 1 12258
subst 1432 8 13 14286 3390
mp 14268 14285 14287
intro 14288
intro 14289
gen 14290
gen 14291
gen 14292
mp 2141 14263 14293
intro 14294
+ 127 17
= 1428 14296
imp 14297 89
all 14298
= 1283 127
imp 14300 89
all 14301
imp 14302 89
+ 1677 1
= 14304 142
imp 14305 89
all 14306
imp 14307 89
spec 102 142 3390
subst 1597 0 17 10705 14309
intro 14310
= 128 0
imp 14312 89
all 14313
imp 14314 89
spec 2047 17 3390
+ 2897 1
+ 0 142
= 14317 14318
imp 14319 89
all 14320
imp 14321 89
+ 14192 1
+ 0 5
= 14323 14324
imp 14325 89
all 14326
imp 14327 89
= 143 0
imp 14329 89
all 14330
imp 14331 89
imp 14328 14332
+ 562 1
= 14334 18
imp 14335 89
all 14336
imp 14337 89
= 1344 17
imp 14339 89
all 14340
imp 14341 89
imp 14338 14342
all 14343
spec 181 17 3390
spec 14344 0 14345
spec 14333 127 14346
= 14304 14318
imp 14348 89
all 14349
imp 14350 89
= 14317 1677
imp 14352 89
all 14353
imp 14354 89
+ 142 282
+ 14356 1
= 14357 1727
imp 14358 89
all 14359
imp 14360 89
+ 1727 1
= 14362 5
imp 14363 89
all 14364
imp 14365 89
= 14357 5
imp 14367 89
all 14368
imp 14369 89
imp 14366 14370
imp 14361 14371
+ 0 127
+ 282 599
+ 14374 1
= 14375 17
imp 14376 89
all 14377
imp 14378 89
= 14375 5
imp 14380 89
all 14381
imp 14382 89
imp 123 14383
imp 14379 14384
all 14385
+ 17 127
spec 140 14387 3390
spec 14386 14296 14388
spec 14372 14373 14389
= 14387 14296
= 2897 1
imp 14392 14370
spec 125 14387 3390
spec 14393 14296 14394
= 1 1677
spec 13457 17 13458
refl 14296
law 14398
subst 14396 14296 14387 14397 14399
mp 14391 14395 14400
mp 14355 14390 14401
= 143 14318
imp 14403 89
all 14404
imp 14405 89
= 14362 282
imp 14407 89
all 14408
imp 14409 89
= 1344 5
imp 14411 89
all 14412
imp 14413 89
imp 14414 14366
imp 14410 14415
+ 1710 1
= 14417 17
imp 14418 89
all 14419
imp 14420 89
= 14417 5
imp 14422 89
all 14423
imp 14424 89
imp 123 14425
imp 14421 14426
all 14427
spec 140 14296 3390
spec 14428 127 14429
spec 14416 14373 14430
mp 14308 14431 3390
= 127 14373
imp 6642 14414
spec 125 127 3390
spec 14434 14373 14435
= 1 14318
spec 3 127 3390
refl 14373
law 14439
subst 14437 14373 127 14438 14440
mp 14433 14436 14441
mp 14406 14432 14442
mp 14351 14402 14443
mp 14322 14347 14444
mp 14315 14316 14445
mp 1233 14311 14446
intro 14447
= 12401 142
imp 14449 89
all 14450
imp 14451 89
= 14304 2154
imp 14453 89
all 14454
imp 14455 89
= 14362 11371
imp 14457 89
all 14458
imp 14459 89
+ 11371 1
= 14461 5
imp 14462 89
all 14463
imp 14464 89
imp 14465 14366
imp 14460 14466
spec 14428 1428 14429
spec 14467 127 14468
= 14296 1428
= 1677 1
imp 14471 14366
spec 125 14296 3390
spec 14472 1428 14473
= 1 2154
refl 1428
law 14476
subst 14475 1428 14296 3390 14477
mp 14470 14474 14478
mp 14456 14469 14479
= 12186 142
imp 14481 89
all 14482
imp 14483 89
= 12401 7540
imp 14485 89
all 14486
imp 14487 89
= 14461 2530
imp 14489 89
all 14490
imp 14491 89
+ 2530 1
= 14493 5
imp 14494 89
all 14495
imp 14496 89
imp 14497 14465
imp 14492 14498
+ 7647 1
= 14500 17
imp 14501 89
all 14502
imp 14503 89
= 14500 5
imp 14505 89
all 14506
imp 14507 89
imp 123 14508
imp 14504 14509
all 14510
spec 140 1428 3390
spec 14511 2186 14512
spec 14499 127 14513
= 1344 282
imp 14515 89
all 14516
imp 14517 89
= 1503 599
imp 14519 89
all 14520
imp 14521 89
= 14461 10356
imp 14523 89
all 14524
imp 14525 89
imp 123 14526
imp 14522 14527
= 1721 606
imp 14529 89
all 14530
imp 14531 89
+ 13599 1
= 14533 10274
imp 14534 89
all 14535
imp 14536 89
imp 123 14537
imp 14532 14538
all 14539
= 14100 127
imp 14541 89
all 14542
imp 14543 89
+ 10372 1
= 14545 163
imp 14546 89
all 14547
imp 14548 89
imp 123 14549
imp 14544 14550
all 14551
all 14552
spec 172 142 3390
spec 14553 142 14554
spec 14540 1 14555
spec 14528 5 14556
spec 107 142 3390
mp 14518 14557 14558
imp 375 367
spec 221 5 3390
spec 14560 1 14561
mp 215 14562 3390
mp 219 14559 14563
mp 14488 14514 14564
= 2186 127
= 7540 1
imp 14567 14497
spec 125 2186 3390
spec 14568 127 14569
mp 14566 14570 3390
mp 14484 14565 14571
mp 14452 14480 14572
mp 14308 14448 14573
mp 14303 3390 14574
intro 14575
spec 1833 1 3390
= 11959 1677
+ 1 10356
= 14579 12776
= 10356 142
imp 14580 14581
+ 1 13599
= 14583 13
= 13599 5
imp 14584 14585
all 14586
spec 46 1283 3390
spec 14587 127 14588
spec 14582 142 14589
= 13102 1
+ 7540 1283
+ 2530 10356
= 14593 1
* 282 25
* 599 150
= 14596 1
= 14596 1554
refl 14595
law 14599
subst 14598 25 5 3390 14600
subst 14597 2154 1677 3390 14601
= 1 14596
* 599 128
+ 2530 1554
= 14604 14605
* 606 8
+ 10274 1773
= 14607 14608
all 14609
spec 74 282 3390
spec 14610 17 14611
spec 14606 1 14612
subst 14603 14595 14592 14613 14600
subst 14594 14595 1677 14602 14614
= 13102 14579
= 1 2530
refl 7540
law 14618
subst 14617 7540 142 3390 14619
refl 11959
law 14621
subst 14616 142 7540 14620 14622
subst 14591 14592 1677 14615 14623
mp 14578 14590 14624
mp 14300 14577 14625
intro 14626
mp 1835 3390 14627
intro 14628
gen 14629
mp 122 3390 14630
intro 14631
dne 14632
mp 14303 3390 14633
intro 14634
mp 215 14576 14635
intro 14636
dne 14637
mp 14303 3390 14638
intro 14639
gen 14640
mp 14299 3390 14641
intro 14642
dne 14643
mp 1688 3390 14644
intro 14645
gen 14646
mp 344 3390 14647
intro 14648
dne 14649
intro 14650
intro 14651
gen 14652
gen 14653
gen 14654
mp 2136 14295 14655
intro 14656
mp 2115 3390 3390
intro 14658
intro 14659
mp 2117 3390 14660
intro 14661
dne 14662
mp 371 3390 3390
intro 14664
intro 14665
mp 2114 14663 14666
intro 14667
dne 14668
mp 371 3390 14669
mp 2117 3390 13153
intro 14671
dne 14672
mp 503 3390 14673
imp 584 503
imp 455 14675
all 14676
imp 14677 89
imp 11045 14678
imp 14679 89
imp 14680 89
imp 11166 14681
mp 14680 3390 3390
intro 14683
intro 14684
mp 14682 3390 14685
intro 14686
dne 14687
mp 14677 3390 3390
intro 14689
intro 14690
mp 14679 14688 14691
intro 14692
dne 14693
spec 14676 1 14694
mp 584 14695 3390
mp 503 14696 3390
intro 14697
intro 14698
gen 14699
mp 2121 14674 14700
intro 14701
mp 2124 14670 14702
intro 14703
intro 14704
gen 14705
gen 14706
gen 14707
mp 2131 14657 14708
intro 14709
imp 2085 89
all 14711
imp 14712 89
imp 12179 89
all 14714
imp 14715 89
spec 14714 1 3390
imp 2249 12179
imp 2289 12210
all 14719
imp 12304 12236
all 14721
all 14722
spec 2089 127 3390
spec 14723 17 14724
spec 14720 5 14725
spec 14718 1 14726
mp 2063 14727 3390
mp 2085 14717 14728
intro 14729
mp 14716 3390 14730
intro 14731
gen 14732
mp 2065 3390 14733
intro 14734
dne 14735
mp 14713 3390 14736
intro 14737
gen 14738
mp 2068 12890 14739
intro 14740
dne 14741
mp 2107 3390 14742
intro 14743
= 5 5
imp 206 14745
+ 59 17
= 14747 17
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 201 14752
imp 14753 89
imp 332 14754
imp 14755 89
imp 14746 14756
imp 14757 89
spec 2105 5 3390
intro 6810
mp 14746 3390 14760
mp 14755 14761 12954
intro 14762
mp 14758 14759 14763
intro 14764
mp 2107 3390 14765
intro 14766
mp 207 14744 14767
intro 14768
dne 14769
gen 14770
gen 14771
mp 2109 14710 14772
intro 14773
mp 2073 3390 12988
mp 510 3390 12982
spec 2076 5 3390
mp 2062 3390 12319
intro 14778
dne 14779
mp 2060 14777 14780
intro 14781
mp 2078 14776 14782
intro 14783
intro 14784
mp 2082 14775 14785
intro 14786
intro 14787
gen 14788
gen 14789
gen 14790
gen 14791
mp 2090 14774 14792
intro 14793
spec 425 1 3390
mp 332 14795 3390
imp 12090 89
all 14797
imp 14798 89
imp 12103 89
all 14800
imp 14801 89
subst 2091 5 208 3390 6810
= 7 183
imp 14804 89
all 14805
imp 14806 89
+ 12684 5
= 14808 142
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
imp 14807 14813
imp 14814 89
imp 14815 89
all 14816
spec 403 1 3390
spec 402 17 14818
+ 12695 1
= 14820 282
imp 14821 89
imp 11733 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
= 7 650
imp 14831 89
all 14832
imp 14833 89
+ 655 1
= 14835 599
imp 14836 89
imp 14834 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
spec 14843 1 3390
imp 673 14810
imp 14847 89
spec 14825 5 3390
mp 673 3390 3390
mp 14809 14850 3390
intro 14851
mp 14848 14849 14852
intro 14853
mp 14827 14846 14854
intro 14855
mp 14845 3390 14856
intro 14857
gen 14858
mp 14811 3390 14859
intro 14860
dne 14861
intro 14862
mp 14812 3390 3390
intro 14864
intro 14865
mp 14814 3390 14866
intro 14867
dne 14868
mp 14812 14863 14869
intro 14870
mp 14807 3390 3390
intro 14872
intro 14873
mp 14814 3390 14874
intro 14875
dne 14876
mp 14807 14871 14877
intro 14878
mp 14815 14879 3390
mp 14830 3390 14880
intro 14881
gen 14882
mp 14817 14819 14883
intro 14884
dne 14885
subst 14802 208 5 14803 14886
mp 14799 3390 14887
intro 14888
gen 14889
mp 211 14796 14890
intro 14891
dne 14892
intro 14893
gen 14894
gen 14895
mp 2072 14794 14896
intro 14897
mp 102 3390 11479
spec 92 1 3390
mp 92 3390 14900
intro 3390
intro 14902
gen 14903
mp 2051 14901 14904
intro 14905
mp 2054 14899 14906
intro 14907
gen 14908
mp 2058 14898 14909
intro 14910
spec 229 1 3390
spec 228 0 14912
mp 2046 14913 3390
mp 112 14914 12884
intro 14915
gen 14916
mp 2048 14911 14917
intro 14918
= 247 51
imp 14920 89
all 14921
imp 14922 89
spec 196 51 3390
= 8 51
imp 14925 89
all 14926
imp 14927 89
= 247 17
imp 14929 89
all 14930
imp 14931 89
imp 123 2023
imp 14932 14933
all 14934
spec 140 246 3390
spec 14935 1 14936
spec 14934 51 14937
mp 2023 3390 3390
intro 14939
intro 14940
mp 2029 3390 14941
intro 14942
dne 14943
mp 2023 14938 14944
= 51 0
imp 14946 89
spec 2018 1 3390
spec 2017 51 14948
mp 2034 14949 3390
= 0 51
= 319 51
imp 14952 89
all 14953
imp 14954 89
spec 10599 51 10600
spec 107 51 3390
mp 14955 14956 14957
refl 51
law 14959
subst 980 51 0 3390 14960
mp 14951 14958 14961
intro 14962
mp 14947 14950 14963
mp 14928 14945 14964
mp 14923 14924 14965
intro 14966
dne 14967
intro 14968
mp 2035 14899 14969
intro 14970
mp 2038 14899 14971
intro 14972
intro 14973
gen 14974
mp 2043 14919 14975
intro 14976
= 12083 17
imp 14978 89
all 14979
imp 14980 89
= 128 163
imp 14982 89
all 14983
imp 14984 89
= 143 161
imp 14986 89
all 14987
imp 14988 89
= 162 5
imp 14990 89
all 14991
imp 14992 89
imp 14993 722
imp 14989 14994
imp 123 14414
imp 14342 14996
all 14997
spec 140 17 3390
spec 14998 70 14999
spec 14995 5 15000
= 143 2186
imp 15002 89
all 15003
imp 15004 89
imp 332 15005
spec 362 17 3390
spec 15006 1 15007
mp 332 15008 12889
mp 14985 15001 15009
imp 13360 14993
spec 125 70 3390
spec 15011 5 15012
mp 924 15013 3390
mp 14981 15010 15014
intro 15015
= 163 341
subst 15017 1 0 3390 11154
subst 13360 12123 0 12136 15018
subst 2290 70 0 15019 13373
mp 1415 3390 15020
intro 15021
mp 207 15016 15022
mp 132 3390 15023
intro 15024
gen 15025
mp 926 3390 15026
intro 15027
dne 15028
intro 15029
intro 15030
gen 15031
gen 15032
mp 2019 14977 15033
intro 15034
= 1554 1727
imp 15036 89
all 15037
imp 15038 89
= 1 606
imp 1628 15040
imp 7383 15041
all 15042
imp 15043 89
imp 1771 15044
imp 15045 89
= 14100 51
imp 15047 89
all 15048
imp 15049 89
imp 15050 1415
= 1710 0
imp 15052 1415
* 5 2593
s 15054
+ 15055 1
= 15056 288
imp 15057 89
all 15058
imp 15059 89
+ 293 15054
= 142 15061
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 15060 15066
imp 15067 89
imp 281 15068
imp 1011 15069
all 15070
all 15071
imp 15072 1046
imp 15073 89
imp 15074 89
imp 262 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
+ 606 599
= 64 15084
imp 15085 89
imp 15083 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
= 247 777
imp 15092 89
all 15093
imp 15094 89
imp 15052 89
= 7706 5
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
imp 15096 15101
imp 15095 15102
imp 15103 89
imp 15091 15104
imp 15105 89
imp 15106 89
imp 15053 15107
imp 15108 89
imp 15109 89
imp 15051 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
= 1773 1710
imp 15116 89
all 15117
imp 15118 89
imp 15119 332
imp 15115 15120
imp 1772 15121
imp 15046 15122
= 59 810
imp 15124 89
all 15125
imp 15126 89
= 1 777
imp 1628 15128
imp 15127 15129
all 15130
imp 15131 89
imp 15095 15132
imp 15133 89
+ 810 1
= 15135 51
imp 15136 89
all 15137
imp 15138 89
imp 15139 1415
* 5 2576
s 15141
+ 15142 1
= 15143 288
imp 15144 89
all 15145
imp 15146 89
+ 293 15141
= 142 15148
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
imp 15147 15153
imp 15154 89
imp 281 15155
imp 1011 15156
all 15157
all 15158
imp 15159 1046
imp 15160 89
imp 15161 89
imp 262 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 15170 1418
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
= 247 810
imp 15176 89
all 15177
imp 15178 89
= 7780 5
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
imp 1234 15184
imp 15179 15185
imp 15186 89
imp 15175 15187
imp 15188 89
imp 15189 89
imp 1417 15190
imp 15191 89
imp 15192 89
imp 15140 15193
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
= 7706 17
imp 15199 89
all 15200
imp 15201 89
imp 15202 332
imp 15198 15203
imp 1916 15204
imp 15134 15205
all 15206
spec 2001 282 3390
spec 15207 1677 15208
spec 15123 5 15209
mp 1707 15210 3390
mp 2004 15211 3390
mp 1792 15212 3390
= 1773 599
imp 15214 89
all 15215
imp 15216 89
+ 599 5
= 1773 15218
imp 15219 89
all 15220
imp 15221 89
imp 1777 15222
imp 15217 15223
= 7706 18
imp 15225 89
all 15226
imp 15227 89
imp 15100 15228
imp 15202 15229
all 15230
spec 1675 282 3390
spec 15231 142 15232
spec 15224 127 15233
mp 1831 15234 3390
mp 1835 15235 3390
mp 15039 15213 15236
subst 510 0 1 12950 15237
intro 15238
imp 15083 1588
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 1553 15101
imp 15095 15245
imp 15246 89
imp 15244 15247
imp 15248 89
imp 15249 89
imp 1572 15250
imp 15251 89
imp 15252 89
imp 15051 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 15258 206
imp 15198 206
all 15260
imp 1778 15261
spec 1626 282 3390
spec 15262 17 15263
mp 1559 15264 3390
spec 15259 1 15265
mp 1827 15266 3390
mp 206 15239 15267
intro 15268
mp 1559 3390 3390
intro 15270
intro 15271
mp 1837 3390 15272
intro 15273
dne 15274
mp 1559 15269 15275
intro 15276
mp 1835 3390 3390
intro 15278
intro 15279
mp 1837 3390 15280
intro 15281
dne 15282
mp 1835 15277 15283
intro 15284
mp 1838 3390 3390
intro 15286
intro 15287
mp 1840 3390 15288
intro 15289
dne 15290
mp 1838 15285 15291
intro 15292
mp 1831 3390 3390
intro 15294
intro 15295
mp 1840 3390 15296
intro 15297
dne 15298
mp 1831 15293 15299
intro 15300
mp 1841 15301 3390
intro 15302
intro 15303
intro 15304
intro 15305
intro 15306
gen 15307
gen 15308
gen 15309
gen 15310
gen 15311
gen 15312
mp 2015 15035 15313
intro 15314
imp 1948 332
imp 1964 1027
all 15317
all 15318
imp 15319 1983
imp 15320 89
imp 15321 89
imp 262 15322
imp 15323 89
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 15330 503
all 15331
all 15316
imp 15332 15333
imp 15333 15332
imp 15335 89
imp 15334 15336
imp 1129 584
all 15338
imp 1609 89
all 15340
imp 15341 89
imp 15342 123
all 15343
imp 15339 15344
imp 15344 15339
imp 15346 89
imp 15345 15347
imp 15348 89
imp 1234 15349
imp 1635 15350
imp 1628 12198
imp 2383 15352
all 15353
imp 15354 89
imp 1248 15355
imp 15356 89
imp 770 1265
all 15358
all 15359
imp 15360 864
imp 15361 89
imp 15362 89
imp 262 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 15371 503
all 15372
imp 1827 123
all 15374
imp 15373 15375
imp 15375 15373
imp 15377 89
imp 15376 15378
imp 15379 89
imp 1916 15380
imp 15357 15381
all 15382
spec 1959 17 3390
spec 15383 5 15384
spec 15351 51 15385
mp 1915 15386 3390
mp 1916 15387 3390
mp 15334 3390 3390
intro 15389
intro 15390
mp 15337 15388 15391
intro 15392
dne 15393
= 2778 1969
imp 15395 89
all 15396
imp 15397 89
+ 1974 599
= 17 15399
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
imp 15398 15404
imp 15405 89
imp 15406 89
imp 15319 15407
imp 15408 89
imp 15409 89
imp 262 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 1964 1115
all 15419
all 15420
= 649 1969
imp 15422 89
all 15423
imp 15424 89
+ 1974 142
= 17 15426
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 15425 15431
imp 15432 89
imp 15433 89
imp 15421 15434
imp 15435 89
imp 15436 89
imp 262 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
imp 15421 1983
imp 15446 89
imp 15447 89
imp 262 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15456 119
imp 15445 15457
imp 1964 1265
all 15459
all 15460
imp 15461 15434
imp 15462 89
imp 15463 89
imp 262 15464
imp 15465 89
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
imp 15461 1983
imp 15473 89
imp 15474 89
imp 262 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
imp 15483 119
imp 15472 15484
all 15485
imp 1575 1082
imp 15487 89
imp 15488 89
imp 262 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
imp 1586 119
imp 15497 15498
all 15499
all 15500
spec 1098 127 3390
spec 15501 51 15502
spec 15486 1 15503
spec 15458 127 15504
mp 15330 15505 3390
spec 1994 127 3390
mp 15418 15506 15507
subst 2024 1 127 15508 6655
subst 584 127 1 15509 3390
intro 15510
gen 15511
mp 15332 15394 15512
spec 15316 1 15513
mp 1622 15514 3390
intro 15515
intro 15516
intro 15517
intro 15518
gen 15519
gen 15520
gen 15521
mp 2002 15315 15522
intro 15523
imp 1964 952
all 15525
all 15526
imp 15527 1983
imp 15528 89
imp 15529 89
imp 262 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
spec 56 1 3390
s 11005
+ 15540 1
= 15541 1969
imp 15542 89
all 15543
imp 15544 89
+ 1974 11005
= 17 15546
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
imp 15545 15551
imp 15552 89
imp 15553 89
imp 15527 15554
imp 15555 89
imp 15556 89
imp 262 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 979 15565
spec 917 1 3390
spec 916 0 15567
spec 15566 51 15568
spec 317 1 3390
mp 317 15569 15570
subst 15538 55 1 15539 15571
gen 15572
mp 1995 15524 15573
intro 15574
imp 1224 371
all 15576
imp 1586 1418
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 1234 1598
imp 1552 15583
imp 15584 89
imp 15582 15585
imp 15586 89
imp 15587 89
imp 1417 15588
imp 15589 89
imp 15590 89
imp 1571 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
imp 15596 136
all 15597
imp 15577 15598
imp 15598 15577
imp 15600 89
imp 15599 15601
imp 15602 89
imp 207 15603
imp 1427 15604
imp 1279 371
all 15606
imp 1808 1418
imp 15608 89
imp 15609 89
all 15610
imp 15611 89
imp 1234 1778
imp 1771 15613
imp 15614 89
imp 15612 15615
imp 15616 89
imp 15617 89
imp 1417 15618
imp 15619 89
imp 15620 89
imp 1793 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
imp 15626 136
all 15627
imp 15607 15628
imp 15628 15607
imp 15630 89
imp 15629 15631
imp 15632 89
imp 207 15633
imp 1248 15634
all 15635
spec 1907 17 3390
spec 15636 1 15637
spec 15605 5 15638
mp 1480 3390 3390
intro 15640
intro 15641
mp 1914 3390 15642
intro 15643
dne 15644
mp 1480 15639 15645
mp 1916 15646 3390
intro 15647
intro 15648
gen 15649
gen 15650
gen 15651
mp 1960 15575 15652
intro 15653
imp 1180 1527
all 15655
all 15656
imp 15657 1367
imp 15658 89
imp 15659 89
imp 262 15660
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
imp 15668 1636
all 15669
= 184 1249
imp 15671 89
all 15672
imp 15673 89
imp 15674 1527
all 15675
all 15676
* 2745 5
s 15678
= 752 15679
imp 15680 89
all 15681
imp 15682 89
* 1 15679
+ 15684 127
= 17 15685
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
imp 15683 15690
imp 15691 89
imp 15692 89
imp 15677 15693
imp 15694 89
imp 15695 89
imp 262 15696
imp 15697 89
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
all 15702
imp 15703 89
imp 15704 455
all 15705
imp 15706 12651
imp 12651 15706
imp 15708 89
imp 15707 15709
imp 15710 89
imp 1598 15711
imp 15670 15712
imp 1387 15713
imp 1552 15714
imp 1808 1587
all 15716
= 184 1511
imp 15718 89
all 15719
imp 15720 89
imp 15721 1746
all 15722
all 15723
* 2727 5
s 15725
= 752 15726
imp 15727 89
all 15728
imp 15729 89
* 1 15726
+ 15731 127
= 17 15732
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
imp 15730 15737
imp 15738 89
imp 15739 89
imp 15724 15740
imp 15741 89
imp 15742 89
imp 262 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 15751 2383
all 15752
= 1503 17
imp 15754 89
all 15755
imp 15756 89
imp 15753 15757
imp 15757 15753
imp 15759 89
imp 15758 15760
imp 15761 89
imp 1778 15762
imp 15717 15763
imp 1553 15764
imp 1771 15765
all 15766
imp 15083 1280
all 15768
= 184 1730
imp 15770 89
all 15771
imp 15772 89
imp 15773 15069
all 15774
all 15775
* 2720 5
s 15777
= 752 15778
imp 15779 89
all 15780
imp 15781 89
* 1 15778
+ 15783 127
= 17 15784
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
imp 15782 15789
imp 15790 89
imp 15791 89
imp 15776 15792
imp 15793 89
imp 15794 89
imp 262 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 15803 584
all 15804
= 1721 17
imp 15806 89
all 15807
imp 15808 89
imp 15805 15809
imp 15809 15805
imp 15811 89
imp 15810 15812
imp 15813 89
imp 15101 15814
imp 15769 15815
imp 1234 15816
imp 15095 15817
all 15818
all 15819
imp 15170 1280
all 15821
imp 1292 15156
all 15823
all 15824
imp 15825 1312
imp 15826 89
imp 15827 89
imp 262 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 15836 584
all 15837
imp 15838 1329
imp 1329 15838
imp 15840 89
imp 15839 15841
imp 15842 89
imp 15184 15843
imp 15822 15844
imp 1234 15845
imp 15179 15846
all 15847
all 15848
all 15849
spec 1342 142 3390
spec 15850 127 15851
spec 15820 17 15852
spec 15767 5 15853
spec 15715 1 15854
mp 1248 15855 3390
mp 1234 15856 3390
imp 1507 1233
imp 15668 1637
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
imp 1387 1598
imp 1552 15864
imp 15865 89
imp 15863 15866
imp 15867 89
imp 15868 89
imp 1351 15869
imp 15870 89
imp 15871 89
imp 15858 15872
imp 15873 89
imp 15874 15670
imp 1808 1588
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
imp 1553 1778
imp 1771 15881
imp 15882 89
imp 15880 15883
imp 15884 89
imp 15885 89
imp 1572 15886
imp 15887 89
imp 15888 89
imp 1793 15889
imp 15890 89
imp 15891 15717
all 15892
imp 15083 1418
imp 15894 89
imp 15895 89
all 15896
imp 15897 89
imp 1234 15101
imp 15095 15899
imp 15900 89
imp 15898 15901
imp 15902 89
imp 15903 89
imp 1417 15904
imp 15905 89
imp 15906 89
imp 15051 15907
imp 15908 89
imp 15909 15769
all 15910
all 15911
spec 1449 142 3390
spec 15912 17 15913
spec 15893 5 15914
spec 15875 1 15915
mp 1893 15916 3390
mp 1282 15857 15917
imp 15874 15865
imp 15891 15882
all 15920
imp 15909 15900
all 15922
all 15923
spec 1454 142 3390
spec 15924 17 15925
spec 15921 5 15926
spec 15919 1 15927
mp 1893 15928 3390
mp 1248 15929 3390
mp 1234 15930 3390
mp 1288 15918 15931
mp 1330 3390 3390
intro 15933
intro 15934
mp 1333 15932 15935
intro 15936
dne 15937
mp 1325 15938 3390
mp 1329 3390 15939
intro 15940
gen 15941
mp 1895 3390 15942
intro 15943
dne 15944
intro 15945
gen 15946
intro 15947
mp 1899 3390 15948
imp 1896 89
all 15950
imp 15596 89
all 15952
imp 15953 89
spec 1873 17 3390
spec 15954 1 15955
imp 1183 1367
imp 15957 89
imp 15958 89
imp 262 15959
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
all 15965
imp 15966 89
imp 15967 503
all 15968
mp 1331 3390 3390
intro 15970
intro 15971
mp 1333 15932 15972
intro 15973
dne 15974
imp 15874 89
all 15976
imp 15977 89
imp 15891 89
all 15979
imp 15980 89
imp 15981 14414
spec 15982 5 3390
spec 15976 1 3390
mp 1893 15984 3390
intro 15985
mp 15978 15983 15986
mp 1329 15975 15987
mp 1325 3390 15988
intro 15989
gen 15990
mp 1895 3390 15991
intro 15992
dne 15993
mp 15969 3390 15994
intro 15995
gen 15996
mp 15951 15956 15997
intro 15998
dne 15999
intro 16000
mp 1900 15949 16001
intro 16002
intro 16003
intro 16004
gen 16005
gen 16006
gen 16007
mp 1908 15654 16008
intro 16009
imp 15951 89
imp 466 16011
all 16012
all 16013
= 7 6
imp 16015 89
all 16016
imp 16017 89
imp 14807 16011
imp 466 15954
all 16020
spec 16021 208 3390
spec 16019 1 16022
spec 107 208 3390
mp 16018 16023 16024
gen 16025
intro 16026
all 16019
imp 16013 16028
all 16029
= 7 0
imp 16031 89
all 16032
imp 16033 89
imp 16034 1872
all 16035
ind 16013
spec 196 1 3390
imp 112 201
imp 266 16039
spec 11752 0 11753
spec 16040 1 16041
mp 16034 16042 3390
mp 112 16043 12884
mp 195 16038 16044
intro 16045
dne 16046
intro 16047
gen 16048
mp 16036 16037 16049
imp 1466 89
imp 1414 1468
imp 1415 1468
imp 266 1115
all 16054
all 16055
imp 16056 968
imp 16057 89
imp 16058 89
imp 262 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
= 64 17
imp 16068 89
imp 16067 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 1916 1433
imp 1427 16075
imp 16076 89
imp 16074 16077
imp 16078 89
imp 16079 89
imp 16053 16080
imp 16081 89
imp 16082 89
imp 16052 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
spec 15950 0 3390
imp 1466 1468
imp 266 1027
all 16091
all 16092
imp 16093 968
imp 16094 89
imp 16095 89
imp 262 16096
imp 16097 89
imp 16098 89
all 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
= 64 5
imp 16105 89
imp 16104 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 207 1482
imp 1480 16112
imp 16113 89
imp 16111 16114
imp 16115 89
imp 16116 89
imp 12931 16117
imp 16118 89
imp 16119 89
imp 16090 16120
imp 16121 89
spec 16086 1 3390
mp 16090 3390 12946
imp 266 860
all 16125
all 16126
imp 16127 306
imp 16128 89
imp 16129 89
imp 262 16130
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 56 89
imp 16138 16139
imp 16140 89
spec 16109 51 3390
spec 317 17 3390
mp 16138 3390 16143
mp 56 16144 15539
intro 16145
mp 16141 16142 16146
intro 16147
mp 16111 3390 16148
mp 16113 16149 14903
intro 16150
mp 16116 12947 16151
intro 16152
mp 16119 16124 16153
intro 16154
mp 16122 16123 16155
intro 16156
mp 16088 16089 16157
intro 16158
mp 16011 3390 16159
intro 16160
imp 1586 1637
imp 16162 89
imp 16163 89
all 16164
imp 16165 89
imp 16166 15866
imp 16167 89
imp 16168 89
imp 1794 16169
imp 16170 89
imp 16171 89
imp 1571 16172
imp 16173 89
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
all 16178
imp 16179 89
imp 15626 89
all 16181
imp 16182 89
imp 510 16183
spec 16184 1 3390
+ 249 1
= 16186 17
imp 16187 89
all 16188
imp 16189 89
= 7 249
imp 16191 89
all 16192
imp 16193 89
* 51 17
s 16195
= 184 16196
imp 16197 89
all 16198
imp 16199 89
+ 16196 1
= 16201 5
imp 16202 89
all 16203
imp 16204 89
imp 16205 201
imp 16200 16206
s 55
spec 11752 16208 11753
spec 16207 5 16209
= 208 16208
= 6 1
imp 16212 201
spec 125 208 3390
spec 16213 16208 16214
= 1 249
= 249 1
+ 1 51
spec 15 1 3390
spec 14 51 16219
+ 5 51
= 1 16221
= 16221 1
+ 1 0
s 16224
s 13375
= 16226 208
add0 1
law 16228
refl 16225
law 16230
subst 16227 16224 1 16229 16231
addS 1 0
law 16233
subst 16223 16225 208 16232 16234
refl 16218
law 16236
subst 16222 16218 208 16235 16237
= 249 208
refl 16208
law 16240
subst 16239 55 1 15539 16241
subst 16217 208 16218 16238 16242
subst 16217 16218 319 16220 16243
subst 16216 16208 319 16244 16241
subst 16212 16218 319 16220 16238
subst 16212 319 16208 16245 16246
mp 16211 16215 16247
mp 16194 16210 16248
= 2285 17
imp 16250 89
all 16251
imp 16252 89
= 16186 2186
imp 16254 89
all 16255
imp 16256 89
= 16201 7540
imp 16258 89
all 16259
imp 16260 89
= 12186 5
imp 16262 89
all 16263
imp 16264 89
imp 16265 16205
imp 16261 16266
* 51 127
s 16268
+ 16269 1
= 16270 17
imp 16271 89
all 16272
imp 16273 89
= 16270 5
imp 16275 89
all 16276
imp 16277 89
imp 123 16278
imp 16274 16279
all 16280
spec 140 16208 3390
spec 16281 341 16282
spec 16267 5 16283
= 16201 2154
imp 16285 89
all 16286
imp 16287 89
imp 123 16288
imp 328 16289
imp 1248 16290
= 16201 10356
imp 16292 89
all 16293
imp 16294 89
imp 123 16295
imp 328 16296
imp 1552 16297
all 16298
= 16201 163
imp 16300 89
all 16301
imp 16302 89
imp 123 16303
imp 328 16304
imp 1480 16305
all 16306
all 16307
spec 1868 51 3390
spec 16308 127 16309
spec 16299 1 16310
spec 16291 1 16311
imp 1414 89
imp 14414 89
imp 16314 2284
spec 646 127 3390
spec 16315 51 16316
mp 16313 16317 3390
mp 1427 16312 16318
= 1428 0
mul0 127
law 16321
subst 16320 0 1 12950 16322
subst 2290 341 0 16323 11430
mp 1415 3390 16324
intro 16325
mp 206 16326 12886
intro 16327
mp 10598 12885 16328
mp 332 16319 16329
spec 107 1 3390
mp 107 16330 16331
mp 16257 16284 16332
imp 14226 16265
spec 125 341 3390
spec 16334 5 16335
mp 928 16336 3390
mp 16253 16333 16337
mp 16190 16249 16338
mp 466 16185 16339
imp 15981 89
all 16341
imp 16342 89
imp 11418 1415
= 64 599
imp 16345 89
imp 15083 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 11419 15101
imp 15095 16352
imp 16353 89
imp 16351 16354
imp 16355 89
imp 16356 89
imp 16344 16357
imp 16358 89
imp 16359 89
imp 15051 16360
imp 16361 89
imp 16362 89
all 16363
imp 16364 89
imp 16365 89
all 16366
imp 16367 89
imp 11852 1415
= 64 606
imp 16370 89
imp 15170 16371
imp 16372 89
imp 16373 89
all 16374
imp 16375 89
imp 11852 89
imp 16377 15184
imp 15179 16378
imp 16379 89
imp 16376 16380
imp 16381 89
imp 16382 89
imp 16369 16383
imp 16384 89
imp 16385 89
imp 15140 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
= 386 0
imp 15050 16395
imp 11418 16395
= 184 2727
imp 16398 89
all 16399
imp 16400 89
imp 16401 15069
all 16402
all 16403
* 7103 5
s 16405
= 752 16406
imp 16407 89
all 16408
imp 16409 89
* 1 16406
+ 16411 127
= 17 16412
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
imp 16410 16417
imp 16418 89
imp 16419 89
imp 16404 16420
imp 16421 89
imp 16422 89
imp 262 16423
imp 16424 89
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 16346
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
imp 16436 16354
imp 16437 89
imp 16438 89
imp 16397 16439
imp 16440 89
imp 16441 89
imp 16396 16442
imp 16443 89
imp 16444 89
all 16445
imp 16446 89
spec 16392 183 3390
= 183 0
imp 1725 16449
imp 1509 16449
= 184 2745
imp 16452 89
all 16453
imp 16454 89
imp 16455 1746
all 16456
all 16457
* 7038 5
s 16459
= 752 16460
imp 16461 89
all 16462
imp 16463 89
* 1 16460
+ 16465 127
= 17 16466
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
imp 16464 16471
imp 16472 89
imp 16473 89
imp 16458 16474
imp 16475 89
imp 16476 89
imp 262 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
= 1379 282
imp 16486 89
imp 16485 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
= 1773 17
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
imp 1553 16497
imp 1771 16498
imp 16499 89
imp 16492 16500
imp 16501 89
imp 16502 89
imp 16451 16503
imp 16504 89
imp 16505 89
imp 16450 16506
imp 16507 89
spec 16445 5 3390
mp 1725 3390 3390
intro 16510
dne 16511
intro 16512
mp 16450 3390 16513
mp 1509 3390 3390
intro 16515
dne 16516
intro 16517
mp 16451 3390 16518
= 184 1296
imp 16520 89
all 16521
imp 16522 89
imp 16523 1527
all 16524
all 16525
s 13929
+ 16527 1
* 6977 5
s 16529
= 16528 16530
imp 16531 89
all 16532
imp 16533 89
* 1 16530
+ 16535 13929
= 17 16536
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 16534 16541
imp 16542 89
imp 16543 89
imp 16526 16544
imp 16545 89
imp 16546 89
imp 262 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
* 7390 5
= 16556 142
imp 16557 89
imp 16555 16558
imp 16559 89
spec 16490 7390 3390
* 127 1249
s 16562
+ 16563 1
= 16564 16460
imp 16565 89
all 16566
imp 16567 89
+ 16465 16562
= 17 16569
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
imp 16568 16574
imp 16575 89
imp 16576 89
imp 16458 16577
imp 16578 89
imp 16579 89
imp 262 16580
imp 16581 89
imp 16582 89
all 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
imp 1760 16588
imp 770 15069
all 16590
all 16591
imp 16592 864
imp 16593 89
imp 16594 89
imp 262 16595
imp 16596 89
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
all 16601
imp 16602 89
imp 880 15069
all 16604
all 16605
* 127 1511
s 16607
+ 16608 1
= 16609 889
imp 16610 89
all 16611
imp 16612 89
+ 894 16607
= 17 16614
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
imp 16613 16619
imp 16620 89
imp 16621 89
imp 16606 16622
imp 16623 89
imp 16624 89
imp 262 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 16603 16633
all 16634
spec 917 599 3390
spec 16635 17 16636
spec 16589 1 16637
mp 1586 16638 3390
mp 16555 3390 16639
* 845 17
= 16641 1
* 599 64
* 606 11033
= 16644 1
= 16644 1773
refl 16643
law 16647
subst 16646 64 127 3390 16648
subst 16645 2530 142 3390 16649
* 1 937
= 1 16644
* 1 10356
* 5 13599
= 16654 59
refl 16653
law 16656
subst 16655 10356 937 13602 16657
spec 13474 5 13475
* 1554 5
* 10274 17
= 16661 1379
refl 16660
law 16663
subst 16662 1554 7390 10443 16664
= 1 16661
spec 10432 5 13486
subst 16666 16660 16643 16667 16664
subst 16645 16660 16556 16665 16668
subst 16645 16556 16653 16659 16669
subst 16645 16653 16651 16658 16670
subst 16652 16643 16651 16671 16648
subst 16642 16653 16651 16658 16659
subst 16642 16651 16643 16672 16673
subst 16642 16643 142 16650 16674
mp 16557 16640 16675
intro 16676
mp 16560 16561 16677
intro 16678
mp 16492 3390 16679
mp 1771 3390 3390
= 1773 0
refl 127
law 16683
subst 1629 127 0 3390 16684
mul0 599
law 16686
subst 16682 0 127 16685 16687
= 1 10218
refl 2530
law 16690
subst 16689 2530 142 3390 16691
subst 12660 2530 0 16688 16692
mp 1509 3390 16693
intro 16694
mp 1387 16681 16695
intro 16696
intro 16697
mp 16499 16680 16698
intro 16699
mp 16502 16519 16700
intro 16701
mp 16505 16514 16702
intro 16703
mp 16508 16509 16704
intro 16705
mp 16447 16448 16706
intro 16707
intro 16708
mp 1280 3390 3390
intro 16710
intro 16711
mp 15578 3390 16712
intro 16713
dne 16714
mp 1280 16709 16715
intro 16716
mp 1586 3390 3390
intro 16718
intro 16719
mp 15578 3390 16720
intro 16721
dne 16722
mp 1586 16717 16723
intro 16724
mp 15579 16725 3390
mp 16394 3390 16726
intro 16727
gen 16728
mp 15581 3390 16729
intro 16730
dne 16731
intro 16732
mp 15584 3390 3390
intro 16734
intro 16735
mp 15586 3390 16736
intro 16737
dne 16738
mp 15584 16733 16739
intro 16740
mp 15582 3390 3390
intro 16742
intro 16743
mp 15586 3390 16744
intro 16745
dne 16746
mp 15582 16741 16747
intro 16748
mp 15587 3390 3390
intro 16750
intro 16751
mp 15589 3390 16752
intro 16753
dne 16754
mp 15587 16749 16755
intro 16756
mp 1417 3390 3390
intro 16758
intro 16759
mp 15589 3390 16760
intro 16761
dne 16762
mp 1417 16757 16763
intro 16764
mp 15590 3390 3390
intro 16766
intro 16767
mp 15592 3390 16768
intro 16769
dne 16770
mp 15590 16765 16771
intro 16772
mp 1571 3390 3390
intro 16774
intro 16775
mp 15592 3390 16776
intro 16777
dne 16778
mp 1571 16773 16779
intro 16780
mp 15593 16781 3390
mp 16368 3390 16782
intro 16783
gen 16784
mp 15595 3390 16785
intro 16786
dne 16787
mp 16343 3390 16788
intro 16789
gen 16790
mp 15953 16340 16791
intro 16792
dne 16793
mp 16180 3390 16794
intro 16795
gen 16796
mp 930 3390 16797
intro 16798
dne 16799
mp 16011 3390 16800
intro 16801
mp 1482 16161 16802
intro 16803
dne 16804
mp 16011 3390 16805
intro 16806
mp 206 3390 3390
intro 16808
dne 16809
intro 16810
intro 16811
mp 16113 16149 16812
intro 16813
mp 16116 12947 16814
intro 16815
mp 16119 16124 16816
intro 16817
mp 16122 16123 16818
intro 16819
mp 16088 16089 16820
intro 16821
mp 16011 3390 16822
intro 16823
mp 207 16807 16824
intro 16825
dne 16826
mp 16011 3390 16827
intro 16828
imp 722 2023
imp 1427 16830
spec 14935 17 14936
spec 16831 51 16832
mp 1480 16833 3390
mp 1466 16834 3390
mp 14923 14924 16835
intro 16836
dne 16837
intro 16838
intro 16839
mp 16113 16149 16840
intro 16841
mp 16116 12947 16842
intro 16843
mp 16119 16124 16844
intro 16845
mp 16122 16123 16846
intro 16847
mp 16088 16089 16848
intro 16849
mp 16011 3390 16850
intro 16851
mp 16051 16829 16852
intro 16853
dne 16854
intro 16855
imp 2244 16183
spec 16857 1 3390
imp 136 201
imp 827 16859
spec 11752 5 11753
spec 16860 17 16861
mp 466 16862 3390
= 752 6
imp 16864 89
all 16865
imp 16866 89
imp 16867 136
spec 355 5 3390
spec 16868 17 16869
mp 673 16870 3390
mp 462 16863 16871
mp 510 16858 16872
intro 16873
gen 16874
mp 16021 16856 16875
intro 16876
gen 16877
intro 16878
gen 16879
mp 16030 16050 16880
mp 16014 16027 16881
gen 16882
mp 1874 16010 16883
intro 16884
* 648 17
+ 16886 1
= 16887 163
imp 16888 89
all 16889
imp 16890 89
= 1858 16886
imp 16892 89
all 16893
imp 16894 89
* 650 127
= 1140 16896
imp 16897 89
all 16898
imp 16899 89
+ 16896 1
= 16901 5
imp 16902 89
all 16903
imp 16904 89
= 1140 5
imp 16906 89
all 16907
imp 16908 89
imp 16905 16909
imp 16900 16910
* 599 142
s 16912
+ 16913 1
= 16914 17
imp 16915 89
all 16916
imp 16917 89
= 16914 5
imp 16919 89
all 16920
imp 16921 89
imp 123 16922
imp 16918 16923
all 16924
s 163
spec 140 16926 3390
spec 16925 12695 16927
spec 16911 70 16928
+ 161 51
+ 16930 1
= 16931 16886
imp 16932 89
all 16933
imp 16934 89
= 1858 16930
imp 16936 89
all 16937
imp 16938 89
+ 1138 51
= 1140 16940
imp 16941 89
all 16942
imp 16943 89
+ 16940 1
= 16945 5
imp 16946 89
all 16947
imp 16948 89
imp 16949 16909
imp 16944 16950
+ 163 51
spec 16925 16952 16927
spec 16951 12695 16953
= 16926 16952
= 1857 1
imp 16956 16909
spec 125 16926 3390
spec 16957 16952 16958
+ 51 11257
= 1 16930
= 16930 1
+ 11257 51
+ 2398 1
+ 1 2398
= 16964 16965
spec 15 11257 3390
spec 16966 51 16967
= 16930 16218
spec 10500 5 10501
refl 16952
law 16971
subst 16969 163 11257 16970 16972
subst 16962 16963 16960 16968 16973
subst 16961 16952 16960 16974 16972
s 11257
+ 2398 51
= 1 16977
= 16977 1
+ 11257 0
s 16980
+ 2398 0
s 16982
= 16983 208
add0 11257
law 16985
refl 16981
law 16987
subst 16984 16980 11257 16986 16988
addS 11257 0
law 16990
subst 16979 16981 16976 16989 16991
refl 16963
law 16993
subst 16978 16963 16976 16992 16994
= 1857 208
refl 16926
law 16997
subst 16996 163 11257 16970 16998
subst 16956 16976 16963 16995 16999
subst 16956 16963 16960 16968 17000
subst 16956 16960 16952 16975 17001
mp 16955 16959 17002
mp 16939 16954 17003
+ 161 17
+ 17005 1
= 17006 16886
imp 17007 89
all 17008
imp 17009 89
= 16931 17005
imp 17011 89
all 17012
imp 17013 89
+ 1138 127
= 16945 17015
imp 17016 89
all 17017
imp 17018 89
+ 17015 1
= 17020 5
imp 17021 89
all 17022
imp 17023 89
imp 17024 16949
imp 17019 17025
+ 16912 51
+ 17027 1
= 17028 17
imp 17029 89
all 17030
imp 17031 89
= 17028 5
imp 17033 89
all 17034
imp 17035 89
imp 123 17036
imp 17032 17037
all 17038
+ 163 5
spec 140 16952 3390
spec 17039 17040 17041
spec 17026 12695 17042
= 162 161
imp 17044 89
all 17045
imp 17046 89
+ 1138 1
= 17048 1138
imp 17049 89
all 17050
imp 17051 89
+ 1138 5
= 16945 17053
imp 17054 89
all 17055
imp 17056 89
imp 332 17057
imp 17052 17058
+ 16912 1
= 17060 16912
imp 17061 89
all 17062
imp 17063 89
+ 16912 17
+ 17065 1
+ 16912 5
= 17066 17067
imp 17068 89
all 17069
imp 17070 89
imp 123 17071
imp 17064 17072
all 17073
* 606 282
+ 17075 1
= 17076 127
imp 17077 89
all 17078
imp 17079 89
+ 17075 17
+ 17081 1
= 17082 150
imp 17083 89
all 17084
imp 17085 89
imp 123 17086
imp 17080 17087
all 17088
all 17089
spec 159 163 3390
spec 17090 163 17091
spec 17074 51 17092
spec 17059 5 17093
spec 107 163 3390
mp 17047 17094 17095
mp 328 17096 3390
mp 17014 17043 17097
= 17040 12695
= 17005 1
imp 17100 17024
spec 125 17040 3390
spec 17101 12695 17102
+ 5 11257
= 1 16886
= 16886 1
+ 51 127
* 17107 5
+ 51 142
* 17109 17
= 17110 1
+ 248 163
+ 16195 161
= 17113 1
+ 5 163
+ 17 161
= 17116 25
refl 17115
law 17118
subst 17117 163 11257 16970 17119
+ 1 161
= 17113 17121
spec 56 5 3390
refl 17112
law 17124
subst 17122 248 5 17123 17125
subst 17114 17115 17104 17120 17126
* 17109 1
+ 55 1428
= 17128 17129
* 8295 1
+ 55 59
= 17131 17132
all 17133
spec 80 51 3390
spec 17134 127 17135
spec 17130 5 17136
subst 17111 17112 17104 17127 17137
= 16886 1379
= 648 1
+ 127 51
spec 13457 51 13458
+ 142 51
= 1 17143
= 17143 1
s 6424
s 6643
= 17147 208
refl 17146
law 17149
subst 17148 6424 127 6646 17150
addS 127 0
law 17152
subst 17145 17146 386 17151 17153
refl 17141
law 17155
subst 17144 17141 386 17154 17156
subst 17140 17141 17107 17142 17157
refl 12695
law 17159
subst 17139 386 17107 17158 17160
subst 17106 17108 17104 17138 17161
subst 17105 12695 17104 17162 17160
+ 11257 5
spec 16966 5 16967
= 17005 42
refl 17040
law 17167
subst 17166 163 11257 16970 17168
subst 17100 17164 17104 17165 17169
subst 17100 17104 12695 17163 17170
mp 17099 17103 17171
mp 17010 17098 17172
mp 16935 17004 17173
mp 16895 16929 17174
= 2796 142
imp 17176 89
all 17177
imp 17178 89
= 16901 2186
imp 17180 89
all 17181
imp 17182 89
imp 136 17183
imp 17179 17184
= 2778 282
imp 17186 89
all 17187
imp 17188 89
* 876 17
+ 17190 1
= 17191 2154
imp 17192 89
all 17193
imp 17194 89
imp 123 17195
imp 17189 17196
all 17197
= 2762 127
imp 17199 89
all 17200
imp 17201 89
* 1296 17
+ 17203 1
= 17204 163
imp 17205 89
all 17206
imp 17207 89
imp 123 17208
imp 17202 17209
all 17210
all 17211
spec 172 386 3390
spec 17212 17 17213
spec 17198 5 17214
spec 17185 1 17215
mp 1856 17216 3390
mp 123 17217 3390
mp 16891 17175 17218
intro 17219
intro 17220
intro 17221
gen 17222
gen 17223
gen 17224
gen 17225
mp 1869 16885 17226
intro 17227
= 59 15084
imp 17229 89
all 17230
imp 17231 89
imp 17232 1682
all 17233
= 1773 282
imp 17235 89
all 17236
imp 17237 89
imp 17238 1778
imp 15217 17239
imp 17234 17240
imp 15046 17241
+ 777 127
= 59 17243
imp 17244 89
all 17245
imp 17246 89
imp 17247 1682
all 17248
= 7706 606
imp 17250 89
all 17251
imp 17252 89
imp 15202 15101
imp 17253 17254
imp 17249 17255
imp 15134 17256
all 17257
= 59 1249
imp 17259 89
all 17260
imp 17261 89
= 1 810
imp 1628 17263
imp 17262 17264
all 17265
imp 17266 89
imp 15179 17267
imp 17268 89
= 7780 127
imp 17270 89
all 17271
imp 17272 89
= 7780 17
imp 17274 89
all 17275
imp 17276 89
imp 17277 15184
imp 17273 17278
imp 1684 17279
imp 17269 17280
all 17281
all 17282
spec 1695 282 3390
spec 17283 142 17284
spec 17258 127 17285
spec 17242 17 17286
mp 1707 17287 3390
mp 1717 17288 3390
mp 1831 17289 3390
mp 1835 17290 3390
mp 1559 15278 17291
intro 17292
mp 1838 15294 17293
intro 17294
intro 17295
= 1727 1
add0 142
law 17298
= 1727 1344
refl 1677
law 17301
subst 17300 127 0 3390 17302
subst 17297 6643 142 17299 17303
subst 1777 1677 142 17304 3390
mp 1831 17296 17305
intro 17306
spec 102 282 3390
subst 1777 0 127 16685 17308
mp 1835 17307 17309
intro 17310
= 0 1708
= 319 12379
imp 17313 89
all 17314
imp 17315 89
spec 10599 1708 10600
= 319 10356
imp 17318 89
all 17319
imp 17320 89
imp 332 17321
imp 11819 17322
spec 339 142 3390
spec 17323 127 17324
= 0 142
imp 17326 89
= 2 282
imp 17328 89
all 17329
imp 17330 89
spec 10617 142 10618
spec 112 142 3390
mp 17331 17332 17333
subst 206 0 142 3390 10623
mp 1509 3390 17335
intro 17336
mp 17327 17334 17337
mp 11790 17325 17338
= 0 127
imp 17340 89
= 2 142
imp 17342 89
all 17343
imp 17344 89
spec 10617 127 10618
spec 112 127 3390
mp 17345 17346 17347
subst 206 0 127 3390 10623
mp 1350 3390 17349
intro 17350
mp 17341 17348 17351
mp 447 17339 17352
mp 17316 17317 17353
= 1 12379
refl 1708
law 17356
subst 17355 1708 0 3390 17357
mp 17312 17354 17358
intro 17359
dne 17360
mp 1350 17311 17361
mp 1841 3390 17362
intro 17363
= 1727 12776
subst 17365 142 0 3390 17302
subst 17297 14373 127 14438 17366
subst 1777 1677 127 17367 3390
mp 1835 17296 17368
intro 17369
subst 12198 142 0 3390 12790
subst 1777 0 142 17371 17308
mp 1831 17370 17372
mp 1841 3390 17373
intro 17374
mp 1553 17364 17375
intro 17376
dne 17377
intro 17378
imp 15050 1350
imp 15052 1350
imp 1292 15069
all 17382
all 17383
imp 17384 1312
imp 17385 89
imp 17386 89
imp 262 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
imp 17395 15086
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 17400 15104
imp 17401 89
imp 17402 89
imp 17381 17403
imp 17404 89
imp 17405 89
imp 17380 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
imp 510 15119
imp 17411 17412
imp 15046 17413
imp 15139 1233
= 15084 0
imp 17416 1233
imp 1180 15156
all 17418
all 17419
imp 17420 1367
imp 17421 89
imp 17422 89
imp 262 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
all 17429
imp 17430 89
+ 777 606
= 64 17432
imp 17433 89
imp 17431 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
imp 17416 89
imp 17440 15184
imp 15179 17441
imp 17442 89
imp 17439 17443
imp 17444 89
imp 17445 89
imp 17417 17446
imp 17447 89
imp 17448 89
imp 17415 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
= 7706 15084
imp 17455 89
all 17456
imp 17457 89
imp 466 17458
imp 17454 17459
imp 15134 17460
all 17461
= 8248 51
imp 17463 89
all 17464
imp 17465 89
imp 17466 1233
* 5 2581
s 17468
+ 17469 1
= 17470 288
imp 17471 89
all 17472
imp 17473 89
+ 293 17468
= 142 17475
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
imp 17474 17480
imp 17481 89
imp 281 17482
imp 1180 17483
all 17484
all 17485
imp 17486 1367
imp 17487 89
imp 17488 89
imp 262 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
imp 17497 1637
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 1387 2554
imp 2475 17503
imp 17504 89
imp 17502 17505
imp 17506 89
imp 17507 89
imp 1351 17508
imp 17509 89
imp 17510 89
imp 17467 17511
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
imp 466 17273
imp 17516 17517
imp 17269 17518
all 17519
all 17520
spec 1666 282 3390
spec 17521 1677 17522
spec 17462 5 17523
spec 17414 1 17524
mp 1707 17525 3390
mp 1792 17526 3390
mp 466 17527 3390
mp 15039 17379 17528
intro 17529
mp 1717 3390 3390
intro 17531
intro 17532
mp 1719 3390 17533
intro 17534
dne 17535
mp 1717 17530 17536
intro 17537
mp 1709 3390 3390
intro 17539
intro 17540
mp 1719 3390 17541
intro 17542
dne 17543
mp 1709 17538 17544
intro 17545
mp 1720 17546 3390
intro 17547
intro 17548
intro 17549
intro 17550
intro 17551
gen 17552
gen 17553
gen 17554
gen 17555
gen 17556
gen 17557
mp 1852 17228 17558
intro 17559
= 51 127
= 51 1
imp 17562 89
imp 2023 17563
spec 204 51 3390
spec 17564 127 17565
mp 1427 3390 3390
intro 17567
intro 17568
mp 1634 3390 17569
intro 17570
dne 17571
mp 1427 17566 17572
imp 14299 89
spec 1683 127 3390
imp 1287 14196
imp 14200 17576
imp 1597 14206
imp 14210 17578
all 17579
spec 1675 127 3390
spec 17580 17 17581
spec 17577 5 17582
mp 1660 17583 3390
mp 1688 17584 3390
mp 17574 17575 17585
mp 1432 17586 3390
subst 1629 127 51 17587 16684
mp 17561 17573 17588
intro 17589
intro 17590
intro 17591
intro 17592
intro 17593
gen 17594
gen 17595
gen 17596
gen 17597
mp 1696 17560 17598
intro 17599
= 1283 1677
imp 17601 89
all 17602
imp 17603 89
* 142 8
= 17605 14296
spec 17602 8 3390
* 282 18
= 17608 1
+ 2186 1428
+ 7540 2154
= 17611 1
= 2155 143
refl 2197
law 17614
subst 17613 1428 17 3390 17615
+ 1 2154
= 17611 17617
refl 17610
law 17619
subst 17618 2186 127 3390 17620
subst 17612 2197 14296 17616 17621
= 14595 14592
* 599 8
+ 10356 1554
= 17624 17625
all 17626
spec 74 142 3390
spec 17627 5 17628
spec 17623 1 17629
subst 17609 17610 14296 17622 17630
mp 17606 17607 17631
intro 17632
mp 17604 3390 17633
intro 17634
gen 17635
mp 1687 3390 17636
intro 17637
dne 17638
mp 17574 3390 17639
intro 17640
gen 17641
mp 344 3390 17642
intro 17643
dne 17644
intro 17645
intro 17646
gen 17647
gen 17648
gen 17649
mp 1676 17600 17650
intro 17651
imp 15342 206
imp 1660 89
imp 15626 206
all 17655
imp 1288 17656
spec 1626 127 3390
spec 17657 17 17658
mp 17654 17659 3390
spec 17653 5 17660
mp 1656 17661 3390
subst 201 5 0 17662 3390
mp 16034 16042 17663
mp 112 17664 12884
mp 195 16038 17665
intro 17666
dne 17667
intro 17668
dne 17669
intro 17670
intro 17671
intro 17672
gen 17673
gen 17674
gen 17675
gen 17676
mp 1667 17652 17677
intro 17678
imp 1233 1468
= 1058 127
imp 17681 89
imp 16067 17682
imp 17683 89
imp 17684 89
all 17685
imp 17686 89
imp 1234 17654
imp 1427 17688
imp 17689 89
imp 17687 17690
imp 17691 89
imp 17692 89
imp 17680 17693
imp 17694 89
imp 17695 89
imp 16052 17696
imp 17697 89
imp 1348 1468
imp 1350 1468
imp 266 1265
all 17701
all 17702
imp 17703 968
imp 17704 89
imp 17705 89
imp 262 17706
imp 17707 89
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 17714 1637
imp 17715 89
imp 17716 89
all 17717
imp 17718 89
imp 17719 1645
imp 17720 89
imp 17721 89
imp 17700 17722
imp 17723 89
imp 17724 89
imp 17699 17725
imp 17726 89
imp 17727 1233
imp 1403 17728
imp 1725 1509
imp 11418 1509
imp 15674 1746
all 17732
all 17733
imp 17734 15693
imp 17735 89
imp 17736 89
imp 262 17737
imp 17738 89
imp 17739 89
all 17740
imp 17741 89
imp 17742 89
all 17743
imp 17744 89
= 1058 599
imp 17746 89
imp 17745 17747
imp 17748 89
imp 17749 89
all 17750
imp 17751 89
= 1773 127
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
imp 11419 17757
imp 1771 17758
imp 17759 89
imp 17752 17760
imp 17761 89
imp 17762 89
imp 17731 17763
imp 17764 89
imp 17765 89
imp 17730 17766
imp 17767 89
imp 1808 16346
imp 17769 89
imp 17770 89
all 17771
imp 17772 89
imp 11419 1778
imp 1771 17774
imp 17775 89
imp 17773 17776
imp 17777 89
imp 17778 89
imp 16344 17779
imp 17780 89
imp 17781 89
imp 1793 17782
imp 17783 89
imp 17784 12406
imp 17768 17785
all 17786
all 17787
imp 11852 1350
= 1058 606
imp 17790 89
imp 17395 17791
imp 17792 89
imp 17793 89
all 17794
imp 17795 89
= 7706 127
imp 17797 89
all 17798
imp 17799 89
imp 17800 89
imp 16377 17801
imp 15095 17802
imp 17803 89
imp 17796 17804
imp 17805 89
imp 17806 89
imp 17789 17807
imp 17808 89
imp 17809 89
imp 17380 17810
imp 17811 89
imp 15083 16371
imp 17813 89
imp 17814 89
all 17815
imp 17816 89
imp 16377 15101
imp 15095 17818
imp 17819 89
imp 17817 17820
imp 17821 89
imp 17822 89
imp 16369 17823
imp 17824 89
imp 17825 89
imp 15051 17826
imp 17827 89
imp 17828 1610
imp 17812 17829
all 17830
all 17831
all 17832
imp 15139 1350
imp 15836 1543
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
imp 17273 89
imp 1553 17840
imp 15179 17841
imp 17842 89
imp 17839 17843
imp 17844 89
imp 17845 89
imp 1510 17846
imp 17847 89
imp 17848 89
imp 17834 17849
imp 17850 89
imp 15170 1588
imp 17852 89
imp 17853 89
all 17854
imp 17855 89
imp 1553 15184
imp 15179 17857
imp 17858 89
imp 17856 17859
imp 17860 89
imp 17861 89
imp 1572 17862
imp 17863 89
imp 17864 89
imp 15140 17865
imp 17866 89
imp 17867 1610
imp 17851 17868
all 17869
all 17870
all 17871
all 17872
spec 1617 127 3390
spec 17873 17 17874
spec 17833 5 17875
spec 17788 1 17876
spec 1613 0 17877
spec 17729 17 17878
mp 1444 17879 3390
mp 16052 3390 12946
mp 17680 3390 12946
imp 16093 306
imp 17883 89
imp 17884 89
imp 262 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
= 16195 17
imp 17894 89
imp 17893 17895
imp 17896 89
spec 17685 51 3390
spec 317 127 3390
mp 17893 3390 17899
spec 56 17 3390
mp 17894 17900 17901
intro 17902
mp 17897 17898 17903
intro 17904
mp 17687 3390 17905
mp 17689 17906 14903
intro 17907
mp 17692 17882 17908
intro 17909
mp 17695 17881 17910
intro 17911
mp 17698 17880 17912
mp 1415 3390 17913
intro 17914
gen 17915
mp 1621 3390 17916
intro 17917
dne 17918
intro 17919
gen 17920
intro 17921
gen 17922
gen 17923
mp 1627 17679 17924
intro 17925
imp 1507 89
= 8 282
imp 17928 89
all 17929
imp 17930 89
imp 17931 6642
imp 14414 17932
spec 229 127 3390
spec 17933 5 17934
imp 1541 2383
all 17936
imp 17937 1329
imp 1329 17937
imp 17939 89
imp 17938 17940
imp 1586 1587
all 17942
imp 1760 16345
all 17944
imp 17745 1700
all 17946
imp 17947 12651
imp 12651 17947
imp 17949 89
imp 17948 17950
imp 17951 89
imp 1778 17952
imp 17945 17953
imp 11419 17954
imp 1771 17955
imp 15083 16370
all 17957
imp 15721 15069
all 17959
all 17960
imp 17961 15740
imp 17962 89
imp 17963 89
imp 262 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 17972 7383
all 17973
imp 17974 15757
imp 15757 17974
imp 17976 89
imp 17975 17977
imp 17978 89
imp 15101 17979
imp 17958 17980
imp 16377 17981
imp 15095 17982
all 17983
imp 15773 15156
all 17985
all 17986
imp 17987 15792
imp 17988 89
imp 17989 89
imp 262 17990
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
all 17996
imp 17997 89
imp 17998 584
all 17999
imp 18000 15809
imp 15809 18000
imp 18002 89
imp 18001 18003
imp 18004 89
imp 15184 18005
imp 15822 18006
imp 1234 18007
imp 15179 18008
all 18009
all 18010
imp 1011 17483
all 18012
all 18013
imp 18014 1046
imp 18015 89
imp 18016 89
imp 262 18017
imp 18018 89
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
imp 18025 1280
all 18026
imp 1292 17483
all 18028
all 18029
imp 18030 1312
imp 18031 89
imp 18032 89
imp 262 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
imp 18041 584
all 18042
imp 18043 1329
imp 1329 18043
imp 18045 89
imp 18044 18046
imp 18047 89
imp 2554 18048
imp 18027 18049
imp 1234 18050
imp 2475 18051
all 18052
all 18053
all 18054
spec 1342 282 3390
spec 18055 127 18056
spec 18011 142 18057
spec 17984 5 18058
spec 17956 1 18059
= 1721 5
imp 18061 89
all 18062
imp 18063 89
imp 18064 89
imp 18065 12424
spec 646 282 3390
spec 18066 51 18067
mp 17927 18068 3390
mp 1552 18060 18069
mp 1553 18070 3390
imp 11418 1233
imp 1760 16346
imp 18073 89
imp 18074 89
all 18075
imp 18076 89
imp 18077 17776
imp 18078 89
imp 18079 89
imp 18072 18080
imp 18081 89
imp 18082 89
imp 1726 18083
imp 18084 89
imp 18085 17945
imp 17828 17958
all 18087
imp 15195 15822
all 18089
all 18090
spec 1449 282 3390
spec 18091 142 18092
spec 18088 5 18093
spec 18086 1 18094
mp 1609 18095 3390
mp 17943 18071 18096
imp 18085 17775
imp 17828 17819
all 18099
imp 15195 15186
all 18101
all 18102
spec 1454 282 3390
spec 18103 142 18104
spec 18100 5 18105
spec 18098 1 18106
mp 1609 18107 3390
mp 1552 18108 18069
mp 1553 18109 3390
mp 1598 18097 18110
mp 17938 3390 3390
intro 18112
intro 18113
mp 17941 18111 18114
intro 18115
dne 18116
imp 17745 16346
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
imp 18122 17776
imp 18123 89
imp 18124 89
imp 17731 18125
imp 18126 89
imp 18127 89
imp 17730 18128
imp 18129 89
imp 18130 17947
imp 15083 7383
all 18132
imp 17828 18133
all 18134
imp 15170 584
all 18136
imp 15195 18137
all 18138
all 18139
spec 1461 282 3390
spec 18140 142 18141
spec 18135 127 18142
spec 18131 17 18143
mp 1570 18144 3390
mp 17937 18117 18145
mp 1329 17935 18146
imp 1586 2383
all 18148
imp 18149 11634
imp 11634 18149
imp 18151 89
imp 18150 18152
imp 1541 1542
all 18154
imp 17745 16345
all 18156
imp 1760 1700
all 18158
imp 18159 12647
imp 12647 18159
imp 18161 89
imp 18160 18162
imp 18163 89
imp 1778 18164
imp 18157 18165
imp 11419 18166
imp 1771 18167
imp 17395 7383
all 18169
imp 18170 1329
imp 1329 18170
imp 18172 89
imp 18171 18173
imp 18174 89
imp 15101 18175
imp 17958 18176
imp 16377 18177
imp 15095 18178
all 18179
imp 15674 15156
all 18181
all 18182
imp 18183 15693
imp 18184 89
imp 18185 89
imp 262 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
all 18192
imp 18193 89
imp 18194 584
all 18195
imp 18196 14342
imp 14342 18196
imp 18198 89
imp 18197 18199
imp 18200 89
imp 15184 18201
imp 15822 18202
imp 1234 18203
imp 15179 18204
all 18205
all 18206
spec 18055 5 18056
spec 18207 142 18208
spec 18180 127 18209
spec 18168 17 18210
mp 1552 18211 18069
mp 1553 18212 3390
imp 18130 18157
spec 18088 127 18093
spec 18214 17 18215
mp 1570 18216 3390
mp 18155 18213 18217
imp 18130 17775
spec 18100 127 18105
spec 18219 17 18220
mp 1570 18221 3390
mp 1552 18222 18069
mp 1553 18223 3390
mp 1559 18218 18224
mp 18150 3390 3390
intro 18226
intro 18227
mp 18153 18225 18228
intro 18229
dne 18230
imp 18085 18159
spec 18135 5 18142
spec 18232 1 18233
mp 1609 18234 3390
mp 18149 18231 18235
mp 11634 18147 18236
mp 1610 3390 18237
intro 18238
imp 1586 1471
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
imp 1481 1598
imp 1552 18245
imp 18246 89
imp 18244 18247
imp 18248 89
imp 18249 89
imp 1469 18250
imp 18251 89
imp 18252 89
imp 1571 18253
imp 18254 89
imp 1468 1233
imp 1760 1471
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 1481 1778
imp 1771 18262
imp 18263 89
imp 18261 18264
imp 18265 89
imp 18266 89
imp 18256 18267
imp 18268 89
imp 18269 89
imp 1726 18270
imp 18271 89
imp 18272 1233
imp 15083 1471
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
imp 1481 15101
imp 15095 18279
imp 18280 89
imp 18278 18281
imp 18282 89
imp 18283 89
imp 1469 18284
imp 18285 89
imp 18286 89
imp 15051 18287
imp 18288 89
imp 18289 1415
all 18290
spec 1496 282 3390
spec 18291 5 18292
spec 18273 1 18293
imp 206 1233
= 1379 5
imp 18296 89
imp 1760 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
imp 207 16497
imp 1771 18303
imp 18304 89
imp 18302 18305
imp 18306 89
imp 18307 89
imp 18295 18308
imp 18309 89
imp 18310 89
imp 1726 18311
imp 18312 89
subst 18313 142 0 3390 3390
mp 18255 18294 18314
subst 2091 5 0 18315 6810
imp 1468 1350
imp 11473 89
imp 1541 18318
imp 18319 89
imp 18320 89
all 18321
imp 18322 89
imp 1481 1559
imp 1552 18324
imp 18325 89
imp 18323 18326
imp 18327 89
imp 18328 89
imp 18317 18329
imp 18330 89
imp 18331 89
imp 1508 18332
imp 18333 89
imp 1468 1509
imp 17745 1471
imp 18336 89
imp 18337 89
all 18338
imp 18339 89
imp 18340 18264
imp 18341 89
imp 18342 89
imp 18335 18343
imp 18344 89
imp 18345 89
imp 17730 18346
imp 18347 89
imp 18348 1509
spec 18291 127 18292
spec 18349 17 18350
imp 206 1509
= 10478 5
imp 18353 89
imp 17745 18354
imp 18355 89
imp 18356 89
all 18357
imp 18358 89
= 1773 142
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
imp 207 18364
imp 1771 18365
imp 18366 89
imp 18359 18367
imp 18368 89
imp 18369 89
imp 18352 18370
imp 18371 89
imp 18372 89
imp 17730 18373
imp 18374 89
subst 18375 142 0 3390 3390
mp 18334 18351 18376
subst 6642 0 5 18316 18377
mp 1610 3390 18378
intro 18379
mp 1553 18239 18380
intro 18381
dne 18382
mp 1610 3390 18383
intro 18384
imp 18085 1726
imp 17828 15051
all 18387
imp 15195 15140
all 18389
all 18390
spec 1501 282 3390
spec 18391 142 18392
spec 18388 5 18393
spec 18386 1 18394
mp 1609 18395 3390
mp 1507 18396 3390
subst 2091 5 0 18397 6810
imp 18130 17730
spec 18388 127 18393
spec 18399 17 18400
mp 1570 18401 3390
mp 1507 18402 3390
subst 6642 0 5 18398 18403
mp 1610 3390 18404
intro 18405
mp 17927 18385 18406
intro 18407
dne 18408
intro 18409
intro 18410
gen 18411
gen 18412
gen 18413
gen 18414
gen 18415
gen 18416
mp 1618 17926 18417
intro 18418
mp 1414 3390 3390
intro 18420
mp 1435 3390 3390
intro 18422
intro 18423
mp 1437 3390 18424
intro 18425
dne 18426
mp 1435 18421 18427
intro 18428
mp 1423 3390 3390
intro 18430
intro 18431
mp 1437 3390 18432
intro 18433
dne 18434
mp 1423 18429 18435
intro 18436
mp 1438 3390 3390
intro 18438
intro 18439
mp 1440 3390 18440
intro 18441
dne 18442
mp 1438 18437 18443
intro 18444
mp 1440 3390 16760
intro 18446
dne 18447
mp 1417 18445 18448
intro 18449
mp 1441 3390 3390
intro 18451
intro 18452
mp 1443 3390 18453
intro 18454
dne 18455
mp 1441 18450 18456
intro 18457
mp 1416 3390 3390
intro 18459
intro 18460
mp 1443 3390 18461
intro 18462
dne 18463
mp 1416 18458 18464
intro 18465
mp 1444 18466 3390
intro 18467
intro 18468
gen 18469
gen 18470
gen 18471
gen 18472
mp 1502 18419 18473
intro 18474
mp 1468 3390 10623
intro 18476
mp 1484 3390 3390
intro 18478
intro 18479
mp 1486 3390 18480
intro 18481
dne 18482
mp 1484 18477 18483
intro 18484
mp 1476 3390 3390
intro 18486
intro 18487
mp 1486 3390 18488
intro 18489
dne 18490
mp 1476 18485 18491
intro 18492
mp 1487 3390 3390
intro 18494
intro 18495
mp 1489 3390 18496
intro 18497
dne 18498
mp 1487 18493 18499
intro 18500
mp 1469 3390 3390
intro 18502
intro 18503
mp 1489 3390 18504
intro 18505
dne 18506
mp 1469 18501 18507
intro 18508
mp 1490 3390 3390
intro 18510
intro 18511
mp 1492 3390 18512
intro 18513
dne 18514
mp 1490 18509 18515
intro 18516
mp 1467 3390 3390
intro 18518
intro 18519
mp 1492 3390 18520
intro 18521
dne 18522
mp 1467 18517 18523
intro 18524
mp 1493 18525 3390
intro 18526
gen 18527
gen 18528
gen 18529
mp 1497 18475 18530
intro 18531
spec 582 5 3390
imp 1378 1380
imp 1570 18534
= 1379 599
imp 18536 89
imp 17745 18537
imp 18538 89
imp 18539 89
all 18540
imp 18541 89
imp 11419 16497
imp 1771 18543
imp 18544 89
imp 18542 18545
imp 18546 89
imp 18547 89
imp 17731 18548
imp 18549 89
imp 18550 89
imp 17730 18551
imp 18552 89
imp 1541 1587
imp 18553 18554
all 18555
imp 15050 1233
imp 11852 1233
imp 1180 15069
all 18559
all 18560
imp 18561 1367
imp 18562 89
imp 18563 89
imp 262 18564
imp 18565 89
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
= 1379 606
imp 18573 89
imp 18572 18574
imp 18575 89
imp 18576 89
all 18577
imp 18578 89
imp 15202 89
imp 16377 18580
imp 15095 18581
imp 18582 89
imp 18579 18583
imp 18584 89
imp 18585 89
imp 18558 18586
imp 18587 89
imp 18588 89
imp 18557 18589
imp 18590 89
imp 1808 16345
imp 18591 18592
all 18593
all 18594
imp 17431 1381
imp 18596 89
imp 18597 89
all 18598
imp 18599 89
imp 17277 89
imp 1387 18601
imp 15179 18602
imp 18603 89
imp 18600 18604
imp 18605 89
imp 18606 89
imp 1351 18607
imp 18608 89
imp 18609 89
imp 17415 18610
imp 18611 89
imp 18612 15768
all 18613
all 18614
all 18615
spec 1409 142 3390
spec 18616 127 18617
spec 18595 17 18618
spec 18556 5 18619
spec 18535 1 18620
mp 1403 18621 3390
mp 1224 18622 3390
mp 1280 18533 18623
intro 18624
intro 18625
gen 18626
intro 18627
gen 18628
gen 18629
gen 18630
gen 18631
mp 1462 18532 18632
intro 18633
mp 1234 17567 3390
intro 18635
mp 1435 18636 18427
intro 18637
mp 1423 18638 18435
intro 18639
mp 1438 18640 18443
intro 18641
mp 1417 18642 18448
intro 18643
mp 1441 18644 18456
intro 18645
mp 1416 18646 18464
intro 18647
mp 1444 18648 3390
intro 18649
intro 18650
intro 18651
gen 18652
gen 18653
gen 18654
gen 18655
mp 1455 18634 18656
intro 18657
intro 18623
gen 18659
intro 18660
gen 18661
gen 18662
gen 18663
gen 18664
mp 1450 18658 18665
intro 18666
= 11033 142
imp 1354 1199
imp 18669 89
imp 18670 89
imp 262 18671
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
all 18677
imp 18678 89
= 649 1298
imp 18680 89
all 18681
imp 18682 89
+ 1303 142
= 17 18684
imp 18685 89
all 18686
imp 18687 89
imp 18688 89
imp 18683 18689
imp 18690 89
imp 18691 89
imp 1530 18692
imp 18693 89
imp 18694 89
imp 262 18695
imp 18696 89
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
imp 1541 119
imp 18703 18704
= 649 15679
imp 18706 89
all 18707
imp 18708 89
+ 15684 142
= 17 18710
imp 18711 89
all 18712
imp 18713 89
imp 18714 89
imp 18709 18715
imp 18716 89
imp 18717 89
imp 17734 18718
imp 18719 89
imp 18720 89
imp 262 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 17745 119
imp 18729 18730
all 18731
imp 15072 1082
imp 18733 89
imp 18734 89
imp 262 18735
imp 18736 89
imp 18737 89
all 18738
imp 18739 89
imp 18740 89
all 18741
imp 18742 89
imp 15083 119
imp 18743 18744
all 18745
all 18746
spec 1098 282 3390
spec 18747 127 18748
spec 18732 1 18749
spec 18705 5 18750
mp 1378 18751 3390
mp 18679 18752 3390
subst 1542 1 5 18753 3390
intro 18754
mp 1380 3390 3390
intro 18756
intro 18757
mp 1382 3390 18758
intro 18759
dne 18760
mp 1380 18755 18761
intro 18762
mp 1378 3390 3390
intro 18764
intro 18765
mp 1382 3390 18766
intro 18767
dne 18768
mp 1378 18763 18769
intro 18770
mp 1383 18771 3390
mp 18668 3390 18772
intro 18773
gen 18774
mp 1385 3390 18775
intro 18776
dne 18777
intro 18778
mp 1394 3390 3390
intro 18780
intro 18781
mp 1396 3390 18782
intro 18783
dne 18784
mp 1394 18779 18785
intro 18786
mp 1386 3390 3390
intro 18788
intro 18789
mp 1396 3390 18790
intro 18791
dne 18792
mp 1386 18787 18793
intro 18794
mp 1397 3390 3390
intro 18796
intro 18797
mp 1399 3390 18798
intro 18799
dne 18800
mp 1397 18795 18801
intro 18802
mp 1351 3390 3390
intro 18804
intro 18805
mp 1399 3390 18806
intro 18807
dne 18808
mp 1351 18803 18809
intro 18810
mp 1400 3390 3390
intro 18812
intro 18813
mp 1402 3390 18814
intro 18815
dne 18816
mp 1400 18811 18817
intro 18818
mp 1349 3390 3390
intro 18820
intro 18821
mp 1402 3390 18822
intro 18823
dne 18824
mp 1349 18819 18825
intro 18826
mp 1403 18827 3390
intro 18828
intro 18829
gen 18830
gen 18831
gen 18832
gen 18833
gen 18834
mp 1410 18667 18835
intro 18836
imp 1279 89
all 18838
imp 770 1527
all 18840
all 18841
imp 18842 864
imp 18843 89
imp 18844 89
imp 262 18845
imp 18846 89
imp 18847 89
all 18848
imp 18849 89
imp 18850 89
all 18851
imp 18852 89
imp 18853 89
all 18854
imp 18855 89
spec 922 142 3390
spec 18856 5 18857
imp 15704 89
all 18859
imp 770 1746
all 18861
all 18862
imp 18863 864
imp 18864 89
imp 18865 89
imp 262 18866
imp 18867 89
imp 18868 89
all 18869
imp 18870 89
imp 18871 89
all 18872
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
spec 922 282 3390
spec 18877 142 18878
= 13628 282
imp 18880 89
all 18881
imp 18882 89
= 13628 2403
imp 18884 89
all 18885
imp 18886 89
* 10386 1
= 18888 163
imp 18889 89
all 18890
imp 18891 89
imp 18892 15100
imp 1234 18893
* 161 1
= 18895 2186
imp 18896 89
all 18897
imp 18898 89
imp 18899 927
imp 1387 18900
all 18901
spec 1243 5 3390
spec 18902 599 18903
spec 18894 17 18904
subst 11472 11033 142 3390 11477
subst 12660 11033 0 11475 18906
mp 1509 3390 18907
intro 18908
mp 1916 18905 18909
= 18888 5
imp 18911 89
all 18912
imp 18913 89
subst 18914 142 11033 18906 3390
mp 18887 18910 18915
mp 17756 3390 18916
intro 18917
= 13628 5
imp 18919 89
all 18920
imp 18921 89
= 18888 17
imp 18923 89
all 18924
imp 18925 89
imp 927 18914
imp 18926 18927
* 10401 1
= 18929 17
imp 18930 89
all 18931
imp 18932 89
= 18929 5
imp 18934 89
all 18935
imp 18936 89
imp 927 18937
imp 18933 18938
all 18939
spec 935 937 3390
spec 18940 1 18941
spec 18928 142 18942
imp 16455 1527
all 18944
all 18945
s 10401
+ 18947 1
= 18948 16460
imp 18949 89
all 18950
imp 18951 89
+ 16465 10401
= 17 18953
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
imp 18952 18958
imp 18959 89
imp 18960 89
imp 18946 18961
imp 18962 89
imp 18963 89
imp 262 18964
imp 18965 89
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
= 649 599
imp 18973 89
all 18974
imp 18975 89
= 2796 606
imp 18977 89
all 18978
imp 18979 89
imp 16401 1746
all 18981
all 18982
* 282 1249
s 18984
+ 18985 1
= 18986 16406
imp 18987 89
all 18988
imp 18989 89
+ 16411 18984
= 17 18991
imp 18992 89
all 18993
imp 18994 89
imp 18995 89
imp 18990 18996
imp 18997 89
imp 18998 89
imp 18983 18999
imp 19000 89
imp 19001 89
imp 262 19002
imp 19003 89
imp 19004 89
all 19005
imp 19006 89
imp 19007 89
all 19008
imp 19009 89
imp 15751 18914
imp 19010 19011
imp 18980 19012
= 2778 777
imp 19014 89
all 19015
imp 19016 89
= 184 2720
imp 19018 89
all 19019
imp 19020 89
imp 19021 15069
all 19022
all 19023
s 2745
* 19025 5
s 19026
= 649 19027
imp 19028 89
all 19029
imp 19030 89
* 1 19027
+ 19032 142
= 17 19033
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
imp 19031 19038
imp 19039 89
imp 19040 89
imp 19024 19041
imp 19042 89
imp 19043 89
imp 262 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
imp 15803 927
imp 19052 19053
imp 19017 19054
all 19055
= 184 8059
imp 19057 89
all 19058
imp 19059 89
imp 19060 15156
all 19061
all 19062
s 2727
* 19064 5
s 19065
= 649 19066
imp 19067 89
all 19068
imp 19069 89
* 1 19066
+ 19071 142
= 17 19072
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
imp 19070 19077
imp 19078 89
imp 19079 89
imp 19063 19080
imp 19081 89
imp 19082 89
imp 262 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
imp 19088 89
all 19089
imp 19090 89
imp 15170 927
imp 19091 19092
imp 17202 19093
all 19094
all 19095
imp 17486 1199
imp 19097 89
imp 19098 89
imp 262 19099
imp 19100 89
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
imp 18025 927
imp 19107 19108
imp 147 19109
all 19110
all 19111
all 19112
spec 1231 599 3390
spec 19113 386 19114
spec 19096 282 19115
spec 19056 937 19116
spec 19013 1 19117
= 1503 142
imp 19119 89
all 19120
imp 19121 89
imp 19122 89
spec 18066 127 18067
mp 19123 19124 3390
mp 18976 19118 19125
imp 15657 1199
imp 19127 89
imp 19128 89
imp 262 19129
imp 19130 89
imp 19131 89
all 19132
imp 19133 89
imp 19134 89
all 19135
imp 19136 89
imp 1292 1746
all 19138
all 19139
imp 19140 1312
imp 19141 89
imp 19142 89
imp 262 19143
imp 19144 89
imp 19145 89
all 19146
imp 19147 89
imp 19148 89
all 19149
imp 19150 89
= 16564 16406
imp 19152 89
all 19153
imp 19154 89
+ 16411 16562
= 17 19156
imp 19157 89
all 19158
imp 19159 89
imp 19160 89
imp 19155 19161
imp 19162 89
imp 19163 89
imp 18983 19164
imp 19165 89
imp 19166 89
imp 262 19167
imp 19168 89
imp 19169 89
all 19170
imp 19171 89
imp 19172 89
all 19173
imp 19174 89
imp 19151 19175
spec 16635 127 16636
spec 19176 5 19177
mp 19137 19178 3390
mp 18972 19126 19179
mp 15704 19180 3390
mp 18922 18943 19181
spec 15752 1 3390
mp 15704 19183 3390
mp 455 19182 19184
mp 18883 18918 19185
intro 19186
imp 19151 1542
spec 19188 5 3390
mp 19137 19189 3390
mp 18668 19187 19190
mp 89 3390 19191
intro 19192
gen 19193
mp 18860 18879 19194
intro 19195
dne 19196
mp 89 3390 19197
intro 19198
gen 19199
mp 18839 18858 19200
intro 19201
dne 19202
intro 19203
dne 19204
intro 19205
mp 1330 3390 19206
imp 15668 89
all 19208
spec 18877 17 18878
imp 927 1432
imp 1688 19211
all 19212
spec 935 5 3390
spec 19213 1 19214
spec 933 142 19215
imp 15677 18718
imp 19217 89
imp 19218 89
imp 262 19219
imp 19220 89
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
= 1721 282
imp 19228 89
all 19229
imp 19230 89
= 2796 15726
imp 19232 89
all 19233
imp 19234 89
+ 15731 282
= 17 19236
imp 19237 89
all 19238
imp 19239 89
imp 19240 89
imp 19235 19241
imp 19242 89
imp 19243 89
imp 15724 19244
imp 19245 89
imp 19246 89
imp 262 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
imp 19151 931
imp 19255 19256
imp 19231 19257
= 14100 599
imp 19259 89
all 19260
imp 19261 89
= 649 15778
imp 19263 89
all 19264
imp 19265 89
+ 15783 142
= 17 19267
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
imp 19266 19272
imp 19273 89
imp 19274 89
imp 15776 19275
imp 19276 89
imp 19277 89
imp 262 19278
imp 19279 89
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
all 19284
imp 19285 89
imp 15674 15069
all 19287
all 19288
imp 19289 15693
imp 19290 89
imp 19291 89
imp 262 19292
imp 19293 89
imp 19294 89
all 19295
imp 19296 89
imp 19297 89
all 19298
imp 19299 89
imp 19300 927
imp 19286 19301
imp 19262 19302
all 19303
= 15135 127
imp 19305 89
all 19306
imp 19307 89
= 184 2593
imp 19309 89
all 19310
imp 19311 89
imp 19312 15156
all 19313
all 19314
* 8059 5
s 19316
= 649 19317
imp 19318 89
all 19319
imp 19320 89
* 1 19317
+ 19322 142
= 17 19323
imp 19324 89
all 19325
imp 19326 89
imp 19327 89
imp 19321 19328
imp 19329 89
imp 19330 89
imp 19315 19331
imp 19332 89
imp 19333 89
imp 262 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
all 19340
imp 19341 89
imp 19342 19092
imp 19308 19343
all 19344
all 19345
spec 19113 282 19114
spec 19346 127 19347
spec 19304 5 19348
spec 19258 1 19349
mp 19122 19350 3390
mp 19227 19351 3390
mp 15668 19352 3390
mp 927 19216 19353
spec 453 17 3390
spec 19188 1 3390
mp 15668 19356 3390
mp 1380 19355 19357
intro 19358
mp 455 19354 19359
mp 13101 3390 19360
intro 19361
gen 19362
mp 19209 19210 19363
intro 19364
dne 19365
intro 19366
gen 19367
intro 19368
mp 1331 19207 19369
intro 19370
intro 19371
intro 19372
intro 19373
intro 19374
gen 19375
gen 19376
gen 19377
gen 19378
gen 19379
mp 1343 18837 19380
intro 19381
spec 343 1 3390
= 142 208
imp 19384 89
all 19385
spec 213 127 3390
mp 1387 19387 3390
= 163 17
* 163 208
= 19390 235
* 161 208
* 127 208
= 19392 19393
= 161 127
imp 19394 19395
* 1138 208
= 19397 236
= 1138 5
imp 19398 19399
all 19400
spec 244 163 3390
spec 19401 17 19402
spec 19396 1 19403
= 18895 341
* 161 282
= 19406 1
* 12379 17
= 19408 1
spec 10739 17 10740
subst 19409 161 2398 19410 3390
* 5 11005
= 1 19408
* 11299 17
= 19414 1
* 142 2393
= 19416 1
* 11257 142
* 2398 1
= 19419 7467
spec 13581 127 13582
spec 19420 142 19421
= 19406 10409
refl 11562
law 19424
subst 19423 163 11257 16970 19425
= 1 19406
* 142 70
= 18895 19428
spec 11538 5 11539
spec 19429 142 19430
subst 19427 11562 11553 19431 19425
subst 19417 11562 19418 19426 19432
subst 19417 19418 19412 19422 19433
* 142 7540
= 19435 1428
spec 10739 5 10740
refl 11579
law 19438
subst 19436 2186 10455 19437 19439
* 11299 1
= 19441 7548
spec 11538 142 11539
spec 19442 5 19443
subst 19415 11579 11553 19440 19444
subst 19415 11553 19412 19434 19445
= 19408 1379
spec 10739 127 10740
refl 11502
law 19449
subst 19447 1708 11005 19448 19450
subst 19409 11550 19412 19446 19451
subst 19413 11502 19412 19452 19450
subst 19407 19418 19412 19422 19426
subst 19407 19412 11502 19453 19454
subst 19407 11502 2398 19411 19455
subst 19405 142 208 3390 19456
mp 19391 19404 19457
mp 19389 3390 19458
intro 19459
gen 19460
mp 19386 19388 19461
intro 19462
dne 19463
mp 924 19383 19464
intro 19465
mp 345 3390 19466
intro 19467
gen 19468
mp 1238 3390 19469
intro 19470
dne 19471
intro 19472
intro 19473
gen 19474
gen 19475
gen 19476
mp 1244 19382 19477
intro 19478
spec 18877 1 18878
= 2796 1298
imp 19481 89
all 19482
imp 19483 89
+ 1303 282
= 17 19485
imp 19486 89
all 19487
imp 19488 89
imp 19489 89
imp 19484 19490
imp 19491 89
imp 19492 89
imp 1530 19493
imp 19494 89
imp 19495 89
imp 262 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
all 19502
imp 19503 89
s 2530
+ 19505 1
= 19506 1298
imp 19507 89
all 19508
imp 19509 89
+ 1303 2530
= 17 19511
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
imp 19510 19516
imp 19517 89
imp 19518 89
imp 1530 19519
imp 19520 89
imp 19521 89
imp 262 19522
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
all 19528
imp 19529 89
s 10218
+ 19531 1
= 19532 15679
imp 19533 89
all 19534
imp 19535 89
+ 15684 10218
= 17 19537
imp 19538 89
all 19539
imp 19540 89
imp 19541 89
imp 19536 19542
imp 19543 89
imp 19544 89
imp 17734 19545
imp 19546 89
imp 19547 89
imp 262 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
all 19554
imp 19555 89
imp 17745 14226
imp 19556 19557
= 649 15726
imp 19559 89
all 19560
imp 19561 89
+ 15731 142
= 17 19563
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
imp 19562 19568
imp 19569 89
imp 19570 89
imp 17961 19571
imp 19572 89
imp 19573 89
imp 262 19574
imp 19575 89
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 17972 119
imp 19582 19583
all 19584
imp 15159 1082
imp 19586 89
imp 19587 89
imp 262 19588
imp 19589 89
imp 19590 89
all 19591
imp 19592 89
imp 19593 89
all 19594
imp 19595 89
imp 15170 119
imp 19596 19597
all 19598
all 19599
spec 1098 599 3390
spec 19600 142 19601
spec 19585 341 19602
spec 19558 17 19603
imp 598 1746
all 19605
all 19606
s 12695
= 19532 19608
imp 19609 89
all 19610
imp 19611 89
* 1 19608
+ 19613 10218
= 17 19614
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
imp 19612 19619
imp 19620 89
imp 19621 89
imp 19607 19622
imp 19623 89
imp 19624 89
imp 262 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
+ 1511 606
= 184 19634
imp 19635 89
all 19636
imp 19637 89
imp 19638 1746
all 19639
all 19640
s 7647
+ 19642 1
+ 810 282
s 19644
* 19645 5
s 19646
= 19643 19647
imp 19648 89
all 19649
imp 19650 89
* 1 19647
+ 19652 7647
= 17 19653
imp 19654 89
all 19655
imp 19656 89
imp 19657 89
imp 19651 19658
imp 19659 89
imp 19660 89
imp 19641 19661
imp 19662 89
imp 19663 89
imp 262 19664
imp 19665 89
imp 19666 89
all 19667
imp 19668 89
imp 19669 89
all 19670
imp 19671 89
imp 1808 19672
+ 1730 599
= 184 19674
imp 19675 89
all 19676
imp 19677 89
imp 19678 15069
all 19679
all 19680
s 7704
+ 19682 1
+ 1249 142
s 19684
* 19685 5
s 19686
= 19683 19687
imp 19688 89
all 19689
imp 19690 89
* 1 19687
+ 19692 7704
= 17 19693
imp 19694 89
all 19695
imp 19696 89
imp 19697 89
imp 19691 19698
imp 19699 89
imp 19700 89
imp 19681 19701
imp 19702 89
imp 19703 89
imp 262 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
all 19710
imp 19711 89
imp 16603 19712
all 19713
= 2778 15679
imp 19715 89
all 19716
imp 19717 89
+ 15684 599
= 17 19719
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
imp 19718 19724
imp 19725 89
imp 19726 89
imp 15677 19727
imp 19728 89
imp 19729 89
imp 262 19730
imp 19731 89
imp 19732 89
all 19733
imp 19734 89
imp 19735 89
all 19736
imp 19737 89
imp 770 15156
all 19739
all 19740
imp 19741 864
imp 19742 89
imp 19743 89
imp 262 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
imp 19749 89
all 19750
imp 19751 89
+ 2593 599
= 184 19753
imp 19754 89
all 19755
imp 19756 89
imp 19757 15156
all 19758
all 19759
+ 1511 142
s 19761
* 19762 5
s 19763
= 1140 19764
imp 19765 89
all 19766
imp 19767 89
* 1 19764
+ 19769 1138
= 17 19770
imp 19771 89
all 19772
imp 19773 89
imp 19774 89
imp 19768 19775
imp 19776 89
imp 19777 89
imp 19760 19778
imp 19779 89
imp 19780 89
imp 262 19781
imp 19782 89
imp 19783 89
all 19784
imp 19785 89
imp 19786 89
all 19787
imp 19788 89
imp 19752 19789
all 19790
all 19791
imp 15751 19792
imp 770 17483
all 19794
all 19795
imp 19796 864
imp 19797 89
imp 19798 89
imp 262 19799
imp 19800 89
imp 19801 89
all 19802
imp 19803 89
imp 19804 89
all 19805
imp 19806 89
imp 1134 17483
all 19808
all 19809
imp 19810 1158
imp 19811 89
imp 19812 89
imp 262 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
all 19819
imp 19820 89
imp 19807 19821
all 19822
all 19823
imp 16603 19824
all 19825
spec 1175 599 3390
spec 19826 282 19827
spec 19793 127 19828
mp 19738 19829 3390
spec 19714 5 19830
spec 19673 1 19831
mp 18853 19832 3390
subst 19633 562 142 3390 19833
mp 19530 19604 19834
mp 19504 19835 3390
= 341 341
= 1428 2186
imp 19838 89
spec 19839 1 3390
mp 19837 19840 11429
intro 19841
subst 1287 341 17 19836 19842
mp 1660 3390 19843
intro 19844
gen 19845
mp 18855 19480 19846
intro 19847
dne 19848
mp 345 3390 19849
intro 19850
gen 19851
mp 146 3390 19852
intro 19853
dne 19854
intro 19855
intro 19856
intro 19857
gen 19858
gen 19859
gen 19860
gen 19861
gen 19862
mp 1232 19479 19863
intro 19864
imp 880 1115
all 19866
all 19867
imp 19868 996
imp 19869 89
imp 19870 89
imp 262 19871
imp 19872 89
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
+ 777 876
= 184 19880
imp 19881 89
all 19882
imp 19883 89
imp 19884 1115
all 19885
all 19886
+ 599 648
s 19888
* 19889 5
s 19890
= 1140 19891
imp 19892 89
all 19893
imp 19894 89
* 1 19891
+ 19896 1138
= 17 19897
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
imp 19895 19902
imp 19903 89
imp 19904 89
imp 19887 19905
imp 19906 89
imp 19907 89
imp 262 19908
imp 19909 89
imp 19910 89
all 19911
imp 19912 89
imp 19913 89
all 19914
imp 19915 89
imp 19879 19916
all 19917
imp 1171 19918
all 19919
+ 606 0
= 184 19921
imp 19922 89
all 19923
imp 19924 89
imp 19925 1027
all 19926
all 19927
s 1708
+ 19929 1
+ 282 0
s 19931
* 19932 5
s 19933
= 19930 19934
imp 19935 89
all 19936
imp 19937 89
* 1 19934
+ 19939 1708
= 17 19940
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
imp 19938 19945
imp 19946 89
imp 19947 89
imp 19928 19948
imp 19949 89
imp 19950 89
imp 262 19951
imp 19952 89
imp 19953 89
all 19954
imp 19955 89
imp 19956 89
all 19957
imp 19958 89
imp 16104 19959
all 19960
ind 1171
+ 777 0
= 184 19963
imp 19964 89
all 19965
imp 19966 89
imp 19967 1115
all 19968
all 19969
+ 599 0
s 19971
* 19972 5
s 19973
= 752 19974
imp 19975 89
all 19976
imp 19977 89
* 1 19974
+ 19979 127
= 17 19980
imp 19981 89
all 19982
imp 19983 89
imp 19984 89
imp 19978 19985
imp 19986 89
imp 19987 89
imp 19970 19988
imp 19989 89
imp 19990 89
imp 262 19991
imp 19992 89
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
all 19997
imp 19998 89
= 1 69
imp 16067 980
spec 982 127 3390
spec 20001 1 20002
mp 16104 20003 3390
subst 2024 1 51 20004 6655
spec 53 5 3390
subst 11672 51 1 20005 20006
refl 59
law 20008
subst 20000 59 5 20007 20009
imp 598 1115
all 20011
all 20012
= 2796 19608
imp 20014 89
all 20015
imp 20016 89
+ 19613 282
= 17 20018
imp 20019 89
all 20020
imp 20021 89
imp 20022 89
imp 20017 20023
imp 20024 89
imp 20025 89
imp 20013 20026
imp 20027 89
imp 20028 89
imp 262 20029
imp 20030 89
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
all 20035
imp 20036 89
+ 17 0
= 1 6424
add0 17
law 20040
refl 20038
law 20042
subst 20039 20038 17 20041 20043
subst 20037 17 20038 20044 3390
subst 19999 5 59 20010 20045
intro 20046
gen 20047
mp 19961 19962 20048
= 5 10409
imp 20050 89
imp 1279 20051
imp 20052 89
imp 20053 89
all 20054
imp 16523 1265
all 20056
all 20057
= 752 16530
imp 20059 89
all 20060
imp 20061 89
+ 16535 127
= 17 20063
imp 20064 89
all 20065
imp 20066 89
imp 20067 89
imp 20062 20068
imp 20069 89
imp 20070 89
imp 20058 20071
imp 20072 89
imp 20073 89
imp 262 20074
imp 20075 89
imp 20076 89
all 20077
imp 20078 89
imp 20079 89
all 20080
imp 20081 89
= 5 7390
imp 20083 89
imp 15668 20084
imp 20085 89
imp 20086 89
all 20087
imp 20088 89
imp 20082 20089
imp 880 1527
all 20091
all 20092
imp 20093 996
imp 20094 89
imp 20095 89
imp 262 20096
imp 20097 89
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
= 5 10419
imp 20105 89
imp 1808 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 20104 20111
all 20112
spec 1068 142 3390
spec 20113 5 20114
spec 20090 1 20115
mp 19879 20116 3390
+ 810 1296
= 184 20118
imp 20119 89
all 20120
imp 20121 89
imp 20122 1265
all 20123
all 20124
+ 606 650
s 20126
* 20127 5
s 20128
= 16914 20129
imp 20130 89
all 20131
imp 20132 89
* 1 20129
+ 20134 16912
= 17 20135
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
imp 20133 20140
imp 20141 89
imp 20142 89
imp 20125 20143
imp 20144 89
imp 20145 89
imp 262 20146
imp 20147 89
imp 20148 89
all 20149
imp 20150 89
imp 20151 89
all 20152
imp 20153 89
+ 1249 2745
= 184 20155
imp 20156 89
all 20157
imp 20158 89
imp 20159 1527
all 20160
all 20161
s 19880
* 20163 5
s 20164
= 752 20165
imp 20166 89
all 20167
imp 20168 89
* 1 20165
+ 20170 127
= 17 20171
imp 20172 89
all 20173
imp 20174 89
imp 20175 89
imp 20169 20176
imp 20177 89
imp 20178 89
imp 20162 20179
imp 20180 89
imp 20181 89
imp 262 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
* 341 282
* 2186 599
= 20192 1
* 127 10409
* 142 937
= 20195 1428
subst 2091 5 10409 3390 6810
refl 20194
law 20198
subst 20196 10409 5 20197 20199
* 1 884
= 1 20195
= 20195 1
* 1058 282
spec 11526 282 11527
= 20192 7390
refl 20191
law 20207
subst 20206 341 1058 10502 20208
= 1 20192
spec 11537 282 11540
subst 20210 20191 20194 20211 20208
subst 20203 20191 20204 20209 20212
subst 20203 20204 20201 20205 20213
subst 20202 20194 20201 20214 20199
subst 20193 20204 20201 20205 20209
subst 20193 20201 20194 20215 20216
subst 20193 20194 163 20200 20217
imp 598 1527
all 20219
all 20220
* 10218 810
s 20222
+ 20223 1
= 20224 19608
imp 20225 89
all 20226
imp 20227 89
+ 19613 20222
= 17 20229
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
imp 20228 20234
imp 20235 89
imp 20236 89
imp 20221 20237
imp 20238 89
imp 20239 89
imp 262 20240
imp 20241 89
imp 20242 89
all 20243
imp 20244 89
imp 20245 89
all 20246
imp 20247 89
s 148
+ 142 183
+ 282 127
s 20251
= 20252 1
+ 51 14111
+ 282 386
= 1 20255
= 20255 1
+ 51 17
+ 142 20258
+ 282 17107
= 20260 1
+ 51 148
+ 51 20251
= 20263 319
spec 13567 17 13568
refl 20262
law 20266
subst 20264 148 14111 20265 20267
+ 282 319
+ 51 1344
= 20269 20270
spec 13809 51 13810
spec 20271 17 20272
subst 20261 20262 20254 20268 20273
= 20255 1344
= 386 1
+ 17 51
spec 13849 51 13850
= 1 17141
= 17141 1
s 20038
= 17146 208
refl 20281
law 20283
subst 20282 20038 17 20041 20284
addS 17 0
law 20286
subst 20280 20281 183 20285 20287
refl 20277
law 20289
subst 20279 20277 183 20288 20290
subst 20276 20277 20258 20278 20291
refl 20250
law 20293
subst 20275 183 20258 20292 20294
subst 20257 20259 20254 20274 20295
subst 20256 20250 20254 20296 20294
+ 14111 51
+ 127 282
+ 20299 51
= 20300 1
+ 17 17109
+ 127 319
+ 51 128
= 20303 20304
+ 142 8
+ 5 143
= 20306 20307
all 20308
spec 34 17 3390
spec 20309 51 20310
spec 20305 142 20311
+ 17 17143
+ 282 51
+ 127 20314
= 20315 128
spec 13567 51 13568
refl 20313
law 20318
subst 20316 17143 17109 20317 20319
+ 20299 1
+ 127 1344
= 20321 20322
= 14323 20306
all 20324
spec 23 17 3390
spec 20325 142 20326
spec 20323 51 20327
subst 20301 20313 20302 20320 20328
subst 20301 20302 20254 20312 20329
s 14111
= 1 20300
+ 14111 0
s 20333
+ 20299 0
s 20335
= 20336 208
add0 14111
law 20338
refl 20334
law 20340
subst 20337 20333 14111 20339 20341
addS 14111 0
law 20343
subst 20301 20334 20331 20342 20344
refl 20298
law 20346
subst 20332 20298 20331 20345 20347
= 20252 208
refl 20249
law 20350
subst 20349 148 14111 20265 20351
subst 20253 20331 20298 20348 20352
subst 20253 20298 20254 20330 20353
subst 20253 20254 20250 20297 20354
+ 810 606
= 184 20356
imp 20357 89
all 20358
imp 20359 89
imp 20360 1265
all 20361
all 20362
+ 606 282
s 20364
* 20365 5
s 20366
= 19506 20367
imp 20368 89
all 20369
imp 20370 89
* 1 20367
+ 20372 2530
= 17 20373
imp 20374 89
all 20375
imp 20376 89
imp 20377 89
imp 20371 20378
imp 20379 89
imp 20380 89
imp 20363 20381
imp 20382 89
imp 20383 89
imp 262 20384
imp 20385 89
imp 20386 89
all 20387
imp 20388 89
imp 20389 89
all 20390
imp 20391 89
+ 1249 777
= 184 20393
imp 20394 89
all 20395
imp 20396 89
imp 20397 1527
all 20398
all 20399
s 1130
* 20401 5
s 20402
= 752 20403
imp 20404 89
all 20405
imp 20406 89
* 1 20403
+ 20408 127
= 17 20409
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
imp 20407 20414
imp 20415 89
imp 20416 89
imp 20400 20417
imp 20418 89
imp 20419 89
imp 262 20420
imp 20421 89
imp 20422 89
all 20423
imp 20424 89
imp 20425 89
all 20426
imp 20427 89
s 20393
= 184 20429
imp 20430 89
all 20431
imp 20432 89
imp 20433 1527
all 20434
all 20435
s 20401
* 20437 5
s 20438
= 16528 20439
imp 20440 89
all 20441
imp 20442 89
* 1 20439
+ 20444 13929
= 17 20445
imp 20446 89
all 20447
imp 20448 89
imp 20449 89
imp 20443 20450
imp 20451 89
imp 20452 89
imp 20436 20453
imp 20454 89
imp 20455 89
imp 262 20456
imp 20457 89
imp 20458 89
all 20459
imp 20460 89
imp 20461 89
all 20462
imp 20463 89
imp 20428 20464
imp 880 1746
all 20466
all 20467
= 16564 889
imp 20469 89
all 20470
imp 20471 89
+ 894 16562
= 17 20473
imp 20474 89
all 20475
imp 20476 89
imp 20477 89
imp 20472 20478
imp 20479 89
imp 20480 89
imp 20468 20481
imp 20482 89
imp 20483 89
imp 262 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
imp 20489 89
all 20490
imp 20491 89
imp 18874 20492
all 20493
spec 917 282 3390
spec 20494 148 20495
spec 20465 341 20496
= 19643 20403
imp 20498 89
all 20499
imp 20500 89
+ 20408 7647
= 17 20502
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
imp 20501 20507
imp 20508 89
imp 20509 89
imp 20400 20510
imp 20511 89
imp 20512 89
imp 262 20513
imp 20514 89
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
all 20519
imp 20520 89
imp 15668 20521
spec 20522 1 3390
mp 1279 20523 3390
mp 20392 20497 20524
subst 20248 20249 20250 20355 20525
subst 20190 20191 163 20218 20526
intro 20527
mp 20050 3390 3390
intro 20529
intro 20530
mp 20052 3390 20531
intro 20532
dne 20533
mp 20050 20528 20534
intro 20535
mp 1279 3390 3390
intro 20537
intro 20538
mp 20052 3390 20539
intro 20540
dne 20541
mp 1279 20536 20542
intro 20543
mp 20053 20544 3390
mp 20154 3390 20545
intro 20546
gen 20547
mp 20055 20117 20548
intro 20549
dne 20550
intro 20551
gen 20552
intro 20553
gen 20554
mp 19920 20049 20555
intro 20556
gen 20557
gen 20558
gen 20559
mp 1176 19865 20560
intro 20561
imp 16523 1027
all 20563
all 20564
= 649 16530
imp 20566 89
all 20567
imp 20568 89
+ 16535 142
= 17 20570
imp 20571 89
all 20572
imp 20573 89
imp 20574 89
imp 20569 20575
imp 20576 89
imp 20577 89
imp 20565 20578
imp 20579 89
imp 20580 89
imp 262 20581
imp 20582 89
imp 20583 89
all 20584
imp 20585 89
imp 20586 89
all 20587
imp 20588 89
imp 20565 20071
imp 20590 89
imp 20591 89
imp 262 20592
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
all 20598
imp 20599 89
imp 20600 119
imp 20589 20601
all 20602
all 20603
imp 1097 20604
all 20605
= 649 249
imp 20607 89
all 20608
imp 20609 89
+ 254 142
= 17 20611
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
imp 20610 20616
imp 20617 89
imp 20618 89
imp 16127 20619
imp 20620 89
imp 20621 89
imp 262 20622
imp 20623 89
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
all 20628
imp 20629 89
imp 16127 968
imp 20631 89
imp 20632 89
imp 262 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
imp 20638 89
all 20639
imp 20640 89
imp 20641 119
imp 20630 20642
all 20643
all 20644
ind 1097
imp 16104 980
spec 982 17 3390
spec 20647 1 20648
mp 20641 20649 3390
subst 2024 1 51 20650 6655
spec 20647 5 20648
mp 20630 20652 3390
subst 2290 51 1 20651 20653
intro 20654
intro 20655
gen 20656
gen 20657
mp 20645 20646 20658
= 17 10478
imp 20660 89
imp 15967 20661
imp 20662 89
imp 20663 89
all 20664
imp 16455 1115
all 20666
all 20667
imp 20668 16474
imp 20669 89
imp 20670 89
imp 262 20671
imp 20672 89
imp 20673 89
all 20674
imp 20675 89
imp 20676 89
all 20677
imp 20678 89
imp 1323 20051
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 20679 20684
imp 880 1265
all 20686
all 20687
imp 20688 996
imp 20689 89
imp 20690 89
imp 262 20691
imp 20692 89
imp 20693 89
all 20694
imp 20695 89
imp 20696 89
all 20697
imp 20698 89
imp 1586 20084
imp 20700 89
imp 20701 89
all 20702
imp 20703 89
imp 20699 20704
all 20705
spec 1068 127 3390
spec 20706 17 20707
spec 20685 5 20708
mp 20589 20709 3390
= 17 10409
imp 20711 89
imp 1323 20712
imp 20713 89
imp 20714 89
all 20715
= 649 16460
imp 20717 89
all 20718
imp 20719 89
+ 16465 142
= 17 20721
imp 20722 89
all 20723
imp 20724 89
imp 20725 89
imp 20720 20726
imp 20727 89
imp 20728 89
imp 20668 20729
imp 20730 89
imp 20731 89
imp 262 20732
imp 20733 89
imp 20734 89
all 20735
imp 20736 89
imp 20737 89
all 20738
imp 20739 89
imp 16401 1265
all 20741
all 20742
imp 20743 16420
imp 20744 89
imp 20745 89
imp 262 20746
imp 20747 89
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
all 20752
imp 20753 89
imp 15704 20084
imp 20755 89
imp 20756 89
all 20757
imp 20758 89
imp 20754 20759
spec 20113 127 20114
spec 20760 5 20761
mp 20740 20762 3390
= 127 17
= 13449 1
mp 20711 3390 3390
intro 20766
intro 20767
mp 20713 3390 20768
intro 20769
dne 20770
subst 1909 17 10409 20771 6961
= 13449 7390
imp 1295 18692
imp 20774 89
imp 20775 89
imp 262 20776
imp 20777 89
imp 20778 89
all 20779
imp 20780 89
imp 20781 89
all 20782
imp 20783 89
= 2796 15679
imp 20785 89
all 20786
imp 20787 89
+ 15684 282
= 17 20789
imp 20790 89
all 20791
imp 20792 89
imp 20793 89
imp 20788 20794
imp 20795 89
imp 20796 89
imp 15677 20797
imp 20798 89
imp 20799 89
imp 262 20800
imp 20801 89
imp 20802 89
all 20803
imp 20804 89
imp 20805 89
all 20806
imp 20807 89
imp 15704 2290
imp 20808 20809
imp 15724 19571
imp 20811 89
imp 20812 89
imp 262 20813
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
imp 15751 119
imp 20821 20822
all 20823
spec 20824 5 3390
spec 20810 1 20825
= 127 283
imp 20827 89
imp 20784 20828
mp 20784 3390 3390
intro 20830
intro 20831
mp 20829 3390 20832
intro 20833
dne 20834
mp 20784 20826 20835
mp 1323 3390 3390
intro 20837
intro 20838
mp 20713 3390 20839
intro 20840
dne 20841
mp 1323 20836 20842
refl 283
law 20844
subst 20773 5 1 20843 20845
subst 20765 10409 17 20772 20846
mp 20827 3390 3390
intro 20848
intro 20849
mp 20829 3390 20850
intro 20851
dne 20852
subst 6642 283 17 20847 20853
mp 20764 3390 20854
intro 20855
gen 20856
mp 20716 20763 20857
intro 20858
dne 20859
mp 37 3390 20860
intro 20861
gen 20862
mp 20665 20710 20863
intro 20864
dne 20865
intro 20866
intro 20867
gen 20868
gen 20869
intro 20870
gen 20871
mp 20606 20659 20872
gen 20873
mp 1099 20562 20874
intro 20875
imp 20665 89
= 127 10409
imp 20878 89
imp 1323 20879
imp 20880 89
imp 20881 89
all 20882
imp 20883 89
* 650 17
s 20885
= 7 20886
imp 20887 89
all 20888
imp 20889 89
* 1 20886
+ 20891 5
= 127 20892
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
imp 20890 20897
imp 20898 89
imp 20899 89
all 20900
= 282 274
imp 20902 89
all 20903
imp 20904 89
imp 20905 89
imp 272 20906
imp 20907 89
imp 20908 89
all 20909
imp 20910 89
all 20911
spec 423 5 3390
spec 20912 1 20913
spec 421 127 20914
= 142 7390
imp 20916 89
imp 15704 20917
imp 20918 89
imp 20919 89
all 20920
imp 20921 89
spec 20920 1 3390
= 142 255
imp 20924 89
all 20925
imp 20926 89
imp 20927 89
imp 253 20928
imp 20929 89
= 599 274
imp 20931 89
all 20932
imp 20933 89
imp 20934 89
imp 272 20935
imp 20936 89
= 599 1107
imp 20938 89
all 20939
imp 20940 89
imp 20941 89
imp 1106 20942
imp 20943 89
imp 20937 20944
imp 1180 20945
all 20946
all 20947
= 184 1185
imp 20949 89
all 20950
imp 20951 89
+ 1190 17
= 142 20953
imp 20954 89
all 20955
imp 20956 89
imp 20957 89
imp 20952 20958
imp 20959 89
imp 20960 89
imp 20948 20961
imp 20962 89
imp 20963 89
imp 20930 20964
imp 20965 89
imp 20966 89
all 20967
imp 20968 89
spec 1321 17 3390
= 247 16196
imp 20971 89
all 20972
imp 20973 89
* 1 16196
+ 20975 51
= 127 20976
imp 20977 89
all 20978
imp 20979 89
imp 20980 89
imp 20974 20981
imp 20982 89
* 286 142
s 20984
= 1014 20985
imp 20986 89
all 20987
imp 20988 89
* 1 20985
+ 20990 1012
= 282 20991
imp 20992 89
all 20993
imp 20994 89
imp 20995 89
imp 20989 20996
imp 20997 89
imp 834 20998
imp 1011 20999
all 21000
all 21001
imp 21002 20900
imp 21003 89
imp 21004 89
imp 20983 21005
imp 21006 89
spec 20967 5 3390
mp 20983 3390 3390
= 752 2745
imp 21010 89
all 21011
imp 21012 89
= 7 471
imp 21014 89
all 21015
imp 21016 89
* 1 471
+ 21018 5
= 599 21019
imp 21020 89
all 21021
imp 21022 89
imp 21023 89
imp 21017 21024
imp 21025 89
s 386
* 21027 282
s 21028
= 1102 21029
imp 21030 89
all 21031
imp 21032 89
* 1 21029
+ 21034 1100
= 599 21035
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
imp 21033 21040
imp 21041 89
imp 21026 21042
imp 21013 21043
* 286 599
s 21045
= 1252 21046
imp 21047 89
all 21048
imp 21049 89
* 1 21046
+ 21051 1250
= 606 21052
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
imp 21050 21057
imp 21058 89
imp 615 21059
imp 16401 21060
all 21061
spec 21062 5 3390
spec 21044 1 21063
= 1721 1296
imp 21065 89
all 21066
imp 21067 89
= 14100 5
imp 21069 89
all 21070
imp 21071 89
imp 21072 11749
imp 12440 21073
= 649 17
imp 21075 89
all 21076
imp 21077 89
imp 123 12603
imp 21078 21079
all 21080
spec 140 6 3390
spec 21081 599 21082
spec 21074 876 21083
mp 1011 21084 3390
spec 117 599 3390
mp 21068 21085 21086
mp 16523 21064 21087
mp 834 21088 3390
intro 21089
intro 21090
gen 21091
gen 21092
mp 21002 3390 21093
mp 20899 21094 3390
intro 21095
mp 21004 21009 21096
intro 21097
mp 21007 21008 21098
intro 21099
mp 20969 20970 21100
intro 21101
mp 1323 3390 21102
* 6977 17
s 21104
= 939 21105
imp 21106 89
all 21107
imp 21108 89
* 1 21105
+ 21110 937
= 127 21111
imp 21112 89
all 21113
imp 21114 89
imp 21115 89
imp 21109 21116
imp 21117 89
= 649 21105
imp 21119 89
all 21120
imp 21121 89
+ 21110 142
= 127 21123
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
imp 21122 21128
imp 21129 89
* 7038 127
s 21131
= 2796 21132
imp 21133 89
all 21134
imp 21135 89
* 1 21132
+ 21137 282
= 142 21138
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
imp 21136 21143
imp 21144 89
= 7 21132
imp 21146 89
all 21147
imp 21148 89
+ 21137 5
= 142 21150
imp 21151 89
all 21152
imp 21153 89
imp 21154 89
imp 21149 21155
imp 21156 89
imp 21157 6642
imp 21145 21158
* 7103 142
s 21160
= 184 21161
imp 21162 89
all 21163
imp 21164 89
* 1 21161
+ 21166 17
= 282 21167
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
imp 21165 21172
imp 21173 89
= 7 21161
imp 21175 89
all 21176
imp 21177 89
+ 21166 5
= 282 21179
imp 21180 89
all 21181
imp 21182 89
imp 21183 89
imp 21178 21184
imp 21185 89
imp 21186 119
imp 21174 21187
all 21188
= 184 471
imp 21190 89
all 21191
imp 21192 89
+ 21018 17
= 599 21194
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
imp 21193 21199
imp 21200 89
imp 21026 119
imp 21201 21202
all 21203
all 21204
= 606 549
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
imp 547 21210
imp 21211 89
= 606 704
imp 21213 89
all 21214
imp 21215 89
imp 21216 89
imp 703 21217
imp 21218 89
imp 21219 119
imp 21212 21220
all 21221
all 21222
all 21223
spec 717 17 3390
spec 21224 5 21225
spec 21205 648 21226
spec 21189 127 21227
spec 21159 10409 21228
mp 21130 21229 3390
= 2796 650
imp 21231 89
all 21232
imp 21233 89
= 2778 876
imp 21235 89
all 21236
imp 21237 89
* 876 127
s 21239
= 7 21240
imp 21241 89
all 21242
imp 21243 89
* 1 21240
+ 21245 5
= 142 21246
imp 21247 89
all 21248
imp 21249 89
imp 21250 89
imp 21244 21251
imp 21252 89
= 847 21132
imp 21254 89
all 21255
imp 21256 89
+ 21137 845
= 142 21258
imp 21259 89
all 21260
imp 21261 89
imp 21262 89
imp 21257 21263
imp 21264 89
imp 21253 21265
imp 21238 21266
imp 16523 20999
all 21268
spec 21269 142 3390
spec 21267 1 21270
spec 107 648 3390
mp 21234 21271 21272
mp 20899 21273 3390
mp 21118 21230 21274
mp 20878 21103 21275
intro 21276
mp 20881 20923 21277
intro 21278
mp 20922 3390 21279
intro 21280
gen 21281
mp 20901 20915 21282
intro 21283
dne 21284
intro 21285
mp 995 3390 3390
intro 21287
intro 21288
mp 997 3390 21289
intro 21290
dne 21291
mp 995 21286 21292
intro 21293
mp 883 3390 3390
intro 21295
intro 21296
mp 997 3390 21297
intro 21298
dne 21299
mp 883 21294 21300
intro 21301
mp 998 3390 3390
intro 21303
intro 21304
mp 1000 3390 21305
intro 21306
dne 21307
mp 998 21302 21308
intro 21309
mp 262 3390 3390
intro 21311
intro 21312
mp 1000 3390 21313
intro 21314
dne 21315
mp 262 21310 21316
intro 21317
mp 1001 21318 3390
mp 20884 3390 21319
intro 21320
gen 21321
mp 1003 3390 21322
intro 21323
dne 21324
mp 20877 3390 21325
intro 21326
gen 21327
mp 1006 3390 21328
intro 21329
dne 21330
intro 21331
gen 21332
gen 21333
gen 21334
mp 1069 20876 21335
intro 21336
= 5 51
= 17 51
= 649 16196
imp 21340 89
all 21341
imp 21342 89
+ 20975 142
= 127 21344
imp 21345 89
all 21346
imp 21347 89
imp 21348 89
imp 21343 21349
imp 21350 89
= 7 16196
imp 21352 89
all 21353
imp 21354 89
+ 20975 5
= 127 21356
imp 21357 89
all 21358
imp 21359 89
imp 21360 89
imp 21355 21361
imp 21362 89
imp 21363 6857
imp 21351 21364
= 184 16269
imp 21366 89
all 21367
imp 21368 89
* 1 16269
+ 21370 17
= 142 21371
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
imp 21369 21376
imp 21377 89
= 7 16269
imp 21379 89
all 21380
imp 21381 89
+ 21370 5
= 142 21383
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
imp 21382 21388
imp 21389 89
imp 21390 119
imp 21378 21391
all 21392
= 599 549
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
imp 547 21398
imp 21399 89
= 599 704
imp 21401 89
all 21402
imp 21403 89
imp 21404 89
imp 703 21405
imp 21406 89
imp 21407 119
imp 21400 21408
all 21409
all 21410
all 21411
spec 717 5 3390
spec 21412 1 21413
spec 715 0 21414
spec 21393 17 21415
spec 21365 51 21416
mp 967 21417 3390
mp 262 21418 3390
intro 21419
mp 967 3390 3390
intro 21421
intro 21422
mp 969 3390 21423
intro 21424
dne 21425
mp 967 21420 21426
intro 21427
mp 955 3390 3390
intro 21429
intro 21430
mp 969 3390 21431
intro 21432
dne 21433
mp 955 21428 21434
intro 21435
mp 970 3390 3390
intro 21437
intro 21438
mp 972 3390 21439
intro 21440
dne 21441
mp 970 21436 21442
intro 21443
mp 972 3390 21313
intro 21445
dne 21446
mp 262 21444 21447
intro 21448
mp 973 21449 3390
mp 21339 3390 21450
intro 21451
gen 21452
mp 975 3390 21453
intro 21454
dne 21455
mp 21338 3390 21456
intro 21457
gen 21458
mp 978 3390 21459
intro 21460
dne 21461
intro 21462
gen 21463
gen 21464
mp 983 21337 21465
intro 21466
= 11536 17
spec 14301 59 3390
* 282 69
= 21470 1
* 7540 5
= 21472 1
= 21472 64
refl 11411
law 21475
subst 21474 2186 127 3390 21476
subst 21473 341 17 3390 21477
= 1 21472
* 282 70
= 11365 21480
spec 10748 5 10749
spec 21481 1 21482
subst 21479 11411 11536 21483 21476
subst 21471 11411 17 21478 21484
mp 21468 21469 21485
intro 21486
mp 14303 3390 21487
intro 21488
gen 21489
mp 344 3390 21490
intro 21491
dne 21492
mp 1688 3390 21493
intro 21494
gen 21495
mp 344 3390 21496
intro 21497
dne 21498
intro 21499
intro 21500
gen 21501
gen 21502
gen 21503
mp 936 21467 21504
intro 21505
imp 1007 89
all 21507
imp 21508 89
imp 921 21509
all 21510
imp 979 89
all 21512
imp 21513 89
ind 921
spec 21512 51 3390
mp 317 21516 15570
intro 21517
mp 21514 21515 21518
imp 20600 89
all 21520
imp 21521 89
spec 21520 1379 3390
s 7392
+ 21524 1
= 21525 16530
imp 21526 89
all 21527
imp 21528 89
+ 16535 7392
= 17 21530
imp 21531 89
all 21532
imp 21533 89
imp 21534 89
imp 21529 21535
imp 21536 89
imp 21537 89
imp 20565 21538
imp 21539 89
imp 21540 89
imp 262 21541
imp 21542 89
imp 21543 89
all 21544
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
imp 1057 21549
s 10708
+ 21551 1
= 21552 889
imp 21553 89
all 21554
imp 21555 89
+ 894 10708
= 17 21557
imp 21558 89
all 21559
imp 21560 89
imp 21561 89
imp 21556 21562
imp 21563 89
imp 21564 89
imp 19868 21565
imp 21566 89
imp 21567 89
imp 262 21568
imp 21569 89
imp 21570 89
all 21571
imp 21572 89
imp 21573 89
all 21574
imp 21575 89
imp 1129 21576
all 21577
spec 917 17 3390
spec 21578 5 21579
spec 21550 1 21580
mp 875 21581 3390
mp 914 21523 21582
intro 21583
mp 21522 3390 21584
intro 21585
gen 21586
mp 920 3390 21587
intro 21588
dne 21589
intro 21590
gen 21591
mp 21511 21519 21592
gen 21593
mp 923 21506 21594
intro 21595
s 10710
+ 21597 1
= 21598 16530
imp 21599 89
all 21600
imp 21601 89
+ 16535 10710
= 17 21603
imp 21604 89
all 21605
imp 21606 89
imp 21607 89
imp 21602 21608
imp 21609 89
imp 21610 89
imp 20565 21611
imp 21612 89
imp 21613 89
imp 262 21614
imp 21615 89
imp 21616 89
all 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
s 11324
+ 21623 1
= 21624 16460
imp 21625 89
all 21626
imp 21627 89
+ 16465 11324
= 17 21629
imp 21630 89
all 21631
imp 21632 89
imp 21633 89
imp 21628 21634
imp 21635 89
imp 21636 89
imp 20668 21637
imp 21638 89
imp 21639 89
imp 262 21640
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
all 21646
imp 21647 89
= 7 468
imp 21649 89
all 21650
imp 21651 89
* 1 468
+ 21653 5
= 599 21654
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
imp 21652 21659
imp 21660 89
imp 21661 281
imp 16455 21662
all 21663
all 21664
imp 21665 89
imp 21636 21666
imp 21667 89
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
all 21672
imp 615 281
imp 16401 21674
all 21675
all 21676
imp 21677 89
imp 16419 21678
imp 21679 89
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
all 21684
imp 21685 89
= 810 779
imp 21687 89
all 21688
imp 21689 89
imp 21690 89
imp 776 21691
imp 21692 89
imp 21693 281
imp 770 21694
all 21695
all 21696
imp 21697 89
imp 766 21698
imp 21699 89
imp 21700 89
all 21701
imp 21702 89
imp 21703 89
all 21704
imp 21705 89
all 21706
all 21707
spec 802 5 3390
spec 21708 1 21709
spec 800 386 21710
spec 21686 2398 21711
* 599 777
s 21713
+ 21714 1
= 21715 16406
imp 21716 89
all 21717
imp 21718 89
+ 16411 21713
= 17 21720
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
imp 21719 21725
imp 21726 89
imp 21727 89
imp 20743 21728
imp 21729 89
imp 21730 89
imp 262 21731
imp 21732 89
imp 21733 89
all 21734
imp 21735 89
imp 21736 89
all 21737
imp 21738 89
imp 19021 1527
all 21740
all 21741
* 606 810
s 21743
+ 21744 1
= 21745 19027
imp 21746 89
all 21747
imp 21748 89
+ 19032 21743
= 17 21750
imp 21751 89
all 21752
imp 21753 89
imp 21754 89
imp 21749 21755
imp 21756 89
imp 21757 89
imp 21742 21758
imp 21759 89
imp 21760 89
imp 262 21761
imp 21762 89
imp 21763 89
all 21764
imp 21765 89
imp 21766 89
all 21767
imp 21768 89
= 127 255
imp 21770 89
all 21771
imp 21772 89
imp 21773 89
imp 253 21774
imp 21775 89
= 282 1257
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
imp 1256 21781
imp 21782 89
imp 20908 21783
imp 16401 21784
all 21785
all 21786
= 127 21720
imp 21788 89
all 21789
imp 21790 89
imp 21791 89
imp 21719 21792
imp 21793 89
imp 21794 89
imp 21787 21795
imp 21796 89
imp 21797 89
imp 21776 21798
imp 21799 89
imp 21800 89
all 21801
imp 21802 89
spec 21767 5 3390
spec 21801 1 3390
= 247 16269
imp 21806 89
all 21807
imp 21808 89
+ 21370 51
= 142 21810
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
imp 21809 21815
imp 21816 89
= 319 876
imp 21818 89
all 21819
imp 21820 89
= 319 1296
imp 21822 89
all 21823
imp 21824 89
imp 3337 21363
imp 21825 21826
spec 21664 0 3390
spec 21827 51 21828
spec 323 282 3390
mp 21821 21829 21830
mp 21817 21831 3390
mp 262 3390 21832
= 5 606
imp 21834 89
* 286 282
s 21836
= 1102 21837
imp 21838 89
all 21839
imp 21840 89
* 1 21837
+ 21842 1100
= 599 21843
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
imp 21841 21848
imp 21849 89
+ 286 1
= 21851 2745
imp 21852 89
all 21853
imp 21854 89
+ 21027 1
= 21856 2727
imp 21857 89
all 21858
imp 21859 89
* 21027 599
s 21861
= 7 21862
imp 21863 89
all 21864
imp 21865 89
* 1 21862
+ 21867 5
= 606 21868
imp 21869 89
all 21870
imp 21871 89
imp 21872 89
imp 21866 21873
imp 21874 89
* 21027 142
s 21876
= 7 21877
imp 21878 89
all 21879
imp 21880 89
* 1 21877
+ 21882 5
= 282 21883
imp 21884 89
all 21885
imp 21886 89
imp 21887 89
imp 21881 21888
imp 21889 89
imp 21875 21890
imp 21860 21891
imp 786 21661
imp 19021 21893
all 21894
spec 21895 6 3390
spec 21892 10469 21896
= 21856 6
imp 21898 89
all 21899
imp 21900 89
imp 11749 21901
spec 190 6 3390
spec 21902 606 21903
mp 1180 21904 3390
mp 21855 21897 21905
* 386 599
s 21907
= 7 21908
imp 21909 89
all 21910
imp 21911 89
* 1 21908
+ 21913 5
= 606 21914
imp 21915 89
all 21916
imp 21917 89
imp 21918 89
imp 21912 21919
imp 21920 89
= 1252 21862
imp 21922 89
all 21923
imp 21924 89
+ 21867 1250
= 606 21926
imp 21927 89
all 21928
imp 21929 89
imp 21930 89
imp 21925 21931
imp 21932 89
imp 21921 21933
imp 12466 21934
* 286 606
s 21936
= 1514 21937
imp 21938 89
all 21939
imp 21940 89
* 1 21937
+ 21942 1512
= 777 21943
imp 21944 89
all 21945
imp 21946 89
imp 21947 89
imp 21941 21948
imp 21949 89
imp 786 21950
imp 15674 21951
all 21952
spec 21953 5 3390
spec 21935 1 21954
mp 1180 21955 3390
all 21895
imp 19060 820
all 21958
all 21959
= 752 2727
imp 21961 89
all 21962
imp 21963 89
imp 711 21921
imp 21964 21965
imp 21960 21966
= 184 8117
imp 21968 89
all 21969
imp 21970 89
* 183 810
s 21972
= 7 21973
imp 21974 89
all 21975
imp 21976 89
* 1 21973
+ 21978 5
= 1249 21979
imp 21980 89
all 21981
imp 21982 89
imp 21983 89
imp 21977 21984
imp 21985 89
imp 21986 786
imp 21971 21987
all 21988
all 21989
imp 21661 786
imp 19021 21991
imp 21990 21992
all 21993
imp 7135 819
imp 598 21995
all 21996
all 21997
imp 615 819
imp 827 21999
imp 21998 22000
all 22001
all 22002
= 1249 608
imp 22004 89
all 22005
imp 22006 89
imp 22007 89
imp 605 22008
imp 22009 89
imp 7070 22010
imp 598 22011
all 22012
all 22013
= 777 730
imp 22015 89
all 22016
imp 22017 89
imp 22018 89
imp 728 22019
imp 22020 89
imp 22021 21986
imp 827 22022
imp 22014 22023
all 22024
all 22025
all 22026
imp 7009 615
imp 598 22028
all 22029
all 22030
imp 834 7135
imp 827 22032
imp 22031 22033
all 22034
all 22035
all 22036
all 22037
= 2576 812
imp 22039 89
all 22040
imp 22041 89
imp 22042 89
imp 809 22043
imp 22044 89
imp 22045 615
imp 598 22046
all 22047
all 22048
= 1730 608
imp 22050 89
all 22051
imp 22052 89
imp 22053 89
imp 605 22054
imp 22055 89
imp 834 22056
imp 827 22057
imp 22049 22058
all 22059
all 22060
all 22061
all 22062
all 22063
spec 843 282 3390
spec 22064 142 22065
spec 22038 127 22066
spec 22027 17 22067
spec 22003 1296 22068
spec 21994 5 22069
spec 21967 1 22070
mp 21957 22071 3390
mp 16455 22072 3390
mp 281 22073 3390
mp 21661 21956 22074
mp 21850 21906 22075
intro 22076
= 25 777
imp 22078 89
all 22079
imp 22080 89
imp 2291 11749
imp 136 22082
spec 225 5 3390
spec 22083 606 22084
spec 16868 606 16869
mp 16455 22086 3390
mp 22081 22085 22087
mp 21835 22088 3390
mp 1180 22077 22089
mp 1114 3390 22090
intro 22091
* 17 1249
s 22093
+ 22094 1
s 6
* 22096 142
s 22097
= 22095 22098
imp 22099 89
all 22100
imp 22101 89
* 1 22098
+ 22103 22093
= 282 22104
imp 22105 89
all 22106
imp 22107 89
imp 22108 89
imp 22102 22109
imp 22110 89
subst 2091 5 606 3390 6810
* 19064 142
s 22113
= 1252 22114
imp 22115 89
all 22116
imp 22117 89
* 1 22114
+ 22119 1250
= 282 22120
imp 22121 89
all 22122
imp 22123 89
imp 22124 89
imp 22118 22125
imp 22126 89
* 2745 127
s 22128
= 7 22129
imp 22130 89
all 22131
imp 22132 89
* 1 22129
+ 22134 5
= 142 22135
imp 22136 89
all 22137
imp 22138 89
imp 22139 89
imp 22133 22140
imp 22141 89
= 2762 22129
imp 22143 89
all 22144
imp 22145 89
+ 22134 606
= 142 22147
imp 22148 89
all 22149
imp 22150 89
imp 22151 89
imp 22146 22152
imp 22153 89
* 2727 142
s 22155
= 2746 22156
imp 22157 89
all 22158
imp 22159 89
* 1 22156
+ 22161 777
= 282 22162
imp 22163 89
all 22164
imp 22165 89
imp 22166 89
imp 22160 22167
imp 22168 89
= 7 22156
imp 22170 89
all 22171
imp 22172 89
+ 22161 5
= 282 22174
imp 22175 89
all 22176
imp 22177 89
imp 22178 89
imp 22173 22179
imp 22180 89
imp 22181 12787
imp 22169 22182
* 2720 282
s 22184
= 184 22185
imp 22186 89
all 22187
imp 22188 89
* 1 22185
+ 22190 17
= 599 22191
imp 22192 89
all 22193
imp 22194 89
imp 22195 89
imp 22189 22196
imp 22197 89
= 7 22185
imp 22199 89
all 22200
imp 22201 89
+ 22190 5
= 599 22203
imp 22204 89
all 22205
imp 22206 89
imp 22207 89
imp 22202 22208
imp 22209 89
imp 22210 119
imp 22198 22211
all 22212
= 184 21908
imp 22214 89
all 22215
imp 22216 89
+ 21913 17
= 606 22218
imp 22219 89
all 22220
imp 22221 89
imp 22222 89
imp 22217 22223
imp 22224 89
imp 21921 119
imp 22225 22226
all 22227
all 22228
= 777 549
imp 22230 89
all 22231
imp 22232 89
imp 22233 89
imp 547 22234
imp 22235 89
= 777 704
imp 22237 89
all 22238
imp 22239 89
imp 22240 89
imp 703 22241
imp 22242 89
imp 22243 119
imp 22236 22244
all 22245
all 22246
all 22247
spec 717 127 3390
spec 22248 17 22249
spec 22229 606 22250
spec 22213 599 22251
spec 22183 1 22252
* 2745 282
s 22254
= 2762 22255
imp 22256 89
all 22257
imp 22258 89
* 1 22255
+ 22260 606
= 599 22261
imp 22262 89
all 22263
imp 22264 89
imp 22265 89
imp 22259 22266
imp 22267 89
= 2746 2745
imp 22269 89
all 22270
imp 22271 89
= 2728 2727
imp 22273 89
all 22274
imp 22275 89
* 2727 599
s 22277
= 7 22278
imp 22279 89
all 22280
imp 22281 89
* 1 22278
+ 22283 5
= 606 22284
imp 22285 89
all 22286
imp 22287 89
imp 22288 89
imp 22282 22289
imp 22290 89
imp 22291 22181
imp 22276 22292
spec 21895 606 3390
spec 22293 599 22294
spec 107 1296 3390
mp 22272 22295 22296
mp 22268 22297 3390
mp 22154 22253 22298
= 184 512
imp 22300 89
all 22301
imp 22302 89
* 1 512
+ 22304 17
= 282 22305
imp 22306 89
all 22307
imp 22308 89
imp 22309 89
imp 22303 22310
imp 22311 89
subst 22312 5 606 3390 3390
mp 22142 22299 22313
subst 22127 599 1 22314 3390
subst 22111 606 5 22112 22315
mp 1114 3390 22316
intro 22317
mp 21835 22092 22318
intro 22319
dne 22320
intro 22321
intro 22322
gen 22323
gen 22324
mp 20668 3390 22325
mp 21636 22326 3390
intro 22327
mp 21639 21833 22328
intro 22329
mp 21642 21805 22330
intro 22331
mp 21803 21804 22332
intro 22333
intro 22334
mp 21665 3390 3390
intro 22336
intro 22337
mp 21667 3390 22338
intro 22339
dne 22340
mp 21665 22335 22341
intro 22342
mp 21636 3390 3390
intro 22344
intro 22345
mp 21667 3390 22346
intro 22347
dne 22348
mp 21636 22343 22349
intro 22350
mp 21668 22351 3390
mp 21769 3390 22352
intro 22353
gen 22354
mp 21670 3390 22355
intro 22356
dne 22357
mp 21739 3390 22358
intro 22359
gen 22360
mp 21673 21712 22361
intro 22362
dne 22363
intro 22364
mp 766 3390 3390
intro 22366
intro 22367
mp 865 3390 22368
intro 22369
dne 22370
mp 766 22365 22371
intro 22372
mp 863 3390 3390
intro 22374
intro 22375
mp 865 3390 22376
intro 22377
dne 22378
mp 863 22373 22379
intro 22380
mp 866 3390 3390
intro 22382
intro 22383
mp 868 3390 22384
intro 22385
dne 22386
mp 866 22381 22387
intro 22388
mp 868 3390 21313
intro 22390
dne 22391
mp 262 22389 22392
intro 22393
mp 869 22394 3390
mp 21648 3390 22395
intro 22396
gen 22397
mp 871 3390 22398
intro 22399
dne 22400
mp 21622 3390 22401
intro 22402
gen 22403
mp 874 3390 22404
intro 22405
dne 22406
intro 22407
gen 22408
gen 22409
gen 22410
mp 918 21596 22411
intro 22412
* 386 606
s 22414
= 7 22415
imp 22416 89
all 22417
imp 22418 89
* 1 22415
+ 22420 5
= 777 22421
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
imp 22419 22426
imp 22427 89
imp 22428 89
all 22429
imp 819 89
all 22431
imp 22432 89
= 1249 274
imp 22434 89
all 22435
imp 22436 89
imp 22437 89
imp 272 22438
imp 22439 89
imp 22440 89
all 22441
imp 22442 89
all 22443
spec 423 599 3390
spec 22444 282 22445
spec 22433 5 22446
= 184 22415
imp 22448 89
all 22449
imp 22450 89
+ 22420 17
= 777 22452
imp 22453 89
all 22454
imp 22455 89
imp 22456 89
imp 22451 22457
imp 22458 89
= 184 2930
imp 22460 89
all 22461
imp 22462 89
+ 2935 17
= 606 22464
imp 22465 89
all 22466
imp 22467 89
imp 22468 89
imp 22463 22469
imp 22470 89
imp 2943 119
imp 22471 22472
* 650 606
s 22474
= 184 22475
imp 22476 89
all 22477
imp 22478 89
* 1 22475
+ 22480 17
= 777 22481
imp 22482 89
all 22483
imp 22484 89
imp 22485 89
imp 22479 22486
imp 22487 89
= 7 22475
imp 22489 89
all 22490
imp 22491 89
+ 22480 5
= 777 22493
imp 22494 89
all 22495
imp 22496 89
imp 22497 89
imp 22492 22498
imp 22499 89
imp 22500 119
imp 22488 22501
all 22502
spec 6602 17 6623
spec 22503 1 22504
spec 22473 5 22505
= 752 142
imp 22507 89
all 22508
imp 22509 89
= 649 282
imp 22511 89
all 22512
imp 22513 89
imp 3622 2943
imp 22514 22515
imp 770 21987
all 22517
spec 22518 17 3390
spec 22516 1 22519
mp 22510 22520 3390
mp 22428 22521 3390
mp 21026 22506 22522
mp 21201 22523 3390
subst 3622 1 5 22524 3390
mp 22459 3390 22525
intro 22526
gen 22527
mp 22430 22447 22528
intro 22529
dne 22530
intro 22531
intro 22532
intro 22533
gen 22534
gen 22535
gen 22536
gen 22537
gen 22538
gen 22539
gen 22540
mp 844 22413 22541
intro 22542
imp 451 371
imp 332 22544
all 22545
+ 282 17
+ 22547 1
= 22548 5
imp 22549 89
all 22550
imp 22551 89
imp 22552 89
imp 22546 22553
imp 22554 89
imp 22555 89
imp 332 22556
imp 22557 89
imp 22558 89
all 22559
+ 10144 1
= 22561 5
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
imp 374 22566
imp 22567 89
imp 22568 89
imp 332 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
spec 384 128 3390
spec 22574 5 22575
imp 819 281
imp 1011 22577
all 22578
all 22579
imp 22580 89
imp 1081 22581
imp 22582 89
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
all 22587
imp 22588 89
imp 786 737
imp 770 22590
all 22591
all 22592
imp 22593 89
all 22594
imp 17931 371
imp 332 22596
all 22597
imp 819 737
imp 1011 22599
all 22600
all 22601
imp 22602 89
all 22603
imp 22604 89
imp 12655 22605
imp 22598 22606
imp 332 22607
imp 21986 737
imp 598 22609
all 22610
all 22611
imp 22612 89
all 22613
imp 22614 89
imp 18064 22615
imp 374 22616
imp 332 22617
all 22618
= 1511 608
imp 22620 89
all 22621
imp 22622 89
imp 22623 89
imp 605 22624
imp 22625 89
imp 22626 737
imp 598 22627
all 22628
all 22629
imp 22630 89
all 22631
imp 22632 89
imp 21072 22633
imp 374 22634
imp 332 22635
all 22636
all 22637
spec 750 142 3390
spec 22638 127 22639
spec 22619 17 22640
spec 22608 1 22641
mp 332 22642 3390
mp 22546 22643 3390
= 1344 22547
imp 22645 89
all 22646
imp 22647 89
= 1503 10144
imp 22649 89
all 22650
imp 22651 89
imp 22565 12655
imp 22652 22653
imp 123 18064
imp 15809 22655
all 22656
spec 140 142 3390
spec 22657 14192 22658
spec 22654 1 22659
= 14192 14192
spec 22646 5 3390
refl 14192
law 22663
mp 22661 22662 22664
intro 22665
mp 22648 22660 22666
mp 22552 22667 3390
mp 14414 22644 22668
= 2796 1185
imp 22670 89
all 22671
imp 22672 89
+ 1190 282
= 17 22674
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
imp 22673 22679
imp 22680 89
imp 21986 281
imp 1180 22682
all 22683
all 22684
imp 22685 89
imp 22681 22686
imp 22687 89
imp 22688 89
all 22689
imp 22690 89
imp 22691 89
all 22692
imp 22693 89
s 16896
= 649 22695
imp 22696 89
all 22697
imp 22698 89
* 1 22695
+ 22700 142
= 5 22701
imp 22702 89
all 22703
imp 22704 89
imp 22705 89
imp 22699 22706
imp 22707 89
= 142 21654
imp 22709 89
all 22710
imp 22711 89
imp 22712 89
imp 21652 22713
imp 22714 89
= 127 21654
imp 22716 89
all 22717
imp 22718 89
imp 22719 89
imp 21652 22720
imp 22721 89
imp 22715 22722
imp 1011 22723
all 22724
all 22725
imp 22726 89
imp 22708 22727
imp 22728 89
imp 22729 89
all 22730
imp 17931 503
imp 332 22732
all 22733
imp 12659 584
imp 332 22735
all 22736
* 876 142
s 22738
= 184 22739
imp 22740 89
all 22741
imp 22742 89
* 1 22739
+ 22744 17
= 5 22745
imp 22746 89
all 22747
imp 22748 89
imp 22749 89
imp 22743 22750
imp 22751 89
= 282 608
imp 22753 89
all 22754
imp 22755 89
imp 22756 89
imp 605 22757
imp 22758 89
imp 22759 622
imp 1180 22760
all 22761
all 22762
imp 22763 89
imp 22752 22764
imp 22765 89
imp 22766 89
all 22767
imp 22768 89
imp 367 22769
imp 22737 22770
imp 580 22771
imp 367 455
imp 332 22773
all 22774
= 5 21194
imp 22776 89
all 22777
imp 22778 89
imp 22779 89
imp 21193 22780
imp 22781 89
= 599 779
imp 22783 89
all 22784
imp 22785 89
imp 22786 89
imp 776 22787
imp 22788 89
= 127 779
imp 22790 89
all 22791
imp 22792 89
imp 22793 89
imp 776 22794
imp 22795 89
imp 22789 22796
imp 598 22797
all 22798
all 22799
imp 22800 89
imp 22782 22801
imp 22802 89
imp 22803 89
all 22804
imp 22805 89
imp 451 22806
imp 22775 22807
imp 447 22808
all 22809
spec 638 1 3390
spec 637 5 22811
spec 22810 127 22812
spec 22772 17 22813
mp 328 22814 3390
mp 22734 22815 3390
= 22561 17
imp 22817 89
all 22818
imp 22819 89
= 128 10144
imp 22821 89
all 22822
imp 22823 89
+ 606 142
= 143 22825
imp 22826 89
all 22827
imp 22828 89
+ 22825 1
= 22830 5
imp 22831 89
all 22832
imp 22833 89
imp 22834 722
imp 22829 22835
spec 14998 22547 14999
spec 22836 5 22837
+ 17 282
= 22839 22547
spec 22822 282 3390
spec 13849 282 13850
mp 22840 22841 22842
intro 22843
mp 22824 22838 22844
mp 22820 22845 3390
mp 132 22816 22846
= 2778 1298
imp 22848 89
all 22849
imp 22850 89
+ 1303 599
= 17 22852
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
imp 22851 22857
imp 22858 89
imp 7135 281
imp 1292 22860
all 22861
all 22862
imp 22863 89
imp 22859 22864
imp 22865 89
imp 22866 89
all 22867
imp 22868 89
imp 22869 89
all 22870
imp 22871 89
spec 22870 1 3390
imp 819 22722
imp 1011 22874
all 22875
all 22876
imp 22877 89
imp 22708 22878
imp 22879 89
spec 22689 17 3390
mp 22708 3390 3390
= 282 21914
imp 22883 89
all 22884
imp 22885 89
imp 22886 89
imp 21912 22887
imp 22888 89
= 142 21914
imp 22890 89
all 22891
imp 22892 89
imp 22893 89
imp 21912 22894
imp 22895 89
imp 22889 22896
imp 12440 22897
= 282 779
imp 22899 89
all 22900
imp 22901 89
imp 22902 89
imp 776 22903
imp 22904 89
imp 22789 22905
imp 1292 22906
all 22907
spec 22908 5 3390
spec 22898 1 22909
mp 1011 22910 3390
* 386 810
s 22912
= 7 22913
imp 22914 89
all 22915
imp 22916 89
* 1 22913
+ 22918 5
= 1249 22919
imp 22920 89
all 22921
imp 22922 89
imp 22923 89
imp 22917 22924
imp 22925 89
imp 22926 22889
imp 12440 22927
imp 7135 22789
imp 1292 22929
all 22930
spec 22931 5 3390
spec 22928 1 22932
mp 1011 22933 3390
mp 819 22934 3390
mp 22715 22911 22935
intro 22936
intro 22937
gen 22938
gen 22939
mp 22877 22882 22940
intro 22941
mp 22880 22881 22942
intro 22943
mp 22691 22873 22944
intro 22945
intro 22946
mp 22726 3390 3390
intro 22948
intro 22949
mp 22728 3390 22950
intro 22951
dne 22952
mp 22726 22947 22953
intro 22954
intro 22882
intro 22956
mp 22728 3390 22957
intro 22958
dne 22959
mp 22708 22955 22960
intro 22961
mp 22729 22962 3390
mp 22872 3390 22963
intro 22964
gen 22965
mp 22731 22847 22966
intro 22967
dne 22968
mp 22694 3390 22969
intro 22970
gen 22971
mp 22595 22669 22972
intro 22973
dne 22974
intro 22975
mp 22552 3390 3390
intro 22977
intro 22978
mp 22554 3390 22979
intro 22980
dne 22981
mp 22552 22976 22982
intro 22983
mp 22546 3390 3390
intro 22985
intro 22986
mp 22554 3390 22987
intro 22988
dne 22989
mp 22546 22984 22990
intro 22991
mp 22555 3390 3390
intro 22993
intro 22994
mp 22557 3390 22995
intro 22996
dne 22997
mp 22555 22992 22998
intro 22999
mp 332 3390 3390
intro 23001
intro 23002
mp 22557 3390 23003
intro 23004
dne 23005
mp 332 23000 23006
intro 23007
mp 22558 23008 3390
mp 22589 3390 23009
intro 23010
gen 23011
mp 22560 22576 23012
intro 23013
dne 23014
gen 23015
gen 23016
gen 23017
gen 23018
mp 803 22543 23019
intro 23020
imp 786 22722
imp 2332 23022
all 23023
all 23024
imp 23025 89
all 23026
imp 23027 89
imp 367 23028
all 23029
spec 23029 5 3390
mp 11614 23031 11640
intro 23032
= 184 648
imp 23034 89
all 23035
imp 23036 89
imp 23037 23022
all 23038
all 23039
imp 23040 89
all 23041
imp 23042 89
imp 510 23043
imp 23029 23044
all 23045
imp 266 738
all 23047
all 23048
imp 23049 89
all 23050
imp 23051 89
imp 10634 23052
ind 23029
= 0 274
imp 23055 89
all 23056
imp 23057 89
imp 23058 89
imp 272 23059
imp 23060 89
imp 21661 23061
imp 266 23062
all 23063
all 23064
spec 23050 0 3390
= 184 17
imp 23067 89
all 23068
imp 23069 89
spec 196 5 3390
= 752 0
imp 23072 89
all 23073
imp 23074 89
imp 112 11749
imp 23075 23076
spec 21081 0 21082
spec 23077 5 23078
mp 266 23079 3390
mp 10634 23080 10636
mp 23070 23071 23081
intro 23082
dne 23083
intro 23084
intro 23085
gen 23086
gen 23087
mp 23065 23066 23088
intro 23089
intro 23090
mp 23053 23054 23091
mp 367 3390 3390
= 184 650
imp 23094 89
all 23095
imp 23096 89
imp 819 622
imp 23097 23098
all 23099
all 23100
imp 23101 89
all 23102
imp 23103 89
imp 21921 89
all 23105
imp 786 89
all 23107
imp 23108 89
= 810 274
imp 23110 89
all 23111
imp 23112 89
imp 23113 89
imp 272 23114
imp 23115 89
imp 23116 89
all 23117
imp 23118 89
all 23119
spec 423 282 3390
spec 23120 142 23121
spec 23109 5 23122
imp 21986 22796
imp 880 23124
all 23125
all 23126
imp 23127 89
all 23128
imp 23129 89
= 184 6454
imp 23131 89
all 23132
imp 23133 89
+ 6459 17
= 5 23135
imp 23136 89
all 23137
imp 23138 89
imp 23139 89
imp 23134 23140
imp 23141 89
imp 22905 22796
imp 770 23143
all 23144
all 23145
imp 23146 89
imp 23142 23147
imp 23148 89
imp 23149 89
all 23150
imp 17931 2383
imp 332 23152
all 23153
* 650 599
s 23155
= 184 23156
imp 23157 89
all 23158
imp 23159 89
* 1 23156
+ 23161 17
= 5 23162
imp 23163 89
all 23164
imp 23165 89
imp 23166 89
imp 23160 23167
imp 23168 89
= 599 812
imp 23170 89
all 23171
imp 23172 89
imp 23173 89
imp 809 23174
imp 23175 89
= 127 812
imp 23177 89
all 23178
imp 23179 89
imp 23180 89
imp 809 23181
imp 23182 89
imp 23176 23183
imp 1011 23184
all 23185
all 23186
imp 23187 89
imp 23169 23188
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
imp 17931 23193
imp 23154 23194
imp 11790 23195
imp 367 1700
imp 332 23197
all 23198
= 5 22452
imp 23200 89
all 23201
imp 23202 89
imp 23203 89
imp 22451 23204
imp 23205 89
= 606 21979
imp 23207 89
all 23208
imp 23209 89
imp 23210 89
imp 21977 23211
imp 23212 89
= 127 21979
imp 23214 89
all 23215
imp 23216 89
imp 23217 89
imp 21977 23218
imp 23219 89
imp 23213 23220
imp 598 23221
all 23222
all 23223
imp 23224 89
imp 23206 23225
imp 23226 89
imp 23227 89
all 23228
imp 23229 89
imp 12659 23230
imp 23199 23231
imp 11819 23232
all 23233
= 777 608
imp 23235 89
all 23236
imp 23237 89
imp 23238 89
imp 605 23239
imp 23240 89
imp 23241 622
imp 598 23242
all 23243
all 23244
imp 23245 89
imp 594 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
imp 367 23251
imp 587 23252
imp 580 23253
all 23254
all 23255
spec 638 5 3390
spec 23256 127 23257
spec 23234 17 23258
spec 23196 1 23259
mp 447 23260 3390
= 8 606
imp 23262 89
all 23263
imp 23264 89
imp 23265 2383
imp 332 23266
spec 23267 1 3390
mp 332 23268 3390
= 143 599
imp 23270 89
all 23271
imp 23272 89
imp 14414 123
imp 11720 23274
spec 140 1 3390
spec 139 127 23276
spec 23275 282 23277
mp 451 23278 3390
mp 23273 23279 3390
mp 12659 23269 23280
intro 23281
intro 23282
gen 23283
mp 458 23261 23284
= 1721 142
imp 23286 89
all 23287
imp 23288 89
imp 21072 123
imp 22081 23290
spec 139 599 23276
spec 23291 127 23292
= 7 6439
imp 23294 89
all 23295
imp 23296 89
+ 6444 5
= 777 23298
imp 23299 89
all 23300
imp 23301 89
imp 23302 89
imp 23297 23303
imp 23304 89
= 8 777
imp 23306 89
all 23307
imp 23308 89
imp 23305 23309
= 8 810
imp 23311 89
all 23312
imp 23313 89
imp 819 23314
all 23315
= 8 1249
imp 23317 89
all 23318
imp 23319 89
imp 22440 23320
all 23321
all 23322
spec 643 599 3390
spec 23323 282 23324
spec 23316 17 23325
spec 23310 1 23326
mp 21921 23327 3390
mp 23265 23293 23328
mp 23289 23329 3390
mp 451 23285 23330
imp 7135 23183
imp 16523 23332
all 23333
all 23334
imp 23335 89
all 23336
imp 23337 89
spec 23336 1 3390
= 5 282
imp 23340 89
= 752 606
imp 23342 89
all 23343
imp 23344 89
= 599 6591
imp 23346 89
all 23347
imp 23348 89
imp 23349 89
imp 6590 23350
imp 23351 89
= 142 6591
imp 23353 89
all 23354
imp 23355 89
imp 23356 89
imp 6590 23357
imp 23358 89
imp 23352 23359
imp 23345 23360
= 282 21979
imp 23362 89
all 23363
imp 23364 89
imp 23365 89
imp 21977 23366
imp 23367 89
imp 23213 23368
imp 1180 23369
all 23370
spec 23371 5 3390
spec 23361 1 23372
mp 770 23373 3390
imp 6762 23352
imp 23345 23375
imp 7070 23213
imp 1180 23377
all 23378
spec 23379 5 3390
spec 23376 1 23380
mp 770 23381 3390
mp 21986 23382 3390
mp 22905 23374 23383
intro 23384
spec 22083 282 22084
spec 16868 282 16869
mp 880 23387 3390
mp 11725 23386 23388
mp 23341 23389 3390
mp 770 23385 23390
mp 22796 3390 23391
intro 23392
= 184 6792
imp 23394 89
all 23395
imp 23396 89
+ 6797 17
= 142 23398
imp 23399 89
all 23400
imp 23401 89
imp 23402 89
imp 23397 23403
imp 23404 89
subst 2091 5 282 3390 6810
* 876 810
s 23407
= 7 23408
imp 23409 89
all 23410
imp 23411 89
* 1 23408
+ 23413 5
= 1249 23414
imp 23415 89
all 23416
imp 23417 89
imp 23418 89
imp 23412 23419
imp 23420 89
* 1296 777
s 23422
= 7 23423
imp 23424 89
all 23425
imp 23426 89
* 1 23423
+ 23428 5
= 142 23429
imp 23430 89
all 23431
imp 23432 89
imp 23433 89
imp 23427 23434
imp 23435 89
= 649 23408
imp 23437 89
all 23438
imp 23439 89
+ 23413 142
= 1249 23441
imp 23442 89
all 23443
imp 23444 89
imp 23445 89
imp 23440 23446
imp 23447 89
* 1296 1249
s 23449
= 2796 23450
imp 23451 89
all 23452
imp 23453 89
* 1 23450
+ 23455 282
= 1511 23456
imp 23457 89
all 23458
imp 23459 89
imp 23460 89
imp 23454 23461
imp 23462 89
= 7 23450
imp 23464 89
all 23465
imp 23466 89
+ 23455 5
= 1511 23468
imp 23469 89
all 23470
imp 23471 89
imp 23472 89
imp 23467 23473
imp 23474 89
imp 23475 6642
imp 23463 23476
* 2745 1511
s 23478
= 184 23479
imp 23480 89
all 23481
imp 23482 89
* 1 23479
+ 23484 17
= 1730 23485
imp 23486 89
all 23487
imp 23488 89
imp 23489 89
imp 23483 23490
imp 23491 89
= 7 23479
imp 23493 89
all 23494
imp 23495 89
+ 23484 5
= 1730 23497
imp 23498 89
all 23499
imp 23500 89
imp 23501 89
imp 23496 23502
imp 23503 89
imp 23504 119
imp 23492 23505
all 23506
spec 6917 282 6938
spec 23507 127 23508
spec 23477 1 23509
mp 23448 23510 3390
mp 23421 23511 3390
subst 23436 127 1 23512 3390
intro 23513
= 184 6943
imp 23515 89
all 23516
imp 23517 89
+ 6948 17
= 1511 23519
imp 23520 89
all 23521
imp 23522 89
imp 23523 89
imp 23518 23524
imp 23525 89
refl 282
law 23527
subst 1701 282 5 23406 23528
subst 23526 5 282 23529 3390
mp 23421 23514 23530
subst 23405 282 5 23406 23531
mp 22796 3390 23532
intro 23533
mp 23341 23393 23534
intro 23535
dne 23536
intro 23537
intro 23538
gen 23539
gen 23540
mp 23127 23339 23541
intro 23542
intro 23543
mp 23146 3390 3390
intro 23545
intro 23546
mp 23148 3390 23547
intro 23548
dne 23549
mp 23146 23544 23550
intro 23551
mp 23142 3390 3390
intro 23553
intro 23554
mp 23148 3390 23555
intro 23556
dne 23557
mp 23142 23552 23558
intro 23559
mp 23149 23560 3390
mp 23338 3390 23561
intro 23562
gen 23563
mp 23151 23331 23564
intro 23565
dne 23566
mp 23130 3390 23567
intro 23568
gen 23569
mp 23106 23123 23570
intro 23571
dne 23572
mp 23104 3390 23573
intro 23574
gen 23575
mp 23027 23093 23576
intro 23577
dne 23578
intro 23579
= 25 183
imp 23581 89
all 23582
imp 23583 89
imp 201 123
imp 23584 23585
spec 139 208 23276
spec 23586 17 23587
spec 117 1 3390
mp 117 23588 23589
mp 510 23590 3390
mp 367 23580 23591
intro 23592
intro 23593
gen 23594
mp 23046 23092 23595
mp 23030 23033 23596
intro 23597
intro 23598
intro 23599
gen 23600
gen 23601
gen 23602
gen 23603
mp 751 23021 23604
intro 23605
+ 557 5
= 23607 282
imp 23608 89
all 23609
imp 23610 89
imp 23611 89
imp 703 23612
imp 23613 89
+ 557 17
= 23615 282
imp 23616 89
all 23617
imp 23618 89
imp 23619 89
imp 547 23620
imp 23621 89
= 752 6454
imp 23623 89
all 23624
imp 23625 89
* 6454 1
+ 23627 127
= 23628 599
imp 23629 89
all 23630
imp 23631 89
imp 23632 89
imp 23626 23633
imp 23634 89
+ 23627 5
= 23636 599
imp 23637 89
all 23638
imp 23639 89
imp 23640 89
imp 6458 23641
imp 23642 89
imp 23643 2290
imp 23635 23644
* 23156 1
+ 23646 17
= 23647 606
imp 23648 89
all 23649
imp 23650 89
imp 23651 89
imp 23160 23652
imp 23653 89
= 7 23156
imp 23655 89
all 23656
imp 23657 89
+ 23646 5
= 23659 606
imp 23660 89
all 23661
imp 23662 89
imp 23663 89
imp 23658 23664
imp 23665 89
imp 23666 119
imp 23654 23667
all 23668
= 674 777
imp 23670 89
all 23671
imp 23672 89
imp 23673 89
imp 673 23674
imp 23675 89
= 392 777
imp 23677 89
all 23678
imp 23679 89
imp 23680 89
imp 390 23681
imp 23682 89
imp 23683 119
imp 23676 23684
all 23685
all 23686
spec 693 142 3390
spec 23687 267 23688
spec 23669 5 23689
spec 23645 1 23690
imp 6467 23643
* 601 1
+ 23693 5
= 23694 606
imp 23695 89
all 23696
imp 23697 89
imp 23698 89
imp 605 23699
imp 23700 89
imp 615 23701
all 23702
= 777 274
imp 23704 89
all 23705
imp 23706 89
imp 23707 89
imp 272 23708
imp 23709 89
= 406 777
imp 23711 89
all 23712
imp 23713 89
imp 23714 89
imp 272 23715
imp 23716 89
imp 23710 23717
all 23718
all 23719
spec 698 142 3390
spec 23720 127 23721
spec 23703 17 23722
spec 23692 5 23723
mp 556 23724 3390
mp 23622 23691 23725
spec 23692 1 23723
mp 711 23727 3390
mp 23614 23726 23728
intro 23729
intro 23730
gen 23731
gen 23732
gen 23733
gen 23734
gen 23735
mp 718 23606 23736
intro 23737
mp 272 3390 3390
intro 23739
intro 23740
mp 280 3390 23741
intro 23742
dne 23743
mp 272 3390 23744
mp 278 3390 3390
intro 23746
intro 23747
mp 280 3390 23748
intro 23749
dne 23750
spec 23617 1 3390
* 515 5
+ 23753 17
= 23754 1
subst 12198 142 274 3390 12790
= 23754 42
= 557 548
spec 66 268 3390
spec 23758 1 23759
refl 406
law 23761
subst 23757 405 273 23760 23762
subst 23755 274 142 23756 23763
mp 407 23752 23764
intro 23765
mp 23619 3390 23766
intro 23767
gen 23768
mp 277 23751 23769
intro 23770
dne 23771
mp 410 23745 23772
intro 23773
intro 23774
gen 23775
gen 23776
gen 23777
gen 23778
mp 699 23738 23779
intro 23780
imp 660 89
all 23782
+ 655 17
= 656 23784
= 12776 13848
= 142 127
imp 23786 23787
spec 12782 17 12783
spec 23788 655 23789
+ 20885 142
= 23791 1
= 599 1
* 650 1
+ 23794 127
+ 20885 127
= 23795 23796
imp 367 2290
imp 136 23798
spec 229 5 3390
spec 23799 1 23800
= 752 650
imp 23802 89
all 23803
imp 23804 89
= 649 876
imp 23806 89
all 23807
imp 23808 89
+ 1031 127
= 23810 599
+ 23794 142
= 23812 599
imp 23813 219
imp 23811 23814
imp 23809 23815
= 2796 1296
imp 23817 89
all 23818
imp 23819 89
+ 1184 142
= 23821 606
* 876 1
+ 23823 282
= 23824 606
imp 23825 219
imp 23822 23826
imp 23820 23827
all 23828
= 2778 2745
imp 23830 89
all 23831
imp 23832 89
+ 1297 282
= 23834 777
* 1296 1
+ 23836 17
= 23837 777
imp 23838 219
imp 23835 23839
imp 23833 23840
all 23841
all 23842
= 649 2727
imp 23844 89
all 23845
imp 23846 89
+ 15678 127
= 23848 810
* 2745 1
+ 23850 17
= 23851 810
imp 23852 219
imp 23849 23853
imp 23847 23854
all 23855
all 23856
all 23857
all 12711
spec 668 282 3390
spec 23859 142 23860
spec 23858 17 23861
spec 23843 127 23862
spec 23829 1 23863
spec 23816 5 23864
mp 23805 23865 3390
mp 660 23866 3390
mp 657 23867 3390
mp 123 23801 23868
= 2796 876
imp 23870 89
all 23871
imp 23872 89
= 23791 599
= 23795 599
imp 23875 367
imp 23874 23876
imp 23873 23877
= 2778 1296
imp 23879 89
all 23880
imp 23881 89
+ 1184 282
= 23883 606
+ 23823 142
= 23885 606
imp 23886 219
imp 23884 23887
imp 23882 23888
all 23889
= 2762 2745
imp 23891 89
all 23892
imp 23893 89
+ 1297 599
= 23895 777
imp 23896 23839
imp 23894 23897
all 23898
all 23899
spec 23858 127 23861
spec 23900 17 23901
spec 23890 5 23902
spec 23878 1 23903
mp 654 23904 3390
mp 657 23905 3390
mp 660 23906 3390
mp 219 23869 23907
subst 2091 5 1 23908 6810
subst 2024 1 5 23909 6655
refl 23784
law 23911
subst 23797 5 1 23910 23912
= 1 23810
refl 659
law 23915
subst 23914 659 282 3390 23916
subst 23793 659 23784 23913 23917
subst 23792 282 23784 23918 3390
mp 23785 23790 23919
mp 20764 3390 23920
intro 23921
gen 23922
mp 23783 3390 23923
intro 23924
dne 23925
mp 37 3390 23926
intro 23927
gen 23928
mp 677 3390 23929
intro 23930
dne 23931
intro 23932
mp 685 3390 3390
intro 23934
intro 23935
mp 687 3390 23936
intro 23937
dne 23938
mp 685 23933 23939
intro 23940
mp 390 3390 3390
intro 23942
intro 23943
mp 687 3390 23944
intro 23945
dne 23946
mp 390 23941 23947
intro 23948
mp 688 23949 3390
intro 23950
mp 678 3390 3390
intro 23952
intro 23953
mp 680 3390 23954
intro 23955
dne 23956
mp 678 23951 23957
intro 23958
intro 14850
intro 23960
mp 680 3390 23961
intro 23962
dne 23963
mp 673 23959 23964
intro 23965
mp 681 23966 3390
intro 23967
intro 23968
gen 23969
gen 23970
gen 23971
gen 23972
mp 694 23781 23973
intro 23974
s 23791
+ 23976 1
= 23977 23791
imp 23978 89
all 23979
imp 23980 89
spec 196 656 3390
+ 23810 1
= 23983 23791
imp 23984 89
all 23985
imp 23986 89
= 23977 23810
imp 23988 89
all 23989
imp 23990 89
+ 21239 282
s 23992
+ 23993 1
+ 17190 142
= 23994 23995
imp 23996 89
all 23997
imp 23998 89
+ 23995 1
= 24000 5
imp 24001 89
all 24002
imp 24003 89
= 23994 5
imp 24005 89
all 24006
imp 24007 89
imp 24004 24008
imp 23999 24009
* 1296 142
+ 24011 599
s 24012
+ 24013 1
= 24014 17
imp 24015 89
all 24016
imp 24017 89
= 24014 5
imp 24019 89
all 24020
imp 24021 89
imp 123 24022
imp 24018 24023
all 24024
s 656
spec 140 24026 3390
spec 24025 659 24027
spec 24010 656 24028
+ 20885 650
+ 24030 1
= 24031 23810
imp 24032 89
all 24033
imp 24034 89
= 23977 24030
imp 24036 89
all 24037
imp 24038 89
+ 21239 876
= 23994 24040
imp 24041 89
all 24042
imp 24043 89
+ 24040 1
= 24045 5
imp 24046 89
all 24047
imp 24048 89
imp 24049 24008
imp 24044 24050
+ 655 648
spec 24025 24052 24027
spec 24051 659 24053
+ 20885 648
+ 24055 1
= 24056 24030
imp 24057 89
all 24058
imp 24059 89
= 23977 24055
imp 24061 89
all 24062
imp 24063 89
+ 21239 650
= 23994 24065
imp 24066 89
all 24067
imp 24068 89
+ 24065 1
= 24070 5
imp 24071 89
all 24072
imp 24073 89
imp 24074 24008
imp 24069 24075
+ 655 386
spec 24025 24077 24027
spec 24076 24052 24078
= 24026 24077
= 23976 1
imp 24081 24008
spec 125 24026 3390
spec 24082 24077 24083
= 1 24055
addS 655 127
law 24086
refl 24077
law 24088
subst 24085 24077 24026 24087 24089
mp 24080 24084 24090
mp 24064 24079 24091
+ 20885 1
= 24093 20885
imp 24094 89
all 24095
imp 24096 89
+ 21239 1
= 24098 21239
imp 24099 89
all 24100
imp 24101 89
+ 21239 5
= 24070 24103
imp 24104 89
all 24105
imp 24106 89
imp 12846 24107
imp 24102 24108
+ 24011 1
= 24110 24011
imp 24111 89
all 24112
imp 24113 89
+ 24011 17
+ 24115 1
+ 24011 5
= 24116 24117
imp 24118 89
all 24119
imp 24120 89
imp 123 24121
imp 24114 24122
all 24123
+ 22254 1
= 24125 127
imp 24126 89
all 24127
imp 24128 89
+ 22254 17
+ 24130 1
= 24131 150
imp 24132 89
all 24133
imp 24134 89
imp 123 24135
imp 24129 24136
all 24137
all 24138
spec 159 655 3390
spec 24139 655 24140
spec 24124 386 24141
spec 24109 648 24142
spec 107 655 3390
mp 24097 24143 24144
mp 654 24145 3390
mp 24060 24092 24146
mp 24039 24054 24147
+ 1031 1
= 24149 23810
imp 24150 89
all 24151
imp 24152 89
= 24031 1031
imp 24154 89
all 24155
imp 24156 89
= 24045 17190
imp 24158 89
all 24159
imp 24160 89
= 17191 5
imp 24162 89
all 24163
imp 24164 89
imp 24165 24049
imp 24161 24166
+ 24011 1296
+ 24168 1
= 24169 17
imp 24170 89
all 24171
imp 24172 89
= 24169 5
imp 24174 89
all 24175
imp 24176 89
imp 123 24177
imp 24173 24178
all 24179
spec 140 24052 3390
spec 24180 658 24181
spec 24167 659 24182
* 650 183
+ 24184 1
= 24185 1031
imp 24186 89
all 24187
imp 24188 89
= 24031 24184
imp 24190 89
all 24191
imp 24192 89
* 876 386
= 24045 24194
imp 24195 89
all 24196
imp 24197 89
+ 24194 1
= 24199 5
imp 24200 89
all 24201
imp 24202 89
imp 24203 24049
imp 24198 24204
* 648 6
spec 24180 24206 24181
spec 24205 658 24207
= 24052 24206
= 24030 1
imp 24210 24049
spec 125 24052 3390
spec 24211 24206 24212
= 1 24184
mulS 648 5
law 24215
refl 24206
law 24217
subst 24214 24206 24052 24216 24218
mp 24209 24213 24219
mp 24193 24208 24220
= 24199 1184
imp 24222 89
all 24223
imp 24224 89
imp 11749 24225
imp 21238 24226
= 2762 1296
imp 24228 89
all 24229
imp 24230 89
= 17204 1297
imp 24232 89
all 24233
imp 24234 89
imp 123 24235
imp 24231 24236
all 24237
= 2746 127
imp 24239 89
all 24240
imp 24241 89
* 2745 17
+ 24243 1
= 24244 163
imp 24245 89
all 24246
imp 24247 89
imp 123 24248
imp 24242 24249
all 24250
all 24251
spec 172 648 3390
spec 24252 648 24253
spec 24238 6 24254
spec 24227 1 24255
mp 21234 24256 21272
mp 201 24257 3390
mp 24189 24221 24258
mp 24157 24183 24259
= 659 659
spec 24151 17 3390
mp 24261 24262 23916
intro 24263
mp 24153 24260 24264
mp 24035 24148 24265
mp 23991 24029 24266
= 659 656
= 23810 1
imp 24269 24004
spec 125 659 3390
spec 24270 656 24271
= 1 23791
refl 656
law 24274
subst 24273 656 282 3390 24275
subst 24269 282 656 24276 3390
mp 24268 24272 24277
mp 23987 24267 24278
mp 23981 23982 24279
intro 24280
imp 219 89
spec 646 1 3390
spec 645 5 24283
mp 24282 24284 3390
mp 201 24281 24285
intro 24286
dne 24287
intro 24288
intro 24289
intro 24290
gen 24291
gen 24292
gen 24293
gen 24294
gen 24295
gen 24296
mp 669 23975 24297
intro 24298
imp 2024 89
spec 225 1 3390
spec 224 5 24301
mp 219 24302 14563
imp 2290 136
spec 125 5 3390
spec 24304 1 24305
subst 2024 1 5 3390 6655
mp 119 24306 24307
mp 123 3390 24308
intro 24309
mp 24300 24303 24310
intro 24311
gen 24312
gen 24313
mp 647 24299 24314
intro 24315
+ 5 273
= 24317 142
spec 11718 273 3390
* 5 515
+ 17 24320
= 24321 1
spec 12257 273 12258
subst 24322 274 142 23756 24323
mp 24318 24319 24324
intro 24325
mp 11720 3390 24326
intro 24327
gen 24328
mp 277 23751 24329
intro 24330
dne 24331
intro 24332
gen 24333
gen 24334
gen 24335
gen 24336
mp 644 24316 24337
intro 24338
s 12735
* 24340 1
* 6454 17
s 24342
= 24341 24343
imp 24344 89
all 24345
imp 24346 89
imp 2244 24347
all 24348
imp 24349 89
all 24350
imp 219 455
imp 332 24352
all 24353
* 6628 1
* 21908 17
s 24356
= 24355 24357
imp 24358 89
all 24359
imp 24360 89
imp 510 24361
all 24362
imp 24363 89
all 24364
imp 24365 89
imp 24354 24366
imp 447 24367
spec 529 17 3390
spec 24368 5 24369
mp 580 24370 3390
mp 587 24371 3390
+ 6459 127
= 5 24373
imp 24374 89
all 24375
imp 24376 89
imp 24377 89
imp 23626 24378
imp 24379 89
imp 786 22796
imp 770 24381
all 24382
all 24383
imp 24384 89
imp 24380 24385
imp 24386 89
imp 24387 89
all 24388
imp 24389 89
s 23753
* 514 282
+ 24392 17
* 24391 24393
+ 282 24394
= 24395 549
imp 24396 89
all 24397
imp 24398 89
imp 24399 89
imp 547 24400
imp 24401 89
* 23156 127
s 24403
* 23155 606
+ 24405 142
* 24404 24406
+ 606 24407
= 24408 608
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
imp 605 24413
imp 24414 89
imp 615 24415
imp 598 24416
all 24417
all 24418
imp 24419 89
imp 24402 24420
imp 24421 89
s 405
* 267 142
+ 24424 5
* 24423 24425
+ 142 24426
spec 24388 24427 3390
= 25 514
imp 24429 89
all 24430
imp 24431 89
imp 136 16867
spec 190 5 3390
spec 24433 267 24434
= 143 514
imp 24436 89
all 24437
imp 24438 89
imp 14414 136
imp 12647 24440
imp 123 722
imp 1329 24442
all 24443
spec 140 5 3390
spec 24444 127 24445
spec 24441 267 24446
mp 11634 24447 3390
+ 3323 1
= 24449 514
imp 24450 89
all 24451
imp 24452 89
= 143 3323
imp 24454 89
all 24455
imp 24456 89
= 1344 3435
imp 24458 89
all 24459
imp 24460 89
+ 3435 1
= 24462 5
imp 24463 89
all 24464
imp 24465 89
imp 24466 14414
imp 24461 24467
imp 123 12655
imp 15757 24469
all 24470
spec 140 127 3390
spec 24471 16268 24472
spec 24468 267 24473
= 127 16268
spec 14434 16268 14435
= 1 3323
spec 56 127 3390
refl 16268
law 24479
subst 24477 16268 127 24478 24480
mp 24475 24476 24481
mp 24457 24474 24482
= 143 142
imp 24484 89
all 24485
imp 24486 89
= 24462 655
imp 24488 89
all 24489
imp 24490 89
imp 14414 24491
imp 12599 24492
= 319 650
imp 24494 89
all 24495
imp 24496 89
+ 16195 1
= 24498 1031
imp 24499 89
all 24500
imp 24501 89
imp 123 24502
imp 24497 24503
all 24504
= 24498 163
imp 24506 89
all 24507
imp 24508 89
imp 123 24509
imp 580 24510
all 24511
all 24512
spec 172 51 3390
spec 24513 183 24514
spec 24505 127 24515
spec 24493 127 24516
spec 323 17 3390
mp 12595 24517 24518
spec 107 127 3390
mp 24487 24519 24520
mp 24453 24483 24521
mp 24439 24448 24522
mp 24432 24435 24523
mp 547 3390 24524
* 1 24425
+ 24526 142
* 24527 268
+ 24528 5
= 24427 24529
spec 24397 24527 3390
s 557
* 24532 24393
+ 282 24533
* 1 24393
+ 24535 282
* 24536 515
+ 24537 17
= 24534 24538
s 23627
* 6453 599
+ 24541 5
* 24540 24542
+ 599 24543
* 1 24542
+ 24545 599
* 24546 6454
+ 24547 5
= 24544 24548
all 24549
s 23646
* 23155 17
+ 24552 5
* 24551 24553
+ 17 24554
* 1 24553
+ 24556 17
* 24557 23156
+ 24558 5
= 24555 24559
all 24560
all 24561
spec 542 267 3390
spec 24562 142 24563
spec 24550 5 24564
spec 24539 1 24565
mp 24530 24531 24566
intro 24567
mp 24399 24525 24568
intro 24569
mp 24402 3390 24570
= 23693 24407
imp 24572 89
all 24573
imp 24574 89
* 22415 1
= 24576 5
imp 24577 89
all 24578
imp 24579 89
+ 777 5
= 24581 22452
imp 24582 89
all 24583
imp 24584 89
imp 24585 89
imp 22451 24586
imp 24587 89
imp 24580 24588
imp 22459 24589
+ 24541 127
* 24343 24591
* 2915 1
= 24593 5
imp 24594 89
all 24595
imp 24596 89
+ 810 5
= 24598 2921
imp 24599 89
all 24600
imp 24601 89
imp 24602 89
imp 2919 24603
imp 24604 89
imp 24597 24605
imp 2928 24606
all 24607
= 184 22913
imp 24609 89
all 24610
imp 24611 89
+ 22918 17
= 1249 24613
imp 24614 89
all 24615
imp 24616 89
imp 24617 89
imp 24612 24618
imp 24619 89
* 22913 1
= 24621 5
imp 24622 89
all 24623
imp 24624 89
+ 1249 5
= 24626 24613
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
imp 24612 24631
imp 24632 89
imp 24625 24633
imp 24620 24634
all 24635
all 24636
= 1511 549
imp 24638 89
all 24639
imp 24640 89
imp 24641 89
imp 547 24642
imp 24643 89
+ 1511 5
= 24645 549
imp 24646 89
all 24647
imp 24648 89
imp 24649 89
imp 547 24650
imp 24651 89
imp 561 24652
imp 24644 24653
all 24654
all 24655
all 24656
spec 575 599 3390
spec 24657 282 24658
spec 24637 5 24659
spec 24608 1 24660
spec 24590 24592 24661
mp 615 24662 3390
= 23693 24404
imp 24664 89
all 24665
imp 24666 89
* 876 606
s 24668
* 24669 142
s 24670
= 24576 24671
imp 24672 89
all 24673
imp 24674 89
* 24671 5
= 24576 24676
imp 24677 89
all 24678
imp 24679 89
imp 24675 24680
= 24593 17
imp 24682 89
all 24683
imp 24684 89
= 24593 69
imp 24686 89
all 24687
imp 24688 89
imp 24685 24689
all 24690
spec 352 24340 3390
spec 24691 24343 24692
spec 24681 24591 24693
* 6 606
s 24695
* 24696 1
= 24697 24671
imp 24698 89
all 24699
imp 24700 89
imp 12185 24701
spec 24702 5 3390
mp 598 24703 3390
mp 24667 24694 24704
mp 24575 24663 24705
intro 24706
intro 24707
gen 24708
gen 24709
mp 24419 24571 24710
intro 24711
mp 24422 24428 24712
intro 24713
mp 24390 3390 24714
intro 24715
gen 24716
mp 24351 24372 24717
intro 24718
dne 24719
intro 24720
intro 24721
intro 24722
gen 24723
gen 24724
gen 24725
gen 24726
mp 639 24339 24727
intro 24728
mp 547 3390 3390
intro 24730
intro 24731
mp 555 3390 24732
intro 24733
dne 24734
mp 547 3390 24735
mp 553 3390 3390
intro 24737
intro 24738
mp 555 3390 24739
intro 24740
dne 24741
+ 599 17
= 24743 24373
imp 24744 89
all 24745
imp 24746 89
= 23627 17
imp 24748 89
all 24749
+ 606 127
+ 23161 142
= 24751 24752
imp 24753 89
all 24754
imp 24755 89
* 8 6454
+ 24757 127
= 24743 24758
spec 24754 8 3390
* 18 23156
+ 24761 142
= 13848 24762
* 5 6454
+ 24764 127
refl 599
law 24766
subst 15040 599 24765 3390 24767
* 17 23156
+ 24769 142
+ 24770 1
= 24771 24762
* 23156 5
= 1 24773
refl 23627
law 24775
subst 24774 23627 17 3390 24776
subst 1909 17 23627 24777 6961
+ 24770 24773
= 24779 1
* 1 11299
* 5 11299
+ 283 127
+ 24782 24783
+ 5 24784
+ 10409 24785
+ 24781 24786
+ 1 24787
= 1 24762
= 24762 1
+ 24782 283
+ 5 24791
+ 10409 24792
+ 24781 24793
+ 1 24794
+ 24795 127
* 5 10388
* 17 10388
+ 24798 13449
+ 17 24799
+ 937 24800
+ 24797 24801
+ 5 24802
+ 24803 142
= 24804 1
+ 24794 127
+ 1 24806
+ 24802 142
+ 5 24808
= 24809 8
= 24808 1
+ 24793 127
+ 24781 24812
+ 24801 142
+ 24797 24814
+ 24797 1
= 24815 24816
= 24814 1
+ 24792 127
+ 10409 24819
+ 24800 142
+ 937 24821
+ 937 1
= 24822 24823
= 24821 1
+ 24791 127
+ 5 24826
+ 24799 142
+ 17 24828
= 24829 25
+ 24799 1
+ 13449 1
+ 24798 24832
= 24831 24833
* 599 606
* 127 24835
+ 24836 5
+ 24837 1
+ 24836 8
= 24838 24839
all 24840
spec 23 24782 3390
spec 24841 283 24842
spec 24834 127 24843
refl 24827
law 24845
subst 24830 24826 24784 24844 24846
+ 24800 1
+ 17 24831
= 24848 24849
+ 127 8
= 174 24851
all 24852
spec 23 5 3390
spec 24853 24791 24854
spec 24850 127 24855
subst 24825 24827 24785 24847 24856
refl 24820
law 24858
subst 24824 24819 24785 24857 24859
+ 24801 1
+ 937 24848
= 24861 24862
+ 13576 5
+ 24864 1
+ 13576 8
= 24865 24866
all 24867
spec 23 10409 3390
spec 24868 24792 24869
spec 24863 127 24870
subst 24818 24820 24786 24860 24871
refl 24813
law 24873
subst 24817 24812 24786 24872 24874
+ 24802 1
+ 24797 24861
= 24876 24877
* 17 24835
+ 24879 5
+ 24880 1
+ 24879 8
= 24881 24882
all 24883
spec 23 24781 3390
spec 24884 24793 24885
spec 24878 127 24886
subst 24811 24813 24787 24875 24887
refl 24807
law 24889
subst 24810 24806 24787 24888 24890
+ 24803 1
+ 5 24876
= 24892 24893
spec 23 1 3390
spec 22 24794 24895
spec 24894 127 24896
subst 24805 24807 24788 24891 24897
= 24762 12776
= 24761 1
+ 11299 282
+ 51 24901
* 13 24902
+ 10388 599
+ 51 24904
* 14264 24905
= 24906 1
+ 24781 10409
+ 1 24908
+ 24909 24792
+ 24797 937
+ 5 24911
+ 24912 24800
= 24913 1
+ 24908 24792
+ 1 24915
+ 24911 24800
+ 5 24917
= 24918 8
+ 24911 1
+ 24797 24823
= 24920 24921
spec 24884 10409 24885
spec 24922 24792 24923
refl 24916
law 24925
subst 24919 24915 24794 24924 24926
+ 24912 1
+ 5 24920
= 24928 24929
spec 22 24908 24895
spec 24930 24792 24931
subst 24914 24916 24795 24927 24932
* 1 24902
* 5 24902
+ 24934 24935
* 5 24905
* 17 24905
+ 24937 24938
= 24939 1
+ 24909 24935
+ 24912 24938
= 24942 24928
= 24938 1
* 5 51
* 5 24901
+ 24945 24946
* 17 24904
+ 11065 24948
= 24949 1
+ 5 24946
+ 17 24948
= 24952 25
+ 10388 1
* 17 24954
+ 24798 70
= 24955 24956
* 127 8
+ 163 341
= 24958 24959
all 24960
spec 74 5 3390
spec 24961 11299 24962
spec 24957 282 24963
refl 24951
law 24965
subst 24953 24946 24791 24964 24966
+ 1 24948
= 24949 24968
refl 24947
law 24970
subst 24969 24945 5 20006 24971
subst 24950 24951 24792 24967 24972
* 17 319
+ 11065 70
= 24974 24975
spec 24961 51 24962
spec 24976 24901 24977
subst 24944 24947 24792 24973 24978
refl 24941
law 24980
subst 24943 24935 24792 24979 24981
+ 1 24938
= 24939 24983
= 24937 1
* 1 24901
+ 52 24986
* 5 24904
+ 24945 24988
= 24989 1
+ 1 24986
+ 5 24988
= 24992 8
* 5 24954
+ 24797 59
= 24994 24995
spec 74 1 3390
spec 73 11299 24997
spec 24996 282 24998
refl 24991
law 25000
subst 24993 24986 24908 24999 25001
+ 1 24988
= 24989 25003
spec 53 1 3390
refl 24987
law 25006
subst 25004 52 1 25005 25007
subst 24990 24991 24909 25002 25008
* 5 319
+ 24945 59
= 25010 25011
spec 73 51 24997
spec 25012 24901 25013
subst 24985 24987 24909 25009 25014
refl 24936
law 25016
subst 24984 24934 24909 25015 25017
subst 24940 24941 24910 24982 25018
* 14264 1
+ 59 70
= 25020 25021
spec 80 1 3390
spec 79 5 25023
spec 25022 24902 25024
subst 24907 24936 24910 25019 25025
subst 24907 24910 24795 24933 25026
* 13 6454
* 14264 23156
= 25029 25020
= 23156 1
+ 24901 51
+ 24904 51
= 25033 1
+ 51 282
+ 11299 25035
+ 10388 319
+ 51 24954
= 25037 25038
+ 24835 8
+ 24835 1
+ 5 25041
= 25040 25042
all 25043
spec 34 11299 3390
spec 25044 51 25045
spec 25039 282 25046
+ 11299 20314
+ 599 51
+ 10388 25049
= 25050 24954
spec 13920 51 13921
refl 25048
law 25053
subst 25051 20314 25035 25052 25054
+ 24904 1
+ 10388 1503
= 25056 25057
+ 24835 5
+ 25059 1
= 25060 25040
all 25061
spec 23 11299 3390
spec 25062 282 25063
spec 25058 51 25064
subst 25034 25048 25036 25055 25065
subst 25034 25036 24902 25047 25066
s 24901
= 1 25033
+ 24901 0
s 25070
+ 24904 0
s 25072
= 25073 208
add0 24901
law 25075
refl 25071
law 25077
subst 25074 25070 24901 25076 25078
addS 24901 0
law 25080
subst 25034 25071 25068 25079 25081
refl 25032
law 25083
subst 25069 25032 25068 25082 25084
= 23156 208
= 23155 1
* 17109 282
* 25035 599
= 25089 1
+ 282 11299
spec 13920 11299 13921
+ 3435 11299
+ 3308 10388
+ 1 10388
= 25094 25095
spec 56 282 3390
refl 25093
law 25098
subst 25096 3435 282 25097 25099
* 25035 1
+ 55 1283
= 25101 25102
spec 17134 142 17135
spec 25103 282 25104
subst 25090 25093 25091 25100 25105
subst 25090 25091 24901 25092 25106
= 23155 7390
= 650 1
= 1 20314
= 20314 1
= 19932 208
refl 17147
law 25113
subst 25112 6643 142 17299 25114
addS 142 0
law 25116
subst 25111 17147 648 25115 25117
refl 17143
law 25119
subst 25110 17143 648 25118 25120
subst 25109 17143 17109 20317 25121
refl 6453
law 25123
subst 25108 648 17109 25122 25124
subst 25087 25088 24901 25107 25125
refl 6454
law 25127
subst 25086 6453 24901 25126 25128
subst 25031 25068 25032 25085 25129
subst 25031 25032 24902 25067 25130
refl 25028
law 25132
subst 25030 6454 24902 25131 25133
= 24761 23161
refl 24757
law 25136
subst 25135 8 13 14286 25137
subst 24900 25028 24903 25134 25138
subst 24900 24903 24795 25027 25139
refl 24758
law 25141
subst 24899 24757 24795 25140 25142
subst 24790 24796 24788 24898 25143
subst 24789 24758 24788 25144 25142
+ 24785 24909
+ 13449 142
+ 24798 25147
+ 17 25148
+ 25149 24912
= 25150 1
+ 10409 24784
+ 24781 25152
+ 1 25153
+ 5 25154
+ 937 25148
+ 24797 25156
+ 5 25157
+ 17 25158
= 25159 1
+ 5 25153
+ 1 25161
+ 17 25157
+ 5 25163
= 25164 8
= 25163 1
+ 5 25152
+ 24781 25167
+ 17 25156
+ 24797 25169
= 25170 24816
+ 17 24823
+ 937 25
= 25172 25173
+ 5 128
= 24851 25175
all 25176
spec 34 5 3390
spec 25177 10409 25178
spec 25174 24784 25179
refl 25168
law 25181
subst 25171 25167 24786 25180 25182
+ 17 24816
+ 24797 25
= 25184 25185
spec 25177 24781 25178
spec 25186 25152 25187
subst 25166 25168 24787 25183 25188
refl 25162
law 25190
subst 25165 25161 24787 25189 25191
spec 25177 1 25178
spec 32 25153 25193
subst 25160 25162 24788 25192 25194
+ 24784 24909
+ 5 25196
+ 25148 24912
+ 17 25198
= 25199 25
= 25198 1
+ 10409 24783
+ 24781 25202
+ 1 25203
+ 24782 25204
+ 937 25147
+ 24797 25206
+ 5 25207
+ 24798 25208
= 25209 1
+ 24782 25203
+ 1 25211
+ 24798 25207
+ 5 25213
= 25214 8
= 25213 1
+ 24782 25202
+ 24781 25217
+ 24798 25206
+ 24797 25219
= 25220 24816
+ 24798 24823
+ 24798 1
+ 937 25223
= 25222 25224
+ 24836 1
+ 5 25226
= 24839 25227
all 25228
spec 34 24782 3390
spec 25229 10409 25230
spec 25225 24783 25231
refl 25218
law 25233
subst 25221 25217 25152 25232 25234
+ 24798 24816
+ 24797 25223
= 25236 25237
spec 25229 24781 25230
spec 25238 25202 25239
subst 25216 25218 25153 25235 25240
refl 25212
law 25242
subst 25215 25211 25153 25241 25243
+ 24798 8
+ 5 25223
= 25245 25246
spec 25229 1 25230
spec 25247 25203 25248
subst 25210 25212 25154 25244 25249
+ 24783 24909
+ 24782 25251
+ 25147 24912
+ 24798 25253
= 25254 25223
= 25253 1
+ 10409 127
+ 24781 25257
+ 1 25258
+ 283 25259
+ 937 142
+ 24797 25261
+ 5 25262
+ 13449 25263
= 25264 1
+ 283 25258
+ 1 25266
+ 13449 25262
+ 5 25268
= 25269 8
= 25268 1
+ 283 25257
+ 24781 25272
+ 13449 25261
+ 24797 25274
= 25275 24816
+ 13449 24823
+ 937 24832
= 25277 25278
+ 10708 8
+ 10708 1
+ 5 25281
= 25280 25282
all 25283
spec 34 283 3390
spec 25284 10409 25285
spec 25279 127 25286
refl 25273
law 25288
subst 25276 25272 25202 25287 25289
+ 13449 24816
+ 24797 24832
= 25291 25292
spec 25284 24781 25285
spec 25293 25257 25294
subst 25271 25273 25203 25290 25295
refl 25267
law 25297
subst 25270 25266 25203 25296 25298
+ 13449 8
+ 5 24832
= 25300 25301
spec 25284 1 25285
spec 25302 25258 25303
subst 25265 25267 25204 25299 25304
+ 127 24909
+ 283 25306
+ 142 24912
+ 13449 25308
= 25309 24832
= 25308 1
+ 127 24908
+ 1 25312
+ 142 24911
+ 5 25314
= 25315 8
= 25314 1
+ 127 10409
+ 24781 25318
+ 142 937
+ 24797 25320
= 25321 24816
spec 13457 10409 13458
refl 25319
law 25324
subst 25322 25318 25257 25323 25325
+ 142 24816
+ 24797 143
= 25327 25328
+ 282 8
+ 5 1344
= 25330 25331
all 25332
spec 34 127 3390
spec 25333 24781 25334
spec 25329 10409 25335
subst 25317 25319 25258 25326 25336
refl 25313
law 25338
subst 25316 25312 25258 25337 25339
spec 25333 1 25334
spec 20308 24908 25341
subst 25311 25313 25259 25340 25342
refl 25307
law 25344
subst 25310 25306 25259 25343 25345
+ 25147 1
+ 13449 143
= 25347 25348
+ 10708 5
+ 25350 1
= 25351 25280
all 25352
spec 23 283 3390
spec 25353 127 25354
spec 25349 24909 25355
subst 25256 25307 25260 25346 25356
subst 25256 25260 25204 25305 25357
refl 25252
law 25359
subst 25255 25251 25204 25358 25360
+ 25148 1
+ 24798 25347
= 25362 25363
spec 24841 24783 24842
spec 25364 24909 25365
subst 25201 25252 25205 25361 25366
subst 25201 25205 25154 25250 25367
refl 25197
law 25369
subst 25200 25196 25154 25368 25370
+ 25149 1
+ 17 25362
= 25372 25373
spec 24853 24784 24854
spec 25374 24909 25375
subst 25151 25197 25155 25371 25376
subst 25151 25155 24788 25195 25377
+ 24785 23627
+ 25149 24773
= 25380 25372
= 24773 1
* 24902 1
* 24905 5
= 25384 1
* 24901 1
+ 55 25386
* 24904 5
+ 248 25388
= 25389 1
+ 1 25386
+ 5 25388
= 25392 8
= 25388 1
+ 19441 1283
* 10388 5
+ 25396 10356
= 25397 1
+ 24781 1283
+ 24797 10356
= 25400 24816
refl 25399
law 25402
subst 25401 1283 10409 10423 25403
= 25397 14579
= 25396 1
* 142 10409
* 282 937
= 25408 1
* 10478 282
spec 10733 282 10734
* 1428 282
* 2154 599
= 25413 7390
refl 25412
law 25415
subst 25414 1428 10478 10741 25416
= 1 25413
spec 10747 282 10750
subst 25418 25412 25407 25419 25416
subst 25409 25412 25410 25417 25420
subst 25409 25410 24781 25411 25421
* 282 10356
= 25423 1283
refl 7548
law 25425
subst 25424 1283 10409 10423 25426
* 10388 1
= 25428 2538
spec 10748 282 10749
spec 25429 1 25430
subst 25406 7548 25407 25427 25431
subst 25406 25407 24781 25422 25432
refl 25395
law 25434
subst 25405 19441 24781 25433 25435
subst 25398 25399 24908 25404 25436
* 24904 1
+ 25428 1554
= 25438 25439
* 25059 1
* 24835 1
+ 25442 59
= 25441 25443
all 25444
spec 80 11299 3390
spec 25445 282 25446
spec 25440 1 25447
subst 25394 25395 24908 25437 25448
refl 25391
law 25450
subst 25393 25386 24908 25449 25451
+ 1 25388
= 25389 25453
refl 25387
law 25455
subst 25454 55 1 15539 25456
subst 25390 25391 24909 25452 25457
* 24905 1
+ 55 25438
= 25459 25460
spec 17134 24901 17135
spec 25461 1 25462
subst 25385 25387 24909 25458 25463
= 24773 64
subst 25465 6454 24902 25131 24776
subst 25382 25383 24909 25464 25466
refl 25379
law 25468
subst 25381 23627 24909 25467 25469
+ 1 24773
= 24779 25471
= 24770 1
= 24770 12776
= 24769 1
= 24769 70
refl 24764
law 25477
subst 25476 6454 24902 25131 25478
subst 25475 24935 24792 24979 25479
refl 24765
law 25481
subst 25474 24764 24792 25480 25482
subst 25473 24819 24785 24857 25483
+ 24765 23627
refl 25485
law 25486
subst 25472 24765 24785 25484 25487
subst 24780 25379 25146 25470 25488
subst 24780 25146 24788 25378 25489
subst 24780 24788 24758 25145 25490
subst 24772 23627 17 24778 25491
subst 24763 24765 599 24768 25492
mp 24759 24760 25493
intro 25494
mp 24756 3390 25495
intro 25496
gen 25497
mp 24750 3390 25498
intro 25499
dne 25500
mp 24747 3390 25501
intro 25502
gen 25503
mp 552 24742 25504
intro 25505
dne 25506
mp 566 24736 25507
intro 25508
intro 25509
intro 25510
gen 25511
gen 25512
gen 25513
gen 25514
gen 25515
mp 576 24729 25516
intro 25517
* 753 2276
+ 127 25519
= 25520 1
* 1 11257
* 127 127
* 17 25523
* 1 25524
+ 17 2403
+ 5 25526
+ 25525 25527
+ 11510 25528
+ 25522 25529
+ 64 25530
* 5 2276
+ 25532 127
* 25533 648
+ 25534 17
= 1 25535
= 25535 1
+ 25525 25526
+ 11510 25538
+ 25522 25539
+ 64 25540
+ 25541 5
* 5 2398
* 142 142
* 127 25544
* 5 25545
+ 127 11005
+ 25546 25547
+ 19412 25548
+ 25543 25549
+ 11033 25550
+ 25551 17
= 25552 1
+ 25540 5
+ 64 25554
+ 25550 17
+ 11033 25556
+ 11033 1
= 25557 25558
= 25556 1
+ 25539 5
+ 25522 25561
+ 25549 17
+ 25543 25563
+ 25543 1
= 25564 25565
= 25563 1
+ 25538 5
+ 11510 25568
+ 25548 17
+ 19412 25570
+ 19412 1
= 25571 25572
= 25570 1
+ 25526 5
+ 25525 25575
+ 25547 17
+ 25546 25577
+ 25546 1
= 25578 25579
= 25577 1
+ 5 2403
+ 17 25582
+ 127 25
+ 17 128
= 25584 25585
spec 20309 5 20310
spec 25586 2403 25587
+ 2403 5
+ 17 25589
+ 11005 17
+ 127 25591
= 25592 128
+ 11005 1
+ 1 11005
= 25594 25595
spec 15 2403 3390
spec 25596 5 25597
refl 25590
law 25599
subst 25593 25589 25582 25598 25600
+ 25547 1
+ 127 25594
= 25602 25603
spec 20325 2403 20326
spec 25604 5 25605
subst 25581 25590 25583 25601 25606
subst 25581 25583 25527 25588 25607
refl 25576
law 25609
subst 25580 25575 25527 25608 25610
+ 25548 1
+ 25546 25602
= 25612 25613
* 282 282
* 142 25615
* 17 25616
+ 25617 5
+ 25618 1
+ 25617 8
= 25619 25620
all 25621
spec 23 25525 3390
spec 25622 25526 25623
spec 25614 5 25624
subst 25574 25576 25528 25611 25625
refl 25569
law 25627
subst 25573 25568 25528 25626 25628
+ 25549 1
+ 19412 25612
= 25630 25631
* 17 11299
+ 25633 5
+ 25634 1
+ 25633 8
= 25635 25636
all 25637
spec 23 11510 3390
spec 25638 25538 25639
spec 25632 5 25640
subst 25567 25569 25529 25629 25641
refl 25562
law 25643
subst 25566 25561 25529 25642 25644
+ 25550 1
+ 25543 25630
= 25646 25647
* 17 884
+ 25649 5
+ 25650 1
+ 25649 8
= 25651 25652
all 25653
spec 23 25522 3390
spec 25654 25539 25655
spec 25648 5 25656
subst 25560 25562 25530 25645 25657
refl 25555
law 25659
subst 25559 25554 25530 25658 25660
+ 25551 1
+ 11033 25646
= 25662 25663
+ 25589 1
+ 2403 8
= 25665 25666
all 25667
spec 23 64 3390
spec 25668 25540 25669
spec 25664 5 25670
subst 25553 25555 25531 25661 25671
= 25535 42
= 25534 1
+ 11510 17
+ 64 25675
* 25676 17107
+ 19412 127
+ 11033 25678
* 25679 17109
= 25680 1
+ 64 25522
+ 25682 25539
+ 11033 25543
+ 25684 1
+ 11033 25565
= 25685 25686
spec 25668 25522 25669
spec 25687 25539 25688
* 64 17107
* 25675 17107
+ 25690 25691
* 11033 17109
* 25678 17109
+ 25693 25694
= 25695 1
+ 25682 25691
+ 25684 25694
= 25698 25685
= 25694 1
+ 11510 25525
+ 25701 25526
+ 19412 25546
+ 25703 1
+ 19412 25579
= 25704 25705
spec 25638 25525 25639
spec 25706 25526 25707
* 11510 17107
* 17 17107
+ 25709 25710
* 19412 17109
* 127 17109
+ 25712 25713
= 25714 1
+ 25701 25710
+ 25703 25713
= 25717 25704
= 25713 1
+ 11065 2403
* 127 51
+ 25721 11005
= 25722 25595
refl 25720
law 25724
subst 25723 11065 17 11066 25725
* 127 319
+ 25721 341
= 25727 25728
= 17605 17610
all 25730
spec 74 17 3390
spec 25731 51 25732
spec 25729 127 25733
subst 25719 25720 25526 25726 25734
refl 25716
law 25736
subst 25718 25710 25526 25735 25737
+ 1 25713
= 25714 25739
= 25712 1
* 11510 51
* 11510 127
+ 25742 25743
* 19412 51
* 19412 142
+ 25745 25746
= 25747 1
+ 11510 25743
+ 19412 25746
= 25750 25572
= 25746 1
* 2403 127
* 1 25753
* 11005 142
* 5 25755
= 25756 59
spec 11585 127 11586
refl 25754
law 25759
subst 25757 25753 25524 25758 25760
* 19412 1
* 5 11584
= 25762 25763
spec 85 2403 10414
spec 25764 127 25765
subst 25752 25754 25525 25761 25766
refl 25749
law 25768
subst 25751 25743 25525 25767 25769
+ 1 25746
= 25747 25771
spec 53 11510 3390
refl 25744
law 25774
subst 25772 25742 11510 25773 25775
subst 25748 25749 25701 25770 25776
* 19412 319
+ 25745 25762
= 25778 25779
* 25633 8
* 25633 5
* 25633 1
+ 25782 25783
= 25781 25784
all 25785
spec 74 11510 3390
spec 25786 51 25787
spec 25780 127 25788
subst 25741 25744 25701 25777 25789
refl 25711
law 25791
subst 25740 25709 25701 25790 25792
subst 25715 25716 25702 25738 25793
* 25678 1
+ 25762 341
= 25795 25796
* 25634 1
+ 25783 59
= 25798 25799
all 25800
spec 80 11510 3390
spec 25801 17 25802
spec 25797 17107 25803
subst 25700 25711 25702 25794 25804
subst 25700 25702 25539 25708 25805
refl 25697
law 25807
subst 25699 25691 25539 25806 25808
+ 1 25694
= 25695 25810
= 25693 1
* 64 51
* 64 127
+ 25813 25814
* 11033 51
* 11033 142
+ 25816 25817
= 25818 1
+ 64 25814
+ 11033 25817
= 25821 25558
* 11033 1
* 5 70
= 25823 25824
spec 85 5 10414
spec 25825 127 25826
refl 25820
law 25828
subst 25822 25814 25522 25827 25829
+ 1 25817
= 25818 25831
spec 53 64 3390
refl 25815
law 25834
subst 25832 25813 64 25833 25835
subst 25819 25820 25682 25830 25836
* 11033 319
+ 25816 25823
= 25838 25839
* 2403 8
* 2403 5
+ 25842 11549
= 25841 25843
all 25844
spec 74 64 3390
spec 25845 51 25846
spec 25840 127 25847
subst 25812 25815 25682 25837 25848
refl 25692
law 25850
subst 25811 25690 25682 25849 25851
subst 25696 25697 25683 25809 25852
* 25679 1
+ 25823 25795
= 25854 25855
* 25589 1
+ 11549 59
= 25857 25858
all 25859
spec 80 64 3390
spec 25860 25675 25861
spec 25856 17107 25862
subst 25681 25692 25683 25853 25863
subst 25681 25683 25541 25689 25864
* 25676 386
* 25679 648
= 25867 25854
refl 25866
law 25869
subst 25868 386 17107 17158 25870
* 1 648
= 25534 25872
= 25533 1
+ 64 11510
+ 25875 17
+ 11033 19412
+ 25877 1
+ 11033 25572
= 25878 25879
spec 25668 11510 25669
spec 25880 17 25881
= 25533 13848
= 25532 1
* 1 25582
* 5 25
+ 11033 59
= 25886 25887
spec 73 5 24997
spec 25888 2403 25889
= 25532 59
= 2276 1
= 2276 42
refl 532
law 25894
subst 25893 436 2403 11519 25895
subst 25892 25589 25582 25598 25896
refl 535
law 25898
subst 25891 532 25582 25897 25899
subst 25884 25885 25875 25890 25900
refl 536
law 25902
subst 25883 535 25875 25901 25903
subst 25874 25876 25676 25882 25904
refl 537
law 25906
subst 25873 536 25676 25905 25907
subst 25674 25866 25677 25871 25908
subst 25674 25677 25541 25865 25909
refl 538
law 25911
subst 25673 537 25541 25910 25912
subst 25537 25542 25531 25672 25913
subst 25536 538 25531 25914 25912
+ 25525 25582
+ 11510 25916
+ 25522 25917
+ 64 25918
+ 17 25919
+ 17 11005
+ 25546 25921
+ 19412 25922
+ 25543 25923
+ 11033 25924
+ 127 25925
= 25926 1
+ 17 25918
+ 64 25928
+ 127 25924
+ 11033 25930
= 25931 25558
= 25930 1
+ 17 25917
+ 25522 25934
+ 127 25923
+ 25543 25936
= 25937 25565
= 25936 1
+ 17 25916
+ 11510 25940
+ 127 25922
+ 19412 25942
= 25943 25572
= 25942 1
+ 25525 25583
+ 127 25921
+ 25546 25947
= 25948 25579
refl 25946
law 25950
subst 25949 25583 25527 25588 25951
+ 127 25579
+ 25546 128
= 25953 25954
spec 20309 25525 20310
spec 25955 25582 25956
subst 25945 25946 25528 25952 25957
refl 25941
law 25959
subst 25944 25940 25528 25958 25960
+ 127 25572
+ 19412 128
= 25962 25963
spec 20309 11510 20310
spec 25964 25916 25965
subst 25939 25941 25529 25961 25966
refl 25935
law 25968
subst 25938 25934 25529 25967 25969
+ 127 25565
+ 25543 128
= 25971 25972
spec 20309 25522 20310
spec 25973 25917 25974
subst 25933 25935 25530 25970 25975
refl 25929
law 25977
subst 25932 25928 25530 25976 25978
+ 127 25558
+ 11033 128
= 25980 25981
spec 20309 64 20310
spec 25982 25918 25983
subst 25927 25929 25531 25979 25984
= 25520 128
= 25519 1
+ 1 1058
+ 51 25988
* 25989 25582
+ 5 10455
+ 51 25991
* 25992 25921
= 25993 1
+ 25522 25701
+ 64 25995
+ 25582 25996
+ 25543 25703
+ 11033 25998
+ 25921 25999
= 26000 1
+ 25525 2403
+ 11510 26002
+ 25522 26003
+ 64 26004
+ 5 26005
+ 25546 11005
+ 19412 26007
+ 25543 26008
+ 11033 26009
+ 17 26010
= 26011 1
+ 5 26004
+ 64 26013
+ 17 26009
+ 11033 26015
= 26016 25558
= 26015 1
+ 5 26003
+ 25522 26019
+ 17 26008
+ 25543 26021
= 26022 25565
= 26021 1
+ 5 26002
+ 11510 26025
+ 17 26007
+ 19412 26027
= 26028 25572
+ 17 25579
+ 25546 25
= 26030 26031
spec 25177 25525 25178
spec 26032 2403 26033
refl 26026
law 26035
subst 26029 26025 25916 26034 26036
+ 17 25572
+ 19412 25
= 26038 26039
spec 25177 11510 25178
spec 26040 26002 26041
subst 26024 26026 25917 26037 26042
refl 26020
law 26044
subst 26023 26019 25917 26043 26045
+ 17 25565
+ 25543 25
= 26047 26048
spec 25177 25522 25178
spec 26049 26003 26050
subst 26018 26020 25918 26046 26051
refl 26014
law 26053
subst 26017 26013 25918 26052 26054
+ 17 25558
+ 11033 25
= 26056 26057
spec 25177 64 25178
spec 26058 26004 26059
subst 26012 26014 25919 26055 26060
+ 2403 25996
+ 5 26062
+ 11005 25999
+ 17 26064
= 26065 25
= 26064 1
+ 2403 25995
+ 64 26068
+ 11005 25998
+ 11033 26070
= 26071 25558
= 26070 1
+ 2403 25701
+ 25522 26074
+ 11005 25703
+ 25543 26076
= 26077 25565
= 26076 1
+ 2403 25525
+ 11510 26080
+ 11005 25546
+ 19412 26082
= 26083 25572
spec 25596 25525 25597
refl 26081
law 26086
subst 26084 26080 26002 26085 26087
+ 11005 25572
+ 19412 25594
= 26089 26090
+ 11299 8
+ 11299 1
+ 5 26093
= 26092 26094
all 26095
spec 34 2403 3390
spec 26096 11510 26097
spec 26091 25525 26098
subst 26079 26081 26003 26088 26099
refl 26075
law 26101
subst 26078 26074 26003 26100 26102
+ 11005 25565
+ 25543 25594
= 26104 26105
spec 26096 25522 26097
spec 26106 25701 26107
subst 26073 26075 26004 26103 26108
refl 26069
law 26110
subst 26072 26068 26004 26109 26111
+ 11005 25558
+ 11033 25594
= 26113 26114
spec 26096 64 26097
spec 26115 25995 26116
subst 26067 26069 26005 26112 26117
refl 26063
law 26119
subst 26066 26062 26005 26118 26120
+ 25921 1
+ 17 25594
= 26122 26123
spec 24853 2403 24854
spec 26124 25996 26125
subst 26001 26063 26006 26121 26126
subst 26001 26006 25919 26061 26127
* 51 25582
* 25988 25582
+ 26129 26130
* 51 25921
* 25991 25921
+ 26132 26133
= 26134 1
+ 25582 26130
+ 25921 26133
= 26137 26122
= 26133 1
+ 25522 25525
+ 25875 26140
+ 25543 25546
+ 25877 26142
= 26143 1
+ 11510 26140
+ 64 26145
+ 19412 26142
+ 11033 26147
= 26148 25558
+ 19412 25565
+ 25543 25572
= 26150 26151
+ 25633 1
+ 5 26153
= 25636 26154
all 26155
spec 34 11510 3390
spec 26156 25522 26157
spec 26152 25525 26158
refl 26146
law 26160
subst 26149 26145 25995 26159 26161
spec 25880 26140 25881
subst 26144 26146 25996 26162 26163
* 1058 25582
+ 25885 26165
* 5 25921
* 10455 25921
+ 26167 26168
= 26169 1
+ 25875 26165
+ 25877 26168
= 26172 25878
= 26168 1
* 1058 5
* 1058 2403
+ 26175 26176
* 10455 17
* 10455 11005
+ 26178 26179
= 26180 1
+ 25522 26176
+ 25543 26179
= 26183 25565
= 26179 1
* 127 2403
* 1 26186
* 142 11005
* 5 26188
= 26189 59
= 26188 1
* 436 127
* 1708 142
= 26193 10478
refl 26192
law 26195
subst 26194 436 2403 11519 26196
= 1 26193
* 142 341
= 11496 26199
spec 11538 17 11539
spec 26200 127 26201
subst 26198 26192 26186 26202 26196
subst 26191 26192 25753 26197 26203
subst 26191 25753 25524 25758 26204
refl 26187
law 26206
subst 26190 26186 25524 26205 26207
spec 11526 2403 11527
subst 26185 26187 25525 26208 26209
refl 26182
law 26211
subst 26184 26176 25525 26210 26212
+ 1 26179
= 26180 26214
= 26178 1
* 1 163
* 5 161
= 26218 59
refl 26217
law 26220
subst 26219 163 11257 16970 26221
spec 11526 5 11527
subst 26216 26217 25522 26222 26223
refl 26177
law 26225
subst 26215 26175 25522 26224 26226
subst 26181 26182 26140 26213 26227
* 10455 25
+ 26178 11524
= 26229 26230
* 2393 8
* 2393 5
* 2393 1
+ 26233 26234
= 26232 26235
all 26236
spec 74 1058 3390
spec 26237 5 26238
spec 26231 2403 26239
subst 26174 26177 26140 26228 26240
refl 26171
law 26242
subst 26173 26165 26140 26241 26243
+ 1 26168
= 26169 26245
refl 26166
law 26247
subst 26246 25885 25875 25890 26248
subst 26170 26171 26141 26244 26249
* 25991 1
+ 59 11524
= 26251 26252
spec 79 1058 25023
spec 26253 25582 26254
subst 26139 26166 26141 26250 26255
subst 26139 26141 25996 26164 26256
refl 26136
law 26258
subst 26138 26130 25996 26257 26259
+ 1 26133
= 26134 26261
= 26132 1
* 51 2403
+ 248 26264
* 51 11005
+ 16195 26266
= 26267 1
+ 5 26264
+ 17 26266
= 26270 25
spec 56 2403 3390
refl 26269
law 26273
subst 26271 26264 2403 26272 26274
+ 1 26266
= 26267 26276
refl 26265
law 26278
subst 26277 248 5 17123 26279
subst 26268 26269 25582 26275 26280
* 51 25
+ 16195 55
= 26282 26283
* 51 8
+ 248 55
= 26285 26286
all 26287
spec 74 51 3390
spec 26288 5 26289
spec 26284 2403 26290
subst 26263 26265 25582 26281 26291
refl 26131
law 26293
subst 26262 26129 25582 26292 26294
subst 26135 26136 25997 26260 26295
* 25992 1
+ 55 26251
= 26297 26298
spec 17134 25988 17135
spec 26299 25582 26300
subst 25994 26131 25997 26296 26301
subst 25994 25997 25919 26128 26302
* 25989 532
* 25992 2276
= 26305 26297
refl 26304
law 26307
subst 26306 532 25582 25897 26308
* 1 2276
= 25519 26310
= 753 1
+ 25988 51
+ 25991 51
= 26314 1
+ 51 1058
+ 1 26316
+ 5 319
= 26318 8297
spec 34 1 3390
spec 33 51 26320
spec 26319 1058 26321
+ 1058 51
+ 1 26323
+ 10455 51
+ 5 26325
= 26326 8
+ 10455 1
+ 1 10455
= 26328 26329
spec 15 1058 3390
spec 26330 51 26331
refl 26324
law 26333
subst 26327 26323 26316 26332 26334
+ 25991 1
+ 5 26328
= 26336 26337
spec 22 1058 24895
spec 26338 51 26339
subst 26315 26324 26317 26335 26340
subst 26315 26317 25989 26322 26341
s 25988
= 1 26314
+ 25988 0
s 26345
+ 25991 0
s 26347
= 26348 208
add0 25988
law 26350
refl 26346
law 26352
subst 26349 26345 25988 26351 26353
addS 25988 0
law 26355
subst 26315 26346 26343 26354 26356
refl 26313
law 26358
subst 26344 26313 26343 26357 26359
= 753 208
= 655 1
* 17107 1
* 17109 5
= 26364 1
+ 55 341
+ 248 2186
= 26367 1
+ 1 341
+ 5 2186
= 26370 8
refl 26369
law 26372
subst 26371 341 1058 10502 26373
+ 1 2186
= 26367 26375
refl 26366
law 26377
subst 26376 55 1 15539 26378
subst 26368 26369 25988 26374 26379
spec 17130 1 17136
subst 26365 26366 25988 26380 26381
= 655 64
refl 391
law 26384
subst 26383 386 17107 17158 26385
subst 26362 26363 25988 26382 26386
refl 531
law 26388
subst 26361 391 25988 26387 26389
subst 26312 26343 26313 26360 26390
subst 26312 26313 25989 26342 26391
refl 533
law 26393
subst 26311 531 25989 26392 26394
subst 25987 26304 25990 26309 26395
subst 25987 25990 25919 26303 26396
refl 534
law 26398
subst 25986 533 25919 26397 26399
subst 25521 25920 25531 25985 26400
subst 25521 25531 538 25915 26401
gen 26402
gen 26403
gen 26404
gen 26405
mp 543 25518 26406
intro 26407
imp 510 24347
all 26409
imp 26410 89
all 26411
imp 26412 89
imp 219 26413
all 26414
spec 26414 1 3390
mp 107 26416 16331
intro 26417
imp 390 24347
all 26419
imp 26420 89
all 26421
imp 26422 89
imp 466 26423
imp 26414 26424
all 26425
imp 16034 521
all 26427
imp 26428 89
all 26429
imp 26430 89
imp 112 26431
ind 26414
s 12669
* 26434 1
* 268 0
s 26436
= 26435 26437
imp 26438 89
all 26439
imp 26440 89
imp 16034 26441
all 26442
spec 26429 0 3390
mp 26443 26444 16049
intro 26445
intro 26446
mp 26432 26433 26447
spec 23586 5 23587
mp 117 26449 23589
mp 466 26450 3390
mp 219 3390 26451
* 23156 17
s 26453
= 24355 26454
imp 26455 89
all 26456
imp 26457 89
imp 11733 26458
all 26459
imp 26460 89
all 26461
imp 26462 89
* 471 5
= 26464 24540
imp 26465 89
all 26466
imp 26467 89
imp 26468 89
all 26469
* 601 5
= 26471 24551
imp 26472 89
all 26473
imp 26474 89
imp 26475 89
all 26476
imp 26477 89
imp 2244 26478
imp 24487 26479
imp 23154 26480
imp 11790 26481
imp 12659 1700
imp 332 26483
all 26484
* 772 5
s 24576
= 26486 26487
imp 26488 89
all 26489
imp 26490 89
imp 26491 89
all 26492
imp 26493 89
imp 466 26494
imp 11720 26495
imp 26485 26496
imp 11819 26497
all 26498
imp 451 7383
imp 332 26500
all 26501
* 805 5
* 6573 1
s 26504
= 26503 26505
imp 26506 89
all 26507
imp 26508 89
imp 26509 89
all 26510
imp 26511 89
imp 466 26512
imp 462 26513
imp 26502 26514
imp 11857 26515
all 26516
all 26517
spec 487 127 3390
spec 26518 17 26519
spec 26499 17 26520
spec 26482 5 26521
mp 447 26522 3390
mp 458 26523 3390
spec 107 17 3390
mp 11618 26524 26525
mp 827 26526 3390
* 24669 17
s 26528
= 24697 26529
imp 26530 89
all 26531
imp 26532 89
imp 14834 26533
all 26534
imp 26535 89
all 26536
imp 26537 89
= 7 876
imp 26539 89
all 26540
imp 26541 89
* 6792 1
* 23423 17
s 26544
= 26543 26545
imp 26546 89
all 26547
imp 26548 89
imp 26542 26549
all 26550
imp 26551 89
all 26552
imp 26553 89
* 142 26529
+ 26555 17
* 24669 26556
s 26557
= 24697 26558
imp 26559 89
all 26560
imp 26561 89
imp 14834 26562
all 26563
* 17 24540
+ 26565 1
spec 26552 26566 3390
* 805 1
= 26568 5
imp 26569 89
all 26570
imp 26571 89
s 24773
* 24404 26573
* 127 26573
+ 26575 5
* 23156 26576
s 26577
= 1 26558
* 24669 1
s 26580
* 142 26581
+ 26582 1
* 24669 26583
s 26584
* 24671 26581
= 26585 26586
* 23423 1
s 26588
* 5 26589
+ 26590 1
* 23423 26591
s 26592
* 23423 5
s 26594
* 26595 26589
= 26593 26596
all 26597
spec 498 23156 3390
spec 26598 127 26599
spec 26587 5 26600
refl 26578
law 26602
subst 26579 26578 26574 26601 26603
imp 1629 89
* 24671 26529
= 24697 26606
imp 26607 89
all 26608
imp 26609 89
* 23423 282
s 26611
= 26568 26612
imp 26613 89
all 26614
imp 26615 89
* 26612 5
= 26568 26617
imp 26618 89
all 26619
imp 26620 89
imp 26616 26621
= 24621 17
imp 26623 89
all 26624
imp 26625 89
= 24621 69
imp 26627 89
all 26628
imp 26629 89
imp 26626 26630
all 26631
* 208 599
s 26633
spec 352 26634 3390
spec 26632 24404 26635
spec 26622 26573 26636
= 26543 26612
imp 26638 89
all 26639
imp 26640 89
imp 12185 26641
spec 26642 1 3390
spec 224 142 24301
spec 354 142 11734
mp 14834 26645 3390
mp 17931 26644 26646
mp 26605 26647 3390
mp 2284 26643 26648
mp 24701 26637 26649
mp 26610 3390 26650
intro 26651
* 23423 127
s 26653
* 26612 26654
= 26543 26655
imp 26656 89
all 26657
imp 26658 89
subst 2024 1 142 3390 6655
* 876 777
s 26661
* 26662 1
= 26663 5
imp 26664 89
all 26665
imp 26666 89
* 26573 24404
= 1 26606
* 24671 1
* 1 24671
= 26670 26671
spec 66 24404 3390
spec 26672 26573 26673
refl 26574
law 26675
subst 26669 26574 26668 26674 26676
* 22475 1
= 26678 26529
imp 26679 89
all 26680
imp 26681 89
= 26663 26654
imp 26683 89
all 26684
imp 26685 89
* 26654 5
= 26663 26687
imp 26688 89
all 26689
imp 26690 89
imp 26686 26691
* 1296 810
s 26693
* 26694 1
= 26695 17
imp 26696 89
all 26697
imp 26698 89
= 26695 69
imp 26700 89
all 26701
imp 26702 89
imp 26699 26703
all 26704
spec 352 2930 3390
spec 26705 26573 26706
spec 26692 24404 26707
* 2930 17
= 26709 26573
spec 26680 17 3390
mp 26710 26711 3390
intro 26712
mp 26682 26708 26713
subst 26667 26668 26574 26677 26714
subst 26659 142 1 26660 26715
mp 26610 3390 26716
intro 26717
mp 26605 26652 26718
intro 26719
dne 26720
subst 26572 26574 26578 26604 26721
intro 26722
gen 26723
mp 26564 26567 26724
intro 26725
mp 26554 3390 26726
intro 26727
gen 26728
mp 26467 3390 26729
intro 26730
dne 26731
mp 26538 3390 26732
intro 26733
gen 26734
mp 26470 26527 26735
intro 26736
dne 26737
mp 26463 3390 26738
intro 26739
gen 26740
mp 26412 26452 26741
intro 26742
dne 26743
intro 26744
intro 26745
gen 26746
mp 26426 26448 26747
mp 26415 26418 26748
intro 26749
intro 26750
gen 26751
gen 26752
mp 530 26408 26753
intro 26754
* 17 16926
+ 26756 5
* 127 26757
s 26758
= 26759 1
* 17 17
* 5 26761
* 1 26762
+ 1379 11033
+ 26763 26764
+ 51 26765
s 436
* 26767 16926
= 1 26768
= 26768 1
+ 51 11033
+ 51 1379
* 26771 26772
+ 51 2403
* 26774 16960
= 26775 1
+ 26763 11033
+ 26772 26777
* 5 25524
+ 26779 2403
+ 16960 26780
= 26781 1
+ 1379 26777
+ 51 26783
+ 11257 26780
+ 51 26785
= 26786 319
+ 26779 1
+ 11257 26788
+ 11257 1
+ 26779 26790
= 26789 26791
+ 2398 8
+ 5 16964
= 26793 26794
all 26795
spec 34 1379 3390
spec 26796 26763 26797
spec 26792 11033 26798
refl 26784
law 26800
subst 26787 26783 26765 26799 26801
+ 16960 1
+ 51 26790
= 26803 26804
spec 8299 1379 8300
spec 26805 26777 26806
subst 26782 26784 26766 26802 26807
* 51 26772
* 11033 26772
+ 26809 26810
* 51 16960
* 2403 16960
+ 26812 26813
= 26814 1
+ 26772 26810
+ 16960 26813
= 26817 26803
= 26813 1
+ 11033 26763
+ 2403 1
+ 1 2403
= 26821 26822
spec 15 11033 3390
spec 26823 26763 26824
* 11033 1379
+ 25816 26826
* 2403 51
* 2403 11257
+ 26828 26829
= 26830 1
+ 11033 26826
+ 2403 26829
= 26833 26821
= 26829 1
* 1 26761
* 5 26836
* 5 25523
* 17 26838
= 26839 1
* 64 26761
spec 25825 26761 25826
* 59 26761
* 69 25523
* 1 25523
= 26844 26845
= 70 1379
spec 66 5 3390
spec 26847 1 26848
refl 26843
law 26850
subst 26846 59 64 26849 26851
= 1 26844
spec 13581 1 13582
spec 84 26761 26854
subst 26853 26843 26837 26855 26851
subst 26840 26843 26841 26852 26856
subst 26840 26841 26763 26842 26857
* 17 1379
* 5 26859
* 127 11257
* 17 26861
= 26862 70
= 26861 1
* 1379 17
spec 11558 17 11559
* 70 17
* 163 127
= 26868 1058
refl 26867
law 26870
subst 26869 70 1379 11152 26871
= 1 26868
spec 11570 17 11573
subst 26873 26867 26859 26874 26871
subst 26864 26867 26865 26872 26875
subst 26864 26865 26836 26866 26876
refl 26860
law 26878
subst 26863 26859 26836 26877 26879
spec 13580 1379 13583
subst 26835 26860 26837 26880 26881
subst 26835 26837 26763 26858 26882
refl 26832
law 26884
subst 26834 26826 26763 26883 26885
+ 1 26829
= 26830 26887
spec 53 11033 3390
refl 26827
law 26890
subst 26888 25816 11033 26889 26891
subst 26831 26832 26820 26886 26892
* 2403 319
+ 26828 11549
= 26894 26895
* 11005 8
+ 11550 11584
= 26897 26898
all 26899
spec 74 11033 3390
spec 26900 51 26901
spec 26896 1379 26902
subst 26819 26827 26820 26893 26903
subst 26819 26820 26777 26825 26904
refl 26816
law 26906
subst 26818 26810 26777 26905 26907
+ 1 26813
= 26814 26909
= 26812 1
* 51 51
* 51 1379
+ 26912 26913
* 51 11257
+ 26912 26915
= 26916 1
+ 51 26913
+ 51 26915
= 26919 319
spec 56 1379 3390
refl 26918
law 26922
subst 26920 26913 1379 26921 26923
+ 1 26915
= 26916 26925
spec 56 51 3390
refl 26914
law 26928
subst 26926 26912 51 26927 26929
subst 26917 26918 26772 26924 26930
* 51 319
+ 26912 55
= 26932 26933
spec 26288 51 26289
spec 26934 1379 26935
subst 26911 26914 26772 26931 26936
refl 26811
law 26938
subst 26910 26809 26772 26937 26939
subst 26815 26816 26778 26908 26940
* 26774 1
+ 55 11549
= 26942 26943
spec 17134 11033 17135
spec 26944 26772 26945
subst 26776 26811 26778 26941 26946
subst 26776 26778 26766 26808 26947
* 26771 489
* 26774 16926
= 26950 26942
= 16926 1
+ 1379 51
+ 1 11257
= 26790 26954
spec 15 1379 3390
spec 26955 51 26956
s 1379
= 1 16963
= 16963 1
+ 1379 0
s 26961
= 16981 208
add0 1379
law 26964
refl 26962
law 26966
subst 26963 26961 1379 26965 26967
addS 1379 0
law 26969
subst 26960 26962 26958 26968 26970
refl 26953
law 26972
subst 26959 26953 26958 26971 26973
= 16926 208
refl 489
law 26976
subst 26975 70 1379 11152 26977
subst 26952 26958 26953 26974 26978
subst 26952 26953 26772 26957 26979
refl 26949
law 26981
subst 26951 489 26772 26980 26982
* 1 16926
= 26768 26984
= 26767 1
+ 11033 51
spec 26823 51 26824
s 11033
+ 2403 51
= 1 26990
= 26990 1
+ 11033 0
s 26993
+ 2403 0
s 26995
= 26996 208
add0 11033
law 26998
refl 26994
law 27000
subst 26997 26993 11033 26999 27001
addS 11033 0
law 27003
subst 26992 26994 26989 27002 27004
refl 26987
law 27006
subst 26991 26987 26989 27005 27007
= 26767 208
refl 494
law 27010
subst 27009 69 11033 11036 27011
subst 26986 26989 26987 27008 27012
subst 26986 26987 26771 26988 27013
refl 495
law 27015
subst 26985 494 26771 27014 27016
subst 26770 26949 26773 26983 27017
subst 26770 26773 26766 26948 27018
subst 26769 495 26766 27019 27016
+ 26765 51
+ 11257 2403
+ 26779 27022
+ 27023 51
= 27024 1
+ 51 26764
+ 26763 27026
+ 26779 319
+ 51 26788
= 27028 27029
* 17 25545
+ 27031 8
+ 27031 1
+ 5 27033
= 27032 27034
all 27035
spec 34 26763 3390
spec 27036 51 27037
spec 27030 26764 27038
+ 26764 51
+ 26763 27040
+ 27022 51
+ 26779 27042
= 27043 26788
= 27042 1
+ 1379 26771
+ 11257 319
= 27047 26804
spec 26796 51 26797
spec 27048 11033 27049
+ 1379 26987
+ 11257 26990
= 27052 26790
refl 27051
law 27054
subst 27053 26987 26771 26988 27055
+ 27022 1
+ 11257 26821
= 27057 27058
+ 2398 5
+ 27060 1
= 27061 26793
all 27062
spec 23 1379 3390
spec 27063 11033 27064
spec 27059 51 27065
subst 27045 27051 27046 27056 27066
subst 27045 27046 27026 27050 27067
refl 27041
law 27069
subst 27044 27040 27026 27068 27070
+ 27023 1
+ 26779 27057
= 27072 27073
+ 27031 5
+ 27075 1
= 27076 27032
all 27077
spec 23 26763 3390
spec 27078 26764 27079
spec 27074 51 27080
subst 27025 27041 27027 27071 27081
subst 27025 27027 26766 27039 27082
s 26765
= 1 27024
+ 26765 0
s 27086
+ 27023 0
s 27088
= 27089 208
add0 26765
law 27091
refl 27087
law 27093
subst 27090 27086 26765 27092 27094
addS 26765 0
law 27096
subst 27025 27087 27084 27095 27097
refl 27021
law 27099
subst 27085 27021 27084 27098 27100
= 26759 208
= 26758 1
* 1 11033
+ 27104 5
+ 1 27105
* 17 27106
* 5 2403
+ 27108 17
+ 5 27109
* 127 27110
= 27111 1
* 17 27105
+ 70 27113
* 127 27109
+ 163 27115
= 27116 1
+ 1379 27113
+ 11257 27115
= 27119 26790
= 27115 1
* 17 27104
+ 27122 69
* 127 27108
+ 27124 436
= 27125 1
+ 26763 69
+ 26779 436
= 27128 26788
refl 27127
law 27130
subst 27129 69 11033 11036 27131
+ 1 436
= 27125 27133
= 27124 1
* 17 11033
* 1 27136
* 5 26186
= 27138 59
= 26186 1
* 11033 17
spec 13580 17 13583
* 69 17
= 26192 1058
refl 27143
law 27145
subst 27144 69 11033 11036 27146
= 1 26192
spec 13592 17 13593
subst 27148 27143 27136 27149 27146
subst 27140 27143 27141 27147 27150
subst 27140 27141 26762 27142 27151
refl 27137
law 27153
subst 27139 27136 26762 27152 27154
* 1379 11033
spec 11558 11033 11559
* 70 11033
* 163 2403
= 27159 11510
refl 27158
law 27161
subst 27160 70 1379 11152 27162
= 1 27159
spec 11570 11033 11573
subst 27164 27158 27122 27165 27162
subst 27135 27158 27156 27163 27166
subst 27135 27156 27137 27157 27167
subst 27135 27137 26763 27155 27168
refl 27123
law 27170
subst 27134 27122 26763 27169 27171
subst 27126 27127 26777 27132 27172
+ 27108 1
* 127 27174
+ 27124 341
= 27175 27176
spec 25731 27104 25732
spec 27177 5 27178
subst 27121 27123 26777 27173 27179
refl 27118
law 27181
subst 27120 27113 26777 27180 27182
+ 1 27115
= 27116 27184
refl 27114
law 27186
subst 27185 70 1379 11152 27187
subst 27117 27118 26783 27183 27188
spec 25731 1 25732
spec 24960 27105 27190
subst 27112 27114 26783 27189 27191
subst 27112 26783 26765 26799 27192
= 26758 341
= 26757 1
+ 27105 1
+ 27109 5
= 27197 1
+ 27104 13
+ 27108 8
+ 5 27174
= 27200 27201
* 17 11005
+ 27203 8
+ 27203 1
+ 5 27205
= 27204 27206
all 27207
spec 34 27104 3390
spec 27208 1 27209
spec 27202 5 27210
+ 27104 8
+ 27108 18
= 27213 27174
refl 27212
law 27215
subst 27214 8 13 14286 27216
+ 27109 1
+ 27108 25
= 27218 27219
+ 27203 5
+ 27221 1
= 27222 27204
all 27223
spec 23 27104 3390
spec 27224 5 27225
spec 27220 1 27226
subst 27198 27212 27199 27217 27227
subst 27198 27199 27106 27211 27228
= 26757 13
= 26756 1
* 5 26772
* 17 16960
= 27233 1
+ 5 27104
spec 12257 27104 12258
* 5 1379
+ 24945 27237
* 17 11257
+ 11065 27239
= 27240 1
+ 5 27237
+ 17 27239
= 27243 25
= 27239 1
* 64 17
spec 25825 17 25826
* 59 17
* 69 127
= 27249 1058
refl 27248
law 27251
subst 27250 59 64 26849 27252
= 1 27249
spec 84 17 26854
subst 27254 27248 27237 27255 27252
subst 27245 27248 27246 27253 27256
subst 27245 27246 27104 27247 27257
refl 27242
law 27259
subst 27244 27237 27104 27258 27260
+ 1 27239
= 27240 27262
refl 27238
law 27264
subst 27263 24945 5 20006 27265
subst 27241 27242 27235 27261 27266
spec 24976 1379 24977
subst 27234 27238 27235 27267 27268
subst 27234 27235 27105 27236 27269
= 26756 70
refl 490
law 27272
subst 27271 489 26772 26980 27273
subst 27231 27232 27105 27270 27274
refl 491
law 27276
subst 27230 490 27105 27275 27277
subst 27195 27196 27106 27229 27278
refl 492
law 27280
subst 27194 491 27106 27279 27281
subst 27103 27107 26765 27193 27282
refl 493
law 27284
subst 27102 492 26765 27283 27285
subst 26760 27084 27021 27101 27286
subst 26760 27021 26766 27083 27287
subst 26760 26766 495 27020 27288
gen 27289
gen 27290
gen 27291
mp 499 26755 27292
intro 27293
* 21908 5
* 2930 1
s 27296
= 27295 27297
imp 27298 89
all 27299
imp 27300 89
imp 27301 89
all 27302
imp 27303 89
= 58 282
imp 27305 89
all 27306
spec 23153 208 3390
spec 323 1 3390
mp 323 27308 27309
= 128 142
imp 27311 89
all 27312
imp 27313 89
spec 11741 127 11754
+ 208 5
= 27316 17
spec 508 5 3390
+ 6 17
= 27319 1
+ 51 13
+ 183 5
= 1 27322
= 27322 1
+ 20258 5
= 27325 1
+ 51 18
= 27327 319
refl 8297
law 27329
subst 27328 8 13 14286 27330
+ 20258 1
+ 51 25
= 27332 27333
spec 8299 5 8300
spec 27334 1 27335
subst 27326 8297 27321 27331 27336
= 27322 13
= 183 1
spec 12257 51 12258
= 1 20277
= 20277 1
= 20281 208
refl 16226
law 27344
subst 27343 13375 5 13377 27345
addS 5 0
law 27347
subst 27342 16226 6 27346 27348
refl 16221
law 27350
subst 27341 16221 6 27349 27351
subst 27339 16221 8295 27340 27352
refl 7
law 27354
subst 27338 6 8295 27353 27355
subst 27324 8296 27321 27337 27356
subst 27323 7 27321 27357 27355
+ 319 5
spec 8299 1 8300
spec 8298 5 27360
= 27319 42
refl 27316
law 27363
subst 27362 208 319 16246 27364
subst 27320 27359 27321 27361 27365
subst 27320 27321 7 27358 27366
subst 27320 7 17 3390 27367
mp 27317 27318 27368
intro 27369
mp 510 27315 27370
mp 27314 27371 3390
mp 2244 27310 27372
* 6439 5
s 26678
= 27374 27375
imp 27376 89
all 27377
imp 27378 89
imp 27379 89
all 27380
imp 27381 89
* 21908 1
* 21907 21907
* 21907 27384
s 27385
= 27383 27386
imp 27387 89
all 27388
= 319 21907
imp 27390 89
all 27391
imp 27392 89
spec 434 467 3390
= 319 655
imp 27395 89
all 27396
imp 27397 89
imp 332 27398
imp 12599 27399
spec 339 183 3390
spec 27400 282 27401
mp 12595 27402 24518
mp 11819 27403 3390
mp 27393 27394 27404
* 650 777
s 27406
* 27407 5
s 26663
= 27408 27409
imp 27410 89
all 27411
imp 27412 89
imp 27413 89
all 27414
imp 27415 89
* 648 6438
* 16886 27417
+ 27418 5
* 6439 27419
= 27420 27375
imp 27421 89
all 27422
imp 27423 89
* 386 21907
* 12695 27425
+ 27426 1
spec 27414 27427 3390
* 21908 27427
* 2930 27426
s 27430
= 27429 27431
spec 27422 27426 3390
= 27420 1
* 21908 27426
+ 27435 27383
* 6439 27418
+ 27437 27374
= 27438 1
+ 27435 27386
* 6438 6438
* 6438 27441
s 27442
+ 27437 27443
= 27444 1
* 600 27426
s 27446
+ 27435 27447
* 22414 27418
s 27449
+ 27437 27450
= 27451 1
+ 21908 600
* 27453 27426
s 27454
+ 6439 22414
* 27456 27418
s 27457
* 1 27418
s 27459
= 27458 27460
= 1 22475
= 22475 1
+ 386 183
* 27464 599
s 27465
+ 648 386
* 27467 606
s 27468
= 27469 1
+ 21907 600
s 27471
= 1 27456
+ 6439 1
+ 6438 1
s 27475
= 27474 27476
spec 11 21907 3390
spec 27477 600 27478
refl 27453
law 27480
subst 27473 27453 27472 27479 27481
= 27469 208
* 27467 1
+ 658 391
= 27484 27485
+ 650 5
* 27487 1
+ 23794 59
= 27488 27489
all 27490
spec 80 386 3390
spec 27491 183 27492
spec 27486 599 27493
refl 27466
law 27495
subst 27483 27465 27471 27494 27496
subst 27470 27472 27453 27482 27497
s 10419
= 22475 27499
+ 386 17
s 27501
= 1 27467
addS 386 17
law 27504
refl 27464
law 27506
subst 27503 27464 27502 27505 27507
= 650 208
+ 648 127
= 1 27510
refl 27501
law 27512
subst 27511 27501 142 3390 27513
refl 648
law 27515
subst 27509 142 27501 27514 27516
subst 25109 27502 27464 27508 27517
refl 2930
law 27519
subst 27500 648 27464 27518 27520
subst 27463 27466 27453 27498 27521
subst 27462 2930 27453 27522 27520
refl 27455
law 27524
subst 27461 27453 2930 27523 27525
+ 27435 27446
s 27527
+ 27437 27449
s 27529
= 27530 208
= 1 27457
* 27456 1
* 6439 1
* 22414 1
+ 27534 27535
= 27533 27536
+ 27407 5
* 27538 1
* 27407 1
+ 27540 59
= 27539 27541
all 27542
spec 80 21908 3390
spec 27543 600 27544
spec 27537 27426 27545
refl 27454
law 27547
subst 27532 27454 27527 27546 27548
refl 27528
law 27550
subst 27531 27527 27454 27549 27551
addS 27435 27446
law 27553
subst 27452 27528 27455 27552 27554
subst 27452 27455 27431 27526 27555
+ 27437 208
= 27444 27557
= 1 27449
= 27449 1
* 183 12695
* 599 27425
* 27561 27562
* 606 27417
* 1 27564
= 27565 27442
* 386 16886
= 1 27567
= 27567 1
* 386 12681
* 386 17
* 648 27571
= 27572 658
refl 27570
law 27574
subst 27573 12681 599 3390 27575
+ 27108 11257
+ 11033 27577
+ 5 27578
= 1 27572
= 27572 1
+ 5 11033
* 17107 27582
* 17109 25526
= 27584 1
+ 27582 27577
+ 25526 1
+ 17 26821
= 27587 27588
spec 24853 11033 24854
spec 27589 27577 27590
* 51 27582
* 127 27582
+ 27592 27593
* 51 25526
* 142 25526
+ 27595 27596
= 27597 1
+ 27582 27593
+ 25526 27596
= 27600 27587
= 27596 1
+ 11257 27108
spec 16966 27108 16967
* 127 11033
+ 163 27605
* 142 2403
+ 161 27607
= 27608 1
+ 11257 27605
+ 2398 27607
= 27611 16964
= 27607 1
* 5 436
* 17 1708
= 27615 70
refl 27614
law 27617
subst 27616 436 2403 11519 27618
* 11257 17
spec 19420 17 19421
* 163 17
* 161 127
= 27623 1058
refl 27622
law 27625
subst 27624 163 11257 16970 27626
= 1 27623
spec 19429 17 19430
subst 27628 27622 27605 27629 27626
subst 27613 27622 27620 27627 27630
subst 27613 27620 27614 27621 27631
subst 27613 27614 27108 27619 27632
refl 27610
law 27634
subst 27612 27605 27108 27633 27635
+ 1 27607
= 27608 27637
refl 27606
law 27639
subst 27638 163 11257 16970 27640
subst 27609 27610 27603 27636 27641
* 142 25
+ 161 1428
= 27643 27644
* 282 8
+ 2154 1283
= 27646 27647
all 27648
spec 74 127 3390
spec 27649 5 27650
spec 27645 11033 27651
subst 27602 27606 27603 27642 27652
subst 27602 27603 27577 27604 27653
refl 27599
law 27655
subst 27601 27593 27577 27654 27656
+ 1 27596
= 27597 27658
= 27595 1
* 51 11033
+ 248 27661
+ 16195 26264
= 27663 1
+ 5 27661
+ 17 26264
= 27666 25
spec 56 11033 3390
refl 27665
law 27669
subst 27667 27661 11033 27668 27670
+ 1 26264
= 27663 27672
refl 27662
law 27674
subst 27673 248 5 17123 27675
subst 27664 27665 27582 27671 27676
spec 26284 11033 26290
subst 27660 27662 27582 27677 27678
refl 27594
law 27680
subst 27659 27592 27582 27679 27681
subst 27598 27599 27586 27657 27682
spec 17130 27582 17136
subst 27585 27594 27586 27683 27684
subst 27585 27586 27579 27591 27685
* 17107 12681
* 17109 27571
= 27688 17128
= 27571 1
* 20258 5
* 17107 17
= 27692 1
+ 248 69
+ 16195 436
= 27695 1
+ 5 69
+ 17 436
= 27698 25
refl 27697
law 27700
subst 27699 69 11033 11036 27701
= 27695 27133
refl 27694
law 27704
subst 27703 248 5 17123 27705
subst 27696 27697 27582 27702 27706
= 26363 26366
spec 17134 17 17135
spec 27708 5 27709
subst 27693 27694 27582 27707 27710
= 27571 1379
refl 12681
law 27713
subst 27712 183 20258 20292 27714
subst 27690 27691 27582 27711 27715
refl 27687
law 27717
subst 27689 12681 27582 27716 27718
* 1 27571
= 27572 27720
subst 27721 386 17107 17158 27575
subst 27581 27687 27583 27719 27722
subst 27581 27583 27579 27686 27723
subst 27580 27570 27579 27724 27575
* 20258 17104
+ 17 2398
* 17107 27727
= 27728 1
+ 11033 27108
+ 17104 27730
+ 2403 27203
+ 27727 27732
= 27733 1
+ 11257 27730
+ 5 27735
+ 2398 27732
+ 17 27737
= 27738 25
= 27737 1
+ 11033 27603
+ 2398 27203
+ 2403 27742
= 27743 26821
refl 27741
law 27745
subst 27744 27603 27577 27604 27746
+ 2398 26821
+ 2403 16964
= 27748 27749
+ 884 8
+ 884 1
+ 5 27752
= 27751 27753
all 27754
spec 34 11257 3390
spec 27755 11033 27756
spec 27750 27108 27757
subst 27740 27741 27578 27747 27758
refl 27736
law 27760
subst 27739 27735 27578 27759 27761
+ 27727 1
+ 17 16964
= 27763 27764
spec 24853 11257 24854
spec 27765 27730 27766
subst 27734 27736 27579 27762 27767
* 51 17104
* 17 17104
+ 27769 27770
* 51 27727
* 127 27727
+ 27772 27773
= 27774 1
+ 17104 27770
+ 27727 27773
= 27777 27763
= 27773 1
+ 69 27239
* 127 2398
+ 436 27781
= 27782 1
+ 11033 27239
+ 2403 27781
= 27785 26821
= 27781 1
* 11033 127
spec 13580 127 13583
* 436 142
= 27790 10478
refl 27249
law 27792
subst 27791 69 11033 11036 27793
= 1 27790
spec 13592 127 13593
subst 27795 27249 27239 27796 27793
subst 27787 27249 27788 27794 27797
subst 27787 27788 27108 27789 27798
refl 27784
law 27800
subst 27786 27239 27108 27799 27801
+ 1 27781
= 27782 27803
refl 27780
law 27805
subst 27804 69 11033 11036 27806
subst 27783 27784 27730 27802 27807
* 127 25
+ 436 341
= 27809 27810
spec 25731 5 25732
spec 27811 11257 27812
subst 27779 27780 27730 27808 27813
refl 27776
law 27815
subst 27778 27770 27730 27814 27816
+ 1 27773
= 27774 27818
= 27772 1
+ 248 26915
* 51 2398
+ 16195 27822
= 27823 1
+ 5 26915
+ 17 27822
= 27826 25
spec 56 11257 3390
refl 27825
law 27829
subst 27827 26915 11257 27828 27830
+ 1 27822
= 27823 27832
refl 27821
law 27834
subst 27833 248 5 17123 27835
subst 27824 27825 17104 27831 27836
spec 26284 11257 26290
subst 27820 27821 17104 27837 27838
refl 27771
law 27840
subst 27819 27769 17104 27839 27841
subst 27775 27776 27731 27817 27842
spec 27708 17104 27709
subst 27729 27771 27731 27843 27844
subst 27729 27731 27579 27768 27845
* 20258 12695
* 17107 16886
= 27848 26363
refl 27847
law 27850
subst 27849 12695 17104 17162 27851
* 1 16886
= 27567 27853
refl 27561
law 27855
subst 27854 183 20258 20292 27856
subst 27569 27847 27726 27852 27857
subst 27569 27726 27579 27846 27858
subst 27569 27579 27570 27725 27859
subst 27569 27570 21907 27576 27860
subst 27568 27561 21907 27861 27856
* 6438 1
= 27863 27442
= 1 27564
= 27564 1
* 599 386
* 27867 21907
* 606 648
* 27869 6438
* 1 6438
= 27870 27871
spec 10441 386 10442
refl 27868
law 27874
subst 27872 27867 21907 27873 27875
= 1 27870
* 27869 1
* 606 658
= 27878 27879
spec 13484 386 13485
spec 27880 21907 27881
subst 27877 27868 27562 27882 27875
subst 27866 27868 27384 27876 27883
refl 27562
law 27885
subst 27865 27562 27384 27884 27886
refl 27385
law 27888
subst 27864 27384 27562 27887 27889
subst 27566 21907 27561 27862 27890
* 16886 1
* 22414 27892
* 27567 1773
= 27893 27894
* 2914 59
* 655 7706
= 27896 27897
all 27898
* 20885 59
* 1031 70
= 27900 27901
all 27902
all 27903
spec 442 183 3390
spec 27904 599 27905
spec 27899 12695 27906
spec 27895 27425 27907
subst 27560 27563 27385 27891 27908
refl 27446
law 27910
subst 27559 27446 27385 27909 27911
refl 27440
law 27913
subst 27558 27385 27446 27912 27914
subst 27445 27448 27431 27556 27915
+ 27437 1
= 27438 27917
refl 27436
law 27919
subst 27918 27383 27386 3390 27920
subst 27439 27440 27431 27916 27921
+ 27418 1
* 6439 27923
+ 27437 27534
= 27924 27925
* 27407 8
+ 27408 27540
= 27927 27928
all 27929
spec 74 21908 3390
spec 27930 27426 27931
spec 27926 1 27932
subst 27434 27436 27431 27922 27933
mp 27432 27433 27934
intro 27935
mp 27424 27428 27936
intro 27937
mp 27416 3390 27938
intro 27939
gen 27940
mp 27389 27405 27941
intro 27942
dne 27943
mp 27382 3390 27944
intro 27945
gen 27946
mp 27307 27373 27947
intro 27948
dne 27949
mp 27304 3390 27950
intro 27951
gen 27952
mp 465 3390 27953
intro 27954
dne 27955
intro 27956
intro 27957
intro 27958
intro 27959
gen 27960
gen 27961
gen 27962
gen 27963
mp 488 27294 27964
intro 27965
* 1708 69
= 27967 1
* 127 83
* 127 69
* 142 27970
= 27971 1
* 127 25824
* 161 163
= 1 27974
spec 19429 70 19430
refl 438
law 27977
subst 27975 438 27973 27976 27978
= 27971 1428
= 27970 1
* 17 163
= 1 27982
= 27982 1
= 27982 70
refl 25824
law 27986
subst 27985 70 1379 11152 27987
subst 27984 27237 27104 27258 27988
subst 27983 25824 27104 27989 27987
* 17 64
= 27605 1
* 1 69
= 27614 59
refl 27993
law 27995
subst 27994 69 11033 11036 27996
* 1379 5
spec 11558 5 11559
* 70 5
= 27622 1379
refl 28000
law 28002
subst 28001 70 1379 11152 28003
= 1 27622
spec 11570 5 11573
subst 28005 28000 27991 28006 28003
subst 27992 28000 27998 28004 28007
subst 27992 27998 27993 27999 28008
subst 27992 27993 27104 27997 28009
= 27970 341
refl 83
law 28012
subst 28011 59 64 26849 28013
subst 27981 27991 27104 28010 28014
subst 27981 27104 25824 27990 28015
refl 27969
law 28017
subst 27980 83 25824 28016 28018
subst 27972 27973 438 27979 28019
spec 26200 59 26201
subst 27968 27969 438 28020 28021
gen 28022
gen 28023
gen 28024
gen 28025
mp 443 27966 28026
intro 28027
* 17 26761
s 28029
= 12684 28030
imp 28031 89
all 28032
imp 28033 89
s 59
* 6 28035
= 28036 429
spec 28032 28035 3390
s 64
* 208 28039
* 1 1
* 1 28041
s 28042
= 28040 28043
* 6 5
s 28045
* 22096 28046
= 28047 1
+ 28041 28042
+ 28041 28049
+ 28041 28050
+ 1 28051
+ 1 28052
+ 1 28053
+ 51 28054
+ 51 28055
* 208 208
* 208 28057
s 28058
* 6 6
* 6 28060
s 28061
= 1 28062
= 28062 1
+ 28055 51
+ 427 428
+ 427 28066
+ 427 28067
+ 5 28068
+ 5 28069
+ 5 28070
+ 51 28071
+ 28072 51
= 28073 1
+ 28054 51
+ 51 28075
+ 28071 51
+ 51 28077
= 28078 319
= 28077 1
+ 51 28053
+ 1 28081
spec 26319 28053 26321
+ 28053 51
+ 1 28084
+ 28070 51
+ 5 28086
= 28087 8
= 28086 1
+ 51 28052
+ 1 28090
spec 26319 28052 26321
+ 28052 51
+ 1 28093
+ 28069 51
+ 5 28095
= 28096 8
= 28095 1
+ 51 28051
+ 1 28099
spec 26319 28051 26321
+ 28051 51
+ 1 28102
+ 28068 51
+ 5 28104
= 28105 8
= 28104 1
+ 51 28050
+ 28041 28108
+ 427 319
+ 427 1
+ 51 28111
= 28110 28112
+ 26761 8
+ 26761 1
+ 5 28115
= 28114 28116
all 28117
spec 34 28041 3390
spec 28118 51 28119
spec 28113 28050 28120
+ 28050 51
+ 28041 28122
+ 28067 51
+ 427 28124
= 28125 28111
= 28124 1
+ 51 28049
+ 28041 28128
spec 28113 28049 28120
+ 28049 51
+ 28041 28131
+ 28066 51
+ 427 28133
= 28134 28111
= 28133 1
+ 51 28042
+ 28041 28137
spec 28113 28042 28120
+ 28042 51
+ 28041 28140
+ 428 51
+ 427 28142
= 28143 28111
+ 428 1
+ 1 428
= 28145 28146
spec 15 28042 3390
spec 28147 51 28148
refl 28141
law 28150
subst 28144 28140 28137 28149 28151
+ 28066 1
+ 427 28145
= 28153 28154
+ 26761 5
+ 28156 1
= 28157 28114
all 28158
spec 23 28041 3390
spec 28159 28042 28160
spec 28155 51 28161
subst 28136 28141 28138 28152 28162
subst 28136 28138 28128 28139 28163
refl 28132
law 28165
subst 28135 28131 28128 28164 28166
+ 28067 1
+ 427 28153
= 28168 28169
spec 28159 28049 28160
spec 28170 51 28171
subst 28127 28132 28129 28167 28172
subst 28127 28129 28108 28130 28173
refl 28123
law 28175
subst 28126 28122 28108 28174 28176
+ 28068 1
+ 427 28168
= 28178 28179
spec 28159 28050 28160
spec 28180 51 28181
subst 28107 28123 28109 28177 28182
subst 28107 28109 28099 28121 28183
refl 28103
law 28185
subst 28106 28102 28099 28184 28186
+ 28069 1
+ 5 28178
= 28188 28189
spec 22 28051 24895
spec 28190 51 28191
subst 28098 28103 28100 28187 28192
subst 28098 28100 28090 28101 28193
refl 28094
law 28195
subst 28097 28093 28090 28194 28196
+ 28070 1
+ 5 28188
= 28198 28199
spec 22 28052 24895
spec 28200 51 28201
subst 28089 28094 28091 28197 28202
subst 28089 28091 28081 28092 28203
refl 28085
law 28205
subst 28088 28084 28081 28204 28206
+ 28071 1
+ 5 28198
= 28208 28209
spec 22 28053 24895
spec 28210 51 28211
subst 28080 28085 28082 28207 28212
subst 28080 28082 28055 28083 28213
refl 28076
law 28215
subst 28079 28075 28055 28214 28216
+ 28072 1
+ 51 28208
= 28218 28219
spec 8299 28054 8300
spec 28220 51 28221
subst 28074 28076 28056 28217 28222
s 28055
= 1 28073
+ 28055 0
s 28226
+ 28072 0
s 28228
= 28229 208
add0 28055
law 28231
refl 28227
law 28233
subst 28230 28226 28055 28232 28234
addS 28055 0
law 28236
subst 28074 28227 28224 28235 28237
refl 28065
law 28239
subst 28225 28065 28224 28238 28240
= 28062 208
= 28061 1
+ 1 28041
+ 1 28244
+ 51 28245
* 319 28246
+ 5 427
+ 5 28248
+ 51 28249
* 8295 28250
= 28251 1
+ 1 28050
+ 28246 28253
+ 5 28067
+ 28250 28255
= 28256 1
+ 28245 28253
+ 51 28258
+ 28249 28255
+ 51 28260
= 28261 319
= 28260 1
+ 28244 28253
+ 1 28264
+ 28248 28255
+ 5 28266
= 28267 8
= 28266 1
+ 28041 28253
+ 1 28270
+ 427 28255
+ 5 28272
= 28273 8
+ 427 8
+ 5 28111
= 28275 28276
spec 28118 1 28119
spec 28277 28050 28278
refl 28271
law 28280
subst 28274 28270 28052 28279 28281
+ 28248 1
= 28283 28276
spec 22 28041 24895
spec 28284 28253 28285
subst 28269 28271 28053 28282 28286
refl 28265
law 28288
subst 28268 28264 28053 28287 28289
+ 28249 1
+ 5 28283
= 28291 28292
spec 22 28244 24895
spec 28293 28253 28294
subst 28263 28265 28054 28290 28295
refl 28259
law 28297
subst 28262 28258 28054 28296 28298
+ 28250 1
+ 51 28291
= 28300 28301
spec 8299 28245 8300
spec 28302 28253 28303
subst 28257 28259 28055 28299 28304
* 51 28246
* 1 28246
+ 28306 28307
* 51 28250
* 5 28250
+ 28309 28310
= 28311 1
+ 28246 28307
+ 28250 28310
= 28314 28300
= 28310 1
* 1 28245
+ 52 28317
* 5 28249
+ 24945 28319
= 28320 1
+ 1 28317
+ 5 28319
= 28323 8
= 28319 1
* 1 28244
+ 28041 28326
* 5 28248
+ 427 28328
= 28329 28111
* 5 8
+ 427 59
= 28331 28332
spec 73 1 24997
spec 28333 28041 28334
refl 28327
law 28336
subst 28330 28326 28049 28335 28337
spec 28333 28244 28334
subst 28325 28327 28050 28338 28339
refl 28322
law 28341
subst 28324 28317 28050 28340 28342
+ 1 28319
= 28320 28344
refl 28318
law 28346
subst 28345 52 1 25005 28347
subst 28321 28322 28253 28343 28348
spec 25012 28245 25013
subst 28316 28318 28253 28349 28350
refl 28313
law 28352
subst 28315 28307 28253 28351 28353
+ 1 28310
= 28311 28355
= 28309 1
* 51 28245
+ 26912 28358
* 51 28249
+ 26912 28360
= 28361 1
+ 51 28358
+ 51 28360
= 28364 319
= 28360 1
* 51 28244
+ 55 28367
* 51 28248
+ 248 28369
= 28370 1
+ 1 28367
+ 5 28369
= 28373 8
= 28369 1
* 51 28041
+ 55 28376
* 51 427
+ 248 28378
= 28379 1
+ 1 28376
+ 5 28378
= 28382 8
spec 56 28041 3390
refl 28381
law 28385
subst 28383 28376 28041 28384 28386
+ 1 28378
= 28379 28388
refl 28377
law 28390
subst 28389 55 1 15539 28391
subst 28380 28381 28244 28387 28392
spec 26288 1 26289
spec 26287 28041 28394
subst 28375 28377 28244 28393 28395
refl 28372
law 28397
subst 28374 28367 28244 28396 28398
+ 1 28369
= 28370 28400
refl 28368
law 28402
subst 28401 55 1 15539 28403
subst 28371 28372 28245 28399 28404
spec 26287 28244 28394
subst 28366 28368 28245 28405 28406
refl 28363
law 28408
subst 28365 28358 28245 28407 28409
+ 1 28360
= 28361 28411
refl 28359
law 28413
subst 28412 26912 51 26927 28414
subst 28362 28363 28246 28410 28415
spec 26934 28245 26935
subst 28357 28359 28246 28416 28417
refl 28308
law 28419
subst 28356 28306 28246 28418 28420
subst 28312 28313 28254 28354 28421
spec 17134 1 17135
spec 17133 28246 28423
subst 28252 28308 28254 28422 28424
subst 28252 28254 28055 28305 28425
* 319 28057
* 8295 28060
= 28428 17131
= 28060 1
* 319 319
* 8295 8295
= 28432 1
+ 319 28244
spec 8298 28244 27360
* 1 319
+ 26932 28436
* 51 8295
* 5 8295
+ 28438 28439
= 28440 1
+ 319 28436
+ 8295 28439
= 28443 8296
= 28439 1
+ 52 28041
+ 24945 427
+ 1 427
= 28447 28448
refl 28446
law 28450
subst 28449 52 1 25005 28451
spec 25012 1 25013
subst 28445 28446 28244 28452 28453
refl 28442
law 28455
subst 28444 28436 28244 28454 28456
+ 1 28439
= 28440 28458
= 28438 1
+ 26912 248
= 28461 1
+ 51 55
+ 51 248
= 28464 319
refl 28463
law 28466
subst 28465 55 1 15539 28467
+ 1 248
= 28461 28469
refl 26933
law 28471
subst 28470 26912 51 26927 28472
subst 28462 28463 319 28468 28473
spec 26934 1 26935
subst 28460 26933 319 28474 28475
refl 28437
law 28477
subst 28459 26932 319 28476 28478
subst 28441 28442 28434 28457 28479
spec 17133 319 28423
subst 28433 28437 28434 28480 28481
subst 28433 28434 28246 28435 28482
* 319 208
* 8295 6
= 28485 17131
refl 28484
law 28487
subst 28486 208 319 16246 28488
* 1 6
= 28060 28490
refl 28057
law 28492
subst 28491 208 319 16246 28493
subst 28430 28484 28431 28489 28494
subst 28430 28431 28246 28483 28495
refl 28427
law 28497
subst 28429 28057 28246 28496 28498
* 1 28060
= 28061 28500
refl 28058
law 28502
subst 28501 208 319 16246 28503
subst 28243 28427 28247 28499 28504
subst 28243 28247 28055 28426 28505
refl 28059
law 28507
subst 28242 28058 28055 28506 28508
subst 28064 28224 28065 28241 28509
subst 28064 28065 28056 28223 28510
subst 28063 28059 28056 28511 28508
+ 51 319
+ 51 28244
* 28513 28514
+ 51 8295
+ 51 28248
* 28516 28517
= 28518 1
+ 1 28253
+ 51 28520
+ 28514 28521
+ 5 28255
+ 51 28523
+ 28517 28524
= 28525 1
+ 28244 28521
+ 51 28527
+ 28248 28524
+ 51 28529
= 28530 319
= 28529 1
+ 28041 28521
+ 1 28533
+ 427 28524
+ 5 28535
= 28536 8
= 28535 1
+ 28041 28520
+ 51 28539
+ 427 28523
+ 51 28541
= 28542 319
= 28541 1
spec 28277 28253 28278
subst 28544 28271 28053 28282 28545
refl 28540
law 28547
subst 28543 28539 28053 28546 28548
spec 28113 28520 28120
subst 28538 28540 28081 28549 28550
refl 28534
law 28552
subst 28537 28533 28081 28551 28553
spec 28284 28521 28285
subst 28532 28534 28082 28554 28555
subst 28532 28082 28055 28083 28556
refl 28528
law 28558
subst 28531 28527 28055 28557 28559
+ 28517 1
+ 51 28283
= 28561 28562
spec 8299 28244 8300
spec 28563 28521 28564
subst 28526 28528 28056 28560 28565
* 51 28514
* 319 28514
+ 28567 28568
* 51 28517
* 8295 28517
+ 28570 28571
= 28572 1
+ 28514 28568
+ 28517 28571
= 28575 28561
= 28571 1
+ 1 28049
+ 28514 28578
+ 5 28066
+ 28517 28580
= 28581 1
+ 28244 28578
+ 51 28583
+ 28248 28580
+ 51 28585
= 28586 319
= 28585 1
+ 28041 28578
+ 1 28589
+ 427 28580
+ 5 28591
= 28592 8
spec 28277 28049 28278
refl 28590
law 28595
subst 28593 28589 28253 28594 28596
spec 28284 28578 28285
subst 28588 28590 28520 28597 28598
refl 28584
law 28600
subst 28587 28583 28520 28599 28601
spec 28563 28578 28564
subst 28582 28584 28521 28602 28603
* 1 28514
+ 28567 28605
* 5 28517
+ 28570 28607
= 28608 1
+ 28514 28605
+ 28517 28607
= 28611 28561
= 28607 1
+ 52 28326
+ 24945 28328
= 28615 1
+ 1 28326
+ 5 28328
= 28618 8
refl 28617
law 28620
subst 28619 28326 28049 28335 28621
+ 1 28328
= 28615 28623
refl 28614
law 28625
subst 28624 52 1 25005 28626
subst 28616 28617 28578 28622 28627
spec 25012 28244 25013
subst 28613 28614 28578 28628 28629
refl 28610
law 28631
subst 28612 28605 28578 28630 28632
+ 1 28607
= 28608 28634
= 28570 1
+ 26912 28367
+ 26912 28369
= 28638 1
+ 51 28367
+ 51 28369
= 28641 319
refl 28640
law 28643
subst 28642 28367 28244 28396 28644
= 28638 28400
refl 28637
law 28647
subst 28646 26912 51 26927 28648
subst 28639 28640 28514 28645 28649
spec 26934 28244 26935
subst 28636 28637 28514 28650 28651
refl 28606
law 28653
subst 28635 28567 28514 28652 28654
subst 28609 28610 28579 28633 28655
spec 17133 28514 28423
subst 28577 28606 28579 28656 28657
subst 28577 28579 28521 28604 28658
refl 28574
law 28660
subst 28576 28568 28521 28659 28661
+ 1 28571
= 28572 28663
refl 28569
law 28665
subst 28664 28567 28514 28652 28666
subst 28573 28574 28522 28662 28667
* 28516 1
+ 55 17131
= 28669 28670
spec 17134 319 17135
spec 28671 28514 28672
subst 28519 28569 28522 28668 28673
subst 28519 28522 28056 28566 28674
* 208 1
s 28676
* 28513 28677
* 28516 28046
= 28679 28669
= 28046 1
+ 28244 51
+ 28248 51
= 28683 1
+ 51 28041
+ 1 28685
spec 26319 28041 26321
+ 28041 51
+ 1 28688
+ 427 51
+ 5 28690
= 28691 8
= 28111 28448
spec 15 28041 3390
spec 28693 51 28694
refl 28689
law 28696
subst 28692 28688 28685 28695 28697
spec 28284 51 28285
subst 28684 28689 28686 28698 28699
subst 28684 28686 28514 28687 28700
s 28244
= 1 28683
+ 28244 0
s 28704
+ 28248 0
s 28706
= 28707 208
add0 28244
law 28709
refl 28705
law 28711
subst 28708 28704 28244 28710 28712
addS 28244 0
law 28714
subst 28684 28705 28702 28713 28715
refl 28682
law 28717
subst 28703 28682 28702 28716 28718
= 28046 208
= 28045 1
* 319 1
* 8295 5
= 28723 1
+ 55 28041
+ 248 427
= 28726 28448
refl 28725
law 28728
subst 28727 55 1 15539 28729
spec 17133 1 28423
subst 28724 28725 28244 28730 28731
= 28045 64
refl 28676
law 28734
subst 28733 208 319 16246 28735
subst 28721 28722 28244 28732 28736
refl 28677
law 28738
subst 28720 28676 28244 28737 28739
subst 28681 28702 28682 28719 28740
subst 28681 28682 28514 28701 28741
refl 28678
law 28743
subst 28680 28677 28514 28742 28744
* 1 28046
= 28047 28746
s 208
= 22096 1
+ 319 51
+ 8295 51
= 28751 1
+ 51 16218
+ 51 16221
= 28754 319
refl 28753
law 28756
subst 28755 16218 319 16220 28757
spec 8298 51 27360
subst 28752 28753 28513 28758 28759
s 319
= 1 28751
+ 319 0
s 28763
+ 8295 0
s 28765
= 28766 208
add0 319
law 28768
refl 28764
law 28770
subst 28767 28763 319 28769 28771
addS 319 0
law 28773
subst 28752 28764 28761 28772 28774
refl 28750
law 28776
subst 28762 28750 28761 28775 28777
= 22096 208
refl 28748
law 28780
subst 28779 208 319 16246 28781
subst 28749 28761 28750 28778 28782
subst 28749 28750 28513 28760 28783
* 28748 28677
refl 28785
law 28786
subst 28747 28748 28513 28784 28787
subst 28048 28678 28515 28745 28788
subst 28048 28515 28056 28675 28789
subst 28048 28056 28059 28512 28790
subst 28044 208 5 14803 28791
mp 28037 28038 28792
intro 28793
mp 28034 3390 28794
intro 28795
gen 28796
mp 211 14796 28797
intro 28798
dne 28799
intro 28800
gen 28801
mp 435 28028 28802
intro 28803
spec 213 1 3390
mp 207 28805 12952
intro 28806
gen 28807
mp 426 28804 28808
intro 28809
imp 413 89
all 28811
= 23607 17
imp 28813 89
all 28814
imp 28815 89
imp 28816 89
imp 703 28817
imp 28818 89
imp 28819 89
all 28820
imp 28821 89
* 208 5
spec 403 28823 3390
spec 28822 17 28824
imp 711 89
all 28826
imp 28827 89
spec 28826 1 3390
imp 23614 711
* 468 1
+ 28831 5
= 28832 599
imp 28833 89
all 28834
imp 28835 89
imp 28836 89
imp 21652 28837
imp 28838 89
imp 28839 21661
all 28840
= 406 606
imp 28842 89
all 28843
imp 28844 89
imp 28845 89
imp 272 28846
imp 28847 89
= 606 274
imp 28849 89
all 28850
imp 28851 89
imp 28852 89
imp 272 28853
imp 28854 89
imp 28848 28855
all 28856
all 28857
spec 417 127 3390
spec 28858 17 28859
spec 28841 5 28860
spec 28830 1 28861
mp 413 28862 3390
mp 281 28829 28863
intro 28864
mp 28828 3390 28865
intro 28866
gen 28867
mp 28812 28825 28868
intro 28869
dne 28870
gen 28871
gen 28872
gen 28873
mp 424 28810 28874
intro 28875
mp 412 3390 23741
intro 28877
dne 28878
mp 272 3390 28879
mp 410 3390 3390
intro 28881
intro 28882
mp 412 3390 28883
intro 28884
dne 28885
spec 551 1 3390
= 1 23754
subst 28888 406 142 3390 23762
subst 12660 406 274 23763 28889
mp 275 28887 28890
intro 28891
mp 553 3390 28892
intro 28893
gen 28894
mp 409 28886 28895
intro 28896
dne 28897
mp 278 28880 28898
intro 28899
intro 28900
gen 28901
gen 28902
gen 28903
gen 28904
mp 418 28876 28905
intro 28906
= 392 183
imp 28908 89
all 28909
imp 28910 89
imp 28911 89
imp 390 28912
imp 28913 89
imp 28914 89
all 28915
imp 28916 89
imp 402 28917
all 28918
= 14808 0
imp 28920 89
all 28921
imp 28922 89
imp 28923 89
imp 14807 28924
imp 28925 89
imp 28926 89
all 28927
imp 28928 89
ind 402
+ 58 0
= 28931 0
imp 28932 89
all 28933
imp 28934 89
imp 28935 89
imp 323 28936
imp 28937 89
spec 28927 0 3390
mp 323 3390 27309
* 208 0
+ 28941 0
= 28942 0
spec 28933 0 3390
* 6 0
+ 28945 0
= 28946 1
mul0 208
law 28948
add0 28941
law 28950
subst 28947 28941 0 28949 28951
mp 28943 28944 28952
intro 28953
mp 28935 28940 28954
intro 28955
mp 28938 28939 28956
intro 28957
mp 28929 28930 28958
+ 658 5
= 28960 386
imp 28961 89
all 28962
imp 28963 89
imp 28964 89
imp 11733 28965
imp 28966 89
imp 28967 89
all 28968
imp 28969 89
mp 396 3390 3390
intro 28971
intro 28972
mp 398 3390 28973
intro 28974
dne 28975
+ 23794 5
= 28977 648
imp 28978 89
all 28979
imp 28980 89
imp 28981 89
imp 14834 28982
imp 28983 89
imp 28984 89
all 28985
imp 28986 89
= 6 386
imp 28988 89
= 21851 648
imp 28990 89
all 28991
imp 28992 89
+ 658 183
= 28994 386
imp 28995 89
all 28996
imp 28997 89
imp 28998 89
imp 28993 28999
imp 29000 89
spec 28985 6 3390
imp 27339 89
= 21856 5
imp 29004 89
all 29005
imp 29006 89
imp 29003 29007
imp 11749 29008
spec 225 6 3390
spec 29009 386 29010
mp 23037 29011 3390
mp 28989 29012 3390
mp 28993 3390 29013
+ 391 6
= 29015 183
spec 28996 1 3390
+ 655 183
= 29018 1
s 392
s 23784
= 29021 208
refl 29020
law 29023
subst 29022 392 17 3390 29024
addS 391 5
law 29026
subst 29019 29020 183 29025 29027
mp 29016 29017 29028
intro 29029
mp 28998 29014 29030
intro 29031
mp 29001 29002 29032
intro 29033
mp 28987 3390 29034
intro 29035
+ 658 0
= 29037 386
imp 29038 89
all 29039
imp 29040 89
imp 29041 89
imp 12599 29042
imp 29043 89
spec 28985 0 3390
spec 323 127 3390
mp 12599 3390 29046
* 386 208
+ 29048 0
= 29049 183
spec 29039 208 3390
+ 24206 0
= 29052 1
+ 391 386
= 24052 1
+ 64 1
+ 64 183
= 29056 29057
= 1 648
= 1 183
refl 6
law 29061
subst 29060 6 386 3390 29062
refl 386
law 29064
subst 29059 386 6 29063 29065
+ 58 6
refl 29067
law 29068
subst 29058 6 386 29066 29069
subst 29055 29015 183 29028 29070
mulS 386 1
law 29072
add0 29048
law 29074
subst 29053 29048 29054 29073 29075
subst 29053 29054 183 29071 29076
mp 29050 29051 29077
intro 29078
mp 29041 29047 29079
intro 29080
mp 29044 29045 29081
intro 29082
mp 28987 3390 29083
intro 29084
mp 28989 29036 29085
intro 29086
dne 29087
mp 28987 3390 29088
intro 29089
gen 29090
mp 395 28976 29091
intro 29092
dne 29093
intro 29094
mp 398 3390 23944
intro 29096
dne 29097
mp 390 29095 29098
mp 28970 3390 29099
intro 29100
gen 29101
mp 401 3390 29102
intro 29103
dne 29104
intro 29105
gen 29106
mp 28919 28959 29107
gen 29108
mp 404 28907 29109
intro 29110
= 8 386
imp 29112 89
all 29113
imp 29114 89
imp 29115 371
imp 332 29116
all 29117
imp 29118 375
imp 29119 89
imp 29120 89
imp 332 29121
imp 29122 89
imp 29123 89
all 29124
imp 29125 89
imp 383 29126
all 29127
imp 2046 371
imp 332 29129
all 29130
imp 29131 215
imp 29132 89
imp 29133 89
imp 332 29134
imp 29135 89
imp 29136 89
all 29137
imp 29138 89
ind 383
= 59 183
imp 29141 89
all 29142
imp 29143 89
imp 2046 29144
imp 332 29145
all 29146
imp 117 89
imp 29147 29148
imp 29149 89
imp 29150 89
imp 323 29151
imp 29152 89
spec 29137 208 3390
= 319 0
imp 29155 89
all 29156
imp 29157 89
spec 196 0 3390
spec 12608 1 12609
spec 12607 0 29160
mp 332 29161 3390
mp 2046 29162 3390
mp 29158 29159 29163
intro 29164
dne 29165
intro 29166
intro 29167
gen 29168
mp 29147 3390 29169
mp 117 29170 23589
intro 29171
mp 29150 28940 29172
intro 29173
mp 29153 29154 29174
intro 29175
mp 29139 29140 29176
= 8 648
imp 29178 89
all 29179
imp 29180 89
imp 29181 371
imp 332 29182
all 29183
imp 722 89
imp 29184 29185
imp 29186 89
imp 29187 89
imp 332 29188
imp 29189 89
imp 29190 89
all 29191
imp 29192 89
* 5 183
= 319 29194
imp 29195 89
all 29196
imp 29197 89
* 17 386
= 59 29199
imp 29200 89
all 29201
imp 29202 89
imp 29115 29203
imp 332 29204
all 29205
= 128 29194
imp 29207 89
all 29208
imp 29209 89
imp 29210 89
imp 29206 29211
imp 29212 89
imp 29213 89
imp 29198 29214
imp 29215 89
spec 29191 28490 3390
spec 339 1 3390
spec 338 6 29218
mp 332 29219 3390
spec 323 5 3390
mp 12972 29220 29221
mp 29198 3390 29222
imp 29060 89
spec 11050 183 11052
imp 451 503
imp 332 29226
spec 29227 1 3390
mp 332 29228 3390
spec 354 17 11734
spec 224 183 24301
mp 29115 29231 3390
mp 29224 29232 3390
mp 390 29230 29233
mp 367 29229 29234
mp 371 29225 29235
mp 29203 3390 29236
intro 29237
= 64 29194
spec 29201 5 3390
= 1379 29199
subst 2024 1 183 3390 6655
* 1 386
= 391 29243
spec 66 183 3390
spec 29244 5 29245
subst 29241 183 1 29242 29246
mp 29239 29240 29247
intro 29248
mp 29203 3390 29249
intro 29250
mp 29224 29238 29251
intro 29252
dne 29253
intro 29254
intro 29255
gen 29256
mp 29206 3390 29257
= 8 29194
imp 29259 89
all 29260
imp 29261 89
spec 14998 1 14999
spec 24443 28490 29263
mp 136 29264 3390
spec 362 1 3390
spec 361 6 29266
mp 12972 29267 29221
mp 29262 29265 29268
mp 29210 29258 29269
intro 29270
mp 29213 29223 29271
intro 29272
mp 29216 29217 29273
intro 29274
intro 29275
mp 136 3390 3390
intro 29277
intro 29278
mp 376 3390 29279
intro 29280
dne 29281
mp 136 29276 29282
intro 29283
mp 374 3390 3390
intro 29285
intro 29286
mp 376 3390 29287
intro 29288
dne 29289
mp 374 29284 29290
intro 29291
mp 377 3390 3390
intro 29293
intro 29294
mp 379 3390 29295
intro 29296
dne 29297
mp 377 29292 29298
intro 29299
mp 379 3390 23003
intro 29301
dne 29302
mp 332 29300 29303
intro 29304
mp 380 29305 3390
mp 29193 3390 29306
intro 29307
gen 29308
mp 382 3390 29309
intro 29310
dne 29311
intro 29312
gen 29313
mp 29128 29177 29314
gen 29315
mp 385 29111 29316
intro 29317
+ 11065 1
= 29319 69
imp 29320 89
all 29321
imp 29322 89
= 25 11065
imp 29324 89
all 29325
imp 29326 89
= 128 25721
imp 29328 89
all 29329
imp 29330 89
+ 25721 1
= 29332 5
imp 29333 89
all 29334
imp 29335 89
imp 29336 136
imp 29331 29337
spec 24444 24945 24445
spec 29338 59 29339
= 5 24945
spec 24304 24945 24305
= 1 11065
refl 24945
law 29344
subst 29343 24945 5 20006 29345
mp 29341 29342 29346
mp 29327 29340 29347
= 29332 163
imp 29349 89
all 29350
imp 29351 89
imp 332 29352
imp 11618 29353
= 162 2186
imp 29355 89
all 29356
imp 29357 89
imp 123 29358
imp 24487 29359
all 29360
= 12186 163
imp 29362 89
all 29363
imp 29364 89
imp 123 29365
imp 12651 29366
all 29367
all 29368
spec 172 5 3390
spec 29369 5 29370
spec 29361 51 29371
spec 29354 1 29372
mp 11614 29373 11640
mp 332 29374 3390
mp 29323 29348 29375
intro 29376
gen 29377
gen 29378
mp 363 29318 29379
intro 29380
+ 20277 1
= 29382 16221
imp 29383 89
all 29384
imp 29385 89
= 14323 18
imp 29387 89
all 29388
imp 29389 89
imp 29390 1329
all 29391
spec 181 5 3390
spec 29392 1 29393
spec 179 51 29394
= 184 16221
imp 29396 89
all 29397
imp 29398 89
= 29382 183
imp 29400 89
all 29401
imp 29402 89
+ 17141 1
= 29404 386
imp 29405 89
all 29406
imp 29407 89
= 29404 5
imp 29409 89
all 29410
imp 29411 89
imp 11749 29412
imp 29408 29413
+ 17143 1
= 29415 17
imp 29416 89
all 29417
imp 29418 89
= 29415 5
imp 29420 89
all 29421
imp 29422 89
imp 123 29423
imp 29419 29424
all 29425
spec 140 16221 3390
spec 29426 6 29427
spec 29414 16218 29428
= 16221 6
imp 27342 29412
spec 125 16221 3390
spec 29431 6 29432
subst 29060 6 8295 27353 29062
subst 27342 8295 6 29434 27340
mp 29430 29433 29435
mp 29403 29429 29436
= 7 16221
imp 29438 89
all 29439
imp 29440 89
imp 201 11749
imp 12668 29442
spec 21081 208 21082
spec 29443 16218 29444
mp 188 29445 3390
= 208 16218
spec 16213 16218 16214
subst 16222 16218 319 16220 16237
subst 16212 319 16218 29449 16246
mp 29447 29448 29450
mp 29441 29446 29451
mp 29399 29437 29452
mp 29386 29395 29453
intro 29454
gen 29455
gen 29456
mp 356 29381 29457
intro 29458
= 1428 436
imp 29460 89
all 29461
imp 29462 89
* 127 64
= 29464 69
spec 29461 64 3390
* 142 11033
= 29467 1
* 341 5
* 2186 17
= 29470 1379
refl 29469
law 29472
subst 29471 341 17 3390 29473
= 1 29470
spec 11537 5 11540
subst 29475 29469 29464 29476 29473
subst 29468 29469 69 29474 29477
mp 29465 29466 29478
intro 29479
mp 29463 3390 29480
intro 29481
gen 29482
mp 344 3390 29483
intro 29484
dne 29485
intro 29486
gen 29487
gen 29488
gen 29489
mp 353 29459 29490
intro 29491
+ 26912 1
= 29493 69
imp 29494 89
all 29495
imp 29496 89
= 319 26912
imp 29498 89
all 29499
imp 29500 89
= 29493 5
imp 29502 89
all 29503
imp 29504 89
imp 29505 332
imp 29501 29506
spec 12608 26912 12609
spec 29507 59 29508
= 51 26912
imp 17562 332
spec 125 51 3390
spec 29511 26912 29512
= 1 26912
refl 26912
law 29515
subst 29514 26912 51 26927 29516
mp 29510 29513 29517
mp 29501 29509 29518
= 29493 163
imp 29520 89
all 29521
imp 29522 89
imp 332 29523
imp 580 29524
= 24498 2186
imp 29526 89
all 29527
imp 29528 89
imp 123 29529
imp 447 29530
all 29531
spec 24513 5 24514
spec 29532 51 29533
spec 29525 1 29534
mp 328 29535 3390
mp 332 29536 3390
mp 29497 29519 29537
intro 29538
intro 29539
gen 29540
gen 29541
mp 340 29492 29542
intro 29543
gen 12978
mp 324 29544 29545
intro 29546
= 51 255
imp 29548 89
all 29549
imp 29550 89
imp 29551 89
imp 253 29552
imp 29553 89
= 51 274
imp 29555 89
all 29556
imp 29557 89
imp 29558 89
imp 272 29559
imp 29560 89
s 10455
+ 29562 1
= 29563 288
imp 29564 89
all 29565
imp 29566 89
+ 293 10455
= 51 29568
imp 29569 89
all 29570
imp 29571 89
imp 29572 89
imp 29567 29573
imp 29574 89
imp 29561 29575
imp 266 29576
all 29577
all 29578
imp 29554 89
imp 29579 29580
imp 29581 89
imp 29582 89
imp 29554 29583
imp 29584 89
imp 29585 89
all 29586
imp 29587 89
spec 315 51 3390
s 26912
= 247 29590
imp 29591 89
all 29592
imp 29593 89
* 1 29590
+ 29595 51
= 51 29596
imp 29597 89
all 29598
imp 29599 89
imp 29600 89
imp 29594 29601
imp 29602 89
* 183 51
s 29604
= 7 29605
imp 29606 89
all 29607
imp 29608 89
* 1 29605
+ 29610 5
= 51 29611
imp 29612 89
all 29613
imp 29614 89
imp 29615 89
imp 29609 29616
imp 29617 89
+ 16976 1
* 286 51
s 29620
= 29619 29621
imp 29622 89
all 29623
imp 29624 89
* 1 29621
+ 29626 11257
= 51 29627
imp 29628 89
all 29629
imp 29630 89
imp 29631 89
imp 29625 29632
imp 29633 89
imp 29618 29634
imp 266 29635
all 29636
all 29637
imp 29603 89
imp 29638 29639
imp 29640 89
imp 29641 89
imp 29603 29642
imp 29643 89
spec 29586 51 3390
+ 246 0
= 29646 29590
spec 29592 0 3390
= 29646 1
+ 51 51
= 1 29590
= 29590 1
= 1 29650
= 29650 1
+ 51 0
s 29655
= 29656 208
add0 51
law 29658
refl 29656
law 29660
subst 29657 29655 51 29659 29661
addS 51 0
law 29663
subst 29654 29656 246 29662 29664
refl 29650
law 29666
subst 29653 29650 246 29665 29667
= 29590 208
refl 29590
law 29670
subst 29669 26912 51 26927 29671
subst 29652 246 29650 29668 29672
subst 29651 29590 29650 29673 29671
+ 29650 0
add0 29650
law 29676
= 29646 16224
refl 29646
law 29679
subst 29678 246 29650 29668 29680
subst 29649 29675 29650 29677 29681
subst 29649 29650 29590 29674 29682
mp 29647 29648 29683
intro 29684
mp 29594 3390 29685
* 0 29590
+ 29687 51
= 51 29688
spec 29598 0 3390
= 1 29688
= 29688 1
+ 0 51
spec 3 51 3390
= 29688 16218
= 29687 1
* 0 29650
spec 49 29650 3390
= 29687 48
refl 29687
law 29700
subst 29699 29590 29650 29673 29701
subst 29696 29697 0 29698 29702
refl 29688
law 29704
subst 29695 29687 0 29703 29705
subst 29692 29693 51 29694 29706
subst 29691 29688 51 29707 29705
mp 29689 29690 29708
intro 29709
mp 29600 29686 29710
intro 29711
mp 29603 3390 29712
mp 29638 3390 23088
mp 29603 29714 29712
intro 29715
mp 29641 29713 29716
intro 29717
mp 29644 29645 29718
intro 29719
mp 29588 29589 29720
intro 29721
gen 29722
mp 318 29547 29723
intro 29724
imp 132 89
= 236 235
= 235 19393
imp 29728 11785
imp 27314 29729
= 19393 236
imp 29731 1610
imp 1329 29732
all 29733
spec 241 5 3390
spec 29734 17 29735
spec 29730 1 29736
imp 29185 451
spec 221 17 3390
spec 29738 5 29739
mp 29726 29740 3390
mp 462 29737 29741
* 127 6
= 1 29743
refl 235
law 29745
subst 29744 235 236 3390 29746
mp 29727 29742 29747
subst 2091 5 17 29748 6810
mp 37 3390 29749
intro 29750
= 19393 235
imp 29752 20764
imp 147 29753
* 142 208
= 29755 236
imp 29756 12406
imp 14342 29757
all 29758
spec 241 17 3390
spec 29759 5 29760
spec 29754 1 29761
mp 132 29762 3390
mp 237 29763 3390
mp 37 3390 29764
intro 29765
mp 29726 29751 29766
intro 29767
dne 29768
intro 29769
gen 29770
gen 29771
gen 29772
mp 245 29725 29773
intro 29774
= 28490 0
= 142 143
subst 29777 0 1 12950 6649
subst 6642 128 17 3390 29778
intro 29779
= 29056 0
= 25558 0
imp 29782 206
spec 233 64 3390
spec 29783 1 29784
+ 11033 5
= 29786 1
= 1 29194
mulS 1 5
law 29789
refl 28490
law 29791
subst 29788 28490 29056 29790 29792
subst 29787 28490 0 3390 29793
mp 29781 29785 29794
mp 206 29780 29795
intro 29796
+ 29743 28490
+ 29743 0
= 29798 29799
+ 1 29194
= 29801 16224
= 29194 0
imp 29802 29803
+ 1 29199
= 29805 13
= 29199 5
imp 29806 29807
all 29808
spec 46 28490 3390
spec 29809 0 29810
spec 29804 29743 29811
* 142 183
+ 29813 29194
= 29814 1
* 128 6
* 14192 183
= 29817 1
* 17 6
* 127 183
= 29820 1
+ 29813 0
= 1 29822
add0 29743
law 29824
refl 29799
law 29826
subst 29823 29799 29743 29825 29827
= 1 29813
refl 29743
law 29830
subst 29829 29743 29819 3390 29831
subst 29821 29743 29799 29828 29832
* 1 183
= 29817 29834
refl 29816
law 29836
subst 29835 128 17 3390 29837
subst 29818 29819 29799 29833 29838
+ 11257 127
+ 64 29840
+ 1 29841
= 1 29817
* 13848 8295
+ 5 142
* 29845 20258
= 29846 1
+ 1 64
+ 29848 29840
+ 27582 1
+ 5 25558
= 29850 29851
spec 22 64 24895
spec 29852 29840 29853
* 1 8295
* 127 8295
+ 29855 29856
* 5 20258
* 142 20258
+ 29858 29859
= 29860 1
+ 29848 29856
+ 27582 29859
= 29863 29850
= 29859 1
+ 127 11257
spec 13457 11257 13458
+ 25721 163
+ 11097 161
= 29869 1
+ 127 163
+ 142 161
= 29872 143
refl 29871
law 29874
subst 29873 163 11257 16970 29875
= 29869 17121
spec 53 127 3390
refl 29868
law 29879
subst 29877 25721 127 29878 29880
subst 29870 29871 29866 29876 29881
* 142 319
+ 11097 1428
= 29883 29884
spec 27649 51 27650
spec 29885 5 29886
subst 29865 29868 29866 29882 29887
subst 29865 29866 29840 29867 29888
refl 29862
law 29890
subst 29864 29856 29840 29889 29891
+ 1 29859
= 29860 29893
= 29858 1
+ 52 64
+ 24945 11033
+ 1 11033
= 29897 29898
refl 29896
law 29900
subst 29899 52 1 25005 29901
spec 25012 5 25013
subst 29895 29896 29848 29902 29903
refl 29857
law 29905
subst 29894 29855 29848 29904 29906
subst 29861 29862 29849 29892 29907
* 29845 1
+ 59 1428
= 29909 29910
spec 79 127 25023
spec 29911 8295 29912
subst 29847 29857 29849 29908 29913
subst 29847 29849 29842 29854 29914
* 13848 6
* 29845 183
= 29917 29909
refl 29916
law 29919
subst 29918 6 8295 27353 29920
spec 13457 1 13458
subst 29835 128 13848 29922 29837
subst 29818 29916 29844 29921 29923
subst 29818 29844 29842 29915 29924
subst 29843 29816 29842 29925 29837
+ 29840 29848
+ 2398 142
+ 29928 27582
= 29929 1
+ 64 127
+ 1 29931
+ 11257 29932
+ 11033 142
+ 5 29934
+ 2398 29935
= 29936 1
+ 11257 29931
+ 1 29938
+ 2398 29934
+ 5 29940
= 29941 8
+ 2398 25558
+ 11033 16964
= 29943 29944
spec 27755 64 27756
spec 29945 127 29946
refl 29939
law 29948
subst 29942 29938 29841 29947 29949
spec 27755 1 27756
spec 26795 29931 29951
subst 29937 29939 29842 29950 29952
+ 127 29848
+ 11257 29954
+ 142 27582
+ 2398 29956
= 29957 16964
= 29956 1
+ 127 64
+ 1 29960
+ 142 11033
+ 5 29962
= 29963 8
spec 13457 64 13458
refl 29961
law 29966
subst 29964 29960 29931 29965 29967
spec 20308 64 25341
subst 29959 29961 29932 29968 29969
refl 29955
law 29971
subst 29958 29954 29932 29970 29972
+ 29928 1
+ 2398 143
= 29974 29975
+ 884 5
+ 29977 1
= 29978 27751
all 29979
spec 23 11257 3390
spec 29980 127 29981
spec 29976 29848 29982
subst 29930 29955 29933 29973 29983
subst 29930 29933 29842 29953 29984
+ 29840 28490
+ 29928 29194
= 29987 29974
= 29194 1
= 29194 59
subst 29990 6 8295 27353 29792
subst 29989 29855 29848 29904 29991
refl 29986
law 29993
subst 29988 28490 29848 29992 29994
= 29814 29801
= 29813 1
= 29813 1428
subst 29998 6 8295 27353 29831
subst 29997 29856 29840 29889 29999
refl 29798
law 30001
subst 29996 29743 29840 30000 30002
subst 29815 29986 29927 29995 30003
subst 29815 29927 29842 29985 30004
subst 29815 29842 29816 29926 30005
subst 29815 29816 29799 29839 30006
mp 29800 29812 30007
mp 29776 29797 30008
mp 20764 3390 30009
intro 30010
gen 30011
mp 131 3390 30012
intro 30013
dne 30014
intro 30015
intro 30016
gen 30017
gen 30018
gen 30019
mp 242 29775 30020
intro 30021
+ 5 208
= 30023 0
= 208 0
imp 30024 30025
imp 232 30026
all 30027
= 16224 0
imp 30029 1468
ind 232
mp 30030 30031 12946
= 9 0
nz 8
law 30034
s 18
= 30036 1
+ 17 6
= 1 30038
addS 5 1
law 30040
refl 30023
law 30042
subst 30039 30023 9 30041 30043
subst 30037 30023 0 3390 30044
mp 30033 30035 30045
intro 30046
dne 30047
intro 30048
intro 30049
gen 30050
mp 30028 30032 30051
gen 30052
mp 234 30022 30053
intro 30054
spec 21081 1 21082
spec 11751 5 30056
spec 22083 1 22084
mp 123 30058 3390
mp 202 30059 3390
mp 201 30057 30060
mp 219 30061 3390
mp 23070 23071 30062
intro 30063
dne 30064
intro 30065
intro 30066
gen 30067
gen 30068
mp 230 30055 30069
intro 30070
mp 207 28805 3390
spec 1854 1 3390
+ 648 5
= 30074 1
= 1 148
refl 150
law 30077
subst 30076 150 17 3390 30078
subst 1909 17 150 30079 6961
= 30074 143
+ 51 13848
+ 127 208
+ 142 6
= 1 30084
= 30084 1
+ 142 8295
= 30087 1
+ 51 14192
= 30089 319
refl 20304
law 30091
subst 30090 128 13848 29922 30092
+ 142 319
+ 51 143
= 30094 30095
spec 25333 51 25334
spec 30096 1 30097
subst 30088 20304 30082 30093 30098
= 30084 143
refl 30083
law 30101
subst 30100 208 319 16246 30102
subst 30086 20303 30082 30099 30103
subst 30085 30083 30082 30104 30102
+ 17107 1
+ 17109 5
= 30107 1
+ 17109 1
= 30109 30095
spec 8299 127 8300
spec 30110 1 30111
subst 30108 20304 30082 30093 30112
= 30074 13
refl 752
law 30115
subst 30114 386 17107 17158 30116
subst 30075 30106 30082 30113 30117
subst 30075 30082 30083 30105 30118
subst 30081 208 5 14803 30119
subst 30075 150 17 30080 30120
mp 11742 30073 30121
intro 30122
mp 1856 3390 30123
intro 30124
gen 30125
mp 211 30072 30126
intro 30127
dne 30128
mp 11745 3390 30129
intro 30130
= 127 128
subst 30132 0 1 12950 20044
subst 6857 25 5 3390 30133
mp 37 3390 30134
intro 30135
dne 30136
mp 11745 3390 30137
intro 30138
mp 207 30131 30139
intro 30140
dne 30141
mp 11745 3390 30142
intro 30143
gen 30144
mp 122 3390 30145
intro 30146
dne 30147
intro 30148
intro 30149
gen 30150
gen 30151
mp 226 30071 30152
intro 30153
imp 201 89
= 8 183
imp 30156 89
all 30157
imp 30158 89
imp 30155 30159
all 30160
imp 221 30161
all 30162
imp 112 89
imp 30164 2046
all 30165
ind 221
mp 112 3390 12884
intro 30168
dne 30169
intro 30170
gen 30171
mp 30166 30167 30172
spec 190 1 3390
spec 189 17 30174
spec 29738 1 3390
imp 722 12631
spec 190 17 3390
spec 30177 1 30178
mp 136 30179 3390
subst 12603 208 5 14803 30180
mp 11745 3390 30181
intro 30182
mp 375 30176 30183
mp 367 30175 30184
subst 29181 208 5 14803 30185
mp 11649 3390 30186
intro 30187
gen 30188
mp 211 30072 30189
intro 30190
dne 30191
mp 30159 3390 30192
intro 30193
spec 112 6 3390
subst 29115 0 1 12950 30195
mp 30159 3390 30196
intro 30197
mp 207 30194 30198
intro 30199
dne 30200
intro 30201
gen 30202
intro 30203
gen 30204
mp 30163 30173 30205
mp 222 30154 30206
intro 30207
imp 30025 89
= 6 208
imp 30210 89
all 30211
imp 30212 89
imp 30209 30213
imp 213 30214
all 30215
= 0 208
imp 30217 89
all 30218
imp 30219 89
imp 1481 30220
ind 213
dne 18477
intro 30223
mp 30221 30222 30224
= 208 208
spec 30211 1 3390
refl 208
law 30228
mp 30226 30227 30229
intro 30230
intro 30231
intro 30232
gen 30233
mp 30216 30225 30234
mp 214 30208 30235
intro 30236
mp 201 30057 3390
spec 125 1 3390
spec 124 5 30239
subst 2091 5 1 3390 6810
mp 2024 30240 30241
mp 219 30238 30242
mp 23070 23071 30243
intro 30244
intro 30245
gen 30246
gen 30247
mp 205 30237 30248
intro 30249
nz 1
law 30251
= 30023 13375
+ 1 6
= 30254 16224
= 6 0
imp 30255 30256
+ 1 183
= 30258 13
= 183 5
imp 30259 30260
all 30261
spec 46 208 3390
spec 30262 0 30263
spec 30257 5 30264
= 30038 1
= 1 20038
refl 13375
law 30268
subst 30267 13375 5 13377 30269
subst 27324 5 13375 30270 3390
+ 17 8295
= 30272 1
+ 17 319
= 30274 27333
spec 25177 51 25178
spec 30275 1 30276
subst 30273 8297 27321 27331 30277
= 30038 25
subst 30279 208 319 16246 30043
subst 30266 26318 27321 30278 30280
subst 30266 27321 7 27358 30281
subst 30266 7 13375 30271 30282
mp 30253 30265 30283
mp 30025 30252 30284
mp 89 3390 30285
intro 30286
gen 30287
mp 194 3390 30288
intro 30289
dne 30290
intro 30291
gen 30292
mp 197 30250 30293
intro 30294
spec 12666 1 3390
+ 386 5
= 30297 208
= 1 150
refl 25
law 30300
subst 30299 25 5 3390 30301
subst 2091 5 25 30302 6810
= 30297 1
+ 51 42
s 25
s 150
= 1 30307
= 30307 1
+ 42 51
+ 13817 51
= 30311 1
+ 1 20258
spec 26319 17 26321
+ 1 20277
+ 5 17141
= 30316 8
refl 30315
law 30318
subst 30317 20277 20258 20278 30319
+ 13817 1
= 30321 25175
spec 22 17 24895
spec 30322 51 30323
subst 30312 30315 30313 30320 30324
subst 30312 30313 30305 30314 30325
s 42
= 1 30311
+ 42 0
s 30329
+ 13817 0
s 30331
= 30332 208
add0 42
law 30334
refl 30330
law 30336
subst 30333 30329 42 30335 30337
addS 42 0
law 30339
subst 30312 30330 30327 30338 30340
refl 30310
law 30342
subst 30328 30310 30327 30341 30343
= 30307 208
refl 30306
law 30346
subst 30345 25 42 13851 30347
subst 30309 30327 30310 30344 30348
subst 30309 30310 30305 30326 30349
subst 30308 30306 30305 30350 30347
+ 17107 5
= 30352 1
+ 51 150
= 30354 319
refl 27333
law 30356
subst 30355 25 42 13851 30357
= 30106 20304
spec 8299 17 8300
spec 30359 1 30360
subst 30353 27333 30305 30358 30361
= 30297 13
refl 184
law 30364
subst 30363 183 20258 20292 30365
subst 30304 27332 30305 30362 30366
subst 30304 30305 30306 30351 30367
subst 30298 25 5 30303 30368
mp 185 30296 30369
intro 30370
mp 12668 3390 30371
intro 30372
gen 30373
mp 122 3390 30374
intro 30375
dne 30376
intro 30377
gen 30378
gen 30379
mp 191 30295 30380
intro 30381
spec 145 1 3390
+ 128 5
= 30384 18
= 14323 128
= 14192 127
imp 30386 30387
= 22548 8
= 22547 5
imp 30389 30390
all 30391
spec 40 128 3390
spec 30392 17 30393
spec 30388 5 30394
+ 14192 17
= 30396 1
+ 1 13817
+ 148 5
= 1 30399
= 30399 1
+ 14111 5
= 30402 1
+ 5 13848
spec 32 127 25193
+ 17 14192
= 30406 25
refl 25175
law 30408
subst 30407 128 13848 29922 30409
+ 14111 1
+ 17 143
= 30411 30412
spec 24853 127 24854
spec 30413 1 30414
subst 30403 25175 30404 30410 30415
subst 30403 30404 30398 30405 30416
= 30399 13
refl 174
law 30419
subst 30418 150 13817 14136 30420
subst 30401 30321 30398 30417 30421
subst 30400 174 30398 30422 30420
+ 13848 5
+ 29845 17
= 30425 1
+ 1 150
+ 5 148
= 30428 8
refl 30427
law 30430
subst 30429 150 13817 14136 30431
+ 29845 1
= 30433 20307
spec 22 127 24895
spec 30434 5 30435
subst 30426 30427 30398 30432 30436
= 30396 42
refl 30384
law 30439
subst 30438 128 13848 29922 30440
subst 30397 30424 30398 30437 30441
subst 30397 30398 174 30423 30442
subst 30397 174 18 3390 30443
mp 30385 30395 30444
mp 129 30383 30445
intro 30446
mp 147 3390 30447
intro 30448
gen 30449
mp 177 3390 30450
intro 30451
dne 30452
intro 30453
gen 30454
gen 30455
gen 30456
mp 182 30382 30457
intro 30458
= 17048 161
imp 30460 89
all 30461
imp 30462 89
= 17060 1138
imp 30464 89
all 30465
imp 30466 89
+ 11257 1428
+ 1138 30468
= 30469 161
spec 30465 30468 3390
+ 2398 64
+ 16912 30472
= 30473 1058
= 1 24743
refl 562
law 30476
subst 30475 562 142 3390 30477
subst 12198 142 562 30478 12790
* 24743 5
+ 2398 30480
+ 16912 30481
* 24743 1
= 30482 30483
= 1 14192
refl 128
law 30486
subst 30485 128 17 3390 30487
subst 1909 17 128 30488 6961
= 30482 1
+ 11257 884
+ 10409 30491
+ 64 30492
* 562 128
* 24743 14192
= 1 30495
= 30495 1
+ 5 282
* 30498 13848
+ 17 599
* 30500 29845
= 30501 1
+ 64 11257
+ 10409 884
+ 30503 30504
+ 11033 2398
+ 937 10710
+ 30506 30507
= 30508 1
+ 11257 30504
+ 64 30510
+ 2398 30507
+ 11033 30512
= 30513 25558
+ 2398 24823
+ 937 16964
= 30515 30516
spec 27755 10409 27756
spec 30517 884 30518
refl 30511
law 30520
subst 30514 30510 30492 30519 30521
+ 30506 1
= 30523 29944
spec 25668 11257 25669
spec 30524 30504 30525
subst 30509 30511 30493 30522 30526
* 5 13848
* 282 13848
+ 30528 30529
* 17 29845
* 599 29845
+ 30531 30532
= 30533 1
+ 30503 30529
+ 30506 30532
= 30536 30523
= 30532 1
+ 1283 1138
+ 10356 16912
= 30540 1
+ 10409 1138
+ 937 16912
= 30543 24823
spec 10421 127 10422
refl 30542
law 30546
subst 30544 1138 884 30545 30547
+ 1 16912
= 30540 30549
refl 30539
law 30551
subst 30550 1283 10409 10423 30552
subst 30541 30542 30504 30548 30553
spec 14610 1 14611
spec 17626 127 30555
subst 30538 30539 30504 30554 30556
refl 30535
law 30558
subst 30537 30529 30504 30557 30559
+ 1 30532
= 30533 30561
= 30531 1
+ 59 11257
+ 69 2398
= 30565 16965
refl 30564
law 30567
subst 30566 59 64 26849 30568
spec 24961 1 24962
spec 72 127 30570
subst 30563 30564 30503 30569 30571
refl 30530
law 30573
subst 30562 30528 30503 30572 30574
subst 30534 30535 30505 30560 30575
* 30500 1
+ 70 1554
= 30577 30578
* 150 1
+ 341 59
= 30580 30581
all 30582
spec 80 5 3390
spec 30583 282 30584
spec 30579 13848 30585
subst 30502 30530 30505 30576 30586
subst 30502 30505 30493 30527 30587
* 30498 128
* 30500 14192
= 30590 30577
refl 30589
law 30592
subst 30591 128 13848 29922 30593
* 1 14192
= 30495 30595
spec 13920 5 13921
refl 30494
law 30598
subst 30596 562 30498 30597 30599
subst 30497 30589 30499 30594 30600
subst 30497 30499 30493 30588 30601
subst 30496 30494 30493 30602 30599
+ 10409 11257
+ 64 30604
+ 884 30605
+ 937 2398
+ 11033 30607
+ 10710 30608
= 30609 1
+ 884 30604
+ 64 30611
+ 10710 30607
+ 11033 30613
= 30614 25558
= 30613 1
+ 884 11257
+ 10409 30617
+ 10710 2398
+ 937 30619
= 30620 24823
+ 10710 1
+ 1 10710
= 30622 30623
spec 15 884 3390
spec 30624 11257 30625
refl 30618
law 30627
subst 30621 30617 30491 30626 30628
+ 10710 24823
+ 937 30622
= 30630 30631
+ 11324 8
+ 11324 1
+ 5 30634
= 30633 30635
all 30636
spec 34 884 3390
spec 30637 10409 30638
spec 30632 11257 30639
subst 30616 30618 30492 30629 30640
refl 30612
law 30642
subst 30615 30611 30492 30641 30643
+ 10710 25558
+ 11033 30622
= 30645 30646
spec 30637 64 30638
spec 30647 30604 30648
subst 30610 30612 30493 30644 30649
* 562 1
+ 11257 30651
+ 884 30652
+ 10710 30481
= 30654 30622
= 30481 1
+ 64 10409
+ 11257 30657
+ 11033 937
+ 2398 30659
= 30660 1
+ 11257 10409
+ 64 30662
+ 2398 937
+ 11033 30664
= 30665 25558
spec 16966 10409 16967
refl 30663
law 30668
subst 30666 30662 30604 30667 30669
spec 29945 10409 29946
subst 30661 30663 30605 30670 30671
= 30481 16964
= 30480 1
* 30498 1
* 30500 5
= 30676 1
+ 59 1283
+ 69 10356
= 30679 1
+ 64 1283
+ 11033 10356
= 30682 25558
refl 30681
law 30684
subst 30683 1283 10409 10423 30685
= 30679 14579
refl 30678
law 30688
subst 30687 59 64 26849 30689
subst 30680 30681 30657 30686 30690
spec 30579 1 30585
subst 30677 30678 30657 30691 30692
= 30480 64
refl 30651
law 30695
subst 30694 562 30498 30597 30696
subst 30674 30675 30657 30693 30697
refl 30652
law 30699
subst 30673 30651 30657 30698 30700
subst 30656 30658 30605 30672 30701
refl 30653
law 30703
subst 30655 30652 30605 30702 30704
+ 1 30481
= 30482 30706
+ 1138 30652
refl 30708
law 30709
subst 30707 1138 884 30545 30710
subst 30490 30653 30606 30705 30711
subst 30490 30606 30493 30650 30712
subst 30490 30493 30494 30603 30713
subst 30484 128 17 30489 30714
subst 30474 562 142 30479 30715
mp 30470 30471 30716
intro 30717
mp 30467 3390 30718
intro 30719
gen 30720
mp 131 3390 30721
intro 30722
dne 30723
mp 30463 3390 30724
intro 30725
gen 30726
mp 146 3390 30727
intro 30728
dne 30729
intro 30730
intro 30731
gen 30732
gen 30733
gen 30734
gen 30735
mp 173 30459 30736
intro 30737
+ 20251 1
= 30739 148
imp 30740 89
all 30741
imp 30742 89
+ 1141 1
= 30744 20251
imp 30745 89
all 30746
imp 30747 89
+ 20251 8
= 30749 148
spec 30746 8 3390
+ 1141 18
= 30752 13848
+ 24743 1
= 30752 30754
= 30752 1
+ 5 20299
+ 1 30757
+ 562 128
+ 24743 14192
= 1 30760
= 30760 1
+ 30498 13848
+ 30500 29845
= 30764 1
+ 1 20299
+ 5 30766
spec 32 20299 25193
+ 282 13848
+ 5 30769
+ 599 29845
+ 17 30771
= 30772 25
= 30771 1
+ 1 20251
+ 5 1141
= 30776 8
spec 13920 127 13921
refl 30775
law 30779
subst 30777 20251 20299 30778 30780
+ 606 8
+ 5 1721
= 30782 30783
all 30784
spec 34 282 3390
spec 30785 1 30786
spec 13808 127 30787
subst 30774 30775 30766 30781 30788
refl 30770
law 30790
subst 30773 30769 30766 30789 30791
+ 30500 1
+ 17 1503
= 30793 30794
spec 24853 282 24854
spec 30795 13848 30796
subst 30765 30770 30767 30792 30797
subst 30765 30767 30758 30768 30798
+ 30498 128
+ 30500 14192
= 30801 30793
refl 30800
law 30803
subst 30802 128 13848 29922 30804
+ 1 14192
= 30760 30806
refl 30759
law 30808
subst 30807 562 30498 30597 30809
subst 30762 30800 30763 30805 30810
subst 30762 30763 30758 30799 30811
subst 30761 30759 30758 30812 30809
+ 20299 13
+ 142 599
+ 30815 14264
= 30816 1
+ 1 30498
+ 127 30818
+ 5 30500
+ 142 30820
= 30821 1
+ 127 30498
+ 1 30823
+ 142 30500
+ 5 30825
= 30826 8
+ 142 25
= 30828 30412
spec 25333 5 25334
spec 30829 282 30830
refl 30824
law 30832
subst 30827 30823 30757 30831 30833
spec 20308 30498 25341
subst 30822 30824 30758 30834 30835
+ 282 13
+ 127 30837
+ 599 14264
+ 142 30839
= 30840 143
= 30839 1
+ 1 562
+ 5 24743
= 30844 8
refl 30843
law 30846
subst 30845 562 30498 30597 30847
spec 13808 5 30787
subst 30842 30843 30818 30848 30849
refl 30838
law 30851
subst 30841 30837 30818 30850 30852
+ 30815 1
+ 142 1503
= 30854 30855
= 14334 25330
all 30857
spec 23 127 3390
spec 30858 282 30859
spec 30856 13 30860
subst 30817 30838 30819 30853 30861
subst 30817 30819 30758 30836 30862
+ 20299 8
+ 30815 18
= 30865 30854
refl 30864
law 30867
subst 30866 8 13 14286 30868
+ 1 18
= 30752 30870
refl 30749
law 30872
subst 30871 20251 20299 30778 30873
subst 30756 30864 30814 30869 30874
subst 30756 30814 30758 30863 30875
subst 30756 30758 30759 30813 30876
subst 30755 128 17 30489 30877
subst 30753 562 142 30479 30878
mp 30750 30751 30879
intro 30880
mp 30748 3390 30881
intro 30882
gen 30883
mp 131 3390 30884
intro 30885
dne 30886
mp 30743 3390 30887
intro 30888
gen 30889
mp 146 3390 30890
intro 30891
dne 30892
intro 30893
intro 30894
gen 30895
gen 30896
gen 30897
gen 30898
mp 160 30738 30899
intro 30900
= 20306 17
spec 12649 8 3390
+ 282 18
= 30904 1
= 30904 13
= 1 22547
subst 30907 14192 127 3390 22664
subst 1629 127 14192 30908 16684
+ 1 29845
+ 22547 5
= 1 30911
= 30911 1
+ 22839 5
= 30914 1
+ 5 12776
spec 32 142 25193
+ 17 562
= 30918 25
spec 13567 1 13568
refl 20307
law 30921
subst 30919 143 12776 30920 30922
+ 22839 1
+ 17 1344
= 30924 30925
spec 24853 142 24854
spec 30926 1 30927
subst 30915 20307 30916 30923 30928
subst 30915 30916 30910 30917 30929
= 30911 13
spec 13567 5 13568
refl 14323
law 30933
subst 30931 14192 29845 30932 30934
subst 30913 30433 30910 30930 30935
subst 30912 14323 30910 30936 30934
+ 142 13
+ 282 14264
= 30939 1
+ 5 22547
= 30941 8
refl 30806
law 30943
subst 30942 14192 29845 30932 30944
spec 13809 1 13810
spec 25332 5 30946
subst 30940 30806 30910 30945 30947
= 30904 1344
refl 20306
law 30950
subst 30949 8 13 14286 30951
subst 30905 30938 30910 30948 30952
subst 30905 30910 14323 30937 30953
subst 30906 14192 127 30909 30954
subst 30905 128 17 30489 30955
mp 30902 30903 30956
intro 30957
mp 12651 3390 30958
intro 30959
gen 30960
mp 131 3390 30961
intro 30962
dne 30963
mp 1329 3390 30964
intro 30965
gen 30966
mp 131 3390 30967
intro 30968
dne 30969
intro 30970
intro 30971
gen 30972
gen 30973
gen 30974
mp 141 30901 30975
intro 30976
= 13375 1
spec 121 0 3390
= 20038 1
subst 30980 5 1 3390 13377
mp 30978 30979 30981
intro 30982
intro 30983
gen 30984
gen 30985
mp 126 30977 30986
intro 30987
= 16218 208
spec 115 51 3390
= 1 6
subst 30991 208 319 16246 30229
subst 16223 319 208 30992 16220
mp 30989 30990 30993
intro 30994
gen 30995
mp 118 30988 30996
intro 30997
spec 110 1 3390
mp 3 30999 12333
intro 31000
gen 31001
mp 113 30998 31002
intro 31003
= 16224 1
spec 105 0 3390
mp 31005 31006 16229
intro 31007
gen 31008
mp 108 31004 31009
intro 31010
* 1 0
= 31012 0
spec 100 0 3390
mul0 1
law 31015
mp 31013 31014 31016
intro 31017
gen 31018
mp 103 31011 31019
intro 31020
spec 95 1 3390
mp 56 31022 15539
intro 31023
gen 31024
mp 98 31021 31025
intro 31026
spec 90 51 3390
mp 53 31028 25005
intro 31029
gen 31030
mp 93 31027 31031
intro 31032
* 69 208
* 17 236
= 31034 31035
imp 84 31036
all 31037
* 59 0
* 5 31012
= 31039 31040
ind 84
* 69 0
= 31043 1
= 12123 70
= 1 12932
refl 31012
law 31047
subst 31046 31012 0 31016 31048
refl 12932
law 31050
subst 31045 0 31012 31049 31051
= 1 12123
mul0 5
law 31054
subst 31053 12932 0 31055 31051
subst 10597 12932 31040 31052 31056
mul0 59
law 31058
subst 31044 0 31040 31057 31059
mp 31041 31042 31060
* 436 6
= 31062 1
+ 82 69
* 436 5
+ 31065 436
= 31066 1
+ 83 69
+ 27970 436
= 31069 1
+ 59 5
* 17 31071
+ 69 17
* 127 31073
= 31074 341
= 1 29819
mulS 5 1
law 31077
refl 236
law 31079
subst 31076 236 31071 31078 31080
refl 31072
law 31082
subst 31075 31071 236 31081 31083
= 1 31074
* 127 2059
+ 27970 341
= 31086 31087
spec 25731 59 25732
spec 31088 5 31089
subst 31085 31072 31068 31090 31083
subst 31070 31072 31035 31084 31091
= 31066 27133
refl 31064
law 31094
subst 31093 82 83 3390 31095
subst 31067 31068 31035 31092 31096
mulS 69 1
law 31098
subst 31063 31064 31035 31097 31099
intro 31100
gen 31101
mp 31038 31061 31102
gen 31103
gen 31104
mp 87 31033 31105
intro 31106
* 14296 5
= 31108 1
* 1 18
* 5 14296
= 31111 1
+ 1379 64
+ 11257 11033
= 31114 1
+ 70 64
+ 163 11033
= 31117 12083
spec 66 1 3390
spec 65 5 31119
refl 31116
law 31121
subst 31118 64 59 31120 31122
= 31114 29898
spec 65 17 31119
refl 31113
law 31126
subst 31124 1379 70 31125 31127
subst 31115 31116 77 31123 31128
* 5 128
+ 11257 59
= 31130 31131
spec 73 17 24997
spec 31132 5 31133
subst 31112 31113 77 31129 31134
* 14296 1
* 1 14296
= 31136 31137
spec 66 18 3390
spec 31138 1 31139
subst 31109 31110 77 31135 31140
gen 31141
gen 31142
gen 31143
mp 81 31107 31144
intro 31145
* 17 30023
+ 69 235
= 31147 31148
imp 72 31149
all 31150
* 5 16224
+ 59 12932
= 31152 31153
ind 72
* 17 13375
= 31156 1
= 69 1
+ 59 0
+ 69 0
= 31160 2059
refl 31159
law 31162
subst 31161 0 12932 31056 31163
= 1 31160
add0 59
law 31166
subst 31165 31159 59 31167 31163
subst 31158 31159 31153 31164 31168
= 31156 70
refl 31152
law 31171
subst 31170 16224 1 16229 31172
subst 31157 59 31153 31169 31173
mp 31154 31155 31174
* 127 30038
= 31176 1
* 17 9
* 127 30036
= 31179 1
+ 68 17
* 127 18
+ 31182 127
= 31183 1
+ 71 17
+ 436 163
+ 31186 127
= 31187 1
+ 70 17
+ 69 31189
+ 163 127
+ 436 31191
= 31192 2245
mulS 17 1
law 31194
subst 29744 235 31189 31195 29746
refl 31190
law 31197
subst 31193 31189 235 31196 31198
+ 31186 1
+ 436 12083
= 31200 31201
+ 12387 1
+ 1708 8
= 31203 31204
all 31205
spec 23 69 3390
spec 31206 70 31207
spec 31202 17 31208
subst 31188 31190 31148 31199 31209
= 31183 13848
refl 31181
law 31212
subst 31211 68 71 3390 31213
subst 31184 31185 31148 31210 31214
mulS 17 8
law 31216
subst 31180 31181 31148 31215 31217
= 31176 341
refl 31147
law 31220
subst 31219 30023 9 30041 31221
subst 31177 31178 31148 31218 31222
intro 31223
gen 31224
mp 31151 31175 31225
gen 31226
gen 31227
mp 75 31146 31228
intro 31229
= 236 28823
imp 65 31231
all 31232
= 31012 48
ind 65
= 12932 1
= 1 12336
spec 49 1 3390
refl 48
law 31239
subst 31237 48 0 31238 31240
subst 31236 0 48 31241 31016
mp 31234 31235 31242
= 29819 1
= 31073 1
+ 64 5
* 6 17
= 1 31247
spec 62 1 3390
spec 61 5 31249
refl 28823
law 31251
subst 31248 28823 31246 31250 31252
= 31073 42
refl 31071
law 31255
subst 31254 59 64 3390 31256
subst 31245 31246 28823 31253 31257
subst 31244 31071 28823 31258 31078
intro 31259
gen 31260
mp 31233 31243 31261
gen 31262
mp 67 31230 31263
intro 31264
* 6 208
+ 236 208
= 31266 31267
imp 61 31268
all 31269
+ 31012 0
= 28941 31271
ind 61
= 28945 1
+ 12932 0
= 1 31275
add0 31012
law 31277
refl 31271
law 31279
subst 31276 31271 31012 31278 31280
subst 10597 31012 31271 31281 31049
subst 31274 0 31271 31282 28949
mp 31272 31273 31283
* 183 6
= 31285 1
+ 12681 183
= 31287 1
+ 60 6
+ 69 5
+ 31290 183
= 31291 1
+ 60 5
s 31293
+ 31290 17
s 31295
= 31296 1
+ 31071 1
s 31298
+ 31073 5
s 31300
= 31301 1
+ 31071 208
+ 31073 6
= 31304 30254
refl 31303
law 31306
subst 31305 31071 236 31081 31307
= 1 31304
addS 31071 1
law 31310
subst 31309 31303 31299 31311 31307
subst 31302 31303 31267 31308 31312
= 31296 208
+ 31290 1
+ 2059 5
= 31315 31316
+ 532 1
+ 2245 5
= 31318 31319
all 31320
spec 29 59 3390
spec 31321 1 31322
spec 31317 5 31323
refl 31294
law 31325
subst 31314 31293 31298 31324 31326
subst 31297 31299 31267 31313 31327
addS 60 5
law 31329
subst 31292 31294 31267 31328 31330
= 31287 30258
subst 31332 58 60 3390 29069
subst 31288 31289 31267 31331 31333
mulS 6 1
law 31335
subst 31286 29067 31267 31334 31336
intro 31337
gen 31338
mp 31270 31284 31339
gen 31340
mp 63 31265 31341
intro 31342
* 51 208
= 31344 208
imp 56 31345
all 31346
* 51 0
= 31348 0
ind 56
mul0 51
law 31351
mp 31349 31350 31352
* 51 6
= 31354 1
+ 55 51
+ 248 51
= 31357 1
+ 55 0
s 31359
+ 248 0
s 31361
= 31362 1
subst 16239 55 1 3390 16241
= 31362 208
add0 55
law 31366
refl 31360
law 31368
subst 31365 31359 55 31367 31369
subst 31363 16208 208 31364 31370
addS 55 0
law 31372
subst 31358 31360 208 31371 31373
mulS 51 1
law 31375
subst 31355 31356 208 31374 31376
intro 31377
gen 31378
mp 31347 31353 31379
mp 57 31343 31380
intro 31381
= 24945 1
+ 31012 1
+ 12932 5
= 31385 1
= 31385 13
refl 31384
law 31388
subst 31387 31012 0 31016 31389
subst 31386 2 1 12333 31390
mulS 1 0
law 31392
subst 31383 31384 1 31391 31393
gen 31394
mp 54 31382 31395
intro 31396
* 0 208
= 31398 0
imp 49 31399
all 31400
* 0 0
= 31402 0
ind 49
mul0 0
law 31405
mp 31403 31404 31406
* 0 6
= 31408 1
+ 48 0
+ 12336 0
= 31411 1
add0 48
law 31413
subst 31412 48 0 3390 31414
mulS 0 1
law 31416
subst 31409 31410 0 31415 31417
intro 31418
gen 31419
mp 31401 31407 31420
mp 50 31397 31421
intro 31422
= 128 25
imp 31424 20764
= 143 8
imp 31426 12406
all 31427
spec 40 17 3390
spec 31428 5 31429
spec 31425 1 31430
= 150 1
= 13817 1
spec 14 5 16219
subst 31433 13 8 31434 3390
subst 31432 42 8 31435 13851
mp 36 31431 31436
intro 31437
gen 31438
gen 31439
gen 31440
mp 47 31423 31441
intro 31442
+ 17 208
= 31444 30023
imp 31445 37
imp 38 31446
all 31447
= 13375 16224
imp 31449 119
ind 38
subst 30980 16224 1 16229 3390
subst 2290 13375 1 31452 30270
intro 31453
mp 31450 31451 31454
= 30306 9
inj 25 8
law 31457
+ 127 6
= 31459 1
subst 31460 30023 9 30041 3390
= 1 31459
addS 17 1
law 31463
refl 31444
law 31465
subst 31462 31444 30306 31464 31466
subst 30309 31444 9 31461 31467
mp 31456 31458 31468
mp 36 3390 31469
intro 31470
intro 31471
gen 31472
mp 31448 31455 31473
gen 31474
gen 31475
mp 41 31443 31476
intro 31477
+ 127 18
= 31479 1
+ 14296 5
= 31481 1
+ 14264 1
+ 14387 1
= 31484 25585
spec 24853 17 24854
spec 31485 1 31486
= 31481 13
spec 13849 5 13850
refl 19
law 31490
subst 31488 18 14264 31489 31491
subst 31482 31483 31 31487 31492
= 1 31481
+ 14296 1
= 31495 25584
spec 20325 5 20326
spec 31496 1 31497
subst 31494 19 20 31498 31491
subst 31480 19 31 31493 31499
gen 31500
gen 31501
gen 31502
mp 35 31478 31503
intro 31504
+ 17 13
+ 150 17
= 1 31507
spec 20325 1 20326
spec 24852 5 31509
refl 26
law 31511
subst 31508 26 31506 31510 31512
= 31479 128
refl 20
law 31515
subst 31514 8 13 14286 31516
subst 31480 31506 26 31513 31517
subst 31482 20 26 31518 31498
gen 31519
gen 31520
gen 31521
mp 30 31505 31522
intro 31523
+ 18 208
+ 17 30023
= 31525 31526
imp 21 31527
all 31528
+ 8 0
+ 5 16224
= 31530 31531
ind 21
+ 18 0
= 31534 1
= 18 25
= 1 13375
refl 16224
law 31538
subst 31537 16224 1 16229 31539
refl 8
law 31541
subst 31536 1 16224 31540 31542
add0 8
law 31544
subst 31535 8 31531 31543 31545
mp 31532 31533 31546
+ 14296 6
= 31548 1
s 19
s 31481
= 31551 1
s 20
s 31479
= 31554 1
+ 17 9
+ 127 30036
= 31557 128
refl 31556
law 31559
subst 31558 9 30023 30044 31560
= 1 31557
addS 17 8
law 31563
subst 31562 31556 31553 31564 31560
subst 31555 31556 31526 31561 31565
= 31551 208
refl 31550
law 31568
subst 31567 19 20 3390 31569
subst 31552 31553 31526 31566 31570
addS 18 1
law 31572
subst 31549 31550 31526 31571 31573
intro 31574
gen 31575
mp 31529 31547 31576
gen 31577
gen 31578
mp 24 31524 31579
intro 31580
= 30023 27316
imp 14 31582
all 31583
= 16224 2
ind 14
= 1 14324
refl 2
law 31588
subst 31587 2 1 12333 31589
subst 30978 1 2 31590 16229
mp 31585 31586 31591
s 13
= 1 27319
spec 11 1 3390
spec 10 5 31595
subst 31594 27316 31593 31596 27364
= 30036 208
refl 9
law 31599
subst 31598 8 13 3390 31600
subst 30037 31593 27316 31597 31601
subst 30266 9 27316 31602 30041
intro 31603
gen 31604
mp 31584 31592 31605
gen 31606
mp 16 31581 31607
intro 31608
+ 6 208
s 30023
= 31610 31611
imp 10 31612
all 31613
+ 208 0
= 31615 16225
ind 10
+ 6 0
= 31618 1
subst 30210 1 16224 31540 30229
add0 208
law 31621
subst 31619 208 16225 31620 31622
mp 31616 31617 31623
+ 183 6
= 31625 1
s 7
s 27322
= 31628 1
s 9
s 30036
= 31631 208
refl 31630
law 31633
subst 31632 9 30023 30044 31634
= 31628 208
refl 31627
law 31637
subst 31636 7 9 3390 31638
subst 31629 31630 31611 31635 31639
addS 6 1
law 31641
subst 31626 31627 31611 31640 31642
intro 31643
gen 31644
mp 31614 31624 31645
gen 31646
mp 12 31609 31647
intro 31648
+ 0 208
= 31650 208
imp 3 31651
all 31652
+ 0 0
= 31654 0
ind 3
add0 0
law 31657
mp 31655 31656 31658
+ 0 6
= 31660 1
s 2
s 14324
= 31663 208
refl 31662
law 31665
subst 31664 2 1 3390 31666
addS 0 1
law 31668
subst 31661 31662 208 31667 31669
intro 31670
gen 31671
mp 31653 31659 31672
mp 4 31649 31673"
run_cmd PSumMeta.Checked.install ``target ``certificate `PSumReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ PSumKernel.Derives .pa [] target :=
  (PSumKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : PSumKernel.Env) : PSumKernel.Holds ρ target :=
  PSumKernel.accept_sound verified ρ
theorem paConsistent : ¬ PSumKernel.Derives .pa [] .bot := PSumKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((((n1 * n2) = 0) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = (n1 + n2)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → (n6 = (Nat.succ 0))))) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((n1 + n2) = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = (n1 + n2)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((((n1 + n2) = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n3 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n3) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((∀ n6 : Nat, (((n0 * n6) = n1) → False)) → False) → (((((∀ n6 : Nat, (((n0 * n6) = n2) → False)) → False) → ((((∀ n6 : Nat, (((n0 * n6) = n3) → False)) → False) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((((∀ n6 : Nat, (((n0 * n6) = n1) → False)) → False) → (((((∀ n6 : Nat, (((n0 * n6) = n2) → False)) → False) → ((((∀ n6 : Nat, (((n0 * n6) = n3) → False)) → False) → False) → False)) → False) → False)) → False) → ((((n1 + n2) = 0) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((n1 + n2) = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = (n1 + n2)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((((n1 + n2) = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n3 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n3) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = n0) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((n17 * n18) = n0) → False)) → False) → (((n17 = (Nat.succ 0)) → False) → (n17 = n0)))) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ n1) * n9))) + 0)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n1) * n11))) + 0)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n1) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n17) + n21) = n1) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n17) * n3))) → False)) → False) → (((∀ n21 : Nat, ((n2 = ((n21 * (Nat.succ ((Nat.succ n17) * n3))) + n18)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n17) * n5))) → False)) → False) → (((∀ n21 : Nat, ((n4 = ((n21 * (Nat.succ ((Nat.succ n17) * n5))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n17) * n7))) → False)) → False) → (((∀ n21 : Nat, ((n6 = ((n21 * (Nat.succ ((Nat.succ n17) * n7))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (((n0 * n21) = n18) → False)) → False) → (((((∀ n21 : Nat, (((n0 * n21) = n19) → False)) → False) → ((((∀ n21 : Nat, (((n0 * n21) = n20) → False)) → False) → False) → False)) → False) → False)) → False))))))))) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n17) + n27) = n1) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n18) + n27) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n9))) → False)) → False) → (((∀ n27 : Nat, ((n8 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n9))) + n18)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n19) + n27) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n11))) → False)) → False) → (((∀ n27 : Nat, ((n10 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n11))) + n19)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n20) + n27) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n13))) → False)) → False) → (((∀ n27 : Nat, ((n12 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n13))) + n20)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n21) + n27) = (Nat.succ ((Nat.succ n17) * n3))) → False)) → False) → (((∀ n27 : Nat, ((n2 = ((n27 * (Nat.succ ((Nat.succ n17) * n3))) + n21)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n17) * n5))) → False)) → False) → (((∀ n27 : Nat, ((n4 = ((n27 * (Nat.succ ((Nat.succ n17) * n5))) + n22)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n17) * n7))) → False)) → False) → (((∀ n27 : Nat, ((n6 = ((n27 * (Nat.succ ((Nat.succ n17) * n7))) + n23)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n17) * n9))) → False)) → False) → (((∀ n27 : Nat, ((n8 = ((n27 * (Nat.succ ((Nat.succ n17) * n9))) + n24)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n17) * n11))) → False)) → False) → (((∀ n27 : Nat, ((n10 = ((n27 * (Nat.succ ((Nat.succ n17) * n11))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n17) * n13))) → False)) → False) → (((∀ n27 : Nat, ((n12 = ((n27 * (Nat.succ ((Nat.succ n17) * n13))) + n26)) → False)) → False) → False)) → False) → ((((((n24 * n25) = 0) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((n27 * n28) = (n24 + n25)) → False)) → False) → (((∀ n28 : Nat, (((n27 * n28) = n26) → False)) → False) → (n27 = (Nat.succ 0))))) → False)) → False) → ((((n24 * (n20 * n23)) + ((n19 * (n23 * n26)) + (n22 * (n20 * n26)))) = ((n25 * (n20 * n23)) + ((n18 * (n23 * n26)) + (n21 * (n20 * n26))))) → False)) → False))))))))))))))))))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ 0) * n9))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ 0) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ 0) * n13))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (((n0 * n17) = n14) → False)) → False) → (((((∀ n17 : Nat, (((n0 * n17) = n15) → False)) → False) → ((((∀ n17 : Nat, (((n0 * n17) = n16) → False)) → False) → False) → False)) → False) → False)) → False))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) :=
  PSumKernel.export_negative verified PSumKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((((n1 * n2) = 0) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = (n1 + n2))) → ((∃ n7 : Nat, ((n6 * n7) = n3)) → (n6 = (Nat.succ 0)))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ ((((n1 + n2) = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = (n1 + n2)))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((((n1 + n2) = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n3 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n3))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n3 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((∃ n6 : Nat, ((n0 * n6) = n1)) ∧ ((∃ n6 : Nat, ((n0 * n6) = n2)) ∧ ((∃ n6 : Nat, ((n0 * n6) = n3)) → False)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (((∃ n6 : Nat, ((n0 * n6) = n1)) ∧ ((∃ n6 : Nat, ((n0 * n6) = n2)) ∧ ((∃ n6 : Nat, ((n0 * n6) = n3)) → False))) → ((((n1 + n2) = 0) → False) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ ((((n1 + n2) = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = (n1 + n2)))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((((n1 + n2) = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n3 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n3))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n3 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n4))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = n0)) ∧ (∀ n17 : Nat, ((∃ n18 : Nat, ((n17 * n18) = n0)) → (((n17 = (Nat.succ 0)) → False) → (n17 = n0))))) → (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ n1) * n9))) + 0)))) → (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n1) * n11))) + 0)))) → (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n1) * n13))) + (Nat.succ 0))))) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n17) + n21) = n1)) → (((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n17) * n3)))) ∧ (∃ n21 : Nat, (n2 = ((n21 * (Nat.succ ((Nat.succ n17) * n3))) + n18)))) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n17) * n5)))) ∧ (∃ n21 : Nat, (n4 = ((n21 * (Nat.succ ((Nat.succ n17) * n5))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n17) * n7)))) ∧ (∃ n21 : Nat, (n6 = ((n21 * (Nat.succ ((Nat.succ n17) * n7))) + n20)))) → ((∃ n21 : Nat, ((n0 * n21) = n18)) ∧ ((∃ n21 : Nat, ((n0 * n21) = n19)) ∧ ((∃ n21 : Nat, ((n0 * n21) = n20)) → False))))))))))) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n17) + n27) = n1)) → (((∃ n27 : Nat, (((Nat.succ n18) + n27) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n9)))) ∧ (∃ n27 : Nat, (n8 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n9))) + n18)))) → (((∃ n27 : Nat, (((Nat.succ n19) + n27) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n11)))) ∧ (∃ n27 : Nat, (n10 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n11))) + n19)))) → (((∃ n27 : Nat, (((Nat.succ n20) + n27) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n13)))) ∧ (∃ n27 : Nat, (n12 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n13))) + n20)))) → (((∃ n27 : Nat, (((Nat.succ n21) + n27) = (Nat.succ ((Nat.succ n17) * n3)))) ∧ (∃ n27 : Nat, (n2 = ((n27 * (Nat.succ ((Nat.succ n17) * n3))) + n21)))) → (((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n17) * n5)))) ∧ (∃ n27 : Nat, (n4 = ((n27 * (Nat.succ ((Nat.succ n17) * n5))) + n22)))) → (((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n17) * n7)))) ∧ (∃ n27 : Nat, (n6 = ((n27 * (Nat.succ ((Nat.succ n17) * n7))) + n23)))) → (((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n17) * n9)))) ∧ (∃ n27 : Nat, (n8 = ((n27 * (Nat.succ ((Nat.succ n17) * n9))) + n24)))) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n17) * n11)))) ∧ (∃ n27 : Nat, (n10 = ((n27 * (Nat.succ ((Nat.succ n17) * n11))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n17) * n13)))) ∧ (∃ n27 : Nat, (n12 = ((n27 * (Nat.succ ((Nat.succ n17) * n13))) + n26)))) → ((((n24 * n25) = 0) ∧ (∀ n27 : Nat, ((∃ n28 : Nat, ((n27 * n28) = (n24 + n25))) → ((∃ n28 : Nat, ((n27 * n28) = n26)) → (n27 = (Nat.succ 0)))))) ∧ (((n24 * (n20 * n23)) + ((n19 * (n23 * n26)) + (n22 * (n20 * n26)))) = ((n25 * (n20 * n23)) + ((n18 * (n23 * n26)) + (n21 * (n20 * n26)))))))))))))))))))))))))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ 0) * n9))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ 0) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ 0) * n13))) + n16)))) → ((∃ n17 : Nat, ((n0 * n17) = n14)) ∧ ((∃ n17 : Nat, ((n0 * n17) = n15)) ∧ ((∃ n17 : Nat, ((n0 * n17) = n16)) → False))))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))))))))))))))))) :=
  PSumKernel.export_correct verified PSumKernel.emptyEnv em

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
end PSumReplay
