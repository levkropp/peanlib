-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact CloudOrderReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace CloudOrderKernel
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

end CloudOrderKernel



namespace CloudOrderKernel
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

end CloudOrderKernel



namespace CloudOrderKernel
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

end CloudOrderKernel



namespace CloudOrderKernel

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

end CloudOrderKernel



namespace CloudOrderKernel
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

end CloudOrderKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace CloudOrderKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``CloudOrderKernel.Term.var
  | "z" => some ``CloudOrderKernel.Term.zero
  | "s" => some ``CloudOrderKernel.Term.succ
  | "+" => some ``CloudOrderKernel.Term.add
  | "*" => some ``CloudOrderKernel.Term.mul
  | "bot" => some ``CloudOrderKernel.Form.bot
  | "=" => some ``CloudOrderKernel.Form.eq
  | "in" => some ``CloudOrderKernel.Form.mem
  | "imp" => some ``CloudOrderKernel.Form.imp
  | "all" => some ``CloudOrderKernel.Form.allN
  | "allS" => some ``CloudOrderKernel.Form.allS
  | "refl" => some ``CloudOrderKernel.Law.refl
  | "inj" => some ``CloudOrderKernel.Law.injective
  | "nz" => some ``CloudOrderKernel.Law.nonzero
  | "add0" => some ``CloudOrderKernel.Law.addZero
  | "addS" => some ``CloudOrderKernel.Law.addSucc
  | "mul0" => some ``CloudOrderKernel.Law.mulZero
  | "mulS" => some ``CloudOrderKernel.Law.mulSucc
  | "?" => some ``CloudOrderKernel.Proof.hole
  | "hyp" => some ``CloudOrderKernel.Proof.hyp
  | "law" => some ``CloudOrderKernel.Proof.law
  | "intro" => some ``CloudOrderKernel.Proof.intro
  | "mp" => some ``CloudOrderKernel.Proof.app
  | "dne" => some ``CloudOrderKernel.Proof.dne
  | "gen" => some ``CloudOrderKernel.Proof.genN
  | "genS" => some ``CloudOrderKernel.Proof.genS
  | "spec" => some ``CloudOrderKernel.Proof.specN
  | "specS" => some ``CloudOrderKernel.Proof.specS
  | "subst" => some ``CloudOrderKernel.Proof.subst
  | "ind" => some ``CloudOrderKernel.Proof.ind
  | "comp" => some ``CloudOrderKernel.Proof.comp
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

end CloudOrderKernel.Export



namespace CloudOrderMeta.Direct
open CloudOrderKernel Lean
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
  | term (t : CloudOrderKernel.Term)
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

def termM : CloudOrderKernel.Term → M Expr
  | .var n => do aM ``CloudOrderKernel.Term.var #[← natM n]
  | .zero => cM ``CloudOrderKernel.Term.zero
  | .succ x => do aM ``CloudOrderKernel.Term.succ #[← termM x]
  | .add x y => do aM ``CloudOrderKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``CloudOrderKernel.Term.mul #[← termM x,← termM y]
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

end CloudOrderMeta.Direct

open CloudOrderKernel Lean
namespace CloudOrderMeta.Checked
open CloudOrderMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (CloudOrderKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : CloudOrderKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : CloudOrderKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end CloudOrderMeta.Checked

namespace CloudOrderMeta.Checked
open CloudOrderKernel Lean Direct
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
end CloudOrderMeta.Checked



namespace CloudOrderReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : CloudOrderKernel.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
= 3 10
imp 11 6
all 12
imp 13 6
v n3
= 3 15
imp 16 6
all 17
imp 18 6
v n2
= 3 20
imp 21 6
all 22
imp 23 6
v n1
= 3 25
imp 26 6
all 27
imp 28 6
v n15
* 30 10
v n12
* 32 4
+ 31 33
+ 34 2
v n14
* 36 10
v n13
* 38 4
+ 37 39
= 35 40
imp 41 6
all 42
imp 43 6
v n8
* 20 10
* 45 46
v n9
* 48 10
* 38 20
+ 49 50
* 51 25
+ 47 52
v n7
* 54 46
v n10
* 56 10
* 36 20
+ 57 58
* 59 25
+ 55 60
= 53 61
v n6
* 20 15
* 63 64
* 48 15
v n11
* 67 20
+ 66 68
* 69 2
+ 65 70
* 4 64
* 56 15
* 32 20
+ 73 74
* 75 2
+ 72 76
= 71 77
* 48 25
* 63 20
+ 79 80
+ 81 2
* 45 25
* 54 20
+ 83 84
= 82 85
imp 86 6
all 87
imp 88 6
imp 78 89
imp 62 90
imp 44 91
imp 29 92
imp 24 93
imp 19 94
imp 14 95
imp 9 96
all 97
all 98
all 99
all 100
all 101
all 102
all 103
all 104
all 105
all 106
all 107
all 108
all 109
all 110
all 111
* 48 20
* 63 15
+ 113 114
+ 115 2
* 45 20
* 54 15
+ 117 118
= 116 119
imp 120 6
all 121
imp 122 6
* 54 25
* 10 20
+ 124 125
+ 126 2
* 63 25
* 4 20
+ 128 129
= 127 130
imp 131 6
all 132
imp 133 6
* 10 15
+ 79 135
+ 136 2
* 4 15
+ 83 138
= 137 139
imp 140 6
all 141
imp 142 6
imp 134 143
imp 123 144
imp 29 145
imp 24 146
imp 19 147
all 148
all 149
all 150
all 151
all 152
all 153
all 154
all 155
all 156
+ 25 0
+ 0 2
= 158 159
= 25 2
imp 160 161
all 162
all 163
imp 164 6
imp 157 165
imp 166 6
imp 167 6
imp 112 168
imp 169 6"
noncomputable def certificate : CloudOrderKernel.Proof :=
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 5 1
= 25 5
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 1
= 105 17
imp 106 86
all 107
imp 108 86
= 105 5
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 1
= 120 104
imp 121 86
all 122
imp 123 86
+ 119 17
+ 125 1
+ 104 5
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 17
+ 138 1
* 104 5
= 139 140
imp 141 86
all 142
imp 143 86
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
+ 127 1
= 151 18
imp 152 86
all 153
imp 154 86
imp 155 109
all 156
all 157
all 158
s 17
+ 160 1
= 161 6
imp 162 86
all 163
imp 164 86
imp 100 165
all 166
all 167
= 7 5
imp 169 86
all 170
imp 171 86
imp 172 86
all 173
= 1 0
imp 175 86
s 1
= 5 177
imp 178 86
all 179
imp 180 86
imp 176 181
all 182
imp 100 86
= 8 17
imp 185 86
all 186
imp 187 86
imp 184 188
all 189
all 190
imp 96 86
= 161 5
imp 193 86
all 194
imp 195 86
imp 192 196
imp 100 197
all 198
all 199
= 7 17
imp 201 86
all 202
imp 203 86
imp 184 204
all 205
all 206
imp 196 86
imp 208 188
all 209
all 210
s 119
+ 212 1
= 213 104
imp 214 86
all 215
imp 216 86
+ 51 1
= 218 17
imp 219 86
all 220
imp 221 86
s 138
+ 223 1
= 224 140
imp 225 86
all 226
imp 227 86
imp 100 228
imp 222 229
imp 217 230
all 231
all 232
all 233
all 234
= 218 5
imp 236 86
all 237
imp 238 86
v n5
* 240 5
+ 241 66
+ 242 1
* 119 5
+ 244 140
= 243 245
imp 246 86
all 247
imp 248 86
+ 240 17
+ 250 1
+ 119 104
= 251 252
imp 253 86
all 254
imp 255 86
imp 249 256
imp 239 257
all 258
all 259
all 260
all 261
all 262
= 218 66
imp 264 86
all 265
imp 266 86
imp 239 267
imp 222 268
all 269
all 270
= 105 18
v n6
+ 273 104
+ 274 1
+ 240 119
= 275 276
imp 277 86
all 278
imp 279 86
+ 273 5
+ 281 1
= 282 250
imp 283 86
all 284
imp 285 86
imp 280 286
imp 272 287
all 288
all 289
all 290
all 291
all 292
all 293
= 250 252
+ 240 1
+ 119 5
= 296 297
imp 272 298
imp 295 299
all 300
all 301
all 302
all 303
all 304
all 305
+ 5 17
+ 1 104
= 307 308
imp 272 309
all 310
all 311
all 312
all 313
+ 104 17
= 297 315
* 119 1
+ 317 56
* 104 1
+ 319 67
= 318 320
imp 316 321
all 322
all 323
all 324
all 325
all 326
+ 119 240
+ 328 1
+ 104 273
= 329 330
imp 331 86
all 332
imp 333 86
+ 17 240
+ 335 1
+ 5 273
= 336 337
imp 338 86
all 339
imp 340 86
imp 334 341
imp 272 342
all 343
all 344
all 345
all 346
all 347
all 348
imp 256 249
all 350
all 351
all 352
all 353
all 354
v n9
* 356 17
* 273 104
+ 357 358
+ 359 1
v n8
* 361 17
v n7
* 363 104
+ 362 364
= 360 365
imp 366 86
all 367
imp 368 86
* 356 5
* 240 104
+ 370 371
* 372 17
* 273 5
+ 374 138
* 375 104
+ 373 376
+ 377 1
* 361 5
* 119 104
+ 379 380
* 381 17
* 363 5
* 240 17
+ 383 384
* 385 104
+ 382 386
= 378 387
imp 388 86
all 389
imp 390 86
imp 369 391
all 392
all 393
all 394
all 395
all 396
all 397
all 398
all 399
all 400
= 218 240
imp 402 86
all 403
imp 404 86
= 218 119
imp 406 86
all 407
imp 408 86
= 218 104
imp 410 86
all 411
imp 412 86
v n15
* 414 119
v n12
* 416 240
+ 415 417
+ 418 1
v n14
* 420 119
v n13
* 422 240
+ 421 423
= 419 424
imp 425 86
all 426
imp 427 86
* 361 138
* 422 17
* 356 119
+ 430 431
* 432 5
+ 429 433
* 363 138
* 420 17
v n10
* 437 119
+ 436 438
* 439 5
+ 435 440
= 434 441
* 104 17
* 273 443
v n11
* 445 17
* 356 104
+ 446 447
* 448 1
+ 444 449
* 240 443
* 416 17
* 437 104
+ 452 453
* 454 1
+ 451 455
= 450 456
* 273 17
+ 370 458
+ 459 1
* 363 17
+ 379 461
= 460 462
imp 463 86
all 464
imp 465 86
imp 457 466
imp 442 467
imp 428 468
imp 239 469
imp 222 470
imp 413 471
imp 409 472
imp 405 473
all 474
all 475
all 476
all 477
all 478
all 479
all 480
all 481
all 482
all 483
all 484
all 485
all 486
all 487
all 488
* 5 17
* 119 490
+ 384 383
* 492 1
+ 491 493
* 104 490
+ 458 379
* 496 1
+ 495 497
= 494 498
* 119 66
* 385 1
+ 500 501
* 104 66
+ 379 458
* 504 1
+ 503 505
= 502 506
imp 499 507
all 508
all 509
all 510
all 511
all 512
all 513
all 514
all 515
all 516
* 17 119
* 361 518
+ 431 430
* 520 5
+ 519 521
* 363 518
+ 438 436
* 524 5
+ 523 525
= 522 526
* 17 104
* 273 528
+ 447 446
* 530 1
+ 529 531
* 240 528
+ 453 452
* 534 1
+ 533 535
= 532 536
imp 537 466
imp 527 538
imp 428 539
imp 239 540
imp 222 541
imp 413 542
imp 409 543
imp 405 544
all 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552
all 553
all 554
all 555
all 556
all 557
all 558
all 559
+ 383 138
+ 561 1
+ 374 384
= 562 563
imp 564 86
all 565
imp 566 86
+ 370 380
+ 568 1
+ 379 371
= 569 570
imp 571 86
all 572
imp 573 86
imp 567 574
imp 369 575
imp 239 576
imp 222 577
imp 413 578
all 579
all 580
all 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 5 0
= 589 2
imp 590 96
all 591
all 592
imp 593 86
imp 588 594
imp 595 86
hyp
= 218 273
imp 598 86
all 599
imp 600 86
v n16
* 602 240
* 422 273
+ 603 604
+ 605 1
* 414 240
* 420 273
+ 607 608
= 606 609
imp 610 86
all 611
imp 612 86
* 104 240
* 356 614
* 437 240
* 420 104
+ 616 617
* 618 17
+ 615 619
* 361 614
* 445 240
* 414 104
+ 622 623
* 624 17
+ 621 625
= 620 626
* 104 119
* 363 628
* 416 104
+ 438 630
* 631 1
+ 629 632
* 273 628
* 445 119
* 422 104
+ 635 636
* 637 1
+ 634 638
= 633 639
* 437 5
+ 641 364
+ 642 1
* 361 104
+ 370 644
= 643 645
imp 646 86
all 647
imp 648 86
imp 640 649
imp 627 650
imp 613 651
imp 239 652
imp 413 653
imp 409 654
imp 405 655
imp 601 656
= 218 363
imp 658 86
all 659
imp 660 86
v n17
* 662 273
* 420 363
+ 663 664
+ 665 1
* 602 273
* 414 363
+ 667 668
= 666 669
imp 670 86
all 671
imp 672 86
* 119 273
* 437 674
* 445 273
+ 676 415
* 677 5
+ 675 678
* 356 674
* 416 273
* 602 119
+ 681 682
* 683 5
+ 680 684
= 679 685
* 119 240
* 361 687
* 422 119
+ 622 689
* 690 1
+ 688 691
* 363 687
+ 417 421
* 694 1
+ 693 695
= 692 696
* 445 5
+ 698 362
+ 699 1
+ 641 357
= 700 701
imp 702 86
all 703
imp 704 86
imp 697 705
imp 686 706
imp 673 707
imp 239 708
imp 222 709
imp 405 710
imp 601 711
imp 661 712
all 713
= 218 361
imp 715 86
all 716
imp 717 86
v n18
* 719 363
* 414 361
+ 720 721
+ 722 1
* 662 363
* 602 361
+ 724 725
= 723 726
imp 727 86
all 728
imp 729 86
* 17 363
* 445 731
* 416 363
* 602 17
+ 733 734
* 735 5
+ 732 736
* 437 731
* 422 363
* 662 17
+ 739 740
* 741 5
+ 738 742
= 737 743
* 17 273
* 356 745
+ 681 436
* 747 1
+ 746 748
* 361 745
* 414 17
+ 604 751
* 752 1
+ 750 753
= 749 754
* 416 5
+ 756 357
+ 757 1
* 437 17
+ 698 759
= 758 760
imp 761 86
all 762
imp 763 86
imp 755 764
imp 744 765
imp 730 766
imp 239 767
imp 222 768
imp 413 769
imp 661 770
imp 718 771
all 772
all 773
= 218 356
imp 775 86
all 776
imp 777 86
v n19
* 779 119
* 602 356
+ 780 781
+ 782 1
* 719 119
* 662 356
+ 784 785
= 783 786
imp 787 86
all 788
imp 789 86
* 17 361
* 416 791
* 422 361
+ 793 740
* 794 5
+ 792 795
* 445 791
* 420 361
* 719 17
+ 798 799
* 800 5
+ 797 801
= 796 802
* 437 528
+ 636 751
* 805 1
+ 804 806
* 356 528
+ 617 734
* 809 1
+ 808 810
= 807 811
* 422 5
+ 813 759
+ 814 1
+ 756 446
= 815 816
imp 817 86
all 818
imp 819 86
imp 812 820
imp 803 821
imp 790 822
imp 239 823
imp 222 824
imp 413 825
imp 409 826
imp 778 827
all 828
all 829
all 830
v n20
* 832 119
* 662 240
+ 833 834
+ 835 1
* 719 240
+ 780 837
= 836 838
imp 839 86
all 840
imp 841 86
* 422 518
+ 421 799
* 844 5
+ 843 845
* 416 518
* 779 17
+ 415 848
* 849 5
+ 847 850
= 846 851
* 445 528
+ 853 810
+ 623 740
* 855 1
+ 804 856
= 854 857
* 420 5
+ 859 446
+ 860 1
+ 813 452
= 861 862
imp 863 86
all 864
imp 865 86
imp 858 866
imp 852 867
imp 842 868
imp 239 869
imp 222 870
imp 413 871
imp 409 872
imp 405 873
all 874
all 875
all 876
all 877
v n21
* 879 119
+ 880 837
+ 881 1
* 779 240
+ 833 883
= 882 884
imp 885 86
all 886
imp 887 86
* 420 518
+ 889 850
* 832 17
+ 682 891
* 892 5
+ 843 893
= 890 894
* 416 528
+ 896 856
* 602 104
+ 898 799
* 899 1
+ 533 900
= 897 901
* 414 5
+ 903 458
+ 904 1
+ 859 430
= 905 906
imp 907 86
all 908
imp 909 86
imp 902 910
imp 895 911
imp 888 912
imp 239 913
imp 222 914
imp 413 915
imp 409 916
imp 405 917
all 918
all 919
all 920
all 921
all 922
v n22
* 924 119
+ 925 883
+ 926 1
* 832 240
+ 880 928
= 927 929
imp 930 86
all 931
imp 932 86
* 414 518
+ 934 893
* 662 119
* 879 17
+ 936 937
* 938 5
+ 889 939
= 935 940
+ 529 900
* 662 104
+ 943 848
* 944 1
+ 533 945
= 942 946
* 602 5
+ 948 458
+ 949 1
+ 903 461
= 950 951
imp 952 86
all 953
imp 954 86
imp 947 955
imp 941 956
imp 933 957
imp 239 958
imp 222 959
imp 413 960
imp 409 961
imp 405 962
all 963
all 964
all 965
all 966
all 967
all 968
v n23
* 970 119
+ 971 928
+ 972 1
* 879 240
+ 925 974
= 973 975
imp 976 86
all 977
imp 978 86
* 602 518
+ 980 939
* 924 17
+ 784 982
* 983 5
+ 523 984
= 981 985
+ 529 945
* 719 104
+ 988 891
* 989 1
+ 533 990
= 987 991
* 662 5
+ 993 458
+ 994 1
= 995 462
imp 996 86
all 997
imp 998 86
imp 992 999
imp 986 1000
imp 979 1001
imp 239 1002
imp 222 1003
imp 413 1004
imp 409 1005
imp 405 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
v n24
* 1015 119
+ 1016 974
+ 1017 1
* 924 240
+ 971 1019
= 1018 1020
imp 1021 86
all 1022
imp 1023 86
+ 519 984
* 970 17
+ 780 1026
* 1027 5
+ 523 1028
= 1025 1029
+ 529 990
* 779 104
+ 1032 937
* 1033 1
+ 533 1034
= 1031 1035
imp 1036 466
imp 1030 1037
imp 1024 1038
imp 239 1039
imp 222 1040
imp 413 1041
imp 409 1042
imp 405 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049
all 1050
all 1051
v n25
* 1053 119
+ 1054 1019
+ 1055 1
* 970 240
+ 1016 1057
= 1056 1058
imp 1059 86
all 1060
imp 1061 86
+ 431 1026
* 1063 5
+ 519 1064
* 1015 17
+ 833 1066
* 1067 5
+ 523 1068
= 1065 1069
+ 447 937
* 1071 1
+ 529 1072
* 832 104
+ 1074 982
* 1075 1
+ 533 1076
= 1073 1077
imp 1078 466
imp 1070 1079
imp 1062 1080
imp 239 1081
imp 222 1082
imp 413 1083
imp 409 1084
imp 405 1085
all 1086
all 1087
all 1088
all 1089
all 1090
all 1091
all 1092
all 1093
all 1094
v n26
* 1096 119
+ 1097 1057
+ 1098 1
* 1015 240
+ 1054 1100
= 1099 1101
imp 1102 86
all 1103
imp 1104 86
+ 431 1066
* 1106 5
+ 519 1107
* 1053 17
+ 438 1109
* 1110 5
+ 523 1111
= 1108 1112
+ 447 982
* 1114 1
+ 529 1115
+ 453 1026
* 1117 1
+ 533 1118
= 1116 1119
imp 1120 466
imp 1113 1121
imp 1105 1122
imp 239 1123
imp 222 1124
imp 413 1125
imp 409 1126
imp 405 1127
all 1128
all 1129
all 1130
all 1131
all 1132
all 1133
all 1134
all 1135
all 1136
all 1137
v n27
* 1139 119
+ 1140 417
+ 1141 1
* 1053 240
+ 1097 1143
= 1142 1144
imp 1145 86
all 1146
imp 1147 86
+ 431 1109
* 1149 5
+ 519 1150
* 1096 17
+ 438 1152
* 1153 5
+ 523 1154
= 1151 1155
+ 453 1066
* 1157 1
+ 533 1158
= 532 1159
imp 1160 466
imp 1156 1161
imp 1148 1162
imp 239 1163
imp 222 1164
imp 413 1165
imp 409 1166
imp 405 1167
all 1168
all 1169
all 1170
all 1171
all 1172
all 1173
all 1174
all 1175
all 1176
all 1177
all 1178
v n28
* 1180 119
+ 1181 417
+ 1182 1
+ 1140 423
= 1183 1184
imp 1185 86
all 1186
imp 1187 86
+ 431 1152
* 1189 5
+ 519 1190
* 1139 17
+ 438 1192
* 1193 5
+ 523 1194
= 1191 1195
imp 1196 538
imp 1188 1197
imp 239 1198
imp 222 1199
imp 413 1200
imp 409 1201
imp 405 1202
all 1203
all 1204
all 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
all 1212
all 1213
all 1214
v n29
* 1216 119
+ 1217 417
+ 1218 1
= 1219 424
imp 1220 86
all 1221
imp 1222 86
* 1180 17
+ 438 1224
* 1225 5
+ 523 1226
= 522 1227
imp 1228 538
imp 1223 1229
imp 239 1230
imp 222 1231
imp 413 1232
imp 409 1233
imp 405 1234
all 1235
all 1236
all 1237
all 1238
all 1239
all 1240
all 1241
all 1242
all 1243
all 1244
all 1245
all 1246
all 1247
spec 559 420 597
spec 1248 422 1249
spec 1215 416 1250
spec 1179 445 1251
spec 1138 437 1252
spec 1095 356 1253
spec 1052 361 1254
spec 1014 363 1255
spec 969 273 1256
spec 923 240 1257
spec 878 119 1258
spec 831 104 1259
spec 774 17 1260
spec 714 5 1261
spec 657 1 1262
mp 405 1263 597
mp 409 1264 597
mp 413 1265 597
mp 222 1266 597
mp 239 1267 597
mp 428 1268 597
mp 527 1269 597
mp 537 1270 597
intro 1271
intro 1272
intro 1273
intro 1274
intro 1275
intro 1276
intro 1277
intro 1278
gen 1279
gen 1280
gen 1281
gen 1282
gen 1283
gen 1284
gen 1285
gen 1286
gen 1287
gen 1288
gen 1289
gen 1290
gen 1291
gen 1292
gen 1293
mp 560 597 1294
* 363 119
+ 453 1296
+ 1297 1
* 361 119
+ 447 1299
= 1298 1300
imp 1301 86
all 1302
imp 1303 86
+ 570 1
+ 383 358
= 1305 1306
imp 1307 86
all 1308
imp 1309 86
* 240 119
+ 641 1311
+ 1312 1
* 273 119
+ 370 1314
= 1313 1315
imp 1316 86
all 1317
imp 1318 86
imp 1310 1319
imp 1304 1320
imp 239 1321
imp 413 1322
imp 409 1323
* 361 240
+ 446 1325
+ 1326 1
* 356 240
+ 759 1328
= 1327 1329
imp 1330 86
all 1331
imp 1332 86
* 273 240
+ 698 1334
+ 1335 1
* 363 240
+ 641 1337
= 1336 1338
imp 1339 86
all 1340
imp 1341 86
imp 466 1342
imp 1333 1343
imp 239 1344
imp 222 1345
imp 405 1346
all 1347
+ 452 447
+ 1349 1
+ 446 453
= 1350 1351
imp 1352 86
all 1353
imp 1354 86
+ 641 461
+ 1356 1
+ 370 362
= 1357 1358
imp 1359 86
all 1360
imp 1361 86
+ 756 364
+ 1363 1
+ 698 644
= 1364 1365
imp 1366 86
all 1367
imp 1368 86
imp 1362 1369
imp 1355 1370
imp 239 1371
imp 222 1372
imp 413 1373
all 1374
all 1375
+ 430 453
+ 1377 1
* 445 104
+ 452 1379
= 1378 1380
imp 1381 86
all 1382
imp 1383 86
+ 698 138
+ 1385 1
= 1386 701
imp 1387 86
all 1388
imp 1389 86
+ 813 380
+ 1391 1
+ 756 447
= 1392 1393
imp 1394 86
all 1395
imp 1396 86
imp 1390 1397
imp 1384 1398
imp 239 1399
imp 222 1400
imp 413 1401
all 1402
all 1403
all 1404
+ 436 1379
+ 1406 1
+ 430 630
= 1407 1408
imp 1409 86
all 1410
imp 1411 86
+ 756 138
+ 1413 1
+ 698 384
= 1414 1415
imp 1416 86
all 1417
imp 1418 86
+ 859 380
+ 1420 1
+ 813 371
= 1421 1422
imp 1423 86
all 1424
imp 1425 86
imp 1419 1426
imp 1412 1427
imp 239 1428
imp 222 1429
imp 413 1430
all 1431
all 1432
all 1433
all 1434
+ 751 358
+ 1436 1
+ 436 636
= 1437 1438
imp 1439 86
all 1440
imp 1441 86
+ 813 138
+ 1443 1
= 1444 563
imp 1445 86
all 1446
imp 1447 86
+ 903 380
+ 1449 1
+ 859 371
= 1450 1451
imp 1452 86
all 1453
imp 1454 86
imp 1448 1455
imp 1442 1456
imp 239 1457
imp 222 1458
imp 413 1459
all 1460
all 1461
all 1462
all 1463
all 1464
+ 734 358
+ 1466 1
+ 751 364
= 1467 1468
imp 1469 86
all 1470
imp 1471 86
+ 948 380
+ 1473 1
+ 903 371
= 1474 1475
imp 1476 86
all 1477
imp 1478 86
imp 567 1479
imp 1472 1480
imp 239 1481
imp 222 1482
imp 413 1483
all 1484
all 1485
all 1486
all 1487
all 1488
all 1489
+ 740 358
+ 1491 1
= 1492 365
imp 1493 86
all 1494
imp 1495 86
+ 993 380
+ 1497 1
= 1498 570
imp 1499 86
all 1500
imp 1501 86
imp 567 1502
imp 1496 1503
imp 239 1504
imp 222 1505
imp 413 1506
all 1507
all 1508
all 1509
all 1510
all 1511
all 1512
all 1513
spec 587 361 597
spec 1514 363 1515
spec 1490 273 1516
spec 1465 240 1517
spec 1435 119 1518
spec 1405 104 1519
spec 1376 17 1520
spec 1348 5 1521
spec 1324 1 1522
mp 413 1523 597
mp 222 1524 597
mp 239 1525 597
mp 369 1526 597
mp 567 1527 597
intro 1528
intro 1529
intro 1530
intro 1531
intro 1532
gen 1533
gen 1534
gen 1535
gen 1536
gen 1537
gen 1538
gen 1539
gen 1540
gen 1541
mp 588 597 1542
+ 17 0
= 1544 2
= 17 1
imp 1545 1546
spec 592 5 597
spec 1547 1 1548
mp 590 1549 597
intro 1550
gen 1551
gen 1552
mp 593 1543 1553
intro 1554
mp 596 1295 1555
intro 1556
intro 1557
= 1544 1
spec 3 1 597
subst 1559 2 1 1560 597
= 1 1544
add0 5
law 1563
refl 589
law 1565
subst 1562 589 5 1564 1566
subst 1546 589 1 1561 1567
intro 1568
gen 1569
gen 1570
mp 593 1558 1571
intro 1572
* 370 17
* 380 17
+ 1574 1575
+ 1576 1
* 379 17
* 371 17
+ 1578 1579
= 1577 1580
imp 1581 86
all 1582
imp 1583 86
* 759 5
* 1311 5
+ 1585 1586
+ 1587 1
* 357 5
* 1314 5
+ 1589 1590
= 1588 1591
imp 1592 86
all 1593
imp 1594 86
+ 759 1311
+ 1596 1
+ 357 1314
= 1597 1598
imp 1599 86
all 1600
imp 1601 86
imp 1595 1602
imp 239 1603
* 1379 5
+ 1605 66
+ 1606 1
* 453 5
* 1337 5
+ 1608 1609
= 1607 1610
imp 1611 86
all 1612
imp 1613 86
+ 1379 17
+ 1615 1
+ 453 1337
= 1616 1617
imp 1618 86
all 1619
imp 1620 86
imp 1614 1621
imp 239 1622
all 1623
* 416 119
* 1625 5
+ 1626 66
+ 1627 1
* 635 5
+ 1629 140
= 1628 1630
imp 1631 86
all 1632
imp 1633 86
+ 1625 17
+ 1635 1
+ 635 104
= 1636 1637
imp 1638 86
all 1639
imp 1640 86
imp 1634 1641
imp 239 1642
all 1643
all 1644
* 423 5
+ 1646 66
+ 1647 1
= 1648 245
imp 1649 86
all 1650
imp 1651 86
+ 423 17
+ 1653 1
= 1654 252
imp 1655 86
all 1656
imp 1657 86
imp 1652 1658
imp 239 1659
all 1660
all 1661
all 1662
* 363 1
* 361 1
spec 262 1665 597
spec 1663 1664 1666
spec 1645 138 1667
spec 1624 443 1668
spec 1604 5 1669
mp 222 1670 597
* 568 17
+ 1672 1
= 1673 1580
imp 1674 86
all 1675
imp 1676 86
= 1577 1672
imp 1678 86
all 1679
imp 1680 86
* 759 104
* 1311 104
+ 1682 1683
+ 1684 1
* 1596 104
= 1685 1686
imp 1687 86
all 1688
imp 1689 86
+ 1686 1
= 1691 5
imp 1692 86
all 1693
imp 1694 86
= 1685 5
imp 1696 86
all 1697
imp 1698 86
imp 1695 1699
imp 1690 1700
* 1664 5
* 138 5
+ 1702 1703
* 1379 119
* 1334 119
+ 1705 1706
+ 1707 1
= 1708 17
imp 1709 86
all 1710
imp 1711 86
= 1708 5
imp 1713 86
all 1714
imp 1715 86
imp 100 1716
imp 1712 1717
all 1718
+ 1665 443
* 1720 5
* 1665 5
* 443 5
+ 1722 1723
spec 117 1724 597
spec 1719 1721 1725
spec 1701 1704 1726
= 1724 1721
= 1576 1
imp 1729 1699
spec 102 1724 597
spec 1730 1721 1731
* 5 361
* 1 1733
* 5 528
+ 1734 1735
= 1 1672
= 1672 1
* 1 361
+ 1739 528
* 1740 5
* 5 356
+ 1742 628
* 1743 17
= 1744 1
* 1739 5
* 528 5
+ 1746 1747
* 1742 17
* 628 17
+ 1749 1750
= 1751 1
+ 1734 1747
* 17 356
* 5 1754
+ 1755 1750
+ 1755 1
= 1756 1757
= 1750 1
* 5 104
* 17 1760
* 104 518
= 1762 1
* 490 104
* 528 1
* 17 319
= 1765 1766
* 140 1
* 104 56
= 1768 1769
all 1770
spec 83 5 597
spec 1771 17 1772
spec 1767 104 1773
* 66 104
* 443 119
* 1 119
= 1776 1777
* 1 104
= 319 1779
spec 63 17 597
spec 1780 5 1781
refl 1775
law 1783
subst 1778 66 490 1782 1784
= 1 1776
* 443 1
* 104 67
= 1787 1788
* 244 1
* 119 56
= 1790 1791
all 1792
spec 83 17 597
spec 1793 5 1794
spec 1789 104 1795
subst 1786 1775 1761 1796 1784
subst 1763 1775 1764 1785 1797
subst 1763 1764 1735 1774 1798
* 17 140
* 104 138
= 1801 319
= 317 1777
spec 63 104 597
spec 1803 5 1804
refl 1800
law 1806
subst 1802 140 1760 1805 1807
* 628 1
* 104 317
= 1809 1810
spec 1793 104 1794
spec 1811 5 1812
subst 1759 1800 1761 1808 1813
subst 1759 1761 1735 1799 1814
refl 1753
law 1816
subst 1758 1747 1735 1815 1817
+ 1 1750
= 1751 1819
= 1749 1
* 1 379
* 5 357
= 1823 56
* 356 1
* 1 356
= 1825 1826
spec 63 361 597
spec 1827 5 1828
refl 1822
law 1830
subst 1824 379 1733 1829 1831
* 1742 1
* 5 1825
= 1833 1834
spec 83 1 597
spec 82 361 1836
spec 1835 5 1837
subst 1821 1822 1734 1832 1838
refl 1748
law 1840
subst 1820 1746 1734 1839 1841
subst 1752 1753 1736 1818 1842
* 1743 1
+ 1833 1809
= 1844 1845
* 17 437
+ 1847 5
* 1848 1
* 1847 1
+ 1850 56
= 1849 1851
all 1852
spec 77 1739 597
spec 1853 528 1854
spec 1846 5 1855
subst 1745 1748 1736 1843 1856
* 1 17
= 1672 1858
= 568 1
+ 1739 443
+ 1742 380
+ 1742 1
= 1862 1863
spec 1803 17 1804
refl 1861
law 1866
subst 1864 443 528 1865 1867
+ 1 380
= 568 1869
spec 1827 1 1828
refl 1720
law 1872
subst 1870 1665 1739 1871 1873
subst 1860 1861 1740 1868 1874
refl 1721
law 1876
subst 1859 1720 1740 1875 1877
subst 1738 1741 1736 1857 1878
subst 1737 1721 1736 1879 1877
+ 1734 1723
+ 1755 1575
= 1882 1757
= 1575 1
= 1575 1858
refl 1723
law 1886
subst 1885 443 528 1865 1887
subst 1884 1747 1735 1815 1888
refl 1881
law 1890
subst 1883 1723 1735 1889 1891
+ 1 1575
= 1576 1893
= 1574 1
= 1574 1858
refl 1722
law 1897
subst 1896 1665 1739 1871 1898
subst 1895 1746 1734 1839 1899
refl 1724
law 1901
subst 1894 1722 1734 1900 1902
subst 1729 1881 1736 1892 1903
subst 1729 1736 1721 1880 1904
mp 1728 1732 1905
mp 1681 1727 1906
* 570 17
+ 1908 1
= 1909 1580
imp 1910 86
all 1911
imp 1912 86
= 1673 1908
imp 1914 86
all 1915
imp 1916 86
* 1598 104
= 1691 1918
imp 1919 86
all 1920
imp 1921 86
+ 1918 1
= 1923 5
imp 1924 86
all 1925
imp 1926 86
imp 1927 1695
imp 1922 1928
+ 1379 1334
* 1930 119
+ 1931 1
= 1932 17
imp 1933 86
all 1934
imp 1935 86
= 1932 5
imp 1937 86
all 1938
imp 1939 86
imp 100 1940
imp 1936 1941
all 1942
+ 1664 138
* 1944 5
spec 117 1721 597
spec 1943 1945 1946
spec 1929 1704 1947
+ 363 273
* 1949 104
* 1950 5
+ 1672 1951
+ 1952 1
+ 1908 1951
= 1953 1954
imp 1955 86
all 1956
imp 1957 86
+ 1686 5
+ 1959 1
+ 1918 5
= 1960 1961
imp 1962 86
all 1963
imp 1964 86
imp 1965 1922
+ 273 240
* 1967 17
* 1968 1
+ 1931 5
+ 1970 1
= 1971 18
imp 1972 86
all 1973
imp 1974 86
imp 1975 1936
all 1976
spec 158 1721 597
spec 1977 1945 1978
spec 1966 1969 1979
* 359 5
* 561 104
+ 1981 1982
+ 1983 1
= 1984 1954
imp 1985 86
all 1986
imp 1987 86
= 1953 1983
imp 1989 86
all 1990
imp 1991 86
+ 361 363
* 1993 119
* 1994 17
+ 1686 1995
+ 1996 1
* 1297 17
+ 362 371
* 1999 119
+ 1998 2000
= 1997 2001
imp 2002 86
all 2003
imp 2004 86
+ 2001 1
= 2006 5
imp 2007 86
all 2008
imp 2009 86
= 1997 5
imp 2011 86
all 2012
imp 2013 86
imp 2010 2014
imp 2005 2015
+ 1945 1969
+ 356 361
* 2018 240
* 2019 104
+ 1931 2020
+ 2021 1
= 2022 17
imp 2023 86
all 2024
imp 2025 86
= 2022 5
imp 2027 86
all 2028
imp 2029 86
imp 100 2030
imp 2026 2031
all 2032
+ 379 384
* 2034 1
* 273 1
+ 2036 140
* 2037 17
+ 2035 2038
+ 1721 1969
spec 117 2040 597
spec 2033 2039 2041
spec 2016 2017 2042
= 2040 2039
= 1952 1
imp 2045 2014
spec 102 2040 597
spec 2046 2039 2047
* 17 240
* 1 2049
* 1 745
+ 2051 1735
+ 2050 2052
+ 1734 2053
= 1 1983
= 1983 1
+ 1734 2050
+ 2057 2052
* 104 273
* 5 2059
+ 1755 2060
+ 2061 1
+ 2060 1
+ 1755 2063
= 2062 2064
* 104 437
* 17 2066
+ 2067 5
+ 2068 1
+ 2067 8
= 2069 2070
all 2071
spec 23 1734 597
spec 2072 2050 2073
spec 2065 2052 2074
+ 2057 2038
+ 2061 1982
= 2077 2062
= 1982 1
* 1 273
+ 2080 1760
* 2081 17
* 5 363
+ 2083 518
* 2084 104
= 2085 1
* 2080 17
* 1760 17
+ 2087 2088
* 2083 104
* 518 104
+ 2090 2091
= 2092 1
+ 2051 2088
* 104 363
* 5 2095
+ 2096 2091
+ 2096 1
= 2097 2098
= 2091 1
* 5 443
* 17 380
= 2102 67
refl 2101
law 2104
subst 2103 443 528 1865 2105
* 518 1
* 17 317
= 2107 2108
spec 1771 104 1772
spec 2109 17 2110
subst 2100 2101 1735 2106 2111
refl 2094
law 2113
subst 2099 2088 1735 2112 2114
+ 1 2091
= 2092 2116
= 2090 1
* 1 458
* 5 364
= 2120 56
* 1 363
= 1664 2122
spec 63 273 597
spec 2123 17 2124
refl 2119
law 2126
subst 2121 458 745 2125 2127
* 2083 1
* 5 1664
= 2129 2130
spec 82 273 1836
spec 2131 17 2132
subst 2118 2119 2051 2128 2133
refl 2089
law 2135
subst 2117 2087 2051 2134 2136
subst 2093 2094 2052 2115 2137
* 2084 1
+ 2129 2107
= 2139 2140
+ 791 5
* 2142 1
* 791 1
+ 2144 56
= 2143 2145
all 2146
spec 77 2080 597
spec 2147 1760 2148
spec 2141 17 2149
subst 2086 2089 2052 2138 2150
= 1982 1779
= 561 1
+ 2080 140
+ 2083 138
+ 2083 1
= 2155 2156
refl 2154
law 2158
subst 2157 140 1760 1805 2159
+ 1 138
= 561 2161
spec 2123 1 2124
refl 2037
law 2164
subst 2162 2036 2080 2163 2165
subst 2153 2154 2081 2160 2166
refl 2038
law 2168
subst 2152 2037 2081 2167 2169
subst 2079 2082 2052 2151 2170
refl 2076
law 2172
subst 2078 2038 2052 2171 2173
+ 1 1982
= 1983 2175
= 1981 1
+ 1733 2049
* 2178 1
+ 1754 2059
* 2180 5
= 2181 1
* 1733 1
* 2049 1
+ 2183 2184
* 1754 5
* 2059 5
+ 2186 2187
= 2188 1
+ 1734 2184
+ 1755 2187
= 2191 1757
= 2187 1
* 1 240
* 17 2194
* 5 273
* 104 2196
= 2197 1
* 1858 240
* 1760 1
* 5 319
= 2200 2201
spec 82 17 1836
spec 2202 240 2203
* 67 240
* 140 273
= 2206 2080
spec 1780 1 1781
refl 2205
law 2209
subst 2207 67 1858 2208 2210
= 1 2206
spec 1793 1 1794
spec 1770 240 2213
subst 2212 2205 2195 2214 2210
subst 2198 2205 2199 2211 2215
subst 2198 2199 2050 2204 2216
* 240 1
* 17 2218
* 104 374
= 2220 319
= 2036 2080
spec 63 240 597
spec 2222 1 2223
refl 2219
law 2225
subst 2221 2218 2194 2224 2226
* 2059 1
* 104 2036
= 2228 2229
spec 1793 240 1794
spec 2230 1 2231
subst 2193 2219 2195 2227 2232
subst 2193 2195 2050 2217 2233
refl 2190
law 2235
subst 2192 2184 2050 2234 2236
+ 1 2187
= 2188 2238
= 2186 1
* 5 1739
* 17 1742
= 2242 1
* 61 361
* 490 1
* 5 67
= 2245 2246
spec 82 5 1836
spec 2247 361 2248
* 56 361
* 66 356
= 2251 1826
= 67 1858
spec 63 5 597
spec 2253 1 2254
refl 2250
law 2256
subst 2252 56 61 2255 2257
= 1 2251
spec 1771 1 1772
spec 81 361 2260
subst 2259 2250 2241 2261 2257
subst 2243 2250 2244 2258 2262
subst 2243 2244 1734 2249 2263
* 5 1665
* 17 370
= 2266 67
refl 2265
law 2268
subst 2267 1665 1739 1871 2269
* 1754 1
* 17 1825
= 2271 2272
spec 1771 361 1772
spec 2273 1 2274
subst 2240 2265 2241 2270 2275
subst 2240 2241 1734 2264 2276
refl 2185
law 2278
subst 2239 2183 1734 2277 2279
subst 2189 2190 2057 2237 2280
* 2180 1
+ 2271 2228
= 2282 2283
+ 2066 5
* 2285 1
* 2066 1
+ 2287 56
= 2286 2288
all 2289
spec 77 1733 597
spec 2290 2049 2291
spec 2284 1 2292
subst 2182 2185 2057 2281 2293
= 1981 61
= 359 1
+ 1733 384
+ 1754 358
+ 1754 1
= 2298 2299
spec 2222 17 2223
refl 2297
law 2302
subst 2300 384 2049 2301 2303
+ 1 358
= 359 2305
refl 2034
law 2307
subst 2306 379 1733 1829 2308
subst 2296 2297 2178 2304 2309
refl 2035
law 2311
subst 2295 2034 2178 2310 2312
subst 2177 2179 2057 2294 2313
refl 2039
law 2315
subst 2176 2035 2057 2314 2316
subst 2056 2076 2058 2174 2317
subst 2056 2058 2054 2075 2318
subst 2055 2039 2054 2319 2316
+ 2050 2051
+ 1736 2321
* 17 628
+ 1755 2323
+ 2060 2096
+ 2324 2325
= 2326 1
+ 1735 2321
+ 1734 2328
+ 2323 2325
+ 1755 2330
= 2331 1757
= 2330 1
+ 1735 2051
+ 2050 2334
+ 2323 2096
+ 2060 2336
= 2337 2063
+ 2323 1
+ 1 2323
= 2339 2340
spec 15 1735 597
spec 2341 2051 2342
refl 2335
law 2344
subst 2338 2334 2052 2343 2345
+ 2323 2063
+ 2060 2339
= 2347 2348
* 104 687
+ 2350 8
+ 2350 1
+ 5 2352
= 2351 2353
all 2354
spec 34 1735 597
spec 2355 2050 2356
spec 2349 2051 2357
subst 2333 2335 2053 2346 2358
refl 2329
law 2360
subst 2332 2328 2053 2359 2361
+ 2324 1
+ 1755 2339
= 2363 2364
spec 2072 1735 2073
spec 2365 2321 2366
subst 2327 2329 2054 2362 2367
+ 1736 1969
+ 2324 1951
= 2370 2363
= 1951 1
+ 2049 745
* 2373 1
+ 2059 2095
* 2375 5
= 2376 1
* 745 1
+ 2184 2378
* 2095 5
+ 2187 2380
= 2381 1
+ 2050 2378
+ 2060 2380
= 2384 2063
= 2380 1
* 17 2080
* 104 2083
= 2388 1
* 1858 273
spec 2202 273 2203
* 67 273
* 140 363
= 2393 2122
refl 2392
law 2395
subst 2394 67 1858 2208 2396
= 1 2393
spec 1770 273 2213
subst 2398 2392 2387 2399 2396
subst 2389 2392 2390 2397 2400
subst 2389 2390 2051 2391 2401
* 17 2036
* 104 383
= 2404 319
refl 2403
law 2406
subst 2405 2036 2080 2163 2407
* 2095 1
* 104 1664
= 2409 2410
spec 1793 273 1794
spec 2411 1 2412
subst 2386 2403 2387 2408 2413
subst 2386 2387 2051 2402 2414
refl 2383
law 2416
subst 2385 2378 2051 2415 2417
+ 1 2380
= 2381 2419
refl 2379
law 2421
subst 2420 2184 2050 2234 2422
subst 2382 2383 2321 2418 2423
* 2375 1
+ 2228 2409
= 2425 2426
* 119 363
+ 2428 5
* 2429 1
* 2428 1
+ 2431 56
= 2430 2432
all 2433
spec 77 2049 597
spec 2434 745 2435
spec 2427 1 2436
subst 2377 2379 2321 2424 2437
= 1951 61
= 1950 1
+ 240 273
* 2441 17
+ 273 363
* 2443 104
= 2444 1
+ 384 458
+ 358 364
= 2447 1
+ 2049 458
+ 2059 364
+ 2059 1
= 2450 2451
refl 2449
law 2453
subst 2452 458 745 2125 2454
+ 1 364
= 2447 2456
refl 2446
law 2458
subst 2457 384 2049 2301 2459
subst 2448 2449 2373 2455 2460
* 2443 1
+ 2036 1664
= 2462 2463
+ 363 5
* 2465 1
+ 1664 56
= 2466 2467
all 2468
spec 77 240 597
spec 2469 273 2470
spec 2464 17 2471
subst 2445 2446 2373 2461 2472
= 1950 1779
+ 363 1
+ 1 363
= 2475 2476
spec 15 273 597
spec 2477 240 2478
refl 1968
law 2480
subst 2474 1967 2441 2479 2481
subst 2440 2442 2373 2473 2482
refl 1969
law 2484
subst 2439 1968 2373 2483 2485
subst 2372 2374 2321 2438 2486
refl 2369
law 2488
subst 2371 1969 2321 2487 2489
+ 1 1951
= 1952 2491
refl 2040
law 2493
subst 2492 1721 1736 1879 2494
subst 2045 2369 2322 2490 2495
subst 2045 2322 2054 2368 2496
subst 2045 2054 2039 2320 2497
mp 2044 2048 2498
mp 1992 2043 2499
* 365 5
* 563 104
+ 2501 2502
+ 2503 1
= 2504 1954
imp 2505 86
all 2506
imp 2507 86
= 1984 2503
imp 2509 86
all 2510
imp 2511 86
* 1300 17
+ 461 358
* 2514 119
+ 2513 2515
= 2006 2516
imp 2517 86
all 2518
imp 2519 86
+ 2516 1
= 2521 5
imp 2522 86
all 2523
imp 2524 86
imp 2525 2010
imp 2520 2526
+ 635 1325
* 2528 104
+ 447 1314
* 2530 240
+ 2529 2531
+ 2532 1
= 2533 17
imp 2534 86
all 2535
imp 2536 86
= 2533 5
imp 2538 86
all 2539
imp 2540 86
imp 100 2541
imp 2537 2542
all 2543
+ 383 458
* 2545 1
+ 2218 244
* 2547 17
+ 2546 2548
spec 117 2039 597
spec 2544 2549 2550
spec 2527 2017 2551
+ 1982 1
= 2553 2502
imp 2554 86
all 2555
imp 2556 86
+ 1981 1
= 2558 2501
imp 2559 86
all 2560
imp 2561 86
+ 1998 1
= 2563 2513
imp 2564 86
all 2565
imp 2566 86
+ 2000 1
= 2568 5
imp 2569 86
all 2570
imp 2571 86
+ 2513 5
= 2006 2573
imp 2574 86
all 2575
imp 2576 86
imp 2572 2577
imp 2567 2578
+ 2529 1
+ 438 1328
* 2581 104
= 2580 2582
imp 2583 86
all 2584
imp 2585 86
+ 2529 17
+ 2587 1
+ 2582 5
= 2588 2589
imp 2590 86
all 2591
imp 2592 86
imp 100 2593
imp 2586 2594
all 2595
* 356 273
+ 417 2597
* 2598 119
+ 2599 1
= 2600 104
imp 2601 86
all 2602
imp 2603 86
+ 2599 17
+ 2605 1
= 2606 127
imp 2607 86
all 2608
imp 2609 86
imp 100 2610
imp 2604 2611
all 2612
all 2613
spec 136 2035 597
spec 2614 2546 2615
spec 2596 2038 2616
spec 2579 2548 2617
* 1300 5
= 2563 2619
imp 2620 86
all 2621
imp 2622 86
imp 100 2623
imp 1304 2624
+ 2528 1
= 2626 2581
imp 2627 86
all 2628
imp 2629 86
* 2528 17
+ 2631 1
* 2581 5
= 2632 2633
imp 2634 86
all 2635
imp 2636 86
imp 100 2637
imp 2630 2638
all 2639
+ 2598 1
= 2641 104
imp 2642 86
all 2643
imp 2644 86
* 2598 17
+ 2646 1
= 2647 140
imp 2648 86
all 2649
imp 2650 86
imp 100 2651
imp 2645 2652
all 2653
all 2654
spec 149 2034 597
spec 2655 2545 2656
spec 2640 1 2657
spec 2625 1 2658
mp 369 2659 597
spec 89 1 597
mp 89 2660 2661
mp 2562 2618 2662
= 105 104
imp 2664 86
all 2665
imp 2666 86
+ 1999 1
= 2668 2514
imp 2669 86
all 2670
imp 2671 86
= 120 5
imp 2673 86
all 2674
imp 2675 86
* 2514 5
= 2568 2677
imp 2678 86
all 2679
imp 2680 86
imp 2676 2681
imp 2672 2682
+ 2530 1
+ 644 1296
= 2684 2685
imp 2686 86
all 2687
imp 2688 86
* 2530 17
+ 2690 1
* 2685 5
= 2691 2692
imp 2693 86
all 2694
imp 2695 86
imp 100 2696
imp 2689 2697
all 2698
+ 438 1337
+ 2700 1
= 2701 104
imp 2702 86
all 2703
imp 2704 86
* 2700 17
+ 2706 1
= 2707 140
imp 2708 86
all 2709
imp 2710 86
imp 100 2711
imp 2705 2712
all 2713
all 2714
spec 149 2037 597
spec 2715 2547 2716
spec 2699 17 2717
spec 2683 17 2718
mp 567 2719 597
spec 89 17 597
mp 2667 2720 2721
mp 2557 2663 2722
mp 2512 2552 2723
= 2549 2017
= 2503 1
imp 2726 2525
spec 102 2549 597
spec 2727 2017 2728
* 1 2083
* 5 518
+ 2051 2731
+ 2050 2732
+ 2730 2733
= 1 1954
= 1954 1
+ 2730 2731
+ 2737 2321
* 5 791
* 17 614
+ 2739 2740
+ 2741 2325
= 2742 1
+ 2731 2321
+ 2730 2744
+ 2740 2325
+ 2739 2746
+ 2739 1
= 2747 2748
= 2746 1
+ 2731 2051
+ 2050 2751
+ 2740 2096
+ 2060 2753
= 2754 2063
+ 2740 1
+ 1 2740
= 2756 2757
spec 15 2731 597
spec 2758 2051 2759
refl 2752
law 2761
subst 2755 2751 2732 2760 2762
+ 2740 2063
+ 2060 2756
= 2764 2765
* 104 674
+ 2767 8
+ 2767 1
+ 5 2769
= 2768 2770
all 2771
spec 34 2731 597
spec 2772 2050 2773
spec 2766 2051 2774
subst 2750 2752 2733 2763 2775
refl 2745
law 2777
subst 2749 2744 2733 2776 2778
+ 2741 1
+ 2739 2756
= 2780 2781
* 104 356
* 17 2783
+ 2784 5
+ 2785 1
+ 2784 8
= 2786 2787
all 2788
spec 23 2730 597
spec 2789 2731 2790
spec 2782 2321 2791
subst 2743 2745 2734 2779 2792
+ 2737 1969
+ 2741 1951
= 2795 2780
refl 2794
law 2797
subst 2796 1969 2321 2487 2798
= 1954 2491
= 1908 1
+ 2122 518
* 2802 5
+ 1733 614
* 2804 17
= 2805 1
* 2122 5
* 518 5
+ 2807 2808
* 1733 17
* 614 17
+ 2810 2811
= 2812 1
+ 2730 2808
+ 2739 2811
= 2815 2748
= 2811 1
* 5 119
* 17 2818
* 104 2049
= 2820 1
* 490 119
spec 1767 119 1773
* 66 119
* 443 240
= 2825 2194
refl 2824
law 2827
subst 2826 66 490 1782 2828
= 1 2825
spec 1789 119 1795
subst 2830 2824 2819 2831 2828
subst 2821 2824 2822 2829 2832
subst 2821 2822 2731 2823 2833
* 17 244
* 104 384
= 2836 319
= 2218 2194
spec 63 119 597
spec 2838 5 2839
refl 2835
law 2841
subst 2837 244 2818 2840 2842
* 614 1
* 104 2218
= 2844 2845
spec 1793 119 1794
spec 2846 5 2847
subst 2817 2835 2819 2843 2848
subst 2817 2819 2731 2834 2849
refl 2814
law 2851
subst 2816 2808 2731 2850 2852
+ 1 2811
= 2812 2854
= 2810 1
* 1 383
* 5 362
= 2858 56
= 1665 1739
spec 63 363 597
spec 2860 5 2861
refl 2857
law 2863
subst 2859 383 2083 2862 2864
= 2183 2265
spec 82 363 1836
spec 2866 5 2867
subst 2856 2857 2730 2865 2868
refl 2809
law 2870
subst 2855 2807 2730 2869 2871
subst 2813 2814 2737 2853 2872
* 2804 1
+ 2183 2844
= 2874 2875
+ 1754 5
* 2877 1
+ 2271 56
= 2878 2879
all 2880
spec 77 2122 597
spec 2881 518 2882
spec 2876 5 2883
subst 2806 2809 2737 2873 2884
= 1908 1858
= 570 1
+ 2122 138
+ 1733 371
+ 1733 1
= 2889 2890
spec 2838 17 2839
refl 2888
law 2893
subst 2891 138 518 2892 2894
+ 1 371
= 570 2896
spec 2860 1 2861
refl 1944
law 2899
subst 2897 1664 2122 2898 2900
subst 2887 2888 2802 2895 2901
refl 1945
law 2903
subst 2886 1944 2802 2902 2904
subst 2801 2803 2737 2885 2905
refl 2017
law 2907
subst 2800 1945 2737 2906 2908
subst 2736 2794 2738 2799 2909
subst 2736 2738 2734 2793 2910
subst 2735 2017 2734 2911 2908
+ 2730 2051
+ 2050 2731
+ 2913 2914
+ 2739 2096
+ 2060 2740
+ 2916 2917
= 2918 1
+ 2051 2914
+ 2730 2920
+ 2096 2917
+ 2739 2922
= 2923 2748
+ 2096 2063
+ 2060 2098
= 2925 2926
* 119 361
* 17 2928
+ 2929 8
+ 2929 1
+ 5 2931
= 2930 2932
all 2933
spec 34 2051 597
spec 2934 2050 2935
spec 2927 2731 2936
refl 2921
law 2938
subst 2924 2920 2733 2937 2939
+ 2916 1
+ 2739 2098
= 2941 2942
spec 2789 2051 2790
spec 2943 2914 2944
subst 2919 2921 2734 2940 2945
+ 2913 2548
+ 2916 2502
= 2948 2941
= 2502 1
+ 2194 2818
* 2951 17
+ 2196 2049
* 2953 104
= 2954 1
* 2194 17
* 2818 17
+ 2956 2957
* 2196 104
* 2049 104
+ 2959 2960
= 2961 1
+ 2050 2957
+ 2060 2960
= 2964 2063
= 2960 1
* 5 138
* 17 371
= 2968 67
refl 2967
law 2970
subst 2969 138 518 2892 2971
= 2184 2219
spec 1771 119 1772
spec 2973 17 2974
subst 2966 2967 2731 2972 2975
refl 2963
law 2977
subst 2965 2957 2731 2976 2978
+ 1 2960
= 2961 2980
= 2959 1
* 1 384
* 5 358
= 2984 56
refl 2983
law 2986
subst 2985 384 2049 2301 2987
* 2196 1
* 5 2036
= 2989 2990
spec 82 240 1836
spec 2991 17 2992
subst 2982 2983 2050 2988 2993
refl 2958
law 2995
subst 2981 2956 2050 2994 2996
subst 2962 2963 2914 2979 2997
* 2953 1
+ 2989 2184
= 2999 3000
+ 731 5
* 3002 1
* 731 1
+ 3004 56
= 3003 3005
all 3006
spec 77 2194 597
spec 3007 2818 3008
spec 3001 17 3009
subst 2955 2958 2914 2998 3010
= 2502 1779
= 563 1
+ 2194 244
+ 2196 384
+ 2196 1
= 3015 3016
refl 3014
law 3018
subst 3017 244 2818 2840 3019
+ 1 384
= 563 3021
refl 2547
law 3023
subst 3022 2218 2194 2224 3024
subst 3013 3014 2951 3020 3025
refl 2548
law 3027
subst 3012 2547 2951 3026 3028
subst 2950 2952 2914 3011 3029
refl 2947
law 3031
subst 2949 2548 2914 3030 3032
+ 1 2502
= 2503 3034
= 2501 1
+ 2083 745
* 3037 1
+ 791 2095
* 3039 5
= 3040 1
+ 2129 2378
* 791 5
+ 3043 2380
= 3044 1
+ 2730 2378
+ 2739 2380
= 3047 2748
refl 3046
law 3049
subst 3048 2378 2051 2415 3050
= 3044 2419
= 3043 1
* 5 2122
* 17 1733
= 3055 1
* 61 363
spec 2247 363 2248
* 56 363
* 66 361
= 3060 1739
refl 3059
law 3062
subst 3061 56 61 2255 3063
= 1 3060
spec 81 363 2260
subst 3065 3059 3054 3066 3063
subst 3056 3059 3057 3064 3067
subst 3056 3057 2730 3058 3068
* 17 379
= 3070 67
refl 2130
law 3072
subst 3071 1664 2122 2898 3073
* 17 1665
= 2144 3075
spec 1771 363 1772
spec 3076 1 3077
subst 3053 2130 3054 3074 3078
subst 3053 3054 2730 3069 3079
refl 3042
law 3081
subst 3052 2129 2730 3080 3082
subst 3045 3046 2913 3051 3083
* 3039 1
+ 2144 2409
= 3085 3086
+ 2783 5
* 3088 1
* 2783 1
+ 3090 56
= 3089 3091
all 3092
spec 77 2083 597
spec 3093 745 3094
spec 3087 1 3095
subst 3041 3042 2913 3084 3096
= 2501 61
= 365 1
+ 2083 458
+ 791 364
+ 791 1
= 3101 3102
refl 3100
law 3104
subst 3103 458 745 2125 3105
= 365 2456
refl 2545
law 3108
subst 3107 383 2083 2862 3109
subst 3099 3100 3037 3106 3110
refl 2546
law 3112
subst 3098 2545 3037 3111 3113
subst 3036 3038 2913 3097 3114
refl 2549
law 3116
subst 3035 2546 2913 3115 3117
subst 2726 2947 2915 3033 3118
subst 2726 2915 2734 2946 3119
subst 2726 2734 2017 2912 3120
mp 2725 2729 3121
mp 2508 2724 3122
mp 1988 2500 3123
mp 1958 1980 3124
mp 1917 1948 3125
= 1945 1704
imp 2801 1927
spec 102 1945 597
spec 3128 1704 3129
= 1 1580
= 1580 1
+ 2730 1703
+ 2739 1579
= 3134 2748
= 1579 1
= 1579 1858
refl 1703
law 3138
subst 3137 138 518 2892 3139
subst 3136 2808 2731 2850 3140
refl 3133
law 3142
subst 3135 1703 2731 3141 3143
+ 1 1579
= 1580 3145
= 1578 1
= 1578 1858
refl 1702
law 3149
subst 3148 1664 2122 2898 3150
subst 3147 2807 2730 2869 3151
refl 1704
law 3153
subst 3146 1702 2730 3152 3154
subst 3132 3133 2737 3144 3155
subst 3131 1704 2737 3156 3154
subst 2801 2737 1704 3157 2906
mp 3127 3130 3158
mp 1913 3126 3159
mp 1677 1907 3160
mp 1584 1671 3161
intro 3162
intro 3163
intro 3164
intro 3165
intro 3166
gen 3167
gen 3168
gen 3169
gen 3170
gen 3171
gen 3172
gen 3173
gen 3174
gen 3175
mp 588 1573 3176
intro 3177
* 356 371
+ 617 616
* 3180 17
+ 3179 3181
* 361 371
+ 623 622
* 3184 17
+ 3183 3185
= 3182 3186
* 363 380
+ 630 438
* 3189 1
+ 3188 3190
* 273 380
+ 636 635
* 3193 1
+ 3192 3194
= 3191 3195
imp 3196 649
imp 3187 3197
imp 613 3198
imp 239 3199
imp 413 3200
imp 409 3201
imp 405 3202
imp 601 3203
* 437 1314
+ 415 676
* 3206 5
+ 3205 3207
* 356 1314
+ 682 681
* 3210 5
+ 3209 3211
= 3208 3212
* 361 1311
+ 689 622
* 3215 1
+ 3214 3216
* 363 1311
+ 421 417
* 3219 1
+ 3218 3220
= 3217 3221
imp 3222 705
imp 3213 3223
imp 673 3224
imp 239 3225
imp 222 3226
imp 405 3227
imp 601 3228
imp 661 3229
all 3230
* 445 461
+ 734 733
* 3233 5
+ 3232 3234
* 437 461
+ 740 739
* 3237 5
+ 3236 3238
= 3235 3239
* 356 458
+ 436 681
* 3242 1
+ 3241 3243
* 361 458
+ 751 604
* 3246 1
+ 3245 3247
= 3244 3248
imp 3249 764
imp 3240 3250
imp 730 3251
imp 239 3252
imp 222 3253
imp 413 3254
imp 661 3255
imp 718 3256
all 3257
all 3258
* 416 362
+ 740 793
* 3261 5
+ 3260 3262
* 445 362
+ 799 798
* 3265 5
+ 3264 3266
= 3263 3267
* 437 443
+ 751 636
* 3270 1
+ 3269 3271
* 356 443
+ 734 617
* 3274 1
+ 3273 3275
= 3272 3276
imp 3277 820
imp 3268 3278
imp 790 3279
imp 239 3280
imp 222 3281
imp 413 3282
imp 409 3283
imp 778 3284
all 3285
all 3286
all 3287
* 422 138
+ 799 421
* 3290 5
+ 3289 3291
* 416 138
+ 848 415
* 3294 5
+ 3293 3295
= 3292 3296
* 445 443
+ 3298 3275
+ 740 623
* 3300 1
+ 3269 3301
= 3299 3302
imp 3303 866
imp 3297 3304
imp 842 3305
imp 239 3306
imp 222 3307
imp 413 3308
imp 409 3309
imp 405 3310
all 3311
all 3312
all 3313
all 3314
* 420 138
+ 3316 3295
+ 891 682
* 3318 5
+ 3289 3319
= 3317 3320
* 416 443
+ 3322 3301
+ 799 898
* 3324 1
+ 451 3325
= 3323 3326
imp 3327 910
imp 3321 3328
imp 888 3329
imp 239 3330
imp 222 3331
imp 413 3332
imp 409 3333
imp 405 3334
all 3335
all 3336
all 3337
all 3338
all 3339
* 414 138
+ 3341 3319
+ 937 936
* 3343 5
+ 3316 3344
= 3342 3345
+ 444 3325
+ 848 943
* 3348 1
+ 451 3349
= 3347 3350
imp 3351 955
imp 3346 3352
imp 933 3353
imp 239 3354
imp 222 3355
imp 413 3356
imp 409 3357
imp 405 3358
all 3359
all 3360
all 3361
all 3362
all 3363
all 3364
* 602 138
+ 3366 3344
+ 982 784
* 3368 5
+ 435 3369
= 3367 3370
+ 444 3349
+ 891 988
* 3373 1
+ 451 3374
= 3372 3375
imp 3376 999
imp 3371 3377
imp 979 3378
imp 239 3379
imp 222 3380
imp 413 3381
imp 409 3382
imp 405 3383
all 3384
all 3385
all 3386
all 3387
all 3388
all 3389
all 3390
+ 429 3369
+ 1026 780
* 3393 5
+ 435 3394
= 3392 3395
+ 444 3374
+ 937 1032
* 3398 1
+ 451 3399
= 3397 3400
imp 3401 466
imp 3396 3402
imp 1024 3403
imp 239 3404
imp 222 3405
imp 413 3406
imp 409 3407
imp 405 3408
all 3409
all 3410
all 3411
all 3412
all 3413
all 3414
all 3415
all 3416
+ 1026 431
* 3418 5
+ 429 3419
+ 1066 833
* 3421 5
+ 435 3422
= 3420 3423
+ 937 447
* 3425 1
+ 444 3426
+ 982 1074
* 3428 1
+ 451 3429
= 3427 3430
imp 3431 466
imp 3424 3432
imp 1062 3433
imp 239 3434
imp 222 3435
imp 413 3436
imp 409 3437
imp 405 3438
all 3439
all 3440
all 3441
all 3442
all 3443
all 3444
all 3445
all 3446
all 3447
+ 1066 431
* 3449 5
+ 429 3450
+ 1109 438
* 3452 5
+ 435 3453
= 3451 3454
+ 982 447
* 3456 1
+ 444 3457
+ 1026 453
* 3459 1
+ 451 3460
= 3458 3461
imp 3462 466
imp 3455 3463
imp 1105 3464
imp 239 3465
imp 222 3466
imp 413 3467
imp 409 3468
imp 405 3469
all 3470
all 3471
all 3472
all 3473
all 3474
all 3475
all 3476
all 3477
all 3478
all 3479
+ 1109 431
* 3481 5
+ 429 3482
+ 1152 438
* 3484 5
+ 435 3485
= 3483 3486
+ 1066 453
* 3488 1
+ 451 3489
= 450 3490
imp 3491 466
imp 3487 3492
imp 1148 3493
imp 239 3494
imp 222 3495
imp 413 3496
imp 409 3497
imp 405 3498
all 3499
all 3500
all 3501
all 3502
all 3503
all 3504
all 3505
all 3506
all 3507
all 3508
all 3509
+ 1152 431
* 3511 5
+ 429 3512
+ 1192 438
* 3514 5
+ 435 3515
= 3513 3516
imp 3517 467
imp 1188 3518
imp 239 3519
imp 222 3520
imp 413 3521
imp 409 3522
imp 405 3523
all 3524
all 3525
all 3526
all 3527
all 3528
all 3529
all 3530
all 3531
all 3532
all 3533
all 3534
all 3535
+ 1224 438
* 3537 5
+ 435 3538
= 434 3539
imp 3540 467
imp 1223 3541
imp 239 3542
imp 222 3543
imp 413 3544
imp 409 3545
imp 405 3546
all 3547
all 3548
all 3549
all 3550
all 3551
all 3552
all 3553
all 3554
all 3555
all 3556
all 3557
all 3558
all 3559
spec 488 420 597
spec 3560 422 3561
spec 3536 416 3562
spec 3510 445 3563
spec 3480 437 3564
spec 3448 356 3565
spec 3417 361 3566
spec 3391 363 3567
spec 3365 273 3568
spec 3340 240 3569
spec 3315 119 3570
spec 3288 104 3571
spec 3259 17 3572
spec 3231 5 3573
spec 3204 1 3574
mp 405 3575 597
mp 409 3576 597
mp 413 3577 597
mp 222 3578 597
mp 239 3579 597
mp 428 3580 597
* 618 1
+ 615 3582
* 624 1
+ 621 3584
= 3583 3585
* 3180 1
+ 3179 3587
* 3184 1
+ 3183 3589
= 3588 3590
imp 3586 3591
* 437 2196
+ 676 903
* 3594 1
+ 3593 3595
* 356 2196
+ 681 948
* 3598 1
+ 3597 3599
= 3596 3600
* 437 374
+ 903 676
* 3603 1
+ 3602 3604
* 356 374
+ 948 681
* 3607 1
+ 3606 3608
= 3605 3609
imp 3601 3610
all 3611
* 445 490
+ 452 948
* 3614 1
+ 3613 3615
* 437 490
+ 430 993
* 3618 1
+ 3617 3619
= 3616 3620
* 445 66
+ 948 452
* 3623 1
+ 3622 3624
* 437 66
+ 993 430
* 3627 1
+ 3626 3628
= 3625 3629
imp 3621 3630
all 3631
all 3632
* 416 490
+ 3634 3619
* 719 5
+ 436 3636
* 3637 1
+ 495 3638
= 3635 3639
* 416 66
+ 3641 3628
+ 3636 436
* 3643 1
+ 503 3644
= 3642 3645
imp 3640 3646
all 3647
all 3648
all 3649
+ 491 3638
* 779 5
+ 751 3652
* 3653 1
+ 495 3654
= 3651 3655
+ 500 3644
+ 3652 751
* 3658 1
+ 503 3659
= 3657 3660
imp 3656 3661
all 3662
all 3663
all 3664
all 3665
+ 384 3652
* 3667 1
+ 491 3668
* 832 5
+ 734 3670
* 3671 1
+ 495 3672
= 3669 3673
+ 3652 384
* 3675 1
+ 500 3676
+ 3670 734
* 3678 1
+ 503 3679
= 3677 3680
imp 3674 3681
all 3682
all 3683
all 3684
all 3685
all 3686
+ 384 3670
* 3688 1
+ 491 3689
* 879 5
+ 458 3691
* 3692 1
+ 495 3693
= 3690 3694
+ 3670 384
* 3696 1
+ 500 3697
+ 3691 458
* 3699 1
+ 503 3700
= 3698 3701
imp 3695 3702
all 3703
all 3704
all 3705
all 3706
all 3707
all 3708
* 924 5
+ 458 3710
* 3711 1
+ 495 3712
= 494 3713
+ 3710 458
* 3715 1
+ 503 3716
= 502 3717
imp 3714 3718
all 3719
all 3720
all 3721
all 3722
all 3723
all 3724
all 3725
spec 516 420 597
spec 3726 422 3727
spec 3709 437 3728
spec 3687 356 3729
spec 3666 361 3730
spec 3650 363 3731
spec 3633 119 3732
spec 3612 17 3733
spec 3592 5 3734
mp 527 3735 597
mp 442 3581 3736
imp 640 3196
* 5 240
* 361 3739
+ 622 813
* 3741 1
+ 3740 3742
* 363 3739
+ 417 859
* 3745 1
+ 3744 3746
= 3743 3747
* 361 241
+ 813 622
* 3750 1
+ 3749 3751
* 363 241
+ 859 417
* 3754 1
+ 3753 3755
= 3752 3756
imp 3748 3757
all 3758
* 356 490
+ 452 859
* 3761 1
+ 3760 3762
* 361 490
+ 430 903
* 3765 1
+ 3764 3766
= 3763 3767
* 356 66
+ 859 452
* 3770 1
+ 3769 3771
* 361 66
+ 903 430
* 3774 1
+ 3773 3775
= 3772 3776
imp 3768 3777
all 3778
all 3779
+ 3617 3766
+ 436 948
* 3782 1
+ 495 3783
= 3781 3784
+ 3626 3775
+ 948 436
* 3787 1
+ 503 3788
= 3786 3789
imp 3785 3790
all 3791
all 3792
all 3793
+ 491 3783
+ 751 993
* 3796 1
+ 495 3797
= 3795 3798
+ 500 3788
+ 993 751
* 3801 1
+ 503 3802
= 3800 3803
imp 3799 3804
all 3805
all 3806
all 3807
all 3808
+ 384 993
* 3810 1
+ 491 3811
+ 734 3636
* 3813 1
+ 495 3814
= 3812 3815
+ 993 384
* 3817 1
+ 500 3818
+ 3636 734
* 3820 1
+ 503 3821
= 3819 3822
imp 3816 3823
all 3824
all 3825
all 3826
all 3827
all 3828
+ 384 3636
* 3830 1
+ 491 3831
+ 458 3652
* 3833 1
+ 495 3834
= 3832 3835
+ 3636 384
* 3837 1
+ 500 3838
+ 3652 458
* 3840 1
+ 503 3841
= 3839 3842
imp 3836 3843
all 3844
all 3845
all 3846
all 3847
all 3848
all 3849
+ 458 3670
* 3851 1
+ 495 3852
= 494 3853
+ 3670 458
* 3855 1
+ 503 3856
= 502 3857
imp 3854 3858
all 3859
all 3860
all 3861
all 3862
all 3863
all 3864
all 3865
spec 516 416 597
spec 3866 445 3867
spec 3850 437 3868
spec 3829 356 3869
spec 3809 273 3870
spec 3794 240 3871
spec 3780 104 3872
spec 3759 17 3873
spec 3738 1 3874
mp 537 3875 597
mp 457 3737 3876
intro 3877
intro 3878
intro 3879
intro 3880
intro 3881
intro 3882
intro 3883
intro 3884
gen 3885
gen 3886
gen 3887
gen 3888
gen 3889
gen 3890
gen 3891
gen 3892
gen 3893
gen 3894
gen 3895
gen 3896
gen 3897
gen 3898
gen 3899
mp 560 3178 3900
intro 3901
+ 362 358
* 3903 5
+ 451 3904
= 3905 1
+ 358 362
* 3907 5
+ 533 3908
= 3909 1
* 119 528
+ 364 357
* 3912 5
+ 3911 3913
= 3914 1
+ 1734 2052
* 119 443
+ 357 364
* 3918 5
+ 3917 3919
= 1 3920
= 3920 1
+ 1734 2051
+ 1735 3923
+ 1755 2096
+ 2323 3925
= 3926 1
+ 1734 2334
+ 1755 2336
= 3929 1757
refl 3928
law 3931
subst 3930 2334 2052 2343 3932
+ 2323 1757
= 3934 2364
spec 2355 1734 2356
spec 3935 2051 3936
subst 3927 3928 3916 3933 3937
+ 1735 505
+ 2323 3919
= 3940 2339
= 3919 1
+ 1733 745
* 3943 1
+ 1754 2095
* 3945 5
= 3946 1
+ 2183 2378
+ 2186 2380
= 3949 1
+ 1734 2378
+ 1755 2380
= 3952 1757
refl 3951
law 3954
subst 3953 2378 2051 2415 3955
= 3949 2419
refl 3948
law 3958
subst 3957 2183 1734 2277 3959
subst 3950 3951 3923 3956 3960
* 3945 1
+ 2271 2409
= 3962 3963
spec 2290 745 2291
spec 3964 1 3965
subst 3947 3948 3923 3961 3966
= 3919 61
= 3918 1
+ 1733 458
+ 1754 364
= 3971 2299
refl 3970
law 3973
subst 3972 458 745 2125 3974
= 3918 2456
refl 504
law 3977
subst 3976 379 1733 1829 3978
subst 3969 3970 3943 3975 3979
refl 505
law 3981
subst 3968 504 3943 3980 3982
subst 3942 3944 3923 3967 3983
refl 3939
law 3985
subst 3941 505 3923 3984 3986
+ 1 3919
= 3920 3988
= 3917 1
= 3911 1
* 140 17
* 138 104
= 3993 1779
refl 3992
law 3995
subst 3994 140 1760 1805 3996
= 1 3993
* 138 1
* 119 67
= 3999 4000
* 241 1
* 240 56
= 4002 4003
all 4004
spec 83 104 597
spec 4005 5 4006
spec 4001 17 4007
subst 3998 3992 495 4008 3996
subst 3991 3992 2088 3997 4009
subst 3991 2088 2101 2111 4010
subst 3991 2101 1735 2106 4011
= 3917 317
refl 503
law 4014
subst 4013 66 490 1782 4015
subst 3990 495 1735 4012 4016
refl 506
law 4018
subst 3989 503 1735 4017 4019
subst 3922 3939 3924 3987 4020
subst 3922 3924 3916 3938 4021
subst 3921 506 3916 4022 4019
+ 1735 497
+ 2323 3913
= 4025 2339
= 3913 1
= 3913 61
= 3912 1
+ 745 1733
+ 2095 1
+ 1 2095
= 4031 4032
spec 15 745 597
spec 4033 1733 4034
+ 745 379
+ 2095 357
= 4037 4031
refl 4036
law 4039
subst 4038 379 1733 1829 4040
+ 1 357
= 3912 4042
refl 496
law 4044
subst 4043 458 745 2125 4045
subst 4029 4036 4030 4041 4046
subst 4029 4030 3943 4035 4047
refl 497
law 4049
subst 4028 496 3943 4048 4050
subst 4027 3944 3923 3967 4051
refl 4024
law 4053
subst 4026 497 3923 4052 4054
+ 1 3913
= 3914 4056
refl 498
law 4058
subst 4057 495 1735 4012 4059
subst 3915 4024 3924 4055 4060
subst 3915 3924 3916 3938 4061
subst 3915 3916 506 4023 4062
subst 3910 498 506 4063 597
+ 2730 2914
= 1 3909
+ 2730 2050
+ 2731 4067
+ 2739 2060
+ 2740 4069
= 4070 1
+ 2731 2050
+ 2730 4072
+ 2740 2060
+ 2739 4074
= 4075 2748
spec 2758 2050 2759
refl 4073
law 4078
subst 4076 4072 2914 4077 4079
+ 2740 2748
= 4081 2781
spec 2772 2730 2773
spec 4082 2050 4083
subst 4071 4073 4065 4080 4084
+ 2731 493
+ 2740 3908
= 4087 2756
= 3908 1
+ 2083 2049
* 4090 1
+ 791 2059
* 4092 5
= 4093 1
+ 2129 2184
+ 3043 2187
= 4096 1
+ 2730 2184
+ 2739 2187
= 4099 2748
refl 4098
law 4101
subst 4100 2184 2050 2234 4102
= 4096 2238
refl 4095
law 4105
subst 4104 2129 2730 3080 4106
subst 4097 4098 4067 4103 4107
* 4092 1
+ 2144 2228
= 4109 4110
spec 3093 2049 3094
spec 4111 1 4112
subst 4094 4095 4067 4108 4113
= 3908 61
= 3907 1
+ 2049 2083
+ 1 2059
= 2451 4118
spec 15 2049 597
spec 4119 2083 4120
+ 2049 383
+ 2059 362
= 4123 2451
refl 4122
law 4125
subst 4124 383 2083 2862 4126
+ 1 362
= 3907 4128
refl 492
law 4130
subst 4129 384 2049 2301 4131
subst 4116 4122 4117 4127 4132
subst 4116 4117 4090 4121 4133
refl 493
law 4135
subst 4115 492 4090 4134 4136
subst 4089 4091 4067 4114 4137
refl 4086
law 4139
subst 4088 493 4067 4138 4140
+ 1 3908
= 3909 4142
= 533 1
* 244 17
* 384 104
= 4146 1779
refl 4145
law 4148
subst 4147 244 2818 2840 4149
= 1 4146
* 384 1
* 240 67
= 4152 4153
* 374 1
* 273 56
= 4155 4156
all 4157
spec 83 119 597
spec 4158 5 4159
spec 4154 17 4160
subst 4151 4145 491 4161 4149
subst 4144 4145 2957 4150 4162
subst 4144 2957 2967 2975 4163
subst 4144 2967 2731 2972 4164
refl 494
law 4166
subst 4143 491 2731 4165 4167
subst 3910 4086 4068 4141 4168
subst 3910 4068 4065 4085 4169
subst 4066 494 4065 4170 4167
+ 2731 501
+ 2740 3904
= 4173 2756
= 3904 1
= 3904 61
= 3903 1
+ 2083 384
+ 791 358
= 4179 3102
refl 4178
law 4181
subst 4180 384 2049 2301 4182
= 3903 2305
refl 385
law 4185
subst 4184 383 2083 2862 4186
subst 4177 4178 4090 4183 4187
refl 501
law 4189
subst 4176 385 4090 4188 4190
subst 4175 4091 4067 4114 4191
refl 4172
law 4193
subst 4174 501 4067 4192 4194
+ 1 3904
= 3905 4196
= 451 1
= 451 2218
refl 500
law 4200
subst 4199 66 490 1782 4201
subst 4198 491 2731 4165 4202
refl 502
law 4204
subst 4197 500 2731 4203 4205
subst 3906 4172 4068 4195 4206
subst 3906 4068 4065 4085 4207
subst 3906 4065 494 4171 4208
subst 3906 494 506 4064 4209
intro 4210
gen 4211
gen 4212
gen 4213
gen 4214
gen 4215
gen 4216
gen 4217
gen 4218
gen 4219
mp 517 3902 4220
intro 4221
* 370 1683
* 458 1683
+ 4223 4224
+ 4225 1
* 379 1683
* 461 1683
+ 4227 4228
= 4226 4229
imp 4230 86
all 4231
imp 4232 86
= 218 1683
imp 4234 86
all 4235
imp 4236 86
* 364 5
+ 1585 4238
+ 4239 1
* 644 5
+ 1589 4241
= 4240 4242
imp 4243 86
all 4244
imp 4245 86
+ 759 364
+ 4247 1
+ 357 644
= 4248 4249
imp 4250 86
all 4251
imp 4252 86
imp 4246 4253
imp 239 4254
* 431 5
+ 1608 4256
= 1607 4257
imp 4258 86
all 4259
imp 4260 86
+ 453 431
= 1616 4262
imp 4263 86
all 4264
imp 4265 86
imp 4261 4266
imp 239 4267
all 4268
spec 1645 374 1667
spec 4269 241 4270
spec 4255 1575 4271
= 218 1311
imp 4273 86
all 4274
imp 4275 86
= 218 1334
imp 4277 86
all 4278
imp 4279 86
* 1334 5
= 218 4281
imp 4282 86
all 4283
imp 4284 86
imp 239 4285
imp 4280 4286
spec 270 380 597
spec 4287 17 4288
= 218 374
imp 4290 86
all 4291
imp 4292 86
imp 239 4293
imp 601 4294
spec 270 119 597
spec 4295 104 4296
mp 405 4297 597
mp 409 4298 597
mp 4276 4289 4299
mp 413 4300 597
mp 4237 4272 4301
* 3189 240
* 4303 66
+ 4223 4304
+ 4305 1
* 3193 240
* 4307 66
+ 4227 4308
= 4306 4309
imp 4310 86
all 4311
imp 4312 86
* 454 119
* 4314 56
* 241 1575
+ 4315 4316
* 448 119
* 4318 56
* 374 1575
+ 4319 4320
= 4317 4321
+ 4308 1
+ 4304 4228
= 4323 4324
* 759 1706
* 3215 273
* 4327 443
+ 4326 4328
+ 4329 1
* 357 1706
* 3219 273
* 4332 443
+ 4331 4333
= 4330 4334
imp 4335 86
all 4336
imp 4337 86
+ 4326 5
+ 4339 1
* 644 1706
+ 4331 4341
= 4340 4342
imp 4343 86
all 4344
imp 4345 86
imp 4338 4346
imp 4325 4347
+ 4333 1
+ 4328 5
= 4349 4350
* 363 273
* 4352 240
* 1379 4353
* 420 240
+ 4355 681
* 4356 363
* 4357 380
+ 4354 4358
+ 4359 1
* 453 4353
+ 607 604
* 4362 363
* 4363 380
+ 4361 4364
= 4360 4365
imp 4366 86
all 4367
imp 4368 86
+ 4354 5
+ 4370 1
+ 4361 17
= 4371 4372
imp 4373 86
all 4374
imp 4375 86
imp 4369 4376
imp 4351 4377
all 4378
+ 4364 1
= 4380 18
* 361 363
* 4382 273
* 1625 4383
+ 4384 104
+ 4385 1
* 635 4383
+ 667 664
* 4388 361
* 4389 1311
+ 4387 4390
= 4386 4391
imp 4392 86
all 4393
imp 4394 86
+ 4384 5
+ 4396 1
+ 4387 17
= 4397 4398
imp 4399 86
all 4400
imp 4401 86
imp 4395 4402
imp 4381 4403
all 4404
all 4405
* 356 361
* 4407 363
* 423 4408
+ 4409 104
+ 4410 1
* 417 4408
+ 4412 119
= 4411 4413
imp 4414 86
all 4415
imp 4416 86
+ 4409 5
+ 4418 1
+ 4412 17
= 4419 4420
imp 4421 86
all 4422
imp 4423 86
imp 4417 4424
imp 272 4425
all 4426
all 4427
all 4428
* 437 356
* 4430 361
* 608 4431
+ 4432 104
+ 4433 1
= 4434 276
imp 4435 86
all 4436
imp 4437 86
+ 4432 5
+ 4439 1
= 4440 250
imp 4441 86
all 4442
imp 4443 86
imp 4438 4444
imp 272 4445
all 4446
all 4447
all 4448
all 4449
* 1664 1575
* 1665 1575
spec 293 4452 597
spec 4450 4451 4453
spec 4429 4315 4454
spec 4406 4319 4455
spec 4379 4320 4456
spec 4348 4316 4457
* 455 244
+ 4459 4316
* 449 244
+ 4461 4320
= 4460 4462
+ 4315 4461
+ 4319 4459
= 4464 4465
* 3189 5
* 4467 384
+ 4308 4468
* 3193 5
* 4470 384
+ 4304 4471
= 4469 4472
+ 4471 1
+ 4468 4228
= 4474 4475
imp 4476 4325
imp 4473 4477
* 3215 17
* 4479 358
+ 4333 4480
* 3219 17
* 4482 358
+ 4328 4483
= 4481 4484
+ 4483 1
+ 4480 5
= 4486 4487
imp 4488 4351
imp 4485 4489
all 4490
+ 4364 17
* 4362 104
* 4493 1296
+ 4358 4494
= 4492 4495
+ 4494 1
= 4497 18
+ 4358 5
= 4380 4499
imp 4498 4500
imp 4496 4501
all 4502
all 4503
+ 4390 17
* 414 273
+ 4506 739
* 4507 361
* 4508 1311
+ 4509 104
= 4505 4510
+ 4390 1
+ 4509 5
= 4512 4513
imp 272 4514
imp 4511 4515
all 4516
all 4517
all 4518
+ 724 721
* 4520 356
* 4521 1334
+ 4522 17
= 4523 252
+ 4522 1
= 4525 297
imp 272 4526
imp 4524 4527
all 4528
all 4529
all 4530
all 4531
spec 305 4315 597
spec 4532 4319 4533
spec 4519 4459 4534
spec 4504 4461 4535
spec 4491 4320 4536
spec 4478 4316 4537
= 4469 1
* 119 445
* 17 4540
* 5 4541
* 1 4542
* 119 416
* 17 4544
* 5 4545
* 1 4546
* 119 356
* 104 4548
* 5 4549
* 1 4550
* 119 437
* 104 4552
* 5 4553
* 1 4554
+ 4551 4555
+ 4547 4556
+ 4543 4557
= 1 4472
= 4472 1
+ 4543 4551
+ 4547 4555
+ 4561 4562
* 240 416
* 104 4564
* 17 4565
* 5 4566
* 240 437
* 119 4568
* 17 4569
* 5 4570
+ 4567 4571
* 240 422
* 104 4573
* 17 4574
* 5 4575
* 240 445
* 119 4577
* 17 4578
* 5 4579
+ 4576 4580
+ 4572 4581
= 4582 1
+ 4551 4562
+ 4543 4584
+ 4571 4581
+ 4567 4586
+ 4567 1
= 4587 4588
+ 4576 1
+ 4571 4590
+ 4571 1
+ 4576 4592
= 4591 4593
* 273 445
* 240 4595
* 104 4596
* 17 4597
+ 4598 8
+ 4598 1
+ 5 4600
= 4599 4601
all 4602
spec 34 4551 597
spec 4603 4547 4604
spec 4594 4555 4605
refl 4585
law 4607
subst 4589 4584 4557 4606 4608
+ 4572 1
+ 4567 4592
= 4610 4611
* 273 422
* 119 4613
* 104 4614
* 17 4615
+ 4616 5
+ 4617 1
+ 4616 8
= 4618 4619
all 4620
spec 23 4543 597
spec 4621 4551 4622
spec 4612 4562 4623
subst 4583 4585 4558 4609 4624
+ 4561 4459
+ 4572 4471
= 4627 4610
= 4471 1
* 17 416
* 1 4630
* 1 2066
+ 4631 4632
* 4633 2818
* 104 422
* 5 4635
* 5 4540
+ 4636 4637
* 4638 2049
= 4639 1
* 4631 2818
* 4632 2818
+ 4641 4642
* 4636 2049
* 4637 2049
+ 4644 4645
= 4646 1
+ 4547 4642
+ 4576 4645
= 4649 4590
= 4645 1
* 2066 2818
* 1 4652
* 4540 2049
* 5 4654
= 4655 56
= 4654 1
* 5 4552
* 104 4658
* 17 4577
* 119 4660
= 4661 1
* 1760 4552
spec 2109 4552 2110
* 140 4552
* 138 4577
* 1 4577
= 4666 4667
refl 4665
law 4669
subst 4668 140 1760 1805 4670
= 1 4666
spec 4001 4552 4007
subst 4672 4665 4659 4673 4670
subst 4662 4665 4663 4671 4674
subst 4662 4663 4554 4664 4675
* 437 2818
* 104 4677
* 445 2049
* 119 4679
= 4680 317
= 4679 1
* 5 438
* 17 622
= 4684 67
* 445 1
* 1 445
= 4686 4687
spec 63 437 597
spec 4688 119 4689
refl 4683
law 4691
subst 4685 438 4552 4690 4692
* 5 437
* 4694 119
* 17 445
* 4696 1
* 17 4686
= 4697 4698
spec 1771 437 1772
spec 4699 119 4700
* 641 119
* 446 240
= 4703 2194
spec 4688 5 4689
refl 4702
law 4706
subst 4704 641 4694 4705 4707
= 1 4703
* 446 1
* 445 67
= 4710 4711
* 756 1
* 416 56
= 4713 4714
all 4715
spec 83 437 597
spec 4716 5 4717
spec 4712 119 4718
subst 4709 4702 4677 4719 4707
subst 4682 4702 4695 4708 4720
subst 4682 4695 4683 4701 4721
subst 4682 4683 4658 4693 4722
refl 4678
law 4724
subst 4681 4677 4658 4723 4725
* 4540 1
* 119 4686
= 4727 4728
spec 4005 437 4006
spec 4729 2818 4730
subst 4657 4678 4659 4726 4731
subst 4657 4659 4554 4676 4732
refl 4653
law 4734
subst 4656 4652 4554 4733 4735
* 4637 1
* 5 4727
= 4737 4738
spec 82 2066 1836
spec 4739 2818 4740
subst 4651 4653 4555 4736 4741
refl 4648
law 4743
subst 4650 4642 4555 4742 4744
+ 1 4645
= 4646 4746
= 4644 1
* 4630 2818
* 1 4749
* 4635 2049
* 5 4751
= 4752 56
= 4751 1
* 5 4544
* 17 4755
* 17 4573
* 104 4757
= 4758 1
* 490 4544
spec 1767 4544 1773
* 66 4544
* 443 4573
* 1 4573
= 4763 4764
refl 4762
law 4766
subst 4765 66 490 1782 4767
= 1 4763
spec 1789 4544 1795
subst 4769 4762 4756 4770 4767
subst 4759 4762 4760 4768 4771
subst 4759 4760 4546 4761 4772
* 416 2818
* 17 4774
* 422 2049
* 104 4776
= 4777 319
= 4776 1
* 5 1625
* 17 423
= 4781 67
* 422 1
* 1 422
= 4783 4784
spec 63 416 597
spec 4785 119 4786
refl 4780
law 4788
subst 4782 1625 4544 4787 4789
* 5 416
* 4791 119
* 17 422
* 4793 1
* 17 4783
= 4794 4795
spec 1771 416 1772
spec 4796 119 4797
* 756 119
* 430 240
= 4800 2194
spec 4785 5 4786
refl 4799
law 4803
subst 4801 756 4791 4802 4804
= 1 4800
* 430 1
* 422 67
= 4807 4808
* 859 1
* 420 56
= 4810 4811
all 4812
spec 83 416 597
spec 4813 5 4814
spec 4809 119 4815
subst 4806 4799 4774 4816 4804
subst 4779 4799 4792 4805 4817
subst 4779 4792 4780 4798 4818
subst 4779 4780 4755 4790 4819
refl 4775
law 4821
subst 4778 4774 4755 4820 4822
* 4635 1
* 104 4783
= 4824 4825
spec 1793 416 1794
spec 4826 2818 4827
subst 4754 4775 4756 4823 4828
subst 4754 4756 4546 4773 4829
refl 4750
law 4831
subst 4753 4749 4546 4830 4832
* 4636 1
* 5 4824
= 4834 4835
spec 82 4630 1836
spec 4836 2818 4837
subst 4748 4750 4547 4833 4838
refl 4643
law 4840
subst 4747 4641 4547 4839 4841
subst 4647 4648 4562 4745 4842
* 4638 1
+ 4834 4737
= 4844 4845
* 119 420
* 17 4847
+ 4848 5
* 4849 1
* 4848 1
+ 4851 56
= 4850 4852
all 4853
spec 77 4631 597
spec 4854 4632 4855
spec 4846 2818 4856
subst 4640 4643 4562 4843 4857
* 4633 244
* 4638 384
= 4860 4844
refl 4859
law 4862
subst 4861 244 2818 2840 4863
= 4471 2983
= 4470 1
+ 4630 2066
* 4867 1
+ 4635 4540
* 4869 5
= 4870 1
* 4630 1
+ 4872 2287
* 4635 5
* 4540 5
+ 4874 4875
= 4876 1
+ 4631 2287
+ 4636 4875
+ 4636 1
= 4879 4880
= 4875 1
* 1 437
* 104 4883
* 5 445
* 119 4885
= 4886 1
* 1779 437
* 2818 1
* 5 317
= 4889 4890
spec 82 104 1836
spec 4891 437 4892
* 319 437
* 244 445
= 4895 4687
spec 1803 1 1804
refl 4894
law 4898
subst 4896 319 1779 4897 4899
= 1 4895
spec 4005 1 4006
spec 1792 437 4902
subst 4901 4894 4884 4903 4899
subst 4887 4894 4888 4900 4904
subst 4887 4888 4632 4893 4905
* 437 1
* 104 4907
* 119 698
= 4909 317
spec 4688 1 4689
refl 4908
law 4912
subst 4910 4907 4883 4911 4913
spec 4729 1 4730
subst 4882 4908 4884 4914 4915
subst 4882 4884 4632 4906 4916
refl 4878
law 4918
subst 4881 2287 4632 4917 4919
+ 1 4875
= 4876 4921
= 4874 1
* 1 416
* 17 4924
* 5 422
* 104 4926
= 4927 1
* 1858 416
spec 2202 416 2203
* 67 416
* 140 422
= 4932 4784
refl 4931
law 4934
subst 4933 67 1858 2208 4935
= 1 4932
spec 1770 416 2213
subst 4937 4931 4925 4938 4935
subst 4928 4931 4929 4936 4939
subst 4928 4929 4631 4930 4940
* 416 1
* 17 4942
* 104 813
= 4944 319
spec 4785 1 4786
refl 4943
law 4947
subst 4945 4942 4924 4946 4948
spec 4826 1 4827
subst 4923 4943 4925 4949 4950
subst 4923 4925 4631 4941 4951
refl 4873
law 4953
subst 4922 4872 4631 4952 4954
subst 4877 4878 4633 4920 4955
* 4869 1
+ 4824 4727
= 4957 4958
+ 4847 5
* 4960 1
* 4847 1
+ 4962 56
= 4961 4963
all 4964
spec 77 4630 597
spec 4965 2066 4966
spec 4959 1 4967
subst 4871 4873 4633 4956 4968
= 4470 61
= 3193 1
+ 4630 453
+ 4635 635
+ 4635 1
= 4973 4974
spec 4688 104 4689
refl 4972
law 4977
subst 4975 453 2066 4976 4978
+ 1 635
= 3193 4980
spec 4785 17 4786
refl 454
law 4983
subst 4981 452 4630 4982 4984
subst 4971 4972 4867 4979 4985
refl 455
law 4987
subst 4970 454 4867 4986 4988
subst 4866 4868 4633 4969 4989
refl 4459
law 4991
subst 4865 455 4633 4990 4992
subst 4629 4859 4634 4864 4993
subst 4629 4634 4562 4858 4994
refl 4626
law 4996
subst 4628 4459 4562 4995 4997
+ 1 4471
= 4472 4999
= 4304 1
+ 4541 4549
* 5002 61
+ 4565 4569
* 5004 490
= 5005 1
* 4541 61
* 4549 61
+ 5007 5008
* 4565 490
* 4569 490
+ 5010 5011
= 5012 1
+ 4543 5008
+ 4567 5011
= 5015 4588
= 5011 1
* 5 4548
* 1 5018
* 104 5019
* 17 4568
* 5 5021
* 119 5022
= 5023 1
* 104 5018
* 1 5025
* 119 5021
* 5 5027
= 5028 56
= 5027 1
* 1760 4548
spec 2109 4548 2110
* 140 4548
* 138 4568
* 1 4568
= 5034 5035
refl 5033
law 5037
subst 5036 140 1760 1805 5038
= 1 5034
spec 4001 4548 4007
subst 5040 5033 5025 5041 5038
subst 5030 5033 5031 5039 5042
subst 5030 5031 4550 5032 5043
refl 5026
law 5045
subst 5029 5025 4550 5044 5046
* 1779 5018
spec 4891 5018 4892
* 319 5018
* 244 5021
* 1 5021
= 5051 5052
refl 5050
law 5054
subst 5053 319 1779 4897 5055
= 1 5051
spec 1792 5018 4902
subst 5057 5050 5020 5058 5055
subst 5024 5050 5048 5056 5059
subst 5024 5048 5026 5049 5060
subst 5024 5026 4551 5047 5061
* 4548 61
* 104 5063
* 4568 490
* 119 5065
= 5066 317
= 5065 1
* 1 1742
* 119 5069
* 5 1847
* 240 5071
= 5072 1
* 119 1742
* 1 5074
* 240 1847
* 5 5076
= 5077 56
= 5076 1
* 2818 356
spec 2973 356 2974
* 244 356
* 384 437
= 5083 4883
refl 5082
law 5085
subst 5084 244 2818 2840 5086
= 1 5083
spec 4154 356 4160
subst 5088 5082 5074 5089 5086
subst 5079 5082 5080 5087 5090
subst 5079 5080 5018 5081 5091
refl 5075
law 5093
subst 5078 5074 5018 5092 5094
* 1777 1742
* 3739 1
* 5 2218
= 5097 5098
spec 82 119 1836
spec 5099 1742 5100
* 317 1742
* 241 1847
* 1 1847
= 5103 5104
spec 2838 1 2839
refl 5102
law 5107
subst 5105 317 1777 5106 5108
= 1 5103
spec 4158 1 4159
spec 4004 1742 5111
subst 5110 5102 5070 5112 5108
subst 5073 5102 5096 5109 5113
subst 5073 5096 5075 5101 5114
subst 5073 5075 5019 5095 5115
* 356 61
* 119 5117
* 240 3617
= 5119 2218
= 3617 1
* 1 370
* 5 759
= 5123 56
= 4907 4883
spec 63 356 597
spec 5125 5 5126
refl 5122
law 5128
subst 5124 370 1742 5127 5129
* 1826 5
* 4694 1
* 5 4907
= 5132 5133
spec 82 356 1836
spec 5134 5 5135
* 1825 5
* 641 17
= 5138 1858
spec 5125 1 5126
refl 5137
law 5141
subst 5139 1825 1826 5140 5142
= 1 5138
* 641 1
* 437 56
= 5145 5146
* 698 1
* 445 56
= 5148 5149
all 5150
spec 83 356 597
spec 5151 1 5152
spec 5147 5 5153
subst 5144 5137 5117 5154 5142
subst 5121 5137 5131 5143 5155
subst 5121 5131 5122 5136 5156
subst 5121 5122 5069 5130 5157
refl 5118
law 5159
subst 5120 5117 5069 5158 5160
* 4568 1
* 240 4907
= 5162 5163
spec 4158 356 4159
spec 5164 61 5165
subst 5068 5118 5070 5161 5166
subst 5068 5070 5019 5116 5167
refl 5064
law 5169
subst 5067 5063 5019 5168 5170
* 4569 1
* 119 5162
= 5172 5173
spec 4005 4548 4006
spec 5174 61 5175
subst 5017 5064 5020 5171 5176
subst 5017 5020 4551 5062 5177
refl 5014
law 5179
subst 5016 5008 4551 5178 5180
+ 1 5011
= 5012 5182
= 5010 1
* 1 4637
* 17 5185
* 17 4564
* 5 5187
* 104 5188
= 5189 1
* 17 4637
* 1 5191
* 104 5187
* 5 5193
= 5194 56
= 5193 1
* 490 4540
spec 1767 4540 1773
* 66 4540
* 443 4564
* 1 4564
= 5200 5201
refl 5199
law 5203
subst 5202 66 490 1782 5204
= 1 5200
spec 1789 4540 1795
subst 5206 5199 5191 5207 5204
subst 5196 5199 5197 5205 5208
subst 5196 5197 4542 5198 5209
refl 5192
law 5211
subst 5195 5191 4542 5210 5212
* 1858 4637
spec 2202 4637 2203
* 67 4637
* 140 5187
* 1 5187
= 5217 5218
refl 5216
law 5220
subst 5219 67 1858 2208 5221
= 1 5217
spec 1770 4637 2213
subst 5223 5216 5186 5224 5221
subst 5190 5216 5214 5222 5225
subst 5190 5214 5192 5215 5226
subst 5190 5192 4543 5213 5227
* 4540 61
* 17 5229
* 4564 490
* 104 5231
= 5232 319
= 5231 1
* 1 4885
* 119 5235
* 5 4630
* 240 5237
= 5238 1
* 1 4886
* 240 4630
* 5 5241
= 5242 56
= 5241 1
* 2818 445
spec 2973 445 2974
* 384 416
= 5247 4924
refl 4895
law 5249
subst 5248 244 2818 2840 5250
= 1 5247
spec 4154 445 4160
subst 5252 4895 4886 5253 5250
subst 5244 4895 5245 5251 5254
subst 5244 5245 4637 5246 5255
refl 5240
law 5257
subst 5243 4886 4637 5256 5258
* 1777 4885
spec 5099 4885 5100
* 317 4885
* 241 4630
= 5263 4631
refl 5262
law 5265
subst 5264 317 1777 5106 5266
= 1 5263
spec 4004 4885 5111
subst 5268 5262 5236 5269 5266
subst 5239 5262 5260 5267 5270
subst 5239 5260 5240 5261 5271
subst 5239 5240 5185 5259 5272
* 445 61
* 119 5274
* 240 3634
= 5276 2218
= 3634 1
* 1 698
* 5 452
= 5280 56
= 4942 4924
spec 63 445 597
spec 5282 5 5283
refl 5279
law 5285
subst 5281 698 4885 5284 5286
* 4687 5
* 4791 1
* 5 4942
= 5289 5290
spec 82 445 1836
spec 5291 5 5292
* 4686 5
* 756 17
= 5295 1858
spec 5282 1 5283
refl 5294
law 5298
subst 5296 4686 4687 5297 5299
= 1 5295
* 813 1
* 422 56
= 5302 5303
all 5304
spec 83 445 597
spec 5305 1 5306
spec 4715 5 5307
subst 5301 5294 5274 5308 5299
subst 5278 5294 5288 5300 5309
subst 5278 5288 5279 5293 5310
subst 5278 5279 5235 5287 5311
refl 5275
law 5313
subst 5277 5274 5235 5312 5314
* 4564 1
* 240 4942
= 5316 5317
spec 4158 445 4159
spec 5318 61 5319
subst 5234 5275 5236 5315 5320
subst 5234 5236 5185 5273 5321
refl 5230
law 5323
subst 5233 5229 5185 5322 5324
* 4565 1
* 104 5316
= 5326 5327
spec 1793 4540 1794
spec 5328 61 5329
subst 5184 5230 5186 5325 5330
subst 5184 5186 4543 5228 5331
refl 5009
law 5333
subst 5183 5007 4543 5332 5334
subst 5013 5014 4561 5181 5335
* 5004 1
+ 5326 5172
= 5337 5338
+ 4614 5
* 5340 1
* 4614 1
+ 5342 56
= 5341 5343
all 5344
spec 77 4541 597
spec 5345 4549 5346
spec 5339 61 5347
subst 5006 5009 4561 5336 5348
* 5002 56
* 5004 66
= 5351 5337
refl 5350
law 5353
subst 5352 56 61 2255 5354
* 1 66
= 4304 5356
= 4303 1
+ 4696 2783
* 5359 119
* 104 416
+ 5361 4552
* 5362 240
= 5363 1
* 4696 119
* 2783 119
+ 5365 5366
* 5361 240
* 4552 240
+ 5368 5369
= 5370 1
+ 4541 5366
+ 4565 5369
+ 4565 1
= 5373 5374
= 5369 1
* 104 431
* 119 616
= 5378 317
spec 5125 119 5126
refl 5377
law 5381
subst 5379 431 4548 5380 5382
* 4552 1
* 119 4907
= 5384 5385
spec 4005 356 4006
spec 5386 119 5387
subst 5376 5377 4549 5383 5388
refl 5372
law 5390
subst 5375 5366 4549 5389 5391
+ 1 5369
= 5370 5393
= 5368 1
* 17 635
* 104 417
= 5397 319
spec 5282 119 5283
refl 5396
law 5400
subst 5398 635 4540 5399 5401
* 5361 1
* 104 4942
= 5403 5404
spec 1793 445 1794
spec 5405 119 5406
subst 5395 5396 4541 5402 5407
refl 5367
law 5409
subst 5394 5365 4541 5408 5410
subst 5371 5372 5002 5392 5411
* 5362 1
+ 5403 5384
= 5413 5414
* 119 422
+ 5416 5
* 5417 1
* 5416 1
+ 5419 56
= 5418 5420
all 5421
spec 77 4696 597
spec 5422 2783 5423
spec 5415 119 5424
subst 5364 5367 5002 5412 5425
= 4303 2194
= 3189 1
+ 4696 447
+ 5361 438
+ 5361 1
= 5430 5431
spec 5125 104 5126
refl 5429
law 5434
subst 5432 447 2783 5433 5435
+ 1 438
= 3189 5437
spec 5282 17 5283
refl 448
law 5440
subst 5438 446 4696 5439 5441
subst 5428 5429 5359 5436 5442
refl 4318
law 5444
subst 5427 448 5359 5443 5445
subst 5358 5360 5002 5426 5446
refl 4319
law 5448
subst 5357 4318 5002 5447 5449
subst 5001 5350 5003 5355 5450
subst 5001 5003 4561 5349 5451
refl 4465
law 5453
subst 5000 4319 4561 5452 5454
subst 4560 4626 4563 4998 5455
subst 4560 4563 4558 4625 5456
subst 4559 4465 4558 5457 5454
+ 4562 4561
+ 4581 4572
= 5460 1
+ 4543 4556
+ 4547 5462
+ 4576 4588
+ 4567 4590
= 5464 5465
* 273 420
* 119 5467
* 104 5468
* 17 5469
+ 5470 8
+ 5470 1
+ 5 5472
= 5471 5473
all 5474
spec 34 4547 597
spec 5475 4543 5476
spec 5466 4556 5477
+ 4555 4561
+ 4547 5479
+ 4580 4572
+ 4576 5481
= 5482 4590
= 5481 1
+ 4555 4551
+ 4543 5485
+ 4580 4571
+ 4567 5487
= 5488 4588
+ 4580 1
+ 1 4580
= 5490 5491
spec 15 4555 597
spec 5492 4551 5493
refl 5486
law 5495
subst 5489 5485 4556 5494 5496
+ 4580 4588
+ 4567 5490
= 5498 5499
* 273 416
* 240 5501
* 104 5502
* 17 5503
+ 5504 8
+ 5504 1
+ 5 5506
= 5505 5507
all 5508
spec 34 4555 597
spec 5509 4543 5510
spec 5500 4551 5511
subst 5484 5486 5462 5497 5512
refl 5480
law 5514
subst 5483 5479 5462 5513 5515
+ 4581 1
+ 4576 5490
= 5517 5518
+ 5470 5
+ 5520 1
= 5521 5471
all 5522
spec 23 4547 597
spec 5523 4555 5524
spec 5519 4561 5525
subst 5461 5480 5463 5516 5526
subst 5461 5463 4558 5478 5527
+ 4562 4461
+ 4581 4468
= 5530 5517
= 4468 1
* 1 4696
* 1 2783
+ 5533 5534
* 5535 2818
* 5 5361
+ 5537 4658
* 5538 2049
= 5539 1
* 5533 2818
* 5534 2818
+ 5541 5542
* 5537 2049
* 4658 2049
+ 5544 5545
= 5546 1
+ 4543 5542
+ 4567 5545
= 5549 4588
= 5545 1
* 2783 2818
* 1 5552
* 4552 2049
* 5 5554
= 5555 56
= 5554 1
* 356 2818
* 104 5558
* 437 2049
* 119 5560
= 5561 317
= 5560 1
* 5 431
* 17 616
= 5565 67
refl 5564
law 5567
subst 5566 431 4548 5380 5568
* 1742 119
* 17 4907
= 1850 5571
spec 1771 356 1772
spec 5572 119 5573
* 370 119
* 759 240
= 5576 2194
refl 5575
law 5578
subst 5577 370 1742 5127 5579
= 1 5576
* 759 1
* 437 67
= 5582 5583
spec 5151 5 5152
spec 5584 119 5585
subst 5581 5575 5558 5586 5579
subst 5563 5575 5570 5580 5587
subst 5563 5570 5564 5574 5588
subst 5563 5564 5018 5569 5589
refl 5559
law 5591
subst 5562 5558 5018 5590 5592
spec 5386 2818 5387
subst 5557 5559 5025 5593 5594
subst 5557 5025 4550 5044 5595
refl 5553
law 5597
subst 5556 5552 4550 5596 5598
* 4658 1
* 5 5384
= 5600 5601
spec 82 2783 1836
spec 5602 2818 5603
subst 5551 5553 4551 5599 5604
refl 5548
law 5606
subst 5550 5542 4551 5605 5607
+ 1 5545
= 5546 5609
= 5544 1
* 4696 2818
* 1 5612
* 5361 2049
* 5 5614
= 5615 56
= 5614 1
* 445 2818
* 17 5618
* 416 2049
* 104 5620
= 5621 319
= 5620 1
* 5 635
* 17 417
= 5625 67
refl 5624
law 5627
subst 5626 635 4540 5399 5628
* 4885 119
= 4872 4943
spec 1771 445 1772
spec 5631 119 5632
* 698 119
* 452 240
= 5635 2194
refl 5634
law 5637
subst 5636 698 4885 5284 5638
= 1 5635
* 452 1
* 416 67
= 5641 5642
spec 5305 5 5306
spec 5643 119 5644
subst 5640 5634 5618 5645 5638
subst 5623 5634 5630 5639 5646
subst 5623 5630 5624 5633 5647
subst 5623 5624 4637 5629 5648
refl 5619
law 5650
subst 5622 5618 4637 5649 5651
spec 5405 2818 5406
subst 5617 5619 5191 5652 5653
subst 5617 5191 4542 5210 5654
refl 5613
law 5656
subst 5616 5612 4542 5655 5657
* 5537 1
* 5 5403
= 5659 5660
spec 82 4696 1836
spec 5661 2818 5662
subst 5611 5613 4543 5658 5663
refl 5543
law 5665
subst 5610 5541 4543 5664 5666
subst 5547 5548 4561 5608 5667
* 5538 1
+ 5659 5600
= 5669 5670
* 17 5416
+ 5672 5
* 5673 1
* 5672 1
+ 5675 56
= 5674 5676
all 5677
spec 77 5533 597
spec 5678 5534 5679
spec 5671 2818 5680
subst 5540 5543 4561 5668 5681
* 5535 244
* 5538 384
= 5684 5669
refl 5683
law 5686
subst 5685 244 2818 2840 5687
= 4468 2983
= 4467 1
* 5359 1
* 5362 5
= 5692 1
+ 4697 3090
* 5361 5
* 4552 5
+ 5695 5696
= 5697 1
+ 5533 3090
+ 5537 5696
+ 5537 1
= 5700 5701
= 5696 1
* 104 1826
* 119 4694
= 5705 1
* 1779 356
spec 4891 356 4892
* 319 356
* 244 437
= 5710 4883
refl 5709
law 5712
subst 5711 319 1779 4897 5713
= 1 5710
spec 1792 356 4902
subst 5715 5709 5704 5716 5713
subst 5706 5709 5707 5714 5717
subst 5706 5707 5534 5708 5718
* 104 1825
* 119 641
= 5721 317
refl 5720
law 5723
subst 5722 1825 1826 5140 5724
spec 5386 1 5387
subst 5703 5720 5704 5725 5726
subst 5703 5704 5534 5719 5727
refl 5699
law 5729
subst 5702 3090 5534 5728 5730
+ 1 5696
= 5697 5732
= 5695 1
* 17 4687
* 104 4791
= 5736 1
* 1858 445
spec 2202 445 2203
* 67 445
* 140 416
= 5741 4924
refl 5740
law 5743
subst 5742 67 1858 2208 5744
= 1 5741
spec 1770 445 2213
subst 5746 5740 5735 5747 5744
subst 5737 5740 5738 5745 5748
subst 5737 5738 5533 5739 5749
* 104 756
= 5751 319
refl 4698
law 5753
subst 5752 4686 4687 5297 5754
spec 5405 1 5406
subst 5734 4698 5735 5755 5756
subst 5734 5735 5533 5750 5757
refl 5694
law 5759
subst 5733 4697 5533 5758 5760
subst 5698 5699 5535 5731 5761
spec 5415 1 5424
subst 5693 5694 5535 5762 5763
= 4467 61
refl 449
law 5766
subst 5765 448 5359 5443 5767
subst 5690 5691 5535 5764 5768
refl 4461
law 5770
subst 5689 449 5535 5769 5771
subst 5532 5683 5536 5688 5772
subst 5532 5536 4561 5682 5773
refl 5529
law 5775
subst 5531 4461 4561 5774 5776
+ 1 4468
= 4469 5778
= 4308 1
+ 4545 4553
* 5781 61
+ 4574 4578
* 5783 490
= 5784 1
* 4545 61
* 4553 61
+ 5786 5787
* 4574 490
* 4578 490
+ 5789 5790
= 5791 1
+ 4547 5787
+ 4576 5790
= 5794 4590
= 5790 1
* 1 4658
* 104 5797
* 5 4660
* 119 5799
= 5800 1
* 1 4659
* 5 4661
= 5803 56
refl 5802
law 5805
subst 5804 4659 4554 4676 5806
* 1779 4658
spec 4891 4658 4892
* 319 4658
* 244 4660
* 1 4660
= 5811 5812
refl 5810
law 5814
subst 5813 319 1779 4897 5815
= 1 5811
spec 1792 4658 4902
subst 5817 5810 5798 5818 5815
subst 5801 5810 5808 5816 5819
subst 5801 5808 5802 5809 5820
subst 5801 5802 4555 5807 5821
* 4552 61
* 104 5823
* 4577 490
* 119 5825
= 5826 317
= 5825 1
* 1 4694
* 119 5829
* 5 4696
* 240 5831
= 5832 1
* 1 5705
* 240 4696
* 5 5835
= 5836 56
= 5835 1
* 2818 437
spec 2973 437 2974
* 384 445
= 5841 4687
refl 5710
law 5843
subst 5842 244 2818 2840 5844
= 1 5841
spec 4154 437 4160
subst 5846 5710 5705 5847 5844
subst 5838 5710 5839 5845 5848
subst 5838 5839 4658 5840 5849
refl 5834
law 5851
subst 5837 5705 4658 5850 5852
* 1777 4694
spec 5099 4694 5100
* 317 4694
* 241 4696
= 5857 5533
refl 5856
law 5859
subst 5858 317 1777 5106 5860
= 1 5857
spec 4004 4694 5111
subst 5862 5856 5830 5863 5860
subst 5833 5856 5854 5861 5864
subst 5833 5854 5834 5855 5865
subst 5833 5834 5797 5853 5866
* 437 61
* 119 5868
* 240 3613
= 5870 2218
= 3613 1
* 1 641
* 5 446
= 5874 56
refl 5873
law 5876
subst 5875 641 4694 4705 5877
* 4883 5
* 4885 1
* 5 4686
= 5880 5881
spec 82 437 1836
spec 5882 5 5883
* 4907 5
* 698 17
= 5886 1858
refl 5885
law 5888
subst 5887 4907 4883 4911 5889
= 1 5886
spec 4716 1 4717
spec 5150 5 5892
subst 5891 5885 5868 5893 5889
subst 5872 5885 5879 5890 5894
subst 5872 5879 5873 5884 5895
subst 5872 5873 5829 5878 5896
refl 5869
law 5898
subst 5871 5868 5829 5897 5899
* 4577 1
* 240 4686
= 5901 5902
spec 4158 437 4159
spec 5903 61 5904
subst 5828 5869 5830 5900 5905
subst 5828 5830 5797 5867 5906
refl 5824
law 5908
subst 5827 5823 5797 5907 5909
* 4578 1
* 119 5901
= 5911 5912
spec 4005 4552 4006
spec 5913 61 5914
subst 5796 5824 5798 5910 5915
subst 5796 5798 4555 5822 5916
refl 5793
law 5918
subst 5795 5787 4555 5917 5919
+ 1 5790
= 5791 5921
= 5789 1
* 1 4755
* 17 5924
* 5 4757
* 104 5926
= 5927 1
* 1 4756
* 5 4758
= 5930 56
refl 5929
law 5932
subst 5931 4756 4546 4773 5933
* 1858 4755
spec 2202 4755 2203
* 67 4755
* 140 4757
* 1 4757
= 5938 5939
refl 5937
law 5941
subst 5940 67 1858 2208 5942
= 1 5938
spec 1770 4755 2213
subst 5944 5937 5925 5945 5942
subst 5928 5937 5935 5943 5946
subst 5928 5935 5929 5936 5947
subst 5928 5929 4547 5934 5948
* 4544 61
* 17 5950
* 4573 490
* 104 5952
= 5953 319
= 5952 1
* 1 4791
* 119 5956
* 5 4793
* 240 5958
= 5959 1
* 119 4791
* 1 5961
* 240 4793
* 5 5963
= 5964 56
= 5963 1
* 2818 416
spec 2973 416 2974
* 244 416
* 384 422
= 5970 4784
refl 5969
law 5972
subst 5971 244 2818 2840 5973
= 1 5970
spec 4154 416 4160
subst 5975 5969 5961 5976 5973
subst 5966 5969 5967 5974 5977
subst 5966 5967 4755 5968 5978
refl 5962
law 5980
subst 5965 5961 4755 5979 5981
* 1777 4791
spec 5099 4791 5100
* 317 4791
* 241 4793
* 1 4793
= 5986 5987
refl 5985
law 5989
subst 5988 317 1777 5106 5990
= 1 5986
spec 4004 4791 5111
subst 5992 5985 5957 5993 5990
subst 5960 5985 5983 5991 5994
subst 5960 5983 5962 5984 5995
subst 5960 5962 5924 5982 5996
* 416 61
* 119 5998
* 422 490
* 240 6000
= 6001 2218
= 6000 1
* 1 756
* 5 430
= 6005 56
refl 6004
law 6007
subst 6006 756 4791 4802 6008
* 4924 5
* 4926 1
* 5 4783
= 6011 6012
spec 82 416 1836
spec 6013 5 6014
* 4942 5
* 813 17
= 6017 1858
refl 6016
law 6019
subst 6018 4942 4924 4946 6020
= 1 6017
spec 4813 1 4814
spec 5304 5 6023
subst 6022 6016 5998 6024 6020
subst 6003 6016 6010 6021 6025
subst 6003 6010 6004 6015 6026
subst 6003 6004 5956 6009 6027
refl 5999
law 6029
subst 6002 5998 5956 6028 6030
* 4573 1
* 240 4783
= 6032 6033
spec 4158 416 4159
spec 6034 61 6035
subst 5955 5999 5957 6031 6036
subst 5955 5957 5924 5997 6037
refl 5951
law 6039
subst 5954 5950 5924 6038 6040
* 4574 1
* 104 6032
= 6042 6043
spec 1793 4544 1794
spec 6044 61 6045
subst 5923 5951 5925 6041 6046
subst 5923 5925 4547 5949 6047
refl 5788
law 6049
subst 5922 5786 4547 6048 6050
subst 5792 5793 4562 5920 6051
* 5783 1
+ 6042 5911
= 6053 6054
+ 5468 5
* 6056 1
* 5468 1
+ 6058 56
= 6057 6059
all 6060
spec 77 4545 597
spec 6061 4553 6062
spec 6055 61 6063
subst 5785 5788 4562 6052 6064
* 5781 56
* 5783 66
= 6067 6053
refl 6066
law 6069
subst 6068 56 61 2255 6070
= 4308 5356
= 4307 1
* 4867 119
* 4869 240
= 6075 1
* 4630 119
* 2066 119
+ 6077 6078
* 4635 240
* 4540 240
+ 6080 6081
= 6082 1
+ 4545 6078
+ 4574 6081
+ 4574 1
= 6085 6086
= 6081 1
* 104 438
* 119 622
= 6090 317
refl 6089
law 6092
subst 6091 438 4552 4690 6093
spec 4729 119 4730
subst 6088 6089 4553 6094 6095
refl 6084
law 6097
subst 6087 6078 4553 6096 6098
+ 1 6081
= 6082 6100
= 6080 1
* 17 1625
* 104 423
= 6104 319
refl 6103
law 6106
subst 6105 1625 4544 4787 6107
spec 4826 119 4827
subst 6102 6103 4545 6108 6109
refl 6079
law 6111
subst 6101 6077 4545 6110 6112
subst 6083 6084 5781 6099 6113
spec 4959 119 4967
subst 6076 6079 5781 6114 6115
= 4307 2194
refl 4314
law 6118
subst 6117 454 4867 4986 6119
subst 6073 6074 5781 6116 6120
refl 4315
law 6122
subst 6072 4314 5781 6121 6123
subst 5780 6066 5782 6071 6124
subst 5780 5782 4562 6065 6125
refl 4464
law 6127
subst 5779 4315 4562 6126 6128
subst 4539 5529 5459 5777 6129
subst 4539 5459 4558 5528 6130
subst 4539 4558 4465 5458 6131
mp 4466 4538 6132
* 444 244
+ 6134 4316
* 451 244
+ 6136 4320
= 6135 6137
+ 4459 6136
+ 4461 6134
= 6139 6140
* 3192 384
+ 4471 6142
* 3188 384
+ 4468 6144
= 6143 6145
+ 6144 1
+ 6142 4228
= 6147 6148
imp 6149 4476
imp 6146 6150
* 3218 358
+ 4483 6152
* 3214 358
+ 4480 6154
= 6153 6155
+ 6154 1
+ 6152 5
= 6157 6158
imp 6159 4488
imp 6156 6160
all 6161
+ 4494 17
* 4356 104
* 6164 1296
* 356 1334
* 6166 1296
+ 6165 6167
= 6163 6168
+ 6167 1
= 6170 18
+ 6165 5
= 4497 6172
imp 6171 6173
imp 6169 6174
all 6175
all 6176
* 4388 119
* 6178 1325
+ 6179 17
* 4507 119
* 6181 1325
+ 6182 104
= 6180 6183
+ 6179 1
+ 6182 5
= 6185 6186
imp 272 6187
imp 6184 6188
all 6189
all 6190
all 6191
* 4520 240
* 6193 2597
+ 6194 17
= 6195 252
+ 6194 1
= 6197 297
imp 272 6198
imp 6196 6199
all 6200
all 6201
all 6202
all 6203
spec 305 4459 597
spec 6204 4461 6205
spec 6192 6134 6206
spec 6177 6136 6207
spec 6162 4320 6208
spec 6151 4316 6209
+ 6134 4461
+ 6136 4459
= 6211 6212
+ 6142 4471
= 6147 6214
+ 1 6144
= 6143 6216
imp 6215 6217
+ 5 6152
+ 1 6154
= 6219 6220
imp 6159 6221
all 6222
+ 1 6167
= 307 6224
imp 6171 6225
all 6226
all 6227
spec 313 6134 597
spec 6228 6136 6229
spec 6223 4459 6230
spec 6218 4461 6231
+ 3188 4467
+ 3192 4470
= 6233 6234
* 3188 1
* 4467 1
+ 6236 6237
* 3192 1
* 4470 1
+ 6239 6240
= 6238 6241
imp 6235 6242
+ 3214 5
+ 3218 4482
= 6244 6245
* 3214 1
+ 6247 56
* 3218 1
* 4482 1
+ 6249 6250
= 6248 6251
imp 6246 6252
all 6253
+ 6166 5
* 361 1334
+ 6256 17
= 6255 6257
* 6166 1
+ 6259 56
* 6256 1
+ 6261 67
= 6260 6262
imp 6258 6263
all 6264
all 6265
* 437 4352
+ 6267 5
= 6268 315
* 6267 1
+ 6270 56
= 6271 320
imp 6269 6272
all 6273
all 6274
all 6275
spec 326 444 597
spec 6276 451 6277
spec 6266 455 6278
spec 6254 449 6279
spec 6243 244 6280
mp 457 6281 597
mp 6213 6232 6282
mp 6141 6210 6283
+ 6144 4224
= 6285 1
* 17 2350
* 5 6287
* 17 2767
* 5 6289
+ 6288 6290
= 1 6148
= 6148 1
+ 6288 4320
* 240 273
* 119 6295
* 104 6296
* 17 6297
+ 6298 4228
+ 6298 1
= 6299 6300
= 4228 1
* 2196 2323
* 731 2350
= 6304 1
* 273 2323
* 5 6306
* 363 2350
* 17 6308
= 6309 67
= 6308 1
* 17 634
* 104 693
= 6313 319
= 693 1
* 104 1314
* 119 1337
= 6317 317
spec 2123 119 2124
refl 6316
law 6320
subst 6318 1314 674 6319 6321
* 2059 119
* 119 1664
= 2431 6324
spec 4005 273 4006
spec 6325 119 6326
* 358 119
* 1296 240
= 6329 2194
spec 2123 104 2124
refl 6328
law 6332
subst 6330 358 2059 6331 6333
= 1 6329
* 1296 1
* 363 317
= 6336 6337
* 379 1
* 361 56
= 6339 6340
all 6341
spec 83 273 597
spec 6342 104 6343
spec 6338 119 6344
subst 6335 6328 634 6345 6333
subst 6315 6328 6323 6334 6346
subst 6315 6323 6316 6327 6347
subst 6315 6316 2767 6322 6348
refl 6312
law 6350
subst 6314 634 2767 6349 6351
* 745 628
spec 2411 628 2412
* 458 628
* 364 687
* 1 687
= 6356 6357
refl 6355
law 6359
subst 6358 458 745 2125 6360
= 1 6356
* 364 1
* 363 319
= 6363 6364
spec 6342 17 6343
spec 6365 628 6366
subst 6362 6355 6306 6367 6360
subst 6311 6355 6353 6361 6368
subst 6311 6353 6312 6354 6369
subst 6311 6312 6289 6352 6370
refl 6307
law 6372
subst 6310 6306 6289 6371 6373
* 17 1664
= 3004 6375
spec 1771 273 1772
spec 6376 2323 6377
subst 6305 6307 6290 6374 6378
* 2196 1575
* 731 1683
= 6381 3004
= 1683 1
* 687 104
= 6384 1
* 119 614
= 6386 1
* 528 119
spec 1811 119 1812
* 380 240
= 6390 2194
refl 1776
law 6392
subst 6391 443 528 1865 6393
= 1 6390
* 380 1
* 119 319
= 6396 6397
spec 4005 17 4006
spec 6398 119 6399
subst 6395 1776 1762 6400 6393
subst 6387 1776 6388 6394 6401
subst 6387 6388 2323 6389 6402
* 119 371
= 6404 317
refl 1801
law 6406
subst 6405 138 518 2892 6407
* 687 1
* 119 2218
= 6409 6410
spec 4005 119 4006
spec 6411 17 6412
subst 6385 1801 1762 6408 6413
subst 6385 1762 2323 6403 6414
= 1683 1779
spec 2838 104 2839
refl 1575
law 6418
subst 6416 380 628 6417 6419
subst 6383 1750 2323 6415 6420
refl 6380
law 6422
subst 6382 1575 2323 6421 6423
* 1 1683
= 4228 6425
spec 2123 5 2124
refl 4320
law 6428
subst 6426 374 2196 6427 6429
subst 6302 6380 6303 6424 6430
subst 6302 6303 6290 6379 6431
refl 6294
law 6433
subst 6301 4320 6290 6432 6434
+ 1 4228
= 6148 6436
= 6142 1
* 2740 2818
* 2767 2049
= 6440 1
* 5 2350
* 17 6442
* 17 6296
* 104 6444
= 6445 1
* 490 2350
spec 1767 2350 1773
* 66 2350
* 443 6296
* 1 6296
= 6450 6451
refl 6449
law 6453
subst 6452 66 490 1782 6454
= 1 6450
spec 1789 2350 1795
subst 6456 6449 6443 6457 6454
subst 6446 6449 6447 6455 6458
subst 6446 6447 6288 6448 6459
* 614 2818
* 17 6461
* 674 2049
* 104 6463
= 6464 319
= 6463 1
* 5 687
* 104 6467
* 17 6295
* 119 6469
= 6470 1
* 1760 687
spec 2109 687 2110
* 140 687
* 138 6295
* 1 6295
= 6475 6476
refl 6474
law 6478
subst 6477 140 1760 1805 6479
= 1 6475
spec 4001 687 4007
subst 6481 6474 6468 6482 6479
subst 6471 6474 6472 6480 6483
subst 6471 6472 6442 6473 6484
* 240 2818
* 104 6486
* 273 2049
* 119 6488
= 6489 317
= 6488 1
* 5 1311
* 17 1334
= 6493 67
spec 2222 119 2223
refl 6492
law 6496
subst 6494 1311 687 6495 6497
* 3739 119
= 2378 2403
spec 1771 240 1772
spec 6500 119 6501
* 241 119
* 458 240
= 6504 2194
spec 2222 5 2223
refl 6503
law 6507
subst 6505 241 3739 6506 6508
= 1 6504
* 458 1
* 273 67
= 6511 6512
* 383 1
* 363 56
= 6514 6515
all 6516
spec 83 240 597
spec 6517 5 6518
spec 6513 119 6519
subst 6510 6503 6486 6520 6508
subst 6491 6503 6499 6509 6521
subst 6491 6499 6492 6502 6522
subst 6491 6492 6467 6498 6523
refl 6487
law 6525
subst 6490 6486 6467 6524 6526
* 674 1
* 119 2036
= 6528 6529
spec 4005 240 4006
spec 6530 2818 6531
subst 6466 6487 6468 6527 6532
subst 6466 6468 6442 6485 6533
refl 6462
law 6535
subst 6465 6461 6442 6534 6536
* 2767 1
* 104 6528
= 6538 6539
spec 1793 614 1794
spec 6540 2818 6541
subst 6441 6462 6443 6537 6542
subst 6441 6443 6288 6460 6543
* 2740 244
* 2767 384
= 6546 6538
refl 6545
law 6548
subst 6547 244 2818 2840 6549
= 6142 2983
= 3192 1
= 634 1
= 6316 319
spec 2222 104 2223
refl 2968
law 6556
subst 6554 371 614 6555 6557
spec 2230 104 2231
= 6328 1777
refl 4146
law 6561
subst 6560 384 2049 2301 6562
= 1 6328
* 358 1
* 273 319
= 6565 6566
spec 6517 17 6518
spec 6567 104 6568
subst 6564 4146 533 6569 6562
subst 6553 4146 2960 6563 6570
subst 6553 2960 2968 6559 6571
subst 6553 2968 2740 6558 6572
= 3192 2036
refl 451
law 6575
subst 6574 443 528 1865 6576
subst 6552 533 2740 6573 6577
refl 6136
law 6579
subst 6551 451 2740 6578 6580
subst 6438 6545 6439 6550 6581
subst 6438 6439 6288 6544 6582
refl 6137
law 6584
subst 6437 6136 6288 6583 6585
subst 6293 6294 6291 6435 6586
subst 6292 6137 6291 6587 6585
+ 6290 6288
* 240 363
* 119 6590
* 104 6591
* 17 6592
+ 6593 1
+ 1 6593
= 6594 6595
spec 15 6290 597
spec 6596 6288 6597
+ 6290 4316
+ 6593 4224
= 6600 6594
= 4224 1
* 3739 2323
* 745 2350
= 6604 1
* 240 2323
* 5 6606
* 273 2350
* 17 6608
= 6609 67
= 6608 1
* 240 628
* 17 6612
* 273 687
* 104 6614
= 6615 319
= 6614 1
* 104 1311
* 119 1334
= 6619 317
refl 6618
law 6621
subst 6620 1311 687 6495 6622
* 614 119
spec 6530 119 6531
* 371 119
* 1314 240
= 6627 2194
refl 6626
law 6629
subst 6628 371 614 6555 6630
= 1 6627
* 1314 1
* 273 317
= 6633 6634
spec 6517 104 6518
spec 6635 119 6636
subst 6632 6626 6612 6637 6630
subst 6617 6626 6624 6631 6638
subst 6617 6624 6618 6625 6639
subst 6617 6618 2350 6623 6640
refl 6613
law 6642
subst 6616 6612 2350 6641 6643
* 2049 628
spec 2230 628 2231
* 384 628
* 358 687
= 6648 6357
refl 6647
law 6650
subst 6649 384 2049 2301 6651
= 1 6648
spec 6567 628 6568
subst 6653 6647 6606 6654 6651
subst 6611 6647 6645 6652 6655
subst 6611 6645 6613 6646 6656
subst 6611 6613 6287 6644 6657
refl 6607
law 6659
subst 6610 6606 6287 6658 6660
spec 6500 2323 6501
subst 6605 6607 6288 6661 6662
* 3739 1575
* 745 1683
= 6665 2378
refl 6664
law 6667
subst 6666 1575 2323 6421 6668
= 4224 6425
refl 4316
law 6671
subst 6670 241 3739 6506 6672
subst 6602 6664 6603 6669 6673
subst 6602 6603 6288 6663 6674
refl 6599
law 6676
subst 6601 4316 6288 6675 6677
+ 1 4224
= 6285 6679
= 6144 1
* 17 2059
* 6682 2818
* 104 2428
* 6684 2049
= 6685 1
* 5 2767
* 17 6687
* 17 6591
* 104 6689
= 6690 1
* 490 2767
spec 1767 2767 1773
* 66 2767
* 443 6591
* 1 6591
= 6695 6696
refl 6694
law 6698
subst 6697 66 490 1782 6699
= 1 6695
spec 1789 2767 1795
subst 6701 6694 6688 6702 6699
subst 6691 6694 6692 6700 6703
subst 6691 6692 6290 6693 6704
* 2059 2818
* 17 6706
* 2428 2049
* 104 6708
= 6709 319
= 6708 1
* 5 674
* 104 6712
* 17 6590
* 119 6714
= 6715 1
* 1760 674
spec 2109 674 2110
* 140 674
* 138 6590
* 1 6590
= 6720 6721
refl 6719
law 6723
subst 6722 140 1760 1805 6724
= 1 6720
spec 4001 674 4007
subst 6726 6719 6713 6727 6724
subst 6716 6719 6717 6725 6728
subst 6716 6717 6687 6718 6729
* 273 2818
* 104 6731
* 363 2049
* 119 6733
= 6734 317
= 6733 1
* 5 1314
* 17 1337
= 6738 67
refl 6737
law 6740
subst 6739 1314 674 6319 6741
* 2196 119
spec 6376 119 6377
* 374 119
* 461 240
= 6746 2194
refl 6745
law 6748
subst 6747 374 2196 6427 6749
= 1 6746
* 461 1
* 363 67
= 6752 6753
spec 6342 5 6343
spec 6754 119 6755
subst 6751 6745 6731 6756 6749
subst 6736 6745 6743 6750 6757
subst 6736 6743 6737 6744 6758
subst 6736 6737 6712 6742 6759
refl 6732
law 6761
subst 6735 6731 6712 6760 6762
spec 6325 2818 6326
subst 6711 6732 6713 6763 6764
subst 6711 6713 6687 6730 6765
refl 6707
law 6767
subst 6710 6706 6687 6766 6768
* 6684 1
* 104 2431
= 6770 6771
spec 1793 2059 1794
spec 6772 2818 6773
subst 6686 6707 6688 6769 6774
subst 6686 6688 6290 6705 6775
* 6682 244
* 6684 384
= 6778 6770
refl 6777
law 6780
subst 6779 244 2818 2840 6781
= 6144 2983
= 3188 1
= 629 1
* 17 358
* 104 1296
= 6787 319
refl 6786
law 6789
subst 6788 358 2059 6331 6790
* 745 104
spec 2411 104 2412
* 458 104
* 364 119
= 6795 1777
refl 6794
law 6797
subst 6796 458 745 2125 6798
= 1 6795
spec 6365 104 6366
subst 6800 6794 529 6801 6798
subst 6785 6794 6792 6799 6802
subst 6785 6792 6786 6793 6803
subst 6785 6786 6682 6791 6804
= 3188 1664
refl 444
law 6807
subst 6806 443 528 1865 6808
subst 6784 529 6682 6805 6809
refl 6134
law 6811
subst 6783 444 6682 6810 6812
subst 6681 6777 6683 6782 6813
subst 6681 6683 6290 6776 6814
refl 6135
law 6816
subst 6680 6134 6290 6815 6817
subst 6286 6599 6589 6678 6818
subst 6286 6589 6291 6598 6819
subst 6286 6291 6137 6588 6820
mp 6138 6284 6821
mp 4463 6133 6822
mp 4322 4458 6823
* 3184 119
* 6825 66
+ 6826 4304
+ 6827 1
* 3180 119
* 6829 66
+ 6830 4308
= 6828 6831
imp 6832 86
all 6833
imp 6834 86
* 439 104
* 6836 56
+ 6837 4451
* 432 104
* 6839 56
+ 6840 4452
= 6838 6841
+ 6826 1
+ 6830 4223
= 6843 6844
* 3210 240
* 6846 443
+ 6847 4328
+ 6848 1
* 3206 240
* 6850 443
+ 6851 4333
= 6849 6852
imp 6853 86
all 6854
imp 6855 86
+ 5 4333
= 4330 6857
imp 6858 86
all 6859
imp 6860 86
imp 6856 6861
imp 6845 6862
+ 6847 1
+ 6851 5
= 6864 6865
+ 834 739
* 6867 273
* 6868 380
+ 6869 4358
+ 6870 1
+ 603 733
* 6872 273
* 6873 380
+ 6874 4364
= 6871 6875
imp 6876 86
all 6877
imp 6878 86
+ 17 4358
+ 6880 1
+ 5 4364
= 6881 6882
imp 6883 86
all 6884
imp 6885 86
imp 6879 6886
imp 6866 6887
all 6888
+ 6869 1
= 6890 18
* 719 273
+ 6892 798
* 6893 363
* 6894 1311
+ 6895 4509
+ 6896 1
+ 104 4390
= 6897 6898
imp 6899 86
all 6900
imp 6901 86
+ 17 4509
+ 6903 1
+ 5 4390
= 6904 6905
imp 6906 86
all 6907
imp 6908 86
imp 6902 6909
imp 6891 6910
all 6911
all 6912
* 602 363
+ 6914 798
* 6915 356
* 6916 1334
+ 119 6917
+ 6918 1
+ 104 4522
= 6919 6920
imp 6921 86
all 6922
imp 6923 86
+ 17 6917
+ 6925 1
+ 5 4522
= 6926 6927
imp 6928 86
all 6929
imp 6930 86
imp 6924 6931
imp 272 6932
all 6933
all 6934
all 6935
* 719 361
+ 6937 781
* 6938 437
* 6939 4352
+ 104 6940
= 329 6941
imp 6942 86
all 6943
imp 6944 86
+ 5 6940
= 336 6946
imp 6947 86
all 6948
imp 6949 86
imp 6945 6950
imp 272 6951
all 6952
all 6953
all 6954
all 6955
spec 348 4315 597
spec 6956 4319 6957
spec 6936 6837 6958
spec 6913 6840 6959
spec 6889 4452 6960
spec 6863 4451 6961
* 440 319
+ 6963 4451
* 433 319
+ 6965 4452
= 6964 6966
+ 6837 6965
+ 6840 6963
= 6968 6969
* 3181 244
+ 6826 6971
* 3185 244
+ 6830 6973
= 6972 6974
+ 6973 1
+ 6971 4223
= 6976 6977
imp 6978 6845
imp 6975 6979
* 3206 104
* 6981 384
+ 6847 6982
* 3210 104
* 6984 384
+ 6851 6985
= 6983 6986
+ 6985 1
+ 6982 5
= 6988 6989
imp 6990 6866
imp 6987 6991
all 6992
+ 6869 17
* 6867 119
* 6995 358
+ 6874 6996
= 6994 6997
+ 6996 1
= 6999 18
+ 6874 5
= 6890 7001
imp 7000 7002
imp 6998 7003
all 7004
all 7005
+ 6895 17
+ 663 793
* 7008 363
* 7009 1311
+ 7010 104
= 7007 7011
+ 6895 1
+ 7010 5
= 7013 7014
imp 272 7015
imp 7012 7016
all 7017
all 7018
all 7019
* 779 363
* 414 356
+ 7021 7022
* 7023 361
* 7024 1334
+ 7025 17
= 7026 252
+ 7025 1
= 7028 297
imp 272 7029
imp 7027 7030
all 7031
all 7032
all 7033
all 7034
spec 305 6837 597
spec 7035 6840 7036
spec 7020 6963 7037
spec 7006 6965 7038
spec 6993 4452 7039
spec 6980 4451 7040
= 6972 1
* 17 4635
* 5 7043
* 1 7044
* 104 420
* 17 7046
* 5 7047
* 1 7048
+ 7049 4556
+ 7045 7050
= 1 6974
= 6974 1
+ 7045 4551
+ 7049 4555
+ 7054 7055
* 104 4847
* 17 7057
* 5 7058
+ 7059 4571
* 119 414
* 104 7061
* 17 7062
* 5 7063
+ 7064 4580
+ 7060 7065
= 7066 1
+ 4551 7055
+ 7045 7068
+ 4571 7065
+ 7059 7070
+ 7059 1
= 7071 7072
+ 7064 1
+ 4571 7074
+ 7064 4592
= 7075 7076
spec 4603 7049 4604
spec 7077 4555 7078
refl 7069
law 7080
subst 7073 7068 7050 7079 7081
+ 7060 1
+ 7059 4592
= 7083 7084
* 240 414
* 119 7086
* 104 7087
* 17 7088
+ 7089 5
+ 7090 1
+ 7089 8
= 7091 7092
all 7093
spec 23 7045 597
spec 7094 4551 7095
spec 7085 7055 7096
subst 7067 7069 7051 7082 7097
+ 7054 6963
+ 7060 6973
= 7100 7083
= 6973 1
* 17 420
* 5 7103
+ 7104 4658
* 7105 1779
* 104 414
* 17 7107
+ 7108 4660
* 7109 2818
= 7110 1
* 7104 1779
* 4658 1779
+ 7112 7113
* 7108 2818
* 4660 2818
+ 7115 7116
= 7117 1
+ 7049 7113
+ 7064 7116
= 7120 7074
= 7116 1
* 1 4553
* 5 7123
* 5 4578
* 17 7125
= 7126 1
* 61 4553
spec 2247 4553 2248
* 56 4553
* 66 4578
* 1 4578
= 7131 7132
refl 7130
law 7134
subst 7133 56 61 2255 7135
= 1 7131
spec 81 4553 2260
subst 7137 7130 7124 7138 7135
subst 7127 7130 7128 7136 7139
subst 7127 7128 4555 7129 7140
* 4552 1779
* 5 7142
* 4577 2818
* 17 7144
= 7145 67
= 7144 1
* 119 4632
* 240 4637
= 7149 1
* 119 2066
* 1 7151
* 240 4540
* 5 7153
= 7154 56
= 7153 1
* 628 437
spec 6411 437 6412
* 380 437
* 1311 445
= 7160 4687
refl 7159
law 7162
subst 7161 380 628 6417 7163
= 1 7160
* 1311 1
* 240 317
= 7166 7167
spec 4158 104 4159
spec 7168 437 7169
subst 7165 7159 7151 7170 7163
subst 7156 7159 7157 7164 7171
subst 7156 7157 4553 7158 7172
refl 7152
law 7174
subst 7155 7151 4553 7173 7175
* 1777 2066
spec 5099 2066 5100
* 317 2066
* 241 4540
* 1 4540
= 7180 7181
refl 7179
law 7183
subst 7182 317 1777 5106 7184
= 1 7180
spec 4004 2066 5111
subst 7186 7179 7148 7187 7184
subst 7150 7179 7177 7185 7188
subst 7150 7177 7152 7178 7189
subst 7150 7152 7123 7176 7190
* 437 1779
* 119 7192
* 240 5618
= 7194 2218
= 5618 1
* 1 453
= 5624 56
refl 7197
law 7199
subst 7198 453 2066 4976 7200
* 4883 104
spec 5882 104 5883
* 4907 104
= 5634 1777
refl 7204
law 7206
subst 7205 4907 4883 4911 7207
= 1 5634
spec 5150 104 5892
subst 7209 7204 7192 7210 7207
subst 7196 7204 7202 7208 7211
subst 7196 7202 7197 7203 7212
subst 7196 7197 4632 7201 7213
refl 7193
law 7215
subst 7195 7192 4632 7214 7216
spec 5903 1779 5904
subst 7147 7193 7148 7217 7218
subst 7147 7148 7123 7191 7219
refl 7143
law 7221
subst 7146 7142 7123 7220 7222
* 4660 1
* 17 5901
= 7224 7225
spec 1771 4552 1772
spec 7226 1779 7227
subst 7122 7143 7124 7223 7228
subst 7122 7124 4555 7141 7229
refl 7119
law 7231
subst 7121 7113 4555 7230 7232
+ 1 7116
= 7117 7234
= 7115 1
* 1 7047
* 5 7237
* 5 7062
* 17 7239
= 7240 1
* 61 7047
spec 2247 7047 2248
* 56 7047
* 66 7062
* 1 7062
= 7245 7246
refl 7244
law 7248
subst 7247 56 61 2255 7249
= 1 7245
spec 81 7047 2260
subst 7251 7244 7238 7252 7249
subst 7241 7244 7242 7250 7253
subst 7241 7242 7049 7243 7254
* 7103 1779
* 5 7256
* 7107 2818
* 17 7258
= 7259 67
= 7258 1
* 1 7046
* 17 7262
* 5 7061
* 104 7264
= 7265 1
* 1858 7046
spec 2202 7046 2203
* 67 7046
* 140 7061
* 1 7061
= 7270 7271
refl 7269
law 7273
subst 7272 67 1858 2208 7274
= 1 7270
spec 1770 7046 2213
subst 7276 7269 7263 7277 7274
subst 7266 7269 7267 7275 7278
subst 7266 7267 7237 7268 7279
* 420 1779
* 17 7281
* 414 2818
* 104 7283
= 7284 319
= 7283 1
* 1 617
* 5 415
= 7288 56
* 414 1
* 1 414
= 7290 7291
spec 63 420 597
spec 7292 104 7293
refl 7287
law 7295
subst 7289 617 7046 7294 7296
* 1 420
* 7298 104
* 5 414
* 7300 1
* 5 7290
= 7301 7302
spec 82 420 1836
spec 7303 104 7304
* 420 1
* 7306 104
* 903 119
= 7308 1777
spec 7292 1 7293
refl 7307
law 7311
subst 7309 7306 7298 7310 7312
= 1 7308
* 903 1
* 414 56
= 7315 7316
* 948 1
* 602 56
= 7318 7319
all 7320
spec 83 420 597
spec 7321 1 7322
spec 7317 104 7323
subst 7314 7307 7281 7324 7312
subst 7286 7307 7299 7313 7325
subst 7286 7299 7287 7305 7326
subst 7286 7287 7262 7297 7327
refl 7282
law 7329
subst 7285 7281 7262 7328 7330
* 7107 1
* 104 7290
= 7332 7333
spec 1793 420 1794
spec 7334 1779 7335
subst 7261 7282 7263 7331 7336
subst 7261 7263 7237 7280 7337
refl 7257
law 7339
subst 7260 7256 7237 7338 7340
* 7108 1
* 17 7332
= 7342 7343
spec 1771 7103 1772
spec 7344 1779 7345
subst 7236 7257 7238 7341 7346
subst 7236 7238 7049 7255 7347
refl 7114
law 7349
subst 7235 7112 7049 7348 7350
subst 7118 7119 7055 7233 7351
* 7109 1
+ 7342 7224
= 7353 7354
* 119 602
* 104 7356
+ 7357 5
* 7358 1
* 7357 1
+ 7360 56
= 7359 7361
all 7362
spec 77 7104 597
spec 7363 4658 7364
spec 7355 1779 7365
subst 7111 7114 7055 7352 7366
* 7105 319
* 7109 244
= 7369 7353
refl 7368
law 7371
subst 7370 319 1779 4897 7372
* 1 244
= 6973 7374
= 3185 1
+ 7103 4552
* 7377 5
+ 7107 4577
* 7379 17
= 7380 1
* 7103 5
+ 7382 5696
* 7107 17
* 4577 17
+ 7384 7385
= 7386 1
+ 7104 5696
+ 7108 7385
+ 7108 1
= 7389 7390
= 7385 1
* 240 446
= 7393 2218
refl 5721
law 7395
subst 7394 641 4694 4705 7396
spec 5903 5 5904
subst 7392 5721 5705 7397 7398
subst 7392 5705 4658 5850 7399
refl 7388
law 7401
subst 7391 5696 4658 7400 7402
+ 1 7385
= 7386 7404
= 7384 1
* 5 420
* 17 7407
* 17 414
* 104 7409
= 7410 1
* 490 420
spec 1767 420 1773
* 66 420
* 443 414
= 7415 7291
refl 7414
law 7417
subst 7416 66 490 1782 7418
= 1 7415
spec 1789 420 1795
subst 7420 7414 7408 7421 7418
subst 7411 7414 7412 7419 7422
subst 7411 7412 7104 7413 7423
* 17 859
* 104 751
= 7426 319
spec 7292 5 7293
refl 7425
law 7429
subst 7427 859 7407 7428 7430
spec 7334 5 7335
subst 7406 7425 7408 7431 7432
subst 7406 7408 7104 7424 7433
refl 7383
law 7435
subst 7405 7382 7104 7434 7436
subst 7387 7388 7105 7403 7437
* 7379 1
+ 7332 5901
= 7439 7440
+ 7356 5
* 7442 1
* 7356 1
+ 7444 56
= 7443 7445
all 7446
spec 77 7103 597
spec 7447 4552 7448
spec 7441 5 7449
subst 7381 7383 7105 7438 7450
= 3185 1858
= 3184 1
+ 7103 438
+ 7107 622
+ 7107 1
= 7455 7456
refl 7454
law 7458
subst 7457 438 4552 4690 7459
+ 1 622
= 3184 7461
spec 7292 17 7293
refl 439
law 7464
subst 7462 436 7103 7463 7465
subst 7453 7454 7377 7460 7466
refl 440
law 7468
subst 7452 439 7377 7467 7469
subst 7376 7378 7105 7451 7470
refl 6963
law 7472
subst 7375 440 7105 7471 7473
subst 7102 7368 7106 7373 7474
subst 7102 7106 7055 7367 7475
refl 7099
law 7477
subst 7101 6963 7055 7476 7478
+ 1 6973
= 6974 7480
= 6830 1
+ 7043 4549
* 7483 61
+ 7057 4569
* 7485 490
= 7486 1
* 7043 61
+ 7488 5008
* 7057 490
+ 7490 5011
= 7491 1
+ 7045 5008
+ 7059 5011
= 7494 7072
refl 7493
law 7496
subst 7495 5008 4551 5178 7497
= 7491 5182
= 7490 1
* 1 4636
* 17 7501
* 5 4848
* 104 7503
= 7504 1
* 17 4636
* 1 7506
* 104 4848
* 5 7508
= 7509 56
= 7508 1
* 490 4635
spec 1767 4635 1773
* 66 4635
* 443 4847
* 1 4847
= 7515 7516
refl 7514
law 7518
subst 7517 66 490 1782 7519
= 1 7515
spec 1789 4635 1795
subst 7521 7514 7506 7522 7519
subst 7511 7514 7512 7520 7523
subst 7511 7512 7044 7513 7524
refl 7507
law 7526
subst 7510 7506 7044 7525 7527
* 1858 4636
spec 2202 4636 2203
* 67 4636
* 140 4848
* 1 4848
= 7532 7533
refl 7531
law 7535
subst 7534 67 1858 2208 7536
= 1 7532
spec 1770 4636 2213
subst 7538 7531 7502 7539 7536
subst 7505 7531 7529 7537 7540
subst 7505 7529 7507 7530 7541
subst 7505 7507 7045 7528 7542
* 4635 61
* 17 7544
* 4847 490
* 104 7546
= 7547 319
= 7546 1
* 1 4926
* 104 7550
* 119 7104
= 7552 1
* 1 4927
* 119 7103
* 5 7555
= 7556 56
= 7555 1
* 1760 422
spec 2109 422 2110
* 138 420
= 7561 7298
refl 4932
law 7563
subst 7562 140 1760 1805 7564
= 1 7561
spec 4001 422 4007
subst 7566 4932 4927 7567 7564
subst 7558 4932 7559 7565 7568
subst 7558 7559 4636 7560 7569
refl 7554
law 7571
subst 7557 4927 4636 7570 7572
* 1779 4926
spec 4891 4926 4892
* 319 4926
* 244 7103
* 1 7103
= 7577 7578
refl 7576
law 7580
subst 7579 319 1779 4897 7581
= 1 7577
spec 1792 4926 4902
subst 7583 7576 7551 7584 7581
subst 7553 7576 7574 7582 7585
subst 7553 7574 7554 7575 7586
subst 7553 7554 7501 7573 7587
* 422 61
* 104 7589
* 420 490
* 119 7591
= 7592 317
= 7591 1
* 1 813
* 5 436
= 7596 56
= 7306 7298
spec 63 422 597
spec 7598 5 7599
refl 7595
law 7601
subst 7597 813 4926 7600 7602
* 4784 5
* 7407 1
* 5 7306
= 7605 7606
spec 82 422 1836
spec 7607 5 7608
* 4783 5
* 859 17
= 7611 1858
spec 7598 1 7599
refl 7610
law 7614
subst 7612 4783 4784 7613 7615
= 1 7611
all 7317
spec 83 422 597
spec 7618 1 7619
spec 4812 5 7620
subst 7617 7610 7589 7621 7615
subst 7594 7610 7604 7616 7622
subst 7594 7604 7595 7609 7623
subst 7594 7595 7550 7603 7624
refl 7590
law 7626
subst 7593 7589 7550 7625 7627
* 119 7306
= 4962 7629
spec 4005 422 4006
spec 7630 61 7631
subst 7549 7590 7551 7628 7632
subst 7549 7551 7501 7588 7633
refl 7545
law 7635
subst 7548 7544 7501 7634 7636
* 7057 1
* 104 4962
= 7638 7639
spec 1793 4635 1794
spec 7640 61 7641
subst 7500 7545 7502 7637 7642
subst 7500 7502 7045 7543 7643
refl 7489
law 7645
subst 7499 7488 7045 7644 7646
subst 7492 7493 7054 7498 7647
* 7485 1
+ 7638 5172
= 7649 7650
+ 7087 5
* 7652 1
* 7087 1
+ 7654 56
= 7653 7655
all 7656
spec 77 7043 597
spec 7657 4549 7658
spec 7651 61 7659
subst 7487 7489 7054 7648 7660
* 7483 56
* 7485 66
= 7663 7649
refl 7662
law 7665
subst 7664 56 61 2255 7666
= 6830 5356
= 6829 1
+ 4793 4548
* 7670 104
+ 7046 4568
* 7672 119
= 7673 1
* 4793 104
* 4548 104
+ 7675 7676
* 7046 119
* 4568 119
+ 7678 7679
= 7680 1
+ 7043 7676
+ 7057 7679
+ 7057 1
= 7683 7684
= 7679 1
* 119 2783
* 240 4552
= 7688 1
* 628 356
spec 6411 356 6412
* 380 356
* 1311 437
= 7693 4883
refl 7692
law 7695
subst 7694 380 628 6417 7696
= 1 7693
spec 7168 356 7169
subst 7698 7692 7687 7699 7696
subst 7689 7692 7690 7697 7700
subst 7689 7690 4549 7691 7701
* 119 447
* 240 438
= 7704 2218
refl 7703
law 7706
subst 7705 447 2783 5433 7707
spec 5164 104 5165
subst 7686 7703 7687 7708 7709
subst 7686 7687 4549 7702 7710
refl 7682
law 7712
subst 7685 7676 4549 7711 7713
+ 1 7679
= 7680 7715
= 7678 1
* 17 636
* 104 421
= 7719 319
spec 7598 104 7599
refl 7718
law 7722
subst 7720 636 4635 7721 7723
* 7046 1
* 104 7306
= 7725 7726
spec 1793 422 1794
spec 7727 104 7728
subst 7717 7718 7043 7724 7729
refl 7677
law 7731
subst 7716 7675 7043 7730 7732
subst 7681 7682 7483 7714 7733
* 7672 1
+ 7725 5162
= 7735 7736
+ 7061 5
* 7738 1
* 7061 1
+ 7740 56
= 7739 7741
all 7742
spec 77 4793 597
spec 7743 4548 7744
spec 7737 104 7745
subst 7674 7677 7483 7734 7746
= 6829 1777
= 3180 1
+ 4793 431
+ 7046 616
+ 7046 1
= 7751 7752
refl 7750
law 7754
subst 7753 431 4548 5380 7755
+ 1 616
= 3180 7757
spec 7598 17 7599
refl 432
law 7760
subst 7758 430 4793 7759 7761
subst 7749 7750 7670 7756 7762
refl 6839
law 7764
subst 7748 432 7670 7763 7765
subst 7669 7671 7483 7747 7766
refl 6840
law 7768
subst 7668 6839 7483 7767 7769
subst 7482 7662 7484 7667 7770
subst 7482 7484 7054 7661 7771
refl 6969
law 7773
subst 7481 6840 7054 7772 7774
subst 7053 7099 7056 7479 7775
subst 7053 7056 7051 7098 7776
subst 7052 6969 7051 7777 7774
+ 7055 7054
+ 7065 7060
= 7780 1
+ 7045 4556
+ 7049 7782
+ 7064 7072
+ 7059 7074
= 7784 7785
* 240 602
* 119 7787
* 104 7788
* 17 7789
+ 7790 8
+ 7790 1
+ 5 7792
= 7791 7793
all 7794
spec 34 7049 597
spec 7795 7045 7796
spec 7786 4556 7797
+ 4555 7054
+ 7049 7799
+ 4580 7060
+ 7064 7801
= 7802 7074
= 7801 1
+ 7045 5485
+ 7059 5487
= 7806 7072
refl 7805
law 7808
subst 7807 5485 4556 5494 7809
+ 4580 7072
+ 7059 5490
= 7811 7812
spec 5509 7045 5510
spec 7813 4551 7814
subst 7804 7805 7782 7810 7815
refl 7800
law 7817
subst 7803 7799 7782 7816 7818
+ 7065 1
+ 7064 5490
= 7820 7821
+ 7790 5
+ 7823 1
= 7824 7791
all 7825
spec 23 7049 597
spec 7826 4555 7827
spec 7822 7054 7828
subst 7781 7800 7783 7819 7829
subst 7781 7783 7051 7798 7830
+ 7055 6965
+ 7065 6971
= 7833 7820
= 6971 1
+ 5958 5018
* 7836 1779
+ 7047 5021
* 7838 2818
= 7839 1
* 5958 1779
* 5018 1779
+ 7841 7842
* 7047 2818
* 5021 2818
+ 7844 7845
= 7846 1
+ 7045 7842
+ 7059 7845
= 7849 7072
= 7845 1
* 1 4549
* 5 7852
* 5 4569
* 17 7854
= 7855 1
* 61 4549
spec 2247 4549 2248
* 56 4549
* 66 4569
* 1 4569
= 7860 7861
refl 7859
law 7863
subst 7862 56 61 2255 7864
= 1 7860
spec 81 4549 2260
subst 7866 7859 7853 7867 7864
subst 7856 7859 7857 7865 7868
subst 7856 7857 4551 7858 7869
* 4548 1779
* 5 7871
* 4568 2818
* 17 7873
= 7874 67
= 7873 1
* 119 5534
* 240 4658
= 7878 1
* 1 7687
* 5 7688
= 7881 56
refl 7880
law 7883
subst 7882 7687 4549 7702 7884
* 1777 2783
spec 5099 2783 5100
* 317 2783
* 241 4552
* 1 4552
= 7889 7890
refl 7888
law 7892
subst 7891 317 1777 5106 7893
= 1 7889
spec 4004 2783 5111
subst 7895 7888 7877 7896 7893
subst 7879 7888 7886 7894 7897
subst 7879 7886 7880 7887 7898
subst 7879 7880 7852 7885 7899
* 356 1779
* 119 7901
* 240 4677
= 7903 2218
= 4677 1
* 1 447
= 4683 56
refl 7906
law 7908
subst 7907 447 2783 5433 7909
* 1826 104
spec 5134 104 5135
* 1825 104
= 4702 1777
refl 7913
law 7915
subst 7914 1825 1826 5140 7916
= 1 4702
spec 5147 104 5153
subst 7918 7913 7901 7919 7916
subst 7905 7913 7911 7917 7920
subst 7905 7911 7906 7912 7921
subst 7905 7906 5534 7910 7922
refl 7902
law 7924
subst 7904 7901 5534 7923 7925
spec 5164 1779 5165
subst 7876 7902 7877 7926 7927
subst 7876 7877 7852 7900 7928
refl 7872
law 7930
subst 7875 7871 7852 7929 7931
* 5021 1
* 17 5162
= 7933 7934
spec 1771 4548 1772
spec 7935 1779 7936
subst 7851 7872 7853 7932 7937
subst 7851 7853 4551 7870 7938
refl 7848
law 7940
subst 7850 7842 4551 7939 7941
+ 1 7845
= 7846 7943
= 7844 1
* 1 7043
* 5 7946
* 5 7057
* 17 7948
= 7949 1
* 61 7043
spec 2247 7043 2248
* 56 7043
* 66 7057
* 1 7057
= 7954 7955
refl 7953
law 7957
subst 7956 56 61 2255 7958
= 1 7954
spec 81 7043 2260
subst 7960 7953 7947 7961 7958
subst 7950 7953 7951 7959 7962
subst 7950 7951 7045 7952 7963
* 4793 1779
* 5 7965
* 7046 2818
* 17 7967
= 7968 67
= 7967 1
* 1 4635
* 17 7971
* 5 4847
* 104 7973
= 7974 1
* 1858 4635
spec 2202 4635 2203
* 67 4635
* 140 4847
= 7979 7516
refl 7978
law 7981
subst 7980 67 1858 2208 7982
= 1 7979
spec 1770 4635 2213
subst 7984 7978 7972 7985 7982
subst 7975 7978 7976 7983 7986
subst 7975 7976 7946 7977 7987
* 422 1779
* 17 7989
* 420 2818
* 104 7991
= 7992 319
= 7991 1
* 1 636
* 5 421
= 7996 56
refl 7995
law 7998
subst 7997 636 4635 7721 7999
* 4784 104
spec 7607 104 7608
* 4783 104
* 859 119
= 8004 1777
refl 8003
law 8006
subst 8005 4783 4784 7613 8007
= 1 8004
spec 4812 104 7620
subst 8009 8003 7989 8010 8007
subst 7994 8003 8001 8008 8011
subst 7994 8001 7995 8002 8012
subst 7994 7995 7971 8000 8013
refl 7990
law 8015
subst 7993 7989 7971 8014 8016
spec 7727 1779 7728
subst 7970 7990 7972 8017 8018
subst 7970 7972 7946 7988 8019
refl 7966
law 8021
subst 7969 7965 7946 8020 8022
* 7047 1
* 17 7725
= 8024 8025
spec 1771 4793 1772
spec 8026 1779 8027
subst 7945 7966 7947 8023 8028
subst 7945 7947 7045 7964 8029
refl 7843
law 8031
subst 7944 7841 7045 8030 8032
subst 7847 7848 7054 7942 8033
* 7838 1
+ 8024 7933
= 8035 8036
+ 7062 5
* 8038 1
* 7062 1
+ 8040 56
= 8039 8041
all 8042
spec 77 5958 597
spec 8043 5018 8044
spec 8037 1779 8045
subst 7840 7843 7054 8034 8046
* 7836 319
* 7838 244
= 8049 8035
refl 8048
law 8051
subst 8050 319 1779 4897 8052
= 6971 7374
= 3181 1
* 7670 5
* 7672 17
= 8057 1
* 4793 5
* 4548 5
+ 8059 8060
* 7046 17
* 4568 17
+ 8062 8063
= 8064 1
+ 5958 8060
+ 7047 8063
+ 7047 1
= 8067 8068
= 8063 1
* 119 370
* 240 759
= 8072 2218
refl 8071
law 8074
subst 8073 370 1742 5127 8075
spec 5164 5 5165
subst 8070 8071 5074 8076 8077
subst 8070 5074 5018 5092 8078
refl 8066
law 8080
subst 8069 8060 5018 8079 8081
+ 1 8063
= 8064 8083
= 8062 1
* 17 4926
* 104 7103
= 8087 1
* 490 422
spec 1767 422 1773
* 66 422
* 443 420
= 8092 7298
refl 8091
law 8094
subst 8093 66 490 1782 8095
= 1 8092
spec 1789 422 1795
subst 8097 8091 8086 8098 8095
subst 8088 8091 8089 8096 8099
subst 8088 8089 5958 8090 8100
* 17 813
* 104 436
= 8103 319
refl 8102
law 8105
subst 8104 813 4926 7600 8106
spec 7727 5 7728
subst 8085 8102 8086 8107 8108
subst 8085 8086 5958 8101 8109
refl 8061
law 8111
subst 8084 8059 5958 8110 8112
subst 8065 8066 7836 8082 8113
spec 7737 5 7745
subst 8058 8061 7836 8114 8115
= 3181 1858
refl 433
law 8118
subst 8117 432 7670 7763 8119
subst 8055 8056 7836 8116 8120
refl 6965
law 8122
subst 8054 433 7836 8121 8123
subst 7835 8048 7837 8053 8124
subst 7835 7837 7054 8047 8125
refl 7832
law 8127
subst 7834 6965 7054 8126 8128
+ 1 6971
= 6972 8130
= 6826 1
+ 7047 4553
* 8133 61
+ 7062 4578
* 8135 490
= 8136 1
* 7047 61
+ 8138 5787
* 7062 490
+ 8140 5790
= 8141 1
+ 7049 5787
+ 7064 5790
= 8144 7074
refl 8143
law 8146
subst 8145 5787 4555 5917 8147
= 8141 5921
= 8140 1
* 5 7046
* 1 8151
* 17 8152
* 17 7061
* 5 8154
* 104 8155
= 8156 1
* 17 8151
* 1 8158
* 104 8154
* 5 8160
= 8161 56
= 8160 1
* 490 7046
spec 1767 7046 1773
* 66 7046
* 443 7061
= 8167 7271
refl 8166
law 8169
subst 8168 66 490 1782 8170
= 1 8167
spec 1789 7046 1795
subst 8172 8166 8158 8173 8170
subst 8163 8166 8164 8171 8174
subst 8163 8164 7048 8165 8175
refl 8159
law 8177
subst 8162 8158 7048 8176 8178
* 1858 8151
spec 2202 8151 2203
* 67 8151
* 140 8154
* 1 8154
= 8183 8184
refl 8182
law 8186
subst 8185 67 1858 2208 8187
= 1 8183
spec 1770 8151 2213
subst 8189 8182 8153 8190 8187
subst 8157 8182 8180 8188 8191
subst 8157 8180 8159 8181 8192
subst 8157 8159 7049 8179 8193
* 7046 61
* 17 8195
* 7061 490
* 104 8197
= 8198 319
= 8197 1
* 1 7407
* 104 8201
* 5 7409
* 119 8203
= 8204 1
* 104 7407
* 1 8206
* 119 7409
* 5 8208
= 8209 56
= 8208 1
* 1760 420
spec 2109 420 2110
* 140 420
* 138 414
= 8215 7291
refl 8214
law 8217
subst 8216 140 1760 1805 8218
= 1 8215
spec 4001 420 4007
subst 8220 8214 8206 8221 8218
subst 8211 8214 8212 8219 8222
subst 8211 8212 8151 8213 8223
refl 8207
law 8225
subst 8210 8206 8151 8224 8226
* 1779 7407
spec 4891 7407 4892
* 319 7407
* 244 7409
* 1 7409
= 8231 8232
refl 8230
law 8234
subst 8233 319 1779 4897 8235
= 1 8231
spec 1792 7407 4902
subst 8237 8230 8202 8238 8235
subst 8205 8230 8228 8236 8239
subst 8205 8228 8207 8229 8240
subst 8205 8207 8152 8227 8241
* 420 61
* 104 8243
* 414 490
* 119 8245
= 8246 317
= 8245 1
* 1 859
* 5 751
= 8250 56
refl 8249
law 8252
subst 8251 859 7407 7428 8253
* 7298 5
spec 7303 5 7304
* 7306 5
* 903 17
= 8258 1858
refl 8257
law 8260
subst 8259 7306 7298 7310 8261
= 1 8258
spec 7317 5 7323
subst 8263 8257 8243 8264 8261
subst 8248 8257 8255 8262 8265
subst 8248 8255 8249 8256 8266
subst 8248 8249 8201 8254 8267
refl 8244
law 8269
subst 8247 8243 8201 8268 8270
* 119 7290
= 7740 8272
spec 4005 420 4006
spec 8273 61 8274
subst 8200 8244 8202 8271 8275
subst 8200 8202 8152 8242 8276
refl 8196
law 8278
subst 8199 8195 8152 8277 8279
* 104 7740
= 8040 8281
spec 1793 7046 1794
spec 8282 61 8283
subst 8150 8196 8153 8280 8284
subst 8150 8153 7049 8194 8285
refl 8139
law 8287
subst 8149 8138 7049 8286 8288
subst 8142 8143 7055 8148 8289
* 8135 1
+ 8040 5911
= 8291 8292
+ 7788 5
* 8294 1
* 7788 1
+ 8296 56
= 8295 8297
all 8298
spec 77 7047 597
spec 8299 4553 8300
spec 8293 61 8301
subst 8137 8139 7055 8290 8302
* 8133 56
* 8135 66
= 8305 8291
refl 8304
law 8307
subst 8306 56 61 2255 8308
= 6826 5356
= 6825 1
* 7377 104
* 7379 119
= 8313 1
* 7103 104
* 4552 104
+ 8315 8316
* 7107 119
* 4577 119
+ 8318 8319
= 8320 1
+ 7047 8316
+ 7062 8319
+ 7062 1
= 8323 8324
= 8319 1
* 119 453
* 240 635
= 8328 2218
refl 8327
law 8330
subst 8329 453 2066 4976 8331
spec 5903 104 5904
subst 8326 8327 7151 8332 8333
subst 8326 7151 4553 7173 8334
refl 8322
law 8336
subst 8325 8316 4553 8335 8337
+ 1 8319
= 8320 8339
= 8318 1
* 17 617
* 104 415
= 8343 319
refl 8342
law 8345
subst 8344 617 7046 7294 8346
spec 7334 104 7335
subst 8341 8342 7047 8347 8348
refl 8317
law 8350
subst 8340 8315 7047 8349 8351
subst 8321 8322 8133 8338 8352
spec 7441 104 7449
subst 8314 8317 8133 8353 8354
= 6825 1777
refl 6836
law 8357
subst 8356 439 7377 7467 8358
subst 8311 8312 8133 8355 8359
refl 6837
law 8361
subst 8310 6836 8133 8360 8362
subst 8132 8304 8134 8309 8363
subst 8132 8134 7055 8303 8364
refl 6968
law 8366
subst 8131 6837 7055 8365 8367
subst 7042 7832 7779 8129 8368
subst 7042 7779 7051 7831 8369
subst 7042 7051 6969 7778 8370
mp 6970 7041 8371
* 429 319
+ 8373 4451
* 435 319
+ 8375 4452
= 8374 8376
+ 6963 8375
+ 6965 8373
= 8378 8379
* 3183 244
+ 6973 8381
* 3179 244
+ 6971 8383
= 8382 8384
+ 8383 1
+ 8381 4223
= 8386 8387
imp 8388 6978
imp 8385 8389
* 3209 384
+ 6985 8391
* 3205 384
+ 6982 8393
= 8392 8394
+ 8393 1
+ 8391 5
= 8396 8397
imp 8398 6990
imp 8395 8399
all 8400
+ 6996 17
* 6872 119
* 8403 358
* 445 1337
* 8405 358
+ 8404 8406
= 8402 8407
+ 8406 1
= 8409 18
+ 8404 5
= 6999 8411
imp 8410 8412
imp 8408 8413
all 8414
all 8415
* 6893 240
* 8417 1296
+ 8418 17
* 7008 240
* 8420 1296
+ 8421 104
= 8419 8422
+ 8418 1
+ 8421 5
= 8424 8425
imp 272 8426
imp 8423 8427
all 8428
all 8429
all 8430
* 7023 273
* 8432 1325
+ 8433 17
= 8434 252
+ 8433 1
= 8436 297
imp 272 8437
imp 8435 8438
all 8439
all 8440
all 8441
all 8442
spec 305 6963 597
spec 8443 6965 8444
spec 8431 8373 8445
spec 8416 8375 8446
spec 8401 4452 8447
spec 8390 4451 8448
+ 8373 6965
+ 8375 6963
= 8450 8451
+ 8381 6973
= 8386 8453
+ 1 8383
= 8382 8455
imp 8454 8456
+ 5 8391
+ 1 8393
= 8458 8459
imp 8398 8460
all 8461
+ 1 8406
= 307 8463
imp 8410 8464
all 8465
all 8466
spec 313 8373 597
spec 8467 8375 8468
spec 8462 6963 8469
spec 8457 6965 8470
* 3179 1
* 3181 1
+ 8472 8473
* 3183 1
* 3185 1
+ 8475 8476
= 8474 8477
imp 3187 8478
+ 3205 5
+ 3209 6984
= 8480 8481
* 3205 1
+ 8483 56
* 3209 1
* 6984 1
+ 8485 8486
= 8484 8487
imp 8482 8488
all 8489
+ 8405 5
* 437 1337
+ 8492 17
= 8491 8493
* 8405 1
+ 8495 56
* 8492 1
+ 8497 67
= 8496 8498
imp 8494 8499
all 8500
all 8501
* 361 273
* 416 8503
+ 8504 5
= 8505 315
* 8504 1
+ 8507 56
= 8508 320
imp 8506 8509
all 8510
all 8511
all 8512
spec 326 429 597
spec 8513 435 8514
spec 8502 440 8515
spec 8490 433 8516
spec 8479 319 8517
mp 442 8518 597
mp 8452 8471 8519
mp 8380 8449 8520
+ 8383 4227
= 8522 1
* 17 6684
* 1 8524
* 104 2928
* 17 8526
* 1 8527
+ 8525 8528
= 1 8387
= 8387 1
+ 8525 4452
* 240 361
* 119 8533
* 104 8534
* 5 8535
+ 8536 4223
+ 8536 1
= 8537 8538
= 4223 1
* 1739 2323
* 1742 2350
= 8542 1
* 361 2323
* 1 8544
* 356 2350
* 5 8546
= 8547 56
= 8546 1
* 361 628
* 17 8550
* 356 687
* 104 8552
= 8553 319
= 8552 1
* 104 1299
* 119 1328
= 8557 317
spec 1827 119 1828
refl 8556
law 8560
subst 8558 1299 2928 8559 8561
* 104 361
* 8563 119
* 4548 1
* 119 1825
= 8565 8566
spec 4005 361 4006
spec 8567 119 8568
* 644 119
* 431 240
= 8571 2194
spec 1827 104 1828
refl 8570
law 8574
subst 8572 644 8563 8573 8575
= 1 8571
* 431 1
* 356 317
= 8578 8579
all 5147
spec 83 361 597
spec 8581 104 8582
spec 8580 119 8583
subst 8577 8570 8550 8584 8575
subst 8555 8570 8564 8576 8585
subst 8555 8564 8556 8569 8586
subst 8555 8556 8526 8562 8587
refl 8551
law 8589
subst 8554 8550 8526 8588 8590
* 791 628
= 3090 5720
spec 1793 361 1794
spec 8593 628 8594
* 362 628
* 447 687
= 8597 6357
spec 1827 17 1828
refl 8596
law 8600
subst 8598 362 791 8599 8601
= 1 8597
* 447 1
* 356 319
= 8604 8605
spec 8581 17 8582
spec 8606 628 8607
subst 8603 8596 8544 8608 8601
subst 8549 8596 8592 8602 8609
subst 8549 8592 8551 8595 8610
subst 8549 8551 8527 8591 8611
refl 8545
law 8613
subst 8548 8544 8527 8612 8614
spec 1835 2323 1837
subst 8543 8545 8528 8615 8616
* 1739 1575
* 1742 1683
= 8619 1833
refl 8618
law 8621
subst 8620 1575 2323 6421 8622
= 4223 6425
refl 4452
law 8625
subst 8624 1665 1739 1871 8626
subst 8540 8618 8541 8623 8627
subst 8540 8541 8528 8617 8628
refl 8532
law 8630
subst 8539 4452 8528 8629 8631
+ 1 4223
= 8387 8633
= 8381 1
* 17 2428
* 8636 1779
* 104 8533
* 8638 2818
= 8639 1
* 1 6684
* 17 8641
* 5 8534
* 104 8643
= 8644 1
* 1858 6684
spec 2202 6684 2203
* 67 6684
* 140 8534
* 1 8534
= 8649 8650
refl 8648
law 8652
subst 8651 67 1858 2208 8653
= 1 8649
spec 1770 6684 2213
subst 8655 8648 8642 8656 8653
subst 8645 8648 8646 8654 8657
subst 8645 8646 8525 8647 8658
* 2428 1779
* 17 8660
* 8533 2818
* 104 8662
= 8663 319
= 8662 1
* 1 2095
* 119 8666
* 5 2928
* 240 8668
= 8669 1
* 119 2095
* 1 8671
* 240 2928
* 5 8673
= 8674 56
= 8673 1
* 628 363
spec 6411 363 6412
* 380 363
* 1311 361
= 8680 1739
refl 8679
law 8682
subst 8681 380 628 6417 8683
= 1 8680
spec 7168 363 7169
subst 8685 8679 8671 8686 8683
subst 8676 8679 8677 8684 8687
subst 8676 8677 6684 8678 8688
refl 8672
law 8690
subst 8675 8671 6684 8689 8691
* 1777 2095
spec 5099 2095 5100
* 317 2095
* 241 2928
* 1 2928
= 8696 8697
refl 8695
law 8699
subst 8698 317 1777 5106 8700
= 1 8696
spec 4004 2095 5111
subst 8702 8695 8667 8703 8700
subst 8670 8695 8693 8701 8704
subst 8670 8693 8672 8694 8705
subst 8670 8672 8641 8692 8706
* 363 1779
* 119 8708
* 361 2818
* 240 8710
= 8711 2218
= 8710 1
* 1 364
* 5 1299
= 8715 56
spec 2860 104 2861
refl 8714
law 8718
subst 8716 364 2095 8717 8719
* 2122 104
spec 2866 104 2867
* 1664 104
* 379 119
= 8724 1777
refl 8723
law 8726
subst 8725 1664 2122 2898 8727
= 1 8724
* 370 1
* 356 56
= 8730 8731
all 8732
spec 83 363 597
spec 8733 1 8734
spec 6341 104 8735
subst 8729 8723 8708 8736 8727
subst 8713 8723 8721 8728 8737
subst 8713 8721 8714 8722 8738
subst 8713 8714 8666 8720 8739
refl 8709
law 8741
subst 8712 8708 8666 8740 8742
* 8533 1
* 240 1665
= 8744 8745
spec 4158 363 4159
spec 8746 1779 8747
subst 8665 8709 8667 8743 8748
subst 8665 8667 8641 8707 8749
refl 8661
law 8751
subst 8664 8660 8641 8750 8752
* 8638 1
* 104 8744
= 8754 8755
spec 1793 2428 1794
spec 8756 1779 8757
subst 8640 8661 8642 8753 8758
subst 8640 8642 8525 8659 8759
* 8636 319
* 8638 244
= 8762 8754
refl 8761
law 8764
subst 8763 319 1779 4897 8765
= 8381 7374
= 3183 1
= 621 1
* 17 1296
* 104 1325
= 8771 319
spec 2860 119 2861
refl 8770
law 8774
subst 8772 1296 2428 8773 8775
* 731 119
* 8563 1
* 104 1665
= 8778 8779
spec 1793 363 1794
spec 8780 119 8781
* 461 119
* 644 240
= 8784 2194
spec 2860 17 2861
refl 8783
law 8787
subst 8785 461 731 8786 8788
= 1 8784
* 644 1
* 361 319
= 8791 8792
spec 8733 17 8734
spec 8793 119 8794
subst 8790 8783 523 8795 8788
subst 8769 8783 8777 8789 8796
subst 8769 8777 8770 8782 8797
subst 8769 8770 8636 8776 8798
= 3183 1665
refl 435
law 8801
subst 8800 138 518 2892 8802
subst 8768 523 8636 8799 8803
refl 8375
law 8805
subst 8767 435 8636 8804 8806
subst 8635 8761 8637 8766 8807
subst 8635 8637 8525 8760 8808
refl 8376
law 8810
subst 8634 8375 8525 8809 8811
subst 8531 8532 8529 8632 8812
subst 8530 8376 8529 8813 8811
+ 8528 8525
* 240 356
* 119 8816
* 104 8817
* 5 8818
+ 8819 1
+ 1 8819
= 8820 8821
spec 15 8528 597
spec 8822 8525 8823
+ 8528 4451
+ 8819 4227
= 8826 8820
= 4227 1
* 2122 2323
* 1733 2350
= 8830 1
* 363 2323
* 1 8832
* 361 2350
* 5 8834
= 8835 56
= 8834 1
* 17 629
* 104 688
= 8839 319
= 688 1
* 119 1325
= 8842 317
refl 6787
law 8844
subst 8843 1296 2428 8773 8845
* 2095 119
* 2928 1
* 119 1665
= 8848 8849
spec 4005 363 4006
spec 8850 119 8851
* 1299 240
= 8853 2194
refl 6795
law 8855
subst 8854 364 2095 8717 8856
= 1 8853
* 1299 1
* 361 317
= 8859 8860
spec 8733 104 8734
spec 8861 119 8862
subst 8858 6795 629 8863 8856
subst 8841 6795 8847 8857 8864
subst 8841 8847 6787 8852 8865
subst 8841 6787 6684 8846 8866
refl 8838
law 8868
subst 8840 629 6684 8867 8869
* 731 628
spec 8780 628 8781
* 461 628
* 644 687
= 8874 6357
refl 8873
law 8876
subst 8875 461 731 8786 8877
= 1 8874
spec 8793 628 8794
subst 8879 8873 8832 8880 8877
subst 8837 8873 8871 8878 8881
subst 8837 8871 8838 8872 8882
subst 8837 8838 8524 8870 8883
refl 8833
law 8885
subst 8836 8832 8524 8884 8886
spec 2866 2323 2867
subst 8831 8833 8525 8887 8888
* 2122 1575
* 1733 1683
= 8891 2183
refl 8890
law 8893
subst 8892 1575 2323 6421 8894
= 4227 6425
refl 4451
law 8897
subst 8896 1664 2122 2898 8898
subst 8828 8890 8829 8895 8899
subst 8828 8829 8525 8889 8900
refl 8825
law 8902
subst 8827 4451 8525 8901 8903
+ 1 4227
= 8522 8905
= 8383 1
* 2929 1779
* 104 8816
* 8909 2818
= 8910 1
* 1 8526
* 17 8912
* 5 8817
* 104 8914
= 8915 1
* 1858 8526
spec 2202 8526 2203
* 67 8526
* 140 8817
* 1 8817
= 8920 8921
refl 8919
law 8923
subst 8922 67 1858 2208 8924
= 1 8920
spec 1770 8526 2213
subst 8926 8919 8913 8927 8924
subst 8916 8919 8917 8925 8928
subst 8916 8917 8528 8918 8929
* 2928 1779
* 17 8931
* 8816 2818
* 104 8933
= 8934 319
= 8933 1
* 1 8563
* 119 8937
* 240 5018
= 8939 1
* 119 8563
* 1 8941
* 240 4548
* 5 8943
= 8944 56
= 8943 1
* 628 361
spec 6411 361 6412
* 380 361
* 1311 356
= 8950 1826
refl 8949
law 8952
subst 8951 380 628 6417 8953
= 1 8950
spec 7168 361 7169
subst 8955 8949 8941 8956 8953
subst 8946 8949 8947 8954 8957
subst 8946 8947 8526 8948 8958
refl 8942
law 8960
subst 8945 8941 8526 8959 8961
* 1777 8563
spec 5099 8563 5100
* 317 8563
* 241 4548
* 1 4548
= 8966 8967
refl 8965
law 8969
subst 8968 317 1777 5106 8970
= 1 8966
spec 4004 8563 5111
subst 8972 8965 8938 8973 8970
subst 8940 8965 8963 8971 8974
subst 8940 8963 8942 8964 8975
subst 8940 8942 8912 8962 8976
* 361 1779
* 119 8978
* 240 5558
= 8980 2218
= 5558 1
* 1 644
= 5564 56
refl 8983
law 8985
subst 8984 644 8563 8573 8986
* 1739 104
spec 1835 104 1837
* 1665 104
= 5575 1777
refl 8990
law 8992
subst 8991 1665 1739 1871 8993
= 1 5575
spec 8581 1 8582
spec 8732 104 8996
subst 8995 8990 8978 8997 8993
subst 8982 8990 8988 8994 8998
subst 8982 8988 8983 8989 8999
subst 8982 8983 8937 8987 9000
refl 8979
law 9002
subst 8981 8978 8937 9001 9003
* 8816 1
* 240 1825
= 9005 9006
spec 4158 361 4159
spec 9007 1779 9008
subst 8936 8979 8938 9004 9009
subst 8936 8938 8912 8977 9010
refl 8932
law 9012
subst 8935 8931 8912 9011 9013
* 8909 1
* 104 9005
= 9015 9016
spec 1793 2928 1794
spec 9017 1779 9018
subst 8911 8932 8913 9014 9019
subst 8911 8913 8528 8930 9020
* 2929 319
* 8909 244
= 9023 9015
refl 9022
law 9025
subst 9024 319 1779 4897 9026
= 8383 7374
= 3179 1
= 615 1
* 17 1299
* 104 1328
= 9032 319
refl 9031
law 9034
subst 9033 1299 2928 8559 9035
* 791 119
spec 8593 119 8594
* 362 119
* 447 240
= 9040 2194
refl 9039
law 9042
subst 9041 362 791 8599 9043
= 1 9040
spec 8606 119 8607
subst 9045 9039 519 9046 9043
subst 9030 9039 9037 9044 9047
subst 9030 9037 9031 9038 9048
subst 9030 9031 2929 9036 9049
= 3179 1825
refl 429
law 9052
subst 9051 138 518 2892 9053
subst 9029 519 2929 9050 9054
refl 8373
law 9056
subst 9028 429 2929 9055 9057
subst 8907 9022 8908 9027 9058
subst 8907 8908 8528 9021 9059
refl 8374
law 9061
subst 8906 8373 8528 9060 9062
subst 8523 8825 8815 8904 9063
subst 8523 8815 8529 8824 9064
subst 8523 8529 8376 8814 9065
mp 8377 8521 9066
mp 6967 8372 9067
mp 6842 6962 9068
+ 6825 4303
+ 9070 1
+ 6829 4307
= 9071 9072
imp 9073 86
all 9074
imp 9075 86
+ 6846 4327
+ 9077 1
+ 6850 4332
= 9078 9079
imp 9080 86
all 9081
imp 9082 86
* 6846 5
* 4327 5
+ 9084 9085
+ 9086 1
* 6850 5
* 4332 5
+ 9088 9089
= 9087 9090
imp 9091 86
all 9092
imp 9093 86
imp 9083 9094
+ 6868 17
+ 9096 1
+ 6873 4363
= 9097 9098
imp 9099 86
all 9100
imp 9101 86
* 6868 5
+ 9103 66
+ 9104 1
* 6873 5
* 4363 5
+ 9106 9107
= 9105 9108
imp 9109 86
all 9110
imp 9111 86
imp 9102 9112
all 9113
+ 6894 17
+ 9115 1
+ 7009 104
= 9116 9117
imp 9118 86
all 9119
imp 9120 86
* 6894 5
+ 9122 66
+ 9123 1
* 7009 5
+ 9125 140
= 9124 9126
imp 9127 86
all 9128
imp 9129 86
imp 9121 9130
all 9131
all 9132
+ 7024 17
+ 9134 1
= 9135 252
imp 9136 86
all 9137
imp 9138 86
* 7024 5
+ 9140 66
+ 9141 1
= 9142 245
imp 9143 86
all 9144
imp 9145 86
imp 9139 9146
all 9147
all 9148
all 9149
spec 354 6836 597
spec 9150 6839 9151
spec 9133 4314 9152
spec 9114 4318 9153
spec 9095 56 9154
* 3607 240
* 3750 273
+ 9156 9157
+ 9158 1
* 3603 240
* 3754 273
+ 9160 9161
= 9159 9162
imp 9163 86
all 9164
imp 9165 86
imp 613 9166
+ 740 664
+ 9168 1
+ 734 668
= 9169 9170
imp 9171 86
all 9172
imp 9173 86
+ 993 739
* 9175 17
* 3770 363
+ 9176 9177
+ 9178 1
+ 948 733
* 9180 17
* 3774 363
+ 9181 9182
= 9179 9183
imp 9184 86
all 9185
imp 9186 86
imp 9174 9187
all 9188
+ 799 623
+ 9190 1
+ 740 898
= 9191 9192
imp 9193 86
all 9194
imp 9195 86
+ 3636 617
* 9197 17
* 3774 104
+ 9198 9199
+ 9200 1
+ 993 636
* 9202 17
* 3787 104
+ 9203 9204
= 9201 9205
imp 9206 86
all 9207
imp 9208 86
imp 9196 9209
all 9210
all 9211
+ 848 898
+ 9213 1
+ 799 943
= 9214 9215
imp 9216 86
all 9217
imp 9218 86
+ 3652 623
* 9220 17
+ 948 138
* 9222 104
+ 9221 9223
+ 9224 1
+ 3636 380
* 9226 17
* 3801 104
+ 9227 9228
= 9225 9229
imp 9230 86
all 9231
imp 9232 86
imp 9219 9233
all 9234
all 9235
all 9236
+ 891 943
+ 9238 1
+ 848 988
= 9239 9240
imp 9241 86
all 9242
imp 9243 86
+ 3670 371
* 9245 17
+ 993 138
* 9247 104
+ 9246 9248
+ 9249 1
+ 3652 380
* 9251 17
* 3837 104
+ 9252 9253
= 9250 9254
imp 9255 86
all 9256
imp 9257 86
imp 9244 9258
all 9259
all 9260
all 9261
all 9262
+ 937 358
+ 9264 1
+ 891 1032
= 9265 9266
imp 9267 86
all 9268
imp 9269 86
+ 3691 371
* 9271 17
+ 9272 376
+ 9273 1
+ 3670 380
* 9275 17
* 3675 104
+ 9276 9277
= 9274 9278
imp 9279 86
all 9280
imp 9281 86
imp 9270 9282
all 9283
all 9284
all 9285
all 9286
all 9287
+ 982 358
+ 9289 1
+ 937 364
= 9290 9291
imp 9292 86
all 9293
imp 9294 86
+ 3710 371
* 9296 17
+ 9297 376
+ 9298 1
+ 3691 380
* 9300 17
+ 9301 386
= 9299 9302
imp 9303 86
all 9304
imp 9305 86
imp 9295 9306
all 9307
all 9308
all 9309
all 9310
all 9311
all 9312
+ 1026 358
+ 9314 1
= 9315 365
imp 9316 86
all 9317
imp 9318 86
* 970 5
+ 9320 371
* 9321 17
+ 9322 376
+ 9323 1
= 9324 387
imp 9325 86
all 9326
imp 9327 86
imp 9319 9328
all 9329
all 9330
all 9331
all 9332
all 9333
all 9334
all 9335
spec 400 420 597
spec 9336 422 9337
spec 9313 416 9338
spec 9288 445 9339
spec 9263 437 9340
spec 9237 356 9341
spec 9212 119 9342
spec 9189 104 9343
spec 9167 17 9344
mp 428 9345 597
mp 9076 9155 9346
mp 6835 9069 9347
mp 4313 6824 9348
mp 4233 4302 9349
intro 9350
intro 9351
intro 9352
intro 9353
intro 9354
intro 9355
intro 9356
intro 9357
gen 9358
gen 9359
gen 9360
gen 9361
gen 9362
gen 9363
gen 9364
gen 9365
gen 9366
gen 9367
gen 9368
gen 9369
gen 9370
gen 9371
gen 9372
mp 489 4222 9373
intro 9374
* 276 104
* 9376 17
+ 1981 9377
+ 9378 1
= 9379 387
imp 9380 86
all 9381
imp 9382 86
= 378 9378
imp 9384 86
all 9385
imp 9386 86
+ 759 1314
* 9388 104
+ 461 371
* 9390 119
+ 9389 9391
+ 9392 1
* 1967 119
* 9394 104
+ 1998 9395
= 9393 9396
imp 9397 86
all 9398
imp 9399 86
+ 9396 1
= 9401 5
imp 9402 86
all 9403
imp 9404 86
= 9393 5
imp 9406 86
all 9407
imp 9408 86
imp 9405 9409
imp 9400 9410
+ 1664 443
* 9412 5
+ 2036 244
* 9414 17
+ 9413 9415
+ 1379 1337
* 9417 119
+ 644 1314
* 9419 240
+ 9418 9420
+ 9421 1
= 9422 17
imp 9423 86
all 9424
imp 9425 86
= 9422 5
imp 9427 86
all 9428
imp 9429 86
imp 100 9430
imp 9426 9431
all 9432
* 252 17
* 9434 5
+ 2035 9435
+ 1665 138
* 9437 5
+ 2218 140
* 9439 17
+ 9438 9440
spec 117 9441 597
spec 9433 9436 9442
spec 9411 9416 9443
= 9441 9436
= 377 1
imp 9446 9409
spec 102 9441 597
spec 9447 9436 9448
+ 1735 2731
+ 2050 9450
+ 1734 9451
= 1 9378
= 9378 1
+ 2057 9450
spec 2065 9450 2074
+ 2057 9435
+ 2061 9377
= 9458 2062
= 9377 1
+ 528 518
* 9461 5
+ 628 614
* 9463 17
= 9464 1
+ 1747 2808
+ 1750 2811
= 9467 1
+ 1735 2808
+ 2323 2811
= 9470 2339
refl 9469
law 9472
subst 9471 2808 2731 2850 9473
= 9467 2854
refl 9466
law 9476
subst 9475 1747 1735 1815 9477
subst 9468 9469 9450 9474 9478
* 9463 1
+ 1809 2844
= 9480 9481
+ 687 5
* 9483 1
+ 6409 56
= 9484 9485
all 9486
spec 77 528 597
spec 9487 518 9488
spec 9482 5 9489
subst 9465 9466 9450 9479 9490
= 9377 1858
= 9376 1
+ 104 119
* 9494 17
* 328 104
= 9496 1
+ 443 138
+ 380 371
= 9499 1
+ 528 138
+ 628 371
+ 628 1
= 9502 9503
refl 9501
law 9505
subst 9504 138 518 2892 9506
= 9499 2896
refl 9498
law 9509
subst 9508 443 528 1865 9510
subst 9500 9501 9461 9507 9511
* 328 1
+ 317 2218
= 9513 9514
+ 240 5
* 9516 1
+ 2218 56
= 9517 9518
all 9519
spec 77 104 597
spec 9520 119 9521
spec 9515 17 9522
subst 9497 9498 9461 9512 9523
= 9376 1779
+ 1 240
= 296 9526
spec 15 119 597
spec 9527 104 9528
refl 9434
law 9530
subst 9525 252 9494 9529 9531
subst 9493 9495 9461 9524 9532
refl 9435
law 9534
subst 9492 9434 9461 9533 9535
subst 9460 9462 9450 9491 9536
refl 9457
law 9538
subst 9459 9435 9450 9537 9539
+ 1 9377
= 9378 9541
refl 9436
law 9543
subst 9542 2035 2057 2314 9544
subst 9454 9457 9455 9540 9545
subst 9454 9455 9452 9456 9546
subst 9453 9436 9452 9547 9544
+ 1734 2731
+ 2050 1735
+ 9549 9550
+ 1755 2740
+ 2060 2323
+ 9552 9553
= 9554 1
+ 2731 9550
+ 1734 9556
+ 2740 9553
+ 1755 9558
= 9559 1757
= 9558 1
+ 2731 1735
+ 2050 9562
+ 2740 2323
+ 2060 9564
= 9565 2063
spec 2758 1735 2759
refl 9563
law 9568
subst 9566 9562 9450 9567 9569
spec 2766 1735 2774
subst 9561 9563 9451 9570 9571
refl 9557
law 9573
subst 9560 9556 9451 9572 9574
+ 9552 1
+ 1755 2756
= 9576 9577
spec 2072 2731 2073
spec 9578 9550 9579
subst 9555 9557 9452 9575 9580
+ 9549 9440
+ 9552 376
= 9583 9576
= 376 1
+ 2194 1760
* 9586 17
+ 2196 518
* 9588 104
= 9589 1
+ 2956 2088
+ 2959 2091
= 9592 1
+ 2050 2088
+ 2060 2091
= 9595 2063
refl 9594
law 9597
subst 9596 2088 1735 2112 9598
= 9592 2116
refl 9591
law 9601
subst 9600 2956 2050 2994 9602
subst 9593 9594 9550 9599 9603
* 9588 1
+ 2989 2107
= 9605 9606
spec 3007 1760 3008
spec 9607 17 9608
subst 9590 9591 9550 9604 9609
= 376 1779
= 375 1
+ 2194 140
+ 2196 138
= 9614 3016
refl 9613
law 9616
subst 9615 140 1760 1805 9617
= 375 2161
refl 9439
law 9620
subst 9619 2218 2194 2224 9621
subst 9612 9613 9586 9618 9622
refl 9440
law 9624
subst 9611 9439 9586 9623 9625
subst 9585 9587 9550 9610 9626
refl 9582
law 9628
subst 9584 9440 9550 9627 9629
+ 1 376
= 377 9631
= 373 1
+ 1739 518
* 9634 5
+ 1742 614
* 9636 17
= 9637 1
+ 1746 2808
+ 1749 2811
= 9640 1
+ 1734 2808
+ 1755 2811
= 9643 1757
refl 9642
law 9645
subst 9644 2808 2731 2850 9646
= 9640 2854
refl 9639
law 9649
subst 9648 1746 1734 1839 9650
subst 9641 9642 9549 9647 9651
* 9636 1
+ 1833 2844
= 9653 9654
spec 1853 518 1854
spec 9655 5 9656
subst 9638 9639 9549 9652 9657
= 373 1858
= 372 1
+ 1739 138
+ 1742 371
= 9662 1863
refl 9661
law 9664
subst 9663 138 518 2892 9665
= 372 2896
refl 9437
law 9668
subst 9667 1665 1739 1871 9669
subst 9660 9661 9634 9666 9670
refl 9438
law 9672
subst 9659 9437 9634 9671 9673
subst 9633 9635 9549 9658 9674
refl 9441
law 9676
subst 9632 9438 9549 9675 9677
subst 9446 9582 9551 9630 9678
subst 9446 9551 9452 9581 9679
subst 9446 9452 9436 9548 9680
mp 9445 9449 9681
mp 9387 9444 9682
+ 2501 9377
+ 9684 1
= 9685 387
imp 9686 86
all 9687
imp 9688 86
= 9379 9684
imp 9690 86
all 9691
imp 9692 86
+ 2513 9395
= 9401 9694
imp 9695 86
all 9696
imp 9697 86
+ 9694 1
= 9699 5
imp 9700 86
all 9701
imp 9702 86
imp 9703 9405
imp 9698 9704
* 1949 240
* 9706 119
+ 2529 9707
+ 9708 1
= 9709 17
imp 9710 86
all 9711
imp 9712 86
= 9709 5
imp 9714 86
all 9715
imp 9716 86
imp 100 9717
imp 9713 9718
all 9719
+ 2546 9435
spec 117 9436 597
spec 9720 9721 9722
spec 9705 9416 9723
+ 9377 1
= 9725 9377
imp 9726 86
all 9727
imp 9728 86
+ 9395 1
= 9730 5
imp 9731 86
all 9732
imp 9733 86
= 9401 2573
imp 9735 86
all 9736
imp 9737 86
imp 9734 9738
imp 2567 9739
spec 2596 9435 2616
spec 9740 9435 9741
mp 2562 9742 2662
spec 89 9435 597
mp 9729 9743 9744
mp 9693 9724 9745
= 9721 9416
= 9684 1
imp 9748 9703
spec 102 9721 597
spec 9749 9416 9750
+ 2051 9450
+ 2730 9752
= 1 387
= 387 1
+ 2730 1735
+ 9756 2732
+ 2739 2323
+ 2096 2740
+ 9758 9759
= 9760 1
+ 1735 2732
+ 2730 9762
+ 2323 9759
+ 2739 9764
= 9765 2748
+ 2323 2098
+ 2096 2339
= 9767 9768
spec 2355 2051 2356
spec 9769 2731 9770
refl 9763
law 9772
subst 9766 9762 9752 9771 9773
+ 9758 1
+ 2739 2339
= 9775 9776
spec 2789 1735 2790
spec 9777 2732 9778
subst 9761 9763 9753 9774 9779
+ 9756 9415
+ 9758 386
= 9782 9775
= 386 1
+ 2080 2818
* 9785 17
* 4090 104
= 9787 1
+ 2087 2957
+ 2090 2960
= 9790 1
+ 2051 2957
+ 2096 2960
= 9793 2098
refl 9792
law 9795
subst 9794 2957 2731 2976 9796
= 9790 2980
refl 9789
law 9799
subst 9798 2087 2051 2134 9800
subst 9791 9792 2732 9797 9801
= 4091 4095
spec 2147 2818 2148
spec 9803 17 9804
subst 9788 9789 2732 9802 9805
= 386 1779
= 385 1
+ 2080 244
= 4178 2156
refl 9809
law 9811
subst 9810 244 2818 2840 9812
= 385 3021
refl 9414
law 9815
subst 9814 2036 2080 2163 9816
subst 9808 9809 9785 9813 9817
refl 9415
law 9819
subst 9807 9414 9785 9818 9820
subst 9784 9786 2732 9806 9821
refl 9781
law 9823
subst 9783 9415 2732 9822 9824
+ 1 386
= 387 9826
= 382 1
+ 2122 528
* 9829 5
+ 1733 628
* 9831 17
= 9832 1
+ 2807 1747
+ 2810 1750
= 9835 1
+ 2730 1747
+ 2739 1750
= 9838 2748
refl 9837
law 9840
subst 9839 1747 1735 1815 9841
= 9835 1819
refl 9834
law 9844
subst 9843 2807 2730 2869 9845
subst 9836 9837 9756 9842 9846
* 9831 1
+ 2183 1809
= 9848 9849
spec 2881 528 2882
spec 9850 5 9851
subst 9833 9834 9756 9847 9852
= 382 1858
= 381 1
+ 2122 443
+ 1733 380
= 9857 2890
refl 9856
law 9859
subst 9858 443 528 1865 9860
= 381 1869
refl 9412
law 9863
subst 9862 1664 2122 2898 9864
subst 9855 9856 9829 9861 9865
refl 9413
law 9867
subst 9854 9412 9829 9866 9868
subst 9828 9830 9756 9853 9869
refl 9416
law 9871
subst 9827 9413 9756 9870 9872
subst 9755 9781 9757 9825 9873
subst 9755 9757 9753 9780 9874
subst 9754 9416 9753 9875 9872
+ 2913 9450
spec 2943 9450 2944
+ 2913 9435
+ 2916 9377
= 9880 2941
refl 9879
law 9882
subst 9881 9435 9450 9537 9883
= 9684 9541
refl 9721
law 9886
subst 9885 2546 2913 3115 9887
subst 9748 9879 9877 9884 9888
subst 9748 9877 9753 9878 9889
subst 9748 9753 9416 9876 9890
mp 9747 9751 9891
mp 9689 9746 9892
mp 9383 9683 9893
intro 9894
gen 9895
gen 9896
gen 9897
gen 9898
gen 9899
gen 9900
gen 9901
gen 9902
gen 9903
mp 401 9375 9904
intro 9905
* 250 5
+ 9907 1
= 9908 245
imp 9909 86
all 9910
imp 9911 86
= 243 9907
imp 9913 86
all 9914
imp 9915 86
+ 458 443
+ 9917 1
* 274 17
= 9918 9919
imp 9920 86
all 9921
imp 9922 86
+ 9919 1
= 9924 5
imp 9925 86
all 9926
imp 9927 86
= 9918 5
imp 9929 86
all 9930
imp 9931 86
imp 9928 9932
imp 9923 9933
+ 364 380
+ 9935 1
= 9936 17
imp 9937 86
all 9938
imp 9939 86
= 9936 5
imp 9941 86
all 9942
imp 9943 86
imp 100 9944
imp 9940 9945
all 9946
* 297 1
spec 117 318 597
spec 9947 9948 9949
spec 9934 320 9950
= 318 9948
= 242 1
imp 9953 9932
spec 102 318 597
spec 9954 9948 9955
+ 61 1777
= 1 9907
= 9907 1
+ 5 119
* 9960 1
* 335 5
= 9962 1
+ 56 317
+ 66 241
= 9965 1
+ 61 317
+ 490 241
+ 490 1
= 9968 9969
refl 9967
law 9971
subst 9970 317 1777 5106 9972
+ 1 241
= 9965 9974
refl 9964
law 9976
subst 9975 56 61 2255 9977
subst 9966 9967 9957 9973 9978
* 335 1
+ 67 2218
= 9980 9981
* 127 1
+ 319 56
= 9983 9984
all 9985
spec 77 5 597
spec 9986 119 9987
spec 9982 1 9988
subst 9963 9964 9957 9979 9989
= 9907 61
spec 9527 5 9528
refl 9948
law 9993
subst 9991 297 9960 9992 9994
subst 9959 9961 9957 9990 9995
subst 9958 9948 9957 9996 9994
+ 1777 61
+ 3739 1
+ 1 3739
= 9999 10000
spec 15 1777 597
spec 10001 61 10002
+ 1777 56
+ 3739 66
= 10005 9999
refl 10004
law 10007
subst 10006 56 61 2255 10008
+ 1 66
= 242 10010
refl 318
law 10012
subst 10011 317 1777 5106 10013
subst 9953 10004 9998 10009 10014
subst 9953 9998 9957 10003 10015
subst 9953 9957 9948 9997 10016
mp 9952 9956 10017
mp 9916 9951 10018
* 252 5
+ 10020 1
= 10021 245
imp 10022 86
all 10023
imp 10024 86
= 9908 10020
imp 10026 86
all 10027
imp 10028 86
* 276 17
= 9924 10030
imp 10031 86
all 10032
imp 10033 86
+ 10030 1
= 10035 5
imp 10036 86
all 10037
imp 10038 86
imp 10039 9928
imp 10034 10040
+ 363 119
* 10042 104
+ 10043 1
= 10044 17
imp 10045 86
all 10046
imp 10047 86
= 10044 5
imp 10049 86
all 10050
imp 10051 86
imp 100 10052
imp 10048 10053
all 10054
* 315 1
spec 117 9948 597
spec 10055 10056 10057
spec 10041 320 10058
* 276 5
= 9924 10060
imp 10061 86
all 10062
imp 10063 86
imp 100 10064
imp 280 10065
+ 10042 1
= 10067 1967
imp 10068 86
all 10069
imp 10070 86
* 10042 17
+ 10072 1
* 1967 5
= 10073 10074
imp 10075 86
all 10076
imp 10077 86
imp 100 10078
imp 10071 10079
all 10080
+ 361 240
+ 10082 1
= 10083 104
imp 10084 86
all 10085
imp 10086 86
* 10082 17
+ 10088 1
= 10089 140
imp 10090 86
all 10091
imp 10092 86
imp 100 10093
imp 10087 10094
all 10095
all 10096
spec 149 297 597
spec 10097 315 10098
spec 10081 1 10099
spec 10066 1 10100
mp 256 10101 597
mp 89 10102 2661
mp 10029 10059 10103
= 10056 320
= 10020 1
imp 10106 10039
spec 102 10056 597
spec 10107 320 10108
+ 1858 1779
= 1 245
= 245 1
+ 1779 1858
+ 2818 1
+ 1 2818
= 10114 10115
spec 15 1779 597
spec 10116 1858 10117
+ 1779 67
+ 2818 140
= 10120 10114
refl 10119
law 10122
subst 10121 67 1858 2208 10123
+ 1 140
= 245 10125
refl 320
law 10127
subst 10126 319 1779 4897 10128
subst 10112 10119 10113 10124 10129
subst 10112 10113 10110 10118 10130
subst 10111 320 10110 10131 10128
+ 17 104
* 10133 1
* 9494 5
= 10135 1
+ 67 319
+ 140 244
= 10138 1
+ 1858 319
+ 1760 244
+ 1760 1
= 10141 10142
refl 10140
law 10144
subst 10143 319 1779 4897 10145
+ 1 244
= 10138 10147
refl 10137
law 10149
subst 10148 67 1858 2208 10150
subst 10139 10140 10110 10146 10151
* 9494 1
+ 319 317
= 10153 10154
= 9948 318
all 10156
spec 77 17 597
spec 10157 104 10158
spec 10155 1 10159
subst 10136 10137 10110 10152 10160
= 10020 61
+ 1 119
= 120 10163
spec 15 104 597
spec 10164 17 10165
refl 10056
law 10167
subst 10162 315 10133 10166 10168
subst 10106 10134 10110 10161 10169
subst 10106 10110 320 10132 10170
mp 10105 10109 10171
mp 10025 10104 10172
mp 9912 10019 10173
intro 10174
gen 10175
gen 10176
gen 10177
gen 10178
gen 10179
mp 355 9906 10180
intro 10181
+ 335 104
+ 10183 1
+ 337 104
= 10184 10185
imp 10186 86
all 10187
imp 10188 86
+ 330 5
+ 10190 1
+ 17 363
+ 10192 5
= 10191 10193
imp 10194 86
all 10195
imp 10196 86
+ 330 1
= 10198 10192
imp 10199 86
all 10200
imp 10201 86
imp 10197 10202
+ 119 363
+ 10204 5
+ 10205 1
= 10206 18
imp 10207 86
all 10208
imp 10209 86
+ 10204 1
= 10211 17
imp 10212 86
all 10213
imp 10214 86
imp 10210 10215
all 10216
spec 158 9960 597
spec 10217 9526 10218
spec 10203 17 10219
+ 328 5
+ 10221 1
= 10222 10185
imp 10223 86
all 10224
imp 10225 86
= 10184 10221
imp 10227 86
all 10228
imp 10229 86
+ 330 119
+ 10231 1
+ 2441 17
= 10232 10233
imp 10234 86
all 10235
imp 10236 86
+ 10233 1
= 10238 5
imp 10239 86
all 10240
imp 10241 86
= 10232 5
imp 10243 86
all 10244
imp 10245 86
imp 10242 10246
imp 10237 10247
+ 9526 17
+ 10204 240
+ 10250 1
= 10251 17
imp 10252 86
all 10253
imp 10254 86
= 10251 5
imp 10256 86
all 10257
imp 10258 86
imp 100 10259
imp 10255 10260
all 10261
+ 9494 1
+ 9960 17
spec 117 10264 597
spec 10262 10263 10265
spec 10248 10249 10266
= 10264 10263
= 10183 1
imp 10269 10246
spec 102 10264 597
spec 10270 10263 10271
+ 119 18
+ 240 315
= 10274 1
+ 119 105
+ 240 297
= 10277 1
+ 1 9494
= 1 10221
= 10221 1
+ 104 10163
+ 119 8
+ 5 120
= 10283 10284
+ 240 8
+ 5 296
= 10286 10287
all 10288
spec 34 104 597
spec 10289 1 10290
spec 10285 119 10291
+ 104 120
+ 119 9516
= 10294 120
spec 9527 1 9528
refl 10293
law 10297
subst 10295 120 10163 10296 10298
+ 119 296
= 329 10300
+ 9516 1
= 10302 10286
all 10303
spec 23 104 597
spec 10304 119 10305
spec 10301 1 10306
subst 10281 10293 10282 10299 10307
subst 10281 10282 10279 10292 10308
refl 10263
law 10310
subst 10280 10263 10279 10309 10311
+ 119 308
+ 240 9960
= 10314 1
+ 1 252
+ 5 276
= 10317 8
refl 10316
law 10319
subst 10318 252 9494 9529 10320
+ 273 8
+ 273 1
+ 5 10323
= 10322 10324
all 10325
spec 34 119 597
spec 10326 1 10327
spec 10288 104 10328
subst 10315 10316 10279 10321 10329
= 10277 296
spec 10164 1 10165
refl 10276
law 10333
subst 10331 105 308 10332 10334
subst 10278 10313 10279 10330 10335
subst 10278 10279 10263 10312 10336
= 10274 296
= 1 297
refl 105
law 10340
subst 10339 105 18 597 10341
refl 10273
law 10343
subst 10338 18 105 10342 10344
subst 10275 10276 10263 10337 10345
+ 17 119
+ 5 10347
= 1 10274
+ 119 307
+ 240 10133
= 10351 1
+ 5 125
+ 240 104
+ 17 10354
= 10355 25
spec 9527 17 9528
refl 10353
law 10358
subst 10356 125 10347 10357 10359
+ 240 25
+ 17 296
= 10361 10362
spec 10326 5 10327
spec 10363 17 10364
subst 10352 10353 10348 10360 10365
= 105 308
spec 15 17 597
spec 10367 5 10368
subst 10338 18 307 10369 10344
subst 10275 10350 10348 10366 10370
subst 10349 10273 10348 10371 10344
= 336 10362
+ 104 8
= 151 10374
all 10375
spec 23 5 597
spec 10376 119 10377
spec 10373 17 10378
subst 10269 10353 10348 10360 10379
subst 10269 10348 10273 10372 10380
subst 10269 10273 10263 10346 10381
mp 10268 10272 10382
mp 10230 10267 10383
= 10191 10185
imp 10385 86
all 10386
imp 10387 86
= 10222 10190
imp 10389 86
all 10390
imp 10391 86
+ 10204 17
= 10238 10393
imp 10394 86
all 10395
imp 10396 86
+ 10393 1
= 10398 5
imp 10399 86
all 10400
imp 10401 86
imp 10402 10242
imp 10397 10403
+ 2443 104
+ 10405 1
= 10406 17
imp 10407 86
all 10408
imp 10409 86
= 10406 5
imp 10411 86
all 10412
imp 10413 86
imp 100 10414
imp 10410 10415
all 10416
spec 117 10263 597
spec 10417 336 10418
spec 10404 10249 10419
+ 2441 1
= 10421 10204
imp 10422 86
all 10423
imp 10424 86
= 10238 10205
imp 10426 86
all 10427
imp 10428 86
imp 100 10429
imp 10425 10430
+ 2443 1
+ 240 361
= 10432 10433
imp 10434 86
all 10435
imp 10436 86
+ 2443 17
+ 10438 1
+ 10433 5
= 10439 10440
imp 10441 86
all 10442
imp 10443 86
imp 100 10444
imp 10437 10445
all 10446
+ 363 361
+ 10448 1
= 10449 104
imp 10450 86
all 10451
imp 10452 86
+ 10448 17
+ 10454 1
= 10455 127
imp 10456 86
all 10457
imp 10458 86
imp 100 10459
imp 10453 10460
all 10461
all 10462
spec 136 9494 597
spec 10463 335 10464
spec 10447 1 10465
spec 10431 1 10466
mp 334 10467 597
mp 89 10468 2661
mp 10392 10420 10469
= 336 10249
= 10190 1
imp 10472 10402
spec 102 336 597
spec 10473 10249 10474
+ 1 335
= 1 10185
= 10185 1
+ 1 250
+ 5 274
= 10480 8
+ 1 273
= 10323 10482
spec 15 240 597
spec 10483 17 10484
refl 10479
law 10486
subst 10481 250 335 10485 10487
+ 337 1
= 10489 10324
spec 23 1 597
spec 22 240 10491
spec 10490 17 10492
subst 10478 10479 10476 10488 10493
refl 10249
law 10495
subst 10477 10249 10476 10494 10496
+ 17 9526
+ 5 105
= 10374 10499
all 10285
spec 34 17 597
spec 10501 1 10502
spec 10500 240 10503
+ 104 281
= 10505 105
spec 10483 1 10484
refl 10362
law 10508
subst 10506 296 9526 10507 10509
+ 104 10323
= 10198 10511
+ 297 1
= 10513 10283
all 10514
spec 23 17 597
spec 10515 240 10516
spec 10512 1 10517
subst 10472 10362 10498 10510 10518
subst 10472 10498 10476 10504 10519
subst 10472 10476 10249 10497 10520
mp 10471 10475 10521
mp 10388 10470 10522
mp 10226 10384 10523
mp 10189 10220 10524
intro 10525
intro 10526
gen 10527
gen 10528
gen 10529
gen 10530
gen 10531
gen 10532
mp 349 10182 10533
intro 10534
subst 9991 297 315 597 9994
subst 9959 10056 320 10171 10536
subst 9953 9948 320 10537 10017
intro 10538
gen 10539
gen 10540
gen 10541
gen 10542
gen 10543
mp 327 10535 10544
intro 10545
= 10133 1
= 315 1
subst 10548 105 308 10332 10342
= 1 315
refl 18
law 10551
subst 10550 18 307 10369 10552
subst 10547 18 308 10549 10553
intro 10554
gen 10555
gen 10556
gen 10557
gen 10558
mp 314 10546 10559
intro 10560
+ 296 315
+ 297 315
= 10562 10563
= 282 251
= 281 250
imp 10565 10566
+ 363 17
+ 10568 1
= 10569 8
= 10568 5
imp 10570 10571
all 10572
spec 40 296 597
spec 10573 297 10574
spec 10567 315 10575
mp 10564 10576 597
intro 10577
+ 281 252
= 10579 1
+ 250 105
+ 274 297
= 10582 1
+ 252 18
+ 276 315
= 10585 1
+ 17 9494
+ 5 10587
+ 250 252
= 1 10589
= 10589 1
+ 9960 10133
+ 335 9494
= 10593 1
+ 119 10133
+ 5 10595
+ 240 9494
+ 17 10597
= 10598 25
= 10597 1
+ 17 252
+ 104 276
= 10602 105
refl 10601
law 10604
subst 10603 252 9494 9529 10605
+ 240 105
+ 104 296
= 10607 10608
spec 10326 17 10327
spec 10609 104 10610
subst 10600 10601 10587 10606 10611
refl 10596
law 10613
subst 10599 10595 10587 10612 10614
spec 10373 10133 10378
subst 10594 10596 10588 10615 10616
+ 9960 315
+ 335 252
= 10619 336
refl 10618
law 10621
subst 10620 315 10133 10166 10622
= 10589 10316
refl 10563
law 10625
subst 10624 297 9960 9992 10626
subst 10591 10618 10592 10623 10627
subst 10591 10592 10588 10617 10628
subst 10590 10563 10588 10629 10626
+ 9494 307
+ 328 10133
= 10632 1
+ 104 10348
+ 104 240
+ 17 10635
+ 119 10636
= 10637 1
+ 104 10347
+ 5 10639
+ 119 10635
+ 17 10641
= 10642 25
= 10276 10293
spec 10289 17 10290
spec 10644 119 10645
refl 10640
law 10647
subst 10643 10639 10587 10646 10648
+ 119 25
+ 17 120
= 10650 10651
spec 10289 5 10290
spec 10652 10347 10653
subst 10638 10640 10588 10649 10654
+ 104 10350
+ 119 10351
= 10657 120
refl 10656
law 10659
subst 10658 10350 10348 10366 10660
spec 10301 307 10306
subst 10633 10656 10634 10661 10662
subst 10633 10634 10588 10655 10663
+ 9494 18
+ 328 315
= 10666 329
refl 10665
law 10668
subst 10667 18 307 10369 10669
+ 1 315
= 10585 10671
refl 10584
law 10673
subst 10672 252 9494 9529 10674
subst 10586 10665 10631 10670 10675
subst 10586 10631 10588 10664 10676
subst 10586 10588 10563 10630 10677
+ 1 297
= 10679 10585
= 1 274
refl 250
law 10682
subst 10681 250 252 597 10683
+ 276 1
= 10685 10585
subst 10686 18 105 10342 10674
subst 10680 252 250 10684 10687
subst 10583 10584 10563 10678 10688
+ 1 10636
= 1 10582
+ 335 308
+ 330 9960
= 10693 1
+ 1 10635
+ 17 10695
spec 10500 10635 10503
+ 240 308
+ 17 10698
+ 273 9960
+ 104 10700
= 10701 105
= 10700 1
+ 1 10354
+ 273 119
+ 5 10705
= 10706 8
spec 10483 104 10484
refl 10704
law 10709
subst 10707 10354 10635 10708 10710
+ 363 8
+ 5 2475
= 10712 10713
all 10714
spec 34 240 597
spec 10715 1 10716
spec 10325 104 10717
subst 10703 10704 10695 10711 10718
refl 10699
law 10720
subst 10702 10698 10695 10719 10721
spec 10512 308 10517
subst 10694 10699 10696 10722 10723
subst 10694 10696 10690 10697 10724
+ 335 105
+ 330 297
= 10727 10198
refl 10726
law 10729
subst 10728 105 308 10332 10730
= 10582 10679
refl 10581
law 10733
subst 10732 250 335 10485 10734
subst 10583 10726 10692 10731 10735
subst 10583 10692 10690 10725 10736
subst 10691 10581 10690 10737 10734
+ 9526 10133
+ 337 9494
= 10740 1
+ 1 10351
+ 273 9494
+ 5 10743
= 10744 8
= 10743 1
+ 104 10705
= 10747 105
refl 10355
law 10749
subst 10748 10354 10635 10708 10750
+ 273 105
= 10752 10511
spec 10715 17 10716
spec 10753 104 10754
subst 10746 10355 10636 10751 10755
refl 10742
law 10757
subst 10745 10351 10636 10756 10758
spec 10490 10133 10492
subst 10741 10742 10690 10759 10760
+ 9526 315
+ 337 252
= 10763 10489
refl 10762
law 10765
subst 10764 315 10133 10166 10766
= 10579 10316
refl 10562
law 10769
subst 10768 296 9526 10507 10770
subst 10580 10762 10739 10767 10771
subst 10580 10739 10690 10761 10772
subst 10580 10690 10581 10738 10773
subst 10580 10581 10563 10689 10774
mp 10564 10578 10775
intro 10776
intro 10777
gen 10778
gen 10779
gen 10780
gen 10781
gen 10782
gen 10783
mp 306 10561 10784
intro 10785
+ 281 104
+ 10787 1
+ 250 104
= 10788 10789
imp 10790 86
all 10791
imp 10792 86
+ 10568 5
+ 10794 1
+ 274 5
= 10795 10796
imp 10797 86
all 10798
imp 10799 86
= 10569 274
imp 10801 86
all 10802
imp 10803 86
imp 10800 10804
+ 361 104
+ 10806 5
+ 10807 1
= 10808 18
imp 10809 86
all 10810
imp 10811 86
+ 10806 1
= 10813 17
imp 10814 86
all 10815
imp 10816 86
imp 10812 10817
all 10818
spec 158 296 597
spec 10819 297 10820
spec 10805 17 10821
+ 10796 1
= 10823 10789
imp 10824 86
all 10825
imp 10826 86
= 10788 10796
imp 10828 86
all 10829
imp 10830 86
+ 10568 119
+ 10832 1
+ 10042 17
= 10833 10834
imp 10835 86
all 10836
imp 10837 86
+ 10834 1
= 10839 5
imp 10840 86
all 10841
imp 10842 86
= 10833 5
imp 10844 86
all 10845
imp 10846 86
imp 10843 10847
imp 10838 10848
+ 297 17
+ 10806 240
+ 10851 1
= 10852 17
imp 10853 86
all 10854
imp 10855 86
= 10852 5
imp 10857 86
all 10858
imp 10859 86
imp 100 10860
imp 10856 10861
all 10862
+ 296 17
spec 117 10864 597
spec 10863 251 10865
spec 10849 10850 10866
= 10864 251
= 10787 1
imp 10869 10847
spec 102 10864 597
spec 10870 251 10871
= 1 10796
= 10796 1
= 10796 13
refl 251
law 10876
subst 10875 250 335 10485 10877
subst 10874 336 10476 10520 10878
subst 10873 251 10476 10879 10877
= 10787 308
refl 10864
law 10882
subst 10881 296 9526 10507 10883
subst 10869 10249 10476 10494 10884
subst 10869 10476 251 10880 10885
mp 10868 10872 10886
mp 10831 10867 10887
+ 276 5
+ 10889 1
= 10890 10789
imp 10891 86
all 10892
imp 10893 86
= 10823 10889
imp 10895 86
all 10896
imp 10897 86
+ 1967 17
= 10839 10899
imp 10900 86
all 10901
imp 10902 86
+ 10899 1
= 10904 5
imp 10905 86
all 10906
imp 10907 86
imp 10908 10843
imp 10903 10909
+ 10082 104
+ 10911 1
= 10912 17
imp 10913 86
all 10914
imp 10915 86
= 10912 5
imp 10917 86
all 10918
imp 10919 86
imp 100 10920
imp 10916 10921
all 10922
+ 252 1
spec 117 251 597
spec 10923 10924 10925
spec 10910 10850 10926
+ 1967 5
= 10839 10928
imp 10929 86
all 10930
imp 10931 86
imp 100 10932
imp 10071 10933
= 10083 1949
imp 10935 86
all 10936
imp 10937 86
+ 10082 17
+ 10939 1
+ 1949 5
= 10940 10941
imp 10942 86
all 10943
imp 10944 86
imp 100 10945
imp 10938 10946
all 10947
+ 356 273
+ 10949 1
= 10950 104
imp 10951 86
all 10952
imp 10953 86
+ 10949 17
+ 10955 1
= 10956 127
imp 10957 86
all 10958
imp 10959 86
imp 100 10960
imp 10954 10961
all 10962
all 10963
spec 136 250 597
spec 10964 252 10965
spec 10948 1 10966
spec 10934 1 10967
mp 280 10968 597
mp 89 10969 2661
mp 10898 10927 10970
= 10924 10850
= 10889 1
imp 10973 10908
spec 102 10924 597
spec 10974 10850 10975
= 1 10789
= 10789 1
= 10789 308
refl 10850
law 10980
subst 10979 297 9960 9992 10981
subst 10978 10264 10348 10380 10982
subst 10977 10850 10348 10983 10981
subst 10275 10348 10850 10984 10371
subst 10331 105 18 597 10334
subst 10278 10273 10850 10985 10986
= 1 10277
subst 10988 10276 10279 10336 10334
= 10889 13
refl 10924
law 10991
subst 10990 252 9494 9529 10992
subst 10973 10263 10279 10309 10993
subst 10973 10279 10276 10989 10994
subst 10973 10276 10850 10987 10995
mp 10972 10976 10996
mp 10894 10971 10997
mp 10827 10888 10998
mp 10793 10822 10999
intro 11000
intro 11001
gen 11002
gen 11003
gen 11004
gen 11005
gen 11006
gen 11007
mp 294 10786 11008
intro 11009
* 51 51
+ 11011 1
= 11012 66
imp 11013 86
all 11014
imp 11015 86
= 218 11011
imp 11017 86
all 11018
imp 11019 86
= 11012 5
imp 11021 86
all 11022
imp 11023 86
imp 11024 239
imp 11020 11025
imp 100 239
imp 222 11027
all 11028
spec 117 51 597
spec 11029 11011 11030
spec 11026 56 11031
= 51 11011
= 51 1
imp 11034 239
spec 102 51 597
spec 11035 11011 11036
= 1 11011
spec 53 51 597
refl 11011
law 11040
subst 11038 11011 51 11039 11041
mp 11033 11037 11042
mp 11020 11032 11043
= 11012 140
imp 11045 86
all 11046
imp 11047 86
imp 239 11048
imp 413 11049
* 51 17
+ 11051 1
= 11052 244
imp 11053 86
all 11054
imp 11055 86
imp 100 11056
imp 409 11057
all 11058
= 11052 140
imp 11060 86
all 11061
imp 11062 86
imp 100 11063
imp 413 11064
all 11065
all 11066
spec 149 51 597
spec 11067 5 11068
spec 11059 51 11069
spec 11050 1 11070
mp 222 11071 597
mp 239 11072 597
mp 11016 11044 11073
intro 11074
intro 11075
gen 11076
gen 11077
mp 271 11010 11078
intro 11079
s 252
+ 11081 1
= 11082 250
imp 11083 86
all 11084
imp 11085 86
imp 11086 86
s 276
+ 11088 1
= 11089 5
imp 11090 86
all 11091
imp 11092 86
imp 11093 86
= 8 276
imp 11095 86
all 11096
imp 11097 86
imp 11094 11098
spec 210 315 597
spec 11099 297 11100
s 10020
+ 11102 1
= 11103 10020
imp 11104 86
all 11105
imp 11106 86
spec 173 10056 597
= 11103 9907
imp 11109 86
all 11110
imp 11111 86
s 10030
+ 11113 1
= 11114 9919
imp 11115 86
all 11116
imp 11117 86
= 11114 5
imp 11119 86
all 11120
imp 11121 86
imp 9928 11122
imp 11118 11123
* 1967 104
s 11125
+ 11126 1
= 11127 17
imp 11128 86
all 11129
imp 11130 86
= 11127 5
imp 11132 86
all 11133
imp 11134 86
imp 100 11135
imp 11131 11136
all 11137
s 10056
spec 117 11139 597
spec 11138 9948 11140
spec 11124 10056 11141
= 11089 274
imp 11143 86
all 11144
imp 11145 86
* 274 5
= 11114 11147
imp 11148 86
all 11149
imp 11150 86
imp 100 11151
imp 222 11152
imp 11146 11153
s 1967
+ 11155 1
= 11156 10042
imp 11157 86
all 11158
imp 11159 86
s 1968
+ 11161 1
* 10042 5
= 11162 11163
imp 11164 86
all 11165
imp 11166 86
imp 100 11167
imp 222 11168
imp 11160 11169
all 11170
s 1949
+ 11172 1
= 11173 104
imp 11174 86
all 11175
imp 11176 86
* 1949 17
s 11178
+ 11179 1
= 11180 140
imp 11181 86
all 11182
imp 11183 86
imp 100 11184
imp 222 11185
imp 11177 11186
all 11187
all 11188
spec 234 315 597
spec 11189 297 11190
spec 11171 1 11191
spec 11154 1 11192
mp 11086 11193 597
mp 239 11194 597
mp 89 11195 2661
mp 11112 11142 11196
= 243 10020
imp 11198 86
all 11199
imp 11200 86
= 9908 242
imp 11202 86
all 11203
imp 11204 86
= 9924 9917
imp 11206 86
all 11207
imp 11208 86
imp 9932 9928
imp 11209 11210
spec 10055 318 10057
spec 11211 10056 11212
imp 9959 9928
spec 102 9948 597
spec 11214 318 11215
= 1 242
subst 11217 318 9957 10016 10013
subst 9959 9957 318 11218 9996
mp 10156 11216 11219
mp 11205 11213 11220
+ 245 1
= 11222 10020
imp 11223 86
all 11224
imp 11225 86
+ 384 138
= 9918 11227
imp 11228 86
all 11229
imp 11230 86
+ 11227 1
= 11232 5
imp 11233 86
all 11234
imp 11235 86
imp 11236 9932
imp 11231 11237
spec 9947 320 9949
spec 11238 10056 11239
mp 249 11240 597
= 320 10056
imp 10112 11236
spec 102 320 597
spec 11243 10056 11244
= 1 10020
subst 11246 10056 10110 10170 10168
subst 10112 10110 10056 11247 10131
mp 11242 11245 11248
mp 11226 11241 11249
mp 11201 11221 11250
mp 10029 11197 11251
mp 11107 11108 11252
intro 11253
mp 11087 11101 11254
intro 11255
intro 11256
gen 11257
gen 11258
gen 11259
gen 11260
gen 11261
mp 263 11080 11262
intro 11263
* 212 17
+ 11265 1
= 11266 140
imp 11267 86
all 11268
imp 11269 86
= 224 11265
imp 11271 86
all 11272
imp 11273 86
s 371
+ 11275 1
s 240
* 11277 104
= 11276 11278
imp 11279 86
all 11280
imp 11281 86
+ 11278 1
= 11283 5
imp 11284 86
all 11285
imp 11286 86
= 11276 5
imp 11288 86
all 11289
imp 11290 86
imp 11287 11291
imp 11282 11292
s 1314
+ 11294 1
= 11295 17
imp 11296 86
all 11297
imp 11298 86
= 11295 5
imp 11300 86
all 11301
imp 11302 86
imp 100 11303
imp 11299 11304
all 11305
s 104
* 11307 5
s 140
spec 117 11309 597
spec 11306 11308 11310
spec 11293 67 11311
+ 138 51
+ 11313 1
= 11314 11265
imp 11315 86
all 11316
imp 11317 86
= 224 11313
imp 11319 86
all 11320
imp 11321 86
+ 371 51
= 11276 11323
imp 11324 86
all 11325
imp 11326 86
+ 11323 1
= 11328 5
imp 11329 86
all 11330
imp 11331 86
imp 11332 11291
imp 11327 11333
+ 140 51
spec 11306 11335 11310
spec 11334 11308 11336
= 11309 11335
= 223 1
imp 11339 11291
spec 102 11309 597
spec 11340 11335 11341
+ 51 1760
= 1 11313
= 11313 1
+ 1760 51
+ 518 1
+ 1 518
= 11347 11348
spec 15 1760 597
spec 11349 51 11350
+ 1 51
= 11313 11352
refl 11335
law 11354
subst 11353 140 1760 1805 11355
subst 11345 11346 11343 11351 11356
subst 11344 11335 11343 11357 11355
s 1760
+ 518 51
= 1 11360
= 11360 1
+ 1760 0
s 11363
+ 518 0
s 11365
= 11366 177
add0 1760
law 11368
refl 11364
law 11370
subst 11367 11363 1760 11369 11371
addS 1760 0
law 11373
subst 11362 11364 11359 11372 11374
refl 11346
law 11376
subst 11361 11346 11359 11375 11377
= 223 177
refl 11309
law 11380
subst 11379 140 1760 1805 11381
subst 11339 11359 11346 11378 11382
subst 11339 11346 11343 11351 11383
subst 11339 11343 11335 11358 11384
mp 11338 11342 11385
mp 11322 11337 11386
+ 138 17
+ 11388 1
= 11389 11265
imp 11390 86
all 11391
imp 11392 86
= 11314 11388
imp 11394 86
all 11395
imp 11396 86
+ 371 104
= 11328 11398
imp 11399 86
all 11400
imp 11401 86
+ 11398 1
= 11403 5
imp 11404 86
all 11405
imp 11406 86
imp 11407 11332
imp 11402 11408
+ 1314 51
+ 11410 1
= 11411 17
imp 11412 86
all 11413
imp 11414 86
= 11411 5
imp 11416 86
all 11417
imp 11418 86
imp 100 11419
imp 11415 11420
all 11421
+ 140 5
spec 117 11335 597
spec 11422 11423 11424
spec 11409 11308 11425
= 139 138
imp 11427 86
all 11428
imp 11429 86
+ 371 1
= 11431 371
imp 11432 86
all 11433
imp 11434 86
+ 371 5
= 11328 11436
imp 11437 86
all 11438
imp 11439 86
imp 239 11440
imp 11435 11441
+ 1314 1
= 11443 1314
imp 11444 86
all 11445
imp 11446 86
+ 1314 17
+ 11448 1
+ 1314 5
= 11449 11450
imp 11451 86
all 11452
imp 11453 86
imp 100 11454
imp 11447 11455
all 11456
+ 1337 1
= 11458 104
imp 11459 86
all 11460
imp 11461 86
+ 1337 17
+ 11463 1
= 11464 127
imp 11465 86
all 11466
imp 11467 86
imp 100 11468
imp 11462 11469
all 11470
all 11471
spec 136 140 597
spec 11472 140 11473
spec 11457 51 11474
spec 11442 5 11475
spec 89 140 597
mp 11430 11476 11477
mp 222 11478 597
mp 11397 11426 11479
= 11423 11308
= 11388 1
imp 11482 11407
spec 102 11423 597
spec 11483 11308 11484
+ 5 1760
= 1 11265
= 11265 1
+ 51 104
* 11489 5
+ 51 119
* 11491 17
= 11492 1
* 51 5
+ 11494 140
+ 11051 138
= 11496 1
+ 5 140
+ 17 138
= 11499 25
refl 11498
law 11501
subst 11500 140 1760 1805 11502
= 11496 2161
spec 53 5 597
refl 11495
law 11506
subst 11504 11494 5 11505 11507
subst 11497 11498 11486 11503 11508
* 11491 1
+ 52 317
= 11510 11511
+ 51 5
* 11513 1
+ 52 56
= 11514 11515
all 11516
spec 77 51 597
spec 11517 104 11518
spec 11512 5 11519
subst 11493 11495 11486 11509 11520
= 11265 1858
= 212 1
+ 104 51
spec 10164 51 10165
+ 119 51
= 1 11526
= 11526 1
+ 104 0
s 11529
+ 119 0
s 11531
= 11532 177
add0 104
law 11534
refl 11530
law 11536
subst 11533 11529 104 11535 11537
addS 104 0
law 11539
subst 11528 11530 11307 11538 11540
refl 11524
law 11542
subst 11527 11524 11307 11541 11543
subst 11523 11524 11489 11525 11544
refl 11308
law 11546
subst 11522 11307 11489 11545 11547
subst 11488 11490 11486 11521 11548
subst 11487 11308 11486 11549 11547
+ 1760 5
spec 11349 5 11350
= 11388 42
refl 11423
law 11554
subst 11553 140 1760 1805 11555
subst 11482 11551 11486 11552 11556
subst 11482 11486 11308 11550 11557
mp 11481 11485 11558
mp 11393 11480 11559
mp 11318 11387 11560
mp 11274 11312 11561
+ 11277 1
= 11563 119
imp 11564 86
all 11565
imp 11566 86
= 11283 244
imp 11568 86
all 11569
imp 11570 86
imp 113 11571
imp 11567 11572
s 273
+ 11574 1
= 11575 240
imp 11576 86
all 11577
imp 11578 86
* 11574 17
+ 11580 1
= 11581 241
imp 11582 86
all 11583
imp 11584 86
imp 100 11585
imp 11579 11586
all 11587
s 363
+ 11589 1
= 11590 104
imp 11591 86
all 11592
imp 11593 86
* 11589 17
+ 11595 1
= 11596 140
imp 11597 86
all 11598
imp 11599 86
imp 100 11600
imp 11594 11601
all 11602
all 11603
spec 149 11307 597
spec 11604 17 11605
spec 11588 5 11606
spec 11573 1 11607
mp 217 11608 597
mp 100 11609 597
mp 11270 11562 11610
intro 11611
intro 11612
intro 11613
gen 11614
gen 11615
gen 11616
gen 11617
mp 235 11264 11618
intro 11619
imp 188 86
spec 206 1 597
spec 205 5 11622
mp 11621 11623 597
mp 196 597 11624
intro 11625
dne 11626
intro 11627
gen 11628
gen 11629
mp 211 11620 11630
intro 11631
= 1 5
imp 11633 86
spec 199 1 597
spec 198 5 11635
imp 113 86
= 8 104
imp 11638 86
all 11639
imp 11640 86
imp 11637 11641
spec 190 5 597
spec 11642 1 11643
mp 184 11644 597
mp 188 11636 11645
imp 1546 113
spec 102 5 597
spec 11647 1 11648
refl 1
law 11650
subst 11633 1 5 597 11651
mp 96 11649 11652
mp 100 597 11653
intro 11654
mp 11634 11646 11655
intro 11656
gen 11657
gen 11658
mp 207 11632 11659
intro 11660
+ 11307 1
= 11662 17
imp 11663 86
all 11664
imp 11665 86
spec 182 1 597
mp 176 11667 597
spec 215 1 597
+ 212 5
= 11670 1
= 1 104
= 1 125
refl 127
law 11674
subst 11673 127 17 597 11675
refl 17
law 11677
subst 11672 17 127 11676 11678
= 11670 120
= 1 17
refl 5
law 11682
subst 11681 5 177 597 11683
+ 51 308
+ 104 177
+ 119 6
= 1 11687
= 11687 1
+ 104 218
+ 119 11513
= 11691 1
+ 51 105
+ 51 297
= 11694 218
refl 11693
law 11696
subst 11695 105 308 10332 11697
+ 119 218
+ 51 120
= 11699 11700
spec 10289 51 10290
spec 11701 1 11702
subst 11692 11693 11685 11698 11703
= 11687 120
= 6 1
spec 15 1 597
spec 14 51 11707
+ 5 51
= 1 11709
= 11709 1
+ 1 0
s 11712
s 589
= 11714 177
add0 1
law 11716
refl 11713
law 11718
subst 11715 11712 1 11717 11719
addS 1 0
law 11721
subst 11711 11713 177 11720 11722
refl 11352
law 11724
subst 11710 11352 177 11723 11725
subst 11706 11352 218 11708 11726
refl 11686
law 11728
subst 11705 177 218 11727 11729
subst 11689 11690 11685 11704 11730
subst 11688 11686 11685 11731 11729
+ 11489 1
+ 11491 5
= 11734 1
+ 11491 1
= 11736 11700
+ 11513 1
+ 51 8
= 11738 11739
all 11740
spec 23 51 597
spec 11741 104 11742
spec 11737 1 11743
subst 11735 11693 11685 11698 11744
= 11670 13
refl 11662
law 11747
subst 11746 11307 11489 11545 11748
subst 11671 11733 11685 11745 11749
subst 11671 11685 11686 11732 11750
subst 11680 177 5 11684 11751
subst 11671 127 17 11679 11752
mp 11663 11669 11753
intro 11754
mp 217 597 11755
intro 11756
gen 11757
mp 180 11668 11758
intro 11759
dne 11760
mp 11666 597 11761
intro 11762
= 104 1
= 104 105
subst 11633 1 0 597 11651
= 1 11529
add0 17
law 11768
refl 1544
law 11770
subst 11767 1544 17 11769 11771
subst 11765 0 1 11766 11772
subst 11764 25 5 597 11773
mp 37 597 11774
intro 11775
dne 11776
mp 11666 597 11777
intro 11778
mp 176 11763 11779
intro 11780
dne 11781
mp 11666 597 11782
intro 11783
gen 11784
mp 99 597 11785
intro 11786
dne 11787
intro 11788
intro 11789
gen 11790
gen 11791
mp 200 11661 11792
intro 11793
= 8 160
imp 11795 86
all 11796
imp 11797 86
imp 208 11798
all 11799
imp 190 11800
all 11801
imp 94 86
= 8 0
imp 11804 86
all 11805
imp 11806 86
imp 11803 11807
all 11808
ind 190
spec 94 1 597
mp 94 597 11811
intro 11812
dne 11813
intro 11814
gen 11815
mp 11809 11810 11816
= 25 11307
imp 11818 86
all 11819
imp 11820 86
= 8 212
imp 11822 86
all 11823
imp 11824 86
spec 167 1 597
spec 166 17 11826
imp 2676 86
= 8 119
imp 11829 86
all 11830
imp 11831 86
imp 11828 11832
spec 11833 1 597
= 213 5
imp 11835 86
all 11836
imp 11837 86
= 213 6
imp 11839 86
all 11840
imp 11841 86
imp 2676 11842
spec 167 17 597
spec 11843 1 11844
mp 113 11845 597
subst 11838 177 5 11684 11846
mp 11666 597 11847
intro 11848
mp 11637 11834 11849
mp 11641 11827 11850
subst 11825 177 5 11684 11851
mp 11821 597 11852
intro 11853
gen 11854
mp 180 11668 11855
intro 11856
dne 11857
mp 11798 597 11858
intro 11859
= 8 11307
imp 11861 86
all 11862
imp 11863 86
spec 94 6 597
subst 11864 0 1 11766 11865
mp 11798 597 11866
intro 11867
mp 176 11860 11868
intro 11869
dne 11870
intro 11871
gen 11872
intro 11873
gen 11874
mp 11802 11817 11875
mp 191 11794 11876
intro 11877
= 177 0
imp 11879 86
= 6 177
imp 11881 86
all 11882
imp 11883 86
imp 11880 11884
imp 182 11885
all 11886
= 0 0
imp 11888 86
= 0 177
imp 11890 86
all 11891
imp 11892 86
imp 11889 11893
ind 182
refl 0
law 11896
mp 11888 597 11897
intro 11898
dne 11899
intro 11900
mp 11894 11895 11901
= 177 177
spec 11882 1 597
refl 177
law 11905
mp 11903 11904 11906
intro 11907
intro 11908
intro 11909
gen 11910
mp 11887 11902 11911
mp 183 11878 11912
intro 11913
nz 1
law 11915
+ 5 177
= 11917 589
+ 1 6
= 11919 11712
= 6 0
imp 11920 11921
+ 1 160
= 11923 13
= 160 5
imp 11924 11925
all 11926
spec 46 177 597
spec 11927 0 11928
spec 11922 5 11929
+ 17 6
= 11931 1
+ 160 5
= 11933 1
subst 11934 5 589 1567 597
+ 51 13
= 1 11933
+ 51 17
+ 11938 5
= 11939 1
+ 51 18
= 11941 218
= 25 42
spec 15 5 597
spec 11943 1 11944
refl 11739
law 11946
subst 11942 8 13 11945 11947
+ 11938 1
+ 51 25
= 11949 11950
spec 11741 5 11742
spec 11951 1 11952
subst 11940 11739 11936 11948 11953
= 11933 13
= 160 1
spec 11943 51 11944
+ 17 51
= 1 11958
= 11958 1
s 1544
= 11961 177
refl 11714
law 11963
subst 11962 589 5 1564 11964
addS 5 0
law 11966
subst 11960 11714 6 11965 11967
refl 11709
law 11969
subst 11959 11709 6 11968 11970
subst 11956 11709 11513 11957 11971
refl 7
law 11973
subst 11955 6 11513 11972 11974
subst 11934 11738 11936 11954 11975
subst 11937 7 11936 11976 11974
+ 5 218
+ 17 11513
= 11979 1
+ 17 218
= 11981 11950
all 10500
spec 34 5 597
spec 11983 51 11984
spec 11982 1 11985
subst 11980 11739 11936 11948 11986
= 11931 25
refl 11917
law 11989
subst 11988 177 218 11727 11990
subst 11932 11978 11936 11987 11991
subst 11932 11936 7 11977 11992
subst 11932 7 589 11935 11993
mp 11918 11930 11994
mp 11879 11916 11995
mp 86 597 11996
intro 11997
gen 11998
mp 171 597 11999
intro 12000
dne 12001
intro 12002
gen 12003
mp 174 11914 12004
intro 12005
= 11662 160
imp 12007 86
all 12008
imp 12009 86
spec 12008 1 597
+ 11307 5
= 12012 177
= 1 127
refl 25
law 12015
subst 12014 25 5 597 12016
subst 11681 5 25 12017 11683
= 12012 1
+ 51 42
s 25
s 127
= 1 12022
= 12022 1
+ 42 51
+ 5 104
+ 12026 51
= 12027 1
+ 1 11938
= 11978 11739
spec 34 1 597
spec 33 51 12031
spec 12030 17 12032
+ 1 11958
+ 5 11524
= 12035 8
spec 10367 51 10368
refl 12034
law 12038
subst 12036 11958 11938 12037 12039
+ 12026 1
= 12041 10499
spec 22 17 10491
spec 12042 51 12043
subst 12028 12034 12029 12040 12044
subst 12028 12029 12020 12033 12045
s 42
= 1 12027
+ 42 0
s 12049
+ 12026 0
s 12051
= 12052 177
add0 42
law 12054
refl 12050
law 12056
subst 12053 12049 42 12055 12057
addS 42 0
law 12059
subst 12028 12050 12047 12058 12060
refl 12025
law 12062
subst 12048 12025 12047 12061 12063
= 12022 177
spec 10367 1 10368
refl 12021
law 12067
subst 12065 25 42 12066 12068
subst 12024 12047 12025 12064 12069
subst 12024 12025 12020 12046 12070
subst 12023 12021 12020 12071 12068
+ 11489 5
= 12073 1
+ 51 127
= 12075 218
refl 11950
law 12077
subst 12076 25 42 12066 12078
= 11733 11693
spec 11741 17 11742
spec 12080 1 12081
subst 12074 11950 12020 12079 12082
= 12012 13
= 11307 1
= 1 11524
= 11524 1
= 11530 177
refl 11961
law 12089
subst 12088 1544 17 11769 12090
addS 17 0
law 12092
subst 12087 11961 160 12091 12093
refl 11958
law 12095
subst 12086 11958 160 12094 12096
subst 12085 11958 11938 12037 12097
refl 161
law 12099
subst 12084 160 11938 12098 12100
subst 12019 11949 12020 12083 12101
subst 12019 12020 12021 12072 12102
subst 12013 25 5 12018 12103
mp 162 12011 12104
intro 12105
mp 12010 597 12106
intro 12107
gen 12108
mp 99 597 12109
intro 12110
dne 12111
intro 12112
gen 12113
gen 12114
mp 168 12006 12115
intro 12116
spec 122 1 597
+ 105 5
= 12119 18
= 10513 105
= 297 104
imp 12121 12122
= 251 8
= 250 5
imp 12124 12125
all 12126
spec 40 105 597
spec 12127 17 12128
spec 12123 5 12129
= 10850 1
+ 1 12026
+ 125 5
= 1 12133
= 12133 1
+ 10347 5
= 12136 1
+ 5 308
spec 11983 1 11984
spec 32 104 12139
+ 17 297
= 12141 25
refl 10499
law 12143
subst 12142 105 308 10332 12144
+ 10347 1
= 12146 10651
spec 10376 104 10377
spec 12147 1 12148
subst 12137 10499 12138 12145 12149
subst 12137 12138 12132 12140 12150
= 12133 13
spec 10164 5 10165
refl 151
law 12154
subst 12152 127 12026 12153 12155
subst 12135 12041 12132 12151 12156
subst 12134 151 12132 12157 12155
+ 308 5
= 10264 1
+ 1 127
= 10353 8
refl 12161
law 12163
subst 12162 127 12026 12153 12164
+ 9960 1
= 12166 10284
spec 22 104 10491
spec 12167 5 12168
subst 12160 12161 12132 12165 12169
= 10850 42
refl 12119
law 12172
subst 12171 105 308 10332 12173
subst 12131 12159 12132 12170 12174
subst 12131 12132 151 12158 12175
subst 12131 151 18 597 12176
mp 12120 12130 12177
mp 106 12118 12178
intro 12179
mp 124 597 12180
intro 12181
gen 12182
mp 154 597 12183
intro 12184
dne 12185
intro 12186
gen 12187
gen 12188
gen 12189
mp 159 12117 12190
intro 12191
= 11431 138
imp 12193 86
all 12194
imp 12195 86
= 11443 371
imp 12197 86
all 12198
imp 12199 86
+ 1760 317
+ 371 12201
= 12202 138
spec 12198 12201 597
+ 518 61
+ 1314 12205
= 12206 1779
= 1 240
+ 273 17
= 1 12209
refl 9516
law 12211
subst 12210 9516 119 597 12212
refl 119
law 12214
subst 12208 119 9516 12213 12215
* 12209 5
+ 518 12217
+ 1314 12218
* 12209 1
= 12219 12220
subst 10339 105 17 597 10341
subst 11672 17 105 12222 11678
= 12219 1
+ 1760 614
+ 2194 12225
+ 61 12226
* 9516 105
* 12209 297
= 1 12229
= 12229 1
+ 5 240
* 12232 308
+ 17 273
* 12234 9960
= 12235 1
+ 61 1760
+ 2194 614
+ 12237 12238
+ 490 518
+ 2196 674
+ 12240 12241
= 12242 1
+ 1760 12238
+ 61 12244
+ 518 12241
+ 490 12246
= 12247 9969
+ 518 3016
+ 2196 11347
= 12249 12250
+ 614 8
+ 614 1
+ 5 12253
= 12252 12254
all 12255
spec 34 1760 597
spec 12256 2194 12257
spec 12251 614 12258
refl 12245
law 12260
subst 12248 12244 12226 12259 12261
+ 12240 1
+ 490 11347
= 12263 12264
+ 528 5
+ 12266 1
+ 528 8
= 12267 12268
all 12269
spec 23 61 597
spec 12270 1760 12271
spec 12265 12238 12272
subst 12243 12245 12227 12262 12273
* 5 308
* 240 308
+ 12275 12276
* 17 9960
* 273 9960
+ 12278 12279
= 12280 1
+ 12237 12276
+ 12240 12279
= 12283 12263
= 12279 1
+ 2218 371
+ 374 1314
= 12287 1
+ 2194 371
+ 2196 1314
= 12290 3016
refl 12289
law 12292
subst 12291 371 614 6555 12293
+ 1 1314
= 12287 12295
refl 12286
law 12297
subst 12296 2218 2194 2224 12298
subst 12288 12289 12238 12294 12299
* 273 8
+ 374 2036
= 12301 12302
* 363 8
+ 383 1664
= 12304 12305
all 12306
spec 71 240 597
spec 12307 1 12308
spec 12303 104 12309
subst 12285 12286 12238 12300 12310
refl 12282
law 12312
subst 12284 12276 12238 12311 12313
+ 1 12279
= 12280 12315
= 12278 1
+ 56 1760
+ 66 518
= 12319 11348
refl 12318
law 12321
subst 12320 56 61 2255 12322
* 104 8
+ 140 319
= 12324 12325
all 12326
spec 71 5 597
spec 12327 1 12328
spec 69 104 12329
subst 12317 12318 12237 12323 12330
refl 12277
law 12332
subst 12316 12275 12237 12331 12333
subst 12281 12282 12239 12314 12334
* 12234 1
+ 67 2036
= 12336 12337
spec 9986 240 9987
spec 12338 308 12339
subst 12236 12277 12239 12335 12340
subst 12236 12239 12227 12274 12341
* 12232 105
* 12234 297
= 12344 12336
refl 12343
law 12346
subst 12345 105 308 10332 12347
* 1 297
= 12229 12349
spec 10483 5 10484
refl 12228
law 12352
subst 12350 9516 12232 12351 12353
subst 12231 12343 12233 12348 12354
subst 12231 12233 12227 12342 12355
subst 12230 12228 12227 12356 12353
+ 61 9586
+ 614 12358
+ 490 9588
+ 674 12360
= 12361 1
+ 614 9586
+ 61 12363
+ 674 9588
+ 490 12365
= 12366 9969
= 12365 1
+ 614 1760
+ 2194 12369
+ 674 518
+ 2196 12371
= 12372 3016
+ 674 1
+ 1 674
= 12374 12375
spec 15 614 597
spec 12376 1760 12377
refl 12370
law 12379
subst 12373 12369 12225 12378 12380
+ 674 3016
+ 2196 12374
= 12382 12383
+ 6590 8
+ 6590 1
+ 5 12386
= 12385 12387
all 12388
spec 34 614 597
spec 12389 2194 12390
spec 12384 1760 12391
subst 12368 12370 12226 12381 12392
refl 12364
law 12394
subst 12367 12363 12226 12393 12395
+ 674 9969
+ 490 12374
= 12397 12398
spec 12389 61 12390
spec 12399 9586 12400
subst 12362 12364 12227 12396 12401
+ 1760 9517
+ 614 12403
+ 674 12218
= 12405 12374
= 12218 1
+ 61 2194
+ 1760 12408
+ 490 2196
+ 518 12410
= 12411 1
+ 1760 2194
+ 61 12413
+ 518 2196
+ 490 12415
= 12416 9969
spec 11349 2194 11350
refl 12414
law 12419
subst 12417 12413 9586 12418 12420
+ 518 9969
= 12422 12264
spec 12256 61 12257
spec 12423 2194 12424
subst 12412 12414 12358 12421 12425
= 12218 11347
= 12217 1
* 12232 1
* 12234 5
= 12430 1
+ 56 2218
+ 66 374
= 12433 1
+ 61 2218
+ 490 374
= 12436 9969
refl 12435
law 12438
subst 12437 2218 2194 2224 12439
+ 1 374
= 12433 12441
refl 12432
law 12443
subst 12442 56 61 2255 12444
subst 12434 12435 12408 12440 12445
spec 12338 1 12339
subst 12431 12432 12408 12446 12447
= 12217 61
refl 9517
law 12450
subst 12449 9516 12232 12351 12451
subst 12428 12429 12408 12448 12452
refl 12403
law 12454
subst 12427 9517 12408 12453 12455
subst 12407 12409 12358 12426 12456
refl 12404
law 12458
subst 12406 12403 12358 12457 12459
+ 1 12218
= 12219 12461
+ 371 12403
refl 12463
law 12464
subst 12462 371 614 6555 12465
subst 12224 12404 12359 12460 12466
subst 12224 12359 12227 12402 12467
subst 12224 12227 12228 12357 12468
subst 12221 105 17 12223 12469
subst 12207 9516 119 12216 12470
mp 12203 12204 12471
intro 12472
mp 12200 597 12473
intro 12474
gen 12475
mp 108 597 12476
intro 12477
dne 12478
mp 12196 597 12479
intro 12480
gen 12481
mp 123 597 12482
intro 12483
dne 12484
intro 12485
intro 12486
gen 12487
gen 12488
gen 12489
gen 12490
mp 150 12192 12491
intro 12492
+ 10354 1
= 12494 125
imp 12495 86
all 12496
imp 12497 86
+ 10705 1
= 12499 10354
imp 12500 86
all 12501
imp 12502 86
+ 10354 8
= 12504 125
spec 12501 8 597
+ 10705 18
= 12507 308
+ 12209 1
= 12507 12509
= 12507 1
+ 5 10635
+ 1 12512
+ 9516 105
+ 12209 297
= 1 12515
= 12515 1
+ 12232 308
+ 12234 9960
= 12519 1
+ 5 10695
spec 32 10635 12139
+ 5 10698
+ 17 10700
= 12524 25
refl 12523
law 12526
subst 12525 10698 10695 10719 12527
+ 12234 1
+ 17 10323
= 12529 12530
spec 10376 240 10377
spec 12531 308 12532
subst 12520 12523 12521 12528 12533
subst 12520 12521 12513 12522 12534
+ 12232 105
+ 12234 297
= 12537 12529
refl 12536
law 12539
subst 12538 105 308 10332 12540
= 12515 10679
refl 12514
law 12543
subst 12542 9516 12232 12351 12544
subst 12517 12536 12518 12541 12545
subst 12517 12518 12513 12535 12546
subst 12516 12514 12513 12547 12544
+ 10635 13
+ 119 273
+ 12550 307
= 12551 1
+ 1 12232
+ 104 12553
+ 5 12234
+ 119 12555
= 12556 1
+ 104 12232
+ 1 12558
+ 119 12234
+ 5 12560
= 12561 8
spec 10652 240 10653
refl 12559
law 12564
subst 12562 12558 12512 12563 12565
spec 10285 12232 10291
subst 12557 12559 12513 12566 12567
+ 240 13
+ 104 12569
+ 273 307
+ 119 12571
= 12572 120
= 12571 1
+ 1 9516
+ 5 12209
= 12576 8
refl 12575
law 12578
subst 12577 9516 12232 12351 12579
spec 10325 5 10717
subst 12574 12575 12553 12580 12581
refl 12570
law 12583
subst 12573 12569 12553 12582 12584
+ 12550 1
+ 119 10323
= 12586 12587
spec 10304 240 10305
spec 12588 13 12589
subst 12552 12570 12554 12585 12590
subst 12552 12554 12513 12568 12591
+ 10635 8
+ 12550 18
= 12594 12586
refl 12593
law 12596
subst 12595 8 13 11945 12597
+ 1 18
= 12507 12599
refl 12504
law 12601
subst 12600 10354 10635 10708 12602
subst 12511 12593 12549 12598 12603
subst 12511 12549 12513 12592 12604
subst 12511 12513 12514 12548 12605
subst 12510 105 17 12223 12606
subst 12508 9516 119 12216 12607
mp 12505 12506 12608
intro 12609
mp 12503 597 12610
intro 12611
gen 12612
mp 108 597 12613
intro 12614
dne 12615
mp 12498 597 12616
intro 12617
gen 12618
mp 123 597 12619
intro 12620
dne 12621
intro 12622
intro 12623
gen 12624
gen 12625
gen 12626
gen 12627
mp 137 12493 12628
intro 12629
= 120 17
imp 12631 86
all 12632
imp 12633 86
= 296 104
imp 12635 86
all 12636
imp 12637 86
= 10283 17
spec 12636 8 597
+ 240 18
= 12641 1
= 12641 13
= 1 119
= 1 250
refl 297
law 12646
subst 12645 297 104 597 12647
refl 104
law 12649
subst 12644 104 297 12648 12650
+ 1 9960
+ 250 5
= 1 12653
= 12653 1
+ 335 5
= 12656 1
+ 5 10163
spec 32 119 12139
+ 17 9516
= 12660 25
refl 10284
law 12662
subst 12661 120 10163 10296 12663
spec 10373 1 10378
subst 12657 10284 12658 12664 12665
subst 12657 12658 12652 12659 12666
= 12653 13
refl 10513
law 12669
subst 12668 297 9960 9992 12670
subst 12655 12166 12652 12667 12671
subst 12654 10513 12652 12672 12670
+ 119 13
+ 240 307
= 12675 1
+ 5 250
= 12677 8
refl 10679
law 12679
subst 12678 297 9960 9992 12680
spec 10288 5 10328
subst 12676 10679 12652 12681 12682
= 12641 296
refl 10283
law 12685
subst 12684 8 13 11945 12686
subst 12642 12674 12652 12683 12687
subst 12642 12652 10513 12673 12688
subst 12643 297 104 12651 12689
subst 12642 105 17 12223 12690
mp 12639 12640 12691
intro 12692
mp 12638 597 12693
intro 12694
gen 12695
mp 108 597 12696
intro 12697
dne 12698
mp 12634 597 12699
intro 12700
gen 12701
mp 108 597 12702
intro 12703
dne 12704
intro 12705
intro 12706
gen 12707
gen 12708
gen 12709
mp 118 12630 12710
intro 12711
= 589 1
spec 98 0 597
subst 1559 5 1 597 1564
mp 12713 12714 12715
intro 12716
intro 12717
gen 12718
gen 12719
mp 103 12712 12720
intro 12721
spec 92 1 597
mp 3 12723 1560
intro 12724
gen 12725
mp 95 12722 12726
intro 12727
= 11712 1
spec 87 0 597
mp 12729 12730 11717
intro 12731
gen 12732
mp 90 12728 12733
intro 12734
* 66 177
* 5 177
* 17 12737
= 12736 12738
imp 81 12739
all 12740
* 56 0
* 1 0
* 5 12743
= 12742 12744
ind 81
* 66 0
= 12747 1
= 0 1
* 5 0
* 17 0
= 12751 67
= 1 12750
mul0 1
law 12754
refl 12743
law 12756
subst 12753 12743 0 12755 12757
refl 12750
law 12759
subst 12752 0 12743 12758 12760
= 1 12751
mul0 5
law 12763
subst 12762 12750 0 12764 12760
subst 12749 12750 12744 12761 12765
mul0 56
law 12767
subst 12748 0 12744 12766 12768
mp 12745 12746 12769
* 443 6
= 12771 1
+ 79 66
+ 1723 443
= 12774 1
+ 80 66
+ 503 443
= 12777 1
+ 56 5
* 17 12779
+ 66 17
* 104 12781
= 12782 319
* 17 6
= 1 12784
mulS 5 1
law 12786
refl 12737
law 12788
subst 12785 12737 12779 12787 12789
refl 12780
law 12791
subst 12783 12779 12737 12790 12792
= 1 12782
+ 66 1
* 104 12795
+ 503 319
= 12796 12797
* 119 8
+ 244 317
= 12799 12800
all 12801
spec 71 17 597
spec 12802 56 12803
spec 12798 5 12804
subst 12794 12780 12776 12805 12792
subst 12778 12780 12738 12793 12806
+ 1 443
= 12774 12808
refl 12773
law 12810
subst 12809 79 80 597 12811
subst 12775 12776 12738 12807 12812
mulS 66 1
law 12814
subst 12772 12773 12738 12813 12815
intro 12816
gen 12817
mp 12741 12770 12818
gen 12819
gen 12820
mp 84 12735 12821
intro 12822
* 315 5
= 12824 1
* 1 18
* 5 315
= 12827 1
+ 1858 61
+ 1760 490
= 12830 1
+ 67 61
+ 140 490
+ 140 1
= 12833 12834
spec 63 1 597
spec 62 5 12836
refl 12832
law 12838
subst 12835 61 56 12837 12839
+ 1 490
= 12830 12841
spec 62 17 12836
refl 12829
law 12844
subst 12842 1858 67 12843 12845
subst 12831 12832 74 12840 12846
* 5 105
+ 1760 56
= 12848 12849
spec 71 1 597
spec 70 17 12851
spec 12850 5 12852
subst 12828 12829 74 12847 12853
* 1 315
= 10056 12855
spec 63 18 597
spec 12856 1 12857
subst 12825 12826 74 12854 12858
gen 12859
gen 12860
gen 12861
mp 78 12823 12862
intro 12863
* 17 11917
* 17 177
+ 66 12866
= 12865 12867
imp 69 12868
all 12869
* 5 11712
+ 56 12750
= 12871 12872
ind 69
* 17 589
= 12875 1
= 66 1
+ 56 0
+ 66 0
= 12879 12795
refl 12878
law 12881
subst 12880 0 12750 12765 12882
= 1 12879
add0 56
law 12885
subst 12884 12878 56 12886 12882
subst 12877 12878 12872 12883 12887
= 12875 67
refl 12871
law 12890
subst 12889 11712 1 11717 12891
subst 12876 56 12872 12888 12892
mp 12873 12874 12893
* 104 11931
= 12895 1
* 17 9
s 18
* 104 12898
= 12899 1
+ 65 17
* 104 18
+ 12902 104
= 12903 1
+ 68 17
+ 443 140
+ 12906 104
= 12907 1
+ 67 17
+ 66 12909
+ 140 104
+ 443 12911
+ 443 1
= 12912 12913
* 104 6
= 1 12915
mulS 17 1
law 12917
refl 12866
law 12919
subst 12916 12866 12909 12918 12920
refl 12910
law 12922
subst 12914 12909 12866 12921 12923
+ 12906 1
+ 443 12834
= 12925 12926
+ 380 5
+ 12928 1
+ 380 8
= 12929 12930
all 12931
spec 23 66 597
spec 12932 67 12933
spec 12927 17 12934
subst 12908 12910 12867 12924 12935
= 12903 308
refl 12901
law 12938
subst 12937 65 68 597 12939
subst 12904 12905 12867 12936 12940
mulS 17 8
law 12942
subst 12900 12901 12867 12941 12943
= 12895 319
addS 5 1
law 12946
refl 12865
law 12948
subst 12945 11917 9 12947 12949
subst 12896 12897 12867 12944 12950
intro 12951
gen 12952
mp 12870 12894 12953
gen 12954
gen 12955
mp 72 12864 12956
intro 12957
* 177 5
= 12737 12959
imp 62 12960
all 12961
= 12743 48
ind 62
= 12750 1
* 0 5
= 1 12966
spec 49 1 597
refl 48
law 12969
subst 12967 48 0 12968 12970
subst 12965 0 48 12971 12755
mp 12963 12964 12972
= 12784 1
= 12781 1
+ 61 5
* 6 17
= 1 12977
spec 59 1 597
spec 58 5 12979
refl 12959
law 12981
subst 12978 12959 12976 12980 12982
= 12781 42
refl 12779
law 12985
subst 12984 56 61 597 12986
subst 12975 12976 12959 12983 12987
subst 12974 12779 12959 12988 12787
intro 12989
gen 12990
mp 12962 12973 12991
gen 12992
mp 64 12958 12993
intro 12994
* 6 177
+ 12737 177
= 12996 12997
imp 58 12998
all 12999
* 177 0
+ 12743 0
= 13001 13002
ind 58
* 6 0
= 13005 1
+ 12750 0
= 1 13007
add0 12743
law 13009
refl 13002
law 13011
subst 13008 13002 12743 13010 13012
subst 12749 12743 13002 13013 12758
mul0 177
law 13015
subst 13006 0 13002 13014 13016
mp 13003 13004 13017
* 160 6
= 13019 1
+ 55 6
* 160 5
+ 13022 160
= 13023 1
+ 57 6
+ 66 5
+ 13026 160
= 13027 1
+ 57 5
s 13029
+ 13026 17
s 13031
= 13032 1
+ 12779 1
s 13034
+ 12781 5
s 13036
= 13037 1
+ 12779 177
+ 12781 6
= 13040 11919
refl 13039
law 13042
subst 13041 12779 12737 12790 13043
= 1 13040
addS 12779 1
law 13046
subst 13045 13039 13035 13047 13043
subst 13038 13039 12997 13044 13048
= 13032 177
+ 13026 1
+ 12795 5
= 13051 13052
+ 443 5
+ 13054 1
+ 12913 5
= 13055 13056
all 13057
spec 29 56 597
spec 13058 1 13059
spec 13053 5 13060
refl 13030
law 13062
subst 13050 13029 13034 13061 13063
subst 13033 13035 12997 13049 13064
addS 57 5
law 13066
subst 13028 13030 12997 13065 13067
= 13023 11923
refl 13021
law 13070
subst 13069 55 57 597 13071
subst 13024 13025 12997 13068 13072
mulS 6 1
law 13074
subst 13020 13021 12997 13073 13075
intro 13076
gen 13077
mp 13000 13018 13078
gen 13079
mp 60 12995 13080
intro 13081
* 51 177
= 13083 177
imp 53 13084
all 13085
* 51 0
= 13087 0
ind 53
mul0 51
law 13090
mp 13088 13089 13091
* 51 6
= 13093 1
+ 52 51
+ 11494 51
= 13096 1
+ 52 0
s 13098
+ 11494 0
s 13100
= 13101 1
s 52
s 11494
= 13104 177
refl 13103
law 13106
subst 13105 52 1 597 13107
= 13101 177
add0 52
law 13110
refl 13099
law 13112
subst 13109 13098 52 13111 13113
subst 13102 13103 177 13108 13114
addS 52 0
law 13116
subst 13097 13099 177 13115 13117
mulS 51 1
law 13119
subst 13094 13095 177 13118 13120
intro 13121
gen 13122
mp 13086 13092 13123
mp 54 13082 13124
intro 13125
* 0 177
= 13127 0
imp 49 13128
all 13129
* 0 0
= 13131 0
ind 49
mul0 0
law 13134
mp 13132 13133 13135
* 0 6
= 13137 1
+ 48 0
+ 12966 0
= 13140 1
add0 48
law 13142
subst 13141 48 0 597 13143
mulS 0 1
law 13145
subst 13138 13139 0 13144 13146
intro 13147
gen 13148
mp 13130 13136 13149
mp 50 13126 13150
intro 13151
= 105 25
= 104 17
imp 13153 13154
= 120 8
= 119 5
imp 13156 13157
all 13158
spec 40 17 597
spec 13159 5 13160
spec 13155 1 13161
= 127 1
= 12026 1
spec 14 5 11707
subst 13164 13 8 13165 597
subst 13163 42 8 13166 12066
mp 36 13162 13167
intro 13168
gen 13169
gen 13170
gen 13171
mp 47 13152 13172
intro 13173
+ 17 177
= 13175 11917
imp 13176 37
imp 38 13177
all 13178
= 589 11712
imp 13180 96
ind 38
subst 1559 11712 1 11717 597
subst 1546 589 1 13183 1567
intro 13184
mp 13181 13182 13185
= 12021 9
inj 25 8
law 13188
+ 104 6
= 13190 1
subst 13191 11917 9 12947 597
= 1 13190
addS 17 1
law 13194
refl 13175
law 13196
subst 13193 13175 12021 13195 13197
subst 12024 13175 9 13192 13198
mp 13187 13189 13199
mp 36 597 13200
intro 13201
intro 13202
gen 13203
mp 13179 13186 13204
gen 13205
gen 13206
mp 41 13174 13207
intro 13208
+ 104 18
= 13210 1
+ 315 5
= 13212 1
+ 307 1
+ 10133 1
+ 17 105
= 13215 13216
spec 10376 17 10377
spec 13217 1 13218
= 13212 13
refl 19
law 13221
subst 13220 18 307 10369 13222
subst 13213 13214 31 13219 13223
= 1 13212
+ 315 1
+ 104 25
= 13226 13227
spec 10515 5 10516
spec 13228 1 13229
subst 13225 19 20 13230 13222
subst 13211 19 31 13224 13231
gen 13232
gen 13233
gen 13234
mp 35 13209 13235
intro 13236
+ 17 13
+ 127 17
= 1 13239
spec 10515 1 10516
spec 10375 5 13241
refl 26
law 13243
subst 13240 26 13238 13242 13244
= 13210 105
refl 20
law 13247
subst 13246 8 13 11945 13248
subst 13211 13238 26 13245 13249
subst 13213 20 26 13250 13230
gen 13251
gen 13252
gen 13253
mp 30 13237 13254
intro 13255
+ 18 177
+ 17 11917
= 13257 13258
imp 21 13259
all 13260
+ 8 0
+ 5 11712
= 13262 13263
ind 21
+ 18 0
= 13266 1
= 18 25
= 1 589
refl 11712
law 13270
subst 13269 11712 1 11717 13271
refl 8
law 13273
subst 13268 1 11712 13272 13274
add0 8
law 13276
subst 13267 8 13263 13275 13277
mp 13264 13265 13278
+ 315 6
= 13280 1
s 19
s 13212
= 13283 1
s 20
s 13210
= 13286 1
+ 17 9
+ 104 12898
= 13289 105
= 1 11931
subst 13291 11917 9 12947 11990
refl 13288
law 13293
subst 13290 9 11917 13292 13294
= 1 13289
addS 17 8
law 13297
subst 13296 13288 13285 13298 13294
subst 13287 13288 13258 13295 13299
= 13283 177
refl 13282
law 13302
subst 13301 19 20 597 13303
subst 13284 13285 13258 13300 13304
addS 18 1
law 13306
subst 13281 13282 13258 13305 13307
intro 13308
gen 13309
mp 13261 13279 13310
gen 13311
gen 13312
mp 24 13256 13313
intro 13314
+ 177 5
= 11917 13316
imp 14 13317
all 13318
= 11712 2
ind 14
+ 0 5
= 1 13322
refl 2
law 13324
subst 13323 2 1 1560 13325
subst 12713 1 2 13326 11717
mp 13320 13321 13327
= 12898 1
s 13
+ 6 17
= 1 13331
spec 11 1 597
spec 10 5 13333
refl 13316
law 13335
subst 13332 13316 13330 13334 13336
= 12898 177
refl 9
law 13339
subst 13338 8 13 597 13340
subst 13329 13330 13316 13337 13341
subst 11932 9 13316 13342 12947
intro 13343
gen 13344
mp 13319 13328 13345
gen 13346
mp 16 13315 13347
intro 13348
+ 6 177
s 11917
= 13350 13351
imp 10 13352
all 13353
+ 177 0
= 13355 11713
ind 10
+ 6 0
= 13358 1
subst 11881 1 11712 13272 11906
add0 177
law 13361
subst 13359 177 11713 13360 13362
mp 13356 13357 13363
+ 160 6
= 13365 1
s 7
s 11933
= 13368 1
s 9
s 12898
= 13371 177
refl 13370
law 13373
subst 13372 9 11917 13292 13374
= 13368 177
refl 13367
law 13377
subst 13376 7 9 597 13378
subst 13369 13370 13351 13375 13379
addS 6 1
law 13381
subst 13366 13367 13351 13380 13382
intro 13383
gen 13384
mp 13354 13364 13385
gen 13386
mp 12 13349 13387
intro 13388
+ 0 177
= 13390 177
imp 3 13391
all 13392
+ 0 0
= 13394 0
ind 3
add0 0
law 13397
mp 13395 13396 13398
+ 0 6
= 13400 1
s 2
s 13322
= 13403 177
refl 13402
law 13405
subst 13404 2 1 597 13406
addS 0 1
law 13408
subst 13401 13402 177 13407 13409
intro 13410
gen 13411
mp 13393 13399 13412
mp 4 13389 13413"
run_cmd CloudOrderMeta.Checked.install ``target ``certificate `CloudOrderReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ CloudOrderKernel.Derives .pa [] target :=
  (CloudOrderKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : CloudOrderKernel.Env) : CloudOrderKernel.Holds ρ target :=
  CloudOrderKernel.accept_sound verified ρ
theorem paConsistent : ¬ CloudOrderKernel.Derives .pa [] .bot := CloudOrderKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n10) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n11) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n12) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n13) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n14) → False)) → False) → (((∀ n15 : Nat, (((((n0 * n11) + (n3 * n10)) + n15) = ((n1 * n11) + (n2 * n10))) → False)) → False) → ((((n6 * (n12 * n10)) + (((n5 * n10) + (n1 * n12)) * n13)) = ((n7 * (n12 * n10)) + (((n4 * n10) + (n0 * n12)) * n13))) → ((((n8 * (n12 * n11)) + (((n5 * n11) + (n3 * n12)) * n14)) = ((n9 * (n12 * n11)) + (((n4 * n11) + (n2 * n12)) * n14))) → ((∀ n15 : Nat, (((((n6 * n14) + (n9 * n13)) + n15) = ((n7 * n14) + (n8 * n13))) → False)) → False)))))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n6) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n7) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n8) → False)) → False) → (((∀ n9 : Nat, (((((n0 * n7) + (n3 * n6)) + n9) = ((n1 * n7) + (n2 * n6))) → False)) → False) → (((∀ n9 : Nat, (((((n2 * n8) + (n5 * n7)) + n9) = ((n3 * n8) + (n4 * n7))) → False)) → False) → ((∀ n9 : Nat, (((((n0 * n8) + (n5 * n6)) + n9) = ((n1 * n8) + (n4 * n6))) → False)) → False))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + 0) = (0 + n1)) → (n0 = n1)))) → False)) → False) → False)) → False) :=
  CloudOrderKernel.export_negative verified CloudOrderKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n10)) → ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n11)) → ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n12)) → ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n13)) → ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n14)) → ((∃ n15 : Nat, ((((n0 * n11) + (n3 * n10)) + n15) = ((n1 * n11) + (n2 * n10)))) → ((((n6 * (n12 * n10)) + (((n5 * n10) + (n1 * n12)) * n13)) = ((n7 * (n12 * n10)) + (((n4 * n10) + (n0 * n12)) * n13))) → ((((n8 * (n12 * n11)) + (((n5 * n11) + (n3 * n12)) * n14)) = ((n9 * (n12 * n11)) + (((n4 * n11) + (n2 * n12)) * n14))) → (∃ n15 : Nat, ((((n6 * n14) + (n9 * n13)) + n15) = ((n7 * n14) + (n8 * n13))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n6)) → ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n7)) → ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n8)) → ((∃ n9 : Nat, ((((n0 * n7) + (n3 * n6)) + n9) = ((n1 * n7) + (n2 * n6)))) → ((∃ n9 : Nat, ((((n2 * n8) + (n5 * n7)) + n9) = ((n3 * n8) + (n4 * n7)))) → (∃ n9 : Nat, ((((n0 * n8) + (n5 * n6)) + n9) = ((n1 * n8) + (n4 * n6)))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((n0 + 0) = (0 + n1)) → (n0 = n1)))))) :=
  CloudOrderKernel.export_correct verified CloudOrderKernel.emptyEnv em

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
end CloudOrderReplay
