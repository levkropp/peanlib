-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact EDSReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace EDSKernel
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

end EDSKernel



namespace EDSKernel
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

end EDSKernel



namespace EDSKernel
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

end EDSKernel



namespace EDSKernel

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

end EDSKernel



namespace EDSKernel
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

end EDSKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace EDSKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``EDSKernel.Term.var
  | "z" => some ``EDSKernel.Term.zero
  | "s" => some ``EDSKernel.Term.succ
  | "+" => some ``EDSKernel.Term.add
  | "*" => some ``EDSKernel.Term.mul
  | "bot" => some ``EDSKernel.Form.bot
  | "=" => some ``EDSKernel.Form.eq
  | "in" => some ``EDSKernel.Form.mem
  | "imp" => some ``EDSKernel.Form.imp
  | "all" => some ``EDSKernel.Form.allN
  | "allS" => some ``EDSKernel.Form.allS
  | "refl" => some ``EDSKernel.Law.refl
  | "inj" => some ``EDSKernel.Law.injective
  | "nz" => some ``EDSKernel.Law.nonzero
  | "add0" => some ``EDSKernel.Law.addZero
  | "addS" => some ``EDSKernel.Law.addSucc
  | "mul0" => some ``EDSKernel.Law.mulZero
  | "mulS" => some ``EDSKernel.Law.mulSucc
  | "?" => some ``EDSKernel.Proof.hole
  | "hyp" => some ``EDSKernel.Proof.hyp
  | "law" => some ``EDSKernel.Proof.law
  | "intro" => some ``EDSKernel.Proof.intro
  | "mp" => some ``EDSKernel.Proof.app
  | "dne" => some ``EDSKernel.Proof.dne
  | "gen" => some ``EDSKernel.Proof.genN
  | "genS" => some ``EDSKernel.Proof.genS
  | "spec" => some ``EDSKernel.Proof.specN
  | "specS" => some ``EDSKernel.Proof.specS
  | "subst" => some ``EDSKernel.Proof.subst
  | "ind" => some ``EDSKernel.Proof.ind
  | "comp" => some ``EDSKernel.Proof.comp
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

end EDSKernel.Export



namespace EDSMeta.Direct
open EDSKernel Lean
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
  | term (t : EDSKernel.Term)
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

def termM : EDSKernel.Term → M Expr
  | .var n => do aM ``EDSKernel.Term.var #[← natM n]
  | .zero => cM ``EDSKernel.Term.zero
  | .succ x => do aM ``EDSKernel.Term.succ #[← termM x]
  | .add x y => do aM ``EDSKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``EDSKernel.Term.mul #[← termM x,← termM y]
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

end EDSMeta.Direct

open EDSKernel Lean
namespace EDSMeta.Checked
open EDSMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (EDSKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : EDSKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : EDSKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end EDSMeta.Checked

namespace EDSMeta.Checked
open EDSKernel Lean Direct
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
end EDSMeta.Checked



namespace EDSReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : EDSKernel.Form :=
  peanis_table% "v n5
v n3
+ 0 1
v n1
+ 2 3
v n2
+ 0 5
* 4 6
v n4
+ 8 5
v n0
+ 9 10
+ 8 1
* 11 12
+ 7 13
+ 8 10
* 15 0
+ 0 3
* 17 8
+ 16 18
+ 1 3
* 20 1
+ 5 10
* 22 5
+ 21 23
+ 19 24
+ 14 25
* 11 6
* 4 12
+ 27 28
* 17 0
* 15 8
+ 30 31
* 22 1
* 20 5
+ 33 34
+ 32 35
+ 29 36
= 26 37
all 38
all 39
all 40
all 41
all 42
all 43
* 6 3
* 12 10
+ 45 46
+ 8 3
* 48 1
+ 0 10
* 50 5
+ 49 51
+ 47 52
+ 1 10
* 54 0
+ 5 3
* 56 8
+ 55 57
+ 53 58
z
+ 59 60
* 12 3
* 6 10
+ 62 63
* 50 1
* 48 5
+ 65 66
+ 64 67
* 56 0
* 54 8
+ 69 70
+ 68 71
+ 72 60
= 61 73
all 74
all 75
all 76
all 77
all 78
all 79
bot
imp 80 81
imp 44 82
imp 83 81"
noncomputable def certificate : EDSKernel.Proof :=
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
* 18 1
+ 51 40
= 57 58
all 59
all 60
all 61
v n5
v n3
+ 63 64
+ 65 5
+ 63 17
* 66 67
v n4
+ 69 17
+ 70 1
+ 69 64
* 71 72
+ 68 73
+ 69 1
* 75 63
+ 63 5
* 77 69
+ 76 78
+ 64 5
* 80 64
* 25 17
+ 81 82
+ 79 83
+ 74 84
* 71 67
* 66 72
+ 86 87
* 77 63
* 75 69
+ 89 90
* 25 64
* 80 17
+ 92 93
+ 91 94
+ 88 95
= 85 96
all 97
all 98
all 99
all 100
all 101
all 102
* 67 5
* 72 1
+ 104 105
+ 69 5
* 107 64
+ 63 1
* 109 17
+ 108 110
+ 106 111
+ 64 1
* 113 63
* 18 69
+ 114 115
+ 112 116
+ 117 0
* 72 5
* 67 1
+ 119 120
* 109 64
* 107 17
+ 122 123
+ 121 124
* 18 63
* 113 69
+ 126 127
+ 125 128
+ 129 0
= 118 130
all 131
all 132
all 133
all 134
all 135
all 136
hyp
v n6
+ 139 69
+ 140 17
+ 139 64
* 141 142
+ 65 1
+ 63 69
* 144 145
+ 143 146
* 109 139
+ 139 17
* 149 63
+ 148 150
* 70 69
* 113 64
+ 152 153
+ 151 154
+ 147 155
* 144 142
* 141 145
+ 157 158
* 149 139
* 109 63
+ 160 161
* 70 64
+ 127 163
+ 162 164
+ 159 165
= 156 166
v n7
+ 168 63
+ 169 5
+ 168 69
* 170 171
+ 140 1
+ 139 63
* 173 174
+ 172 175
+ 139 1
* 177 168
+ 168 5
* 179 139
+ 178 180
+ 181 91
+ 176 182
* 173 171
* 170 174
+ 184 185
* 179 168
* 177 139
+ 187 188
+ 189 79
+ 186 190
= 183 191
all 192
v n8
+ 194 139
+ 195 5
+ 194 17
* 196 197
+ 168 17
+ 199 1
+ 168 139
* 200 201
+ 198 202
+ 168 1
* 204 194
+ 194 5
* 206 168
+ 205 207
+ 139 5
* 209 139
+ 210 82
+ 208 211
+ 203 212
* 200 197
* 196 201
+ 214 215
* 206 194
* 204 168
+ 217 218
* 25 139
* 209 17
+ 220 221
+ 219 222
+ 216 223
= 213 224
all 225
all 226
v n9
+ 228 64
+ 229 5
+ 228 17
* 230 231
+ 197 1
+ 194 64
* 233 234
+ 232 235
+ 194 1
* 237 228
+ 228 5
* 239 194
+ 238 240
+ 241 83
+ 236 242
* 233 231
* 230 234
+ 244 245
* 239 228
* 237 194
+ 247 248
+ 249 94
+ 246 250
= 243 251
all 252
all 253
all 254
v n10
+ 256 64
+ 257 5
+ 256 17
* 258 259
+ 260 73
* 75 256
+ 256 5
* 263 69
+ 262 264
+ 265 83
+ 261 266
* 71 259
* 258 72
+ 268 269
* 263 256
+ 271 90
+ 272 94
+ 270 273
= 267 274
all 275
all 276
all 277
all 278
spec 102 63 138
spec 279 69 280
spec 255 64 281
spec 227 17 282
spec 193 5 283
spec 167 1 284
gen 285
gen 286
gen 287
gen 288
gen 289
gen 290
mp 103 138 291
* 142 17
* 145 1
+ 293 294
* 67 69
* 177 64
+ 296 297
+ 295 298
* 75 139
+ 64 17
* 301 63
+ 300 302
+ 299 303
+ 304 0
* 145 17
* 142 1
+ 306 307
* 177 69
* 67 64
+ 309 310
+ 308 311
* 301 139
+ 313 76
+ 312 314
+ 315 0
= 305 316
* 171 5
* 174 1
+ 318 319
* 209 63
* 204 69
+ 321 322
+ 320 323
* 109 168
* 107 139
+ 325 326
+ 324 327
+ 328 0
* 174 5
* 171 1
+ 330 331
* 204 63
* 209 69
+ 333 334
+ 332 335
* 107 168
+ 337 148
+ 336 338
+ 339 0
= 329 340
all 341
* 197 5
* 201 1
+ 343 344
* 237 17
+ 180 346
+ 345 347
* 177 194
* 18 168
+ 349 350
+ 348 351
+ 352 0
* 201 5
* 197 1
+ 354 355
* 237 139
* 179 17
+ 357 358
+ 356 359
* 18 194
+ 361 178
+ 360 362
+ 363 0
= 353 364
all 365
all 366
* 231 5
* 234 1
+ 368 369
* 206 64
+ 228 1
* 372 17
+ 371 373
+ 370 374
* 113 228
+ 376 361
+ 375 377
+ 378 0
* 234 5
* 231 1
+ 380 381
* 372 64
* 206 17
+ 383 384
+ 382 385
* 18 228
* 113 194
+ 387 388
+ 386 389
+ 390 0
= 379 391
all 392
all 393
all 394
* 259 5
+ 396 105
+ 256 1
* 398 17
+ 108 399
+ 397 400
* 113 256
+ 402 115
+ 401 403
+ 404 0
* 259 1
+ 119 406
* 398 64
+ 408 123
+ 407 409
* 18 256
+ 411 127
+ 410 412
+ 413 0
= 405 414
all 415
all 416
all 417
all 418
spec 136 63 138
spec 419 69 420
spec 395 64 421
spec 367 17 422
spec 342 5 423
spec 317 1 424
gen 425
gen 426
gen 427
gen 428
gen 429
gen 430
mp 137 292 431
intro 432
intro 433
* 145 5
+ 293 435
* 209 64
+ 296 437
+ 436 438
+ 326 302
+ 439 440
+ 441 0
= 442 1
* 1 17
* 1 64
* 1 69
* 1 63
* 5 17
* 5 64
* 5 69
* 5 63
* 17 69
* 17 63
* 64 69
* 64 63
+ 454 455
+ 453 456
+ 452 457
+ 451 458
+ 450 459
+ 449 460
+ 448 461
+ 447 462
+ 446 463
+ 445 464
+ 444 465
* 142 5
+ 306 467
+ 334 310
+ 468 469
* 107 63
+ 313 471
+ 470 472
+ 473 0
= 1 474
= 474 1
+ 466 0
add0 466
law 478
+ 1 0
= 474 480
= 473 1
+ 452 455
+ 450 483
+ 449 484
+ 448 485
+ 447 486
+ 445 487
+ 444 488
+ 453 454
+ 451 490
+ 446 491
+ 489 492
* 5 139
* 17 64
* 69 139
+ 455 496
+ 453 497
+ 452 498
+ 495 499
+ 494 500
+ 450 501
+ 449 502
* 17 139
* 64 139
* 69 63
+ 505 506
+ 504 507
+ 451 508
+ 503 509
= 510 1
+ 488 492
+ 444 512
+ 502 509
+ 449 514
+ 449 1
= 515 516
= 514 1
+ 487 492
+ 445 519
+ 501 509
+ 450 521
+ 450 1
= 522 523
= 521 1
+ 446 462
+ 447 526
+ 451 1
+ 494 528
+ 494 1
+ 451 530
= 529 531
* 17 168
+ 533 8
+ 533 1
+ 5 535
= 534 536
all 537
spec 34 447 138
spec 538 446 539
spec 532 462 540
+ 486 492
+ 447 542
+ 500 509
+ 494 544
= 545 530
= 544 1
+ 446 461
+ 448 548
+ 495 528
+ 495 1
+ 451 551
= 550 552
+ 454 8
+ 454 1
+ 5 555
= 554 556
all 557
spec 34 448 138
spec 558 446 559
spec 553 461 560
+ 485 492
+ 448 562
+ 499 509
+ 495 564
= 565 551
= 564 1
+ 446 460
+ 449 568
+ 452 528
+ 452 1
+ 451 571
= 570 572
+ 455 8
+ 455 1
+ 5 575
= 574 576
all 577
spec 34 449 138
spec 578 446 579
spec 573 460 580
+ 484 492
+ 449 582
+ 498 509
+ 452 584
= 585 571
= 584 1
+ 446 459
+ 450 588
+ 453 528
+ 453 1
+ 451 591
= 590 592
+ 505 8
+ 505 1
+ 5 595
= 594 596
all 597
spec 34 450 138
spec 598 446 599
spec 593 459 600
+ 483 492
+ 450 602
+ 497 509
+ 453 604
= 605 591
= 604 1
+ 451 457
+ 446 608
+ 452 609
+ 506 496
+ 505 611
+ 504 612
+ 451 613
+ 455 614
= 615 1
+ 452 608
+ 446 617
+ 455 613
+ 451 619
= 620 528
+ 504 1
+ 455 622
+ 504 575
= 623 624
+ 496 8
+ 496 1
+ 5 627
= 626 628
all 629
spec 34 452 138
spec 630 451 631
spec 625 457 632
refl 618
law 634
subst 621 617 459 633 635
+ 455 528
+ 451 575
= 637 638
spec 630 446 631
spec 639 608 640
subst 616 618 588 636 641
+ 455 492
+ 452 643
+ 496 509
+ 455 645
= 646 575
= 645 1
+ 455 491
+ 446 649
+ 496 508
+ 451 651
= 652 528
= 651 1
+ 455 490
+ 451 655
+ 496 507
+ 504 657
= 658 622
= 657 1
+ 455 454
+ 453 661
+ 496 506
+ 505 663
= 664 595
+ 1 496
= 627 666
spec 15 455 138
spec 667 454 668
refl 662
law 670
subst 665 661 456 669 671
+ 496 595
+ 505 627
= 673 674
* 63 168
+ 676 8
+ 676 1
+ 5 678
= 677 679
all 680
spec 34 455 138
spec 681 453 682
spec 675 454 683
subst 660 662 457 672 684
refl 656
law 686
subst 659 655 457 685 687
+ 496 622
+ 504 627
= 689 690
spec 681 451 682
spec 691 490 692
subst 654 656 608 688 693
refl 650
law 695
subst 653 649 608 694 696
+ 496 528
+ 451 627
= 698 699
spec 681 446 682
spec 700 491 701
subst 648 650 609 697 702
refl 644
law 704
subst 647 643 609 703 705
+ 497 1
+ 455 627
= 707 708
+ 496 5
+ 710 1
= 711 626
all 712
spec 23 452 138
spec 713 455 714
spec 709 492 715
subst 607 644 610 706 716
subst 607 610 588 642 717
refl 603
law 719
subst 606 602 588 718 720
+ 498 1
+ 453 707
= 722 723
+ 505 5
+ 725 1
= 726 594
all 727
spec 23 450 138
spec 728 483 729
spec 724 492 730
subst 587 603 589 721 731
subst 587 589 568 601 732
refl 583
law 734
subst 586 582 568 733 735
+ 499 1
+ 452 722
= 737 738
+ 455 5
+ 740 1
= 741 574
all 742
spec 23 449 138
spec 743 484 744
spec 739 492 745
subst 567 583 569 736 746
subst 567 569 548 581 747
refl 563
law 749
subst 566 562 548 748 750
+ 500 1
+ 495 737
= 752 753
+ 454 5
+ 755 1
= 756 554
all 757
spec 23 448 138
spec 758 485 759
spec 754 492 760
subst 547 563 549 751 761
subst 547 549 526 561 762
refl 543
law 764
subst 546 542 526 763 765
+ 501 1
+ 494 752
= 767 768
+ 533 5
+ 770 1
= 771 534
all 772
spec 23 447 138
spec 773 486 774
spec 769 492 775
subst 525 543 527 766 776
subst 525 527 464 541 777
refl 520
law 779
subst 524 519 464 778 780
+ 502 1
+ 450 767
= 782 783
+ 453 5
+ 785 1
+ 453 8
= 786 787
all 788
spec 23 445 138
spec 789 487 790
spec 784 492 791
subst 518 520 465 781 792
refl 513
law 794
subst 517 512 465 793 795
+ 503 1
+ 449 782
= 797 798
+ 452 5
+ 800 1
+ 452 8
= 801 802
all 803
spec 23 444 138
spec 804 488 805
spec 799 492 806
subst 511 513 466 796 807
+ 489 128
+ 503 472
= 810 797
= 472 1
+ 451 453
+ 446 454
+ 813 814
+ 504 505
+ 451 506
+ 816 817
= 818 1
+ 446 490
+ 451 820
+ 504 528
+ 451 622
= 822 823
* 64 168
+ 825 8
+ 825 1
+ 5 827
= 826 828
all 829
spec 34 451 138
spec 830 446 831
spec 824 490 832
+ 453 814
+ 451 834
+ 505 817
+ 504 836
= 837 622
+ 505 528
+ 451 595
= 839 840
* 69 168
+ 842 8
+ 842 1
+ 5 844
= 843 845
all 846
spec 34 453 138
spec 847 446 848
spec 841 454 849
refl 835
law 851
subst 838 834 820 850 852
+ 816 1
+ 504 595
= 854 855
+ 825 5
+ 857 1
= 858 826
all 859
spec 23 451 138
spec 860 453 861
spec 856 814 862
subst 819 835 821 853 863
subst 819 821 492 833 864
+ 813 127
+ 816 471
= 867 854
= 471 1
+ 1 64
* 870 69
+ 5 69
* 872 1
* 69 1
+ 40 874
= 873 875
spec 61 1 138
spec 60 64 877
spec 876 69 878
= 471 447
+ 1 69
= 75 881
spec 15 64 138
spec 882 1 883
refl 127
law 885
subst 880 113 870 884 886
subst 869 871 814 879 887
refl 866
law 889
subst 868 127 814 888 890
+ 1 471
= 472 892
= 313 1
+ 5 17
* 895 63
+ 17 64
* 897 1
* 64 1
+ 51 899
= 898 900
* 80 1
+ 899 40
= 902 903
all 904
spec 61 5 138
spec 905 17 906
spec 901 63 907
* 1 139
= 313 909
= 113 870
spec 15 17 138
spec 911 5 912
refl 126
law 914
subst 910 18 895 913 915
subst 894 896 813 908 916
refl 128
law 918
subst 893 126 813 917 919
subst 812 866 815 891 920
subst 812 815 492 865 921
refl 809
law 923
subst 811 128 492 922 924
+ 1 472
= 473 926
= 470 1
+ 449 450
+ 447 929
+ 444 930
+ 448 483
+ 445 932
+ 931 933
+ 452 453
+ 494 935
+ 449 936
+ 495 497
+ 450 938
+ 937 939
= 940 1
+ 930 933
+ 444 942
+ 936 939
+ 449 944
= 945 516
= 944 1
+ 445 486
+ 447 948
+ 494 523
+ 450 530
= 950 951
spec 538 445 539
spec 952 486 953
+ 929 933
+ 447 955
+ 935 939
+ 494 957
= 958 530
= 957 1
+ 448 484
+ 445 961
+ 449 962
+ 495 498
+ 450 964
+ 452 965
= 966 1
+ 449 961
+ 445 968
+ 452 964
+ 450 970
= 971 523
+ 452 551
+ 495 571
= 973 974
spec 578 448 579
spec 975 484 976
refl 969
law 978
subst 972 968 486 977 979
+ 452 523
+ 450 571
= 981 982
spec 578 445 579
spec 983 961 984
subst 967 969 948 980 985
+ 450 933
+ 449 987
+ 453 939
+ 452 989
= 990 571
= 989 1
+ 450 932
+ 445 993
+ 453 938
+ 450 995
= 996 523
+ 453 551
+ 495 591
= 998 999
spec 598 448 599
spec 1000 483 1001
refl 994
law 1003
subst 997 993 961 1002 1004
+ 453 523
+ 450 591
= 1006 1007
spec 598 445 599
spec 1008 932 1009
subst 992 994 962 1005 1010
refl 988
law 1012
subst 991 987 962 1011 1013
+ 935 1
+ 452 591
= 1015 1016
spec 743 450 744
spec 1017 933 1018
subst 960 988 963 1014 1019
subst 960 963 948 986 1020
refl 956
law 1022
subst 959 955 948 1021 1023
+ 936 1
+ 494 1015
= 1025 1026
spec 773 929 774
spec 1027 933 1028
subst 947 956 949 1024 1029
subst 947 949 488 954 1030
refl 943
law 1032
subst 946 942 488 1031 1033
+ 937 1
+ 449 1025
= 1035 1036
spec 804 930 805
spec 1037 933 1038
subst 941 943 489 1034 1039
+ 931 124
+ 937 469
= 1042 1035
= 469 1
+ 445 455
+ 448 452
+ 1045 1046
+ 450 496
+ 495 455
+ 1048 1049
= 1050 1
+ 455 1046
+ 445 1052
+ 496 1049
+ 450 1054
= 1055 523
= 1054 1
+ 455 452
+ 448 1058
+ 496 455
+ 495 1060
= 1061 551
spec 667 452 668
refl 1059
law 1064
subst 1062 1058 483 1063 1065
+ 496 551
+ 495 627
= 1067 1068
spec 681 448 682
spec 1069 452 1070
subst 1057 1059 932 1066 1071
refl 1053
law 1073
subst 1056 1052 932 1072 1074
+ 1048 1
+ 450 627
= 1076 1077
spec 789 455 790
spec 1078 1046 1079
subst 1051 1053 933 1075 1080
+ 1045 123
+ 1048 310
= 1083 1076
= 310 1
* 872 17
+ 17 63
* 1087 64
= 1088 1
* 69 17
+ 448 1090
* 63 64
+ 495 1092
= 1093 551
* 63 1
= 1095 447
spec 47 69 138
spec 1096 17 1097
refl 1091
law 1099
subst 1094 1090 452 1098 1100
* 1087 1
+ 51 1095
= 1102 1103
spec 905 69 906
spec 1104 17 1105
subst 1089 1091 1046 1101 1106
= 310 445
+ 1 63
= 109 1109
spec 15 69 138
spec 1110 5 1111
refl 123
law 1113
subst 1108 107 872 1112 1114
subst 1085 1086 1046 1107 1115
refl 1082
law 1117
subst 1084 123 1046 1116 1118
+ 1 310
= 469 1120
= 334 1
* 1109 64
+ 5 139
* 1124 69
= 1125 1
+ 445 1092
* 139 69
+ 450 1128
= 1129 523
* 139 1
= 1131 909
spec 47 63 138
spec 1132 64 1133
refl 1127
law 1135
subst 1130 1092 455 1134 1136
* 1124 1
+ 40 1131
= 1138 1139
spec 60 63 877
spec 1140 64 1141
subst 1126 1127 1045 1137 1142
= 334 446
+ 1 139
= 177 1145
spec 15 63 138
spec 1146 1 1147
refl 122
law 1149
subst 1144 109 1109 1148 1150
subst 1122 1123 1045 1143 1151
refl 124
law 1153
subst 1121 122 1045 1152 1154
subst 1044 1082 1047 1119 1155
subst 1044 1047 933 1081 1156
refl 1041
law 1158
subst 1043 124 933 1157 1159
+ 1 469
= 470 1161
= 468 1
+ 444 447
+ 929 1164
+ 449 494
+ 935 1166
= 1167 1
+ 447 450
+ 444 1169
+ 449 1170
+ 494 453
+ 449 1172
+ 452 1173
= 1174 1
+ 449 1169
+ 444 1176
+ 452 1172
+ 449 1178
= 1179 516
+ 452 530
+ 494 571
= 1181 1182
spec 578 447 579
spec 1183 450 1184
refl 1177
law 1186
subst 1180 1176 930 1185 1187
+ 452 516
+ 449 571
= 1189 1190
spec 578 444 579
spec 1191 1169 1192
subst 1175 1177 931 1188 1193
+ 450 1164
+ 449 1195
+ 453 1166
+ 452 1197
= 1198 571
= 1197 1
+ 450 447
+ 444 1201
+ 453 494
+ 449 1203
= 1204 516
+ 1 453
= 591 1206
spec 15 450 138
spec 1207 447 1208
refl 1202
law 1210
subst 1205 1201 1169 1209 1211
+ 453 516
+ 449 591
= 1213 1214
spec 598 444 599
spec 1215 447 1216
subst 1200 1202 1170 1212 1217
refl 1196
law 1219
subst 1199 1195 1170 1218 1220
spec 1017 1164 1018
subst 1168 1196 1171 1221 1222
subst 1168 1171 931 1194 1223
+ 929 120
+ 935 467
= 1226 1015
= 467 1
+ 64 139
* 1229 5
= 1230 1
* 64 5
* 139 5
+ 1232 1233
= 1234 1
+ 444 1095
+ 449 1233
= 1237 516
spec 1132 1 1133
refl 1236
law 1240
subst 1238 1095 447 1239 1241
+ 1 1233
= 1234 1243
= 899 445
spec 47 17 138
spec 1245 1 1246
refl 1103
law 1248
subst 1244 51 444 1247 1249
subst 1235 1236 1164 1242 1250
* 1229 1
+ 899 1131
= 1252 1253
* 107 1
+ 874 40
= 1255 1256
all 1257
spec 61 17 138
spec 1258 63 1259
spec 1254 1 1260
subst 1231 1103 1164 1251 1261
= 467 45
spec 1146 17 1147
refl 120
law 1265
subst 1263 67 1087 1264 1266
subst 1228 1102 1164 1262 1267
refl 1225
law 1269
subst 1227 120 1164 1268 1270
+ 1 467
= 468 1272
= 306 1
+ 64 69
* 1275 5
+ 69 63
* 1277 17
= 1278 1
* 69 5
+ 1232 1280
* 63 17
+ 1090 1282
= 1283 1
+ 449 1280
+ 452 1282
= 1286 571
spec 1096 5 1097
refl 1285
law 1289
subst 1287 1280 450 1288 1290
+ 1 1282
= 1283 1292
= 874 446
spec 47 64 138
spec 1294 5 1295
refl 1281
law 1297
subst 1293 1232 449 1296 1298
subst 1284 1285 929 1291 1299
* 1277 1
+ 874 1095
= 1301 1302
* 77 1
+ 1095 40
= 1304 1305
all 1306
spec 61 64 138
spec 1307 69 1308
spec 1303 5 1309
subst 1279 1281 929 1300 1310
= 306 444
spec 1110 64 1111
refl 119
law 1314
subst 1312 72 1275 1313 1315
subst 1274 1276 929 1311 1316
refl 121
law 1318
subst 1273 119 929 1317 1319
subst 1163 1225 1165 1271 1320
subst 1163 1165 931 1224 1321
refl 125
law 1323
subst 1162 121 931 1322 1324
subst 928 1041 934 1160 1325
subst 928 934 489 1040 1326
refl 129
law 1328
subst 927 125 489 1327 1329
subst 482 809 493 925 1330
subst 482 493 466 808 1331
refl 130
law 1333
subst 481 129 466 1332 1334
subst 476 477 466 479 1335
subst 475 130 466 1336 1334
= 442 480
= 441 1
+ 449 491
+ 448 1340
+ 446 1341
+ 445 1342
+ 444 1343
+ 447 484
+ 1344 1345
+ 452 508
+ 495 1347
+ 451 1348
+ 450 1349
+ 449 1350
+ 494 498
+ 1351 1352
= 1353 1
+ 1343 1345
+ 444 1355
+ 1350 1352
+ 449 1357
= 1358 516
= 1357 1
+ 1342 1345
+ 445 1361
+ 1349 1352
+ 450 1363
= 1364 523
= 1363 1
+ 1341 1345
+ 446 1367
+ 1348 1352
+ 451 1369
= 1370 528
= 1369 1
+ 447 461
+ 448 1373
+ 495 530
+ 494 551
= 1375 1376
spec 558 447 559
spec 1377 461 1378
+ 1340 1345
+ 448 1380
+ 1347 1352
+ 495 1382
= 1383 551
= 1382 1
+ 447 460
+ 449 1386
spec 1183 460 1184
+ 491 1345
+ 449 1389
+ 508 1352
+ 452 1391
= 1392 571
= 1391 1
+ 450 458
+ 447 1395
+ 451 1396
+ 455 612
+ 453 1398
+ 494 1399
+ 504 1400
= 1401 1
+ 451 1395
+ 447 1403
+ 504 1399
+ 494 1405
= 1406 530
+ 504 591
+ 453 622
= 1408 1409
spec 830 450 831
spec 1410 458 1411
refl 1404
law 1413
subst 1407 1403 460 1412 1414
+ 504 530
+ 494 622
= 1416 1417
spec 830 447 831
spec 1418 1395 1419
subst 1402 1404 1386 1415 1420
+ 490 1345
+ 451 1422
+ 507 1352
+ 504 1424
= 1425 622
= 1424 1
+ 452 456
+ 450 1428
+ 447 1429
+ 453 1430
+ 455 611
+ 453 1432
+ 494 1433
+ 505 1434
= 1435 1
+ 453 1429
+ 447 1437
+ 505 1433
+ 494 1439
= 1440 530
= 1439 1
+ 453 1428
+ 450 1443
+ 505 1432
+ 453 1445
= 1446 591
+ 505 575
+ 455 595
= 1448 1449
spec 847 452 848
spec 1450 456 1451
refl 1444
law 1453
subst 1447 1443 458 1452 1454
+ 505 591
+ 453 595
= 1456 1457
spec 847 450 848
spec 1458 1428 1459
subst 1442 1444 1395 1455 1460
refl 1438
law 1462
subst 1441 1437 1395 1461 1463
+ 505 530
+ 494 595
= 1465 1466
spec 847 447 848
spec 1467 1429 1468
subst 1436 1438 1396 1464 1469
+ 454 1345
+ 453 1471
+ 506 1352
+ 505 1473
= 1474 595
= 1473 1
+ 454 484
+ 447 1477
+ 506 498
+ 494 1479
= 1480 530
= 1479 1
+ 454 483
+ 450 1483
+ 506 497
+ 453 1485
= 1486 591
+ 506 575
+ 506 1
+ 455 1489
= 1488 1490
* 63 139
+ 1492 8
+ 1492 1
+ 5 1494
= 1493 1495
all 1496
spec 34 454 138
spec 1497 452 1498
spec 1491 455 1499
refl 1484
law 1501
subst 1487 1483 1428 1500 1502
+ 506 591
+ 453 1489
= 1504 1505
spec 1497 450 1498
spec 1506 483 1507
subst 1482 1484 1429 1503 1508
refl 1478
law 1510
subst 1481 1477 1429 1509 1511
+ 506 530
+ 494 1489
= 1513 1514
spec 1497 447 1498
spec 1515 484 1516
subst 1476 1478 1430 1512 1517
refl 1472
law 1519
subst 1475 1471 1430 1518 1520
+ 507 1
+ 505 1489
= 1522 1523
+ 842 5
+ 1525 1
= 1526 843
all 1527
spec 23 453 138
spec 1528 454 1529
spec 1524 1345 1530
subst 1427 1472 1431 1521 1531
subst 1427 1431 1396 1470 1532
refl 1423
law 1534
subst 1426 1422 1396 1533 1535
+ 508 1
+ 504 1522
= 1537 1538
spec 860 490 861
spec 1539 1345 1540
subst 1394 1423 1397 1536 1541
subst 1394 1397 1386 1421 1542
refl 1390
law 1544
subst 1393 1389 1386 1543 1545
+ 1347 1
+ 452 1537
= 1547 1548
spec 743 491 744
spec 1549 1345 1550
subst 1385 1390 1387 1546 1551
subst 1385 1387 1373 1388 1552
refl 1381
law 1554
subst 1384 1380 1373 1553 1555
+ 1348 1
+ 495 1547
= 1557 1558
spec 758 1340 759
spec 1559 1345 1560
subst 1372 1381 1374 1556 1561
subst 1372 1374 463 1379 1562
refl 1368
law 1564
subst 1371 1367 463 1563 1565
+ 1349 1
+ 451 1557
= 1567 1568
+ 504 5
+ 1570 1
+ 504 8
= 1571 1572
all 1573
spec 23 446 138
spec 1574 1341 1575
spec 1569 1345 1576
subst 1366 1368 464 1566 1577
refl 1362
law 1579
subst 1365 1361 464 1578 1580
+ 1350 1
+ 450 1567
= 1582 1583
spec 789 1342 790
spec 1584 1345 1585
subst 1360 1362 465 1581 1586
refl 1356
law 1588
subst 1359 1355 465 1587 1589
+ 1351 1
+ 449 1582
= 1591 1592
spec 804 1343 805
spec 1593 1345 1594
subst 1354 1356 466 1590 1595
+ 1344 116
+ 1351 440
= 1598 1591
= 440 1
+ 447 455
+ 450 452
+ 1601 1602
+ 494 496
+ 453 455
+ 1604 1605
= 1606 1
+ 455 1602
+ 447 1608
+ 496 1605
+ 494 1610
= 1611 530
= 1610 1
+ 450 1058
+ 453 1060
= 1615 591
refl 1614
law 1617
subst 1616 1058 483 1063 1618
+ 496 591
+ 453 627
= 1620 1621
spec 681 450 682
spec 1622 452 1623
subst 1613 1614 484 1619 1624
refl 1609
law 1626
subst 1612 1608 484 1625 1627
+ 1604 1
+ 494 627
= 1629 1630
spec 773 455 774
spec 1631 1602 1632
subst 1607 1609 1345 1628 1633
+ 1601 115
+ 1604 302
= 1636 1629
= 302 1
* 895 69
spec 901 69 907
= 302 447
refl 115
law 1642
subst 1641 18 895 913 1643
subst 1638 1639 1602 1640 1644
refl 1635
law 1646
subst 1637 115 1602 1645 1647
+ 1 302
= 440 1649
= 326 1
* 870 63
spec 876 63 878
= 326 909
refl 114
law 1655
subst 1654 113 870 884 1656
subst 1651 1652 1601 1653 1657
refl 116
law 1659
subst 1650 114 1601 1658 1660
subst 1600 1635 1603 1648 1661
subst 1600 1603 1345 1634 1662
refl 1597
law 1664
subst 1599 116 1345 1663 1665
+ 1 440
= 441 1667
= 439 1
+ 448 451
+ 446 1670
+ 445 1671
+ 449 490
+ 444 1673
+ 1672 1674
+ 495 504
+ 451 1676
+ 450 1677
+ 452 507
+ 449 1679
+ 1678 1680
= 1681 1
+ 444 1342
+ 445 1683
+ 450 516
+ 449 523
= 1685 1686
+ 5 591
= 787 1688
all 1689
spec 34 445 138
spec 1690 444 1691
spec 1687 1342 1692
+ 1671 1674
+ 445 1694
+ 1677 1680
+ 450 1696
= 1697 523
= 1696 1
+ 444 1341
+ 446 1700
+ 451 516
+ 449 528
= 1702 1703
+ 5 622
= 1572 1705
all 1706
spec 34 446 138
spec 1707 444 1708
spec 1704 1341 1709
+ 1670 1674
+ 446 1711
+ 1676 1680
+ 451 1713
= 1714 528
= 1713 1
+ 444 1340
+ 448 1717
+ 495 516
+ 449 551
= 1719 1720
spec 558 444 559
spec 1721 1340 1722
+ 451 1674
+ 448 1724
+ 504 1680
+ 495 1726
= 1727 551
= 1726 1
+ 451 1673
+ 444 1730
+ 504 1679
+ 449 1732
= 1733 516
+ 504 571
+ 452 622
= 1735 1736
spec 830 449 831
spec 1737 490 1738
refl 1731
law 1740
subst 1734 1730 1340 1739 1741
+ 504 516
+ 449 622
= 1743 1744
spec 830 444 831
spec 1745 1673 1746
subst 1729 1731 1717 1742 1747
refl 1725
law 1749
subst 1728 1724 1717 1748 1750
+ 1676 1
+ 495 622
= 1752 1753
spec 758 451 759
spec 1754 1674 1755
subst 1716 1725 1718 1751 1756
subst 1716 1718 1700 1723 1757
refl 1712
law 1759
subst 1715 1711 1700 1758 1760
+ 1677 1
+ 451 1752
= 1762 1763
spec 1574 1670 1575
spec 1764 1674 1765
subst 1699 1712 1701 1761 1766
subst 1699 1701 1683 1710 1767
refl 1695
law 1769
subst 1698 1694 1683 1768 1770
+ 1678 1
+ 450 1762
= 1772 1773
spec 789 1671 790
spec 1774 1674 1775
subst 1682 1695 1684 1771 1776
subst 1682 1684 1344 1693 1777
+ 1672 111
+ 1678 438
= 1780 1772
= 438 1
+ 449 454
+ 444 453
+ 1783 1784
+ 452 506
+ 449 505
+ 1786 1787
= 1788 1
+ 444 490
+ 449 1790
spec 1191 490 1192
+ 454 1784
+ 449 1793
+ 506 1787
+ 452 1795
= 1796 571
= 1795 1
+ 454 453
+ 444 1799
+ 506 505
+ 449 1801
= 1802 516
+ 1 506
= 1489 1804
spec 15 454 138
spec 1805 453 1806
refl 1800
law 1808
subst 1803 1799 490 1807 1809
+ 506 516
+ 449 1489
= 1811 1812
spec 1497 444 1498
spec 1813 453 1814
subst 1798 1800 1790 1810 1815
refl 1794
law 1817
subst 1797 1793 1790 1816 1818
+ 1786 1
+ 452 1489
= 1820 1821
spec 743 454 744
spec 1822 1784 1823
subst 1789 1794 1791 1819 1824
subst 1789 1791 1674 1792 1825
+ 1783 110
+ 1786 437
= 1828 1820
= 437 1
* 1109 17
* 1124 64
= 1832 1
+ 444 1282
* 139 64
+ 449 1835
= 1836 516
spec 1132 17 1133
refl 1834
law 1839
subst 1837 1282 453 1838 1840
spec 1140 17 1141
subst 1833 1834 1784 1841 1842
= 437 445
refl 110
law 1845
subst 1844 109 1109 1148 1846
subst 1830 1831 1784 1843 1847
refl 1827
law 1849
subst 1829 110 1784 1848 1850
+ 1 437
= 438 1852
= 296 1
* 872 64
* 1087 69
= 1856 1
* 69 64
+ 449 1858
* 63 69
+ 452 1860
= 1861 571
spec 1096 64 1097
refl 1859
law 1864
subst 1862 1858 454 1863 1865
spec 1104 64 1105
subst 1857 1859 1783 1866 1867
= 296 446
refl 108
law 1870
subst 1869 107 872 1112 1871
subst 1854 1855 1783 1868 1872
refl 111
law 1874
subst 1853 108 1783 1873 1875
subst 1782 1827 1785 1851 1876
subst 1782 1785 1674 1826 1877
refl 1779
law 1879
subst 1781 111 1674 1878 1880
+ 1 438
= 439 1882
= 436 1
+ 445 446
+ 1670 1885
+ 450 451
+ 1676 1887
= 1888 1
+ 446 451
+ 445 1890
+ 448 1891
+ 451 504
+ 450 1893
+ 495 1894
= 1895 1
+ 448 1890
+ 445 1897
+ 495 1893
+ 450 1899
= 1900 523
spec 553 451 560
refl 1898
law 1903
subst 1901 1897 1671 1902 1904
+ 495 523
+ 450 551
= 1906 1907
spec 558 445 559
spec 1908 1890 1909
subst 1896 1898 1672 1905 1910
+ 451 1885
+ 448 1912
+ 504 1887
+ 495 1914
= 1915 551
= 1914 1
+ 451 446
+ 445 1918
+ 504 451
+ 450 1920
= 1921 523
+ 1 504
= 622 1923
spec 15 451 138
spec 1924 446 1925
refl 1919
law 1927
subst 1922 1918 1890 1926 1928
+ 504 523
+ 450 622
= 1930 1931
spec 830 445 831
spec 1932 446 1933
subst 1917 1919 1891 1929 1934
refl 1913
law 1936
subst 1916 1912 1891 1935 1937
spec 1754 1885 1755
subst 1889 1913 1892 1938 1939
subst 1889 1892 1672 1911 1940
+ 1670 105
+ 1676 435
= 1943 1752
= 435 1
* 1275 1
* 1277 5
= 1947 1
+ 899 874
* 63 5
+ 1280 1950
= 1951 1
+ 445 874
+ 450 1950
= 1954 523
spec 1096 1 1097
refl 1953
law 1957
subst 1955 874 446 1956 1958
+ 1 1950
= 1951 1960
spec 1294 1 1295
refl 1949
law 1963
subst 1961 899 445 1962 1964
subst 1952 1953 1885 1959 1965
spec 1303 1 1309
subst 1948 1949 1885 1966 1967
= 435 45
refl 105
law 1970
subst 1969 72 1275 1313 1971
subst 1945 1946 1885 1968 1972
refl 1942
law 1974
subst 1944 105 1885 1973 1975
+ 1 435
= 436 1977
= 293 1
* 1087 5
* 1229 17
= 1981 1
+ 50 1950
* 64 17
* 139 17
+ 1984 1985
= 1986 1
+ 448 1950
+ 495 1985
= 1989 551
spec 1132 5 1133
refl 1988
law 1992
subst 1990 1950 451 1991 1993
+ 1 1985
= 1986 1995
spec 1245 5 1246
refl 1983
law 1998
subst 1996 50 448 1997 1999
subst 1987 1988 1670 1994 2000
spec 1254 5 1260
subst 1982 1983 1670 2001 2002
= 293 444
refl 104
law 2005
subst 2004 67 1087 1264 2006
subst 1979 1980 1670 2003 2007
refl 106
law 2009
subst 1978 104 1670 2008 2010
subst 1884 1942 1886 1976 2011
subst 1884 1886 1672 1941 2012
refl 112
law 2014
subst 1883 106 1672 2013 2015
subst 1669 1779 1675 1881 2016
subst 1669 1675 1344 1778 2017
refl 117
law 2019
subst 1668 112 1344 2018 2020
subst 1339 1597 1346 1666 2021
subst 1339 1346 466 1596 2022
refl 118
law 2024
subst 1338 117 466 2023 2025
subst 443 477 466 479 2026
subst 443 466 130 1337 2027
gen 2028
gen 2029
gen 2030
gen 2031
gen 2032
gen 2033
mp 137 434 2034
intro 2035
* 66 145
+ 143 2037
* 77 139
+ 2039 150
+ 152 81
+ 2040 2041
+ 2038 2042
= 2043 1
* 17 17
* 64 64
* 69 69
* 63 63
+ 506 2048
+ 506 2049
+ 2047 2050
+ 455 2051
+ 454 2052
+ 2046 2053
+ 453 2054
+ 452 2055
+ 495 2056
+ 495 2057
+ 2045 2058
+ 451 2059
+ 450 2060
+ 449 2061
+ 448 2062
+ 447 2063
+ 446 2064
+ 445 2065
+ 444 2066
* 66 142
+ 2068 158
+ 160 89
* 80 69
+ 2071 163
+ 2070 2072
+ 2069 2073
= 1 2074
= 2074 1
+ 506 506
+ 455 2077
+ 454 2078
+ 2046 2079
+ 453 2080
+ 452 2081
+ 2045 2082
+ 450 2083
+ 449 2084
+ 447 2085
+ 444 2086
+ 2047 2048
+ 495 2088
+ 495 2089
+ 451 2090
+ 448 2091
+ 446 2092
+ 445 2093
+ 2087 2094
+ 1492 1492
+ 496 2096
+ 506 2097
+ 2047 2098
+ 505 2099
+ 455 2100
+ 2046 2101
+ 453 2102
+ 452 2103
+ 494 2104
+ 449 2105
* 139 139
+ 2048 2107
+ 454 2108
+ 454 2109
+ 504 2110
+ 495 2111
+ 451 2112
+ 450 2113
+ 2106 2114
= 2115 1
+ 2086 2094
+ 444 2117
+ 2105 2114
+ 449 2119
= 2120 516
= 2119 1
+ 446 2063
+ 445 2123
+ 447 2124
+ 1492 2107
+ 1492 2126
+ 2048 2127
+ 496 2128
+ 506 2129
+ 2047 2130
+ 505 2131
+ 455 2132
+ 454 2133
+ 454 2134
+ 2046 2135
+ 504 2136
+ 453 2137
+ 452 2138
+ 495 2139
+ 451 2140
+ 450 2141
+ 494 2142
= 2143 1
+ 447 2123
+ 445 2145
+ 494 2141
+ 450 2147
= 2148 523
spec 532 2063 540
refl 2146
law 2151
subst 2149 2145 2065 2150 2152
spec 952 2123 953
subst 2144 2146 2066 2153 2154
+ 2085 2094
+ 447 2156
+ 2104 2114
+ 494 2158
= 2159 530
= 2158 1
+ 448 2061
+ 446 2162
+ 445 2163
+ 449 2164
+ 495 2138
+ 451 2166
+ 450 2167
+ 452 2168
= 2169 1
+ 449 2163
+ 445 2171
+ 452 2167
+ 450 2173
= 2174 523
= 2173 1
+ 449 2162
+ 446 2177
+ 452 2166
+ 451 2179
= 2180 528
spec 975 2061 976
refl 2178
law 2183
subst 2181 2177 2063 2182 2184
spec 573 2162 580
subst 2176 2178 2123 2185 2186
refl 2172
law 2188
subst 2175 2171 2123 2187 2189
spec 983 2163 984
subst 2170 2172 2124 2190 2191
+ 2084 2094
+ 449 2193
+ 2103 2114
+ 452 2195
= 2196 571
= 2195 1
+ 448 2060
+ 446 2199
+ 445 2200
+ 450 2201
+ 495 2137
+ 451 2203
+ 450 2204
+ 453 2205
= 2206 1
+ 450 2200
+ 445 2208
+ 453 2204
+ 450 2210
= 2211 523
= 2210 1
+ 450 2199
+ 446 2214
+ 453 2203
+ 451 2216
= 2217 528
spec 1000 2060 1001
refl 2215
law 2220
subst 2218 2214 2162 2219 2221
spec 593 2199 600
subst 2213 2215 2163 2222 2223
refl 2209
law 2225
subst 2212 2208 2163 2224 2226
spec 1008 2200 1009
subst 2207 2209 2164 2227 2228
+ 2083 2094
+ 450 2230
+ 2102 2114
+ 453 2232
= 2233 591
= 2232 1
+ 451 2058
+ 448 2236
+ 446 2237
+ 445 2238
+ 2045 2239
+ 504 2135
+ 495 2241
+ 451 2242
+ 450 2243
+ 2046 2244
= 2245 1
+ 2045 2238
+ 445 2247
+ 2046 2243
+ 450 2249
= 2250 523
= 2249 1
+ 2045 2237
+ 446 2253
+ 2046 2242
+ 451 2255
= 2256 528
= 2255 1
+ 2045 2236
+ 448 2259
+ 2046 2241
+ 495 2261
= 2262 551
+ 2046 622
+ 2046 1
+ 504 2265
= 2264 2266
+ 2047 8
+ 2047 1
+ 5 2269
= 2268 2270
all 2271
spec 34 2045 138
spec 2272 451 2273
spec 2267 2058 2274
refl 2260
law 2276
subst 2263 2259 2060 2275 2277
+ 2046 551
+ 495 2265
= 2279 2280
spec 2272 448 2273
spec 2281 2236 2282
subst 2258 2260 2199 2278 2283
refl 2254
law 2285
subst 2257 2253 2199 2284 2286
+ 2046 528
+ 451 2265
= 2288 2289
spec 2272 446 2273
spec 2290 2237 2291
subst 2252 2254 2200 2287 2292
refl 2248
law 2294
subst 2251 2247 2200 2293 2295
+ 2046 523
+ 450 2265
= 2297 2298
spec 2272 445 2273
spec 2299 2238 2300
subst 2246 2248 2201 2296 2301
+ 2082 2094
+ 2045 2303
+ 2101 2114
+ 2046 2305
= 2306 2265
= 2305 1
+ 495 2055
+ 495 2309
+ 451 2310
+ 448 2311
+ 446 2312
+ 445 2313
+ 452 2314
+ 454 2132
+ 454 2316
+ 504 2317
+ 495 2318
+ 451 2319
+ 450 2320
+ 455 2321
= 2322 1
+ 452 2313
+ 445 2324
+ 455 2320
+ 450 2326
= 2327 523
= 2326 1
+ 452 2312
+ 446 2330
+ 455 2319
+ 451 2332
= 2333 528
= 2332 1
+ 452 2311
+ 448 2336
+ 455 2318
+ 495 2338
= 2339 551
= 2338 1
+ 452 2310
+ 451 2342
+ 455 2317
+ 504 2344
= 2345 622
= 2344 1
+ 452 2309
+ 495 2348
+ 455 2316
+ 454 2350
= 2351 555
+ 455 555
+ 454 575
= 2353 2354
spec 630 495 631
spec 2355 2055 2356
refl 2349
law 2358
subst 2352 2348 2057 2357 2359
spec 2355 2309 2356
subst 2347 2349 2058 2360 2361
refl 2343
law 2363
subst 2346 2342 2058 2362 2364
spec 625 2310 632
subst 2341 2343 2236 2365 2366
refl 2337
law 2368
subst 2340 2336 2236 2367 2369
+ 455 551
+ 495 575
= 2371 2372
spec 630 448 631
spec 2373 2311 2374
subst 2335 2337 2237 2370 2375
refl 2331
law 2377
subst 2334 2330 2237 2376 2378
spec 639 2312 640
subst 2329 2331 2238 2379 2380
refl 2325
law 2382
subst 2328 2324 2238 2381 2383
+ 455 523
+ 450 575
= 2385 2386
spec 630 445 631
spec 2387 2313 2388
subst 2323 2325 2239 2384 2389
+ 2081 2094
+ 452 2391
+ 2100 2114
+ 455 2393
= 2394 575
= 2393 1
+ 495 2054
+ 495 2397
+ 451 2398
+ 448 2399
+ 446 2400
+ 445 2401
+ 453 2402
+ 454 2131
+ 454 2404
+ 504 2405
+ 495 2406
+ 451 2407
+ 450 2408
+ 505 2409
= 2410 1
+ 453 2401
+ 445 2412
+ 505 2408
+ 450 2414
= 2415 523
= 2414 1
+ 453 2400
+ 446 2418
+ 505 2407
+ 451 2420
= 2421 528
= 2420 1
+ 453 2399
+ 448 2424
+ 505 2406
+ 495 2426
= 2427 551
= 2426 1
+ 453 2398
+ 451 2430
+ 505 2405
+ 504 2432
= 2433 622
= 2432 1
+ 453 2397
+ 495 2436
+ 505 2404
+ 454 2438
= 2439 555
+ 505 555
+ 454 595
= 2441 2442
spec 847 495 848
spec 2443 2054 2444
refl 2437
law 2446
subst 2440 2436 2309 2445 2447
spec 2443 2397 2444
subst 2435 2437 2310 2448 2449
refl 2431
law 2451
subst 2434 2430 2310 2450 2452
+ 505 622
= 2454 855
spec 847 451 848
spec 2455 2398 2456
subst 2429 2431 2311 2453 2457
refl 2425
law 2459
subst 2428 2424 2311 2458 2460
+ 505 551
+ 495 595
= 2462 2463
spec 847 448 848
spec 2464 2399 2465
subst 2423 2425 2312 2461 2466
refl 2419
law 2468
subst 2422 2418 2312 2467 2469
spec 841 2400 849
subst 2417 2419 2313 2470 2471
refl 2413
law 2473
subst 2416 2412 2313 2472 2474
+ 505 523
+ 450 595
= 2476 2477
spec 847 445 848
spec 2478 2401 2479
subst 2411 2413 2314 2475 2480
+ 2080 2094
+ 453 2482
+ 2099 2114
+ 505 2484
= 2485 595
= 2484 1
+ 495 2053
+ 495 2488
+ 451 2489
+ 448 2490
+ 446 2491
+ 445 2492
+ 2046 2493
+ 454 2130
+ 454 2495
+ 504 2496
+ 495 2497
+ 451 2498
+ 450 2499
+ 2047 2500
= 2501 1
+ 2046 2492
+ 445 2503
+ 2047 2499
+ 450 2505
= 2506 523
= 2505 1
+ 2046 2491
+ 446 2509
+ 2047 2498
+ 451 2511
= 2512 528
= 2511 1
+ 2046 2490
+ 448 2515
+ 2047 2497
+ 495 2517
= 2518 551
= 2517 1
+ 2046 2489
+ 451 2521
+ 2047 2496
+ 504 2523
= 2524 622
= 2523 1
+ 2046 2488
+ 495 2527
+ 2047 2495
+ 454 2529
= 2530 555
+ 2047 555
+ 454 2269
= 2532 2533
+ 2048 8
+ 2048 1
+ 5 2536
= 2535 2537
all 2538
spec 34 2046 138
spec 2539 495 2540
spec 2534 2053 2541
refl 2528
law 2543
subst 2531 2527 2397 2542 2544
spec 2534 2488 2541
subst 2526 2528 2398 2545 2546
refl 2522
law 2548
subst 2525 2521 2398 2547 2549
+ 2047 622
+ 504 2269
= 2551 2552
spec 2539 451 2540
spec 2553 2489 2554
subst 2520 2522 2399 2550 2555
refl 2516
law 2557
subst 2519 2515 2399 2556 2558
+ 2047 551
+ 495 2269
= 2560 2561
spec 2539 448 2540
spec 2562 2490 2563
subst 2514 2516 2400 2559 2564
refl 2510
law 2566
subst 2513 2509 2400 2565 2567
+ 2047 528
+ 451 2269
= 2569 2570
spec 2539 446 2540
spec 2571 2491 2572
subst 2508 2510 2401 2568 2573
refl 2504
law 2575
subst 2507 2503 2401 2574 2576
+ 2047 523
+ 450 2269
= 2578 2579
spec 2539 445 2540
spec 2580 2492 2581
subst 2502 2504 2402 2577 2582
+ 2079 2094
+ 2046 2584
+ 2098 2114
+ 2047 2586
= 2587 2269
= 2586 1
+ 495 2052
+ 495 2590
+ 451 2591
+ 448 2592
+ 446 2593
+ 445 2594
+ 454 2595
+ 454 2129
+ 454 2597
+ 504 2598
+ 495 2599
+ 451 2600
+ 450 2601
+ 506 2602
= 2603 1
+ 454 2594
+ 445 2605
+ 506 2601
+ 450 2607
= 2608 523
= 2607 1
+ 454 2593
+ 446 2611
+ 506 2600
+ 451 2613
= 2614 528
= 2613 1
+ 454 2592
+ 448 2617
+ 506 2599
+ 495 2619
= 2620 551
= 2619 1
+ 454 2591
+ 451 2623
+ 506 2598
+ 504 2625
= 2626 622
= 2625 1
+ 454 2590
+ 495 2629
+ 506 2597
+ 454 2631
= 2632 555
+ 506 555
+ 454 1489
= 2634 2635
spec 1497 495 1498
spec 2636 2052 2637
refl 2630
law 2639
subst 2633 2629 2488 2638 2640
spec 2636 2590 2637
subst 2628 2630 2489 2641 2642
refl 2624
law 2644
subst 2627 2623 2489 2643 2645
+ 506 622
+ 504 1489
= 2647 2648
spec 1497 451 1498
spec 2649 2591 2650
subst 2622 2624 2490 2646 2651
refl 2618
law 2653
subst 2621 2617 2490 2652 2654
+ 506 551
+ 495 1489
= 2656 2657
spec 1497 448 1498
spec 2658 2592 2659
subst 2616 2618 2491 2655 2660
refl 2612
law 2662
subst 2615 2611 2491 2661 2663
+ 506 528
+ 451 1489
= 2665 2666
spec 1497 446 1498
spec 2667 2593 2668
subst 2610 2612 2492 2664 2669
refl 2606
law 2671
subst 2609 2605 2492 2670 2672
+ 506 523
+ 450 1489
= 2674 2675
spec 1497 445 1498
spec 2676 2594 2677
subst 2604 2606 2493 2673 2678
+ 2078 2094
+ 454 2680
+ 2097 2114
+ 506 2682
= 2683 1489
= 2682 1
+ 495 2051
+ 495 2686
+ 451 2687
+ 448 2688
+ 446 2689
+ 445 2690
+ 455 2691
+ 454 2128
+ 454 2693
+ 504 2694
+ 495 2695
+ 451 2696
+ 450 2697
+ 496 2698
= 2699 1
+ 455 2690
+ 445 2701
+ 496 2697
+ 450 2703
= 2704 523
= 2703 1
+ 455 2689
+ 446 2707
+ 496 2696
+ 451 2709
= 2710 528
= 2709 1
+ 455 2688
+ 448 2713
+ 496 2695
+ 495 2715
= 2716 551
= 2715 1
+ 455 2687
+ 451 2719
+ 496 2694
+ 504 2721
= 2722 622
= 2721 1
+ 455 2686
+ 495 2725
+ 496 2693
+ 454 2727
= 2728 555
+ 496 555
+ 454 627
= 2730 2731
spec 681 495 682
spec 2732 2051 2733
refl 2726
law 2735
subst 2729 2725 2590 2734 2736
spec 2732 2686 2733
subst 2724 2726 2591 2737 2738
refl 2720
law 2740
subst 2723 2719 2591 2739 2741
spec 691 2687 692
subst 2718 2720 2592 2742 2743
refl 2714
law 2745
subst 2717 2713 2592 2744 2746
spec 1069 2688 1070
subst 2712 2714 2593 2747 2748
refl 2708
law 2750
subst 2711 2707 2593 2749 2751
spec 700 2689 701
subst 2706 2708 2594 2752 2753
refl 2702
law 2755
subst 2705 2701 2594 2754 2756
+ 496 523
= 2758 1077
spec 681 445 682
spec 2759 2690 2760
subst 2700 2702 2595 2757 2761
+ 2077 2094
+ 455 2763
+ 2096 2114
+ 496 2765
= 2766 627
= 2765 1
+ 2047 2049
+ 495 2769
+ 495 2770
+ 451 2771
+ 448 2772
+ 446 2773
+ 445 2774
+ 506 2775
+ 2048 2126
+ 454 2777
+ 454 2778
+ 504 2779
+ 495 2780
+ 451 2781
+ 450 2782
+ 1492 2783
= 2784 1
+ 506 2774
+ 445 2786
+ 1492 2782
+ 450 2788
= 2789 523
= 2788 1
+ 506 2773
+ 446 2792
+ 1492 2781
+ 451 2794
= 2795 528
= 2794 1
+ 506 2772
+ 448 2798
+ 1492 2780
+ 495 2800
= 2801 551
= 2800 1
+ 506 2771
+ 451 2804
+ 1492 2779
+ 504 2806
= 2807 622
= 2806 1
+ 506 2770
+ 495 2810
+ 1492 2778
+ 454 2812
= 2813 555
= 2812 1
+ 506 2769
+ 495 2816
+ 1492 2777
+ 454 2818
= 2819 555
+ 1492 2536
+ 2048 1494
= 2821 2822
* 139 168
+ 2824 8
+ 2824 1
+ 5 2826
= 2825 2827
all 2828
spec 34 506 138
spec 2829 2047 2830
spec 2823 2049 2831
refl 2817
law 2833
subst 2820 2816 2051 2832 2834
+ 1492 555
+ 454 1494
= 2836 2837
spec 2829 495 2830
spec 2838 2769 2839
subst 2815 2817 2686 2835 2840
refl 2811
law 2842
subst 2814 2810 2686 2841 2843
spec 2838 2770 2839
subst 2809 2811 2687 2844 2845
refl 2805
law 2847
subst 2808 2804 2687 2846 2848
+ 1492 622
+ 504 1494
= 2850 2851
spec 2829 451 2830
spec 2852 2771 2853
subst 2803 2805 2688 2849 2854
refl 2799
law 2856
subst 2802 2798 2688 2855 2857
+ 1492 551
+ 495 1494
= 2859 2860
spec 2829 448 2830
spec 2861 2772 2862
subst 2797 2799 2689 2858 2863
refl 2793
law 2865
subst 2796 2792 2689 2864 2866
+ 1492 528
+ 451 1494
= 2868 2869
spec 2829 446 2830
spec 2870 2773 2871
subst 2791 2793 2690 2867 2872
refl 2787
law 2874
subst 2790 2786 2690 2873 2875
+ 1492 523
+ 450 1494
= 2877 2878
spec 2829 445 2830
spec 2879 2774 2880
subst 2785 2787 2691 2876 2881
+ 506 2094
+ 506 2883
+ 1492 2114
+ 1492 2885
= 2886 1494
= 2885 1
+ 506 2093
+ 445 2889
+ 1492 2113
+ 450 2891
= 2892 523
= 2891 1
+ 506 2092
+ 446 2895
+ 1492 2112
+ 451 2897
= 2898 528
= 2897 1
+ 506 2091
+ 448 2901
+ 1492 2111
+ 495 2903
= 2904 551
= 2903 1
+ 506 2090
+ 451 2907
+ 1492 2110
+ 504 2909
= 2910 622
= 2909 1
+ 506 2089
+ 495 2913
+ 1492 2109
+ 454 2915
= 2916 555
= 2915 1
+ 506 2088
+ 495 2919
+ 1492 2108
+ 454 2921
= 2922 555
spec 2823 2048 2831
refl 2920
law 2925
subst 2923 2919 2769 2924 2926
spec 2838 2088 2839
subst 2918 2920 2770 2927 2928
refl 2914
law 2930
subst 2917 2913 2770 2929 2931
spec 2838 2089 2839
subst 2912 2914 2771 2932 2933
refl 2908
law 2935
subst 2911 2907 2771 2934 2936
spec 2852 2090 2853
subst 2906 2908 2772 2937 2938
refl 2902
law 2940
subst 2905 2901 2772 2939 2941
spec 2861 2091 2862
subst 2900 2902 2773 2942 2943
refl 2896
law 2945
subst 2899 2895 2773 2944 2946
spec 2870 2092 2871
subst 2894 2896 2774 2947 2948
refl 2890
law 2950
subst 2893 2889 2774 2949 2951
spec 2879 2093 2880
subst 2888 2890 2775 2952 2953
refl 2884
law 2955
subst 2887 2883 2775 2954 2956
+ 2096 1
+ 1492 1494
= 2958 2959
+ 2824 5
+ 2961 1
= 2962 2825
all 2963
spec 23 506 138
spec 2964 506 2965
spec 2960 2094 2966
subst 2768 2884 2776 2957 2967
subst 2768 2776 2691 2882 2968
refl 2764
law 2970
subst 2767 2763 2691 2969 2971
+ 2097 1
+ 496 2958
= 2973 2974
+ 676 5
+ 2976 1
= 2977 677
all 2978
spec 23 455 138
spec 2979 2077 2980
spec 2975 2094 2981
subst 2685 2764 2692 2972 2982
subst 2685 2692 2595 2762 2983
refl 2681
law 2985
subst 2684 2680 2595 2984 2986
+ 2098 1
+ 506 2973
= 2988 2989
+ 1492 5
+ 2991 1
= 2992 1493
all 2993
spec 23 454 138
spec 2994 2078 2995
spec 2990 2094 2996
subst 2589 2681 2596 2987 2997
subst 2589 2596 2493 2679 2998
refl 2585
law 3000
subst 2588 2584 2493 2999 3001
+ 2099 1
+ 2047 2988
= 3003 3004
+ 2048 5
+ 3006 1
= 3007 2535
all 3008
spec 23 2046 138
spec 3009 2079 3010
spec 3005 2094 3011
subst 2487 2585 2494 3002 3012
subst 2487 2494 2402 2583 3013
refl 2483
law 3015
subst 2486 2482 2402 3014 3016
+ 2100 1
+ 505 3003
= 3018 3019
spec 1528 2080 1529
spec 3020 2094 3021
subst 2396 2483 2403 3017 3022
subst 2396 2403 2314 2481 3023
refl 2392
law 3025
subst 2395 2391 2314 3024 3026
+ 2101 1
+ 455 3018
= 3028 3029
spec 713 2081 714
spec 3030 2094 3031
subst 2308 2392 2315 3027 3032
subst 2308 2315 2239 2390 3033
refl 2304
law 3035
subst 2307 2303 2239 3034 3036
+ 2102 1
+ 2046 3028
= 3038 3039
+ 2047 5
+ 3041 1
= 3042 2268
all 3043
spec 23 2045 138
spec 3044 2082 3045
spec 3040 2094 3046
subst 2235 2304 2240 3037 3047
subst 2235 2240 2201 2302 3048
refl 2231
law 3050
subst 2234 2230 2201 3049 3051
+ 2103 1
+ 453 3038
= 3053 3054
spec 728 2083 729
spec 3055 2094 3056
subst 2198 2231 2202 3052 3057
subst 2198 2202 2164 2229 3058
refl 2194
law 3060
subst 2197 2193 2164 3059 3061
+ 2104 1
+ 452 3053
= 3063 3064
spec 743 2084 744
spec 3065 2094 3066
subst 2161 2194 2165 3062 3067
subst 2161 2165 2124 2192 3068
refl 2157
law 3070
subst 2160 2156 2124 3069 3071
+ 2105 1
+ 494 3063
= 3073 3074
spec 773 2085 774
spec 3075 2094 3076
subst 2122 2157 2125 3072 3077
subst 2122 2125 2066 2155 3078
refl 2118
law 3080
subst 2121 2117 2066 3079 3081
+ 2106 1
+ 449 3073
= 3083 3084
spec 804 2086 805
spec 3085 2094 3086
subst 2116 2118 2067 3082 3087
+ 2087 95
+ 2106 2073
= 3090 3083
= 2073 1
+ 451 2088
+ 446 3093
+ 495 495
+ 448 3095
+ 445 3096
+ 3094 3097
+ 504 2108
+ 451 3099
+ 454 454
+ 495 3101
+ 450 3102
+ 3100 3103
= 3104 1
+ 445 2092
+ 446 3106
+ 451 523
+ 450 528
= 3108 3109
spec 1707 445 1708
spec 3110 2092 3111
+ 3093 3097
+ 446 3113
+ 3099 3103
+ 451 3115
= 3116 528
= 3115 1
+ 448 2090
+ 445 3119
+ 451 3120
+ 495 2110
+ 450 3122
+ 504 3123
= 3124 1
+ 451 3119
+ 445 3126
+ 504 3122
+ 450 3128
= 3129 523
+ 504 551
= 3131 1753
spec 830 448 831
spec 3132 2090 3133
refl 3127
law 3135
subst 3130 3126 2092 3134 3136
spec 1932 3119 1933
subst 3125 3127 3106 3137 3138
+ 2088 3097
+ 451 3140
+ 2108 3103
+ 504 3142
= 3143 622
= 3142 1
+ 495 2048
+ 495 3146
+ 448 3147
+ 445 3148
+ 2047 3149
+ 454 2107
+ 454 3151
+ 495 3152
+ 450 3153
+ 2048 3154
= 3155 1
+ 2047 3148
+ 445 3157
+ 2048 3153
+ 450 3159
= 3160 523
= 3159 1
+ 2047 3147
+ 448 3163
+ 2048 3152
+ 495 3165
= 3166 551
= 3165 1
+ 2047 3146
+ 495 3169
+ 2048 3151
+ 454 3171
= 3172 555
+ 2048 555
+ 454 2536
= 3174 3175
+ 2107 8
+ 2107 1
+ 5 3178
= 3177 3179
all 3180
spec 34 2047 138
spec 3181 495 3182
spec 3176 2048 3183
refl 3170
law 3185
subst 3173 3169 2089 3184 3186
spec 3176 3146 3183
subst 3168 3170 2090 3187 3188
refl 3164
law 3190
subst 3167 3163 2090 3189 3191
+ 2048 551
+ 495 2536
= 3193 3194
spec 3181 448 3182
spec 3195 3147 3196
subst 3162 3164 3119 3192 3197
refl 3158
law 3199
subst 3161 3157 3119 3198 3200
+ 2048 523
+ 450 2536
= 3202 3203
spec 3181 445 3182
spec 3204 3148 3205
subst 3156 3158 3120 3201 3206
+ 2048 3097
+ 2047 3208
+ 2107 3103
+ 2048 3210
= 3211 2536
= 3210 1
+ 2048 3096
+ 445 3214
+ 2107 3102
+ 450 3216
= 3217 523
= 3216 1
+ 2048 3095
+ 448 3220
+ 2107 3101
+ 495 3222
= 3223 551
= 3222 1
+ 2048 495
+ 495 3226
+ 2107 454
+ 454 3228
= 3229 555
+ 1 2107
= 3178 3231
spec 15 2048 138
spec 3232 495 3233
refl 3227
law 3235
subst 3230 3226 3146 3234 3236
+ 2107 555
+ 454 3178
= 3238 3239
* 168 168
+ 3241 8
+ 3241 1
+ 5 3243
= 3242 3244
all 3245
spec 34 2048 138
spec 3246 495 3247
spec 3240 495 3248
subst 3225 3227 3147 3237 3249
refl 3221
law 3251
subst 3224 3220 3147 3250 3252
+ 2107 551
+ 495 3178
= 3254 3255
spec 3246 448 3247
spec 3256 3095 3257
subst 3219 3221 3148 3253 3258
refl 3215
law 3260
subst 3218 3214 3148 3259 3261
+ 2107 523
+ 450 3178
= 3263 3264
spec 3246 445 3247
spec 3265 3096 3266
subst 3213 3215 3149 3262 3267
refl 3209
law 3269
subst 3212 3208 3149 3268 3270
+ 2108 1
+ 2048 3178
= 3272 3273
+ 2107 5
+ 3275 1
= 3276 3177
all 3277
spec 23 2047 138
spec 3278 2048 3279
spec 3274 3097 3280
subst 3145 3209 3150 3271 3281
subst 3145 3150 3120 3207 3282
refl 3141
law 3284
subst 3144 3140 3120 3283 3285
+ 3099 1
+ 504 3272
= 3287 3288
spec 860 2088 861
spec 3289 3097 3290
subst 3118 3141 3121 3286 3291
subst 3118 3121 3106 3139 3292
refl 3114
law 3294
subst 3117 3113 3106 3293 3295
+ 3100 1
+ 451 3287
= 3297 3298
spec 1574 3093 1575
spec 3299 3097 3300
subst 3105 3114 3107 3296 3301
subst 3105 3107 2094 3112 3302
+ 3094 94
+ 3100 2072
= 3305 3297
= 2072 1
+ 445 495
+ 448 495
+ 3308 3309
+ 450 454
+ 495 454
+ 3311 3312
= 3313 1
+ 495 3309
+ 445 3315
+ 454 3312
+ 450 3317
= 3318 523
+ 454 551
+ 495 555
= 3320 3321
+ 506 8
+ 5 1489
= 3323 3324
all 3325
spec 34 495 138
spec 3326 448 3327
spec 3322 495 3328
refl 3316
law 3330
subst 3319 3315 3096 3329 3331
+ 3311 1
+ 450 555
= 3333 3334
spec 789 495 790
spec 3335 3309 3336
subst 3314 3316 3097 3332 3337
+ 3308 93
+ 3311 163
= 3340 3333
= 163 1
+ 5 64
* 3343 17
+ 17 69
* 3345 64
= 3346 1
+ 448 1984
+ 495 1858
= 3349 551
spec 1294 17 1295
refl 3348
law 3352
subst 3350 1984 495 3351 3353
* 3345 1
+ 51 874
= 3355 3356
spec 905 64 906
spec 3357 17 3358
subst 3347 3348 3309 3354 3359
= 163 445
spec 882 5 883
refl 93
law 3363
subst 3361 80 3343 3362 3364
subst 3342 3344 3309 3360 3365
refl 3339
law 3367
subst 3341 93 3309 3366 3368
+ 1 163
= 2072 3370
= 2071 1
+ 1 17
* 3373 64
* 3343 1
+ 40 899
= 3375 3376
spec 60 17 877
spec 3377 64 3378
= 2071 446
spec 911 1 912
refl 92
law 3382
subst 3380 25 3373 3381 3383
subst 3372 3374 3308 3379 3384
refl 94
law 3386
subst 3371 92 3308 3385 3387
subst 3307 3339 3310 3369 3388
subst 3307 3310 3097 3338 3389
refl 3304
law 3391
subst 3306 94 3097 3390 3392
+ 1 2072
= 2073 3394
= 2070 1
+ 451 2048
+ 446 2047
+ 3397 3398
+ 504 2107
+ 3400 3397
= 3401 1
+ 446 2088
+ 451 3403
spec 824 2088 832
+ 2048 3398
+ 451 3406
+ 2107 3397
+ 504 3408
= 3409 622
= 3408 1
+ 2048 2047
+ 446 3412
+ 2107 2048
+ 451 3414
= 3415 528
spec 3232 2047 3233
refl 3413
law 3418
subst 3416 3412 2088 3417 3419
+ 2107 528
+ 451 3178
= 3421 3422
spec 3246 446 3247
spec 3423 2047 3424
subst 3411 3413 3403 3420 3425
refl 3407
law 3427
subst 3410 3406 3403 3426 3428
+ 3400 1
+ 504 3178
= 3430 3431
spec 860 2048 861
spec 3432 3398 3433
subst 3402 3407 3404 3429 3434
subst 3402 3404 3094 3405 3435
+ 3397 90
+ 3400 89
= 3438 3430
= 89 1
* 881 69
+ 5 63
* 3442 1
+ 40 1095
= 3443 3444
spec 60 69 877
spec 3445 69 3446
= 89 447
spec 1110 1 1111
refl 90
law 3450
subst 3448 75 881 3449 3451
subst 3440 3441 3398 3447 3452
refl 3437
law 3454
subst 3439 90 3398 3453 3455
+ 1 89
= 2070 3457
= 160 1
* 3442 63
+ 17 139
* 3461 1
+ 51 1131
= 3462 3463
spec 905 63 906
spec 3464 63 3465
= 160 909
spec 1146 5 1147
refl 89
law 3469
subst 3467 77 3442 3468 3470
subst 3459 3460 3397 3466 3471
refl 91
law 3473
subst 3458 89 3397 3472 3474
subst 3396 3437 3399 3456 3475
subst 3396 3399 3094 3436 3476
refl 95
law 3478
subst 3395 91 3094 3477 3479
subst 3092 3304 3098 3393 3480
subst 3092 3098 2094 3303 3481
refl 3089
law 3483
subst 3091 95 2094 3482 3484
+ 1 2073
= 2074 3486
= 2069 1
+ 453 506
+ 452 3489
+ 2045 3490
+ 447 3491
+ 444 3492
+ 455 506
+ 454 3494
+ 2046 3495
+ 450 3496
+ 449 3497
+ 3493 3498
+ 505 1492
+ 455 3500
+ 2046 3501
+ 494 3502
+ 449 3503
+ 496 1492
+ 506 3505
+ 2047 3506
+ 453 3507
+ 452 3508
+ 3504 3509
= 3510 1
+ 3492 3498
+ 444 3512
+ 3503 3509
+ 449 3514
= 3515 516
= 3514 1
+ 3491 3498
+ 447 3518
+ 3502 3509
+ 494 3520
= 3521 530
= 3520 1
+ 450 2082
+ 449 3524
+ 2045 3525
+ 453 2101
+ 452 3527
+ 2046 3528
= 3529 1
+ 2045 3524
+ 449 3531
+ 2046 3527
+ 452 3533
= 3534 571
+ 2046 591
+ 453 2265
= 3536 3537
spec 2272 450 2273
spec 3538 2082 3539
refl 3532
law 3541
subst 3535 3531 2084 3540 3542
+ 2046 571
+ 452 2265
= 3544 3545
spec 2272 449 2273
spec 3546 3524 3547
subst 3530 3532 2085 3543 3548
+ 3490 3498
+ 2045 3550
+ 3501 3509
+ 2046 3552
= 3553 2265
= 3552 1
+ 450 2081
+ 449 3556
+ 452 3557
+ 453 2100
+ 452 3559
+ 455 3560
= 3561 1
+ 452 3556
+ 449 3563
+ 455 3559
+ 452 3565
= 3566 571
+ 455 591
+ 453 575
= 3568 3569
spec 630 450 631
spec 3570 2081 3571
refl 3564
law 3573
subst 3567 3563 3524 3572 3574
+ 455 571
+ 452 575
= 3576 3577
spec 630 449 631
spec 3578 3556 3579
subst 3562 3564 3525 3575 3580
+ 3489 3498
+ 452 3582
+ 3500 3509
+ 455 3584
= 3585 575
= 3584 1
+ 450 2080
+ 449 3588
+ 453 3589
+ 453 2099
+ 452 3591
+ 505 3592
= 3593 1
+ 453 3588
+ 449 3595
+ 505 3591
+ 452 3597
= 3598 571
spec 1458 2080 1459
refl 3596
law 3601
subst 3599 3595 3556 3600 3602
+ 505 571
+ 452 595
= 3604 3605
spec 847 449 848
spec 3606 3588 3607
subst 3594 3596 3557 3603 3608
+ 506 3498
+ 453 3610
+ 1492 3509
+ 505 3612
= 3613 595
= 3612 1
+ 506 3497
+ 449 3616
+ 1492 3508
+ 452 3618
= 3619 571
= 3618 1
+ 506 3496
+ 450 3622
+ 1492 3507
+ 453 3624
= 3625 591
= 3624 1
+ 506 3495
+ 2046 3628
+ 1492 3506
+ 2047 3630
= 3631 2269
= 3630 1
+ 506 3494
+ 454 3634
+ 1492 3505
+ 506 3636
= 3637 1489
+ 1492 627
+ 496 1494
= 3639 3640
spec 2829 455 2830
spec 3641 506 3642
refl 3635
law 3644
subst 3638 3634 2078 3643 3645
+ 1492 1489
+ 506 1494
= 3647 3648
spec 2829 454 2830
spec 3649 3494 3650
subst 3633 3635 2079 3646 3651
refl 3629
law 3653
subst 3632 3628 2079 3652 3654
+ 1492 2269
+ 2047 1494
= 3656 3657
spec 2829 2046 2830
spec 3658 3495 3659
subst 3627 3629 2080 3655 3660
refl 3623
law 3662
subst 3626 3622 2080 3661 3663
+ 1492 591
+ 453 1494
= 3665 3666
spec 2829 450 2830
spec 3667 3496 3668
subst 3621 3623 3588 3664 3669
refl 3617
law 3671
subst 3620 3616 3588 3670 3672
+ 1492 571
+ 452 1494
= 3674 3675
spec 2829 449 2830
spec 3676 3497 3677
subst 3615 3617 3589 3673 3678
refl 3611
law 3680
subst 3614 3610 3589 3679 3681
+ 3500 1
+ 505 1494
= 3683 3684
spec 1528 506 1529
spec 3685 3498 3686
subst 3587 3611 3590 3682 3687
subst 3587 3590 3557 3609 3688
refl 3583
law 3690
subst 3586 3582 3557 3689 3691
+ 3501 1
+ 455 3683
= 3693 3694
spec 713 3489 714
spec 3695 3498 3696
subst 3555 3583 3558 3692 3697
subst 3555 3558 3525 3581 3698
refl 3551
law 3700
subst 3554 3550 3525 3699 3701
+ 3502 1
+ 2046 3693
= 3703 3704
spec 3044 3490 3045
spec 3705 3498 3706
subst 3523 3551 3526 3702 3707
subst 3523 3526 2085 3549 3708
refl 3519
law 3710
subst 3522 3518 2085 3709 3711
+ 3503 1
+ 494 3703
= 3713 3714
spec 773 3491 774
spec 3715 3498 3716
subst 3517 3519 2086 3712 3717
refl 3513
law 3719
subst 3516 3512 2086 3718 3720
+ 3504 1
+ 449 3713
= 3722 3723
spec 804 3492 805
spec 3724 3498 3725
subst 3511 3513 2087 3721 3726
+ 3493 87
+ 3504 158
= 3729 3722
= 158 1
+ 64 63
+ 5 3732
* 3733 1275
+ 69 139
+ 17 3735
* 3736 1277
= 3737 1
+ 929 3496
spec 1017 3496 1018
* 5 1275
* 3732 1275
+ 3741 3742
* 17 1277
* 3735 1277
+ 3744 3745
= 3746 1
+ 929 3742
+ 935 3745
= 3749 1015
= 3745 1
+ 2046 454
+ 3752 3494
+ 2047 506
+ 3754 1
+ 2047 1489
= 3755 3756
spec 3009 454 3010
spec 3757 3494 3758
* 64 1275
* 63 1275
+ 3760 3761
* 69 1277
* 139 1277
+ 3763 3764
= 3765 1
+ 3752 3761
+ 3754 3764
= 3768 3755
= 3764 1
+ 1092 1860
* 139 63
+ 1128 3772
= 3773 1
+ 455 1860
+ 496 3772
= 3776 627
spec 1132 69 1133
refl 3775
law 3779
subst 3777 1860 506 3778 3780
+ 1 3772
= 3773 3782
refl 3771
law 3784
subst 3783 1092 455 1134 3785
subst 3774 3775 3494 3781 3786
* 139 75
+ 1128 1131
= 3788 3789
* 168 8
* 168 5
* 168 1
+ 3792 3793
= 3791 3794
all 3795
spec 55 63 138
spec 3796 64 3797
spec 3790 69 3798
subst 3770 3771 3494 3787 3799
refl 3767
law 3801
subst 3769 3761 3494 3800 3802
+ 1 3764
= 3765 3804
* 69 75
+ 2047 874
= 3806 3807
* 63 8
+ 1950 1095
= 3809 3810
all 3811
spec 55 64 138
spec 3812 64 3813
spec 3808 69 3814
refl 3762
law 3816
subst 3805 3760 3752 3815 3817
subst 3766 3767 3753 3803 3818
* 3735 1
+ 874 1131
= 3820 3821
spec 1307 63 1308
spec 3822 1275 3823
subst 3751 3762 3753 3819 3824
subst 3751 3753 3496 3759 3825
refl 3748
law 3827
subst 3750 3742 3496 3826 3828
+ 1 3745
= 3746 3830
* 17 75
+ 452 51
= 3832 3833
* 64 8
+ 1232 899
= 3835 3836
all 3837
spec 55 5 138
spec 3838 64 3839
spec 3834 69 3840
refl 3743
law 3842
subst 3831 3741 929 3841 3843
subst 3747 3748 3739 3829 3844
* 3736 1
+ 51 3820
= 3846 3847
spec 905 3732 906
spec 3848 1275 3849
subst 3738 3743 3739 3845 3850
subst 3738 3739 3498 3740 3851
* 3733 72
* 3736 145
= 3854 3846
refl 3853
law 3856
subst 3855 72 1275 1313 3857
* 1 145
= 158 3859
= 141 1
+ 3732 5
+ 3735 17
= 3863 1
+ 64 3442
+ 69 25
+ 17 75
= 3866 3867
+ 63 8
+ 5 109
= 3869 3870
all 3871
spec 34 64 138
spec 3872 5 3873
spec 3868 63 3874
+ 64 77
+ 69 149
= 3877 75
refl 3876
law 3879
subst 3878 77 3442 3468 3880
+ 3735 1
+ 69 177
= 3882 3883
+ 77 1
= 3885 3869
all 3886
spec 23 64 138
spec 3887 63 3888
spec 3884 5 3889
subst 3864 3876 3865 3881 3890
subst 3864 3865 3733 3875 3891
= 141 3373
spec 1146 64 1147
refl 66
law 3895
subst 3893 65 3732 3894 3896
subst 3861 3862 3733 3892 3897
refl 87
law 3899
subst 3860 66 3733 3898 3900
subst 3731 3853 3734 3858 3901
subst 3731 3734 3498 3852 3902
refl 3728
law 3904
subst 3730 87 3498 3903 3905
+ 1 158
= 2069 3907
= 2068 1
+ 1 3345
* 3910 1087
* 3733 1229
= 3912 1
+ 1164 3491
+ 1166 1
+ 449 530
= 3915 3916
spec 804 447 805
spec 3917 3491 3918
* 1 1087
* 3345 1087
+ 3920 3921
* 5 1229
* 3732 1229
+ 3923 3924
= 3925 1
+ 1164 3921
+ 1166 3924
= 3928 3915
= 3924 1
+ 2045 453
+ 3931 1786
+ 2046 505
+ 455 1492
+ 3933 3934
= 3935 1
+ 453 1786
+ 2045 3937
+ 505 3934
+ 2046 3939
= 3940 2265
spec 1450 506 1451
refl 3938
law 3943
subst 3941 3937 3490 3942 3944
+ 3933 1
+ 2046 595
= 3946 3947
spec 3044 453 3045
spec 3948 1786 3949
subst 3936 3938 3491 3945 3950
* 17 1087
* 69 1087
+ 3952 3953
* 64 1229
* 63 1229
+ 3955 3956
= 3957 1
+ 3931 3953
+ 3933 3956
= 3960 3946
= 3956 1
+ 1090 506
+ 1092 1492
+ 1 1492
= 3964 3965
refl 3963
law 3967
subst 3966 1090 452 1098 3968
* 63 113
+ 1092 1095
= 3970 3971
* 139 8
+ 1233 1131
= 3973 3974
all 3975
spec 55 69 138
spec 3976 17 3977
spec 3972 63 3978
subst 3962 3963 1786 3969 3979
refl 3959
law 3981
subst 3961 3953 1786 3980 3982
+ 1 3956
= 3957 3984
* 64 113
+ 2046 899
= 3986 3987
* 69 8
+ 1280 874
= 3989 3990
all 3991
spec 55 17 138
spec 3992 17 3993
spec 3988 63 3994
refl 3954
law 3996
subst 3985 3952 3931 3995 3997
subst 3958 3959 3932 3983 3998
* 3732 1
+ 899 1095
= 4000 4001
spec 1258 69 1259
spec 4002 1087 4003
subst 3930 3954 3932 3999 4004
subst 3930 3932 3491 3951 4005
refl 3927
law 4007
subst 3929 3921 3491 4006 4008
+ 1 3924
= 3925 4010
* 5 113
+ 449 40
= 4012 4013
spec 55 1 138
spec 54 17 4015
spec 4014 63 4016
refl 3922
law 4018
subst 4011 3920 1164 4017 4019
subst 3926 3927 3914 4009 4020
* 3733 1
+ 40 4000
= 4022 4023
spec 60 3345 877
spec 4024 1087 4025
subst 3913 3922 3914 4021 4026
subst 3913 3914 3493 3919 4027
* 3910 67
* 3733 142
= 4030 4022
refl 4029
law 4032
subst 4031 67 1087 1264 4033
* 1 142
= 2068 4035
= 66 1
+ 3345 1
= 3862 1
+ 17 881
+ 64 8
+ 5 113
= 4041 4042
+ 69 8
+ 5 75
= 4044 4045
all 4046
spec 34 17 138
spec 4047 1 4048
spec 4043 69 4049
= 3876 113
refl 3867
law 4052
subst 4051 75 881 3449 4053
+ 3732 1
+ 64 109
= 4055 4056
+ 107 1
= 4058 4044
all 4059
spec 23 17 138
spec 4060 69 4061
spec 4057 1 4062
subst 4039 3867 4040 4054 4063
subst 4039 4040 3910 4050 4064
= 66 13
spec 1110 17 1111
refl 71
law 4068
subst 4066 70 3345 4067 4069
subst 4037 4038 3910 4065 4070
refl 86
law 4072
subst 4036 71 3910 4071 4073
subst 3909 4029 3911 4034 4074
subst 3909 3911 3493 4028 4075
refl 88
law 4077
subst 3908 86 3493 4076 4078
subst 3488 3728 3499 3906 4079
subst 3488 3499 2087 3727 4080
refl 96
law 4082
subst 3487 88 2087 4081 4083
subst 2076 3089 2095 3485 4084
subst 2076 2095 2067 3088 4085
subst 2075 96 2067 4086 4083
+ 455 2088
+ 454 4088
+ 453 4089
+ 452 4090
+ 495 4091
+ 495 4092
+ 451 4093
+ 448 4094
+ 446 4095
+ 445 4096
+ 2046 2077
+ 2045 4098
+ 450 4099
+ 449 4100
+ 447 4101
+ 444 4102
+ 4097 4103
+ 496 2108
+ 506 4105
+ 505 4106
+ 455 4107
+ 454 4108
+ 454 4109
+ 504 4110
+ 495 4111
+ 451 4112
+ 450 4113
+ 2047 2096
+ 2046 4115
+ 453 4116
+ 452 4117
+ 494 4118
+ 449 4119
+ 4114 4120
= 4121 1
+ 444 2065
+ 445 4123
spec 1687 2065 1692
+ 4096 4103
+ 445 4126
+ 4113 4120
+ 450 4128
= 4129 523
= 4128 1
+ 444 2064
+ 446 4132
spec 1704 2064 1709
+ 4095 4103
+ 446 4135
+ 4112 4120
+ 451 4137
= 4138 528
= 4137 1
+ 447 2062
+ 444 4141
+ 448 4142
+ 494 2139
+ 449 4144
+ 495 4145
= 4146 1
+ 448 4141
+ 444 4148
+ 495 4144
+ 449 4150
= 4151 516
spec 1377 2062 1378
refl 4149
law 4154
subst 4152 4148 2064 4153 4155
spec 1721 4141 1722
subst 4147 4149 4132 4156 4157
+ 4094 4103
+ 448 4159
+ 4111 4120
+ 495 4161
= 4162 551
= 4161 1
+ 450 2059
+ 449 4165
+ 447 4166
+ 444 4167
+ 451 4168
+ 453 2136
+ 452 4170
+ 494 4171
+ 449 4172
+ 504 4173
= 4174 1
+ 451 4167
+ 444 4176
+ 504 4172
+ 449 4178
= 4179 516
= 4178 1
+ 451 4166
+ 447 4182
+ 504 4171
+ 494 4184
= 4185 530
= 4184 1
+ 451 4165
+ 449 4188
+ 504 4170
+ 452 4190
= 4191 571
spec 1410 2059 1411
refl 4189
law 4194
subst 4192 4188 2061 4193 4195
spec 1737 4165 1738
subst 4187 4189 2062 4196 4197
refl 4183
law 4199
subst 4186 4182 2062 4198 4200
spec 1418 4166 1419
subst 4181 4183 4141 4201 4202
refl 4177
law 4204
subst 4180 4176 4141 4203 4205
spec 1745 4167 1746
subst 4175 4177 4142 4206 4207
+ 4093 4103
+ 451 4209
+ 4110 4120
+ 504 4211
= 4212 622
= 4211 1
+ 2045 2057
+ 450 4215
+ 449 4216
+ 447 4217
+ 444 4218
+ 495 4219
+ 2046 2134
+ 453 4221
+ 452 4222
+ 494 4223
+ 449 4224
+ 454 4225
= 4226 1
+ 495 4218
+ 444 4228
+ 454 4224
+ 449 4230
= 4231 516
= 4230 1
+ 495 4217
+ 447 4234
+ 454 4223
+ 494 4236
= 4237 530
= 4236 1
+ 495 4216
+ 449 4240
+ 454 4222
+ 452 4242
= 4243 571
= 4242 1
+ 495 4215
+ 450 4246
+ 454 4221
+ 453 4248
= 4249 591
+ 454 2265
+ 2046 555
= 4251 4252
spec 3326 2045 3327
spec 4253 2057 4254
refl 4247
law 4256
subst 4250 4246 2059 4255 4257
+ 454 591
+ 453 555
= 4259 4260
spec 3326 450 3327
spec 4261 4215 4262
subst 4245 4247 4165 4258 4263
refl 4241
law 4265
subst 4244 4240 4165 4264 4266
+ 454 571
+ 452 555
= 4268 4269
spec 3326 449 3327
spec 4270 4216 4271
subst 4239 4241 4166 4267 4272
refl 4235
law 4274
subst 4238 4234 4166 4273 4275
+ 454 530
+ 494 555
= 4277 4278
spec 3326 447 3327
spec 4279 4217 4280
subst 4233 4235 4167 4276 4281
refl 4229
law 4283
subst 4232 4228 4167 4282 4284
+ 454 516
+ 449 555
= 4286 4287
spec 3326 444 3327
spec 4288 4218 4289
subst 4227 4229 4168 4285 4290
+ 4092 4103
+ 495 4292
+ 4109 4120
+ 454 4294
= 4295 555
= 4294 1
+ 2045 2056
+ 450 4298
+ 449 4299
+ 447 4300
+ 444 4301
+ 495 4302
+ 2046 2133
+ 453 4304
+ 452 4305
+ 494 4306
+ 449 4307
+ 454 4308
= 4309 1
+ 495 4301
+ 444 4311
+ 454 4307
+ 449 4313
= 4314 516
= 4313 1
+ 495 4300
+ 447 4317
+ 454 4306
+ 494 4319
= 4320 530
= 4319 1
+ 495 4299
+ 449 4323
+ 454 4305
+ 452 4325
= 4326 571
= 4325 1
+ 495 4298
+ 450 4329
+ 454 4304
+ 453 4331
= 4332 591
spec 4253 2056 4254
refl 4330
law 4335
subst 4333 4329 4215 4334 4336
spec 4261 4298 4262
subst 4328 4330 4216 4337 4338
refl 4324
law 4340
subst 4327 4323 4216 4339 4341
spec 4270 4299 4271
subst 4322 4324 4217 4342 4343
refl 4318
law 4345
subst 4321 4317 4217 4344 4346
spec 4279 4300 4280
subst 4316 4318 4218 4347 4348
refl 4312
law 4350
subst 4315 4311 4218 4349 4351
spec 4288 4301 4289
subst 4310 4312 4219 4352 4353
+ 4091 4103
+ 495 4355
+ 4108 4120
+ 454 4357
= 4358 555
= 4357 1
+ 2045 2055
+ 450 4361
+ 449 4362
+ 447 4363
+ 444 4364
+ 452 4365
+ 2046 2132
+ 453 4367
+ 452 4368
+ 494 4369
+ 449 4370
+ 455 4371
= 4372 1
+ 452 4364
+ 444 4374
+ 455 4370
+ 449 4376
= 4377 516
= 4376 1
+ 452 4363
+ 447 4380
+ 455 4369
+ 494 4382
= 4383 530
= 4382 1
+ 452 4362
+ 449 4386
+ 455 4368
+ 452 4388
= 4389 571
= 4388 1
+ 452 4361
+ 450 4392
+ 455 4367
+ 453 4394
= 4395 591
+ 455 2265
+ 2046 575
= 4397 4398
spec 630 2045 631
spec 4399 2055 4400
refl 4393
law 4402
subst 4396 4392 4298 4401 4403
spec 3570 4361 3571
subst 4391 4393 4299 4404 4405
refl 4387
law 4407
subst 4390 4386 4299 4406 4408
spec 3578 4362 3579
subst 4385 4387 4300 4409 4410
refl 4381
law 4412
subst 4384 4380 4300 4411 4413
+ 455 530
+ 494 575
= 4415 4416
spec 630 447 631
spec 4417 4363 4418
subst 4379 4381 4301 4414 4419
refl 4375
law 4421
subst 4378 4374 4301 4420 4422
+ 455 516
+ 449 575
= 4424 4425
spec 630 444 631
spec 4426 4364 4427
subst 4373 4375 4302 4423 4428
+ 4090 4103
+ 452 4430
+ 4107 4120
+ 455 4432
= 4433 575
= 4432 1
+ 2045 2054
+ 450 4436
+ 449 4437
+ 447 4438
+ 444 4439
+ 453 4440
+ 2046 2131
+ 453 4442
+ 452 4443
+ 494 4444
+ 449 4445
+ 505 4446
= 4447 1
+ 453 4439
+ 444 4449
+ 505 4445
+ 449 4451
= 4452 516
= 4451 1
+ 453 4438
+ 447 4455
+ 505 4444
+ 494 4457
= 4458 530
= 4457 1
+ 453 4437
+ 449 4461
+ 505 4443
+ 452 4463
= 4464 571
= 4463 1
+ 453 4436
+ 450 4467
+ 505 4442
+ 453 4469
= 4470 591
+ 505 2265
= 4472 3947
spec 847 2045 848
spec 4473 2054 4474
refl 4468
law 4476
subst 4471 4467 4361 4475 4477
spec 1458 4436 1459
subst 4466 4468 4362 4478 4479
refl 4462
law 4481
subst 4465 4461 4362 4480 4482
spec 3606 4437 3607
subst 4460 4462 4363 4483 4484
refl 4456
law 4486
subst 4459 4455 4363 4485 4487
spec 1467 4438 1468
subst 4454 4456 4364 4488 4489
refl 4450
law 4491
subst 4453 4449 4364 4490 4492
+ 505 516
+ 449 595
= 4494 4495
spec 847 444 848
spec 4496 4439 4497
subst 4448 4450 4365 4493 4498
+ 4089 4103
+ 453 4500
+ 4106 4120
+ 505 4502
= 4503 595
= 4502 1
+ 2046 2052
+ 2045 4506
+ 450 4507
+ 449 4508
+ 447 4509
+ 444 4510
+ 454 4511
+ 2047 2129
+ 2046 4513
+ 453 4514
+ 452 4515
+ 494 4516
+ 449 4517
+ 506 4518
= 4519 1
+ 454 4510
+ 444 4521
+ 506 4517
+ 449 4523
= 4524 516
= 4523 1
+ 454 4509
+ 447 4527
+ 506 4516
+ 494 4529
= 4530 530
= 4529 1
+ 454 4508
+ 449 4533
+ 506 4515
+ 452 4535
= 4536 571
= 4535 1
+ 454 4507
+ 450 4539
+ 506 4514
+ 453 4541
= 4542 591
= 4541 1
+ 454 4506
+ 2045 4545
+ 506 4513
+ 2046 4547
= 4548 2265
+ 506 2269
= 4550 3756
spec 1497 2046 1498
spec 4551 2052 4552
refl 4546
law 4554
subst 4549 4545 2054 4553 4555
+ 506 2265
+ 2046 1489
= 4557 4558
spec 1497 2045 1498
spec 4559 4506 4560
subst 4544 4546 4436 4556 4561
refl 4540
law 4563
subst 4543 4539 4436 4562 4564
spec 1506 4507 1507
subst 4538 4540 4437 4565 4566
refl 4534
law 4568
subst 4537 4533 4437 4567 4569
+ 506 571
= 4571 1821
spec 1497 449 1498
spec 4572 4508 4573
subst 4532 4534 4438 4570 4574
refl 4528
law 4576
subst 4531 4527 4438 4575 4577
spec 1515 4509 1516
subst 4526 4528 4439 4578 4579
refl 4522
law 4581
subst 4525 4521 4439 4580 4582
spec 1813 4510 1814
subst 4520 4522 4440 4583 4584
+ 4088 4103
+ 454 4586
+ 4105 4120
+ 506 4588
= 4589 1489
= 4588 1
+ 2046 2051
+ 2045 4592
+ 450 4593
+ 449 4594
+ 447 4595
+ 444 4596
+ 455 4597
+ 2047 2128
+ 2046 4599
+ 453 4600
+ 452 4601
+ 494 4602
+ 449 4603
+ 496 4604
= 4605 1
+ 455 4596
+ 444 4607
+ 496 4603
+ 449 4609
= 4610 516
= 4609 1
+ 455 4595
+ 447 4613
+ 496 4602
+ 494 4615
= 4616 530
= 4615 1
+ 455 4594
+ 449 4619
+ 496 4601
+ 452 4621
= 4622 571
= 4621 1
+ 455 4593
+ 450 4625
+ 496 4600
+ 453 4627
= 4628 591
= 4627 1
+ 455 4592
+ 2045 4631
+ 496 4599
+ 2046 4633
= 4634 2265
+ 496 2269
+ 2047 627
= 4636 4637
spec 681 2046 682
spec 4638 2051 4639
refl 4632
law 4641
subst 4635 4631 4506 4640 4642
+ 496 2265
+ 2046 627
= 4644 4645
spec 681 2045 682
spec 4646 4592 4647
subst 4630 4632 4507 4643 4648
refl 4626
law 4650
subst 4629 4625 4507 4649 4651
spec 1622 4593 1623
subst 4624 4626 4508 4652 4653
refl 4620
law 4655
subst 4623 4619 4508 4654 4656
+ 496 571
+ 452 627
= 4658 4659
spec 681 449 682
spec 4660 4594 4661
subst 4618 4620 4509 4657 4662
refl 4614
law 4664
subst 4617 4613 4509 4663 4665
+ 496 530
= 4667 1630
spec 681 447 682
spec 4668 4595 4669
subst 4612 4614 4510 4666 4670
refl 4608
law 4672
subst 4611 4607 4510 4671 4673
+ 496 516
+ 449 627
= 4675 4676
spec 681 444 682
spec 4677 4596 4678
subst 4606 4608 4511 4674 4679
+ 2088 4103
+ 455 4681
+ 2108 4120
+ 496 4683
= 4684 627
= 4683 1
+ 2046 2050
+ 2045 4687
+ 450 4688
+ 449 4689
+ 447 4690
+ 444 4691
+ 2047 4692
+ 2047 2127
+ 2046 4694
+ 453 4695
+ 452 4696
+ 494 4697
+ 449 4698
+ 2048 4699
= 4700 1
+ 2047 4691
+ 444 4702
+ 2048 4698
+ 449 4704
= 4705 516
= 4704 1
+ 2047 4690
+ 447 4708
+ 2048 4697
+ 494 4710
= 4711 530
= 4710 1
+ 2047 4689
+ 449 4714
+ 2048 4696
+ 452 4716
= 4717 571
= 4716 1
+ 2047 4688
+ 450 4720
+ 2048 4695
+ 453 4722
= 4723 591
= 4722 1
+ 2047 4687
+ 2045 4726
+ 2048 4694
+ 2046 4728
= 4729 2265
+ 2048 2269
+ 2047 2536
= 4731 4732
spec 3181 2046 3182
spec 4733 2050 4734
refl 4727
law 4736
subst 4730 4726 4592 4735 4737
+ 2048 2265
+ 2046 2536
= 4739 4740
spec 3181 2045 3182
spec 4741 4687 4742
subst 4725 4727 4593 4738 4743
refl 4721
law 4745
subst 4724 4720 4593 4744 4746
+ 2048 591
+ 453 2536
= 4748 4749
spec 3181 450 3182
spec 4750 4688 4751
subst 4719 4721 4594 4747 4752
refl 4715
law 4754
subst 4718 4714 4594 4753 4755
+ 2048 571
+ 452 2536
= 4757 4758
spec 3181 449 3182
spec 4759 4689 4760
subst 4713 4715 4595 4756 4761
refl 4709
law 4763
subst 4712 4708 4595 4762 4764
+ 2048 530
+ 494 2536
= 4766 4767
spec 3181 447 3182
spec 4768 4690 4769
subst 4707 4709 4596 4765 4770
refl 4703
law 4772
subst 4706 4702 4596 4771 4773
+ 2048 516
+ 449 2536
= 4775 4776
spec 3181 444 3182
spec 4777 4691 4778
subst 4701 4703 4597 4774 4779
+ 2048 4103
+ 2047 4781
+ 2107 4120
+ 2048 4783
= 4784 2536
= 4783 1
+ 2048 4102
+ 444 4787
+ 2107 4119
+ 449 4789
= 4790 516
= 4789 1
+ 2048 4101
+ 447 4793
+ 2107 4118
+ 494 4795
= 4796 530
= 4795 1
+ 2048 4100
+ 449 4799
+ 2107 4117
+ 452 4801
= 4802 571
= 4801 1
+ 2048 4099
+ 450 4805
+ 2107 4116
+ 453 4807
= 4808 591
= 4807 1
+ 2048 4098
+ 2045 4811
+ 2107 4115
+ 2046 4813
= 4814 2265
= 4813 1
+ 2048 2077
+ 2046 4817
+ 2107 2096
+ 2047 4819
= 4820 2269
= 4819 1
+ 2048 506
+ 506 4823
+ 2107 1492
+ 1492 4825
= 4826 1494
spec 3232 506 3233
refl 4824
law 4829
subst 4827 4823 2049 4828 4830
+ 2107 1494
+ 1492 3178
= 4832 4833
spec 3246 506 3247
spec 4834 506 4835
subst 4822 4824 2050 4831 4836
refl 4818
law 4838
subst 4821 4817 2050 4837 4839
+ 2107 2269
+ 2047 3178
= 4841 4842
spec 3246 2046 3247
spec 4843 2077 4844
subst 4816 4818 4687 4840 4845
refl 4812
law 4847
subst 4815 4811 4687 4846 4848
+ 2107 2265
+ 2046 3178
= 4850 4851
spec 3246 2045 3247
spec 4852 4098 4853
subst 4810 4812 4688 4849 4854
refl 4806
law 4856
subst 4809 4805 4688 4855 4857
+ 2107 591
+ 453 3178
= 4859 4860
spec 3246 450 3247
spec 4861 4099 4862
subst 4804 4806 4689 4858 4863
refl 4800
law 4865
subst 4803 4799 4689 4864 4866
+ 2107 571
+ 452 3178
= 4868 4869
spec 3246 449 3247
spec 4870 4100 4871
subst 4798 4800 4690 4867 4872
refl 4794
law 4874
subst 4797 4793 4690 4873 4875
+ 2107 530
+ 494 3178
= 4877 4878
spec 3246 447 3247
spec 4879 4101 4880
subst 4792 4794 4691 4876 4881
refl 4788
law 4883
subst 4791 4787 4691 4882 4884
+ 2107 516
+ 449 3178
= 4886 4887
spec 3246 444 3247
spec 4888 4102 4889
subst 4786 4788 4692 4885 4890
refl 4782
law 4892
subst 4785 4781 4692 4891 4893
spec 3274 4103 3280
subst 4686 4782 4693 4894 4895
subst 4686 4693 4597 4780 4896
refl 4682
law 4898
subst 4685 4681 4597 4897 4899
+ 4105 1
+ 496 3272
= 4901 4902
spec 2979 2088 2980
spec 4903 4103 4904
subst 4591 4682 4598 4900 4905
subst 4591 4598 4511 4680 4906
refl 4587
law 4908
subst 4590 4586 4511 4907 4909
+ 4106 1
+ 506 4901
= 4911 4912
spec 2994 4088 2995
spec 4913 4103 4914
subst 4505 4587 4512 4910 4915
subst 4505 4512 4440 4585 4916
refl 4501
law 4918
subst 4504 4500 4440 4917 4919
+ 4107 1
+ 505 4911
= 4921 4922
spec 1528 4089 1529
spec 4923 4103 4924
subst 4435 4501 4441 4920 4925
subst 4435 4441 4365 4499 4926
refl 4431
law 4928
subst 4434 4430 4365 4927 4929
+ 4108 1
+ 455 4921
= 4931 4932
spec 713 4090 714
spec 4933 4103 4934
subst 4360 4431 4366 4930 4935
subst 4360 4366 4302 4429 4936
refl 4356
law 4938
subst 4359 4355 4302 4937 4939
+ 4109 1
+ 454 4931
= 4941 4942
+ 506 5
+ 4944 1
= 4945 3323
all 4946
spec 23 495 138
spec 4947 4091 4948
spec 4943 4103 4949
subst 4297 4356 4303 4940 4950
subst 4297 4303 4219 4354 4951
refl 4293
law 4953
subst 4296 4292 4219 4952 4954
+ 4110 1
+ 454 4941
= 4956 4957
spec 4947 4092 4948
spec 4958 4103 4959
subst 4214 4293 4220 4955 4960
subst 4214 4220 4168 4291 4961
refl 4210
law 4963
subst 4213 4209 4168 4962 4964
+ 4111 1
+ 504 4956
= 4966 4967
spec 860 4093 861
spec 4968 4103 4969
subst 4164 4210 4169 4965 4970
subst 4164 4169 4142 4208 4971
refl 4160
law 4973
subst 4163 4159 4142 4972 4974
+ 4112 1
+ 495 4966
= 4976 4977
spec 758 4094 759
spec 4978 4103 4979
subst 4140 4160 4143 4975 4980
subst 4140 4143 4132 4158 4981
refl 4136
law 4983
subst 4139 4135 4132 4982 4984
+ 4113 1
+ 451 4976
= 4986 4987
spec 1574 4095 1575
spec 4988 4103 4989
subst 4131 4136 4133 4985 4990
subst 4131 4133 4123 4134 4991
refl 4127
law 4993
subst 4130 4126 4123 4992 4994
+ 4114 1
+ 450 4986
= 4996 4997
spec 789 4096 790
spec 4998 4103 4999
subst 4122 4127 4124 4995 5000
subst 4122 4124 2067 4125 5001
+ 4097 84
+ 4114 2042
= 5004 4996
= 2042 1
+ 450 2077
+ 447 5007
+ 2045 2046
+ 449 5009
+ 444 5010
+ 5008 5011
+ 453 2096
+ 494 5013
+ 2046 2047
+ 452 5015
+ 449 5016
+ 5014 5017
= 5018 1
+ 444 4101
+ 447 5020
+ 494 516
= 5022 3916
spec 538 444 539
spec 5023 4101 5024
+ 5007 5011
+ 447 5026
+ 5013 5017
+ 494 5028
= 5029 530
= 5028 1
+ 449 4099
+ 444 5032
+ 450 5033
+ 452 4116
+ 449 5035
+ 453 5036
= 5037 1
+ 450 5032
+ 444 5039
+ 453 5035
+ 449 5041
= 5042 516
+ 453 571
= 5044 1016
spec 598 449 599
spec 5045 4099 5046
refl 5040
law 5048
subst 5043 5039 4101 5047 5049
spec 1215 5032 1216
subst 5038 5040 5020 5050 5051
+ 2077 5011
+ 450 5053
+ 2096 5017
+ 453 5055
= 5056 591
= 5055 1
+ 2046 506
+ 2045 5059
+ 449 5060
+ 444 5061
+ 506 5062
+ 2047 1492
+ 2046 5064
+ 452 5065
+ 449 5066
+ 1492 5067
= 5068 1
+ 506 5061
+ 444 5070
+ 1492 5066
+ 449 5072
= 5073 516
= 5072 1
+ 506 5060
+ 449 5076
+ 1492 5065
+ 452 5078
= 5079 571
= 5078 1
+ 506 5059
+ 2045 5082
+ 1492 5064
+ 2046 5084
= 5085 2265
spec 3658 506 3659
refl 5083
law 5088
subst 5086 5082 4098 5087 5089
+ 1492 2265
+ 2046 1494
= 5091 5092
spec 2829 2045 2830
spec 5093 5059 5094
subst 5081 5083 4099 5090 5095
refl 5077
law 5097
subst 5080 5076 4099 5096 5098
spec 3676 5060 3677
subst 5075 5077 5032 5099 5100
refl 5071
law 5102
subst 5074 5070 5032 5101 5103
+ 1492 516
+ 449 1494
= 5105 5106
spec 2829 444 2830
spec 5107 5061 5108
subst 5069 5071 5033 5104 5109
+ 506 5011
+ 506 5111
+ 1492 5017
+ 1492 5113
= 5114 1494
= 5113 1
+ 506 5010
+ 444 5117
+ 1492 5016
+ 449 5119
= 5120 516
= 5119 1
+ 506 5009
+ 449 5123
+ 1492 5015
+ 452 5125
= 5126 571
= 5125 1
+ 506 2046
+ 2045 5129
+ 1492 2047
+ 2046 5131
= 5132 2265
= 1494 3965
spec 15 506 138
spec 5134 2046 5135
refl 5130
law 5137
subst 5133 5129 5059 5136 5138
spec 5093 2046 5094
subst 5128 5130 5060 5139 5140
refl 5124
law 5142
subst 5127 5123 5060 5141 5143
spec 3676 5009 3677
subst 5122 5124 5061 5144 5145
refl 5118
law 5147
subst 5121 5117 5061 5146 5148
spec 5107 5010 5108
subst 5116 5118 5062 5149 5150
refl 5112
law 5152
subst 5115 5111 5062 5151 5153
spec 2960 5011 2966
subst 5058 5112 5063 5154 5155
subst 5058 5063 5033 5110 5156
refl 5054
law 5158
subst 5057 5053 5033 5157 5159
+ 5013 1
+ 453 2958
= 5161 5162
spec 728 2077 729
spec 5163 5011 5164
subst 5031 5054 5034 5160 5165
subst 5031 5034 5020 5052 5166
refl 5027
law 5168
subst 5030 5026 5020 5167 5169
+ 5014 1
+ 494 5161
= 5171 5172
spec 773 5007 774
spec 5173 5011 5174
subst 5019 5027 5021 5170 5175
subst 5019 5021 4103 5025 5176
+ 5008 83
+ 5014 2041
= 5179 5171
= 2041 1
+ 449 2046
+ 444 2045
+ 5182 5183
+ 452 2047
+ 5185 5182
= 5186 1
+ 444 5009
+ 449 5188
spec 1191 5009 1192
+ 2046 5183
+ 449 5191
+ 2047 5182
+ 452 5193
= 5194 571
= 5193 1
+ 2046 2045
+ 444 5197
+ 2047 2046
+ 449 5199
= 5200 516
+ 1 2047
= 2269 5202
spec 15 2046 138
spec 5203 2045 5204
refl 5198
law 5206
subst 5201 5197 5009 5205 5207
+ 2047 516
+ 449 2269
= 5209 5210
spec 2539 444 2540
spec 5211 2045 5212
subst 5196 5198 5188 5208 5213
refl 5192
law 5215
subst 5195 5191 5188 5214 5216
+ 5185 1
+ 452 2269
= 5218 5219
spec 743 2046 744
spec 5220 5183 5221
subst 5187 5192 5189 5217 5222
subst 5187 5189 5011 5190 5223
+ 5182 82
+ 5185 81
= 5226 5218
= 81 1
* 3373 17
spec 3377 17 3378
= 81 445
refl 82
law 5232
subst 5231 25 3373 3381 5233
subst 5228 5229 5183 5230 5234
refl 5225
law 5236
subst 5227 82 5183 5235 5237
+ 1 81
= 2041 5239
= 152 1
* 3343 64
spec 3357 64 3358
= 152 446
refl 81
law 5245
subst 5244 80 3343 3362 5246
subst 5241 5242 5182 5243 5247
refl 83
law 5249
subst 5240 81 5182 5248 5250
subst 5181 5225 5184 5238 5251
subst 5181 5184 5011 5224 5252
refl 5178
law 5254
subst 5180 83 5011 5253 5255
+ 1 2041
= 2042 5257
= 2040 1
+ 447 506
+ 450 506
+ 5260 5261
+ 494 1492
+ 453 1492
+ 5263 5264
= 5265 1
+ 506 5261
+ 447 5267
+ 1492 5264
+ 494 5269
= 5270 530
spec 3667 506 3668
refl 5268
law 5273
subst 5271 5267 5007 5272 5274
+ 5263 1
+ 494 1494
= 5276 5277
spec 773 506 774
spec 5278 5261 5279
subst 5266 5268 5008 5275 5280
+ 5260 78
+ 5263 150
= 5283 5276
= 150 1
* 3442 69
* 3461 63
= 5287 1
+ 450 1860
+ 453 3772
= 5290 591
refl 5289
law 5292
subst 5291 1860 506 3778 5293
spec 3464 69 3465
subst 5288 5289 5261 5294 5295
= 150 447
refl 78
law 5298
subst 5297 77 3442 3468 5299
subst 5285 5286 5261 5296 5300
refl 5282
law 5302
subst 5284 78 5261 5301 5303
+ 1 150
= 2040 5305
= 2039 1
* 881 63
spec 3445 63 3446
= 2039 909
refl 76
law 5311
subst 5310 75 881 3449 5312
subst 5307 5308 5260 5309 5313
refl 79
law 5315
subst 5306 76 5260 5314 5316
subst 5259 5282 5262 5304 5317
subst 5259 5262 5008 5281 5318
refl 84
law 5320
subst 5258 79 5008 5319 5321
subst 5006 5178 5012 5256 5322
subst 5006 5012 4103 5177 5323
refl 5003
law 5325
subst 5005 84 4103 5324 5326
+ 1 2042
= 2043 5328
= 2038 1
+ 455 2048
+ 453 5331
+ 495 5332
+ 451 5333
+ 448 5334
+ 454 2047
+ 452 5336
+ 495 5337
+ 446 5338
+ 445 5339
+ 5335 5340
+ 496 2107
+ 505 5342
+ 454 5343
+ 504 5344
+ 495 5345
+ 455 2049
+ 454 5347
+ 451 5348
+ 450 5349
+ 5346 5350
= 5351 1
+ 446 4094
+ 445 5353
+ 448 5354
+ 451 4111
+ 450 5356
+ 495 5357
= 5358 1
+ 448 5353
+ 445 5360
+ 495 5356
+ 450 5362
= 5363 523
spec 553 4094 560
refl 5361
law 5366
subst 5364 5360 4096 5365 5367
spec 1908 5353 1909
subst 5359 5361 4097 5368 5369
+ 5334 5340
+ 448 5371
+ 5345 5350
+ 495 5373
= 5374 551
= 5373 1
+ 446 4093
+ 445 5377
+ 451 5378
+ 451 4110
+ 450 5380
+ 504 5381
= 5382 1
+ 451 5377
+ 445 5384
+ 504 5380
+ 450 5386
= 5387 523
spec 824 4093 832
refl 5385
law 5390
subst 5388 5384 5353 5389 5391
spec 1932 5377 1933
subst 5383 5385 5354 5392 5393
+ 5333 5340
+ 451 5395
+ 5344 5350
+ 504 5397
= 5398 622
= 5397 1
+ 446 4092
+ 445 5401
+ 495 5402
+ 451 4109
+ 450 5404
+ 454 5405
= 5406 1
+ 495 5401
+ 445 5408
+ 454 5404
+ 450 5410
= 5411 523
+ 454 528
+ 451 555
= 5413 5414
spec 3326 446 3327
spec 5415 4092 5416
refl 5409
law 5418
subst 5412 5408 5377 5417 5419
+ 454 523
= 5421 3334
spec 3326 445 3327
spec 5422 5401 5423
subst 5407 5409 5378 5420 5424
+ 5332 5340
+ 495 5426
+ 5343 5350
+ 454 5428
= 5429 555
= 5428 1
+ 452 4089
+ 495 5432
+ 446 5433
+ 445 5434
+ 453 5435
+ 455 4106
+ 454 5437
+ 451 5438
+ 450 5439
+ 505 5440
= 5441 1
+ 453 5434
+ 445 5443
+ 505 5439
+ 450 5445
= 5446 523
= 5445 1
+ 453 5433
+ 446 5449
+ 505 5438
+ 451 5451
= 5452 528
= 5451 1
+ 453 5432
+ 495 5455
+ 505 5437
+ 454 5457
= 5458 555
spec 1450 4089 1451
refl 5456
law 5461
subst 5459 5455 4091 5460 5462
spec 2443 5432 2444
subst 5454 5456 4092 5463 5464
refl 5450
law 5466
subst 5453 5449 4092 5465 5467
spec 841 5433 849
subst 5448 5450 5401 5468 5469
refl 5444
law 5471
subst 5447 5443 5401 5470 5472
spec 2478 5434 2479
subst 5442 5444 5402 5473 5474
+ 5331 5340
+ 453 5476
+ 5342 5350
+ 505 5478
= 5479 595
= 5478 1
+ 454 2088
+ 452 5482
+ 495 5483
+ 446 5484
+ 445 5485
+ 455 5486
+ 506 2108
+ 455 5488
+ 454 5489
+ 451 5490
+ 450 5491
+ 496 5492
= 5493 1
+ 455 5485
+ 445 5495
+ 496 5491
+ 450 5497
= 5498 523
= 5497 1
+ 455 5484
+ 446 5501
+ 496 5490
+ 451 5503
= 5504 528
= 5503 1
+ 455 5483
+ 495 5507
+ 496 5489
+ 454 5509
= 5510 555
= 5509 1
+ 455 5482
+ 452 5513
+ 496 5488
+ 455 5515
= 5516 575
+ 496 1489
+ 506 627
= 5518 5519
spec 681 454 682
spec 5520 2088 5521
refl 5514
law 5523
subst 5517 5513 4089 5522 5524
+ 496 575
= 5526 708
spec 681 452 682
spec 5527 5482 5528
subst 5512 5514 5432 5525 5529
refl 5508
law 5531
subst 5511 5507 5432 5530 5532
spec 2732 5483 2733
subst 5506 5508 5433 5533 5534
refl 5502
law 5536
subst 5505 5501 5433 5535 5537
spec 700 5484 701
subst 5500 5502 5434 5538 5539
refl 5496
law 5541
subst 5499 5495 5434 5540 5542
spec 2759 5485 2760
subst 5494 5496 5435 5543 5544
+ 2048 5340
+ 455 5546
+ 2107 5350
+ 496 5548
= 5549 627
= 5548 1
+ 2048 5339
+ 445 5552
+ 2107 5349
+ 450 5554
= 5555 523
= 5554 1
+ 2048 5338
+ 446 5558
+ 2107 5348
+ 451 5560
= 5561 528
= 5560 1
+ 2048 5337
+ 495 5564
+ 2107 5347
+ 454 5566
= 5567 555
= 5566 1
+ 2048 5336
+ 452 5570
+ 2107 2049
+ 455 5572
= 5573 575
= 5572 1
+ 454 3412
+ 506 3414
= 5577 1489
refl 5576
law 5579
subst 5578 3412 2088 3417 5580
+ 2107 1489
+ 506 3178
= 5582 5583
spec 3246 454 3247
spec 5584 2047 5585
subst 5575 5576 5482 5581 5586
refl 5571
law 5588
subst 5574 5570 5482 5587 5589
+ 2107 575
+ 455 3178
= 5591 5592
spec 3246 452 3247
spec 5593 5336 5594
subst 5569 5571 5483 5590 5595
refl 5565
law 5597
subst 5568 5564 5483 5596 5598
spec 3240 5337 3248
subst 5563 5565 5484 5599 5600
refl 5559
law 5602
subst 5562 5558 5484 5601 5603
spec 3423 5338 3424
subst 5557 5559 5485 5604 5605
refl 5553
law 5607
subst 5556 5552 5485 5606 5608
spec 3265 5339 3266
subst 5551 5553 5486 5609 5610
refl 5547
law 5612
subst 5550 5546 5486 5611 5613
+ 5342 1
+ 496 3178
= 5615 5616
spec 2979 2048 2980
spec 5617 5340 5618
subst 5481 5547 5487 5614 5619
subst 5481 5487 5435 5545 5620
refl 5477
law 5622
subst 5480 5476 5435 5621 5623
+ 5343 1
+ 505 5615
= 5625 5626
spec 1528 5331 1529
spec 5627 5340 5628
subst 5431 5477 5436 5624 5629
subst 5431 5436 5402 5475 5630
refl 5427
law 5632
subst 5430 5426 5402 5631 5633
+ 5344 1
+ 454 5625
= 5635 5636
spec 4947 5332 4948
spec 5637 5340 5638
subst 5400 5427 5403 5634 5639
subst 5400 5403 5378 5425 5640
refl 5396
law 5642
subst 5399 5395 5378 5641 5643
+ 5345 1
+ 504 5635
= 5645 5646
spec 860 5333 861
spec 5647 5340 5648
subst 5376 5396 5379 5644 5649
subst 5376 5379 5354 5394 5650
refl 5372
law 5652
subst 5375 5371 5354 5651 5653
+ 5346 1
+ 495 5645
= 5655 5656
spec 758 5334 759
spec 5657 5340 5658
subst 5352 5372 5355 5654 5659
subst 5352 5355 4097 5370 5660
+ 5335 73
+ 5346 2037
= 5663 5655
= 2037 1
* 3910 1275
* 3733 1277
= 5667 1
+ 1885 5338
+ 1887 1
= 5670 3109
spec 789 446 790
spec 5671 5338 5672
* 1 1275
* 3345 1275
+ 5674 5675
* 5 1277
* 3732 1277
+ 5677 5678
= 5679 1
+ 1885 5675
+ 1887 5678
= 5682 5670
= 5678 1
+ 495 452
+ 5685 5336
+ 456 1
= 5687 2354
spec 4947 452 4948
spec 5688 5336 5689
* 17 1275
* 69 1275
+ 5691 5692
* 64 1277
* 63 1277
+ 5694 5695
= 5696 1
+ 5685 5692
+ 456 5695
= 5699 5687
= 5695 1
+ 1858 2047
+ 1860 2048
+ 1 2048
= 5703 5704
refl 5702
law 5706
subst 5705 1858 454 1863 5707
* 63 75
+ 1860 1095
= 5709 5710
spec 3976 64 3977
spec 5711 69 5712
subst 5701 5702 5336 5708 5713
refl 5698
law 5715
subst 5700 5692 5336 5714 5716
+ 1 5695
= 5696 5718
* 64 75
+ 454 899
= 5720 5721
spec 3992 64 3993
spec 5722 69 5723
refl 5693
law 5725
subst 5719 5691 5685 5724 5726
subst 5697 5698 5686 5717 5727
spec 4002 1275 4003
subst 5684 5693 5686 5728 5729
subst 5684 5686 5338 5690 5730
refl 5681
law 5732
subst 5683 5675 5338 5731 5733
+ 1 5678
= 5679 5735
* 5 75
+ 450 40
= 5737 5738
spec 54 64 4015
spec 5739 69 5740
refl 5676
law 5742
subst 5736 5674 1885 5741 5743
subst 5680 5681 5669 5734 5744
spec 4024 1275 4025
subst 5668 5676 5669 5745 5746
subst 5668 5669 5340 5673 5747
* 3910 72
* 3733 145
= 5750 4022
refl 5749
law 5752
subst 5751 72 1275 1313 5753
= 2037 3859
refl 73
law 5756
subst 5755 71 3910 4071 5757
subst 5665 5749 5666 5754 5758
subst 5665 5666 5340 5748 5759
refl 5662
law 5761
subst 5664 73 5340 5760 5762
+ 1 2037
= 2038 5764
= 143 1
* 3733 1087
* 3736 1229
= 5768 1
+ 1670 5333
spec 1754 5333 1755
* 5 1087
* 3732 1087
+ 5772 5773
* 17 1229
* 3735 1229
+ 5775 5776
= 5777 1
+ 1670 5773
+ 1676 5776
= 5780 1752
= 5776 1
+ 453 2048
+ 1049 5783
+ 454 496
+ 505 2107
+ 5785 5786
= 5787 1
+ 455 5783
+ 495 5789
+ 496 5786
+ 454 5791
= 5792 555
spec 675 2048 683
refl 5790
law 5795
subst 5793 5789 5332 5794 5796
+ 5785 1
= 5798 2731
spec 4947 455 4948
spec 5799 5783 5800
subst 5788 5790 5333 5797 5801
* 64 1087
* 63 1087
+ 5803 5804
* 69 1229
* 139 1229
+ 5806 5807
= 5808 1
+ 1049 5804
+ 5785 5807
= 5811 5798
= 5807 1
+ 1282 2048
+ 1835 2107
= 5815 3231
refl 5814
law 5817
subst 5816 1282 453 1838 5818
* 139 113
+ 1835 1131
= 5820 5821
spec 3796 17 3797
spec 5822 63 5823
subst 5813 5814 5783 5819 5824
refl 5810
law 5826
subst 5812 5804 5783 5825 5827
+ 1 5807
= 5808 5829
= 5806 1
+ 1984 455
+ 1858 496
= 5833 666
refl 5832
law 5835
subst 5834 1984 495 3351 5836
* 69 113
+ 1858 874
= 5838 5839
spec 3812 17 3813
spec 5840 63 5841
subst 5831 5832 1049 5837 5842
refl 5805
law 5844
subst 5830 5803 1049 5843 5845
subst 5809 5810 5784 5828 5846
spec 3822 1087 3823
subst 5782 5805 5784 5847 5848
subst 5782 5784 5333 5802 5849
refl 5779
law 5851
subst 5781 5773 5333 5850 5852
+ 1 5776
= 5777 5854
* 17 113
+ 495 51
= 5856 5857
spec 3838 17 3839
spec 5858 63 5859
refl 5774
law 5861
subst 5855 5772 1670 5860 5862
subst 5778 5779 5770 5853 5863
spec 3848 1087 3849
subst 5769 5774 5770 5864 5865
subst 5769 5770 5335 5771 5866
* 3733 67
* 3736 142
= 5869 3846
refl 5868
law 5871
subst 5870 67 1087 1264 5872
= 143 4035
refl 68
law 5875
subst 5874 66 3733 3898 5876
subst 5766 5868 5767 5873 5877
subst 5766 5767 5335 5867 5878
refl 74
law 5880
subst 5765 68 5335 5879 5881
subst 5330 5662 5341 5763 5882
subst 5330 5341 4097 5661 5883
refl 85
law 5885
subst 5329 74 4097 5884 5886
subst 2044 5003 4104 5327 5887
subst 2044 4104 2067 5002 5888
subst 2044 2067 96 4087 5889
gen 5890
gen 5891
gen 5892
gen 5893
gen 5894
gen 5895
mp 103 2036 5896
intro 5897
* 301 5
= 5899 1
* 1 18
* 5 301
= 5902 1
+ 444 45
+ 449 448
= 5905 1
+ 51 45
+ 1232 448
+ 1232 1
= 5908 5909
spec 47 1 138
spec 46 5 5911
refl 5907
law 5913
subst 5910 45 40 5912 5914
+ 1 448
= 5905 5916
spec 46 17 5911
refl 5904
law 5919
subst 5917 444 51 5918 5920
subst 5906 5907 58 5915 5921
spec 4014 5 4016
subst 5903 5904 58 5922 5923
* 301 1
* 1 301
= 5925 5926
spec 47 18 138
spec 5927 1 5928
subst 5900 5901 58 5924 5929
gen 5930
gen 5931
gen 5932
mp 62 5898 5933
intro 5934
s 1
+ 5 5936
* 17 5937
* 17 5936
+ 50 5939
= 5938 5940
imp 53 5941
all 5942
* 5 480
* 5 0
+ 40 5945
= 5944 5946
ind 53
+ 5 0
* 17 5949
= 5950 1
= 50 1
+ 40 0
+ 50 0
+ 50 1
= 5954 5955
* 17 0
= 1 5957
mul0 5
law 5959
refl 5945
law 5961
subst 5958 5945 0 5960 5962
refl 5953
law 5964
subst 5956 0 5945 5963 5965
= 1 5954
add0 40
law 5968
subst 5967 5953 40 5969 5965
subst 5952 5953 5946 5966 5970
= 5950 51
add0 1
law 5973
refl 5944
law 5975
subst 5972 480 1 5974 5976
subst 5951 40 5946 5971 5977
mp 5947 5948 5978
+ 17 6
* 64 5980
= 5981 1
* 17 9
s 18
* 64 5984
= 5985 1
+ 49 17
* 64 18
+ 5988 64
= 5989 1
+ 52 17
+ 1984 1232
+ 5992 64
= 5993 1
+ 51 17
+ 50 5995
+ 1232 64
+ 1984 5997
+ 1984 1
= 5998 5999
* 64 6
= 1 6001
mulS 17 1
law 6003
refl 5939
law 6005
subst 6002 5939 5995 6004 6006
refl 5996
law 6008
subst 6000 5995 5939 6007 6009
+ 5992 1
+ 1984 5909
= 6011 6012
+ 1858 5
+ 6014 1
+ 1858 8
= 6015 6016
all 6017
spec 23 50 138
spec 6018 51 6019
spec 6013 17 6020
subst 5994 5996 5940 6010 6021
= 5989 870
refl 5987
law 6024
subst 6023 49 52 138 6025
subst 5990 5991 5940 6022 6026
mulS 17 8
law 6028
subst 5986 5987 5940 6027 6029
= 5981 899
addS 5 1
law 6032
refl 5938
law 6034
subst 6031 5937 9 6033 6035
subst 5982 5983 5940 6030 6036
intro 6037
gen 6038
mp 5943 5979 6039
gen 6040
gen 6041
mp 56 5935 6042
intro 6043
* 5 5936
* 5936 5
= 6045 6046
imp 46 6047
all 6048
* 1 0
= 6050 36
ind 46
= 5945 1
* 0 5
= 1 6054
spec 37 1 138
refl 36
law 6057
subst 6055 36 0 6056 6058
mul0 1
law 6060
subst 6053 0 36 6059 6061
mp 6051 6052 6062
* 17 6
= 6064 1
+ 40 5
+ 50 17
= 6067 1
+ 45 5
* 6 17
= 1 6070
spec 43 1 138
spec 42 5 6072
refl 6046
law 6074
subst 6071 6046 6069 6073 6075
= 6067 3373
refl 6066
law 6078
subst 6077 40 45 138 6079
subst 6068 6069 6046 6076 6080
mulS 5 1
law 6082
subst 6065 6066 6046 6081 6083
intro 6084
gen 6085
mp 6049 6063 6086
gen 6087
mp 48 6044 6088
intro 6089
* 6 5936
+ 6045 5936
= 6091 6092
imp 42 6093
all 6094
* 5936 0
+ 6050 0
= 6096 6097
ind 42
* 6 0
= 6100 1
= 0 1
+ 5945 0
= 1 6103
add0 6050
law 6105
refl 6097
law 6107
subst 6104 6097 6050 6106 6108
= 1 5945
refl 6050
law 6111
subst 6110 6050 0 6061 6112
subst 6102 6050 6097 6109 6113
mul0 5936
law 6115
subst 6101 0 6097 6114 6116
mp 6098 6099 6117
s 17
* 6119 6
= 6120 1
+ 39 6
* 6119 5
+ 6123 6119
= 6124 1
+ 41 6
+ 50 5
+ 6127 6119
= 6128 1
+ 41 5
s 6130
+ 6127 17
s 6132
= 6133 1
+ 6066 1
s 6135
+ 6067 5
s 6137
= 6138 1
+ 6066 5936
+ 6067 6
+ 1 6
= 6141 6142
= 1 6064
refl 6045
law 6145
subst 6144 6045 6066 6083 6146
refl 6140
law 6148
subst 6143 6066 6045 6147 6149
= 1 6141
addS 6066 1
law 6152
subst 6151 6140 6136 6153 6149
subst 6139 6140 6092 6150 6154
= 6133 5936
+ 6127 1
+ 5955 5
= 6157 6158
+ 1984 5
+ 6160 1
+ 5999 5
= 6161 6162
all 6163
spec 29 40 138
spec 6164 1 6165
spec 6159 5 6166
refl 6131
law 6168
subst 6156 6130 6135 6167 6169
subst 6134 6136 6092 6155 6170
addS 41 5
law 6172
subst 6129 6131 6092 6171 6173
+ 1 6119
= 6124 6175
refl 6122
law 6177
subst 6176 39 41 138 6178
subst 6125 6126 6092 6174 6179
mulS 6 1
law 6181
subst 6121 6122 6092 6180 6182
intro 6183
gen 6184
mp 6095 6118 6185
gen 6186
mp 44 6090 6187
intro 6188
* 0 5936
= 6190 0
imp 37 6191
all 6192
* 0 0
= 6194 0
ind 37
mul0 0
law 6197
mp 6195 6196 6198
* 0 6
= 6200 1
+ 36 0
+ 6054 0
= 6203 1
add0 36
law 6205
subst 6204 36 0 138 6206
mulS 0 1
law 6208
subst 6201 6202 0 6207 6209
intro 6210
gen 6211
mp 6193 6199 6212
mp 38 6189 6213
intro 6214
+ 64 18
= 6216 1
+ 301 5
= 6218 1
+ 895 1
+ 897 1
+ 17 113
= 6221 6222
+ 80 1
= 6224 4041
all 6225
spec 23 5 138
spec 6226 17 6227
spec 6223 1 6228
= 6218 13
refl 19
law 6231
subst 6230 18 895 913 6232
subst 6219 6220 31 6229 6233
= 1 6218
+ 301 1
+ 64 25
= 6236 6237
spec 4060 5 4061
spec 6238 1 6239
subst 6235 19 20 6240 6232
subst 6217 19 31 6234 6241
gen 6242
gen 6243
gen 6244
mp 35 6215 6245
intro 6246
+ 17 13
+ 80 17
= 1 6249
spec 4060 1 4061
spec 6225 5 6251
refl 26
law 6253
subst 6250 26 6248 6252 6254
= 6216 113
= 25 3373
spec 15 5 138
spec 6257 1 6258
refl 20
law 6260
subst 6256 8 13 6259 6261
subst 6217 6248 26 6255 6262
subst 6219 20 26 6263 6240
gen 6264
gen 6265
gen 6266
mp 30 6247 6267
intro 6268
+ 18 5936
+ 17 5937
= 6270 6271
imp 21 6272
all 6273
+ 8 0
+ 5 480
= 6275 6276
ind 21
+ 18 0
= 6279 1
= 18 25
= 1 5949
refl 480
law 6283
subst 6282 480 1 5974 6284
refl 8
law 6286
subst 6281 1 480 6285 6287
add0 8
law 6289
subst 6280 8 6276 6288 6290
mp 6277 6278 6291
+ 301 6
= 6293 1
s 19
s 6218
= 6296 1
s 20
s 6216
= 6299 1
+ 17 9
+ 64 5984
= 6302 113
= 1 5980
refl 5937
law 6305
subst 6304 5937 9 6033 6306
refl 6301
law 6308
subst 6303 9 5937 6307 6309
= 1 6302
addS 17 8
law 6312
subst 6311 6301 6298 6313 6309
subst 6300 6301 6271 6310 6314
= 6296 5936
refl 6295
law 6317
subst 6316 19 20 138 6318
subst 6297 6298 6271 6315 6319
addS 18 1
law 6321
subst 6294 6295 6271 6320 6322
intro 6323
gen 6324
mp 6274 6292 6325
gen 6326
gen 6327
mp 24 6269 6328
intro 6329
+ 5936 5
= 5937 6331
imp 14 6332
all 6333
= 480 2
ind 14
= 5949 1
+ 0 5
= 1 6338
spec 3 1 138
refl 2
law 6341
subst 6339 2 1 6340 6342
subst 6337 1 2 6343 5974
mp 6335 6336 6344
= 5980 1
= 5984 1
s 13
+ 6 17
= 1 6349
spec 11 1 138
spec 10 5 6351
refl 6331
law 6353
subst 6350 6331 6348 6352 6354
= 5984 5936
refl 9
law 6357
subst 6356 8 13 138 6358
subst 6347 6348 6331 6355 6359
subst 6346 9 6331 6360 6033
intro 6361
gen 6362
mp 6334 6345 6363
gen 6364
mp 16 6330 6365
intro 6366
+ 6 5936
s 5937
= 6368 6369
imp 10 6370
all 6371
+ 5936 0
s 480
= 6373 6374
ind 10
+ 6 0
= 6377 1
= 6 5936
refl 5936
law 6380
subst 6379 1 480 6285 6381
add0 5936
law 6383
subst 6378 5936 6374 6382 6384
mp 6375 6376 6385
+ 6119 6
= 6387 1
s 7
+ 6119 5
s 6390
= 6391 1
s 9
s 5984
= 6394 5936
refl 6393
law 6396
subst 6395 9 5937 6307 6397
= 6391 5936
refl 6389
law 6400
subst 6399 7 9 138 6401
subst 6392 6393 6369 6398 6402
addS 6 1
law 6404
subst 6388 6389 6369 6403 6405
intro 6406
gen 6407
mp 6372 6386 6408
gen 6409
mp 12 6367 6410
intro 6411
+ 0 5936
= 6413 5936
imp 3 6414
all 6415
+ 0 0
= 6417 0
ind 3
add0 0
law 6420
mp 6418 6419 6421
+ 0 6
= 6423 1
s 2
s 6338
= 6426 5936
refl 6425
law 6428
subst 6427 2 1 138 6429
addS 0 1
law 6431
subst 6424 6425 5936 6430 6432
intro 6433
gen 6434
mp 6416 6422 6435
mp 4 6412 6436"
run_cmd EDSMeta.Checked.install ``target ``certificate `EDSReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ EDSKernel.Derives .pa [] target :=
  (EDSKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : EDSKernel.Env) : EDSKernel.Holds ρ target :=
  EDSKernel.accept_sound verified ρ
theorem paConsistent : ¬ EDSKernel.Derives .pa [] .bot := EDSKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 + n2) + n4) * (n0 + n3)) + (((n1 + n3) + n5) * (n1 + n2))) + ((((n1 + n5) * n0) + ((n0 + n4) * n1)) + (((n2 + n4) * n2) + ((n3 + n5) * n3)))) = (((((n1 + n3) + n5) * (n0 + n3)) + (((n0 + n2) + n4) * (n1 + n2))) + ((((n0 + n4) * n0) + ((n1 + n5) * n1)) + (((n3 + n5) * n2) + ((n2 + n4) * n3))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((((n0 + n3) * n4) + ((n1 + n2) * n5)) + (((n1 + n4) * n2) + ((n0 + n5) * n3))) + (((n2 + n5) * n0) + ((n3 + n4) * n1))) + 0) = ((((((n1 + n2) * n4) + ((n0 + n3) * n5)) + (((n0 + n5) * n2) + ((n1 + n4) * n3))) + (((n3 + n4) * n0) + ((n2 + n5) * n1))) + 0)))))))) → False)) → False) :=
  EDSKernel.export_negative verified EDSKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 + n2) + n4) * (n0 + n3)) + (((n1 + n3) + n5) * (n1 + n2))) + ((((n1 + n5) * n0) + ((n0 + n4) * n1)) + (((n2 + n4) * n2) + ((n3 + n5) * n3)))) = (((((n1 + n3) + n5) * (n0 + n3)) + (((n0 + n2) + n4) * (n1 + n2))) + ((((n0 + n4) * n0) + ((n1 + n5) * n1)) + (((n3 + n5) * n2) + ((n2 + n4) * n3))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((((n0 + n3) * n4) + ((n1 + n2) * n5)) + (((n1 + n4) * n2) + ((n0 + n5) * n3))) + (((n2 + n5) * n0) + ((n3 + n4) * n1))) + 0) = ((((((n1 + n2) * n4) + ((n0 + n3) * n5)) + (((n0 + n5) * n2) + ((n1 + n4) * n3))) + (((n3 + n4) * n0) + ((n2 + n5) * n1))) + 0))))))))) :=
  EDSKernel.export_correct verified EDSKernel.emptyEnv em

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
end EDSReplay
