-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact KummerCarryReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace KummerCarryKernel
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

end KummerCarryKernel



namespace KummerCarryKernel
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

end KummerCarryKernel



namespace KummerCarryKernel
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

end KummerCarryKernel



namespace KummerCarryKernel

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

end KummerCarryKernel



namespace KummerCarryKernel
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

end KummerCarryKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace KummerCarryKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``KummerCarryKernel.Term.var
  | "z" => some ``KummerCarryKernel.Term.zero
  | "s" => some ``KummerCarryKernel.Term.succ
  | "+" => some ``KummerCarryKernel.Term.add
  | "*" => some ``KummerCarryKernel.Term.mul
  | "bot" => some ``KummerCarryKernel.Form.bot
  | "=" => some ``KummerCarryKernel.Form.eq
  | "in" => some ``KummerCarryKernel.Form.mem
  | "imp" => some ``KummerCarryKernel.Form.imp
  | "all" => some ``KummerCarryKernel.Form.allN
  | "allS" => some ``KummerCarryKernel.Form.allS
  | "refl" => some ``KummerCarryKernel.Law.refl
  | "inj" => some ``KummerCarryKernel.Law.injective
  | "nz" => some ``KummerCarryKernel.Law.nonzero
  | "add0" => some ``KummerCarryKernel.Law.addZero
  | "addS" => some ``KummerCarryKernel.Law.addSucc
  | "mul0" => some ``KummerCarryKernel.Law.mulZero
  | "mulS" => some ``KummerCarryKernel.Law.mulSucc
  | "?" => some ``KummerCarryKernel.Proof.hole
  | "hyp" => some ``KummerCarryKernel.Proof.hyp
  | "law" => some ``KummerCarryKernel.Proof.law
  | "intro" => some ``KummerCarryKernel.Proof.intro
  | "mp" => some ``KummerCarryKernel.Proof.app
  | "dne" => some ``KummerCarryKernel.Proof.dne
  | "gen" => some ``KummerCarryKernel.Proof.genN
  | "genS" => some ``KummerCarryKernel.Proof.genS
  | "spec" => some ``KummerCarryKernel.Proof.specN
  | "specS" => some ``KummerCarryKernel.Proof.specS
  | "subst" => some ``KummerCarryKernel.Proof.subst
  | "ind" => some ``KummerCarryKernel.Proof.ind
  | "comp" => some ``KummerCarryKernel.Proof.comp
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

end KummerCarryKernel.Export



namespace KummerCarryMeta.Direct
open KummerCarryKernel Lean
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
  | term (t : KummerCarryKernel.Term)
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

def termM : KummerCarryKernel.Term → M Expr
  | .var n => do aM ``KummerCarryKernel.Term.var #[← natM n]
  | .zero => cM ``KummerCarryKernel.Term.zero
  | .succ x => do aM ``KummerCarryKernel.Term.succ #[← termM x]
  | .add x y => do aM ``KummerCarryKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``KummerCarryKernel.Term.mul #[← termM x,← termM y]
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

end KummerCarryMeta.Direct

open KummerCarryKernel Lean
namespace KummerCarryMeta.Checked
open KummerCarryMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (KummerCarryKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : KummerCarryKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : KummerCarryKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end KummerCarryMeta.Checked

namespace KummerCarryMeta.Checked
open KummerCarryKernel Lean Direct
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
end KummerCarryMeta.Checked



namespace KummerCarryReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : KummerCarryKernel.Form :=
  peanis_table% "v n6
v n1
* 0 1
v n0
+ 2 3
v n5
* 0 5
v n3
+ 6 7
v n4
* 0 9
v n2
+ 10 11
+ 8 12
= 4 13
s 1
+ 15 3
v n7
= 16 17
bot
imp 18 19
all 20
imp 21 19
s 9
+ 23 3
= 24 17
imp 25 19
all 26
imp 27 19
s 7
+ 29 3
= 30 17
imp 31 19
all 32
imp 33 19
+ 9 7
s 35
+ 36 3
= 37 17
imp 38 19
all 39
imp 40 19
+ 5 9
= 1 42
imp 41 43
+ 17 3
= 45 35
imp 46 19
all 47
imp 48 19
z
s 50
+ 42 51
= 1 52
imp 49 53
imp 54 19
imp 44 55
imp 56 19
imp 34 57
imp 28 58
imp 22 59
imp 14 60
all 61
all 62
all 63
all 64
all 65
all 66
all 67"
noncomputable def certificate : KummerCarryKernel.Proof :=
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
= 5 0
imp 279 280
= 207 103
imp 282 80
all 283
imp 284 80
= 7 118
imp 286 80
all 287
imp 288 80
* 103 17
+ 290 1
= 291 118
imp 292 80
imp 289 293
imp 294 80
imp 295 80
all 296
imp 297 80
imp 285 298
imp 299 80
imp 281 300
imp 301 80
imp 279 182
+ 139 1
= 304 118
imp 305 80
imp 289 306
imp 307 80
imp 308 80
all 309
imp 310 80
imp 285 311
imp 312 80
imp 303 313
imp 314 80
imp 315 95
imp 302 316
all 317
all 318
all 319
all 320
= 7 103
imp 322 80
all 323
imp 324 80
+ 66 1
= 326 103
imp 327 80
imp 325 328
imp 329 80
imp 330 302
all 331
all 332
all 333
all 334
s 126
+ 336 1
= 337 18
imp 338 80
all 339
imp 340 80
= 245 17
imp 342 80
all 343
imp 344 80
imp 341 345
all 346
all 347
all 348
= 222 103
imp 350 80
all 351
imp 352 80
s 124
+ 354 1
= 355 126
imp 356 80
all 357
imp 358 80
imp 99 359
imp 353 360
all 361
all 362
all 363
all 364
v n7
+ 366 1
+ 118 103
= 367 368
imp 369 80
all 370
imp 371 80
+ 223 118
+ 373 51
= 5 374
imp 372 375
s 368
+ 377 1
= 378 366
imp 379 80
all 380
imp 381 80
= 5 373
imp 382 383
hyp
v n6
= 386 0
= 373 0
imp 387 388
= 207 366
imp 390 80
all 391
imp 392 80
v n8
= 7 394
imp 395 80
all 396
imp 397 80
+ 386 223
* 366 399
+ 400 1
* 366 386
+ 402 118
* 366 223
+ 404 103
+ 403 405
= 401 406
imp 407 80
imp 398 408
imp 409 80
imp 410 80
all 411
imp 412 80
imp 393 413
imp 414 80
imp 389 415
imp 416 80
imp 387 280
* 366 17
+ 419 1
= 420 406
imp 421 80
imp 398 422
imp 423 80
imp 424 80
all 425
imp 426 80
imp 393 427
imp 428 80
imp 418 429
imp 430 80
= 366 0
imp 432 279
= 207 394
imp 434 80
all 435
imp 436 80
v n9
= 7 438
imp 439 80
all 440
imp 441 80
* 394 103
+ 443 1
* 394 366
+ 445 223
* 394 386
+ 447 118
+ 446 448
= 444 449
imp 450 80
imp 442 451
imp 452 80
imp 453 80
all 454
imp 455 80
imp 437 456
imp 457 80
imp 433 458
imp 459 80
imp 432 182
* 394 5
+ 462 1
= 463 449
imp 464 80
imp 442 465
imp 466 80
imp 467 80
all 468
imp 469 80
imp 437 470
imp 471 80
imp 461 472
imp 473 80
imp 474 267
imp 460 475
= 394 0
imp 477 280
= 207 438
imp 479 80
all 480
imp 481 80
v n10
= 7 483
imp 484 80
all 485
imp 486 80
* 438 17
+ 488 1
* 438 394
+ 490 386
* 438 366
+ 492 223
+ 491 493
= 489 494
imp 495 80
imp 487 496
imp 497 80
imp 498 80
all 499
imp 500 80
imp 482 501
imp 502 80
imp 478 503
imp 504 80
imp 477 182
* 438 5
+ 507 1
= 508 494
imp 509 80
imp 487 510
imp 511 80
imp 512 80
all 513
imp 514 80
imp 482 515
imp 516 80
imp 506 517
imp 518 80
imp 519 95
imp 505 520
all 521
* 483 438
+ 523 366
* 483 394
+ 525 386
+ 524 526
= 291 527
imp 528 80
imp 289 529
imp 530 80
imp 531 80
all 532
imp 533 80
imp 285 534
imp 535 80
imp 281 536
imp 537 80
= 304 527
imp 539 80
imp 289 540
imp 541 80
imp 542 80
all 543
imp 544 80
imp 285 545
imp 546 80
imp 303 547
imp 548 80
imp 549 95
imp 538 550
all 551
all 552
* 386 223
+ 554 103
* 386 118
+ 556 17
+ 555 557
spec 320 558 385
spec 553 386 559
spec 522 5 560
spec 476 373 561
= 7 366
imp 563 80
all 564
imp 565 80
* 386 5
+ 567 1
= 568 558
imp 569 80
imp 566 570
imp 571 80
imp 424 460
imp 467 505
all 574
= 326 494
imp 576 80
imp 325 577
imp 578 80
imp 579 538
all 580
all 581
spec 334 558 385
spec 582 386 583
spec 575 5 584
spec 573 1 585
mp 566 385 385
mp 569 587 385
intro 588
mp 572 586 589
mp 431 562 590
* 386 373
+ 103 17
+ 592 593
= 594 558
imp 595 80
imp 382 596
imp 597 80
= 399 0
imp 432 599
+ 366 386
* 394 601
+ 602 1
= 603 449
imp 604 80
imp 442 605
imp 606 80
imp 607 80
all 608
imp 609 80
imp 437 610
imp 611 80
imp 600 612
imp 613 80
imp 410 614
spec 575 373 584
spec 615 593 616
mp 382 385 385
+ 400 368
= 619 1
* 118 386
* 223 386
+ 621 622
+ 103 623
+ 17 624
= 1 406
= 406 1
+ 103 622
+ 17 621
+ 628 629
* 386 366
+ 118 631
* 223 366
+ 103 633
+ 632 634
= 635 1
+ 17 623
+ 103 637
+ 118 104
+ 103 119
= 639 640
+ 223 8
+ 223 1
+ 5 643
= 642 644
all 645
spec 34 103 385
spec 646 17 647
spec 641 623 648
+ 622 629
+ 103 650
+ 631 634
+ 118 652
= 653 119
= 652 1
+ 622 621
+ 17 656
+ 631 633
+ 103 658
= 659 104
+ 631 1
+ 1 631
= 661 662
spec 15 622 385
spec 663 621 664
refl 657
law 666
subst 660 656 623 665 667
+ 631 104
+ 103 661
= 669 670
* 366 394
+ 672 8
+ 672 1
+ 5 674
= 673 675
all 676
spec 34 622 385
spec 677 17 678
spec 671 621 679
subst 655 657 637 668 680
refl 651
law 682
subst 654 650 637 681 683
+ 632 1
+ 118 661
= 685 686
+ 223 5
+ 688 1
= 689 642
all 690
spec 23 103 385
spec 691 622 692
spec 687 629 693
subst 636 651 638 684 694
subst 636 638 625 649 695
+ 628 557
+ 632 405
= 698 685
= 405 1
+ 621 17
+ 633 1
+ 1 633
= 702 703
spec 15 621 385
spec 704 17 705
+ 1 103
= 405 707
* 366 1
* 1 366
= 709 710
spec 63 386 385
spec 711 118 712
refl 557
law 714
subst 708 556 621 713 715
subst 700 701 629 706 716
refl 697
law 718
subst 699 557 629 717 719
+ 1 405
= 406 721
= 403 1
+ 622 103
spec 663 103 664
+ 1 118
= 403 726
spec 711 223 712
refl 555
law 729
subst 727 554 622 728 730
subst 723 724 628 725 731
refl 558
law 733
subst 722 555 628 732 734
subst 627 697 630 720 735
subst 627 630 625 696 736
subst 626 558 625 737 734
+ 17 103
+ 623 739
+ 633 631
+ 103 118
+ 741 742
= 743 1
+ 17 628
+ 621 745
+ 103 632
+ 633 747
= 748 1
+ 621 628
+ 17 750
+ 633 632
+ 103 752
= 753 104
+ 633 119
+ 118 702
= 755 756
* 386 394
+ 758 8
+ 758 1
+ 5 760
= 759 761
all 762
spec 34 621 385
spec 763 103 764
spec 757 622 765
refl 751
law 767
subst 754 750 624 766 768
+ 633 104
+ 103 702
= 770 771
spec 763 17 764
spec 772 628 773
subst 749 751 625 769 774
+ 622 739
+ 621 776
+ 631 742
+ 633 778
= 779 702
= 778 1
+ 17 724
+ 631 118
+ 103 783
= 784 104
refl 782
law 786
subst 785 724 628 725 787
spec 671 103 679
subst 781 782 745 788 789
refl 777
law 791
subst 780 776 745 790 792
+ 741 1
+ 633 661
= 794 795
+ 758 5
+ 797 1
= 798 759
all 799
spec 23 621 385
spec 800 622 801
spec 796 739 802
subst 744 777 746 793 803
subst 744 746 625 775 804
+ 623 593
+ 741 368
= 807 794
= 119 726
spec 15 103 385
spec 809 17 810
refl 806
law 812
subst 808 593 739 811 813
+ 1 368
= 619 815
= 400 1
+ 118 223
* 386 818
+ 223 386
* 366 820
= 821 1
+ 556 554
+ 404 402
= 824 1
+ 621 554
+ 633 402
= 827 702
refl 826
law 829
subst 828 554 622 728 830
+ 1 402
= 824 832
refl 823
law 834
subst 833 556 621 713 835
subst 825 826 623 831 836
* 366 643
+ 404 709
= 838 839
* 394 8
* 394 1
+ 462 842
= 841 843
all 844
spec 71 386 385
spec 845 118 846
spec 840 223 847
subst 822 823 623 837 848
= 400 709
+ 386 1
+ 1 386
= 851 852
spec 15 223 385
spec 853 118 854
refl 592
law 856
subst 850 373 818 855 857
subst 817 819 623 849 858
refl 594
law 860
subst 816 592 623 859 861
subst 620 806 740 814 862
subst 620 740 625 805 863
subst 620 625 558 738 864
mp 595 618 865
intro 866
mp 598 617 867
mp 417 591 868
intro 869
mp 384 385 870
+ 399 51
= 17 872
= 872 0
imp 432 874
+ 601 51
* 394 876
+ 877 1
= 878 449
imp 879 80
imp 442 880
imp 881 80
imp 882 80
all 883
imp 884 80
imp 437 885
imp 886 80
imp 875 887
imp 888 80
= 103 0
imp 477 890
* 438 118
+ 892 1
= 893 494
imp 894 80
imp 487 895
imp 896 80
imp 897 80
all 898
imp 899 80
imp 482 900
imp 901 80
imp 891 902
imp 903 80
= 103 1
imp 519 905
imp 904 906
= 438 0
imp 908 280
= 207 483
imp 910 80
all 911
imp 912 80
v n11
= 7 914
imp 915 80
all 916
imp 917 80
* 483 17
+ 919 1
= 920 527
imp 921 80
imp 918 922
imp 923 80
imp 924 80
all 925
imp 926 80
imp 913 927
imp 928 80
imp 909 929
imp 930 80
imp 908 182
* 483 5
+ 933 1
= 934 527
imp 935 80
imp 918 936
imp 937 80
imp 938 80
all 939
imp 940 80
imp 913 941
imp 942 80
imp 932 943
imp 944 80
imp 945 95
imp 931 946
all 947
* 914 483
+ 949 394
* 914 438
+ 951 366
+ 950 952
= 291 953
imp 954 80
imp 289 955
imp 956 80
imp 957 80
all 958
imp 959 80
imp 285 960
imp 961 80
imp 281 962
imp 963 80
= 304 953
imp 965 80
imp 289 966
imp 967 80
imp 968 80
all 969
imp 970 80
imp 285 971
imp 972 80
imp 303 973
imp 974 80
imp 975 95
imp 964 976
all 977
all 978
spec 320 406 385
spec 979 366 980
spec 948 17 981
spec 907 872 982
= 160 394
imp 984 80
all 985
imp 986 80
+ 419 5
= 988 406
imp 989 80
imp 987 990
imp 991 80
imp 453 904
imp 512 931
all 994
= 326 527
imp 996 80
imp 325 997
imp 998 80
imp 999 964
all 1000
all 1001
spec 334 406 385
spec 1002 366 1003
spec 995 17 1004
spec 993 5 1005
mp 987 385 385
mp 989 1007 385
intro 1008
mp 992 1006 1009
mp 460 983 1010
* 366 872
+ 1012 1
= 1013 406
imp 1014 80
imp 398 1015
imp 1016 80
= 876 0
imp 477 1018
+ 394 366
+ 1020 51
* 438 1021
+ 1022 1
= 1023 494
imp 1024 80
imp 487 1025
imp 1026 80
imp 1027 80
all 1028
imp 1029 80
imp 482 1030
imp 1031 80
imp 1019 1032
imp 1033 80
imp 882 1034
spec 995 872 1004
spec 1035 1 1036
+ 5 394
s 1038
+ 1039 1
+ 394 394
= 1040 1041
imp 1042 80
all 1043
imp 1044 80
s 18
+ 1046 1
+ 438 5
= 1047 1048
imp 1049 80
all 1050
imp 1051 80
= 160 438
imp 1053 80
all 1054
imp 1055 80
imp 1052 1056
spec 348 1 385
spec 347 366 1058
spec 1057 366 1059
+ 438 438
= 7 1061
imp 1062 80
all 1063
imp 1064 80
+ 1 366
= 373 1
+ 394 1
+ 1 394
= 1068 1069
spec 15 366 385
spec 1070 1 1071
+ 394 5
= 1 1073
refl 367
law 1075
subst 1074 367 368 385 1076
subst 1067 367 1066 1072 1077
= 119 394
imp 1079 80
all 1080
imp 1081 80
+ 224 1
= 1083 394
imp 1084 80
all 1085
imp 1086 80
s 386
+ 1088 1
= 1089 438
imp 1090 80
all 1091
imp 1092 80
= 643 5
imp 1094 80
all 1095
imp 1096 80
s 399
+ 1098 1
= 1099 1048
imp 1100 80
all 1101
imp 1102 80
imp 1097 1103
imp 1093 1104
s 366
+ 1106 1
= 1107 483
imp 1108 80
all 1109
imp 1110 80
+ 366 17
s 1112
+ 1113 1
+ 483 5
= 1114 1115
imp 1116 80
all 1117
imp 1118 80
imp 99 1119
imp 1111 1120
all 1121
s 394
+ 1123 1
= 1124 103
imp 1125 80
all 1126
imp 1127 80
+ 394 17
s 1129
+ 1130 1
= 1131 126
imp 1132 80
all 1133
imp 1134 80
imp 99 1135
imp 1128 1136
all 1137
all 1138
spec 364 118 385
spec 1139 366 1140
spec 1122 103 1141
spec 1105 366 1142
mp 1087 1143 385
= 222 394
imp 1145 80
all 1146
imp 1147 80
= 119 221
imp 1149 80
all 1150
imp 1151 80
= 643 224
imp 1153 80
all 1154
imp 1155 80
= 1083 5
imp 1157 80
all 1158
imp 1159 80
imp 1160 1097
imp 1156 1161
= 851 17
imp 1163 80
all 1164
imp 1165 80
= 851 5
imp 1167 80
all 1168
imp 1169 80
imp 99 1170
imp 1166 1171
all 1172
spec 116 103 385
spec 1173 244 1174
spec 1162 366 1175
spec 93 103 385
mp 1152 1176 1177
mp 1148 1178 385
mp 1082 1144 1179
subst 1065 368 1066 1078 1180
mp 1045 1060 1181
mp 398 385 1182
+ 877 5
= 1184 1
+ 400 367
+ 602 1073
= 1187 1
+ 602 373
= 1189 1
+ 118 741
+ 103 1191
= 1 449
= 449 1
+ 223 672
+ 118 758
+ 1195 1196
= 1197 1
+ 103 741
+ 118 1199
+ 223 119
+ 118 643
= 1201 1202
+ 386 8
+ 5 851
= 1204 1205
all 1206
spec 34 118 385
spec 1207 103 1208
spec 1203 741 1209
+ 672 1196
+ 223 1211
= 1212 643
= 1211 1
+ 672 758
+ 118 1215
= 1216 119
+ 1 672
= 674 1218
spec 15 631 385
spec 1219 633 1220
refl 659
law 1222
subst 1217 658 741 1221 1223
+ 672 119
+ 118 674
= 1225 1226
* 394 438
+ 1228 8
+ 1228 1
+ 5 1230
= 1229 1231
all 1232
spec 34 631 385
spec 1233 103 1234
spec 1227 633 1235
subst 1214 659 1199 1224 1236
refl 653
law 1238
subst 1213 652 1199 1237 1239
+ 1195 1
+ 223 674
= 1241 1242
+ 386 5
+ 1244 1
= 1245 1204
all 1246
spec 23 118 385
spec 1247 631 1248
spec 1243 634 1249
subst 1198 653 1200 1240 1250
subst 1198 1200 1192 1210 1251
+ 1195 448
= 1253 1241
= 448 1
+ 633 103
+ 1 758
= 760 1257
spec 15 633 385
spec 1258 103 1259
= 448 726
* 1 394
= 842 1262
spec 63 366 385
spec 1263 223 1264
refl 405
law 1266
subst 1261 404 633 1265 1267
subst 1255 1256 634 1260 1268
refl 698
law 1270
subst 1254 405 634 1269 1271
+ 1 448
= 449 1273
= 446 1
spec 1219 118 1220
+ 1 223
= 446 1277
spec 1263 386 1264
refl 403
law 1280
subst 1278 402 631 1279 1281
subst 1275 783 632 1276 1282
refl 406
law 1284
subst 1274 403 632 1283 1285
subst 1194 698 635 1272 1286
subst 1194 635 1192 1252 1287
subst 1193 406 1192 1288 1285
+ 758 672
+ 1290 818
= 1291 1
+ 118 1195
+ 758 1293
= 1294 1
+ 758 1195
+ 118 1296
= 1297 119
+ 758 643
+ 223 760
= 1299 1300
* 366 438
+ 1302 8
+ 1302 1
+ 5 1304
= 1303 1305
all 1306
spec 34 633 385
spec 1307 118 1308
spec 1301 631 1309
refl 753
law 1311
subst 1298 752 1191 1310 1312
+ 758 119
+ 118 760
= 1314 1315
spec 1307 103 1308
spec 1316 632 1317
subst 1295 753 1192 1313 1318
+ 672 818
+ 758 1320
= 1321 760
= 1320 1
+ 672 223
+ 118 1324
= 1325 119
refl 784
law 1327
subst 1326 783 632 1276 1328
spec 1227 118 1235
subst 1323 784 747 1329 1330
refl 779
law 1332
subst 1322 778 747 1331 1333
+ 1290 1
+ 758 674
= 1335 1336
+ 1302 5
+ 1338 1
= 1339 1303
all 1340
spec 23 633 385
spec 1341 631 1342
spec 1337 742 1343
subst 1292 779 748 1334 1344
subst 1292 748 1192 1319 1345
+ 1290 373
= 1347 1335
= 643 1277
spec 15 118 385
spec 1349 103 1350
refl 807
law 1352
subst 1348 368 742 1351 1353
+ 1 373
= 1189 1355
= 602 1
+ 386 366
* 394 1358
= 1359 1
+ 447 445
= 1361 1
+ 758 445
= 1363 760
refl 827
law 1365
subst 1364 402 631 1279 1366
+ 1 445
= 1361 1368
refl 824
law 1370
subst 1369 404 633 1265 1371
subst 1362 827 741 1367 1372
* 394 851
+ 447 842
= 1374 1375
* 438 8
* 438 1
+ 507 1378
= 1377 1379
all 1380
spec 71 366 385
spec 1381 223 1382
spec 1376 386 1383
subst 1360 824 741 1373 1384
= 602 842
= 367 1066
spec 15 386 385
spec 1387 223 1388
refl 400
law 1390
subst 1386 399 820 1389 1391
subst 1357 821 741 1385 1392
refl 619
law 1394
subst 1356 400 741 1393 1395
subst 1190 807 743 1354 1396
subst 1190 743 1192 1346 1397
subst 1190 1192 406 1289 1398
= 1187 603
refl 1186
law 1401
subst 1400 367 368 385 1402
subst 1188 619 406 1399 1403
+ 631 366
+ 633 1405
+ 1 1406
= 1 1187
+ 741 1066
+ 1290 1038
= 1410 1
+ 1 1405
+ 633 1412
spec 1307 1 1308
spec 762 1405 1414
+ 631 1066
+ 633 1416
+ 672 1038
+ 758 1418
= 1419 760
spec 1233 1 1234
spec 676 366 1421
refl 1417
law 1423
subst 1420 1416 1412 1422 1424
spec 1337 1066 1343
subst 1411 1417 1413 1425 1426
subst 1411 1413 1407 1415 1427
+ 741 367
+ 1290 1073
= 1430 1335
refl 1429
law 1432
subst 1431 367 1066 1072 1433
+ 1 1073
= 1187 1435
subst 1436 400 741 1393 1402
subst 1188 1429 1409 1434 1437
subst 1188 1409 1407 1428 1438
subst 1408 1186 1407 1439 1402
+ 1406 1
+ 672 394
+ 758 1442
+ 1443 5
= 1444 1
+ 1405 1
+ 633 1446
+ 1442 5
+ 758 1448
= 1449 760
= 1448 1
+ 631 367
+ 672 1073
= 1453 674
refl 1452
law 1455
subst 1454 367 1066 1072 1456
+ 1442 1
+ 672 1068
= 1458 1459
+ 1228 5
+ 1461 1
= 1462 1229
all 1463
spec 23 631 385
spec 1464 366 1465
spec 1460 1 1466
subst 1451 1452 1416 1457 1467
subst 1451 1416 1412 1422 1468
refl 1447
law 1470
subst 1450 1446 1412 1469 1471
+ 1443 1
+ 758 1458
= 1473 1474
spec 1341 1405 1342
spec 1475 1 1476
subst 1445 1447 1413 1472 1477
subst 1445 1413 1407 1415 1478
= 1184 13
= 877 1
+ 51 820
* 366 1482
+ 51 1358
* 394 1484
= 1485 1
+ 366 741
+ 394 1290
= 1488 1
+ 366 631
+ 633 1490
+ 394 672
+ 758 1492
= 1493 760
spec 1070 631 1071
refl 1491
law 1496
subst 1494 1490 1405 1495 1497
+ 394 760
+ 758 1068
= 1499 1500
+ 438 8
+ 438 1
+ 5 1503
= 1502 1504
all 1505
spec 34 366 385
spec 1506 633 1507
spec 1501 631 1508
subst 1489 1491 1406 1498 1509
* 366 51
+ 1511 821
* 394 51
+ 1513 1359
= 1514 1
+ 366 821
+ 394 1359
= 1517 1068
refl 1516
law 1519
subst 1518 821 741 1385 1520
+ 1 1359
= 1514 1522
spec 53 366 385
refl 1512
law 1525
subst 1523 1511 366 1524 1526
subst 1515 1516 1487 1521 1527
* 394 207
+ 1513 842
= 1529 1530
spec 1381 51 1382
spec 1531 820 1532
subst 1486 1512 1487 1528 1533
subst 1486 1487 1406 1510 1534
= 877 842
= 876 1
+ 820 51
+ 1358 51
= 1539 1
+ 51 386
+ 223 1541
+ 386 207
+ 51 851
= 1543 1544
+ 366 8
+ 5 367
= 1546 1547
all 1548
spec 34 223 385
spec 1549 51 1550
spec 1545 386 1551
+ 386 51
+ 223 1553
+ 366 51
+ 386 1555
= 1556 851
spec 1387 51 1388
refl 1554
law 1559
subst 1557 1553 1541 1558 1560
+ 1358 1
+ 386 367
= 1562 1563
+ 366 5
+ 1565 1
= 1566 1546
all 1567
spec 23 223 385
spec 1568 386 1569
spec 1564 51 1570
subst 1540 1554 1542 1561 1571
subst 1540 1542 1482 1552 1572
+ 1 51
= 876 1574
refl 872
law 1576
subst 1575 399 820 1389 1577
subst 1537 1538 1482 1573 1578
refl 1012
law 1580
subst 1536 872 1482 1579 1581
subst 1481 1483 1406 1535 1582
refl 1013
law 1584
subst 1480 1012 1406 1583 1585
subst 1185 1441 1407 1479 1586
subst 1185 1407 1186 1440 1587
subst 1185 1186 406 1404 1588
mp 1014 1183 1589
intro 1590
mp 1017 1037 1591
mp 889 1011 1592
mp 873 385 1593
intro 1594
gen 1595
mp 371 385 1596
intro 1597
dne 1598
intro 1599
mp 376 871 1600
intro 1601
intro 1602
intro 1603
intro 1604
intro 1605
gen 1606
gen 1607
gen 1608
gen 1609
gen 1610
gen 1611
gen 1612
intro 1613
+ 221 17
+ 1615 1
= 1616 126
imp 1617 80
all 1618
imp 1619 80
= 355 1615
imp 1621 80
all 1622
imp 1623 80
+ 223 103
s 1625
+ 1626 1
+ 224 103
= 1627 1628
imp 1629 80
all 1630
imp 1631 80
+ 1628 1
= 1633 5
imp 1634 80
all 1635
imp 1636 80
= 1627 5
imp 1638 80
all 1639
imp 1640 80
imp 1637 1641
imp 1632 1642
+ 386 118
s 1644
+ 1645 1
= 1646 17
imp 1647 80
all 1648
imp 1649 80
= 1646 5
imp 1651 80
all 1652
imp 1653 80
imp 99 1654
imp 1650 1655
all 1656
+ 244 5
spec 116 336 385
spec 1657 1658 1659
spec 1643 25 1660
= 336 1658
= 354 1
imp 1663 1641
spec 101 336 385
spec 1664 1658 1665
= 1 1615
s 119
= 222 1668
spec 11 103 385
spec 1669 5 1670
refl 1658
law 1672
subst 1667 1658 336 1671 1673
mp 1662 1666 1674
mp 1624 1661 1675
= 1083 118
imp 1677 80
all 1678
imp 1679 80
+ 118 5
= 1633 1681
imp 1682 80
all 1683
imp 1684 80
imp 112 1685
imp 1680 1686
= 1089 223
imp 1688 80
all 1689
imp 1690 80
+ 1088 17
+ 1692 1
= 1693 688
imp 1694 80
all 1695
imp 1696 80
imp 99 1697
imp 1691 1698
all 1699
= 1107 103
imp 1701 80
all 1702
imp 1703 80
+ 1106 17
+ 1705 1
= 1706 126
imp 1707 80
all 1708
imp 1709 80
imp 99 1710
imp 1704 1711
all 1712
all 1713
spec 135 244 385
spec 1714 17 1715
spec 1700 5 1716
spec 1687 1 1717
mp 353 1718 385
mp 99 1719 385
mp 1620 1676 1720
intro 1721
intro 1722
gen 1723
gen 1724
gen 1725
gen 1726
mp 365 1614 1727
intro 1728
+ 1658 1
= 1730 18
imp 1731 80
all 1732
imp 1733 80
+ 221 5
+ 1735 1
= 1736 126
imp 1737 80
all 1738
imp 1739 80
imp 1740 353
+ 224 5
+ 1742 1
= 1743 18
imp 1744 80
all 1745
imp 1746 80
= 1083 17
imp 1748 80
all 1749
imp 1750 80
imp 1747 1751
all 1752
spec 157 159 385
spec 1753 5 1754
spec 1741 1 1755
= 1730 336
imp 1757 80
all 1758
imp 1759 80
= 1616 354
imp 1761 80
all 1762
imp 1763 80
= 355 5
imp 1765 80
all 1766
imp 1767 80
= 1616 5
imp 1769 80
all 1770
imp 1771 80
imp 1768 1772
imp 1764 1773
= 1633 17
imp 1775 80
all 1776
imp 1777 80
imp 99 1637
imp 1778 1779
all 1780
s 25
spec 116 160 385
spec 1781 1782 1783
spec 1774 8 1784
= 160 1782
= 1658 1
imp 1787 1772
spec 101 160 385
spec 1788 1782 1789
s 104
= 245 1791
spec 11 17 385
spec 1792 1 1793
mp 1786 1790 1794
mp 1760 1785 1795
mp 341 1796 385
mp 1734 1756 1797
intro 1798
gen 1799
gen 1800
gen 1801
mp 349 1729 1802
intro 1803
= 0 17
= 0 1
imp 1806 80
imp 211 1807
spec 180 0 385
spec 1808 17 1809
= 207 6
imp 1811 80
all 1812
imp 1813 80
= 207 159
imp 1815 80
all 1816
imp 1817 80
imp 177 211
imp 1818 1819
= 207 17
imp 1821 80
all 1822
imp 1823 80
imp 99 211
imp 1824 1825
all 1826
spec 116 51 385
spec 1827 184 1828
spec 1820 17 1829
imp 88 1814
spec 166 0 385
spec 1831 1 1832
spec 88 1 385
mp 88 1833 1834
mp 1814 1830 1835
mp 325 385 385
intro 1837
intro 1838
mp 329 385 1839
intro 1840
dne 1841
mp 325 1836 1842
mp 285 1810 1843
= 1 103
refl 17
law 1846
subst 1845 17 0 385 1847
mp 1805 1844 1848
intro 1849
dne 1850
intro 1851
mp 281 385 1852
spec 296 1 385
mp 330 1854 385
intro 1855
intro 1856
mp 299 1853 1857
intro 1858
intro 1859
gen 1860
gen 1861
gen 1862
gen 1863
mp 335 1804 1864
intro 1865
imp 279 80
mp 299 385 385
intro 1868
intro 1869
mp 301 385 1870
intro 1871
dne 1872
imp 1805 80
= 2 103
imp 1875 80
all 1876
imp 1877 80
imp 1807 211
imp 88 1879
spec 201 0 385
spec 1880 17 1881
spec 88 17 385
mp 1878 1882 1883
refl 0
law 1885
subst 182 0 17 385 1886
mp 279 385 1887
intro 1888
mp 1874 1884 1889
mp 285 1873 1890
= 138 223
imp 1892 80
imp 259 1893
imp 1894 80
imp 1895 80
all 1896
= 207 118
imp 1898 80
all 1899
imp 1900 80
imp 890 280
imp 1897 80
imp 1901 1903
imp 1904 80
imp 1902 1905
mp 1904 385 385
intro 1907
intro 1908
mp 1906 385 1909
intro 1910
dne 1911
= 0 103
imp 1913 80
= 2 118
imp 1915 80
all 1916
imp 1917 80
spec 1880 103 1881
spec 88 103 385
mp 1918 1919 1920
subst 182 0 103 385 1886
mp 890 385 1922
intro 1923
mp 1914 1921 1924
mp 1901 1912 1925
= 103 17
imp 1927 178
= 160 223
imp 1929 80
all 1930
imp 1931 80
+ 250 5
= 1933 223
imp 1934 80
imp 1932 1935
imp 1936 80
= 245 386
imp 1938 80
all 1939
imp 1940 80
* 223 118
+ 1942 17
= 1943 386
imp 1944 80
imp 1941 1945
imp 1946 80
= 7 386
imp 1948 80
all 1949
imp 1950 80
* 223 103
+ 1952 1
= 1953 386
imp 1954 80
imp 1951 1955
imp 1956 80
= 118 103
imp 1958 268
imp 1959 80
imp 1957 1960
imp 1947 1961
= 222 366
imp 1963 80
all 1964
imp 1965 80
= 555 366
imp 1967 80
imp 1966 1968
imp 1969 80
= 568 366
imp 1971 80
imp 566 1972
imp 1973 80
= 223 5
imp 905 80
imp 1975 1976
imp 1977 80
imp 1974 1978
imp 1970 1979
all 1980
= 245 394
imp 1982 80
all 1983
imp 1984 80
+ 402 17
= 1986 394
imp 1987 80
imp 1985 1988
imp 1989 80
* 366 5
+ 1991 1
= 1992 394
imp 1993 80
imp 398 1994
imp 1995 80
= 386 5
imp 1997 268
imp 1998 80
imp 1996 1999
imp 1990 2000
all 2001
all 2002
= 245 438
imp 2004 80
all 2005
imp 2006 80
+ 443 17
= 2008 438
imp 2009 80
imp 2007 2010
imp 2011 80
= 463 438
imp 2013 80
imp 442 2014
imp 2015 80
imp 2016 270
imp 2012 2017
all 2018
all 2019
all 2020
= 251 483
imp 2022 80
imp 249 2023
imp 2024 80
= 261 483
imp 2026 80
imp 259 2027
imp 2028 80
imp 2029 270
imp 2025 2030
all 2031
all 2032
all 2033
all 2034
spec 277 223 385
spec 2035 118 2036
spec 2021 103 2037
spec 2003 5 2038
spec 1981 17 2039
spec 1962 1 2040
mp 1937 2041 385
mp 1895 2042 385
mp 1927 385 385
intro 2044
intro 2045
mp 1928 2043 2046
intro 2047
dne 2048
intro 2049
mp 1892 385 385
intro 2051
intro 2052
mp 1894 385 2053
intro 2054
dne 2055
mp 1892 2050 2056
intro 2057
mp 259 385 385
intro 2059
intro 2060
mp 1894 385 2061
intro 2062
dne 2063
mp 259 2058 2064
intro 2065
mp 1895 2066 385
mp 1927 385 2067
intro 2068
gen 2069
mp 1897 1926 2070
intro 2071
dne 2072
intro 2073
mp 292 385 385
intro 2075
intro 2076
mp 294 385 2077
intro 2078
dne 2079
mp 292 2074 2080
intro 2081
mp 289 385 385
intro 2083
intro 2084
mp 294 385 2085
intro 2086
dne 2087
mp 289 2082 2088
intro 2089
mp 295 2090 385
mp 37 385 2091
intro 2092
gen 2093
mp 297 1891 2094
intro 2095
dne 2096
mp 95 385 2097
intro 2098
= 1 5
mp 303 385 385
intro 2101
intro 2102
mp 314 385 2103
intro 2104
dne 2105
mp 279 2106 385
refl 1
law 2108
subst 2100 1 0 2107 2109
mp 281 385 385
intro 2111
intro 2112
mp 301 385 2113
intro 2114
dne 2115
mp 279 2116 385
subst 267 0 1 2110 2117
mp 95 385 2118
intro 2119
mp 1867 2099 2120
intro 2121
dne 2122
intro 2123
intro 2124
gen 2125
gen 2126
gen 2127
gen 2128
mp 321 1866 2129
intro 2130
= 223 184
imp 2132 80
all 2133
= 207 223
imp 2135 80
all 2136
imp 2137 80
spec 212 118 385
= 207 244
imp 2140 80
all 2141
imp 2142 80
= 207 221
imp 2144 80
all 2145
imp 2146 80
= 222 5
imp 2148 80
all 2149
imp 2150 80
imp 2151 211
imp 2147 2152
spec 1827 159 1828
spec 2153 118 2154
spec 1831 17 1832
mp 1878 2156 1883
mp 2143 2155 2157
mp 249 385 385
intro 2159
intro 2160
mp 254 385 2161
intro 2162
dne 2163
mp 249 2158 2164
mp 2138 2139 2165
= 118 17
imp 266 80
imp 2167 2168
imp 2169 80
= 222 6
imp 2171 80
all 2172
imp 2173 80
* 184 118
+ 2175 103
= 2176 386
imp 2177 80
imp 2174 2178
imp 2179 80
* 184 17
+ 2181 5
= 2182 386
imp 2183 80
imp 164 2184
imp 2185 80
= 104 223
imp 2187 80
all 2188
imp 2189 80
= 643 103
imp 2191 80
all 2192
imp 2193 80
= 8 386
imp 2195 80
all 2196
imp 2197 80
= 223 1
imp 2198 2199
imp 1170 2200
spec 205 118 385
spec 2201 17 2202
= 245 159
imp 2204 80
all 2205
imp 2206 80
* 6 103
+ 2208 17
= 2209 366
+ 55 118
= 2211 366
= 8 118
imp 2213 80
all 2214
imp 2215 80
imp 2212 2216
imp 2210 2217
imp 2207 2218
= 222 244
imp 2220 80
all 2221
imp 2222 80
* 159 5
+ 2224 103
= 2225 394
* 159 1
+ 2227 223
= 2228 394
imp 2229 195
imp 2226 2230
imp 2223 2231
all 2232
= 1083 221
imp 2234 80
all 2235
imp 2236 80
* 244 5
+ 2238 118
= 2239 438
* 244 1
+ 2241 17
= 2242 438
imp 2243 195
imp 2240 2244
imp 2237 2245
all 2246
all 2247
= 230 483
= 233 483
imp 2250 195
imp 2249 2251
imp 228 2252
all 2253
all 2254
all 2255
= 230 914
= 233 914
imp 2258 195
imp 2257 2259
imp 228 2260
all 2261
all 2262
all 2263
all 2264
spec 242 386 385
spec 2265 1 2266
spec 2256 5 2267
spec 2248 103 2268
spec 2233 17 2269
spec 2219 118 2270
mp 164 2271 385
mp 2183 2272 385
mp 2177 2273 385
mp 2194 2203 2274
= 1083 159
imp 2276 80
all 2277
imp 2278 80
* 6 223
+ 2280 118
= 2281 366
+ 55 17
= 2283 366
imp 2284 2198
imp 2282 2285
imp 2279 2286
= 1089 244
imp 2288 80
all 2289
imp 2290 80
+ 2224 223
= 2292 394
+ 2227 103
= 2294 394
imp 2295 195
imp 2293 2296
imp 2291 2297
all 2298
= 1107 221
imp 2300 80
all 2301
imp 2302 80
+ 2238 386
= 2304 438
imp 2305 2244
imp 2303 2306
all 2307
all 2308
spec 2256 103 2267
spec 2309 5 2310
spec 2299 118 2311
spec 2287 17 2312
mp 2174 2313 385
mp 2177 2314 385
mp 2183 2315 385
mp 2190 2275 2316
mp 2167 385 2317
+ 2175 5
= 2176 2319
= 726 42
imp 2321 2167
= 1277 13
imp 2323 1975
all 2324
spec 46 103 385
spec 2325 5 2326
spec 2322 2175 2327
= 2281 1
= 366 1
= 2209 2283
= 1 223
refl 118
law 2333
subst 2332 118 17 2317 2334
refl 2182
law 2336
subst 2331 17 118 2335 2337
= 1 2209
subst 2339 2182 386 385 2337
subst 2330 2182 2319 2338 2340
subst 2329 386 2319 2341 385
mp 2320 2328 2342
mp 266 2318 2343
intro 2344
intro 2345
mp 2183 385 385
intro 2347
intro 2348
mp 2185 385 2349
intro 2350
dne 2351
mp 2183 2346 2352
intro 2353
mp 164 385 385
intro 2355
intro 2356
mp 2185 385 2357
intro 2358
dne 2359
mp 164 2354 2360
intro 2361
= 245 5
imp 2363 80
all 2364
imp 2365 80
* 1 103
+ 2367 17
= 2368 366
imp 2369 80
imp 2366 2370
imp 2371 80
subst 2372 223 184 385 385
mp 2186 2362 2373
intro 2374
mp 2177 385 385
intro 2376
intro 2377
mp 2179 385 2378
intro 2379
dne 2380
mp 2177 2375 2381
intro 2382
mp 2174 385 385
intro 2384
intro 2385
mp 2179 385 2386
intro 2387
dne 2388
mp 2174 2383 2389
intro 2390
* 1 223
+ 2392 118
= 2393 366
imp 2394 80
imp 1160 2395
imp 2396 80
subst 2397 223 184 385 385
mp 2180 2391 2398
mp 2170 385 2399
intro 2400
gen 2401
mp 2134 2166 2402
intro 2403
dne 2404
intro 2405
intro 2406
gen 2407
gen 2408
gen 2409
gen 2410
gen 2411
gen 2412
mp 278 2131 2413
intro 2414
* 224 17
+ 2416 118
s 2417
+ 2418 1
= 2419 2417
imp 2420 80
all 2421
imp 2422 80
spec 172 230 385
* 224 5
+ 2425 103
+ 2426 1
= 2427 2417
imp 2428 80
all 2429
imp 2430 80
= 2419 2426
imp 2432 80
all 2433
imp 2434 80
* 1088 103
+ 2436 223
s 2437
+ 2438 1
* 1088 17
+ 2440 118
= 2439 2441
imp 2442 80
all 2443
imp 2444 80
+ 2441 1
= 2446 5
imp 2447 80
all 2448
imp 2449 80
= 2439 5
imp 2451 80
all 2452
imp 2453 80
imp 2450 2454
imp 2445 2455
* 1106 118
+ 2457 386
s 2458
+ 2459 1
= 2460 17
imp 2461 80
all 2462
imp 2463 80
= 2460 5
imp 2465 80
all 2466
imp 2467 80
imp 99 2468
imp 2464 2469
all 2470
s 230
spec 116 2472 385
spec 2471 233 2473
spec 2456 230 2474
+ 2416 224
+ 2476 1
= 2477 2426
imp 2478 80
all 2479
imp 2480 80
= 2419 2476
imp 2482 80
all 2483
imp 2484 80
+ 2436 1088
= 2439 2486
imp 2487 80
all 2488
imp 2489 80
+ 2486 1
= 2491 5
imp 2492 80
all 2493
imp 2494 80
imp 2495 2454
imp 2490 2496
+ 229 221
spec 2471 2498 2473
spec 2497 233 2499
+ 2416 221
+ 2501 1
= 2502 2476
imp 2503 80
all 2504
imp 2505 80
= 2419 2501
imp 2507 80
all 2508
imp 2509 80
+ 2436 224
= 2439 2511
imp 2512 80
all 2513
imp 2514 80
+ 2511 1
= 2516 5
imp 2517 80
all 2518
imp 2519 80
imp 2520 2454
imp 2515 2521
+ 229 244
spec 2471 2523 2473
spec 2522 2498 2524
= 2472 2523
= 2418 1
imp 2527 2454
spec 101 2472 385
spec 2528 2523 2529
= 1 2501
addS 229 103
law 2532
refl 2523
law 2534
subst 2531 2523 2472 2533 2535
mp 2526 2530 2536
mp 2510 2525 2537
+ 2416 1
= 2539 2416
imp 2540 80
all 2541
imp 2542 80
+ 2436 1
= 2544 2436
imp 2545 80
all 2546
imp 2547 80
+ 2436 5
= 2516 2549
imp 2550 80
all 2551
imp 2552 80
imp 1160 2553
imp 2548 2554
+ 2457 1
= 2556 2457
imp 2557 80
all 2558
imp 2559 80
+ 2457 17
+ 2561 1
+ 2457 5
= 2562 2563
imp 2564 80
all 2565
imp 2566 80
imp 99 2567
imp 2560 2568
all 2569
* 1123 223
+ 2571 1
= 2572 103
imp 2573 80
all 2574
imp 2575 80
+ 2571 17
+ 2577 1
= 2578 126
imp 2579 80
all 2580
imp 2581 80
imp 99 2582
imp 2576 2583
all 2584
all 2585
spec 135 229 385
spec 2586 229 2587
spec 2570 244 2588
spec 2555 221 2589
spec 83 229 385
mp 2543 2590 2591
mp 228 2592 385
mp 2506 2538 2593
mp 2485 2500 2594
+ 2425 1
= 2596 2426
imp 2597 80
all 2598
imp 2599 80
= 2477 2425
imp 2601 80
all 2602
imp 2603 80
= 2491 2440
imp 2605 80
all 2606
imp 2607 80
+ 2440 1
= 2609 5
imp 2610 80
all 2611
imp 2612 80
imp 2613 2495
imp 2608 2614
+ 2457 1106
+ 2616 1
= 2617 17
imp 2618 80
all 2619
imp 2620 80
= 2617 5
imp 2622 80
all 2623
imp 2624 80
imp 99 2625
imp 2621 2626
all 2627
spec 116 2498 385
spec 2628 232 2629
spec 2615 233 2630
* 224 159
+ 2632 1
= 2633 2425
imp 2634 80
all 2635
imp 2636 80
= 2477 2632
imp 2638 80
all 2639
imp 2640 80
* 1088 244
= 2491 2642
imp 2643 80
all 2644
imp 2645 80
+ 2642 1
= 2647 5
imp 2648 80
all 2649
imp 2650 80
imp 2651 2495
imp 2646 2652
* 221 6
spec 2628 2654 2629
spec 2653 232 2655
= 2498 2654
= 2476 1
imp 2658 2495
spec 101 2498 385
spec 2659 2654 2660
= 1 2632
mulS 221 5
law 2663
refl 2654
law 2665
subst 2662 2654 2498 2664 2666
mp 2657 2661 2667
mp 2641 2656 2668
= 1083 224
imp 2670 80
all 2671
imp 2672 80
= 1089 1088
imp 2674 80
all 2675
imp 2676 80
* 1088 5
= 2647 2678
imp 2679 80
all 2680
imp 2681 80
imp 2366 2682
imp 2677 2683
= 1107 1106
imp 2685 80
all 2686
imp 2687 80
* 1106 17
+ 2689 1
* 1106 5
= 2690 2691
imp 2692 80
all 2693
imp 2694 80
imp 99 2695
imp 2688 2696
all 2697
* 1123 17
+ 2699 1
= 2700 139
imp 2701 80
all 2702
imp 2703 80
imp 99 2704
imp 1128 2705
all 2706
all 2707
spec 148 221 385
spec 2708 221 2709
spec 2698 6 2710
spec 2684 1 2711
spec 83 221 385
mp 2673 2712 2713
mp 177 2714 385
mp 2637 2669 2715
mp 2604 2631 2716
= 233 233
spec 2598 17 385
refl 233
law 2720
mp 2718 2719 2721
intro 2722
mp 2600 2717 2723
mp 2481 2595 2724
mp 2435 2475 2725
= 233 230
= 2426 1
imp 2728 2450
spec 101 233 385
spec 2729 230 2730
= 1 2417
refl 230
law 2733
subst 2732 230 223 385 2734
subst 2728 223 230 2735 385
mp 2727 2731 2736
mp 2431 2726 2737
mp 2423 2424 2738
intro 2739
imp 195 80
spec 219 1 385
spec 218 5 2742
mp 2741 2743 385
mp 177 2740 2744
intro 2745
dne 2746
intro 2747
intro 2748
intro 2749
gen 2750
gen 2751
gen 2752
gen 2753
gen 2754
gen 2755
mp 243 2415 2756
intro 2757
imp 2100 80
spec 201 1 385
spec 200 5 2760
imp 112 80
= 8 103
imp 2763 80
all 2764
imp 2765 80
imp 2762 2766
spec 197 5 385
spec 2767 1 2768
mp 191 2769 385
mp 195 2761 2770
imp 267 112
spec 101 5 385
spec 2772 1 2773
subst 2100 1 5 385 2109
mp 95 2774 2775
mp 99 385 2776
intro 2777
mp 2759 2771 2778
intro 2779
gen 2780
gen 2781
mp 220 2758 2782
intro 2783
spec 189 1 385
spec 1808 1 1809
mp 211 2786 385
subst 2100 1 0 385 2109
mp 1806 2787 2788
intro 2789
mp 183 2785 2790
intro 2791
gen 2792
mp 213 2784 2793
intro 2794
= 160 17
imp 2796 80
all 2797
imp 2798 80
spec 172 5 385
imp 99 2366
imp 345 2801
= 222 17
imp 2803 80
all 2804
imp 2805 80
imp 99 2151
imp 2806 2807
all 2808
spec 116 6 385
spec 2809 1 2810
spec 2802 5 2811
imp 268 2366
imp 112 2813
spec 201 5 385
spec 2814 1 2815
mp 99 2816 385
mp 178 2817 385
mp 177 2812 2818
mp 195 2819 385
mp 2799 2800 2820
intro 2821
dne 2822
intro 2823
intro 2824
gen 2825
gen 2826
mp 206 2795 2827
intro 2828
mp 183 2785 385
spec 351 1 385
= 1735 1
= 1 124
refl 126
law 2834
subst 2833 126 17 385 2835
subst 1845 17 126 2836 1847
= 1735 119
= 1 17
refl 5
law 2840
subst 2839 5 184 385 2841
+ 51 707
+ 103 184
+ 118 6
= 1 2845
= 2845 1
+ 103 207
+ 51 5
+ 118 2849
= 2850 1
+ 51 104
+ 51 1681
= 2853 207
spec 809 1 810
refl 2852
law 2856
subst 2854 104 707 2855 2857
+ 118 207
+ 51 119
= 2859 2860
spec 646 51 647
spec 2861 1 2862
subst 2851 2852 2843 2858 2863
= 2845 119
= 6 1
spec 15 1 385
spec 14 51 2867
+ 5 51
= 1 2869
= 2869 1
+ 1 0
s 2872
+ 5 0
s 2874
= 2875 184
add0 1
law 2877
refl 2873
law 2879
subst 2876 2872 1 2878 2880
addS 1 0
law 2882
subst 2871 2873 184 2881 2883
refl 1574
law 2885
subst 2870 1574 184 2884 2886
subst 2866 1574 207 2868 2887
refl 2844
law 2889
subst 2865 184 207 2888 2890
subst 2847 2848 2843 2864 2891
subst 2846 2844 2843 2892 2890
+ 51 103
+ 2894 1
+ 51 118
+ 2896 5
= 2897 1
+ 2896 1
= 2899 2860
+ 2849 1
+ 51 8
= 2901 2902
all 2903
spec 23 51 385
spec 2904 103 2905
spec 2900 1 2906
subst 2898 2852 2843 2858 2907
= 1735 13
= 221 1
+ 103 51
spec 809 51 810
+ 118 51
= 1 2913
= 2913 1
+ 103 0
s 2916
+ 118 0
s 2918
= 2919 184
add0 103
law 2921
refl 2917
law 2923
subst 2920 2916 103 2922 2924
addS 103 0
law 2926
subst 2915 2917 244 2925 2927
refl 2911
law 2929
subst 2914 2911 244 2928 2930
subst 2910 2911 2894 2912 2931
refl 245
law 2933
subst 2909 244 2894 2932 2934
subst 2832 2895 2843 2908 2935
subst 2832 2843 2844 2893 2936
subst 2838 184 5 2842 2937
subst 2832 126 17 2837 2938
mp 342 2831 2939
intro 2940
mp 353 385 2941
intro 2942
gen 2943
mp 187 2830 2944
intro 2945
dne 2946
mp 345 385 2947
intro 2948
= 103 104
= 1 2916
+ 17 0
add0 17
law 2953
refl 2952
law 2955
subst 2951 2952 17 2954 2956
subst 2950 0 1 2788 2957
subst 905 25 5 385 2958
mp 37 385 2959
intro 2960
dne 2961
mp 345 385 2962
intro 2963
mp 183 2949 2964
intro 2965
dne 2966
mp 345 385 2967
intro 2968
gen 2969
mp 98 385 2970
intro 2971
dne 2972
intro 2973
intro 2974
gen 2975
gen 2976
mp 202 2829 2977
intro 2978
imp 177 80
= 8 159
imp 2981 80
all 2982
imp 2983 80
imp 2980 2984
all 2985
imp 197 2986
all 2987
imp 88 80
= 8 0
imp 2990 80
all 2991
imp 2992 80
imp 2989 2993
all 2994
ind 197
mp 88 385 1834
intro 2997
dne 2998
intro 2999
gen 3000
mp 2995 2996 3001
= 25 244
imp 3003 80
all 3004
imp 3005 80
= 8 221
imp 3007 80
all 3008
imp 3009 80
spec 166 1 385
spec 165 17 3011
= 119 5
imp 3013 80
all 3014
imp 3015 80
imp 3016 80
imp 3017 2216
spec 3018 1 385
imp 3016 2174
spec 166 17 385
spec 3020 1 3021
mp 112 3022 385
subst 2151 184 5 2842 3023
mp 345 385 3024
intro 3025
mp 2762 3019 3026
mp 2766 3012 3027
subst 3010 184 5 2842 3028
mp 3006 385 3029
intro 3030
gen 3031
mp 187 2830 3032
intro 3033
dne 3034
mp 2984 385 3035
intro 3036
= 8 244
imp 3038 80
all 3039
imp 3040 80
spec 88 6 385
subst 3041 0 1 2788 3042
mp 2984 385 3043
intro 3044
mp 183 3037 3045
intro 3046
dne 3047
intro 3048
gen 3049
intro 3050
gen 3051
mp 2988 3002 3052
mp 198 2979 3053
intro 3054
= 184 0
imp 3056 80
= 6 184
imp 3058 80
all 3059
imp 3060 80
imp 3057 3061
imp 189 3062
all 3063
= 0 0
imp 3065 80
= 0 184
imp 3067 80
all 3068
imp 3069 80
imp 3066 3070
ind 189
mp 3065 385 1886
intro 3073
dne 3074
intro 3075
mp 3071 3072 3076
= 184 184
spec 3059 1 385
refl 184
law 3080
mp 3078 3079 3081
intro 3082
intro 3083
intro 3084
gen 3085
mp 3064 3077 3086
mp 190 3055 3087
intro 3088
mp 177 2812 385
spec 101 1 385
spec 100 5 3091
subst 2839 5 1 385 2841
mp 2100 3092 3093
mp 195 3090 3094
mp 2799 2800 3095
intro 3096
intro 3097
gen 3098
gen 3099
mp 181 3089 3100
intro 3101
nz 1
law 3103
+ 5 184
= 3105 2874
+ 1 6
= 3107 2872
= 6 0
imp 3108 3109
+ 1 159
= 3111 13
= 159 5
imp 3112 3113
all 3114
spec 46 184 385
spec 3115 0 3116
spec 3110 5 3117
+ 17 6
= 3119 1
+ 159 5
= 3121 1
= 1 2952
add0 5
law 3124
refl 2874
law 3126
subst 3123 2874 5 3125 3127
subst 3122 5 2874 3128 385
+ 51 13
= 1 3121
+ 51 17
+ 3132 5
= 3133 1
+ 51 18
= 3135 207
= 25 42
spec 15 5 385
spec 3137 1 3138
refl 2902
law 3140
subst 3136 8 13 3139 3141
+ 3132 1
+ 51 25
= 3143 3144
spec 2904 5 2905
spec 3145 1 3146
subst 3134 2902 3130 3142 3147
= 3121 13
= 159 1
spec 3137 51 3138
+ 17 51
= 1 3152
= 3152 1
s 2952
= 3155 184
refl 2875
law 3157
subst 3156 2874 5 3125 3158
addS 5 0
law 3160
subst 3154 2875 6 3159 3161
refl 2869
law 3163
subst 3153 2869 6 3162 3164
subst 3150 2869 2849 3151 3165
refl 7
law 3167
subst 3149 6 2849 3166 3168
subst 3122 2901 3130 3148 3169
subst 3131 7 3130 3170 3168
+ 5 207
+ 17 2849
= 3173 1
+ 17 207
= 3175 3144
+ 103 8
+ 5 104
= 3177 3178
all 3179
spec 34 5 385
spec 3180 51 3181
spec 3176 1 3182
subst 3174 2902 3130 3142 3183
= 3119 25
refl 3105
law 3186
subst 3185 184 207 2888 3187
subst 3120 3172 3130 3184 3188
subst 3120 3130 7 3171 3189
subst 3120 7 2874 3129 3190
mp 3106 3118 3191
mp 3056 3104 3192
mp 80 385 3193
intro 3194
gen 3195
mp 170 385 3196
intro 3197
dne 3198
intro 3199
gen 3200
mp 173 3102 3201
intro 3202
spec 2205 1 385
= 1658 184
= 1 126
refl 25
law 3207
subst 3206 25 5 385 3208
subst 2839 5 25 3209 2841
+ 51 42
= 1 336
= 336 1
+ 42 51
+ 5 103
+ 3215 51
= 3216 1
+ 1 3132
= 3172 2902
spec 34 1 385
spec 33 51 3220
spec 3219 17 3221
+ 1 3152
+ 5 2911
= 3224 8
= 104 707
spec 15 17 385
spec 3226 51 3227
refl 3223
law 3229
subst 3225 3152 3132 3228 3230
+ 3215 1
= 3232 3178
spec 23 1 385
spec 22 17 3234
spec 3233 51 3235
subst 3217 3223 3218 3231 3236
subst 3217 3218 3211 3222 3237
s 42
= 1 3216
+ 42 0
s 3241
+ 3215 0
s 3243
= 3244 184
add0 42
law 3246
refl 3242
law 3248
subst 3245 3241 42 3247 3249
addS 42 0
law 3251
subst 3217 3242 3239 3250 3252
refl 3214
law 3254
subst 3240 3214 3239 3253 3255
= 336 184
spec 3226 1 3227
refl 1782
law 3259
subst 3257 25 42 3258 3260
subst 3213 3239 3214 3256 3261
subst 3213 3214 3211 3238 3262
subst 3212 1782 3211 3263 3260
+ 2894 5
= 3265 1
+ 51 126
= 3267 207
refl 3144
law 3269
subst 3268 25 42 3258 3270
= 2895 2852
spec 2904 17 2905
spec 3272 1 3273
subst 3266 3144 3211 3271 3274
= 1658 13
= 244 1
= 1 2911
= 2911 1
= 2917 184
refl 3155
law 3281
subst 3280 2952 17 2954 3282
addS 17 0
law 3284
subst 3279 3155 159 3283 3285
refl 3152
law 3287
subst 3278 3152 159 3286 3288
subst 3277 3152 3132 3228 3289
refl 160
law 3291
subst 3276 159 3132 3290 3292
subst 1787 3143 3211 3275 3293
subst 1787 3211 1782 3264 3294
subst 3205 25 5 3210 3295
mp 161 3204 3296
intro 3297
mp 2207 385 3298
intro 3299
gen 3300
mp 98 385 3301
intro 3302
dne 3303
intro 3304
gen 3305
gen 3306
mp 167 3203 3307
intro 3308
spec 121 1 385
+ 104 5
= 3311 18
+ 1681 1
= 3313 104
= 1681 103
imp 3314 3315
+ 223 17
+ 3317 1
= 3318 8
= 3317 5
imp 3319 3320
all 3321
spec 40 104 385
spec 3322 17 3323
spec 3316 5 3324
+ 1681 17
= 3326 1
+ 1 3215
+ 124 5
= 1 3329
= 3329 1
+ 17 118
+ 3332 5
= 3333 1
+ 5 707
spec 3180 1 3181
spec 32 103 3336
+ 17 1681
= 3338 25
refl 3178
law 3340
subst 3339 104 707 2855 3341
+ 3332 1
+ 17 119
= 3343 3344
= 150 3177
all 3346
spec 23 5 385
spec 3347 103 3348
spec 3345 1 3349
subst 3334 3178 3335 3342 3350
subst 3334 3335 3328 3337 3351
= 3329 13
spec 809 5 810
refl 150
law 3355
subst 3353 126 3215 3354 3356
subst 3331 3232 3328 3352 3357
subst 3330 150 3328 3358 3356
+ 707 5
+ 5 118
+ 3361 17
= 3362 1
+ 1 126
+ 5 124
= 3365 8
refl 3364
law 3367
subst 3366 126 3215 3354 3368
+ 3361 1
+ 5 119
= 3370 3371
spec 22 103 3234
spec 3372 5 3373
subst 3363 3364 3328 3369 3374
= 3326 42
refl 3311
law 3377
subst 3376 104 707 2855 3378
subst 3327 3360 3328 3375 3379
subst 3327 3328 150 3359 3380
subst 3327 150 18 385 3381
mp 3312 3325 3382
mp 105 3310 3383
intro 3384
mp 123 385 3385
intro 3386
gen 3387
mp 153 385 3388
intro 3389
dne 3390
intro 3391
gen 3392
gen 3393
gen 3394
mp 158 3309 3395
intro 3396
= 1953 137
imp 3398 80
all 3399
imp 3400 80
+ 556 1
= 3402 1952
imp 3403 80
all 3404
imp 3405 80
* 5 103
* 118 1
+ 3407 3408
+ 1952 3409
= 3410 137
spec 3404 3409 385
* 17 118
+ 3413 61
+ 556 3414
= 3415 2367
+ 386 17
= 1 3417
refl 688
law 3419
subst 3418 688 118 385 3420
subst 2332 118 688 3421 2334
* 3417 5
+ 3413 3423
+ 556 3424
* 3417 1
= 3425 3426
= 1 1681
refl 104
law 3429
subst 3428 104 17 385 3430
subst 1845 17 104 3431 1847
= 3425 1
* 103 223
+ 3407 3434
+ 2392 3435
+ 61 3436
* 688 104
* 3417 1681
= 1 3439
= 3439 1
+ 5 223
* 3442 707
+ 17 386
* 3444 3361
= 3445 1
+ 61 3407
+ 2392 3434
+ 3447 3448
* 5 17
+ 3450 3413
* 5 386
+ 3452 621
+ 3451 3453
= 3454 1
+ 3407 3448
+ 61 3456
+ 3413 3453
+ 3450 3458
+ 3450 1
= 3459 3460
+ 3452 1
+ 3413 3462
+ 3413 1
+ 3452 3464
= 3463 3465
+ 3434 8
+ 3434 1
+ 5 3468
= 3467 3469
all 3470
spec 34 3407 385
spec 3471 2392 3472
spec 3466 3434 3473
refl 3457
law 3475
subst 3461 3456 3436 3474 3476
+ 3451 1
+ 3450 3464
= 3478 3479
* 17 103
+ 3481 5
+ 3482 1
+ 3481 8
= 3483 3484
all 3485
spec 23 61 385
spec 3486 3407 3487
spec 3480 3448 3488
subst 3455 3457 3437 3477 3489
* 5 707
* 223 707
+ 3491 3492
* 17 3361
* 386 3361
+ 3494 3495
= 3496 1
+ 3447 3492
+ 3451 3495
= 3499 3478
= 3495 1
* 223 1
+ 3502 1952
+ 567 556
= 3504 1
+ 2392 1952
+ 3452 556
= 3507 3462
* 386 1
* 1 386
= 3509 3510
spec 63 223 385
spec 3511 103 3512
refl 3506
law 3514
subst 3508 1952 3434 3513 3515
+ 1 556
= 3504 3517
spec 3511 1 3512
refl 3503
law 3520
subst 3518 3502 2392 3519 3521
subst 3505 3506 3448 3516 3522
* 386 8
+ 567 3509
= 3524 3525
* 366 8
+ 1991 709
= 3527 3528
all 3529
spec 71 223 385
spec 3530 1 3531
spec 3526 103 3532
subst 3501 3503 3448 3523 3533
refl 3498
law 3535
subst 3500 3492 3448 3534 3536
+ 1 3495
= 3496 3538
= 3494 1
+ 56 3407
+ 66 3413
+ 1 3413
= 3542 3543
* 1 17
= 67 3545
spec 63 5 385
spec 3546 1 3547
refl 3541
law 3549
subst 3544 56 61 3548 3550
* 103 8
* 103 1
+ 139 3553
= 3552 3554
all 3555
spec 71 5 385
spec 3556 1 3557
spec 69 103 3558
subst 3540 3541 3447 3551 3559
refl 3493
law 3561
subst 3539 3491 3447 3560 3562
subst 3497 3498 3449 3537 3563
* 3444 1
+ 67 3509
= 3565 3566
* 126 1
+ 3553 56
= 3568 3569
all 3570
spec 77 5 385
spec 3571 223 3572
spec 3567 707 3573
subst 3446 3493 3449 3564 3574
subst 3446 3449 3437 3490 3575
* 3442 104
* 3444 1681
= 3578 3565
refl 3577
law 3580
subst 3579 104 707 2855 3581
* 1 1681
= 3439 3583
spec 853 5 854
refl 3438
law 3586
subst 3584 688 3442 3585 3587
subst 3441 3577 3443 3582 3588
subst 3441 3443 3437 3576 3589
subst 3440 3438 3437 3590 3587
+ 2392 3407
+ 61 3592
+ 3434 3593
+ 3452 3413
+ 3450 3595
+ 621 3596
= 3597 1
+ 3434 3592
+ 61 3599
+ 621 3595
+ 3450 3601
= 3602 3460
= 3601 1
+ 3434 3407
+ 2392 3605
+ 621 3413
+ 3452 3607
= 3608 3462
+ 621 1
+ 1 621
= 3610 3611
spec 15 3434 385
spec 3612 3407 3613
refl 3606
law 3615
subst 3609 3605 3435 3614 3616
+ 621 3462
+ 3452 3610
= 3618 3619
+ 633 8
+ 5 702
= 3621 3622
all 3623
spec 34 3434 385
spec 3624 2392 3625
spec 3620 3407 3626
subst 3604 3606 3436 3617 3627
refl 3600
law 3629
subst 3603 3599 3436 3628 3630
+ 621 3460
+ 3450 3610
= 3632 3633
spec 3624 61 3625
spec 3634 3592 3635
subst 3598 3600 3437 3631 3636
* 688 1
+ 3407 3638
+ 3434 3639
+ 621 3424
= 3641 3610
= 3424 1
+ 61 2392
+ 3407 3644
+ 3450 3452
+ 3413 3646
= 3647 1
+ 3407 2392
+ 61 3649
+ 3413 3452
+ 3450 3651
= 3652 3460
= 3464 3543
spec 15 3407 385
spec 3654 2392 3655
refl 3650
law 3657
subst 3653 3649 3592 3656 3658
+ 3413 3460
= 3660 3479
spec 3471 61 3472
spec 3661 2392 3662
subst 3648 3650 3593 3659 3663
= 3424 3464
= 3423 1
* 3442 1
* 3444 5
= 3668 1
+ 56 3502
+ 66 567
= 3671 1
+ 61 3502
+ 3450 567
= 3674 3460
refl 3673
law 3676
subst 3675 3502 2392 3519 3677
+ 1 567
= 3671 3679
refl 3670
law 3681
subst 3680 56 61 3548 3682
subst 3672 3673 3644 3678 3683
spec 3567 1 3573
subst 3669 3670 3644 3684 3685
= 3423 61
refl 3638
law 3688
subst 3687 688 3442 3585 3689
subst 3666 3667 3644 3686 3690
refl 3639
law 3692
subst 3665 3638 3644 3691 3693
subst 3643 3645 3593 3664 3694
refl 3640
law 3696
subst 3642 3639 3593 3695 3697
+ 1 3424
= 3425 3699
+ 1952 3639
refl 3701
law 3702
subst 3700 1952 3434 3513 3703
subst 3433 3640 3594 3698 3704
subst 3433 3594 3437 3637 3705
subst 3433 3437 3438 3591 3706
subst 3427 104 17 3432 3707
subst 3416 688 118 3422 3708
mp 3411 3412 3709
intro 3710
mp 3406 385 3711
intro 3712
gen 3713
mp 107 385 3714
intro 3715
dne 3716
mp 3401 385 3717
intro 3718
gen 3719
mp 122 385 3720
intro 3721
dne 3722
intro 3723
intro 3724
gen 3725
gen 3726
gen 3727
gen 3728
mp 149 3397 3729
intro 3730
+ 1625 1
= 3732 124
imp 3733 80
all 3734
imp 3735 80
+ 1644 1
= 3737 1625
imp 3738 80
all 3739
imp 3740 80
+ 1625 8
= 3742 124
spec 3739 8 385
+ 1644 18
= 3745 707
+ 3417 1
= 3745 3747
= 3745 1
+ 103 223
+ 5 3750
+ 1 3751
+ 688 104
+ 3417 1681
= 1 3754
= 3754 1
+ 3442 707
+ 3444 3361
= 3758 1
+ 1 3750
+ 5 3760
spec 32 3750 3336
+ 223 707
+ 5 3763
+ 386 3361
+ 17 3765
= 3766 25
= 3765 1
+ 1 1625
+ 5 1644
= 3770 8
spec 853 103 854
refl 3769
law 3773
subst 3771 1625 3750 3772 3774
spec 1549 1 1550
spec 1206 103 3776
subst 3768 3769 3760 3775 3777
refl 3764
law 3779
subst 3767 3763 3760 3778 3780
+ 3444 1
+ 17 851
= 3782 3783
spec 3347 223 3348
spec 3784 707 3785
subst 3759 3764 3761 3781 3786
subst 3759 3761 3752 3762 3787
+ 3442 104
+ 3444 1681
= 3790 3782
refl 3789
law 3792
subst 3791 104 707 2855 3793
+ 1 1681
= 3754 3795
refl 3753
law 3797
subst 3796 688 3442 3585 3798
subst 3756 3789 3757 3794 3799
subst 3756 3757 3752 3788 3800
subst 3755 3753 3752 3801 3798
+ 3750 13
+ 118 386
+ 5 17
+ 3804 3805
= 3806 1
+ 1 3442
+ 103 3808
+ 5 3444
+ 118 3810
= 3811 1
+ 103 3442
+ 1 3813
+ 118 3444
+ 5 3815
= 3816 8
+ 118 25
= 3818 3344
spec 646 5 647
spec 3819 223 3820
refl 3814
law 3822
subst 3817 3813 3751 3821 3823
+ 118 8
= 3825 3371
spec 646 1 647
spec 3826 3442 3827
subst 3812 3814 3752 3824 3828
+ 223 13
+ 103 3830
+ 386 3805
+ 118 3832
= 3833 119
= 3832 1
+ 1 688
+ 5 3417
= 3837 8
refl 3836
law 3839
subst 3838 688 3442 3585 3840
spec 1206 5 3776
subst 3835 3836 3808 3841 3842
refl 3831
law 3844
subst 3834 3830 3808 3843 3845
+ 3804 1
+ 118 851
= 3847 3848
spec 691 223 692
spec 3849 13 3850
subst 3807 3831 3809 3846 3851
subst 3807 3809 3752 3829 3852
+ 3750 8
+ 3804 18
= 3855 3847
refl 3854
law 3857
subst 3856 8 13 3139 3858
+ 1 18
= 3745 3860
refl 3742
law 3862
subst 3861 1625 3750 3772 3863
subst 3749 3854 3803 3859 3864
subst 3749 3803 3752 3853 3865
subst 3749 3752 3753 3802 3866
subst 3748 104 17 3432 3867
subst 3746 688 118 3422 3868
mp 3743 3744 3869
intro 3870
mp 3741 385 3871
intro 3872
gen 3873
mp 107 385 3874
intro 3875
dne 3876
mp 3736 385 3877
intro 3878
gen 3879
mp 122 385 3880
intro 3881
dne 3882
intro 3883
intro 3884
gen 3885
gen 3886
gen 3887
gen 3888
mp 136 3731 3889
intro 3890
= 119 17
imp 3892 80
all 3893
imp 3894 80
= 3825 17
spec 2192 8 385
+ 223 18
= 3898 1
= 3898 13
= 1 118
= 1 3317
refl 1681
law 3903
subst 3902 1681 103 385 3904
refl 103
law 3906
subst 3901 103 1681 3905 3907
+ 1 3361
+ 3317 5
= 1 3910
= 3910 1
+ 17 223
+ 3913 5
= 3914 1
+ 5 726
spec 32 118 3336
+ 17 688
= 3918 25
spec 1349 1 1350
refl 3371
law 3921
subst 3919 119 726 3920 3922
+ 3913 1
+ 17 643
= 3924 3925
spec 3347 118 3348
spec 3926 1 3927
subst 3915 3371 3916 3923 3928
subst 3915 3916 3909 3917 3929
= 3910 13
spec 1349 5 1350
refl 3313
law 3933
subst 3931 1681 3361 3932 3934
subst 3912 3370 3909 3930 3935
subst 3911 3313 3909 3936 3934
+ 118 13
+ 223 3805
= 3939 1
+ 5 3317
= 3941 8
refl 3795
law 3943
subst 3942 1681 3361 3932 3944
spec 1207 1 1208
spec 645 5 3946
subst 3940 3795 3909 3945 3947
= 3898 643
refl 3825
law 3950
subst 3949 8 13 3139 3951
subst 3899 3938 3909 3948 3952
subst 3899 3909 3313 3937 3953
subst 3900 1681 103 3908 3954
subst 3899 104 17 3432 3955
mp 3896 3897 3956
intro 3957
mp 2194 385 3958
intro 3959
gen 3960
mp 107 385 3961
intro 3962
dne 3963
mp 3895 385 3964
intro 3965
gen 3966
mp 107 385 3967
intro 3968
dne 3969
intro 3970
intro 3971
gen 3972
gen 3973
gen 3974
mp 117 3891 3975
intro 3976
= 2874 1
spec 97 0 385
= 2952 1
subst 3980 5 1 385 3125
mp 3978 3979 3981
intro 3982
intro 3983
gen 3984
gen 3985
mp 102 3977 3986
intro 3987
= 1574 184
spec 91 51 385
= 1 6
subst 3991 184 207 2888 3081
subst 2871 207 184 3992 2868
mp 3989 3990 3993
intro 3994
gen 3995
mp 94 3988 3996
intro 3997
spec 86 1 385
spec 3 1 385
mp 3 3999 4000
intro 4001
gen 4002
mp 89 3998 4003
intro 4004
= 2872 1
spec 81 0 385
mp 4006 4007 2878
intro 4008
gen 4009
mp 84 4005 4010
intro 4011
* 593 5
= 4013 1
* 1 18
* 5 593
= 4016 1
+ 3545 61
+ 3407 3450
= 4019 1
+ 67 61
+ 139 3450
= 4022 304
spec 63 1 385
spec 62 5 4024
refl 4021
law 4026
subst 4023 61 56 4025 4027
+ 1 3450
= 4019 4029
spec 62 17 4024
refl 4018
law 4032
subst 4030 3545 67 4031 4033
subst 4020 4021 74 4028 4034
* 5 104
+ 3407 56
= 4036 4037
spec 71 1 385
spec 70 17 4039
spec 4038 5 4040
subst 4017 4018 74 4035 4041
* 593 1
* 1 593
= 4043 4044
spec 63 18 385
spec 4045 1 4046
subst 4014 4015 74 4042 4047
gen 4048
gen 4049
gen 4050
mp 78 4012 4051
intro 4052
* 17 3105
* 17 184
+ 66 4055
= 4054 4056
imp 69 4057
all 4058
* 5 2872
* 5 0
+ 56 4061
= 4060 4062
ind 69
* 17 2874
= 4065 1
= 66 1
+ 56 0
+ 66 0
= 4069 326
* 17 0
= 1 4071
mul0 5
law 4073
refl 4061
law 4075
subst 4072 4061 0 4074 4076
refl 4068
law 4078
subst 4070 0 4061 4077 4079
= 1 4069
add0 56
law 4082
subst 4081 4068 56 4083 4079
subst 4067 4068 4062 4080 4084
= 4065 67
refl 4060
law 4087
subst 4086 2872 1 2878 4088
subst 4066 56 4062 4085 4089
mp 4063 4064 4090
* 103 3119
= 4092 1
* 17 9
* 103 1046
= 4095 1
+ 65 17
* 103 18
+ 4098 103
= 4099 1
+ 68 17
+ 290 139
+ 4102 103
= 4103 1
+ 67 17
+ 66 4105
+ 139 103
+ 290 4107
= 4108 291
* 103 6
= 1 4110
mulS 17 1
law 4112
refl 4055
law 4114
subst 4111 4055 4105 4113 4115
refl 4106
law 4117
subst 4109 4105 4055 4116 4118
+ 4102 1
+ 290 304
= 4120 4121
+ 1933 1
+ 250 8
= 4123 4124
all 4125
spec 23 66 385
spec 4126 67 4127
spec 4122 17 4128
subst 4104 4106 4056 4119 4129
= 4099 707
refl 4097
law 4132
subst 4131 65 68 385 4133
subst 4100 4101 4056 4130 4134
mulS 17 8
law 4136
subst 4096 4097 4056 4135 4137
= 4092 3553
addS 5 1
law 4140
refl 4054
law 4142
subst 4139 3105 9 4141 4143
subst 4093 4094 4056 4138 4144
intro 4145
gen 4146
mp 4059 4091 4147
gen 4148
gen 4149
mp 72 4053 4150
intro 4151
* 5 184
* 184 5
= 4153 4154
imp 62 4155
all 4156
* 1 0
= 4158 48
ind 62
= 4061 1
* 0 5
= 1 4162
spec 49 1 385
refl 48
law 4165
subst 4163 48 0 4164 4166
mul0 1
law 4168
subst 4161 0 48 4167 4169
mp 4159 4160 4170
* 17 6
= 4172 1
+ 56 5
+ 66 17
= 4175 1
+ 61 5
* 6 17
= 1 4178
spec 59 1 385
spec 58 5 4180
refl 4154
law 4182
subst 4179 4154 4177 4181 4183
= 4175 42
refl 4174
law 4186
subst 4185 56 61 385 4187
subst 4176 4177 4154 4184 4188
mulS 5 1
law 4190
subst 4173 4174 4154 4189 4191
intro 4192
gen 4193
mp 4157 4171 4194
gen 4195
mp 64 4152 4196
intro 4197
* 6 184
+ 4153 184
= 4199 4200
imp 58 4201
all 4202
* 184 0
+ 4158 0
= 4204 4205
ind 58
* 6 0
= 4208 1
+ 4061 0
= 1 4210
add0 4158
law 4212
refl 4205
law 4214
subst 4211 4205 4158 4213 4215
= 1 4061
refl 4158
law 4218
subst 4217 4158 0 4169 4219
subst 1806 4158 4205 4216 4220
mul0 184
law 4222
subst 4209 0 4205 4221 4223
mp 4206 4207 4224
* 159 6
= 4226 1
+ 55 6
+ 2224 159
= 4229 1
+ 57 6
+ 66 5
+ 4232 159
= 4233 1
+ 57 5
s 4235
+ 4232 17
s 4237
= 4238 1
+ 4174 1
s 4240
+ 4175 5
s 4242
= 4243 1
+ 4174 184
+ 4175 6
= 4246 3107
= 1 4172
refl 4153
law 4249
subst 4248 4153 4174 4191 4250
refl 4245
law 4252
subst 4247 4174 4153 4251 4253
= 1 4246
addS 4174 1
law 4256
subst 4255 4245 4241 4257 4253
subst 4244 4245 4200 4254 4258
= 4238 184
+ 4232 1
+ 326 5
= 4261 4262
+ 290 5
+ 4264 1
+ 291 5
= 4265 4266
all 4267
spec 29 56 385
spec 4268 1 4269
spec 4263 5 4270
refl 4236
law 4272
subst 4260 4235 4240 4271 4273
subst 4239 4241 4200 4259 4274
addS 57 5
law 4276
subst 4234 4236 4200 4275 4277
= 4229 3111
refl 4228
law 4280
subst 4279 55 57 385 4281
subst 4230 4231 4200 4278 4282
mulS 6 1
law 4284
subst 4227 4228 4200 4283 4285
intro 4286
gen 4287
mp 4203 4225 4288
gen 4289
mp 60 4198 4290
intro 4291
* 5 51
= 4293 1
+ 4158 1
+ 4061 5
= 4296 1
= 4296 13
refl 4295
law 4299
subst 4298 4158 0 4169 4300
subst 4297 2 1 4000 4301
mulS 1 0
law 4303
subst 4294 4295 1 4302 4304
gen 4305
mp 54 4292 4306
intro 4307
* 0 184
= 4309 0
imp 49 4310
all 4311
* 0 0
= 4313 0
ind 49
mul0 0
law 4316
mp 4314 4315 4317
* 0 6
= 4319 1
+ 48 0
+ 4162 0
= 4322 1
add0 48
law 4324
subst 4323 48 0 385 4325
mulS 0 1
law 4327
subst 4320 4321 0 4326 4328
intro 4329
gen 4330
mp 4312 4318 4331
mp 50 4308 4332
intro 4333
= 104 25
imp 4335 1927
= 119 8
= 118 5
imp 4337 4338
all 4339
spec 40 17 385
spec 4340 5 4341
spec 4336 1 4342
= 126 1
= 3215 1
spec 14 5 2867
subst 4345 13 8 4346 385
subst 4344 42 8 4347 3258
mp 36 4343 4348
intro 4349
gen 4350
gen 4351
gen 4352
mp 47 4334 4353
intro 4354
+ 17 184
= 4356 3105
imp 4357 37
imp 38 4358
all 4359
= 2874 2872
imp 4361 95
ind 38
subst 3980 2872 1 2878 385
subst 267 2874 1 4364 3128
intro 4365
mp 4362 4363 4366
= 1782 9
inj 25 8
law 4369
+ 103 6
= 4371 1
subst 4372 3105 9 4141 385
= 1 4371
addS 17 1
law 4375
refl 4356
law 4377
subst 4374 4356 1782 4376 4378
subst 3213 4356 9 4373 4379
mp 4368 4370 4380
mp 36 385 4381
intro 4382
intro 4383
gen 4384
mp 4360 4367 4385
gen 4386
gen 4387
mp 41 4355 4388
intro 4389
+ 103 18
= 4391 1
+ 593 5
= 4393 1
+ 3805 1
+ 739 1
+ 17 104
= 4396 4397
spec 3347 17 3348
spec 4398 1 4399
= 4393 13
spec 3226 5 3227
refl 19
law 4403
subst 4401 18 3805 4402 4404
subst 4394 4395 31 4400 4405
= 1 4393
+ 593 1
+ 103 25
= 4408 4409
= 3313 3825
all 4411
spec 23 17 385
spec 4412 5 4413
spec 4410 1 4414
subst 4407 19 20 4415 4404
subst 4392 19 31 4406 4416
gen 4417
gen 4418
gen 4419
mp 35 4390 4420
intro 4421
+ 17 13
+ 126 17
= 1 4424
spec 4412 1 4413
spec 3346 5 4426
refl 26
law 4428
subst 4425 26 4423 4427 4429
= 4391 104
refl 20
law 4432
subst 4431 8 13 3139 4433
subst 4392 4423 26 4430 4434
subst 4394 20 26 4435 4415
gen 4436
gen 4437
gen 4438
mp 30 4422 4439
intro 4440
+ 18 184
+ 17 3105
= 4442 4443
imp 21 4444
all 4445
+ 8 0
+ 5 2872
= 4447 4448
ind 21
+ 18 0
= 4451 1
= 18 25
= 1 2874
refl 2872
law 4455
subst 4454 2872 1 2878 4456
refl 8
law 4458
subst 4453 1 2872 4457 4459
add0 8
law 4461
subst 4452 8 4448 4460 4462
mp 4449 4450 4463
+ 593 6
= 4465 1
s 19
s 4393
= 4468 1
s 20
s 4391
= 4471 1
+ 17 9
+ 103 1046
= 4474 104
= 1 3119
subst 4476 3105 9 4141 3187
refl 4473
law 4478
subst 4475 9 3105 4477 4479
= 1 4474
addS 17 8
law 4482
subst 4481 4473 4470 4483 4479
subst 4472 4473 4443 4480 4484
= 4468 184
refl 4467
law 4487
subst 4486 19 20 385 4488
subst 4469 4470 4443 4485 4489
addS 18 1
law 4491
subst 4466 4467 4443 4490 4492
intro 4493
gen 4494
mp 4446 4464 4495
gen 4496
gen 4497
mp 24 4441 4498
intro 4499
+ 184 5
= 3105 4501
imp 14 4502
all 4503
= 2872 2
ind 14
+ 0 5
= 1 4507
refl 2
law 4509
subst 4508 2 1 4000 4510
subst 3978 1 2 4511 2878
mp 4505 4506 4512
= 1046 1
s 13
+ 6 17
= 1 4516
spec 11 1 385
spec 10 5 4518
refl 4501
law 4520
subst 4517 4501 4515 4519 4521
= 1046 184
refl 9
law 4524
subst 4523 8 13 385 4525
subst 4514 4515 4501 4522 4526
subst 3120 9 4501 4527 4141
intro 4528
gen 4529
mp 4504 4513 4530
gen 4531
mp 16 4500 4532
intro 4533
+ 6 184
s 3105
= 4535 4536
imp 10 4537
all 4538
+ 184 0
= 4540 2873
ind 10
+ 6 0
= 4543 1
subst 3058 1 2872 4457 3081
add0 184
law 4546
subst 4544 184 2873 4545 4547
mp 4541 4542 4548
+ 159 6
= 4550 1
s 7
s 3121
= 4553 1
s 9
s 1046
= 4556 184
refl 4555
law 4558
subst 4557 9 3105 4477 4559
= 4553 184
refl 4552
law 4562
subst 4561 7 9 385 4563
subst 4554 4555 4536 4560 4564
addS 6 1
law 4566
subst 4551 4552 4536 4565 4567
intro 4568
gen 4569
mp 4539 4549 4570
gen 4571
mp 12 4534 4572
intro 4573
+ 0 184
= 4575 184
imp 3 4576
all 4577
+ 0 0
= 4579 0
ind 3
add0 0
law 4582
mp 4580 4581 4583
+ 0 6
= 4585 1
s 2
s 4507
= 4588 184
refl 4587
law 4590
subst 4589 2 1 385 4591
addS 0 1
law 4593
subst 4586 4587 184 4592 4594
intro 4595
gen 4596
mp 4578 4584 4597
mp 4 4574 4598"
run_cmd KummerCarryMeta.Checked.install ``target ``certificate `KummerCarryReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ KummerCarryKernel.Derives .pa [] target :=
  (KummerCarryKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : KummerCarryKernel.Env) : KummerCarryKernel.Holds ρ target :=
  KummerCarryKernel.accept_sound verified ρ
theorem paConsistent : ¬ KummerCarryKernel.Derives .pa [] .bot := KummerCarryKernel.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 * n5) + n6) = (((n0 * n1) + n3) + ((n0 * n2) + n4))) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (n3 + n4)) + n7) = n0) → False)) → False) → (n5 = (n1 + n2))) → ((((∀ n7 : Nat, (((n0 + n7) = (n3 + n4)) → False)) → False) → (n5 = ((n1 + n2) + (Nat.succ 0)))) → False)) → False)))))))))))) :=
  KummerCarryKernel.export_negative verified KummerCarryKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 * n5) + n6) = (((n0 * n1) + n3) + ((n0 * n2) + n4))) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ (n3 + n4)) + n7) = n0)) → (n5 = (n1 + n2))) ∧ ((∃ n7 : Nat, ((n0 + n7) = (n3 + n4))) → (n5 = ((n1 + n2) + (Nat.succ 0)))))))))))))))) :=
  KummerCarryKernel.export_correct verified KummerCarryKernel.emptyEnv em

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
end KummerCarryReplay
