-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact KummerDigitReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace KummerDigitKernel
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

end KummerDigitKernel



namespace KummerDigitKernel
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

end KummerDigitKernel



namespace KummerDigitKernel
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

end KummerDigitKernel



namespace KummerDigitKernel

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

end KummerDigitKernel



namespace KummerDigitKernel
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

end KummerDigitKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace KummerDigitKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``KummerDigitKernel.Term.var
  | "z" => some ``KummerDigitKernel.Term.zero
  | "s" => some ``KummerDigitKernel.Term.succ
  | "+" => some ``KummerDigitKernel.Term.add
  | "*" => some ``KummerDigitKernel.Term.mul
  | "bot" => some ``KummerDigitKernel.Form.bot
  | "=" => some ``KummerDigitKernel.Form.eq
  | "in" => some ``KummerDigitKernel.Form.mem
  | "imp" => some ``KummerDigitKernel.Form.imp
  | "all" => some ``KummerDigitKernel.Form.allN
  | "allS" => some ``KummerDigitKernel.Form.allS
  | "refl" => some ``KummerDigitKernel.Law.refl
  | "inj" => some ``KummerDigitKernel.Law.injective
  | "nz" => some ``KummerDigitKernel.Law.nonzero
  | "add0" => some ``KummerDigitKernel.Law.addZero
  | "addS" => some ``KummerDigitKernel.Law.addSucc
  | "mul0" => some ``KummerDigitKernel.Law.mulZero
  | "mulS" => some ``KummerDigitKernel.Law.mulSucc
  | "?" => some ``KummerDigitKernel.Proof.hole
  | "hyp" => some ``KummerDigitKernel.Proof.hyp
  | "law" => some ``KummerDigitKernel.Proof.law
  | "intro" => some ``KummerDigitKernel.Proof.intro
  | "mp" => some ``KummerDigitKernel.Proof.app
  | "dne" => some ``KummerDigitKernel.Proof.dne
  | "gen" => some ``KummerDigitKernel.Proof.genN
  | "genS" => some ``KummerDigitKernel.Proof.genS
  | "spec" => some ``KummerDigitKernel.Proof.specN
  | "specS" => some ``KummerDigitKernel.Proof.specS
  | "subst" => some ``KummerDigitKernel.Proof.subst
  | "ind" => some ``KummerDigitKernel.Proof.ind
  | "comp" => some ``KummerDigitKernel.Proof.comp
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

end KummerDigitKernel.Export



namespace KummerDigitMeta.Direct
open KummerDigitKernel Lean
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
  | term (t : KummerDigitKernel.Term)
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

def termM : KummerDigitKernel.Term → M Expr
  | .var n => do aM ``KummerDigitKernel.Term.var #[← natM n]
  | .zero => cM ``KummerDigitKernel.Term.zero
  | .succ x => do aM ``KummerDigitKernel.Term.succ #[← termM x]
  | .add x y => do aM ``KummerDigitKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``KummerDigitKernel.Term.mul #[← termM x,← termM y]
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

end KummerDigitMeta.Direct

open KummerDigitKernel Lean
namespace KummerDigitMeta.Checked
open KummerDigitMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (KummerDigitKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : KummerDigitKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : KummerDigitKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end KummerDigitMeta.Checked

namespace KummerDigitMeta.Checked
open KummerDigitKernel Lean Direct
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
end KummerDigitMeta.Checked



namespace KummerDigitReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : KummerDigitKernel.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n9
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n10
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
v n8
v n7
s 28
= 27 29
v n6
+ 28 31
s 32
+ 33 3
= 34 31
imp 35 7
all 36
imp 37 7
= 11 0
imp 38 39
+ 31 3
= 41 32
imp 42 7
all 43
imp 44 7
v n3
+ 5 46
+ 13 5
= 47 48
* 1 11
s 50
= 4 51
imp 52 7
all 53
imp 54 7
v n2
* 3 51
+ 57 1
= 56 58
imp 59 7
all 60
imp 61 7
imp 62 7
imp 55 63
imp 64 7
s 56
+ 66 3
v n15
v n14
+ 68 69
= 67 70
imp 71 7
all 72
imp 73 7
s 11
+ 75 3
* 66 46
s 77
= 76 78
imp 79 7
all 80
imp 81 7
v n4
* 3 78
+ 84 11
= 83 85
imp 86 7
all 87
imp 88 7
imp 89 7
imp 82 90
imp 91 7
* 66 11
s 93
+ 94 3
s 66
* 96 46
s 97
= 95 98
imp 99 7
all 100
imp 101 7
* 3 98
+ 103 93
= 83 104
imp 105 7
all 106
imp 107 7
imp 108 7
imp 102 109
imp 110 7
imp 92 111
imp 74 112
all 113
all 114
v n5
s 116
+ 117 3
v n13
v n12
+ 119 120
s 121
* 122 11
s 123
= 118 124
imp 125 7
all 126
imp 127 7
* 3 124
+ 129 116
= 56 130
imp 131 7
all 132
imp 133 7
imp 134 7
imp 128 135
imp 136 7
imp 137 7
imp 115 138
imp 139 7
imp 140 7
imp 65 141
imp 142 7
imp 143 7
all 144
imp 145 7
imp 146 7
all 147
imp 148 7
= 67 69
imp 150 7
all 151
imp 152 7
imp 153 112
all 154
all 155
s 83
+ 157 3
s 120
* 159 11
s 160
= 158 161
imp 162 7
all 163
imp 164 7
* 3 161
+ 166 83
= 56 167
imp 168 7
all 169
imp 170 7
imp 171 7
imp 165 172
imp 173 7
imp 174 7
imp 156 175
imp 176 7
imp 177 7
imp 65 178
imp 179 7
imp 180 7
all 181
imp 182 7
imp 183 7
all 184
imp 185 7
= 67 27
imp 187 7
all 188
imp 189 7
imp 190 112
all 191
all 192
s 46
+ 194 3
s 31
* 196 11
s 197
= 195 198
imp 199 7
all 200
imp 201 7
* 3 198
+ 203 46
= 56 204
imp 205 7
all 206
imp 207 7
imp 208 7
imp 202 209
imp 210 7
imp 211 7
imp 193 212
imp 213 7
imp 214 7
imp 65 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 220 7
all 221
imp 222 7
* 12 116
= 224 56
imp 225 7
imp 223 226
imp 227 7
imp 228 7
imp 186 229
imp 230 7
imp 231 7
imp 149 232
imp 233 7
imp 234 7
imp 49 235
imp 236 7
imp 237 7
all 238
imp 239 7
imp 240 7
all 241
imp 242 7
imp 243 7
all 244
imp 245 7
imp 246 7
all 247
imp 248 7
imp 45 249
imp 250 7
imp 40 251
imp 252 7
+ 13 3
= 254 1
imp 255 7
all 256
imp 257 7
imp 258 39
= 56 0
imp 260 39
= 67 28
imp 262 7
all 263
imp 264 7
* 11 68
s 266
+ 267 3
= 268 98
imp 269 7
all 270
imp 271 7
+ 103 266
= 83 273
imp 274 7
all 275
imp 276 7
imp 277 7
imp 272 278
imp 279 7
imp 92 280
imp 265 281
all 282
all 283
* 117 11
s 285
= 195 286
imp 287 7
all 288
imp 289 7
* 3 286
+ 291 46
= 56 292
imp 293 7
all 294
imp 295 7
imp 296 7
imp 290 297
imp 298 7
imp 299 7
imp 284 300
imp 301 7
imp 302 7
imp 65 303
imp 304 7
imp 305 7
all 306
imp 307 7
imp 308 7
all 309
imp 310 7
* 3 11
= 312 46
imp 313 7
imp 311 314
imp 315 7
imp 316 7
all 317
imp 318 7
= 4 13
imp 320 7
all 321
imp 322 7
imp 260 7
* 13 3
= 325 11
imp 326 7
all 327
imp 328 7
imp 329 7
imp 324 330
imp 323 331
imp 332 7
imp 319 333
imp 334 7
imp 335 7
imp 261 336
imp 337 7
imp 338 7
imp 259 339
imp 340 7
imp 341 7
all 342
imp 343 7
imp 26 344
imp 26 7
= 3 0
imp 346 347
imp 348 7
imp 345 349
imp 350 7
+ 159 3
* 1 46
s 353
= 352 354
imp 355 7
all 356
imp 357 7
* 3 354
+ 359 120
= 83 360
imp 361 7
all 362
imp 363 7
imp 364 7
imp 358 365
imp 366 7
+ 1 3
= 368 51
imp 369 7
all 370
imp 371 7
+ 57 0
= 56 373
imp 374 7
all 375
imp 376 7
imp 377 7
imp 372 378
imp 379 7
* 117 46
s 381
= 368 382
imp 383 7
all 384
imp 385 7
* 3 382
+ 387 0
= 83 388
imp 389 7
all 390
imp 391 7
imp 392 7
imp 386 393
imp 394 7
s 13
+ 396 3
= 397 286
imp 398 7
all 399
imp 400 7
+ 291 13
= 56 402
imp 403 7
all 404
imp 405 7
imp 406 7
imp 401 407
imp 408 7
= 195 27
imp 410 7
all 411
imp 412 7
* 194 31
s 414
= 67 415
imp 416 7
all 417
imp 418 7
* 3 415
+ 420 56
= 28 421
imp 422 7
all 423
imp 424 7
imp 425 7
imp 419 426
imp 427 7
* 194 83
s 429
= 76 430
imp 431 7
all 432
imp 433 7
* 3 430
+ 435 11
= 116 436
imp 437 7
all 438
imp 439 7
imp 440 7
imp 434 441
imp 442 7
v n19
= 76 444
imp 445 7
all 446
imp 447 7
v n18
* 449 11
+ 450 3
= 451 46
imp 452 7
imp 448 453
imp 454 7
s 117
* 456 27
s 457
= 67 458
imp 459 7
all 460
imp 461 7
* 3 458
+ 463 56
= 5 464
imp 465 7
all 466
imp 467 7
imp 468 7
imp 462 469
imp 470 7
+ 46 11
s 472
+ 473 3
* 456 31
s 475
= 474 476
imp 477 7
all 478
imp 479 7
* 3 476
+ 481 472
= 28 482
imp 483 7
all 484
imp 485 7
imp 486 7
imp 480 487
imp 488 7
imp 489 7
imp 471 490
imp 491 7
imp 492 7
imp 455 493
imp 494 7
imp 495 7
all 496
imp 497 7
imp 498 7
all 499
imp 500 7
imp 443 501
imp 428 502
imp 413 503
all 504
all 505
all 506
imp 507 7
imp 409 508
imp 509 7
imp 510 7
imp 395 511
imp 512 7
imp 513 7
imp 380 514
imp 515 7
imp 516 7
imp 367 517
imp 518 7
imp 519 7
all 520
imp 521 7
imp 522 7
all 523
imp 524 7
imp 525 7
all 526
imp 527 7
imp 528 7
all 529
imp 530 7
imp 531 7
all 532
imp 533 7
v n11
s 535
+ 536 3
= 537 354
imp 538 7
all 539
imp 540 7
+ 359 535
= 83 542
imp 543 7
all 544
imp 545 7
imp 546 7
imp 541 547
imp 548 7
s 5
+ 550 3
= 551 286
imp 552 7
all 553
imp 554 7
+ 291 5
= 56 556
imp 557 7
all 558
imp 559 7
imp 560 7
imp 555 561
imp 562 7
imp 563 508
imp 564 7
imp 565 7
imp 395 566
imp 567 7
imp 568 7
imp 380 569
imp 570 7
imp 571 7
imp 549 572
imp 573 7
imp 574 7
all 575
imp 576 7
imp 577 7
all 578
imp 579 7
imp 580 7
all 581
imp 582 7
imp 583 7
all 584
imp 585 7
imp 586 7
all 587
imp 588 7
+ 120 535
s 590
+ 591 3
= 592 354
imp 593 7
all 594
imp 595 7
+ 359 590
= 83 597
imp 598 7
all 599
imp 600 7
imp 601 7
imp 596 602
imp 603 7
s 27
+ 605 3
= 606 286
imp 607 7
all 608
imp 609 7
+ 291 27
= 56 611
imp 612 7
all 613
imp 614 7
imp 615 7
imp 610 616
imp 617 7
imp 618 508
imp 619 7
imp 620 7
imp 395 621
imp 622 7
imp 623 7
imp 380 624
imp 625 7
imp 626 7
imp 604 627
imp 628 7
imp 629 7
all 630
imp 631 7
imp 632 7
all 633
imp 634 7
imp 635 7
all 636
imp 637 7
imp 638 7
all 639
imp 640 7
imp 641 7
all 642
imp 643 7
* 28 3
+ 645 56
+ 83 46
= 646 647
imp 644 648
imp 589 649
imp 534 650
imp 351 651
imp 253 652
imp 30 653
imp 26 654
all 655
all 656
all 657
all 658
all 659
all 660
all 661
all 662
all 663"
noncomputable def certificate : KummerDigitKernel.Proof :=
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
* 183 5
s 282
+ 283 1
s 183
* 285 127
s 286
= 284 287
imp 288 89
all 289
imp 290 89
* 1 287
+ 292 282
= 142 293
imp 294 89
all 295
imp 296 89
imp 297 89
imp 291 298
imp 299 89
imp 281 300
imp 266 301
all 302
all 303
imp 262 89
imp 304 305
imp 306 89
imp 307 89
imp 262 308
imp 309 89
imp 310 89
all 311
imp 312 89
imp 313 89
all 314
imp 315 89
+ 51 1
= 317 6
imp 318 89
all 319
imp 320 89
all 321
= 317 17
imp 323 89
all 324
imp 325 89
= 317 5
imp 327 89
all 328
imp 329 89
= 317 69
imp 331 89
all 332
imp 333 89
imp 330 334
imp 326 335
all 336
all 337
* 127 1
= 339 17
imp 340 89
all 341
imp 342 89
= 339 69
imp 344 89
all 345
imp 346 89
imp 343 347
all 348
all 349
all 350
imp 188 123
all 352
all 353
= 25 69
imp 355 89
all 356
imp 357 89
imp 330 358
all 359
all 360
= 8 127
imp 362 89
all 363
imp 364 89
= 59 17
imp 366 89
all 367
imp 368 89
imp 365 369
imp 330 370
all 371
imp 136 89
imp 372 373
imp 374 89
imp 375 89
imp 330 376
imp 377 89
imp 378 89
all 379
imp 380 89
all 381
all 382
s 127
= 7 384
imp 385 89
all 386
imp 387 89
* 384 1
+ 389 5
= 390 17
imp 391 89
all 392
imp 393 89
imp 394 89
imp 388 395
imp 396 89
imp 397 89
all 398
imp 399 89
all 400
all 401
* 268 1
+ 403 5
= 404 142
imp 405 89
all 406
imp 407 89
imp 408 89
imp 272 409
imp 410 89
imp 411 281
all 412
all 413
all 414
all 415
imp 281 89
all 417
imp 418 89
all 419
all 420
all 421
imp 330 212
all 423
* 5 5
* 5 425
s 426
= 58 427
imp 428 89
all 429
imp 430 89
imp 330 431
all 432
* 127 17
* 434 59
* 163 70
= 435 436
all 437
all 438
all 439
all 440
= 317 142
imp 442 89
all 443
imp 444 89
= 8 142
imp 446 89
all 447
imp 448 89
v n5
= 59 450
imp 451 89
all 452
imp 453 89
imp 449 454
imp 330 455
all 456
= 25 127
imp 458 89
all 459
imp 460 89
= 7 17
imp 462 89
all 463
imp 464 89
* 183 450
s 466
* 467 5
* 384 450
s 469
* 470 1
s 471
= 468 472
imp 473 89
all 474
imp 475 89
imp 476 89
all 477
imp 478 89
imp 465 479
imp 461 480
imp 457 481
imp 445 482
all 483
all 484
all 485
all 486
s 70
* 5 488
+ 489 1
* 17 490
s 491
s 69
* 493 488
= 492 494
all 495
all 496
all 497
= 59 127
imp 499 89
all 500
imp 501 89
imp 219 502
imp 330 503
all 504
= 7 127
imp 506 89
all 507
imp 508 89
* 6 142
s 510
* 511 1
* 384 142
s 513
* 514 17
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 509 520
all 521
imp 522 89
all 523
imp 524 89
imp 505 525
imp 326 526
all 527
all 528
s 389
+ 434 5
* 530 531
+ 17 532
* 1 531
+ 534 17
* 535 384
+ 536 5
= 533 537
all 538
all 539
all 540
all 541
= 184 514
imp 543 89
all 544
imp 545 89
* 1 514
+ 547 17
= 450 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
* 514 1
= 556 5
imp 557 89
all 558
imp 559 89
+ 450 5
= 561 548
imp 562 89
all 563
imp 564 89
imp 565 89
imp 546 566
imp 567 89
imp 560 568
imp 555 569
all 570
all 571
all 572
all 573
all 574
= 317 127
imp 576 89
all 577
imp 578 89
= 59 142
imp 580 89
all 581
imp 582 89
imp 365 583
imp 330 584
all 585
= 5 548
imp 587 89
all 588
imp 589 89
imp 590 89
imp 546 591
imp 592 89
= 184 450
imp 594 89
all 595
imp 596 89
v n6
* 183 598
s 599
= 7 600
imp 601 89
all 602
imp 603 89
v n7
* 1 600
+ 606 5
= 605 607
imp 608 89
all 609
imp 610 89
imp 611 89
imp 604 612
imp 613 89
= 127 607
imp 615 89
all 616
imp 617 89
imp 618 89
imp 604 619
imp 620 89
imp 614 621
imp 597 622
all 623
all 624
imp 625 89
imp 593 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 365 631
imp 586 632
imp 579 633
all 634
all 635
all 636
all 637
imp 281 449
all 639
all 640
all 641
all 642
imp 215 465
all 644
all 645
s 142
+ 647 1
s 450
= 648 649
imp 650 89
all 651
imp 652 89
* 647 5
+ 654 127
= 655 450
* 647 1
+ 657 17
= 658 450
imp 659 219
imp 656 660
imp 653 661
all 662
all 663
all 664
all 665
all 666
all 667
= 184 384
imp 669 89
all 670
imp 671 89
+ 389 17
= 673 142
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
= 390 142
imp 681 89
all 682
imp 683 89
imp 684 89
imp 388 685
imp 686 89
imp 687 119
imp 680 688
all 689
all 690
all 691
all 692
imp 281 411
all 694
all 695
all 696
all 697
= 7 514
imp 699 89
all 700
imp 701 89
+ 547 5
= 450 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
imp 710 119
imp 555 711
all 712
all 713
all 714
all 715
all 716
= 143 5
imp 718 89
all 719
imp 720 89
* 183 142
s 722
= 7 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 5
= 127 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
imp 614 736
imp 597 737
all 738
all 739
imp 740 89
all 741
imp 742 89
imp 721 743
imp 372 744
imp 330 745
all 746
all 747
all 748
all 749
+ 384 1
s 654
= 751 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 127
= 17 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
= 184 598
imp 766 89
all 767
imp 768 89
* 183 605
s 770
= 7 771
imp 772 89
all 773
imp 774 89
v n8
* 1 771
+ 777 5
= 776 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 775 783
imp 784 89
imp 785 281
imp 769 786
all 787
all 788
imp 789 89
imp 765 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
all 798
all 799
all 800
all 801
* 183 776
s 803
= 7 804
imp 805 89
all 806
imp 807 89
v n9
* 1 804
+ 810 5
= 809 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 808 816
imp 817 89
imp 818 614
imp 597 819
all 820
all 821
= 184 127
imp 823 89
all 824
imp 825 89
= 450 729
imp 827 89
all 828
imp 829 89
imp 830 89
imp 727 831
imp 832 89
imp 833 614
imp 826 834
imp 822 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
imp 769 301
all 844
all 845
imp 765 89
imp 846 847
imp 848 89
imp 849 89
imp 262 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
s 598
= 184 859
imp 860 89
all 861
imp 862 89
imp 863 301
all 864
all 865
* 647 127
s 867
+ 868 1
s 647
* 870 5
s 871
= 869 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 867
= 17 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
imp 885 89
imp 866 886
imp 887 89
imp 888 89
imp 262 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 858 897
all 898
all 899
imp 858 89
all 901
imp 902 89
all 903
* 5 450
s 905
+ 906 1
= 907 287
imp 908 89
all 909
imp 910 89
+ 292 905
= 142 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 911 917
imp 918 89
imp 281 919
imp 266 920
all 921
all 922
imp 923 305
imp 924 89
imp 925 89
imp 262 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
all 934
= 648 127
imp 936 89
all 937
imp 938 89
s 161
+ 940 1
= 941 163
imp 942 89
all 943
imp 944 89
imp 123 945
imp 326 946
imp 939 947
all 948
all 949
all 950
all 951
* 5 605
s 953
+ 954 1
= 955 287
imp 956 89
all 957
imp 958 89
+ 292 953
= 142 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 281 967
imp 769 968
all 969
all 970
imp 971 847
imp 972 89
imp 973 89
imp 262 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 863 968
all 983
all 984
* 127 450
s 986
+ 987 1
= 988 872
imp 989 89
all 990
imp 991 89
+ 877 986
= 17 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 992 998
imp 999 89
imp 1000 89
imp 985 1001
imp 1002 89
imp 1003 89
imp 262 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 982 1012
all 1013
all 1014
all 1015
= 143 51
imp 1017 89
all 1018
imp 1019 89
= 5 0
imp 1020 1021
= 17 0
imp 1023 1021
= 184 605
imp 1025 89
all 1026
imp 1027 89
* 5 809
s 1029
+ 1030 1
= 1031 287
imp 1032 89
all 1033
imp 1034 89
+ 292 1029
= 142 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1035 1041
imp 1042 89
imp 281 1043
imp 1028 1044
all 1045
all 1046
* 649 5
s 1048
= 751 1049
imp 1050 89
all 1051
imp 1052 89
* 1 1049
+ 1054 127
= 17 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1053 1060
imp 1061 89
imp 1062 89
imp 1047 1063
imp 1064 89
imp 1065 89
imp 262 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
= 64 127
imp 1075 89
imp 1074 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
= 247 142
imp 1082 89
all 1083
imp 1084 89
imp 1023 89
* 142 1
= 1087 5
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1086 1092
imp 1085 1093
imp 1094 89
imp 1081 1095
imp 1096 89
imp 1097 89
imp 1024 1098
imp 1099 89
imp 1100 89
imp 1022 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
all 1109
all 1110
= 247 17
imp 1112 89
all 1113
imp 1114 89
= 1 51
imp 1116 89
= 1 17
imp 1117 1118
imp 502 1119
all 1120
imp 1121 89
imp 1115 1122
imp 1123 89
= 128 51
imp 1125 89
all 1126
imp 1127 89
imp 1128 1021
= 127 0
imp 1130 1021
* 5 776
s 1132
+ 1133 1
= 1134 287
imp 1135 89
all 1136
imp 1137 89
+ 292 1132
= 142 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 281 1146
imp 1028 1147
all 1148
all 1149
imp 1150 1063
imp 1151 89
imp 1152 89
imp 262 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
= 64 142
imp 1162 89
imp 1161 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
= 247 127
imp 1169 89
all 1170
imp 1171 89
imp 1130 89
= 339 5
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1173 1178
imp 1172 1179
imp 1180 89
imp 1168 1181
imp 1182 89
imp 1183 89
imp 1131 1184
imp 1185 89
imp 1186 89
imp 1129 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1124 1192
imp 1124 89
imp 1194 206
imp 1195 89
imp 1193 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
all 1201
all 1202
= 184 776
imp 1204 89
all 1205
imp 1206 89
imp 1207 301
all 1208
all 1209
* 859 5
s 1211
= 751 1212
imp 1213 89
all 1214
imp 1215 89
* 1 1212
+ 1217 127
= 17 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1216 1223
imp 1224 89
imp 1225 89
imp 1210 1226
imp 1227 89
imp 1228 89
imp 262 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
= 1 127
imp 1117 1238
imp 583 1239
all 1240
imp 1241 89
imp 1172 1242
imp 1243 89
imp 1020 1023
imp 1021 1023
imp 1207 1044
all 1247
all 1248
imp 1249 1226
imp 1250 89
imp 1251 89
imp 262 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
= 64 17
imp 1261 89
imp 1260 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1021 89
imp 1268 1092
imp 1085 1269
imp 1270 89
imp 1267 1271
imp 1272 89
imp 1273 89
imp 1246 1274
imp 1275 89
imp 1276 89
imp 1245 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1244 1282
imp 1244 89
imp 1284 1021
imp 1285 89
imp 1283 1286
imp 1287 89
imp 1288 89
imp 1237 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
all 1297
all 1298
= 751 249
imp 1300 89
all 1301
imp 1302 89
+ 254 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1303 1309
imp 1310 89
imp 1311 89
imp 304 1312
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
imp 1323 1116
all 1324
= 751 872
imp 1326 89
all 1327
imp 1328 89
+ 877 127
= 17 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 866 1338
imp 1339 89
imp 1340 89
imp 262 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1028 301
all 1350
all 1351
imp 1352 1063
imp 1353 89
imp 1354 89
imp 262 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
* 183 1
= 5 1364
imp 1365 89
imp 1363 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1349 1371
all 1372
all 1373
= 648 1049
imp 1375 89
all 1376
imp 1377 89
+ 1054 142
= 17 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1378 1384
imp 1385 89
imp 1386 89
imp 1352 1387
imp 1388 89
imp 1389 89
imp 262 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1363 119
imp 1398 1399
all 1400
all 1401
all 1402
s 605
+ 1404 1
= 1405 598
imp 1406 89
all 1407
imp 1408 89
= 142 0
imp 1409 1410
+ 598 1
= 1412 605
imp 1413 89
all 1414
imp 1415 89
+ 809 127
v n10
= 1417 1418
v n15
= 184 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 301
all 1425
all 1426
+ 649 1
v n13
s 1429
* 1430 5
s 1431
= 1428 1432
imp 1433 89
all 1434
imp 1435 89
* 1 1432
+ 1437 450
= 17 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1436 1443
imp 1444 89
imp 1445 89
imp 1427 1446
imp 1447 89
imp 1448 89
imp 262 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
v n14
= 184 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 301
all 1463
all 1464
v n12
s 1466
* 1467 5
s 1468
= 648 1469
imp 1470 89
all 1471
imp 1472 89
* 1 1469
+ 1474 142
= 17 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1473 1480
imp 1481 89
imp 1482 89
imp 1465 1483
imp 1484 89
imp 1485 89
imp 262 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
* 59 776
= 1495 17
imp 1496 89
imp 1237 1497
imp 1498 89
imp 1499 89
imp 1494 1500
imp 1501 89
imp 1502 89
imp 1457 1503
imp 1504 89
imp 1505 89
imp 1419 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1416 1520
imp 1521 89
imp 1411 1522
imp 1523 89
+ 450 127
= 1525 598
v n11
= 184 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 301
all 1532
all 1533
s 809
* 1535 5
s 1536
= 1428 1537
imp 1538 89
all 1539
imp 1540 89
* 1 1537
+ 1542 450
= 17 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1541 1548
imp 1549 89
imp 1550 89
imp 1534 1551
imp 1552 89
imp 1553 89
imp 262 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
= 184 1418
imp 1563 89
all 1564
imp 1565 89
imp 1566 301
all 1567
all 1568
s 776
* 1570 5
s 1571
= 648 1572
imp 1573 89
all 1574
imp 1575 89
* 1 1572
+ 1577 142
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1576 1583
imp 1584 89
imp 1585 89
imp 1569 1586
imp 1587 89
imp 1588 89
imp 262 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
* 59 142
= 1598 17
imp 1237 1599
imp 1597 1600
imp 1562 1601
imp 1526 1602
imp 1524 1603
all 1604
all 1605
all 1606
all 1607
all 1608
all 1609
all 1610
+ 598 450
s 1612
+ 1613 1
= 1614 450
imp 1615 89
all 1616
imp 1617 89
imp 1618 1130
+ 450 1
= 1620 1612
imp 1621 89
all 1622
imp 1623 89
+ 776 127
+ 809 776
= 1625 1626
+ 1458 1429
= 184 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 301
all 1633
all 1634
+ 1466 1527
s 1636
* 1637 5
s 1638
= 1428 1639
imp 1640 89
all 1641
imp 1642 89
* 1 1639
+ 1644 450
= 17 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1643 1650
imp 1651 89
imp 1652 89
imp 1635 1653
imp 1654 89
imp 1655 89
imp 262 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
= 184 1429
imp 1665 89
all 1666
imp 1667 89
imp 1668 301
all 1669
all 1670
s 1527
* 1672 5
s 1673
= 648 1674
imp 1675 89
all 1676
imp 1677 89
* 1 1674
+ 1679 142
= 17 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1678 1685
imp 1686 89
imp 1687 89
imp 1671 1688
imp 1689 89
imp 1690 89
imp 262 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
* 59 605
= 1700 17
imp 1701 89
imp 1237 1702
imp 1703 89
imp 1704 89
imp 1699 1705
imp 1706 89
imp 1707 89
imp 1664 1708
imp 1709 89
imp 1710 89
imp 1627 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1624 1725
imp 1726 89
imp 1619 1727
imp 1728 89
= 1428 1572
imp 1730 89
all 1731
imp 1732 89
+ 1577 450
= 17 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1733 1739
imp 1740 89
imp 1741 89
imp 1569 1742
imp 1743 89
imp 1744 89
imp 262 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
= 184 809
imp 1754 89
all 1755
imp 1756 89
imp 1757 301
all 1758
all 1759
* 1404 5
s 1761
= 648 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 142
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1760 1776
imp 1777 89
imp 1778 89
imp 262 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
+ 1418 809
= 184 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 301
all 1793
all 1794
+ 776 605
s 1796
* 1797 5
s 1798
= 751 1799
imp 1800 89
all 1801
imp 1802 89
* 1 1799
+ 1804 127
= 17 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1803 1810
imp 1811 89
imp 1812 89
imp 1795 1813
imp 1814 89
imp 1815 89
imp 262 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
* 434 5
= 1825 1
imp 1824 1826
imp 1787 1827
imp 1753 1828
imp 1729 1829
all 1830
all 1831
all 1832
all 1833
all 1834
all 1835
imp 982 89
all 1837
imp 1838 89
all 1839
all 1840
= 70 5
imp 1842 89
all 1843
imp 1844 89
imp 1845 1177
imp 343 1846
all 1847
all 1848
all 1849
* 5 598
s 1851
+ 1852 1
= 1853 287
imp 1854 89
all 1855
imp 1856 89
+ 292 1851
= 142 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1857 1863
imp 1864 89
imp 281 1865
imp 266 1866
all 1867
all 1868
imp 1869 1312
imp 1870 89
imp 1871 89
imp 262 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 1116
all 1881
all 1882
imp 985 1338
imp 1884 89
imp 1885 89
imp 262 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
* 1 127
= 5 1895
imp 1896 89
imp 1161 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1894 1902
all 1903
all 1904
all 1905
imp 1150 1387
imp 1907 89
imp 1908 89
imp 262 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1161 119
imp 1917 1918
all 1919
all 1920
all 1921
all 1922
imp 769 1044
all 1924
all 1925
imp 1926 847
imp 1927 89
imp 1928 89
imp 262 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
+ 776 598
= 184 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 1044
all 1943
all 1944
* 450 127
s 1946
+ 1947 1
+ 598 142
s 1949
* 1950 5
s 1951
= 1948 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 1946
= 17 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
imp 1965 89
imp 1945 1966
imp 1967 89
imp 1968 89
imp 262 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1937 1977
all 1978
all 1979
imp 982 1980
all 1981
all 1982
all 1983
= 648 1212
imp 1985 89
all 1986
imp 1987 89
+ 1217 142
= 17 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1988 1994
imp 1995 89
imp 1996 89
imp 1249 1997
imp 1998 89
imp 1999 89
imp 262 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 1074 1845
imp 2008 2009
imp 147 2010
all 2011
all 2012
all 2013
all 2014
all 2015
* 434 1
= 2017 163
imp 2018 89
all 2019
imp 2020 89
imp 2021 1845
imp 1086 2022
all 2023
all 2024
all 2025
= 247 450
imp 2027 89
all 2028
imp 2029 89
* 5 1418
s 2031
+ 2032 1
= 2033 287
imp 2034 89
all 2035
imp 2036 89
+ 292 2031
= 142 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2037 2043
imp 2044 89
imp 281 2045
imp 1028 2046
all 2047
all 2048
imp 2049 1063
imp 2050 89
imp 2051 89
imp 262 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 1075
all 2061
* 450 1
= 2063 5
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 1757 2046
all 2069
all 2070
= 751 1762
imp 2072 89
all 2073
imp 2074 89
+ 1767 127
= 17 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 2083 89
imp 2071 2084
imp 2085 89
imp 2086 89
imp 262 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 583
all 2096
= 143 17
imp 2098 89
all 2099
imp 2100 89
imp 2097 2101
imp 2101 2097
imp 2103 89
imp 2102 2104
imp 2105 89
imp 2068 2106
imp 2062 2107
imp 1086 2108
imp 2030 2109
all 2110
all 2111
all 2112
all 2113
all 2114
= 1620 51
imp 2116 89
all 2117
imp 2118 89
imp 2119 1023
imp 1130 1023
imp 1207 2046
all 2122
all 2123
imp 2124 1226
imp 2125 89
imp 2126 89
imp 262 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
* 1 17
= 2136 142
imp 2137 89
imp 2135 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
= 2063 17
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 1173 2148
imp 2030 2149
imp 2150 89
imp 2143 2151
imp 2152 89
imp 2153 89
imp 2121 2154
imp 2155 89
imp 2156 89
imp 2120 2157
imp 2158 89
imp 1074 1075
imp 2159 2160
all 2161
all 2162
all 2163
all 2164
all 2165
all 2160
imp 1103 2167
all 2168
all 2169
all 2170
all 2171
imp 1103 1094
all 2173
all 2174
all 2175
all 2176
imp 1074 583
all 2178
imp 1103 2179
all 2180
all 2181
all 2182
all 2183
= 0 0
imp 2185 1021
= 64 0
imp 2187 89
imp 1161 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2185 89
imp 2194 1178
imp 1172 2195
imp 2196 89
imp 2193 2197
imp 2198 89
imp 2199 89
imp 2186 2200
imp 2201 89
imp 2202 89
imp 1129 2203
imp 2204 89
imp 2205 1021
all 2206
all 2207
all 2208
imp 1103 1022
all 2210
all 2211
all 2212
all 2213
= 1412 51
imp 2215 89
all 2216
imp 2217 89
imp 2218 1130
imp 1410 1130
* 5 1527
s 2221
+ 2222 1
= 2223 287
imp 2224 89
all 2225
imp 2226 89
+ 292 2221
= 142 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2227 2233
imp 2234 89
imp 281 2235
imp 1757 2236
all 2237
all 2238
imp 2239 2084
imp 2240 89
imp 2241 89
imp 262 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
= 1895 450
imp 2251 89
imp 2250 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
= 247 598
imp 2258 89
all 2259
imp 2260 89
imp 1410 89
* 598 1
= 2263 127
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2261 2269
imp 2270 89
imp 2257 2271
imp 2272 89
imp 2273 89
imp 2220 2274
imp 2275 89
imp 2276 89
imp 2219 2277
imp 2278 89
imp 2218 1021
imp 1410 1021
imp 1028 2236
all 2282
all 2283
imp 2284 1063
imp 2285 89
imp 2286 89
imp 262 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
= 64 450
imp 2296 89
imp 2295 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
= 2263 5
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2262 2307
imp 2261 2308
imp 2309 89
imp 2302 2310
imp 2311 89
imp 2312 89
imp 2281 2313
imp 2314 89
imp 2315 89
imp 2280 2316
imp 2317 89
= 127 5
imp 2318 2319
imp 2279 2320
all 2321
all 2322
all 2323
all 2324
all 2325
all 2326
imp 2318 89
all 2328
imp 2329 89
imp 2330 1118
all 2331
imp 1103 2332
all 2333
all 2334
all 2335
all 2336
imp 231 89
all 2338
imp 2339 89
imp 2340 206
all 2341
imp 369 369
imp 102 2343
all 2344
imp 2345 89
imp 92 2346
imp 2347 89
imp 2348 89
imp 102 2349
imp 2350 89
all 2351
+ 69 1
= 2353 127
imp 2354 89
imp 509 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 330 2363
all 2364
all 2365
imp 1023 1238
+ 339 5
= 2368 142
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 509 2373
imp 2374 89
imp 579 2375
imp 2376 89
imp 2367 2377
imp 2378 89
imp 2357 2379
all 2380
all 2381
all 2382
all 2383
imp 1021 1118
+ 70 5
= 2386 127
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 465 2391
imp 2392 89
imp 326 2393
imp 2394 89
imp 2385 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
all 2400
all 2401
imp 502 369
imp 583 2403
all 2404
imp 2405 89
imp 369 2406
imp 2407 89
imp 2408 89
imp 502 2409
imp 2410 89
imp 583 369
imp 502 2412
all 2413
imp 2414 89
imp 502 2415
imp 2416 89
imp 2417 89
imp 369 2418
imp 2419 89
imp 2411 2420
all 2421
all 2422
all 2423
= 339 18
imp 2425 89
all 2426
imp 2427 89
imp 2428 1177
imp 343 2429
all 2430
all 2431
all 2432
imp 2428 343
imp 1177 2434
all 2435
all 2436
all 2437
+ 17 163
+ 0 339
= 2439 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 1845
all 2448
all 2449
* 450 5
+ 142 2451
+ 127 2063
= 2452 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
+ 127 2451
+ 17 2063
= 2461 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
= 2452 2462
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2469 2476
imp 2460 2477
all 2478
all 2479
all 2480
all 2481
* 142 5
+ 127 2483
+ 17 1087
= 2484 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
+ 17 2483
+ 127 1087
= 2493 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2492 2501
all 2502
all 2503
all 2504
= 1087 127
imp 2506 89
all 2507
imp 2508 89
imp 2492 2469
imp 2509 2510
all 2511
all 2512
all 2513
all 2514
imp 1845 2447
all 2516
all 2517
imp 454 369
imp 583 2519
all 2520
imp 2521 89
imp 583 2522
imp 2523 89
imp 2524 89
imp 502 2525
imp 2526 89
imp 502 2519
all 2528
imp 2529 89
imp 583 2530
imp 2531 89
imp 2532 89
imp 369 2533
imp 2534 89
imp 2527 2535
imp 2460 2536
all 2537
all 2538
all 2539
all 2540
= 7 142
imp 2542 89
all 2543
imp 2544 89
+ 434 1
= 2546 142
imp 2547 89
imp 2545 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 579 2553
imp 2554 89
imp 1024 2555
imp 2556 89
imp 2357 2557
all 2558
all 2559
all 2560
all 2561
imp 1021 206
imp 326 2360
imp 2564 89
imp 2563 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
all 2570
all 2571
= 751 450
imp 2573 89
all 2574
imp 2575 89
* 142 127
+ 2577 17
= 2578 450
imp 2579 89
imp 2576 2580
imp 2581 89
= 7 450
imp 2583 89
all 2584
imp 2585 89
+ 2483 1
= 2587 450
imp 2588 89
imp 2586 2589
imp 2590 89
= 17 1
imp 2592 89
imp 2319 2593
imp 2594 89
imp 2591 2595
imp 2582 2596
all 2597
all 2598
all 2599
all 2600
all 2601
all 2602
imp 2379 2357
imp 2557 2604
imp 579 2605
all 2606
all 2607
all 2608
all 2609
imp 2379 2354
imp 2557 2611
all 2612
all 2613
all 2614
all 2615
+ 142 339
= 2439 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2397 2624
all 2625
all 2626
all 2627
= 5 17
imp 1130 2629
= 184 142
imp 2631 89
all 2632
imp 2633 89
+ 1087 17
= 2635 127
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2634 2640
imp 2641 89
imp 445 2642
imp 2643 89
imp 2630 2644
imp 2645 89
imp 454 2412
all 2647
imp 2648 89
imp 502 2649
imp 2650 89
imp 2651 89
imp 583 2652
imp 2653 89
imp 2535 2654
imp 2646 2655
all 2656
all 2657
all 2658
all 2659
imp 2411 89
all 2661
imp 2662 89
imp 461 2663
all 2664
all 2665
all 2666
all 2663
all 2668
imp 1845 2021
all 2670
all 2671
all 2672
= 339 450
imp 2674 89
all 2675
imp 2676 89
= 339 142
imp 2678 89
all 2679
imp 2680 89
= 59 598
imp 2682 89
all 2683
imp 2684 89
imp 454 583
imp 2685 2686
all 2687
imp 2688 89
imp 2681 2689
imp 2690 89
imp 2691 89
imp 2677 2692
imp 2693 89
* 17 450
= 59 2695
imp 2696 89
all 2697
imp 2698 89
* 17 142
= 59 2700
imp 2701 89
all 2702
imp 2703 89
* 17 127
= 59 2705
imp 2706 89
all 2707
imp 2708 89
imp 2704 2709
imp 2699 2710
imp 2694 2711
all 2712
all 2713
all 2714
all 2715
all 2716
imp 119 1845
all 2718
all 2719
imp 369 1116
imp 502 2721
all 2722
= 55 17
imp 2724 89
all 2725
imp 2726 89
= 59 51
imp 2728 89
all 2729
imp 2730 89
imp 369 2731
imp 502 2732
all 2733
imp 2734 89
imp 97 2735
imp 2736 89
imp 2737 89
imp 2727 2738
imp 2739 89
imp 2723 2740
all 2741
all 2742
imp 502 1116
imp 369 2744
all 2745
= 59 434
imp 2747 89
all 2748
imp 2749 89
imp 2750 502
imp 502 2750
imp 2752 89
imp 2751 2753
imp 2754 89
imp 2746 2755
all 2756
all 2757
all 2758
imp 583 1116
imp 369 2760
all 2761
imp 2750 369
imp 369 2750
imp 2764 89
imp 2763 2765
imp 2766 89
imp 2762 2767
all 2768
all 2769
all 2770
imp 343 89
imp 347 89
imp 1178 2773
imp 2772 2774
imp 1244 2775
all 2776
all 2777
all 2778
= 247 605
imp 2780 89
all 2781
imp 2782 89
= 59 776
imp 2784 89
all 2785
imp 2786 89
= 1 605
imp 1117 2788
imp 2787 2789
all 2790
imp 2791 89
imp 2783 2792
imp 2793 89
= 450 0
imp 2795 89
+ 605 1
= 2797 51
imp 2798 89
all 2799
imp 2800 89
imp 2801 1130
imp 2795 1130
* 5 1466
s 2804
+ 2805 1
= 2806 287
imp 2807 89
all 2808
imp 2809 89
+ 292 2804
= 142 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2810 2816
imp 2817 89
imp 281 2818
imp 1757 2819
all 2820
all 2821
imp 2822 2084
imp 2823 89
imp 2824 89
imp 262 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
= 2136 598
imp 2834 89
imp 2833 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
* 605 1
= 2841 17
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2796 2846
imp 2783 2847
imp 2848 89
imp 2840 2849
imp 2850 89
imp 2851 89
imp 2803 2852
imp 2853 89
imp 2854 89
imp 2802 2855
imp 2856 89
imp 2801 1023
imp 1410 1023
imp 1207 2819
all 2860
all 2861
imp 2862 1226
imp 2863 89
imp 2864 89
imp 262 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 2297
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
= 2841 5
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2262 2883
imp 2783 2884
imp 2885 89
imp 2878 2886
imp 2887 89
imp 2888 89
imp 2859 2889
imp 2890 89
imp 2891 89
imp 2858 2892
imp 2893 89
+ 127 17
= 2895 0
imp 2801 2896
* 450 142
= 2898 0
imp 2899 2896
= 184 1626
imp 2901 89
all 2902
imp 2903 89
imp 2904 2819
all 2905
all 2906
+ 605 598
s 2908
* 2909 5
s 2910
= 751 2911
imp 2912 89
all 2913
imp 2914 89
* 1 2911
+ 2916 127
= 17 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2915 2922
imp 2923 89
imp 2924 89
imp 2907 2925
imp 2926 89
imp 2927 89
imp 262 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
* 1 69
* 598 450
= 2937 2938
imp 2939 89
imp 2936 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2899 89
= 2841 69
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2946 2951
imp 2783 2952
imp 2953 89
imp 2945 2954
imp 2955 89
imp 2956 89
imp 2900 2957
imp 2958 89
imp 2959 89
imp 2897 2960
imp 2961 89
imp 2894 2962
imp 2857 2963
imp 2262 2964
imp 2796 2965
imp 2794 2966
all 2967
all 2968
all 2969
all 2970
all 2971
all 2972
all 2973
imp 2899 1130
= 64 2938
imp 2976 89
imp 2833 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2946 2883
imp 2783 2983
imp 2984 89
imp 2982 2985
imp 2986 89
imp 2987 89
imp 2975 2988
imp 2989 89
imp 2990 89
imp 2802 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2795 1023
= 64 598
imp 2998 89
imp 2873 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2796 2883
imp 2783 3005
imp 3006 89
imp 3004 3007
imp 3008 89
imp 3009 89
imp 2997 3010
imp 3011 89
imp 3012 89
imp 2858 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 2801 1021
imp 1028 2819
all 3020
all 3021
imp 3022 1063
imp 3023 89
imp 3024 89
imp 262 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 2297
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 2886
imp 3039 89
imp 3040 89
imp 2281 3041
imp 3042 89
imp 3043 89
imp 3019 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
= 17 8
imp 3049 3050
imp 3018 3051
imp 2996 3052
all 3053
all 3054
all 3055
imp 207 3056
imp 1268 3057
imp 1244 3058
all 3059
all 3060
all 3061
= 59 605
imp 3063 89
all 3064
imp 3065 89
= 1 598
imp 1117 3067
imp 3066 3068
all 3069
imp 3070 89
imp 2261 3071
imp 3072 89
imp 3073 2996
imp 3073 89
imp 3075 1023
imp 3076 89
imp 3074 3077
imp 3078 89
imp 3073 3018
imp 3075 1021
imp 3081 89
imp 3080 3082
imp 3083 89
imp 3073 3049
imp 3075 206
imp 3086 89
imp 3085 3087
imp 3088 89
imp 3089 3050
imp 3084 3090
imp 3079 3091
all 3092
all 3093
all 3094
imp 207 3095
imp 1268 3096
all 3097
all 3098
all 3099
imp 858 330
all 3101
all 3102
= 751 17
imp 3104 89
all 3105
imp 3106 89
imp 3107 206
imp 1599 89
imp 1237 3109
imp 3110 89
imp 3111 89
imp 1597 3112
imp 3113 89
imp 3114 89
imp 1562 3115
imp 3116 89
imp 3117 89
imp 1526 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 461 3132
imp 3133 89
imp 3108 3134
imp 3135 89
imp 3136 330
imp 461 3137
all 3138
all 3139
all 3140
imp 2135 1163
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 1173 2068
imp 2030 3147
imp 3148 89
imp 3146 3149
imp 3150 89
imp 3151 89
imp 2121 3152
imp 3153 89
imp 3154 89
imp 2120 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 2119 1021
imp 2060 1163
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 3149
imp 3167 89
imp 3168 89
imp 1131 3169
imp 3170 89
imp 3171 89
imp 3161 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 119
imp 3160 3178
all 3179
all 3180
all 3181
all 3182
imp 1260 2297
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 2262 1092
imp 1085 3189
imp 3190 89
imp 3188 3191
imp 3192 89
imp 3193 89
imp 2859 3194
imp 3195 89
imp 3196 89
imp 1245 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 1244 3202
imp 3203 1286
imp 3204 89
imp 1074 2297
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 3191
imp 3211 89
imp 3212 89
imp 2281 3213
imp 3214 89
imp 3215 89
imp 1022 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 1244 3221
imp 1284 206
imp 3223 89
imp 3222 3224
imp 3225 89
imp 3226 119
imp 3205 3227
all 3228
all 3229
all 3230
all 3231
imp 1760 2084
imp 3233 89
imp 3234 89
imp 262 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
= 1 142
imp 1117 3244
imp 454 3245
all 3246
imp 3247 89
imp 1085 3248
imp 3249 89
imp 2119 1130
imp 1021 1130
imp 2095 1262
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 1268 2068
imp 2030 3258
imp 3259 89
imp 3257 3260
imp 3261 89
imp 3262 89
imp 3252 3263
imp 3264 89
imp 3265 89
imp 3251 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3250 3271
imp 3250 89
imp 3273 1023
imp 3274 89
imp 3272 3275
imp 3276 89
imp 3277 89
imp 3243 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 2135 1262
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 3260
imp 3289 89
imp 3290 89
imp 1246 3291
imp 3292 89
imp 3293 89
imp 2120 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3250 3299
imp 3273 1021
imp 3301 89
imp 3300 3302
imp 3303 89
imp 3304 89
imp 3243 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 119
imp 3283 3311
all 3312
all 3313
all 3314
all 3315
= 809 1570
* 809 17
+ 3318 5
= 450 3319
= 127 42
* 776 598
+ 450 3322
+ 3323 142
* 776 127
+ 605 3325
= 3324 3326
+ 17 3322
+ 142 5
+ 3328 3329
* 776 1
+ 605 3331
= 3330 3332
imp 3327 3333
imp 3321 3334
imp 3320 3335
imp 3317 3336
all 3337
all 3338
all 3339
all 3340
all 3341
all 3342
all 3343
all 3344
all 3345
all 3346
= 751 1572
imp 3348 89
all 3349
imp 3350 89
+ 1577 127
= 17 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3351 3357
imp 3358 89
imp 3359 89
imp 1569 3360
imp 3361 89
imp 3362 89
imp 262 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
= 1 450
imp 1117 3372
imp 2685 3373
all 3374
imp 3375 89
imp 2030 3376
imp 3377 89
imp 2218 1410
imp 1021 1410
imp 1566 2236
all 3381
all 3382
imp 3383 3360
imp 3384 89
imp 3385 89
imp 262 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 1262
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 1268 2307
imp 2261 3400
imp 3401 89
imp 3399 3402
imp 3403 89
imp 3404 89
imp 3380 3405
imp 3406 89
imp 3407 89
imp 3379 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3378 3413
imp 3378 89
imp 3415 1130
imp 3416 89
imp 3414 3417
imp 3418 89
imp 3419 89
imp 3371 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
s 1418
= 184 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 301
all 3431
all 3432
s 1570
* 3434 5
s 3435
= 751 3436
imp 3437 89
all 3438
imp 3439 89
* 1 3436
+ 3441 127
= 17 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3440 3447
imp 3448 89
imp 3449 89
imp 3433 3450
imp 3451 89
imp 3452 89
imp 262 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 2250 1262
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 3402
imp 3467 89
imp 3468 89
imp 3252 3469
imp 3470 89
imp 3471 89
imp 2219 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3378 3477
imp 3415 1023
imp 3479 89
imp 3478 3480
imp 3481 89
imp 3482 89
imp 3461 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
= 649 0
imp 3489 1021
= 64 859
imp 3491 89
imp 2060 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3489 89
imp 3498 2068
imp 2030 3499
imp 3500 89
imp 3497 3501
imp 3502 89
imp 3503 89
imp 3490 3504
imp 3505 89
imp 3506 89
imp 3161 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3250 3512
imp 3273 206
imp 3514 89
imp 3513 3515
imp 3516 89
= 5 25
imp 3517 3518
imp 3488 3519
imp 3425 3520
all 3521
all 3522
all 3523
all 3524
all 3525
imp 1845 89
imp 1106 206
all 3528
imp 3527 3529
all 3530
all 3531
imp 369 89
imp 1198 206
all 3534
imp 3533 3535
all 3536
all 3537
imp 207 123
imp 1845 3539
all 3540
all 3541
= 2578 0
imp 3543 1021
+ 2898 127
= 64 3545
imp 3546 89
imp 2060 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3543 89
imp 3553 2068
imp 2030 3554
imp 3555 89
imp 3552 3556
imp 3557 89
imp 3558 89
imp 3544 3559
imp 3560 89
imp 3561 89
imp 3161 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3250 3567
imp 3568 3515
imp 3569 89
imp 3570 206
all 3571
imp 509 3572
imp 330 3573
all 3574
all 3575
all 3576
* 1418 809
+ 3578 776
= 184 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 301
all 3584
all 3585
* 776 605
+ 3587 598
s 3588
* 3589 5
s 3590
= 751 3591
imp 3592 89
all 3593
imp 3594 89
* 1 3591
+ 3596 127
= 17 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3595 3602
imp 3603 89
imp 3604 89
imp 3586 3605
imp 3606 89
imp 3607 89
imp 262 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 2833 1262
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 1268 2883
imp 2783 3622
imp 3623 89
imp 3621 3624
imp 3625 89
imp 3626 89
imp 3252 3627
imp 3628 89
imp 3629 89
imp 2802 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3073 3635
imp 3636 3077
imp 3637 89
imp 3638 89
imp 3616 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
= 184 3578
imp 3645 89
all 3646
imp 3647 89
imp 3648 301
all 3649
all 3650
s 3587
* 3652 5
s 3653
= 751 3654
imp 3655 89
all 3656
imp 3657 89
* 1 3654
+ 3659 127
= 17 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3658 3665
imp 3666 89
imp 3667 89
imp 3651 3668
imp 3669 89
imp 3670 89
imp 262 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 2873 1262
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 3624
imp 3685 89
imp 3686 89
imp 1246 3687
imp 3688 89
imp 3689 89
imp 2858 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3073 3695
imp 3696 3082
imp 3697 89
imp 3698 89
imp 3679 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 119
imp 3644 3705
all 3706
all 3707
imp 509 3708
all 3709
all 3710
all 3711
imp 982 330
all 3713
all 3714
imp 330 3715
all 3716
imp 769 2046
all 3718
all 3719
imp 3720 847
imp 3721 89
imp 3722 89
imp 262 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
= 150 0
imp 2218 3732
* 1 142
= 3734 0
imp 3735 3732
+ 809 605
= 184 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 2236
all 3742
all 3743
+ 605 450
s 3745
* 3746 5
s 3747
= 751 3748
imp 3749 89
all 3750
imp 3751 89
* 1 3748
+ 3753 127
= 17 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
imp 3761 89
imp 3744 3762
imp 3763 89
imp 3764 89
imp 262 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
= 1895 905
imp 3774 89
imp 3773 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3735 89
imp 3781 2268
imp 2261 3782
imp 3783 89
imp 3780 3784
imp 3785 89
imp 3786 89
imp 3736 3787
imp 3788 89
imp 3789 89
imp 3733 3790
imp 3791 89
imp 3731 3792
imp 2279 3793
imp 2262 3794
imp 2261 3795
all 3796
all 3797
all 3798
all 3799
all 3800
all 3801
= 1428 1212
imp 3803 89
all 3804
imp 3805 89
+ 1217 450
= 17 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3806 3812
imp 3813 89
imp 3814 89
imp 2124 3815
imp 3816 89
imp 3817 89
imp 262 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
= 986 0
imp 3827 1023
* 142 598
= 64 3829
imp 3830 89
imp 2873 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3827 89
imp 3837 2883
imp 2783 3838
imp 3839 89
imp 3836 3840
imp 3841 89
imp 3842 89
imp 3828 3843
imp 3844 89
imp 3845 89
imp 2858 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 2795 1021
imp 3033 2999
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 3007
imp 3858 89
imp 3859 89
imp 3852 3860
imp 3861 89
imp 3862 89
imp 3019 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
+ 1 127
= 5 3869
imp 3868 3870
imp 3851 3871
imp 3826 3872
all 3873
all 3874
all 3875
imp 1268 3876
imp 1172 3877
all 3878
all 3879
all 3880
= 184 51
imp 3882 89
all 3883
imp 3884 89
imp 3885 920
all 3886
all 3887
* 246 5
s 3889
= 751 3890
imp 3891 89
all 3892
imp 3893 89
* 1 3890
+ 3895 127
= 17 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3894 3901
imp 3902 89
imp 3903 89
imp 3888 3904
imp 3905 89
imp 3906 89
imp 262 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
all 3915
= 2577 0
imp 3917 1023
= 64 2898
imp 3919 89
imp 2135 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3917 89
imp 3926 2068
imp 2030 3927
imp 3928 89
imp 3925 3929
imp 3930 89
imp 3931 89
imp 3918 3932
imp 3933 89
imp 3934 89
imp 2120 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
+ 1 51
= 5 3941
imp 3177 3942
imp 3940 3943
all 3944
all 3945
imp 207 3946
imp 1115 3947
all 3948
all 3949
* 1418 1535
= 184 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 301
all 3956
all 3957
* 776 1404
s 3959
* 3960 5
s 3961
= 751 3962
imp 3963 89
all 3964
imp 3965 89
* 1 3962
+ 3967 127
= 17 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3966 3973
imp 3974 89
imp 3975 89
imp 3958 3976
imp 3977 89
imp 3978 89
imp 262 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 2801 1410
imp 1566 2819
all 3989
all 3990
imp 3991 3360
imp 3992 89
imp 3993 89
imp 262 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 1262
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 3624
imp 4008 89
imp 4009 89
imp 3380 4010
imp 4011 89
imp 4012 89
imp 3988 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 3073 4018
imp 3075 1130
imp 4020 89
imp 4019 4021
imp 4022 89
imp 4023 89
imp 3987 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 3679 3639
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
= 647 0
imp 4035 1021
= 64 649
imp 4037 89
imp 2295 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4035 89
imp 4044 2307
imp 2261 4045
imp 4046 89
imp 4043 4047
imp 4048 89
imp 4049 89
imp 4036 4050
imp 4051 89
imp 4052 89
imp 2280 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 3378 4058
imp 3415 206
imp 4060 89
imp 4059 4061
imp 4062 89
+ 8 51
= 17 4064
imp 4063 4065
imp 4034 4066
imp 4029 4067
all 4068
all 4069
all 4070
imp 1124 4071
all 4072
all 4073
= 247 5
imp 4075 89
all 4076
imp 4077 89
= 1 5
imp 1117 4079
imp 369 4080
all 4081
imp 4082 89
imp 4078 4083
imp 4084 89
* 809 776
= 184 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 301
all 4091
all 4092
* 605 598
s 4094
* 4095 5
s 4096
= 751 4097
imp 4098 89
all 4099
imp 4100 89
* 1 4097
+ 4102 127
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4101 4108
imp 4109 89
imp 4110 89
imp 4093 4111
imp 4112 89
imp 4113 89
imp 262 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 3483
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 2218 1023
imp 1207 2236
all 4129
all 4130
imp 4131 1226
imp 4132 89
imp 4133 89
imp 262 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 1262
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 3402
imp 4148 89
imp 4149 89
imp 1246 4150
imp 4151 89
imp 4152 89
imp 4128 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 3378 4158
imp 3415 1021
imp 4160 89
imp 4159 4161
imp 4162 89
imp 4163 89
imp 1237 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
= 5 42
imp 4169 4170
imp 4127 4171
all 4172
all 4173
all 4174
imp 4085 4175
all 4176
imp 1023 206
+ 163 1
= 4179 17
imp 4180 89
imp 2545 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 579 4186
imp 4187 89
imp 4178 4188
imp 4189 89
imp 3243 3639
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 1237 3699
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 4170
imp 4195 4201
all 4202
all 4203
imp 4190 4204
imp 1244 4205
all 4206
all 4207
all 4208
= 48 5
imp 4210 89
all 4211
imp 4212 89
imp 4213 206
all 4214
imp 369 119
imp 1845 4216
all 4217
all 4218
imp 2731 1116
all 4220
= 25 51
imp 4222 89
all 4223
imp 4224 89
imp 4225 3529
all 4226
all 4227
= 51 0
imp 4229 1021
= 64 51
imp 4231 89
imp 1161 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4229 89
imp 4238 1178
imp 1172 4239
imp 4240 89
imp 4237 4241
imp 4242 89
imp 4243 89
imp 4230 4244
imp 4245 89
imp 4246 89
imp 1129 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 206
all 4253
all 4254
imp 1124 4252
imp 4256 1196
imp 4257 89
imp 4258 206
all 4259
all 4260
imp 1323 1289
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 206
all 4267
all 4268
= 142 384
imp 1237 3639
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
+ 1570 1
* 51 127
s 4277
= 4276 4278
imp 4279 89
all 4280
imp 4281 89
* 1 4278
+ 4283 776
= 142 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4282 4289
imp 4290 89
= 317 249
imp 4292 89
all 4293
imp 4294 89
+ 254 0
= 17 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4295 4301
imp 4302 89
* 649 127
s 4304
= 317 4305
imp 4306 89
all 4307
imp 4308 89
* 1 4305
+ 4310 0
= 142 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4309 4316
imp 4317 89
+ 859 1
= 4319 1049
imp 4320 89
all 4321
imp 4322 89
+ 1054 598
= 17 4324
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 4323 4329
imp 4330 89
= 751 776
imp 4332 89
all 4333
imp 4334 89
* 384 598
s 4336
= 184 4337
imp 4338 89
all 4339
imp 4340 89
* 1 4337
+ 4342 17
= 605 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4341 4348
imp 4349 89
= 7 1420
imp 4351 89
all 4352
imp 4353 89
* 1458 5
+ 4355 1
= 4356 127
imp 4357 89
imp 4354 4358
imp 4359 89
s 649
* 4361 776
s 4362
= 184 4363
imp 4364 89
all 4365
imp 4366 89
* 1 4363
+ 4368 17
= 809 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4367 4374
imp 4375 89
s 150
+ 4377 1
* 4361 598
s 4379
= 4378 4380
imp 4381 89
all 4382
imp 4383 89
* 1 4380
+ 4385 150
= 605 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4384 4391
imp 4392 89
imp 4393 89
imp 4376 4394
imp 4395 89
imp 4396 89
imp 4360 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 710 4405
imp 4350 4406
imp 4335 4407
all 4408
all 4409
all 4410
imp 4411 89
imp 4331 4412
imp 4413 89
imp 4414 89
imp 4318 4415
imp 4416 89
imp 4417 89
imp 4303 4418
imp 4419 89
imp 4420 89
imp 4291 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 4180
imp 4275 4439
imp 4270 4440
imp 3378 4441
all 4442
all 4443
all 4444
all 4445
all 4446
= 751 1674
imp 4448 89
all 4449
imp 4450 89
+ 1679 127
= 17 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
imp 4459 89
imp 1671 4460
imp 4461 89
imp 4462 89
imp 262 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
= 247 1527
imp 4472 89
all 4473
imp 4474 89
= 59 1466
imp 4476 89
all 4477
imp 4478 89
= 1 1527
imp 1117 4480
imp 4479 4481
all 4482
imp 4483 89
imp 4475 4484
imp 4485 89
+ 1466 1
= 4487 51
imp 4488 89
all 4489
imp 4490 89
imp 4491 1023
v n17
* 5 4493
s 4494
+ 4495 1
= 4496 287
imp 4497 89
all 4498
imp 4499 89
+ 292 4494
= 142 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4500 4506
imp 4507 89
imp 281 4508
imp 1207 4509
all 4510
all 4511
imp 4512 1226
imp 4513 89
imp 4514 89
imp 262 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 1262
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
= 247 1466
imp 4529 89
all 4530
imp 4531 89
* 1466 1
= 4533 5
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 1268 4538
imp 4532 4539
imp 4540 89
imp 4528 4541
imp 4542 89
imp 4543 89
imp 1246 4544
imp 4545 89
imp 4546 89
imp 4492 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4486 4552
imp 4486 89
imp 4554 1021
imp 4555 89
imp 4553 4556
imp 4557 89
imp 4558 89
imp 4471 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
= 751 1469
imp 4567 89
all 4568
imp 4569 89
+ 1474 127
= 17 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4570 4576
imp 4577 89
imp 4578 89
imp 1465 4579
imp 4580 89
imp 4581 89
imp 262 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 1289
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
hyp
spec 1298 598 4599
spec 4598 776 4600
* 776 5
+ 4602 127
+ 450 142
= 4603 4604
= 59 1429
imp 4606 89
all 4607
imp 4608 89
= 1 1466
imp 1117 4610
imp 4609 4611
all 4612
imp 4613 89
imp 4532 4614
imp 4615 89
+ 1429 1
= 4617 51
imp 4618 89
all 4619
imp 4620 89
imp 4621 1023
v n18
* 5 4623
s 4624
+ 4625 1
= 4626 287
imp 4627 89
all 4628
imp 4629 89
+ 292 4624
= 142 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4630 4636
imp 4637 89
imp 281 4638
imp 1207 4639
all 4640
all 4641
imp 4642 1226
imp 4643 89
imp 4644 89
imp 262 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 1262
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
= 247 1429
imp 4659 89
all 4660
imp 4661 89
* 1429 1
= 4663 5
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 1268 4668
imp 4662 4669
imp 4670 89
imp 4658 4671
imp 4672 89
imp 4673 89
imp 1246 4674
imp 4675 89
imp 4676 89
imp 4622 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4616 4682
imp 4616 89
imp 4684 1021
imp 4685 89
imp 4683 4686
imp 4687 89
imp 4688 89
imp 4471 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
spec 4598 809 4600
+ 3318 142
= 4698 1612
+ 1420 1458
= 184 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 301
all 4705
all 4706
+ 1429 1466
s 4708
* 4709 5
s 4710
= 751 4711
imp 4712 89
all 4713
imp 4714 89
* 1 4711
+ 4716 127
= 17 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4715 4722
imp 4723 89
imp 4724 89
imp 4707 4725
imp 4726 89
imp 4727 89
imp 262 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
= 59 1458
imp 4737 89
all 4738
imp 4739 89
= 1 1429
imp 1117 4741
imp 4740 4742
all 4743
imp 4744 89
imp 4662 4745
imp 4746 89
+ 1458 1
= 4748 51
imp 4749 89
all 4750
imp 4751 89
imp 4752 1023
v n19
* 5 4754
s 4755
+ 4756 1
= 4757 287
imp 4758 89
all 4759
imp 4760 89
+ 292 4755
= 142 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4761 4767
imp 4768 89
imp 281 4769
imp 1207 4770
all 4771
all 4772
imp 4773 1226
imp 4774 89
imp 4775 89
imp 262 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 1262
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
= 247 1458
imp 4790 89
all 4791
imp 4792 89
* 1458 1
= 4794 5
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 1268 4799
imp 4793 4800
imp 4801 89
imp 4789 4802
imp 4803 89
imp 4804 89
imp 1246 4805
imp 4806 89
imp 4807 89
imp 4753 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4747 4813
imp 4747 89
imp 4815 1021
imp 4816 89
imp 4814 4817
imp 4818 89
imp 4819 89
imp 4736 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
v n16
+ 4828 1420
= 184 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 301
all 4834
all 4835
s 1628
* 4837 5
s 4838
= 751 4839
imp 4840 89
all 4841
imp 4842 89
* 1 4839
+ 4844 127
= 17 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4843 4850
imp 4851 89
imp 4852 89
imp 4836 4853
imp 4854 89
imp 4855 89
imp 262 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 1289
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
spec 1298 1796 4599
spec 4872 1418 4873
* 1418 127
+ 4875 450
= 4876 2908
= 751 1432
imp 4878 89
all 4879
imp 4880 89
+ 1437 127
= 17 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4881 4887
imp 4888 89
imp 4889 89
imp 1427 4890
imp 4891 89
imp 4892 89
imp 262 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4752 1410
imp 1566 4770
all 4903
all 4904
imp 4905 3360
imp 4906 89
imp 4907 89
imp 262 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 1262
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 4802
imp 4922 89
imp 4923 89
imp 3380 4924
imp 4925 89
imp 4926 89
imp 4902 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4747 4932
imp 4815 1130
imp 4934 89
imp 4933 4935
imp 4936 89
imp 4937 89
imp 4901 4938
imp 4939 89
imp 4940 89
all 4941
* 1527 142
+ 4943 598
= 4944 1796
= 59 1420
imp 4946 89
all 4947
imp 4948 89
= 1 1458
imp 1117 4950
imp 4949 4951
all 4952
imp 4953 89
imp 4793 4954
imp 4955 89
+ 1420 1
= 4957 51
imp 4958 89
all 4959
imp 4960 89
imp 4961 1410
v n20
* 5 4963
s 4964
+ 4965 1
= 4966 287
imp 4967 89
all 4968
imp 4969 89
+ 292 4964
= 142 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4970 4976
imp 4977 89
imp 281 4978
imp 1566 4979
all 4980
all 4981
imp 4982 3360
imp 4983 89
imp 4984 89
imp 262 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 1262
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
= 247 1420
imp 4999 89
all 5000
imp 5001 89
* 1420 1
= 5003 5
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 1268 5008
imp 5002 5009
imp 5010 89
imp 4998 5011
imp 5012 89
imp 5013 89
imp 3380 5014
imp 5015 89
imp 5016 89
imp 4962 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 4956 5022
imp 4956 89
imp 5024 1130
imp 5025 89
imp 5023 5026
imp 5027 89
imp 5028 89
imp 4901 5029
imp 5030 89
imp 5031 89
all 5032
* 1466 450
+ 5034 605
= 5035 1626
+ 4493 4828
= 184 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 301
all 5042
all 5043
s 4700
* 5045 5
s 5046
= 751 5047
imp 5048 89
all 5049
imp 5050 89
* 1 5047
+ 5052 127
= 17 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5051 5058
imp 5059 89
imp 5060 89
imp 5044 5061
imp 5062 89
imp 5063 89
imp 262 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
= 59 4828
imp 5073 89
all 5074
imp 5075 89
= 1 1420
imp 1117 5077
imp 5076 5078
all 5079
imp 5080 89
imp 5002 5081
imp 5082 89
+ 4828 1
= 5084 51
imp 5085 89
all 5086
imp 5087 89
imp 5088 1410
v n21
* 5 5090
s 5091
+ 5092 1
= 5093 287
imp 5094 89
all 5095
imp 5096 89
+ 292 5091
= 142 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5097 5103
imp 5104 89
imp 281 5105
imp 1566 5106
all 5107
all 5108
imp 5109 3360
imp 5110 89
imp 5111 89
imp 262 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 1262
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
= 247 4828
imp 5126 89
all 5127
imp 5128 89
* 4828 1
= 5130 5
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 1268 5135
imp 5129 5136
imp 5137 89
imp 5125 5138
imp 5139 89
imp 5140 89
imp 3380 5141
imp 5142 89
imp 5143 89
imp 5089 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5083 5149
imp 5083 89
imp 5151 1130
imp 5152 89
imp 5150 5153
imp 5154 89
imp 5155 89
imp 5072 5156
imp 5157 89
imp 5158 89
all 5159
* 1429 598
+ 5161 776
= 5162 1788
= 59 4493
imp 5164 89
all 5165
imp 5166 89
= 1 4828
imp 1117 5168
imp 5167 5169
all 5170
imp 5171 89
imp 5129 5172
imp 5173 89
+ 4493 1
= 5175 51
imp 5176 89
all 5177
imp 5178 89
imp 5179 1021
* 809 142
= 5181 0
imp 5182 1021
v n22
* 5 5184
s 5185
+ 5186 1
= 5187 287
imp 5188 89
all 5189
imp 5190 89
+ 292 5185
= 142 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5191 5197
imp 5198 89
imp 281 5199
imp 1028 5200
all 5201
all 5202
imp 5203 1063
imp 5204 89
imp 5205 89
imp 262 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
* 1418 450
= 64 5215
imp 5216 89
imp 5214 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
= 247 4493
imp 5223 89
all 5224
imp 5225 89
imp 5182 89
* 4493 1
= 5228 5
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 5227 5233
imp 5226 5234
imp 5235 89
imp 5222 5236
imp 5237 89
imp 5238 89
imp 5183 5239
imp 5240 89
imp 5241 89
imp 5180 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5174 5247
imp 5174 89
imp 5249 206
imp 5250 89
imp 5248 5251
imp 5252 89
imp 5253 89
all 5254
= 5215 0
imp 5256 1021
* 1527 598
= 64 5258
imp 5259 89
imp 1161 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5256 89
imp 5266 1178
imp 1172 5267
imp 5268 89
imp 5265 5269
imp 5270 89
imp 5271 89
imp 5257 5272
imp 5273 89
imp 5274 89
imp 1129 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 1124 5280
imp 5281 1196
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
* 605 17
spec 1202 5287 4599
spec 5286 1458 5288
* 1458 605
+ 5290 809
+ 1527 1418
= 5291 5292
imp 5179 2795
* 5181 127
= 5295 0
imp 5296 2795
imp 1531 5200
all 5298
all 5299
= 751 1537
imp 5301 89
all 5302
imp 5303 89
+ 1542 127
= 17 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5304 5310
imp 5311 89
imp 5312 89
imp 5300 5313
imp 5314 89
imp 5315 89
imp 262 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
* 5215 142
= 64 5325
imp 5326 89
imp 5324 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5296 89
imp 5333 5233
imp 5226 5334
imp 5335 89
imp 5332 5336
imp 5337 89
imp 5338 89
imp 5297 5339
imp 5340 89
imp 5341 89
imp 5294 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5174 5347
imp 5249 1410
imp 5349 89
imp 5348 5350
imp 5351 89
* 1458 598
* 1458 450
+ 5353 5354
+ 5291 5355
+ 5292 5355
= 5356 5357
* 1420 776
+ 5359 1418
+ 5360 1
+ 1636 1
= 5361 5362
= 5360 1636
imp 5363 5364
* 4828 809
+ 5366 1527
+ 5367 1
= 5368 8
= 5367 5
imp 5369 5370
all 5371
spec 40 5291 4599
spec 5372 5292 5373
spec 5365 5355 5374
* 1420 605
* 1420 598
+ 5376 5377
+ 5360 5378
= 5379 1
* 1458 142
+ 5381 809
* 1420 450
+ 5383 1418
= 5384 1
= 1628 1
+ 5353 1527
+ 5387 1466
+ 5376 1466
+ 5389 1429
= 5390 1
+ 5354 1418
+ 5387 5392
+ 5377 1527
+ 5389 5394
= 5395 1
* 450 1458
* 598 1458
+ 1418 1527
+ 5398 5399
+ 5397 5400
+ 1636 5378
= 1 5402
= 5402 1
+ 5397 5398
+ 5399 5405
+ 1527 1466
* 598 1420
* 605 1420
+ 5408 5409
+ 5407 5410
= 5411 1
+ 5398 1527
+ 5397 5413
+ 1418 5414
+ 5409 1466
+ 5408 5416
+ 1527 5417
= 5418 1
+ 1418 5413
+ 5397 5420
+ 1527 5416
+ 5408 5422
+ 5408 1
= 5423 5424
+ 5409 1
+ 1527 5426
+ 1527 1
+ 5409 5428
= 5427 5429
+ 1466 8
+ 5 4487
= 5431 5432
all 5433
spec 34 1418 4599
spec 5434 5398 5435
spec 5430 1527 5436
refl 5421
law 5438
subst 5425 5420 5400 5437 5439
+ 1527 5424
+ 5408 5428
= 5441 5442
spec 5434 5397 5435
spec 5443 5413 5444
subst 5419 5421 5401 5440 5445
+ 1527 5405
+ 1418 5447
+ 1466 5410
+ 1527 5449
= 5450 5428
= 5449 1
+ 1527 5398
+ 5397 5453
+ 1466 5409
+ 5408 5455
= 5456 5424
+ 1 1466
= 4487 5458
spec 15 1527 4599
spec 5459 5398 5460
refl 5454
law 5462
subst 5457 5453 5413 5461 5463
+ 1466 5424
+ 5408 4487
= 5465 5466
+ 1429 8
+ 5 4617
= 5468 5469
all 5470
spec 34 1527 4599
spec 5471 5397 5472
spec 5467 5398 5473
subst 5452 5454 5414 5464 5474
refl 5448
law 5476
subst 5451 5447 5414 5475 5477
+ 5407 1
+ 1527 4487
= 5479 5480
+ 1466 5
+ 5482 1
= 5483 5431
all 5484
spec 23 1418 4599
spec 5485 1527 5486
spec 5481 5405 5487
subst 5412 5448 5415 5478 5488
subst 5412 5415 5401 5446 5489
+ 5399 5355
+ 5407 5378
= 5492 5479
= 5378 1
+ 5398 5397
+ 1 5409
= 5426 5496
spec 15 5398 4599
spec 5497 5397 5498
+ 5398 5354
+ 5409 5377
= 5501 5426
* 1 1420
= 5003 5503
spec 66 1458 4599
spec 5504 450 5505
refl 5500
law 5507
subst 5502 5354 5397 5506 5508
+ 1 5377
= 5378 5510
spec 5504 598 5505
refl 5355
law 5513
subst 5511 5353 5398 5512 5514
subst 5494 5500 5495 5509 5515
subst 5494 5495 5405 5499 5516
refl 5491
law 5518
subst 5493 5355 5405 5517 5519
+ 1 5378
= 5402 5521
spec 5459 1418 5460
refl 5357
law 5524
subst 5522 5292 5399 5523 5525
subst 5404 5491 5406 5520 5526
subst 5404 5406 5401 5490 5527
subst 5403 5357 5401 5528 5525
+ 5397 1418
+ 5413 5530
+ 5408 1527
+ 5416 5532
= 5533 1
+ 5397 5399
+ 5398 5535
+ 5409 5424
+ 5408 5426
= 5537 5538
* 776 4828
+ 5540 8
+ 5540 1
+ 5 5542
= 5541 5543
all 5544
spec 34 5398 4599
spec 5545 5397 5546
spec 5539 5399 5547
+ 1527 5530
+ 5398 5549
+ 1466 5532
+ 5409 5551
= 5552 5426
= 5551 1
+ 5397 5292
+ 5408 1636
= 5556 5424
refl 5555
law 5558
subst 5557 5292 5399 5523 5559
spec 5467 1418 5473
subst 5554 5555 5535 5560 5561
refl 5550
law 5563
subst 5553 5549 5535 5562 5564
+ 5416 1
+ 5409 4487
= 5566 5567
+ 5540 5
+ 5569 1
= 5570 5541
all 5571
spec 23 5398 4599
spec 5572 1527 5573
spec 5568 5530 5574
subst 5534 5550 5536 5565 5575
subst 5534 5536 5401 5548 5576
+ 5413 5392
+ 5416 5394
= 5579 5566
+ 1 1527
= 5394 5581
refl 5392
law 5583
subst 5582 5354 5397 5506 5584
refl 5578
law 5586
subst 5580 5392 5530 5585 5587
+ 1 5394
= 5395 5589
= 5389 5458
refl 5387
law 5592
subst 5591 5353 5398 5512 5593
refl 5393
law 5595
subst 5590 5387 5413 5594 5596
subst 5396 5578 5531 5588 5597
subst 5396 5531 5401 5577 5598
subst 5396 5401 5357 5529 5599
+ 5389 1
= 5390 5601
= 1 5394
s 4623
+ 5604 1
= 5605 4278
imp 5606 89
all 5607
imp 5608 89
+ 4283 4623
= 142 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5609 5615
imp 5616 89
s 4828
+ 5618 1
= 5619 1049
imp 5620 89
all 5621
imp 5622 89
+ 1054 4828
= 17 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5623 5629
imp 5630 89
v n26
= 7 5632
imp 5633 89
all 5634
imp 5635 89
v n25
* 5637 5
+ 5638 1
= 5639 127
imp 5640 89
imp 5636 5641
imp 5642 89
imp 5643 4397
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 710 5651
imp 4350 5652
imp 4335 5653
all 5654
all 5655
all 5656
imp 5657 89
imp 5631 5658
imp 5659 89
imp 5660 89
imp 4318 5661
imp 5662 89
imp 5663 89
imp 4303 5664
imp 5665 89
imp 5666 89
imp 5617 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
= 184 4623
imp 5685 89
all 5686
imp 5687 89
imp 5688 301
all 5689
all 5690
* 5618 5
s 5692
= 751 5693
imp 5694 89
all 5695
imp 5696 89
* 1 5693
+ 5698 127
= 17 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 5697 5704
imp 5705 89
imp 5706 89
imp 5691 5707
imp 5708 89
imp 5709 89
imp 262 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
= 59 4623
imp 5719 89
all 5720
imp 5721 89
= 1 4493
imp 1117 5723
imp 5722 5724
all 5725
imp 5726 89
imp 5226 5727
imp 5728 89
+ 4623 1
= 5730 51
imp 5731 89
all 5732
imp 5733 89
= 605 0
imp 5734 5735
imp 1021 5735
v n23
* 5 5738
s 5739
+ 5740 1
= 5741 287
imp 5742 89
all 5743
imp 5744 89
+ 292 5739
= 142 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 5745 5751
imp 5752 89
imp 281 5753
imp 1668 5754
all 5755
all 5756
imp 5757 4460
imp 5758 89
imp 5759 89
imp 262 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 1262
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
= 247 4623
imp 5774 89
all 5775
imp 5776 89
* 4623 1
= 5778 5
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 1268 5783
imp 5777 5784
imp 5785 89
imp 5773 5786
imp 5787 89
imp 5788 89
imp 5737 5789
imp 5790 89
imp 5791 89
imp 5736 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5729 5797
imp 5729 89
= 598 0
imp 5799 5800
imp 5801 89
imp 5798 5802
imp 5803 89
imp 5804 89
imp 5718 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
s 1458
= 1420 5811
s 1420
= 4828 5813
= 184 4754
imp 5815 89
all 5816
imp 5817 89
imp 5818 301
all 5819
all 5820
s 4493
* 5822 5
s 5823
= 751 5824
imp 5825 89
all 5826
imp 5827 89
* 1 5824
+ 5829 127
= 17 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5828 5835
imp 5836 89
imp 5837 89
imp 5821 5838
imp 5839 89
imp 5840 89
imp 262 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
= 59 4754
imp 5850 89
all 5851
imp 5852 89
= 1 4623
imp 1117 5854
imp 5853 5855
all 5856
imp 5857 89
imp 5777 5858
imp 5859 89
+ 4754 1
= 5861 51
imp 5862 89
all 5863
imp 5864 89
= 776 0
imp 5865 5866
imp 1021 5866
v n24
* 5 5869
s 5870
+ 5871 1
= 5872 287
imp 5873 89
all 5874
imp 5875 89
+ 292 5870
= 142 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 5876 5882
imp 5883 89
imp 281 5884
imp 1462 5885
all 5886
all 5887
imp 5888 4579
imp 5889 89
imp 5890 89
imp 262 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 1262
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
= 247 4754
imp 5905 89
all 5906
imp 5907 89
* 4754 1
= 5909 5
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 1268 5914
imp 5908 5915
imp 5916 89
imp 5904 5917
imp 5918 89
imp 5919 89
imp 5868 5920
imp 5921 89
imp 5922 89
imp 5867 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5860 5928
imp 5860 89
imp 5930 5735
imp 5931 89
imp 5929 5932
imp 5933 89
imp 5934 89
imp 5849 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
s 4754
+ 5941 1
= 5942 4278
imp 5943 89
all 5944
imp 5945 89
+ 4283 4754
= 142 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5946 5952
imp 5953 89
v n27
= 7 5955
imp 5956 89
all 5957
imp 5958 89
* 5632 5
+ 5960 1
= 5961 127
imp 5962 89
imp 5959 5963
imp 5964 89
imp 5965 4397
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 710 5973
imp 4350 5974
imp 4335 5975
all 5976
all 5977
all 5978
imp 5979 89
imp 4331 5980
imp 5981 89
imp 5982 89
imp 4318 5983
imp 5984 89
imp 5985 89
imp 4303 5986
imp 5987 89
imp 5988 89
imp 5954 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
+ 5377 1
= 6007 1429
imp 6006 6008
imp 5940 6009
imp 5814 6010
imp 5729 6011
= 4493 5618
= 184 4963
imp 6014 89
all 6015
imp 6016 89
imp 6017 301
all 6018
all 6019
* 5604 5
s 6021
= 751 6022
imp 6023 89
all 6024
imp 6025 89
* 1 6022
+ 6027 127
= 17 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6026 6033
imp 6034 89
imp 6035 89
imp 6020 6036
imp 6037 89
imp 6038 89
imp 262 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
= 59 4963
imp 6048 89
all 6049
imp 6050 89
= 1 4754
imp 1117 6052
imp 6051 6053
all 6054
imp 6055 89
imp 5908 6056
imp 6057 89
+ 4963 1
= 6059 51
imp 6060 89
all 6061
imp 6062 89
imp 6063 1130
* 5 5637
s 6065
+ 6066 1
= 6067 287
imp 6068 89
all 6069
imp 6070 89
+ 292 6065
= 142 6072
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 6071 6077
imp 6078 89
imp 281 6079
imp 1757 6080
all 6081
all 6082
imp 6083 2084
imp 6084 89
imp 6085 89
imp 262 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 1262
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
= 247 4963
imp 6100 89
all 6101
imp 6102 89
* 4963 1
= 6104 5
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 1268 6109
imp 6103 6110
imp 6111 89
imp 6099 6112
imp 6113 89
imp 6114 89
imp 3252 6115
imp 6116 89
imp 6117 89
imp 6064 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6058 6123
imp 6058 89
imp 6125 1023
imp 6126 89
imp 6124 6127
imp 6128 89
imp 6129 89
imp 6047 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
s 4963
+ 6136 1
= 6137 4278
imp 6138 89
all 6139
imp 6140 89
+ 4283 4963
= 142 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6141 6147
imp 6148 89
v n28
= 7 6150
imp 6151 89
all 6152
imp 6153 89
* 5955 5
+ 6155 1
= 6156 127
imp 6157 89
imp 6154 6158
imp 6159 89
imp 6160 4397
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 710 6168
imp 4350 6169
imp 4335 6170
all 6171
all 6172
all 6173
imp 6174 89
imp 4331 6175
imp 6176 89
imp 6177 89
imp 4318 6178
imp 6179 89
imp 6180 89
imp 4303 6181
imp 6182 89
imp 6183 89
imp 6149 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
* 4828 5
+ 6202 1
= 6203 1458
imp 6201 6204
imp 6135 6205
imp 6013 6206
imp 5860 6207
all 6208
= 4623 5822
= 59 5090
imp 6211 89
all 6212
imp 6213 89
= 1 4963
imp 1117 6215
imp 6214 6216
all 6217
imp 6218 89
imp 6103 6219
imp 6220 89
+ 5090 1
= 6222 51
imp 6223 89
all 6224
imp 6225 89
imp 6226 1130
* 5 5632
s 6228
+ 6229 1
= 6230 287
imp 6231 89
all 6232
imp 6233 89
+ 292 6228
= 142 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6234 6240
imp 6241 89
imp 281 6242
imp 1757 6243
all 6244
all 6245
imp 6246 2084
imp 6247 89
imp 6248 89
imp 262 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 1262
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
= 247 5090
imp 6263 89
all 6264
imp 6265 89
* 5090 1
= 6267 5
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 1268 6272
imp 6266 6273
imp 6274 89
imp 6262 6275
imp 6276 89
imp 6277 89
imp 3252 6278
imp 6279 89
imp 6280 89
imp 6227 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6221 6286
imp 6221 89
imp 6288 1023
imp 6289 89
imp 6287 6290
imp 6291 89
imp 6292 89
imp 1237 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
v n29
= 7 6299
imp 6300 89
all 6301
imp 6302 89
* 6150 5
+ 6304 1
= 6305 127
imp 6306 89
imp 6303 6307
imp 6308 89
imp 6309 4397
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 710 6317
imp 4350 6318
imp 4335 6319
all 6320
all 6321
all 6322
imp 6323 89
imp 4331 6324
imp 6325 89
imp 6326 89
imp 4318 6327
imp 6328 89
imp 6329 89
imp 4303 6330
imp 6331 89
imp 6332 89
imp 4291 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
* 4493 5
+ 6351 1
= 6352 17
imp 6350 6353
imp 6298 6354
imp 6210 6355
imp 6058 6356
all 6357
all 6358
= 4754 384
= 59 5184
imp 6361 89
all 6362
imp 6363 89
= 1 5090
imp 1117 6365
imp 6364 6366
all 6367
imp 6368 89
imp 6266 6369
imp 6370 89
+ 5184 1
= 6372 51
imp 6373 89
all 6374
imp 6375 89
imp 6376 1130
* 5 5955
s 6378
+ 6379 1
= 6380 287
imp 6381 89
all 6382
imp 6383 89
+ 292 6378
= 142 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6384 6390
imp 6391 89
imp 281 6392
imp 1757 6393
all 6394
all 6395
imp 6396 2084
imp 6397 89
imp 6398 89
imp 262 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 1262
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
= 247 5184
imp 6413 89
all 6414
imp 6415 89
* 5184 1
= 6417 5
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 1268 6422
imp 6416 6423
imp 6424 89
imp 6412 6425
imp 6426 89
imp 6427 89
imp 3252 6428
imp 6429 89
imp 6430 89
imp 6377 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6371 6436
imp 6371 89
imp 6438 1023
imp 6439 89
imp 6437 6440
imp 6441 89
imp 6442 89
imp 1237 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
v n30
= 7 6449
imp 6450 89
all 6451
imp 6452 89
* 6299 5
+ 6454 1
= 6455 127
imp 6456 89
imp 6453 6457
imp 6458 89
imp 6459 4397
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 710 6467
imp 4350 6468
imp 4335 6469
all 6470
all 6471
all 6472
imp 6473 89
imp 4331 6474
imp 6475 89
imp 6476 89
imp 4318 6477
imp 6478 89
imp 6479 89
imp 4303 6480
imp 6481 89
imp 6482 89
imp 4291 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 4180
imp 6448 6501
imp 6360 6502
imp 6221 6503
all 6504
all 6505
all 6506
spec 4446 1420 4599
spec 6507 1458 6508
spec 6359 1466 6509
spec 6209 450 6510
spec 6012 1418 6511
mp 5174 6512 4599
mp 5812 6513 4599
mp 5810 6514 4599
mp 5684 6515 4599
subst 5603 5392 1466 6516 5584
refl 5388
law 6518
subst 5602 1466 5392 6517 6519
subst 5391 5393 5357 5600 6520
+ 1 1429
= 1628 6522
= 1 5389
+ 5822 1
= 6525 1049
imp 6526 89
all 6527
imp 6528 89
+ 1054 4493
= 17 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6529 6535
imp 6536 89
imp 6537 5658
imp 6538 89
imp 6539 89
imp 4318 6540
imp 6541 89
imp 6542 89
imp 4303 6543
imp 6544 89
imp 6545 89
imp 5954 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 5734 5866
imp 1462 5754
all 6565
all 6566
imp 6567 4579
imp 6568 89
imp 6569 89
imp 262 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 1262
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 5786
imp 6584 89
imp 6585 89
imp 5868 6586
imp 6587 89
imp 6588 89
imp 6564 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 5729 6594
imp 5799 5735
imp 6596 89
imp 6595 6597
imp 6598 89
imp 6599 89
imp 5849 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
= 809 0
imp 5865 6606
imp 1021 6606
imp 1424 5885
all 6609
all 6610
imp 6611 4890
imp 6612 89
imp 6613 89
imp 262 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 1262
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 5917
imp 6628 89
imp 6629 89
imp 6608 6630
imp 6631 89
imp 6632 89
imp 6607 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 5860 6638
imp 5930 5866
imp 6640 89
imp 6639 6641
imp 6642 89
imp 6643 89
imp 6047 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6149 5989
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
+ 5376 1
= 6667 1458
imp 6666 6668
imp 6649 6669
imp 5814 6670
imp 5729 6671
= 184 5090
imp 6673 89
all 6674
imp 6675 89
imp 6676 301
all 6677
all 6678
* 5941 5
s 6680
= 751 6681
imp 6682 89
all 6683
imp 6684 89
* 1 6681
+ 6686 127
= 17 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6685 6692
imp 6693 89
imp 6694 89
imp 6679 6695
imp 6696 89
imp 6697 89
imp 262 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 6130
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
s 5090
+ 6712 1
= 6713 4278
imp 6714 89
all 6715
imp 6716 89
+ 4283 5090
= 142 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6717 6723
imp 6724 89
imp 6725 6184
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
= 6203 1420
imp 6742 6743
imp 6711 6744
imp 6013 6745
imp 5860 6746
all 6747
spec 6359 1429 6509
spec 6748 598 6749
spec 6672 1527 6750
mp 5174 6751 4599
mp 5812 6752 4599
mp 6605 6753 4599
mp 6563 6754 4599
subst 6524 5387 1429 6755 5593
refl 4708
law 6757
subst 6523 1429 5387 6756 6758
subst 5386 5388 5357 6521 6759
+ 4754 4623
s 6761
+ 6762 1
= 6763 4278
imp 6764 89
all 6765
imp 6766 89
+ 4283 6761
= 142 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 6767 6773
imp 6774 89
+ 5813 1
= 6776 1049
imp 6777 89
all 6778
imp 6779 89
+ 1054 1420
= 17 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6780 6786
imp 6787 89
imp 6788 5658
imp 6789 89
imp 6790 89
imp 4318 6791
imp 6792 89
imp 6793 89
imp 4303 6794
imp 6795 89
imp 6796 89
imp 6775 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
= 184 6761
imp 6815 89
all 6816
imp 6817 89
imp 6818 301
all 6819
all 6820
s 5037
* 6822 5
s 6823
= 751 6824
imp 6825 89
all 6826
imp 6827 89
* 1 6824
+ 6829 127
= 17 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6828 6835
imp 6836 89
imp 6837 89
imp 6821 6838
imp 6839 89
imp 6840 89
imp 262 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 5734 5800
imp 1021 5800
= 184 1466
imp 6852 89
all 6853
imp 6854 89
imp 6855 5754
all 6856
all 6857
* 3426 5
s 6859
= 751 6860
imp 6861 89
all 6862
imp 6863 89
* 1 6860
+ 6865 127
= 17 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6864 6871
imp 6872 89
imp 6873 89
imp 6858 6874
imp 6875 89
imp 6876 89
imp 262 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 1262
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 5786
imp 6891 89
imp 6892 89
imp 6851 6893
imp 6894 89
imp 6895 89
imp 6850 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 5729 6901
imp 5799 2795
imp 6903 89
imp 6902 6904
imp 6905 89
imp 6906 89
imp 6849 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
+ 4963 4754
= 184 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 301
all 6918
all 6919
+ 4623 4493
s 6921
* 6922 5
s 6923
= 751 6924
imp 6925 89
all 6926
imp 6927 89
* 1 6924
+ 6929 127
= 17 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6928 6935
imp 6936 89
imp 6937 89
imp 6920 6938
imp 6939 89
imp 6940 89
imp 262 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 5865 5735
imp 1668 5885
all 6951
all 6952
imp 6953 4460
imp 6954 89
imp 6955 89
imp 262 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 1262
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 5917
imp 6970 89
imp 6971 89
imp 5737 6972
imp 6973 89
imp 6974 89
imp 6950 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 5860 6980
imp 5930 5800
imp 6982 89
imp 6981 6983
imp 6984 89
imp 6985 89
imp 6949 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
s 6913
+ 6992 1
= 6993 4278
imp 6994 89
all 6995
imp 6996 89
+ 4283 6913
= 142 6998
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 6997 7003
imp 7004 89
imp 7005 5989
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
+ 5383 1
= 7023 1628
imp 7022 7024
imp 6991 7025
imp 5814 7026
imp 5729 7027
+ 5090 4963
= 184 7029
imp 7030 89
all 7031
imp 7032 89
imp 7033 301
all 7034
all 7035
* 6762 5
s 7037
= 751 7038
imp 7039 89
all 7040
imp 7041 89
* 1 7038
+ 7043 127
= 17 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7042 7049
imp 7050 89
imp 7051 89
imp 7036 7052
imp 7053 89
imp 7054 89
imp 262 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 6130
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
s 7029
+ 7069 1
= 7070 4278
imp 7071 89
all 7072
imp 7073 89
+ 4283 7029
= 142 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7074 7080
imp 7081 89
imp 7082 6184
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
= 6203 4700
imp 7099 7100
imp 7068 7101
imp 6013 7102
imp 5860 7103
all 7104
spec 6359 4708 6509
spec 7105 142 7106
spec 7028 809 7107
mp 5174 7108 4599
mp 5812 7109 4599
mp 6912 7110 4599
mp 6814 7111 4599
subst 5385 4708 5357 6760 7112
+ 5003 1418
= 5379 7114
+ 2908 450
= 450 1
+ 1 450
+ 1 598
+ 1796 598
= 7119 7120
imp 5179 5735
imp 1410 5735
imp 1668 5200
all 7124
all 7125
imp 7126 4460
imp 7127 89
imp 7128 89
imp 262 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 2297
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 2262 5233
imp 5226 7143
imp 7144 89
imp 7142 7145
imp 7146 89
imp 7147 89
imp 7123 7148
imp 7149 89
imp 7150 89
imp 7122 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 5174 7156
imp 5249 5800
imp 7158 89
imp 7157 7159
imp 7160 89
imp 5179 5866
imp 6606 5866
imp 1462 5200
all 7164
all 7165
imp 7166 4579
imp 7167 89
imp 7168 89
imp 262 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
= 64 1418
imp 7178 89
imp 7177 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 6606 89
imp 7185 5233
imp 5226 7186
imp 7187 89
imp 7184 7188
imp 7189 89
imp 7190 89
imp 7163 7191
imp 7192 89
imp 7193 89
imp 7162 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 5174 7199
imp 5249 5735
imp 7201 89
imp 7200 7202
imp 7203 89
imp 5734 1023
imp 5256 1023
imp 1207 5754
all 7207
all 7208
imp 7209 1226
imp 7210 89
imp 7211 89
imp 262 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 5260
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 5266 5783
imp 5777 7226
imp 7227 89
imp 7225 7228
imp 7229 89
imp 7230 89
imp 7206 7231
imp 7232 89
imp 7233 89
imp 7205 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 5729 7239
imp 5799 1021
imp 7241 89
imp 7240 7242
imp 7243 89
imp 5734 6606
= 1418 0
imp 7246 6606
imp 1424 5754
all 7248
all 7249
imp 7250 4890
imp 7251 89
imp 7252 89
imp 262 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
= 64 1527
imp 7262 89
imp 7261 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7246 89
imp 7269 5783
imp 5777 7270
imp 7271 89
imp 7268 7272
imp 7273 89
imp 7274 89
imp 7247 7275
imp 7276 89
imp 7277 89
imp 7245 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 5729 7283
imp 5799 5866
imp 7285 89
imp 7284 7286
imp 7287 89
imp 5734 1021
imp 1028 5754
all 7290
all 7291
imp 7292 1063
imp 7293 89
imp 7294 89
imp 262 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 2999
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 2796 5783
imp 5777 7309
imp 7310 89
imp 7308 7311
imp 7312 89
imp 7313 89
imp 3852 7314
imp 7315 89
imp 7316 89
imp 7289 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 5729 7322
imp 5799 206
imp 7324 89
imp 7323 7325
imp 7326 89
+ 776 1
= 5 7328
imp 7327 7329
imp 7288 7330
imp 7244 7331
imp 5865 1130
= 5258 0
imp 7334 1130
imp 1757 5885
all 7336
all 7337
imp 7338 2084
imp 7339 89
imp 7340 89
imp 262 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
* 1466 605
= 64 7350
imp 7351 89
imp 7349 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7334 89
imp 7358 5914
imp 5908 7359
imp 7360 89
imp 7357 7361
imp 7362 89
imp 7363 89
imp 7335 7364
imp 7365 89
imp 7366 89
imp 7333 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 5860 7372
imp 5930 1023
imp 7374 89
imp 7373 7375
imp 7376 89
imp 5865 1023
= 1527 0
imp 7379 1023
imp 1207 5885
all 7381
all 7382
imp 7383 1226
imp 7384 89
imp 7385 89
imp 262 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
= 64 1466
imp 7395 89
imp 7394 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7379 89
imp 7402 5914
imp 5908 7403
imp 7404 89
imp 7401 7405
imp 7406 89
imp 7407 89
imp 7380 7408
imp 7409 89
imp 7410 89
imp 7378 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 5860 7416
imp 5930 1021
imp 7418 89
imp 7417 7419
imp 7420 89
imp 5865 1021
imp 5800 1021
imp 1028 5885
all 7424
all 7425
imp 7426 1063
imp 7427 89
imp 7428 89
imp 262 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
= 64 605
imp 7438 89
imp 7437 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 5800 89
imp 7445 5914
imp 5908 7446
imp 7447 89
imp 7444 7448
imp 7449 89
imp 7450 89
imp 7423 7451
imp 7452 89
imp 7453 89
imp 7422 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 5860 7459
imp 5930 206
imp 7461 89
imp 7460 7462
imp 7463 89
imp 7464 3050
imp 7421 7465
imp 7377 7466
all 7467
= 7350 0
imp 7469 1130
* 1429 776
= 64 7471
imp 7472 89
imp 6094 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7469 89
imp 7479 6109
imp 6103 7480
imp 7481 89
imp 7478 7482
imp 7483 89
imp 7484 89
imp 7470 7485
imp 7486 89
imp 7487 89
imp 6064 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 6058 7493
imp 7494 6127
imp 7495 89
imp 6063 1023
= 1466 0
imp 7498 1023
imp 1207 6080
all 7500
all 7501
imp 7502 1226
imp 7503 89
imp 7504 89
imp 262 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
= 64 1429
imp 7514 89
imp 7513 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7498 89
imp 7521 6109
imp 6103 7522
imp 7523 89
imp 7520 7524
imp 7525 89
imp 7526 89
imp 7499 7527
imp 7528 89
imp 7529 89
imp 7497 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 6058 7535
imp 6125 1021
imp 7537 89
imp 7536 7538
imp 7539 89
imp 6063 1021
imp 5735 1021
imp 1028 6080
all 7543
all 7544
imp 7545 1063
imp 7546 89
imp 7547 89
imp 262 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
= 64 776
imp 7557 89
imp 7556 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 5735 89
imp 7564 6109
imp 6103 7565
imp 7566 89
imp 7563 7567
imp 7568 89
imp 7569 89
imp 7542 7570
imp 7571 89
imp 7572 89
imp 7541 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 6058 7578
imp 6125 206
imp 7580 89
imp 7579 7581
imp 7582 89
imp 7583 3050
imp 7540 7584
imp 7496 7585
all 7586
all 7587
imp 5866 89
* 1429 142
= 7590 0
imp 7591 1130
= 64 5354
imp 7593 89
imp 6257 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7591 89
imp 7600 6272
imp 6266 7601
imp 7602 89
imp 7599 7603
imp 7604 89
imp 7605 89
imp 7592 7606
imp 7607 89
imp 7608 89
imp 6227 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 6221 7614
imp 7615 6290
imp 7616 89
imp 6226 1023
= 1429 0
imp 7619 1023
imp 1207 6243
all 7621
all 7622
imp 7623 1226
imp 7624 89
imp 7625 89
imp 262 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
= 64 1458
imp 7635 89
imp 7634 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7619 89
imp 7642 6272
imp 6266 7643
imp 7644 89
imp 7641 7645
imp 7646 89
imp 7647 89
imp 7620 7648
imp 7649 89
imp 7650 89
imp 7618 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 6221 7656
imp 6288 1021
imp 7658 89
imp 7657 7659
imp 7660 89
imp 6226 1021
imp 1028 6243
all 7663
all 7664
imp 7665 1063
imp 7666 89
imp 7667 89
imp 262 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 2297
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 2262 6272
imp 6266 7682
imp 7683 89
imp 7681 7684
imp 7685 89
imp 7686 89
imp 2281 7687
imp 7688 89
imp 7689 89
imp 7662 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 6221 7695
imp 6288 206
imp 7697 89
imp 7696 7698
imp 7699 89
imp 7700 3050
imp 7661 7701
imp 7617 7702
all 7703
all 7704
all 7705
imp 207 7706
imp 7185 7707
imp 6407 2977
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 2946 6422
imp 6416 7714
imp 7715 89
imp 7713 7716
imp 7717 89
imp 7718 89
imp 2975 7719
imp 7720 89
imp 7721 89
imp 6377 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 6371 7727
imp 7728 6440
imp 7729 89
imp 6376 1023
imp 1207 6393
all 7732
all 7733
imp 7734 1226
imp 7735 89
imp 7736 89
imp 262 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 2999
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 2796 6422
imp 6416 7751
imp 7752 89
imp 7750 7753
imp 7754 89
imp 7755 89
imp 2997 7756
imp 7757 89
imp 7758 89
imp 7731 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 6371 7764
imp 6438 1021
imp 7766 89
imp 7765 7767
imp 7768 89
imp 6376 1021
imp 1028 6393
all 7771
all 7772
imp 7773 1063
imp 7774 89
imp 7775 89
imp 262 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 2297
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 2262 6422
imp 6416 7790
imp 7791 89
imp 7789 7792
imp 7793 89
imp 7794 89
imp 2281 7795
imp 7796 89
imp 7797 89
imp 7770 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 6371 7803
imp 6438 206
imp 7805 89
imp 7804 7806
imp 7807 89
imp 7808 3050
imp 7769 7809
imp 7730 7810
all 7811
all 7812
all 7813
imp 207 7814
imp 1268 7815
all 7816
spec 3099 1420 4599
spec 7817 776 7818
spec 7708 127 7819
= 0 776
= 317 809
imp 7822 89
all 7823
imp 7824 89
= 0 1
imp 7826 89
imp 330 7827
spec 204 0 4599
spec 7828 776 7829
+ 4837 1
= 7831 1429
imp 7832 89
all 7833
imp 7834 89
imp 7835 5866
= 4617 1628
imp 7837 89
all 7838
imp 7839 89
+ 4828 127
= 7841 5037
+ 5184 5090
= 184 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 301
all 7848
all 7849
* 6992 5
s 7851
= 1428 7852
imp 7853 89
all 7854
imp 7855 89
* 1 7852
+ 7857 450
= 17 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7856 7863
imp 7864 89
imp 7865 89
imp 7850 7866
imp 7867 89
imp 7868 89
imp 262 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
= 648 6681
imp 7878 89
all 7879
imp 7880 89
+ 6686 142
= 17 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7881 7887
imp 7888 89
imp 7889 89
imp 6679 7890
imp 7891 89
imp 7892 89
imp 262 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
* 59 1466
= 7902 17
imp 7903 89
imp 1237 7904
imp 7905 89
imp 7906 89
imp 7901 7907
imp 7908 89
imp 7909 89
imp 7877 7910
imp 7911 89
imp 7912 89
imp 7842 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7840 7927
imp 7928 89
imp 7836 7929
imp 7930 89
= 4748 4700
imp 7932 89
all 7933
imp 7934 89
+ 5045 1
= 7936 1458
imp 7937 89
all 7938
imp 7939 89
imp 7940 206
+ 4493 127
= 7942 6921
+ 5738 5184
= 184 7944
imp 7945 89
all 7946
imp 7947 89
imp 7948 301
all 7949
all 7950
* 7069 5
s 7952
= 1428 7953
imp 7954 89
all 7955
imp 7956 89
* 1 7953
+ 7958 450
= 17 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7957 7964
imp 7965 89
imp 7966 89
imp 7951 7967
imp 7968 89
imp 7969 89
imp 262 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
= 184 5184
imp 7979 89
all 7980
imp 7981 89
imp 7982 301
all 7983
all 7984
* 6136 5
s 7986
= 648 7987
imp 7988 89
all 7989
imp 7990 89
* 1 7987
+ 7992 142
= 17 7993
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 7991 7998
imp 7999 89
imp 8000 89
imp 7985 8001
imp 8002 89
imp 8003 89
imp 262 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 3112
imp 8013 89
imp 8014 89
imp 7978 8015
imp 8016 89
imp 8017 89
imp 7943 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 7935 8032
imp 8033 89
imp 7941 8034
imp 8035 89
imp 8036 330
imp 7935 8037
= 25 4829
imp 8039 89
all 8040
imp 8041 89
s 4829
+ 8043 1
= 8044 17
imp 8045 89
all 8046
imp 8047 89
imp 8048 206
= 1525 6761
+ 5869 5738
= 184 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 301
all 8056
all 8057
s 7843
* 8059 5
s 8060
= 1428 8061
imp 8062 89
all 8063
imp 8064 89
* 1 8061
+ 8066 450
= 17 8067
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 8065 8072
imp 8073 89
imp 8074 89
imp 8058 8075
imp 8076 89
imp 8077 89
imp 262 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8086 3115
imp 8087 89
imp 8088 89
imp 8050 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8042 8103
imp 8104 89
imp 8049 8105
imp 8106 89
imp 8107 330
imp 8042 8108
all 8109
spec 3140 4708 4599
spec 8110 1466 8111
spec 8038 776 8112
+ 1466 1429
= 8114 4708
spec 7838 1429 4599
= 1 1628
+ 1 1458
= 4748 8118
spec 15 1429 4599
spec 8119 1466 8120
subst 8117 4708 8114 8121 6758
mp 8115 8116 8122
intro 8123
mp 7840 8113 8124
mp 7931 8125 4599
mp 7825 7830 8126
= 1 809
refl 776
law 8129
subst 8128 776 0 4599 8130
mp 7821 8127 8131
intro 8132
mp 7589 7820 8133
= 0 127
spec 7828 127 7829
= 4319 5693
imp 8137 89
all 8138
imp 8139 89
+ 5698 598
= 17 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8140 8146
imp 8147 89
imp 8148 89
imp 5691 8149
imp 8150 89
imp 8151 89
imp 262 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 5849 330
spec 3102 1429 4599
spec 8161 127 8162
mp 8160 8163 4599
mp 445 8136 8164
refl 127
law 8166
subst 3244 127 0 4599 8167
mp 8135 8165 8168
intro 8169
mp 1173 8134 8170
spec 7588 1 8171
spec 7468 605 8172
spec 7332 598 8173
mp 5253 8174 4599
mp 7204 8175 4599
mp 7161 8176 4599
refl 1
law 8178
subst 4079 1 2908 8177 8179
refl 7116
law 8181
subst 7121 2908 1 8180 8182
imp 5179 5800
imp 1130 5800
imp 6855 5200
all 8186
all 8187
imp 8188 6874
imp 8189 89
imp 8190 89
imp 262 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 1163
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 1173 5233
imp 5226 8205
imp 8206 89
imp 8204 8207
imp 8208 89
imp 8209 89
imp 8185 8210
imp 8211 89
imp 8212 89
imp 8184 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 5174 8218
imp 5249 2795
imp 8220 89
imp 8219 8221
imp 8222 89
= 5325 0
imp 8224 5800
* 5258 450
= 64 8226
imp 8227 89
imp 6885 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8224 89
imp 8234 5783
imp 5777 8235
imp 8236 89
imp 8233 8237
imp 8238 89
imp 8239 89
imp 8225 8240
imp 8241 89
imp 8242 89
imp 6850 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 5729 8248
imp 8249 6904
imp 8250 89
imp 7303 2297
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 2262 5783
imp 5777 8257
imp 8258 89
imp 8256 8259
imp 8260 89
imp 8261 89
imp 2281 8262
imp 8263 89
imp 8264 89
imp 7289 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 5729 8270
imp 8271 7325
imp 8272 89
= 450 8
imp 8273 8274
imp 7244 8275
imp 8251 8276
= 8226 0
imp 8278 5735
* 7350 598
= 64 8280
imp 8281 89
imp 6964 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8278 89
imp 8288 5914
imp 5908 8289
imp 8290 89
imp 8287 8291
imp 8292 89
imp 8293 89
imp 8279 8294
imp 8295 89
imp 8296 89
imp 6950 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 5860 8302
imp 8303 6983
imp 8304 89
imp 7334 1023
imp 7394 7352
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 7361
imp 8312 89
imp 8313 89
imp 8306 8314
imp 8315 89
imp 8316 89
imp 7378 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 5860 8322
imp 8323 7419
imp 8324 89
imp 7437 2999
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 2796 5914
imp 5908 8331
imp 8332 89
imp 8330 8333
imp 8334 89
imp 8335 89
imp 3852 8336
imp 8337 89
imp 8338 89
imp 7422 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 5860 8344
imp 8345 7462
imp 8346 89
= 598 8
imp 8347 8348
imp 8325 8349
imp 8305 8350
all 8351
= 8280 0
imp 8353 1130
* 7471 605
= 64 8355
imp 8356 89
imp 6094 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 8353 89
imp 8363 6109
imp 6103 8364
imp 8365 89
imp 8362 8366
imp 8367 89
imp 8368 89
imp 8354 8369
imp 8370 89
imp 8371 89
imp 6064 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 6058 8377
imp 8378 6127
imp 8379 89
imp 7469 1023
imp 7513 7473
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 7482
imp 8387 89
imp 8388 89
imp 8381 8389
imp 8390 89
imp 8391 89
imp 7497 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 6058 8397
imp 8398 7538
imp 8399 89
imp 7556 7439
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 7445 6109
imp 6103 8406
imp 8407 89
imp 8405 8408
imp 8409 89
imp 8410 89
imp 7423 8411
imp 8412 89
imp 8413 89
imp 7541 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 6058 8419
imp 8420 7581
imp 8421 89
imp 8422 3050
imp 8400 8423
imp 8380 8424
all 8425
all 8426
= 3325 0
imp 8428 89
* 7471 142
= 8430 0
imp 8431 1130
* 1458 809
* 8433 450
= 64 8434
imp 8435 89
imp 6257 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 8431 89
imp 8442 6272
imp 6266 8443
imp 8444 89
imp 8441 8445
imp 8446 89
imp 8447 89
imp 8432 8448
imp 8449 89
imp 8450 89
imp 6227 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 6221 8456
imp 8457 6290
imp 8458 89
= 7471 0
imp 8460 1023
= 64 8433
imp 8462 89
imp 7634 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8460 89
imp 8469 6272
imp 6266 8470
imp 8471 89
imp 8468 8472
imp 8473 89
imp 8474 89
imp 8461 8475
imp 8476 89
imp 8477 89
imp 7618 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 6221 8483
imp 8484 7659
imp 8485 89
imp 8486 7701
imp 8459 8487
all 8488
all 8489
all 8490
imp 207 8491
imp 5227 8492
spec 7817 3325 7818
spec 8493 17 8494
= 0 3325
= 317 5181
imp 8497 89
all 8498
imp 8499 89
spec 7828 3325 7829
= 317 1418
imp 8502 89
all 8503
imp 8504 89
* 1418 5
= 317 8506
imp 8507 89
all 8508
imp 8509 89
imp 330 8510
imp 8505 8511
spec 337 776 4599
spec 8512 127 8513
mp 7825 8514 8126
mp 445 8515 8164
mp 8500 8501 8516
= 1 5181
refl 3325
law 8519
subst 8518 3325 0 4599 8520
mp 8496 8517 8521
intro 8522
mp 8429 8495 8523
= 0 17
spec 7828 17 7829
= 184 4493
imp 8527 89
all 8528
imp 8529 89
imp 8530 301
all 8531
all 8532
* 5813 5
s 8534
= 1428 8535
imp 8536 89
all 8537
imp 8538 89
* 1 8535
+ 8540 450
= 17 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8539 8546
imp 8547 89
imp 8548 89
imp 8533 8549
imp 8550 89
imp 8551 89
imp 262 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 5718 330
spec 3102 1466 4599
spec 8561 17 8562
mp 8560 8563 4599
mp 579 8526 8564
refl 17
law 8566
subst 1238 17 0 4599 8567
mp 8525 8565 8568
intro 8569
mp 1086 8524 8570
spec 8427 142 8571
spec 8352 1 8572
spec 8277 450 8573
mp 5352 8574 4599
mp 5253 8575 4599
mp 8223 8576 4599
subst 7117 7118 7116 8183 8577
refl 142
law 8579
subst 3372 142 7116 8578 8580
* 605 1458
+ 8582 809
+ 5398 8583
+ 5397 8584
* 1458 7116
+ 8586 809
* 1420 7120
+ 8588 1418
= 1 8589
= 8589 1
+ 5398 8582
+ 5397 8592
+ 8593 809
* 776 1420
+ 5409 8595
+ 5408 8596
+ 8597 1418
= 8598 1
+ 8592 809
+ 5397 8600
+ 8596 1418
+ 5408 8602
= 8603 5424
+ 8596 1
+ 8595 1
+ 5409 8606
= 8605 8607
spec 5572 8582 5573
spec 8608 809 8609
refl 8601
law 8611
subst 8604 8600 8584 8610 8612
+ 8597 1
+ 5408 8605
= 8614 8615
* 605 4828
+ 8617 5
+ 8618 1
+ 8617 8
= 8619 8620
all 8621
spec 23 5397 4599
spec 8622 8592 8623
spec 8616 809 8624
subst 8599 8601 8585 8613 8625
+ 1 1418
= 8589 8627
= 8588 1
+ 598 605
+ 450 8630
* 1458 8631
+ 605 776
+ 598 8633
* 1420 8634
= 8635 1
* 1458 8630
+ 5354 8637
* 1420 8633
+ 5377 8639
= 8640 1
+ 5397 8637
+ 5408 8639
= 8643 5424
= 8639 1
+ 5353 5290
+ 5376 5359
= 8647 1
+ 5398 5290
+ 5409 5359
= 8650 5426
spec 5504 605 5505
refl 8649
law 8653
subst 8651 5290 8582 8652 8654
+ 1 5359
= 8647 8656
refl 8646
law 8658
subst 8657 5353 5398 5512 8659
subst 8648 8649 8592 8655 8660
* 1420 2797
+ 5376 5003
= 8662 8663
* 4828 8
+ 6202 5130
= 8665 8666
all 8667
spec 74 1458 4599
spec 8668 598 8669
spec 8664 605 8670
subst 8645 8646 8592 8661 8671
refl 8642
law 8673
subst 8644 8637 8592 8672 8674
+ 1 8639
= 8640 8676
refl 8638
law 8678
subst 8677 5354 5397 5506 8679
subst 8641 8642 8593 8675 8680
* 1420 1412
+ 5377 5003
= 8682 8683
spec 8668 450 8669
spec 8684 8630 8685
subst 8636 8638 8593 8681 8686
= 8588 5003
= 7120 1
+ 8630 450
+ 8633 598
= 8691 1
+ 450 605
+ 598 8693
+ 605 1412
+ 598 2797
= 8695 8696
+ 776 8
+ 5 7328
= 8698 8699
all 8700
spec 34 598 4599
spec 8701 450 8702
spec 8697 605 8703
+ 598 3745
+ 605 1938
= 8706 2797
+ 1 776
= 7328 8708
spec 15 605 4599
spec 8709 450 8710
refl 8705
law 8712
subst 8707 3745 8693 8711 8713
+ 8633 1
+ 605 7328
= 8715 8716
+ 776 5
+ 8718 1
= 8719 8698
all 8720
spec 23 598 4599
spec 8721 605 8722
spec 8717 450 8723
subst 8692 8705 8694 8714 8724
subst 8692 8694 8631 8704 8725
= 7120 7119
spec 8709 598 8710
subst 8727 2908 8630 8728 8182
subst 8689 8690 8631 8726 8729
refl 8586
law 8731
subst 8688 7116 8631 8730 8732
subst 8629 8632 8593 8687 8733
refl 8587
law 8735
subst 8628 8586 8593 8734 8736
subst 8591 8594 8585 8626 8737
subst 8590 8587 8585 8738 8736
+ 8583 5405
+ 8595 1418
+ 8741 5410
= 8742 1
+ 5398 809
+ 5397 8744
+ 8582 8745
+ 5409 1418
+ 5408 8747
+ 8595 8748
= 8749 1
+ 8582 8744
+ 5397 8751
+ 8595 8747
+ 5408 8753
= 8754 5424
+ 8595 5426
= 8756 8607
* 809 4828
+ 8758 8
+ 8758 1
+ 5 8760
= 8759 8761
all 8762
spec 34 8582 4599
spec 8763 5398 8764
spec 8757 809 8765
refl 8752
law 8767
subst 8755 8751 8584 8766 8768
+ 8595 5424
+ 5408 8606
= 8770 8771
spec 8763 5397 8764
spec 8772 8744 8773
subst 8750 8752 8585 8769 8774
+ 809 5405
+ 8582 8776
+ 1418 5410
+ 8595 8778
= 8779 8606
= 8778 1
+ 809 5398
+ 5397 8782
+ 1418 5409
+ 5408 8784
= 8785 5424
+ 1418 1
= 8787 8627
spec 15 809 4599
spec 8788 5398 8789
refl 8783
law 8791
subst 8786 8782 8744 8790 8792
+ 1418 5424
+ 5408 8787
= 8794 8795
+ 1527 8
+ 5 5428
= 8797 8798
all 8799
spec 34 809 4599
spec 8800 5397 8801
spec 8796 5398 8802
subst 8781 8783 8745 8793 8803
refl 8777
law 8805
subst 8780 8776 8745 8804 8806
+ 8741 1
+ 8595 8787
= 8808 8809
+ 8758 5
+ 8811 1
= 8812 8759
all 8813
spec 23 8582 4599
spec 8814 809 8815
spec 8810 5405 8816
subst 8743 8777 8746 8807 8817
subst 8743 8746 8585 8775 8818
+ 8583 5355
+ 8741 5378
= 8821 8808
refl 8820
law 8823
subst 8822 5355 5405 5517 8824
= 5379 5521
= 5360 8627
refl 5291
law 8828
subst 8827 5290 8582 8652 8829
refl 5356
law 8831
subst 8826 5291 8583 8830 8832
subst 5380 8820 8740 8825 8833
subst 5380 8740 8585 8819 8834
subst 5380 8585 8587 8739 8835
subst 7115 7116 142 8581 8836
subst 5380 5382 5357 7113 8837
mp 5358 5375 8838
intro 8839
* 3325 17
= 1 5295
= 184 6921
imp 8843 89
all 8844
imp 8845 89
imp 8846 301
all 8847
all 8848
* 8043 5
s 8850
= 648 8851
imp 8852 89
all 8853
imp 8854 89
* 1 8851
+ 8856 142
= 17 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8855 8862
imp 8863 89
imp 8864 89
imp 8849 8865
imp 8866 89
imp 8867 89
imp 262 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 7940 6606
* 59 1429
= 8878 17
imp 8879 89
imp 1237 8880
imp 8881 89
imp 8882 89
imp 8012 8883
imp 8884 89
imp 8885 89
imp 7978 8886
imp 8887 89
imp 8888 89
imp 7943 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 7935 8903
imp 8904 89
imp 8877 8905
imp 8906 89
= 1405 5824
imp 8908 89
all 8909
imp 8910 89
+ 5829 605
= 17 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8911 8917
imp 8918 89
imp 8919 89
imp 5821 8920
imp 8921 89
imp 8922 89
imp 262 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
= 5295 1
imp 6849 8932
imp 8160 8933
imp 8931 8934
imp 8907 8935
= 8044 1420
imp 8937 89
all 8938
imp 8939 89
imp 8940 7246
= 4957 4829
imp 8942 89
all 8943
imp 8944 89
+ 4623 127
= 8946 6761
= 184 5738
imp 8948 89
all 8949
imp 8950 89
imp 8951 301
all 8952
all 8953
* 6712 5
s 8955
= 648 8956
imp 8957 89
all 8958
imp 8959 89
* 1 8956
+ 8961 142
= 17 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8960 8967
imp 8968 89
imp 8969 89
imp 8954 8970
imp 8971 89
imp 8972 89
imp 262 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
* 59 1458
= 8982 17
imp 8983 89
imp 1237 8984
imp 8985 89
imp 8986 89
imp 8981 8987
imp 8988 89
imp 8989 89
imp 8086 8990
imp 8991 89
imp 8992 89
imp 8947 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 8945 9007
imp 9008 89
imp 8941 9009
imp 9010 89
= 4276 6022
imp 9012 89
all 9013
imp 9014 89
+ 6027 776
= 17 9016
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
imp 9015 9021
imp 9022 89
imp 9023 89
imp 6020 9024
imp 9025 89
imp 9026 89
imp 262 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
= 648 5824
imp 9036 89
all 9037
imp 9038 89
+ 5829 142
= 17 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9039 9045
imp 9046 89
imp 9047 89
imp 5821 9048
imp 9049 89
imp 9050 89
imp 262 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
* 5215 5
= 9060 1
imp 6949 9061
imp 9059 9062
imp 9035 9063
imp 9011 9064
all 9065
+ 6822 1
= 9067 4828
imp 9068 89
all 9069
imp 9070 89
imp 9071 7379
= 5084 5037
imp 9073 89
all 9074
imp 9075 89
+ 4754 127
= 9077 6913
+ 5637 5869
= 184 9079
imp 9080 89
all 9081
imp 9082 89
imp 9083 301
all 9084
all 9085
s 7944
* 9087 5
s 9088
= 1428 9089
imp 9090 89
all 9091
imp 9092 89
* 1 9089
+ 9094 450
= 17 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 9093 9100
imp 9101 89
imp 9102 89
imp 9086 9103
imp 9104 89
imp 9105 89
imp 262 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
= 184 5869
imp 9115 89
all 9116
imp 9117 89
imp 9118 301
all 9119
all 9120
s 5184
* 9122 5
s 9123
= 648 9124
imp 9125 89
all 9126
imp 9127 89
* 1 9124
+ 9129 142
= 17 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 9128 9135
imp 9136 89
imp 9137 89
imp 9121 9138
imp 9139 89
imp 9140 89
imp 262 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
* 59 1420
= 9150 17
imp 9151 89
imp 1237 9152
imp 9153 89
imp 9154 89
imp 9149 9155
imp 9156 89
imp 9157 89
imp 9114 9158
imp 9159 89
imp 9160 89
imp 9078 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9076 9175
imp 9176 89
imp 9072 9177
imp 9178 89
= 1428 6681
imp 9180 89
all 9181
imp 9182 89
+ 6686 450
= 17 9184
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
imp 9183 9189
imp 9190 89
imp 9191 89
imp 6679 9192
imp 9193 89
imp 9194 89
imp 262 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
= 648 6022
imp 9204 89
all 9205
imp 9206 89
+ 6027 142
= 17 9208
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 9207 9213
imp 9214 89
imp 9215 89
imp 6020 9216
imp 9217 89
imp 9218 89
imp 262 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
* 1527 17
* 9228 5
= 9229 1
imp 7063 9230
imp 9227 9231
imp 9203 9232
imp 9179 9233
all 9234
all 9235
+ 6922 1
= 9237 4493
imp 9238 89
all 9239
imp 9240 89
imp 9241 1130
= 5175 6921
imp 9243 89
all 9244
imp 9245 89
+ 4963 127
= 9247 7029
+ 5632 5637
= 184 9249
imp 9250 89
all 9251
imp 9252 89
imp 9253 301
all 9254
all 9255
s 8051
* 9257 5
s 9258
= 1428 9259
imp 9260 89
all 9261
imp 9262 89
* 1 9259
+ 9264 450
= 17 9265
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
imp 9263 9270
imp 9271 89
imp 9272 89
imp 9256 9273
imp 9274 89
imp 9275 89
imp 262 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
= 184 5637
imp 9285 89
all 9286
imp 9287 89
imp 9288 301
all 9289
all 9290
s 5738
* 9292 5
s 9293
= 648 9294
imp 9295 89
all 9296
imp 9297 89
* 1 9294
+ 9299 142
= 17 9300
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
imp 9298 9305
imp 9306 89
imp 9307 89
imp 9291 9308
imp 9309 89
imp 9310 89
imp 262 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 9319 1705
imp 9320 89
imp 9321 89
imp 9284 9322
imp 9323 89
imp 9324 89
imp 9248 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9246 9339
imp 9340 89
imp 9242 9341
imp 9342 89
= 1428 7987
imp 9344 89
all 9345
imp 9346 89
+ 7992 450
= 17 9348
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 9347 9353
imp 9354 89
imp 9355 89
imp 7985 9356
imp 9357 89
imp 9358 89
imp 262 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
= 751 7852
imp 9368 89
all 9369
imp 9370 89
+ 7857 127
= 17 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 9371 9377
imp 9378 89
imp 9379 89
imp 7850 9380
imp 9381 89
imp 9382 89
imp 262 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 1826
imp 7901 9392
imp 9367 9393
imp 9343 9394
all 9395
all 9396
all 9397
+ 4754 450
s 9399
+ 9400 1
= 9401 450
imp 9402 89
all 9403
imp 9404 89
imp 9405 1130
= 1620 9399
imp 9407 89
all 9408
imp 9409 89
+ 5184 776
= 1625 9411
+ 5955 1429
= 184 9413
imp 9414 89
all 9415
imp 9416 89
imp 9417 301
all 9418
all 9419
+ 5637 1527
s 9421
* 9422 5
s 9423
= 1428 9424
imp 9425 89
all 9426
imp 9427 89
* 1 9424
+ 9429 450
= 17 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 9428 9435
imp 9436 89
imp 9437 89
imp 9420 9438
imp 9439 89
imp 9440 89
imp 262 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 1708
imp 9450 89
imp 9451 89
imp 9412 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9410 9466
imp 9467 89
imp 9406 9468
imp 9469 89
= 1428 8956
imp 9471 89
all 9472
imp 9473 89
+ 8961 450
= 17 9475
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 9474 9480
imp 9481 89
imp 9482 89
imp 8954 9483
imp 9484 89
imp 9485 89
imp 262 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
+ 5738 809
= 184 9495
imp 9496 89
all 9497
imp 9498 89
imp 9499 301
all 9500
all 9501
+ 5090 605
s 9503
* 9504 5
s 9505
= 751 9506
imp 9507 89
all 9508
imp 9509 89
* 1 9506
+ 9511 127
= 17 9512
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 9510 9517
imp 9518 89
imp 9519 89
imp 9502 9520
imp 9521 89
imp 9522 89
imp 262 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 9531 1826
imp 1787 9532
imp 9494 9533
imp 9470 9534
all 9535
all 9536
all 9537
all 9538
spec 1835 1429 4599
spec 9539 1466 9540
spec 9398 776 9541
spec 9236 127 9542
spec 9066 17 9543
spec 8936 5 9544
mp 7931 9545 4599
mp 8160 9546 4599
mp 8560 9547 4599
mp 8876 9548 4599
refl 8841
law 9550
subst 8842 8841 5 9549 9551
subst 6906 5 8841 9552 4599
mp 5352 8840 9553
mp 5293 4599 9554
intro 9555
gen 9556
mp 5255 5289 9557
intro 9558
dne 9559
intro 9560
mp 5155 4599 4599
intro 9562
intro 9563
mp 5157 4599 9564
intro 9565
dne 9566
mp 5155 9561 9567
intro 9568
mp 5072 4599 4599
intro 9570
intro 9571
mp 5157 4599 9572
intro 9573
dne 9574
mp 5072 9569 9575
intro 9576
mp 5158 9577 4599
mp 5163 4599 9578
intro 9579
gen 9580
mp 5160 4599 9581
intro 9582
dne 9583
intro 9584
mp 5028 4599 4599
intro 9586
intro 9587
mp 5030 4599 9588
intro 9589
dne 9590
mp 5028 9585 9591
intro 9592
mp 4901 4599 4599
intro 9594
intro 9595
mp 5030 4599 9596
intro 9597
dne 9598
mp 4901 9593 9599
intro 9600
mp 5031 9601 4599
mp 5036 4599 9602
intro 9603
gen 9604
mp 5033 4599 9605
intro 9606
dne 9607
intro 9608
mp 4937 4599 4599
intro 9610
intro 9611
mp 4939 4599 9612
intro 9613
dne 9614
mp 4937 9609 9615
intro 9616
mp 4939 4599 9596
intro 9618
dne 9619
mp 4901 9617 9620
intro 9621
mp 4940 9622 4599
mp 4945 4599 9623
intro 9624
gen 9625
mp 4942 4599 9626
intro 9627
dne 9628
mp 4877 4599 9629
intro 9630
gen 9631
mp 4827 4874 9632
intro 9633
dne 9634
mp 4699 4599 9635
intro 9636
gen 9637
mp 4696 4697 9638
intro 9639
dne 9640
mp 4605 4599 9641
intro 9642
gen 9643
mp 4566 4601 9644
intro 9645
dne 9646
intro 9647
intro 9648
intro 9649
intro 9650
intro 9651
intro 9652
intro 9653
gen 9654
gen 9655
gen 9656
gen 9657
gen 9658
gen 9659
gen 9660
gen 9661
gen 9662
intro 9663
+ 161 5
= 9665 127
+ 1946 17
= 9667 142
* 598 142
+ 9669 127
= 9670 450
* 605 450
+ 9672 142
= 9673 598
+ 3322 450
= 9675 605
= 8 598
imp 9677 89
all 9678
imp 9679 89
* 647 605
s 9681
= 751 9682
imp 9683 89
all 9684
imp 9685 89
* 1 9682
+ 9687 127
= 776 9688
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 9686 9693
imp 9694 89
* 647 450
s 9696
= 184 9697
imp 9698 89
all 9699
imp 9700 89
* 1 9697
+ 9702 17
= 598 9703
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
imp 9701 9708
imp 9709 89
imp 5088 1023
imp 1207 5106
all 9712
all 9713
imp 9714 1226
imp 9715 89
imp 9716 89
imp 262 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 1262
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 5138
imp 9731 89
imp 9732 89
imp 1246 9733
imp 9734 89
imp 9735 89
imp 9711 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 5083 9741
imp 5151 1021
imp 9743 89
imp 9742 9744
imp 9745 89
imp 9746 89
imp 1237 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
* 1466 1418
+ 17 9753
+ 9754 5
+ 1527 4533
= 9755 9756
imp 9752 9757
imp 9710 9758
imp 9695 9759
all 9760
all 9761
all 9762
imp 9680 9763
all 9764
imp 1323 4689
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 4266 89
all 9773
imp 9774 89
spec 1298 0 4599
spec 9775 809 9776
* 809 605
+ 9778 598
= 9779 776
* 1418 776
+ 9781 605
= 9782 1
+ 0 9778
+ 9784 598
+ 0 9781
+ 9786 605
= 9787 1
* 809 1
+ 776 9789
* 1418 1
+ 809 9791
= 9792 809
imp 1323 4820
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 206
spec 4268 1418 4599
spec 9799 1 9800
mp 9770 9801 4599
subst 4079 1 0 9802 8179
* 1418 0
+ 809 9804
= 9805 1
+ 776 0
add0 776
law 9808
+ 809 1
= 9805 9810
* 809 0
mul0 809
law 9813
+ 776 9812
refl 9815
law 9816
subst 9811 9812 0 9814 9817
subst 9806 9807 776 9809 9818
subst 9793 0 1 9803 9819
* 859 17
s 9821
= 1405 9822
imp 9823 89
all 9824
imp 9825 89
* 1 9822
+ 9827 605
= 127 9828
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
imp 9826 9833
imp 9834 89
* 859 142
s 9836
= 317 9837
imp 9838 89
all 9839
imp 9840 89
* 1 9837
+ 9842 0
= 450 9843
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 9841 9848
imp 9849 89
* 1404 450
s 9851
= 317 9852
imp 9853 89
all 9854
imp 9855 89
* 1 9852
+ 9857 0
= 598 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9856 9863
imp 9864 89
* 1404 127
s 9866
= 4276 9867
imp 9868 89
all 9869
imp 9870 89
* 1 9867
+ 9872 776
= 142 9873
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 9871 9878
imp 9879 89
= 9787 9792
imp 9798 9881
imp 9880 9882
imp 9865 9883
* 1570 598
s 9885
= 317 9886
imp 9887 89
all 9888
imp 9889 89
* 1 9886
+ 9891 0
= 605 9892
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
imp 9890 9897
imp 9898 89
* 1570 142
s 9900
= 184 9901
imp 9902 89
all 9903
imp 9904 89
* 1 9901
+ 9906 17
= 450 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9905 9912
imp 9913 89
imp 4961 1023
imp 1207 4979
all 9916
all 9917
imp 9918 1226
imp 9919 89
imp 9920 89
imp 262 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 1262
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9934 5011
imp 9935 89
imp 9936 89
imp 1246 9937
imp 9938 89
imp 9939 89
imp 9915 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 4956 9945
imp 5024 1021
imp 9947 89
imp 9946 9948
imp 9949 89
imp 9950 89
imp 1323 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
* 1527 809
+ 0 9957
+ 9958 5
* 1527 1
+ 1418 9960
= 9959 9961
imp 9956 9962
imp 9914 9963
imp 9899 9964
all 9965
* 1535 605
s 9967
= 751 9968
imp 9969 89
all 9970
imp 9971 89
* 1 9968
+ 9973 127
= 776 9974
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 9972 9979
imp 9980 89
* 1535 450
s 9982
= 184 9983
imp 9984 89
all 9985
imp 9986 89
* 1 9983
+ 9988 17
= 598 9989
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 9987 9994
imp 9995 89
imp 9996 9758
imp 9981 9997
all 9998
all 9999
= 1412 598
imp 10001 89
all 10002
imp 10003 89
= 8 605
imp 10005 89
all 10006
imp 10007 89
* 647 776
s 10009
= 751 10010
imp 10011 89
all 10012
imp 10013 89
* 1 10010
+ 10015 127
= 809 10016
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
imp 10014 10021
imp 10022 89
* 647 598
s 10024
= 184 10025
imp 10026 89
all 10027
imp 10028 89
* 1 10025
+ 10030 17
= 605 10031
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
imp 10029 10036
imp 10037 89
imp 5179 1023
imp 1207 5200
all 10040
all 10041
imp 10042 1226
imp 10043 89
imp 10044 89
imp 262 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 1262
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 1268 5233
imp 5226 10059
imp 10060 89
imp 10058 10061
imp 10062 89
imp 10063 89
imp 1246 10064
imp 10065 89
imp 10066 89
imp 10039 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 5174 10072
imp 5249 1021
imp 10074 89
imp 10073 10075
imp 10076 89
imp 10077 89
imp 1237 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
* 1429 1527
+ 17 10084
+ 10085 5
+ 1466 4663
= 10086 10087
imp 10083 10088
imp 10038 10089
imp 10023 10090
all 10091
all 10092
all 10093
imp 10008 10094
spec 10095 450 4599
spec 107 450 4599
mp 10004 10096 10097
spec 10000 0 10098
spec 9966 598 10099
spec 9884 1 10100
mp 9850 10101 4599
mp 9835 10102 4599
mp 9770 10103 4599
subst 9788 9790 776 9820 10104
* 605 809
+ 598 10106
= 1 9787
+ 10106 598
* 776 1418
+ 10110 1
+ 1 10110
= 10111 10112
spec 15 10106 4599
spec 10113 598 10114
+ 1 605
= 9787 10116
= 9786 1
+ 0 10106
spec 3 10106 4599
= 9786 2
* 1 1418
= 9791 10122
spec 66 809 4599
spec 10123 605 10124
refl 9784
law 10126
subst 10121 9778 10106 10125 10127
subst 10118 10119 10106 10120 10128
refl 9785
law 10130
subst 10117 9784 10106 10129 10131
subst 9788 10109 10107 10115 10132
subst 10108 9785 10107 10133 10131
= 9782 10116
refl 9779
law 10136
subst 10135 9778 10106 10125 10137
subst 9783 10109 10107 10115 10138
subst 9783 10107 9785 10134 10139
subst 9783 9785 776 10105 10140
mp 9780 4599 10141
intro 10142
gen 10143
mp 9772 9777 10144
intro 10145
dne 10146
intro 10147
= 7 598
imp 10149 89
all 10150
imp 10151 89
* 870 605
s 10153
= 751 10154
imp 10155 89
all 10156
imp 10157 89
* 1 10154
+ 10159 127
= 776 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 10158 10165
imp 10166 89
* 870 450
s 10168
= 184 10169
imp 10170 89
all 10171
imp 10172 89
* 1 10169
+ 10174 17
= 598 10175
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
imp 10173 10180
imp 10181 89
imp 10182 9758
imp 10167 10183
all 10184
all 10185
all 10186
imp 10152 10187
imp 9764 10188
all 10189
= 2 450
imp 10191 89
all 10192
imp 10193 89
* 51 598
s 10195
= 751 10196
imp 10197 89
all 10198
imp 10199 89
* 1 10196
+ 10201 127
= 605 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 10200 10207
imp 10208 89
* 51 142
s 10210
= 184 10211
imp 10212 89
all 10213
imp 10214 89
* 1 10211
+ 10216 17
= 450 10217
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 10215 10222
imp 10223 89
imp 1237 9951
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
+ 17 9957
+ 10230 5
= 10231 9961
imp 10229 10232
imp 10224 10233
imp 10209 10234
all 10235
all 10236
all 10237
imp 10194 10238
ind 9764
+ 1 9753
+ 10241 17
* 1466 5
+ 1527 10243
= 10242 10244
+ 1672 1
= 10246 10196
imp 10247 89
all 10248
imp 10249 89
+ 10201 1527
= 605 10251
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 10250 10256
imp 10257 89
* 51 605
s 10259
= 648 10260
imp 10261 89
all 10262
imp 10263 89
* 1 10260
+ 10265 142
= 776 10266
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 10264 10271
imp 10272 89
= 7 10260
imp 10274 89
all 10275
imp 10276 89
+ 10265 5
= 776 10278
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 10277 10283
imp 10284 89
= 127 1
imp 10285 10286
imp 10273 10287
* 51 776
s 10289
= 184 10290
imp 10291 89
all 10292
imp 10293 89
* 1 10290
+ 10295 17
= 809 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 10294 10301
imp 10302 89
= 7 10290
imp 10304 89
all 10305
imp 10306 89
+ 10295 5
= 809 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 10307 10313
imp 10314 89
imp 10315 119
imp 10303 10316
all 10317
* 384 809
s 10319
= 184 10320
imp 10321 89
all 10322
imp 10323 89
* 1 10320
+ 10325 17
= 1418 10326
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 10324 10331
imp 10332 89
= 7 10320
imp 10334 89
all 10335
imp 10336 89
+ 10325 5
= 1418 10338
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 10337 10343
imp 10344 89
imp 10345 119
imp 10333 10346
all 10347
all 10348
= 1527 548
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 546 10354
imp 10355 89
= 1527 703
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 702 10361
imp 10362 89
imp 10363 119
imp 10356 10364
all 10365
all 10366
all 10367
spec 716 598 4599
spec 10368 450 10369
spec 10349 0 10370
spec 10318 17 10371
spec 10288 1418 10372
mp 10209 10373 4599
mp 10258 10374 4599
subst 1238 17 1418 10375 8567
+ 1527 9753
+ 10377 1
= 10378 10244
= 317 10211
imp 10380 89
all 10381
imp 10382 89
+ 10216 0
= 450 10384
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
imp 10383 10389
imp 10390 89
* 51 450
s 10392
= 751 10393
imp 10394 89
all 10395
imp 10396 89
* 1 10393
+ 10398 127
= 598 10399
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 10397 10404
imp 10405 89
= 7 10393
imp 10407 89
all 10408
imp 10409 89
+ 10398 5
= 598 10411
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 10410 10416
imp 10417 89
imp 10418 2592
imp 10406 10419
= 184 10196
imp 10421 89
all 10422
imp 10423 89
+ 10201 17
= 605 10425
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 10424 10430
imp 10431 89
= 7 10196
imp 10433 89
all 10434
imp 10435 89
+ 10201 5
= 605 10437
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 10436 10442
imp 10443 89
imp 10444 119
imp 10432 10445
all 10446
* 384 605
s 10448
= 184 10449
imp 10450 89
all 10451
imp 10452 89
* 1 10449
+ 10454 17
= 776 10455
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
imp 10453 10460
imp 10461 89
= 7 10449
imp 10463 89
all 10464
imp 10465 89
+ 10454 5
= 776 10467
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
imp 10466 10472
imp 10473 89
imp 10474 119
imp 10462 10475
all 10476
all 10477
= 809 548
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 546 10483
imp 10484 89
= 809 703
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 702 10490
imp 10491 89
imp 10492 119
imp 10485 10493
all 10494
all 10495
all 10496
spec 716 142 4599
spec 10497 127 10498
spec 10478 0 10499
spec 10447 5 10500
spec 10420 0 10501
mp 10224 10502 4599
mp 10391 10503 4599
refl 5
law 10505
subst 1118 5 0 10504 10506
+ 10377 0
= 10508 9756
= 184 4828
imp 10510 89
all 10511
imp 10512 89
imp 10513 301
all 10514
all 10515
* 5811 5
s 10517
= 751 10518
imp 10519 89
all 10520
imp 10521 89
* 1 10518
+ 10523 127
= 17 10524
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
imp 10522 10529
imp 10530 89
imp 10531 89
imp 10516 10532
imp 10533 89
imp 10534 89
imp 262 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 4961 7379
imp 1021 7379
imp 8530 4979
all 10546
all 10547
= 751 8535
imp 10549 89
all 10550
imp 10551 89
+ 8540 127
= 17 10553
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
imp 10552 10558
imp 10559 89
imp 10560 89
imp 10548 10561
imp 10562 89
imp 10563 89
imp 262 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
imp 10572 1262
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 5011
imp 10578 89
imp 10579 89
imp 10545 10580
imp 10581 89
imp 10582 89
imp 10544 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 4956 10588
imp 5024 7246
imp 10590 89
imp 10589 10591
imp 10592 89
imp 10593 89
imp 10543 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10543 9951
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 8533 10561
imp 10605 89
imp 10606 89
imp 262 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 5088 1130
imp 1757 5106
all 10617
all 10618
imp 10619 2084
imp 10620 89
imp 10621 89
imp 262 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 1262
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 10635 5138
imp 10636 89
imp 10637 89
imp 3252 10638
imp 10639 89
imp 10640 89
imp 10616 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 5083 10646
imp 5151 1023
imp 10648 89
imp 10647 10649
imp 10650 89
imp 10651 89
imp 10615 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 10615 9747
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 10662 119
imp 10657 10663
imp 5179 1130
imp 1757 5200
all 10666
all 10667
imp 10668 2084
imp 10669 89
imp 10670 89
imp 262 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10679 1262
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
imp 10684 10061
imp 10685 89
imp 10686 89
imp 3252 10687
imp 10688 89
imp 10689 89
imp 10665 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 5174 10695
imp 5249 1023
imp 10697 89
imp 10696 10698
imp 10699 89
imp 10700 89
imp 5718 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 5718 10078
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 119
imp 10706 10712
all 10713
imp 5849 3278
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 5849 3305
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 119
imp 10719 10725
all 10726
all 10727
spec 3315 1418 4599
spec 10728 1466 10729
spec 10714 1 10730
spec 10664 809 10731
imp 858 10652
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
subst 10737 17 1418 10375 4599
mp 10604 10732 10738
mp 10599 10739 4599
subst 4079 1 809 10740 8179
= 10508 1
* 809 1527
+ 10743 1418
+ 1418 9957
= 1 10377
= 10377 1
+ 1418 10743
= 5428 5581
spec 15 1418 4599
spec 10749 10743 10750
= 10377 5428
* 1 1466
= 4533 10753
spec 66 1527 4599
spec 10754 809 10755
refl 10745
law 10757
subst 10752 9957 10743 10756 10758
subst 10747 10748 10744 10751 10759
subst 10746 10745 10744 10760 10758
+ 10744 0
add0 10744
law 10763
+ 1 0
= 10508 10765
+ 10745 0
refl 10767
law 10768
subst 10766 10745 10744 10760 10769
subst 10742 10762 10744 10764 10770
subst 10742 10744 10745 10761 10771
subst 10509 809 1 10741 10772
subst 10379 0 5 10507 10773
subst 10245 1418 17 10376 10774
intro 10775
intro 10776
intro 10777
gen 10778
gen 10779
gen 10780
intro 10781
mp 10239 10240 10782
* 649 776
s 10784
= 7 10785
imp 10786 89
all 10787
imp 10788 89
* 1 10785
+ 10790 5
= 809 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10789 10796
imp 10797 89
imp 10798 89
all 10799
* 183 809
s 10801
= 7 10802
imp 10803 89
all 10804
imp 10805 89
* 1 10802
+ 10807 5
= 1418 10808
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
imp 10806 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
= 1527 274
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 272 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
all 10828
spec 421 605 4599
spec 10829 598 10830
spec 10818 127 10831
+ 127 10084
+ 10833 17
* 1429 5
+ 1466 10835
= 10834 10836
* 859 605
s 10838
= 7 10839
imp 10840 89
all 10841
imp 10842 89
* 1 10839
+ 10844 5
= 776 10845
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 10843 10850
imp 10851 89
imp 10852 89
all 10853
imp 818 89
all 10855
imp 10856 89
= 1418 274
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 272 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
all 10867
spec 421 598 4599
spec 10868 450 10869
spec 10857 142 10870
* 1458 1466
+ 142 10872
+ 10873 127
* 1458 17
+ 1429 10875
= 10874 10876
imp 7394 1262
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10882 5917
imp 10883 89
imp 10884 89
imp 1246 10885
imp 10886 89
imp 10887 89
imp 7378 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 5860 10893
imp 10894 7419
imp 10895 89
imp 10896 89
imp 1237 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 3243 1289
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
spec 1298 5 4599
spec 10912 1420 10913
* 1420 1429
+ 450 10915
+ 10916 142
* 1420 127
+ 1458 10918
= 10917 10919
= 7 4754
imp 10921 89
all 10922
imp 10923 89
* 4623 5
+ 10925 1
= 10926 142
imp 10927 89
imp 10924 10928
imp 10929 89
s 1535
* 10931 1466
s 10932
= 184 10933
imp 10934 89
all 10935
imp 10936 89
* 1 10933
+ 10938 17
= 1429 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10937 10944
imp 10945 89
s 3329
+ 10947 1
* 10931 1418
s 10949
= 10948 10950
imp 10951 89
all 10952
imp 10953 89
* 1 10950
+ 10955 3329
= 1527 10956
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
imp 10954 10961
imp 10962 89
imp 10963 89
imp 10946 10964
imp 10965 89
imp 10966 89
imp 10930 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
all 10973
* 1404 776
s 10975
= 184 10976
imp 10977 89
all 10978
imp 10979 89
* 1 10976
+ 10981 17
= 809 10982
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
imp 10980 10987
imp 10988 89
* 1404 1418
s 10990
= 751 10991
imp 10992 89
all 10993
imp 10994 89
* 1 10991
+ 10996 127
= 1527 10997
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 10995 11002
imp 11003 89
= 1405 1466
imp 11005 89
all 11006
imp 11007 89
= 4276 1429
imp 11009 89
all 11010
imp 11011 89
* 1570 1527
s 11013
= 648 11014
imp 11015 89
all 11016
imp 11017 89
* 1 11014
+ 11019 142
= 1466 11020
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
imp 11018 11025
imp 11026 89
* 1570 809
s 11028
= 7 11029
imp 11030 89
all 11031
imp 11032 89
* 1 11029
+ 11034 5
= 1418 11035
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
imp 11033 11040
imp 11041 89
= 7 4963
imp 11043 89
all 11044
imp 11045 89
* 4754 5
+ 11047 1
= 11048 450
imp 11049 89
imp 11046 11050
imp 11051 89
s 3426
* 11053 1429
s 11054
= 184 11055
imp 11056 89
all 11057
imp 11058 89
* 1 11055
+ 11060 17
= 1458 11061
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 11059 11066
imp 11067 89
* 11053 1527
s 11069
= 4378 11070
imp 11071 89
all 11072
imp 11073 89
* 1 11070
+ 11075 150
= 1466 11076
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
imp 11074 11081
imp 11082 89
imp 11083 89
imp 11068 11084
imp 11085 89
imp 11086 89
imp 11052 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
imp 11042 11095
imp 11027 11096
imp 11012 11097
+ 1535 1
= 11099 1458
imp 11100 89
all 11101
imp 11102 89
* 1535 1466
s 11104
= 184 11105
imp 11106 89
all 11107
imp 11108 89
* 1 11105
+ 11110 17
= 1429 11111
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 11109 11116
imp 11117 89
* 1535 1418
s 11119
= 7 11120
imp 11121 89
all 11122
imp 11123 89
* 1 11120
+ 11125 5
= 1527 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11124 11131
imp 11132 89
= 7 5090
imp 11134 89
all 11135
imp 11136 89
* 4963 5
+ 11138 1
= 11139 127
imp 11140 89
imp 11137 11141
imp 11142 89
s 1672
* 11144 1458
s 11145
= 184 11146
imp 11147 89
all 11148
imp 11149 89
* 1 11146
+ 11151 17
= 1420 11152
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 11150 11157
imp 11158 89
* 11144 1466
s 11160
= 4378 11161
imp 11162 89
all 11163
imp 11164 89
* 1 11161
+ 11166 150
= 1429 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11165 11172
imp 11173 89
imp 11174 89
imp 11159 11175
imp 11176 89
imp 11177 89
imp 11143 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11133 11186
imp 11118 11187
imp 11103 11188
all 11189
= 751 1420
imp 11191 89
all 11192
imp 11193 89
* 384 1429
s 11195
= 184 11196
imp 11197 89
all 11198
imp 11199 89
* 1 11196
+ 11201 17
= 1458 11202
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
imp 11200 11207
imp 11208 89
* 384 1527
s 11210
= 7 11211
imp 11212 89
all 11213
imp 11214 89
* 1 11211
+ 11216 5
= 1466 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 11215 11222
imp 11223 89
= 7 5184
imp 11225 89
all 11226
imp 11227 89
* 5090 5
+ 11229 1
= 11230 127
imp 11231 89
imp 11228 11232
imp 11233 89
* 4361 1420
s 11235
= 184 11236
imp 11237 89
all 11238
imp 11239 89
* 1 11236
+ 11241 17
= 4828 11242
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 11240 11247
imp 11248 89
* 4361 1429
s 11250
= 4378 11251
imp 11252 89
all 11253
imp 11254 89
* 1 11251
+ 11256 150
= 1458 11257
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 11255 11262
imp 11263 89
imp 11264 89
imp 11249 11265
imp 11266 89
imp 11267 89
imp 11234 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 11224 11276
imp 11209 11277
imp 11194 11278
all 11279
all 11280
spec 11281 598 4599
spec 11190 17 11282
spec 11098 5 11283
mp 11008 11284 4599
mp 11004 11285 4599
mp 10989 11286 4599
* 4828 1458
+ 598 11288
+ 11289 450
* 4828 142
+ 1420 11291
= 11290 11292
* 4493 1420
+ 605 11294
+ 11295 598
* 4493 450
+ 4828 11297
= 11296 11298
imp 6226 5735
imp 1668 6243
all 11301
all 11302
imp 11303 4460
imp 11304 89
imp 11305 89
imp 262 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11314 1262
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 6275
imp 11320 89
imp 11321 89
imp 5737 11322
imp 11323 89
imp 11324 89
imp 11300 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 6221 11330
imp 6288 5800
imp 11332 89
imp 11331 11333
imp 11334 89
imp 11335 89
imp 1363 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
* 4623 4828
+ 1 11342
+ 11343 605
* 4623 598
+ 4493 11345
= 11344 11346
= 4276 10933
imp 11348 89
all 11349
imp 11350 89
+ 10938 776
= 1429 11352
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
imp 11351 11357
imp 11358 89
= 751 11055
imp 11360 89
all 11361
imp 11362 89
+ 11060 127
= 1458 11364
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
imp 11363 11369
imp 11370 89
= 7 11055
imp 11372 89
all 11373
imp 11374 89
+ 11060 5
= 1458 11376
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
imp 11375 11381
imp 11382 89
imp 11383 2592
imp 11371 11384
= 7 11146
imp 11386 89
all 11387
imp 11388 89
+ 11151 5
= 1420 11390
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 11389 11395
imp 11396 89
imp 11397 119
imp 11159 11398
all 11399
* 384 1420
s 11401
= 184 11402
imp 11403 89
all 11404
imp 11405 89
* 1 11402
+ 11407 17
= 4828 11408
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
imp 11406 11413
imp 11414 89
= 7 11402
imp 11416 89
all 11417
imp 11418 89
+ 11407 5
= 4828 11420
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
imp 11419 11425
imp 11426 89
imp 11427 119
imp 11415 11428
all 11429
all 11430
= 4493 548
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 546 11436
imp 11437 89
= 4493 703
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 702 11443
imp 11444 89
imp 11445 119
imp 11438 11446
all 11447
all 11448
all 11449
spec 716 1466 4599
spec 11450 1527 11451
spec 11431 1570 11452
spec 11400 5 11453
spec 11385 605 11454
mp 10946 11455 4599
mp 11359 11456 4599
+ 17 11342
+ 11458 1
= 11459 11346
= 1405 10950
imp 11461 89
all 11462
imp 11463 89
+ 10955 605
= 1527 11465
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 11464 11470
imp 11471 89
+ 450 17
s 11473
+ 11474 1
= 11475 11070
imp 11476 89
all 11477
imp 11478 89
+ 11075 11473
= 1466 11480
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
imp 11479 11485
imp 11486 89
= 7 11070
imp 11488 89
all 11489
imp 11490 89
+ 11075 5
= 1466 11492
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11491 11497
imp 11498 89
= 3329 1
imp 11499 11500
imp 11487 11501
= 184 11161
imp 11503 89
all 11504
imp 11505 89
+ 11166 17
= 1429 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
imp 11506 11512
imp 11513 89
= 7 11161
imp 11515 89
all 11516
imp 11517 89
+ 11166 5
= 1429 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 11518 11524
imp 11525 89
imp 11526 119
imp 11514 11527
all 11528
= 7 11196
imp 11530 89
all 11531
imp 11532 89
+ 11201 5
= 1458 11534
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 11533 11539
imp 11540 89
imp 11541 119
imp 11209 11542
all 11543
all 11544
= 1420 548
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 546 11550
imp 11551 89
= 1420 703
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 702 11557
imp 11558 89
imp 11559 119
imp 11552 11560
all 11561
all 11562
all 11563
spec 716 1418 4599
spec 11564 809 11565
spec 11545 1570 11566
spec 11529 128 11567
spec 11502 598 11568
mp 10963 11569 4599
mp 11472 11570 4599
+ 142 11294
+ 11572 127
* 4493 17
+ 4828 11574
= 11573 11575
= 17 561
= 142 10926
= 4754 5604
* 4754 17
+ 11580 5
= 450 11581
+ 450 11342
+ 11583 142
* 4623 127
+ 4493 11585
= 11584 11586
+ 11458 3329
+ 4493 5778
= 11588 11589
imp 11587 11590
imp 3321 11591
imp 11582 11592
imp 11579 11593
= 4963 5941
* 4963 127
+ 11596 5
= 598 11597
= 142 3869
* 4754 4493
+ 598 11600
+ 11601 450
* 4754 142
+ 4623 11603
= 11602 11604
+ 127 11600
+ 11606 561
+ 4623 5909
= 11607 11608
imp 11605 11609
imp 11599 11610
imp 11598 11611
imp 11595 11612
all 11613
= 5090 6136
* 5090 17
+ 11616 5
= 605 11617
= 450 42
* 4963 4623
+ 605 11620
+ 11621 598
* 4963 450
+ 4754 11623
= 11622 11624
+ 17 11620
+ 598 5
+ 11626 11627
+ 4754 6104
= 11628 11629
imp 11625 11630
imp 11619 11631
imp 11618 11632
imp 11615 11633
all 11634
all 11635
= 5184 6712
* 5184 17
+ 11638 5
= 776 11639
* 5090 4754
+ 776 11641
+ 11642 605
* 5090 127
+ 4963 11644
= 11643 11645
+ 17 11641
+ 605 5
+ 11647 11648
+ 4963 6267
= 11649 11650
imp 11646 11651
imp 3321 11652
imp 11640 11653
imp 11637 11654
all 11655
all 11656
all 11657
= 5738 9122
* 5738 17
+ 11660 5
= 809 11661
* 5184 4963
+ 809 11663
+ 11664 142
* 5184 127
+ 5090 11666
= 11665 11667
+ 17 11663
+ 11669 3329
+ 5090 6417
= 11670 11671
imp 11668 11672
imp 3321 11673
imp 11662 11674
imp 11659 11675
all 11676
all 11677
all 11678
all 11679
= 5869 9292
* 5869 17
+ 11682 5
= 450 11683
* 5738 5090
+ 450 11685
+ 11686 142
* 5738 127
+ 5184 11688
= 11687 11689
+ 17 11685
+ 11691 3329
* 5738 1
+ 5184 11693
= 11692 11694
imp 11690 11695
imp 3321 11696
imp 11684 11697
imp 11681 11698
all 11699
all 11700
all 11701
all 11702
all 11703
s 5869
= 5637 11705
* 5637 17
+ 11707 5
= 450 11708
* 5869 598
+ 450 11710
+ 11711 142
* 5869 127
+ 5738 11713
= 11712 11714
+ 17 11710
+ 11716 3329
* 5869 1
+ 5738 11718
= 11717 11719
imp 11715 11720
imp 3321 11721
imp 11709 11722
imp 11706 11723
all 11724
all 11725
all 11726
all 11727
all 11728
all 11729
s 5637
= 5632 11731
* 5632 17
+ 11733 5
= 450 11734
* 5637 598
+ 450 11736
+ 11737 142
* 5637 127
+ 605 11739
= 11738 11740
+ 17 11736
+ 11742 3329
* 5637 1
+ 605 11744
= 11743 11745
imp 11741 11746
imp 3321 11747
imp 11735 11748
imp 11732 11749
all 11750
all 11751
all 11752
all 11753
all 11754
all 11755
all 11756
= 5955 1570
* 5955 17
+ 11759 5
= 450 11760
imp 11761 3335
imp 11758 11762
all 11763
all 11764
all 11765
all 11766
all 11767
all 11768
all 11769
all 11770
spec 3346 4623 4599
spec 11771 4493 11772
spec 11757 4828 11773
spec 11730 1420 11774
spec 11704 142 11775
spec 11680 127 11776
spec 11658 17 11777
spec 11636 5 11778
spec 11614 1 11779
spec 11594 450 11780
mp 6210 11781 4599
= 1 11581
refl 10926
law 11784
subst 11783 10926 142 4599 11785
intro 11786
mp 10927 4599 4599
intro 11788
intro 11789
mp 10929 4599 11790
intro 11791
dne 11792
mp 10927 11787 11793
intro 11794
mp 10924 4599 4599
intro 11796
intro 11797
mp 10929 4599 11798
intro 11799
dne 11800
mp 10924 11795 11801
intro 11802
mp 10930 11803 4599
mp 11578 11782 11804
imp 6226 1410
imp 1566 6243
all 11807
all 11808
imp 11809 3360
imp 11810 89
imp 11811 89
imp 262 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 1262
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 6275
imp 11826 89
imp 11827 89
imp 3380 11828
imp 11829 89
imp 11830 89
imp 11806 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 6221 11836
imp 6288 1130
imp 11838 89
imp 11837 11839
imp 11840 89
imp 11841 89
imp 3371 11842
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
imp 1534 5313
imp 11848 89
imp 11849 89
imp 262 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 11855 89
all 11856
imp 11857 89
imp 6376 2795
imp 1021 2795
imp 1531 6393
all 11861
all 11862
imp 11863 5313
imp 11864 89
imp 11865 89
imp 262 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 1262
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 11879 6425
imp 11880 89
imp 11881 89
imp 11860 11882
imp 11883 89
imp 11884 89
imp 11859 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 6371 11890
imp 6438 1410
imp 11892 89
imp 11891 11893
imp 11894 89
imp 11895 89
imp 11858 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 7745 1262
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 6425
imp 11907 89
imp 11908 89
imp 1246 11909
imp 11910 89
imp 11911 89
imp 7731 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 6371 11917
imp 11918 7767
imp 11919 89
imp 11920 89
imp 1237 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11926 3321
imp 11901 11927
imp 6855 301
all 11929
all 11930
imp 11931 6874
imp 11932 89
imp 11933 89
imp 262 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
= 59 5738
imp 11943 89
all 11944
imp 11945 89
= 1 5184
imp 1117 11947
imp 11946 11948
all 11949
imp 11950 89
imp 6416 11951
imp 11952 89
+ 5738 1
= 11954 51
imp 11955 89
all 11956
imp 11957 89
imp 11958 1130
* 5 6150
s 11960
+ 11961 1
= 11962 287
imp 11963 89
all 11964
imp 11965 89
+ 292 11960
= 142 11967
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 11966 11972
imp 11973 89
imp 281 11974
imp 1757 11975
all 11976
all 11977
imp 11978 2084
imp 11979 89
imp 11980 89
imp 262 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
imp 11989 1262
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
= 247 5738
imp 11995 89
all 11996
imp 11997 89
= 11693 5
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 1268 12003
imp 11998 12004
imp 12005 89
imp 11994 12006
imp 12007 89
imp 12008 89
imp 3252 12009
imp 12010 89
imp 12011 89
imp 11959 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 11953 12017
imp 11953 89
imp 12019 1023
imp 12020 89
imp 12018 12021
imp 12022 89
imp 12023 89
imp 11942 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 11958 1023
imp 1207 11975
all 12031
all 12032
imp 12033 1226
imp 12034 89
imp 12035 89
imp 262 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 12044 1262
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 12049 12006
imp 12050 89
imp 12051 89
imp 1246 12052
imp 12053 89
imp 12054 89
imp 12030 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 11953 12060
imp 12019 1021
imp 12062 89
imp 12061 12063
imp 12064 89
imp 12065 89
imp 3243 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12071 3870
imp 12029 12072
all 12073
= 4623 0
imp 12075 1021
= 317 4754
imp 12077 89
all 12078
imp 12079 89
+ 11580 1
= 12081 450
imp 12082 89
imp 11046 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12080 12088
imp 12089 89
imp 12076 12090
imp 12091 89
= 4754 0
imp 12093 206
= 317 4963
imp 12095 89
all 12096
imp 12097 89
= 11139 598
imp 12099 89
imp 11137 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
imp 12098 12105
imp 12106 89
imp 12094 12107
imp 12108 89
= 59 5869
imp 12110 89
all 12111
imp 12112 89
= 1 5738
imp 1117 12114
imp 12113 12115
all 12116
imp 12117 89
imp 11998 12118
imp 12119 89
+ 5869 1
= 12121 51
imp 12122 89
all 12123
imp 12124 89
imp 12125 1130
* 5 6299
s 12127
+ 12128 1
= 12129 287
imp 12130 89
all 12131
imp 12132 89
+ 292 12127
= 142 12134
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 12133 12139
imp 12140 89
imp 281 12141
imp 1757 12142
all 12143
all 12144
imp 12145 2084
imp 12146 89
imp 12147 89
imp 262 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
imp 12156 1262
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
= 247 5869
imp 12162 89
all 12163
imp 12164 89
= 11718 5
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
imp 1268 12170
imp 12165 12171
imp 12172 89
imp 12161 12173
imp 12174 89
imp 12175 89
imp 3252 12176
imp 12177 89
imp 12178 89
imp 12126 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
imp 12120 12184
imp 12120 89
imp 12186 1023
imp 12187 89
imp 12185 12188
imp 12189 89
imp 12190 89
imp 4471 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
imp 12125 1023
imp 1207 12142
all 12198
all 12199
imp 12200 1226
imp 12201 89
imp 12202 89
imp 262 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12211 1262
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 12173
imp 12217 89
imp 12218 89
imp 1246 12219
imp 12220 89
imp 12221 89
imp 12197 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12120 12227
imp 12186 1021
imp 12229 89
imp 12228 12230
imp 12231 89
imp 12232 89
imp 1237 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 4170
imp 12196 12239
all 12240
all 12241
imp 12109 12242
imp 6221 12243
= 4963 0
imp 12245 206
= 317 5090
imp 12247 89
all 12248
imp 12249 89
= 11230 17
imp 12251 89
imp 11228 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 12250 12257
imp 12258 89
imp 12246 12259
imp 12260 89
= 59 5637
imp 12262 89
all 12263
imp 12264 89
= 1 5869
imp 1117 12266
imp 12265 12267
all 12268
imp 12269 89
imp 12165 12270
imp 12271 89
+ 5637 1
= 12273 51
imp 12274 89
all 12275
imp 12276 89
imp 12277 1130
* 5 6449
s 12279
+ 12280 1
= 12281 287
imp 12282 89
all 12283
imp 12284 89
+ 292 12279
= 142 12286
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 12285 12291
imp 12292 89
imp 281 12293
imp 1757 12294
all 12295
all 12296
imp 12297 2084
imp 12298 89
imp 12299 89
imp 262 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 1262
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
= 247 5637
imp 12314 89
all 12315
imp 12316 89
= 11744 5
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 1268 12322
imp 12317 12323
imp 12324 89
imp 12313 12325
imp 12326 89
imp 12327 89
imp 3252 12328
imp 12329 89
imp 12330 89
imp 12278 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12272 12336
imp 12272 89
imp 12338 1023
imp 12339 89
imp 12337 12340
imp 12341 89
imp 12342 89
imp 3243 12343
imp 12344 89
imp 12345 89
all 12346
imp 12347 89
imp 12277 1023
imp 1207 12294
all 12350
all 12351
imp 12352 1226
imp 12353 89
imp 12354 89
imp 262 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
imp 12363 1262
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
imp 12368 12325
imp 12369 89
imp 12370 89
imp 1246 12371
imp 12372 89
imp 12373 89
imp 12349 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12272 12379
imp 12338 1021
imp 12381 89
imp 12380 12382
imp 12383 89
imp 12384 89
imp 1237 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 4170
imp 12348 12391
all 12392
all 12393
imp 12261 12394
imp 6371 12395
all 12396
spec 4208 4623 4599
spec 12397 142 12398
spec 12244 5 12399
mp 6058 12400 4599
imp 12093 1023
+ 11596 1
= 12403 598
imp 12404 89
imp 11137 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12098 12410
imp 12411 89
imp 12402 12412
imp 12413 89
imp 12085 12414
imp 12245 1021
+ 11616 1
= 12417 605
imp 12418 89
imp 11228 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12250 12424
imp 12425 89
imp 12416 12426
imp 12427 89
imp 12102 12428
all 12429
= 2353 605
imp 12431 89
imp 509 12432
imp 12433 89
= 2546 776
imp 12435 89
imp 2545 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 579 12441
imp 12442 89
imp 1024 12443
imp 12444 89
imp 12434 12445
all 12446
all 12447
spec 2561 142 4599
spec 12448 4623 12449
spec 12430 5 12450
spec 12415 1 12451
mp 10930 12452 4599
mp 12092 12401 12453
spec 12074 17 12454
spec 11928 450 12455
mp 11847 12456 4599
mp 11341 12457 4599
mp 11577 11805 12458
= 648 11120
imp 12460 89
all 12461
imp 12462 89
+ 11125 142
= 1527 12464
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
imp 12463 12469
imp 12470 89
= 1428 11105
imp 12472 89
all 12473
imp 12474 89
+ 11110 450
= 1429 12476
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
imp 12475 12481
imp 12482 89
* 3426 1429
s 12484
= 4319 12485
imp 12486 89
all 12487
imp 12488 89
* 1 12485
+ 12490 598
= 1458 12491
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 12489 12496
imp 12497 89
* 3426 1527
s 12499
= 1428 12500
imp 12501 89
all 12502
imp 12503 89
* 1 12500
+ 12505 450
= 1466 12506
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
imp 12504 12511
imp 12512 89
imp 11858 11921
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
= 11584 11589
imp 12518 12519
imp 12513 12520
imp 12498 12521
* 1672 1458
s 12523
= 1405 12524
imp 12525 89
all 12526
imp 12527 89
* 1 12524
+ 12529 605
= 1420 12530
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
imp 12528 12535
imp 12536 89
* 1672 1466
s 12538
= 184 12539
imp 12540 89
all 12541
imp 12542 89
* 1 12539
+ 12544 17
= 1429 12545
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 12543 12550
imp 12551 89
imp 11942 12066
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
+ 11601 5
= 12558 11608
imp 12557 12559
imp 12552 12560
imp 12537 12561
all 12562
* 1467 1420
s 12564
= 751 12565
imp 12566 89
all 12567
imp 12568 89
* 1 12565
+ 12570 127
= 4828 12571
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
imp 12569 12576
imp 12577 89
* 1467 1429
s 12579
= 184 12580
imp 12581 89
all 12582
imp 12583 89
* 1 12580
+ 12585 17
= 1458 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12584 12591
imp 12592 89
+ 11626 5
= 12594 11629
imp 12238 12595
imp 12593 12596
imp 12578 12597
all 12598
all 12599
= 9810 1458
imp 12601 89
all 12602
imp 12603 89
= 9810 1535
imp 12605 89
all 12606
imp 12607 89
= 8787 3426
imp 12609 89
all 12610
imp 12611 89
+ 3426 1
= 12613 5
imp 12614 89
all 12615
imp 12616 89
= 8787 5
imp 12618 89
all 12619
imp 12620 89
imp 12617 12621
imp 12612 12622
= 5428 17
imp 12624 89
all 12625
imp 12626 89
= 5428 5
imp 12628 89
all 12629
imp 12630 89
imp 123 12631
imp 12627 12632
all 12633
spec 140 776 4599
spec 12634 1570 12635
spec 12623 1429 12636
spec 117 776 4599
mp 12608 12637 12638
mp 11103 12639 4599
mp 12604 4599 12640
spec 12600 142 12641
spec 12563 127 12642
spec 12522 17 12643
mp 12483 12644 4599
mp 12471 12645 4599
mp 11847 12646 4599
mp 11576 12459 12647
subst 11460 128 598 11571 12648
subst 11347 5 605 11457 12649
intro 12650
imp 6376 5866
imp 1462 6393
all 12653
all 12654
imp 12655 4579
imp 12656 89
imp 12657 89
imp 262 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
imp 12666 1262
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12671 6425
imp 12672 89
imp 12673 89
imp 5868 12674
imp 12675 89
imp 12676 89
imp 12652 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 6371 12682
imp 6438 5735
imp 12684 89
imp 12683 12685
imp 12686 89
imp 12687 89
imp 858 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
= 11099 11055
imp 12694 89
all 12695
imp 12696 89
+ 11060 809
= 1458 12698
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 12697 12703
imp 12704 89
= 776 1
imp 11383 12706
imp 12705 12707
spec 11400 605 11453
spec 12708 5 12709
mp 11359 12710 4599
mp 10946 12711 4599
subst 12693 605 5 12712 4599
mp 11341 12651 12713
intro 12714
mp 10963 4599 4599
intro 12716
intro 12717
mp 10965 4599 12718
intro 12719
dne 12720
mp 10963 12715 12721
intro 12722
mp 10946 4599 4599
intro 12724
intro 12725
mp 10965 4599 12726
intro 12727
dne 12728
mp 10946 12723 12729
intro 12730
mp 10966 4599 4599
intro 12732
intro 12733
mp 10968 4599 12734
intro 12735
dne 12736
mp 10966 12731 12737
intro 12738
mp 10930 4599 4599
intro 12740
intro 12741
mp 10968 4599 12742
intro 12743
dne 12744
mp 10930 12739 12745
intro 12746
mp 10969 12747 4599
mp 11299 4599 12748
intro 12749
gen 12750
mp 10971 4599 12751
intro 12752
dne 12753
mp 11293 4599 12754
intro 12755
gen 12756
mp 10974 11287 12757
intro 12758
dne 12759
mp 10920 4599 12760
intro 12761
gen 12762
mp 10904 10914 12763
intro 12764
dne 12765
mp 10877 4599 12766
intro 12767
gen 12768
mp 10854 10871 12769
intro 12770
dne 12771
mp 10837 4599 12772
intro 12773
gen 12774
mp 10800 10832 12775
intro 12776
dne 12777
intro 12778
intro 12779
intro 12780
gen 12781
gen 12782
gen 12783
intro 12784
intro 12785
gen 12786
mp 10190 10783 12787
mp 9765 10148 12788
intro 12789
mp 4411 4599 4599
intro 12791
intro 12792
mp 4413 4599 12793
intro 12794
dne 12795
mp 4411 12790 12796
intro 12797
mp 4331 4599 4599
intro 12799
intro 12800
mp 4413 4599 12801
intro 12802
dne 12803
mp 4331 12798 12804
intro 12805
mp 4414 4599 4599
intro 12807
intro 12808
mp 4416 4599 12809
intro 12810
dne 12811
mp 4414 12806 12812
intro 12813
mp 4318 4599 4599
intro 12815
intro 12816
mp 4416 4599 12817
intro 12818
dne 12819
mp 4318 12814 12820
intro 12821
mp 4417 4599 4599
intro 12823
intro 12824
mp 4419 4599 12825
intro 12826
dne 12827
mp 4417 12822 12828
intro 12829
mp 4303 4599 4599
intro 12831
intro 12832
mp 4419 4599 12833
intro 12834
dne 12835
mp 4303 12830 12836
intro 12837
mp 4420 4599 4599
intro 12839
intro 12840
mp 4422 4599 12841
intro 12842
dne 12843
mp 4420 12838 12844
intro 12845
mp 4291 4599 4599
intro 12847
intro 12848
mp 4422 4599 12849
intro 12850
dne 12851
mp 4291 12846 12852
intro 12853
mp 4423 12854 4599
mp 9676 4599 12855
intro 12856
gen 12857
mp 4425 4599 12858
intro 12859
dne 12860
mp 9674 4599 12861
intro 12862
gen 12863
mp 4428 4599 12864
intro 12865
dne 12866
mp 9671 4599 12867
intro 12868
gen 12869
mp 4431 4599 12870
intro 12871
dne 12872
mp 9668 4599 12873
intro 12874
gen 12875
mp 4434 4599 12876
intro 12877
dne 12878
mp 9666 4599 12879
intro 12880
gen 12881
mp 4437 4599 12882
intro 12883
dne 12884
intro 12885
intro 12886
intro 12887
intro 12888
gen 12889
gen 12890
gen 12891
gen 12892
gen 12893
mp 4447 9664 12894
intro 12895
imp 4229 1023
imp 1260 4232
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 4238 1092
imp 1085 12903
imp 12904 89
imp 12902 12905
imp 12906 89
imp 12907 89
imp 12897 12908
imp 12909 89
imp 12910 89
imp 1245 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
imp 1244 12916
imp 12917 1286
imp 12918 89
imp 2060 4232
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 4238 2068
imp 2030 12925
imp 12926 89
imp 12924 12927
imp 12928 89
imp 12929 89
imp 4230 12930
imp 12931 89
imp 12932 89
imp 3161 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 3250 12938
imp 12939 3515
imp 12940 89
imp 12941 206
spec 4260 17 4599
spec 12942 5 12943
= 648 249
imp 12945 89
all 12946
imp 12947 89
+ 254 142
= 17 12949
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 12948 12954
imp 12955 89
imp 12956 89
imp 304 12957
imp 12958 89
imp 12959 89
imp 262 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 1323 119
imp 12968 12969
all 12970
spec 1402 0 4599
spec 12971 1 12972
spec 12970 51 12973
mp 1323 12974 4599
mp 316 12975 4599
subst 3277 1 51 12976 4599
mp 12919 12944 12977
intro 12978
mp 1288 4599 4599
intro 12980
intro 12981
mp 4262 4599 12982
intro 12983
dne 12984
mp 1288 12979 12985
intro 12986
mp 1323 4599 4599
intro 12988
intro 12989
mp 4262 4599 12990
intro 12991
dne 12992
mp 1323 12987 12993
intro 12994
mp 4263 12995 4599
mp 1021 4599 12996
intro 12997
gen 12998
mp 4265 4599 12999
intro 13000
dne 13001
intro 13002
gen 13003
gen 13004
mp 4269 12896 13005
intro 13006
mp 1195 4599 4599
intro 13008
intro 13009
mp 4257 4599 13010
intro 13011
dne 13012
mp 1194 13013 4599
mp 206 4599 13014
intro 13015
imp 1074 4232
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 13021 12905
imp 13022 89
imp 13023 89
imp 4230 13024
imp 13025 89
imp 13026 89
imp 1022 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
imp 13032 206
spec 4254 5 4599
spec 13033 1 13034
mp 4256 4599 4599
intro 13036
intro 13037
mp 4257 4599 13038
intro 13039
dne 13040
mp 1124 13041 4599
mp 4252 13035 13042
mp 206 4599 13043
intro 13044
mp 1194 13016 13045
intro 13046
dne 13047
intro 13048
gen 13049
gen 13050
mp 4261 13007 13051
intro 13052
= 8 51
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
imp 2731 89
spec 3531 1 4599
spec 3530 51 13060
spec 125 1 4599
spec 124 51 13062
spec 4220 1 4599
mp 2731 13064 4599
mp 1116 13063 13065
mp 13057 4599 13066
intro 13067
mp 13059 13061 13068
mp 4254 4599 13069
intro 13070
spec 4227 1 4599
spec 4226 51 13072
mp 13057 13073 4599
mp 4254 4599 13074
intro 13075
mp 13058 13071 13076
intro 13077
dne 13078
gen 13079
mp 4255 13053 13080
intro 13081
imp 3157 2120
imp 2318 2280
all 13084
imp 3033 1076
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 1086 2883
imp 2783 13091
imp 13092 89
imp 13090 13093
imp 13094 89
imp 13095 89
imp 1024 13096
imp 13097 89
imp 13098 89
imp 3019 13099
imp 13100 89
imp 13101 3019
all 13102
all 13103
spec 2213 127 4599
spec 13104 17 13105
spec 13085 5 13106
spec 13083 1 13107
mp 1103 13108 4599
mp 1020 13109 4599
mp 1021 4599 13110
intro 13111
gen 13112
mp 1105 4599 13113
intro 13114
dne 13115
intro 13116
gen 13117
intro 13118
gen 13119
gen 13120
mp 4228 13082 13121
intro 13122
spec 4218 1 4599
spec 4217 51 13124
mp 2731 13125 4599
spec 97 1 4599
mp 97 13126 13127
intro 13128
gen 13129
mp 4221 13123 13130
intro 13131
imp 365 2592
imp 136 13133
spec 229 5 4599
spec 13134 1 13135
imp 207 136
imp 1177 13137
spec 3541 5 4599
spec 13138 1 13139
mp 1845 13140 4599
mp 207 13141 4599
mp 123 13136 13142
spec 3541 1 4599
spec 3540 5 13144
mp 369 13145 4599
mp 1268 13146 4599
mp 219 13143 13147
mp 119 4599 13148
intro 13149
subst 1118 5 0 4599 10506
subst 119 0 5 13151 4599
intro 13152
= 48 17
imp 13154 89
all 13155
imp 13156 89
spec 4214 5 4599
subst 502 1 0 4599 4599
mp 13157 13158 13159
mp 1021 13153 13160
subst 4079 1 5 13161 8179
mp 119 4599 13162
intro 13163
mp 207 13150 13164
intro 13165
dne 13166
mp 119 4599 13167
intro 13168
subst 4079 1 0 4599 8179
subst 2592 0 1 13170 4599
intro 13171
spec 4214 1 4599
subst 369 5 0 4599 4599
mp 4213 13173 13174
mp 206 13172 13175
mp 119 4599 13176
intro 13177
mp 1268 13169 13178
intro 13179
dne 13180
intro 13181
intro 13182
gen 13183
gen 13184
mp 4219 13132 13185
intro 13186
spec 49 1 4599
* 0 5
= 1 13189
refl 48
law 13191
subst 13190 48 5 4599 13192
subst 2592 48 0 13188 13193
mp 1021 4599 13194
intro 13195
gen 13196
mp 4212 4599 13197
intro 13198
dne 13199
intro 13200
gen 13201
mp 4215 13187 13202
intro 13203
imp 2795 3244
= 317 598
imp 13206 89
all 13207
imp 13208 89
+ 2263 5
= 13210 450
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
imp 10152 13215
imp 13216 89
imp 13209 13217
imp 13218 89
imp 13205 13219
imp 13220 89
imp 13221 89
all 13222
imp 1021 3372
= 2386 598
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 465 13229
imp 13230 89
imp 326 13231
imp 13232 89
imp 13224 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
spec 2401 127 4599
spec 13238 142 13239
+ 5 127
= 17 13241
= 184 9753
imp 13243 89
all 13244
imp 13245 89
imp 13246 301
all 13247
all 13248
s 9781
* 13250 5
s 13251
= 751 13252
imp 13253 89
all 13254
imp 13255 89
* 1 13252
+ 13257 127
= 17 13258
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
imp 13256 13263
imp 13264 89
imp 13265 89
imp 13249 13266
imp 13267 89
imp 13268 89
imp 262 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
= 247 776
imp 13278 89
all 13279
imp 13280 89
= 59 809
imp 13282 89
all 13283
imp 13284 89
= 1 776
imp 1117 13286
imp 13285 13287
all 13288
imp 13289 89
imp 13281 13290
imp 13291 89
= 9810 51
imp 13293 89
all 13294
imp 13295 89
imp 13296 1023
* 5 1458
s 13298
+ 13299 1
= 13300 287
imp 13301 89
all 13302
imp 13303 89
+ 292 13298
= 142 13305
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 13304 13310
imp 13311 89
imp 281 13312
imp 1207 13313
all 13314
all 13315
imp 13316 1226
imp 13317 89
imp 13318 89
imp 262 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
imp 13327 1262
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
= 247 809
imp 13333 89
all 13334
imp 13335 89
= 9789 5
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 1268 13341
imp 13336 13342
imp 13343 89
imp 13332 13344
imp 13345 89
imp 13346 89
imp 1246 13347
imp 13348 89
imp 13349 89
imp 13297 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
imp 13292 13355
imp 13292 89
imp 13357 1021
imp 13358 89
imp 13356 13359
imp 13360 89
imp 13361 89
imp 13277 13362
imp 13363 89
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
all 13368
= 184 10084
imp 13370 89
all 13371
imp 13372 89
imp 13373 301
all 13374
all 13375
s 9957
* 13377 5
s 13378
= 751 13379
imp 13380 89
all 13381
imp 13382 89
* 1 13379
+ 13384 127
= 17 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13383 13390
imp 13391 89
imp 13392 89
imp 13376 13393
imp 13394 89
imp 13395 89
imp 262 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 13404 1289
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
spec 1298 1946 4599
spec 13412 450 13413
+ 17 142
= 127 13415
= 142 1
imp 13296 1410
imp 1566 13313
all 13419
all 13420
imp 13421 3360
imp 13422 89
imp 13423 89
imp 262 13424
imp 13425 89
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
imp 13432 1262
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
imp 13437 13344
imp 13438 89
imp 13439 89
imp 3380 13440
imp 13441 89
imp 13442 89
imp 13418 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 13292 13448
imp 13357 1130
imp 13450 89
imp 13449 13451
imp 13452 89
imp 13453 89
imp 3371 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
= 59 1418
imp 13460 89
all 13461
imp 13462 89
imp 1117 8128
imp 13463 13464
all 13465
imp 13466 89
imp 13336 13467
imp 13468 89
= 8787 51
imp 13470 89
all 13471
imp 13472 89
imp 13473 1130
* 5 1420
s 13475
+ 13476 1
= 13477 287
imp 13478 89
all 13479
imp 13480 89
+ 292 13475
= 142 13482
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
imp 13481 13487
imp 13488 89
imp 281 13489
imp 1757 13490
all 13491
all 13492
imp 13493 2084
imp 13494 89
imp 13495 89
imp 262 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
imp 13504 1262
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
= 247 1418
imp 13510 89
all 13511
imp 13512 89
= 9791 5
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 1268 13518
imp 13513 13519
imp 13520 89
imp 13509 13521
imp 13522 89
imp 13523 89
imp 3252 13524
imp 13525 89
imp 13526 89
imp 13474 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13469 13532
imp 13469 89
imp 13534 1023
imp 13535 89
imp 13533 13536
imp 13537 89
imp 13538 89
imp 13404 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 13473 1023
imp 1207 13490
all 13546
all 13547
imp 13548 1226
imp 13549 89
imp 13550 89
imp 262 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 13559 1262
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 13564 13521
imp 13565 89
imp 13566 89
imp 1246 13567
imp 13568 89
imp 13569 89
imp 13545 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 13469 13575
imp 13534 1021
imp 13577 89
imp 13576 13578
imp 13579 89
imp 13580 89
imp 11858 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
= 5 7118
imp 13586 13587
imp 13544 13588
= 184 10872
imp 13590 89
all 13591
imp 13592 89
imp 13593 301
all 13594
all 13595
s 9753
* 13597 5
s 13598
= 751 13599
imp 13600 89
all 13601
imp 13602 89
* 1 13599
+ 13604 127
= 17 13605
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
imp 13603 13610
imp 13611 89
imp 13612 89
imp 13596 13613
imp 13614 89
imp 13615 89
imp 262 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
= 59 1527
imp 13625 89
all 13626
imp 13627 89
= 1 1418
imp 1117 13629
imp 13628 13630
all 13631
imp 13632 89
imp 13513 13633
imp 13634 89
= 5428 51
imp 13636 89
all 13637
imp 13638 89
imp 13639 1130
* 5 4828
s 13641
+ 13642 1
= 13643 287
imp 13644 89
all 13645
imp 13646 89
+ 292 13641
= 142 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13647 13653
imp 13654 89
imp 281 13655
imp 1757 13656
all 13657
all 13658
imp 13659 2084
imp 13660 89
imp 13661 89
imp 262 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 13670 1262
imp 13671 89
imp 13672 89
all 13673
imp 13674 89
= 9960 5
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
imp 1268 13680
imp 4475 13681
imp 13682 89
imp 13675 13683
imp 13684 89
imp 13685 89
imp 3252 13686
imp 13687 89
imp 13688 89
imp 13640 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13635 13694
imp 13635 89
imp 13696 1023
imp 13697 89
imp 13695 13698
imp 13699 89
imp 13700 89
imp 13624 13701
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
imp 13639 1023
imp 1207 13656
all 13708
all 13709
imp 13710 1226
imp 13711 89
imp 13712 89
imp 262 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
all 13719
imp 13720 89
imp 13721 1262
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
imp 13726 13683
imp 13727 89
imp 13728 89
imp 1246 13729
imp 13730 89
imp 13731 89
imp 13707 13732
imp 13733 89
imp 13734 89
all 13735
imp 13736 89
imp 13635 13737
imp 13696 1021
imp 13739 89
imp 13738 13740
imp 13741 89
imp 13742 89
imp 11942 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
= 5 7119
imp 13748 13749
imp 13706 13750
all 13751
= 184 5359
imp 13753 89
all 13754
imp 13755 89
imp 13756 301
all 13757
all 13758
s 5161
* 13760 5
s 13761
= 751 13762
imp 13763 89
all 13764
imp 13765 89
* 1 13762
+ 13767 127
= 17 13768
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
imp 13766 13773
imp 13774 89
imp 13775 89
imp 13759 13776
imp 13777 89
imp 13778 89
imp 262 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
imp 4491 1130
imp 1757 4509
all 13789
all 13790
imp 13791 2084
imp 13792 89
imp 13793 89
imp 262 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
imp 13802 1262
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
imp 13807 4541
imp 13808 89
imp 13809 89
imp 3252 13810
imp 13811 89
imp 13812 89
imp 13788 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
imp 4486 13818
imp 4554 1023
imp 13820 89
imp 13819 13821
imp 13822 89
imp 13823 89
imp 13787 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 1237 4559
imp 13830 89
imp 13831 89
all 13832
imp 13833 89
imp 13834 4170
imp 13829 13835
all 13836
all 13837
spec 4176 598 4599
mp 2794 13839 4599
spec 13838 142 13840
spec 13752 1 13841
spec 13589 17 13842
mp 13367 13843 4599
mp 13459 13844 4599
+ 9753 605
= 184 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 301
all 13851
all 13852
+ 9781 450
s 13854
* 13855 5
s 13856
= 751 13857
imp 13858 89
all 13859
imp 13860 89
* 1 13857
+ 13862 127
= 17 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13861 13868
imp 13869 89
imp 13870 89
imp 13853 13871
imp 13872 89
imp 13873 89
imp 262 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 13296 2795
imp 1531 13313
all 13884
all 13885
imp 13886 5313
imp 13887 89
imp 13888 89
imp 262 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 13897 1262
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 13344
imp 13903 89
imp 13904 89
imp 11860 13905
imp 13906 89
imp 13907 89
imp 13883 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13292 13913
imp 13357 1410
imp 13915 89
imp 13914 13916
imp 13917 89
imp 13918 89
imp 13882 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
+ 10084 776
= 184 13925
imp 13926 89
all 13927
imp 13928 89
imp 13929 301
all 13930
all 13931
+ 9957 598
s 13933
* 13934 5
s 13935
= 751 13936
imp 13937 89
all 13938
imp 13939 89
* 1 13936
+ 13941 127
= 17 13942
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
imp 13940 13947
imp 13948 89
imp 13949 89
imp 13932 13950
imp 13951 89
imp 13952 89
imp 262 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13473 5800
imp 6855 13490
all 13963
all 13964
imp 13965 6874
imp 13966 89
imp 13967 89
imp 262 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
all 13974
imp 13975 89
imp 13976 1262
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13981 13521
imp 13982 89
imp 13983 89
imp 6851 13984
imp 13985 89
imp 13986 89
imp 13962 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 13469 13992
imp 13534 2795
imp 13994 89
imp 13993 13995
imp 13996 89
imp 13997 89
imp 13961 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
imp 13404 13581
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
imp 14008 13417
imp 14003 14009
+ 10872 809
= 184 14011
imp 14012 89
all 14013
imp 14014 89
imp 14015 301
all 14016
all 14017
s 13846
* 14019 5
s 14020
= 751 14021
imp 14022 89
all 14023
imp 14024 89
* 1 14021
+ 14026 127
= 17 14027
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
imp 14025 14032
imp 14033 89
imp 14034 89
imp 14018 14035
imp 14036 89
imp 14037 89
imp 262 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 14046 13701
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
imp 13624 13743
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14056 119
imp 14051 14057
all 14058
= 7 776
imp 14060 89
all 14061
imp 14062 89
+ 10915 776
= 184 14064
imp 14065 89
all 14066
imp 14067 89
imp 14068 301
all 14069
all 14070
+ 10084 598
s 14072
* 14073 5
s 14074
= 751 14075
imp 14076 89
all 14077
imp 14078 89
* 1 14075
+ 14080 127
= 17 14081
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
imp 14079 14086
imp 14087 89
imp 14088 89
imp 14071 14089
imp 14090 89
imp 14091 89
imp 262 14092
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 14100 13824
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
= 184 10915
imp 14106 89
all 14107
imp 14108 89
imp 14109 301
all 14110
all 14111
s 10084
* 14113 5
s 14114
= 751 14115
imp 14116 89
all 14117
imp 14118 89
* 1 14115
+ 14120 127
= 17 14121
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 14119 14126
imp 14127 89
imp 14128 89
imp 14112 14129
imp 14130 89
imp 14131 89
imp 262 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
imp 14140 4559
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14145 119
imp 14105 14146
all 14147
all 14148
imp 14063 14149
= 7 809
imp 14151 89
all 14152
imp 14153 89
+ 5366 776
= 184 14155
imp 14156 89
all 14157
imp 14158 89
imp 14159 301
all 14160
all 14161
+ 5290 598
s 14163
* 14164 5
s 14165
= 751 14166
imp 14167 89
all 14168
imp 14169 89
* 1 14166
+ 14171 127
= 17 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14170 14177
imp 14178 89
imp 14179 89
imp 14162 14180
imp 14181 89
imp 14182 89
imp 262 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 4621 1130
imp 1757 4639
all 14193
all 14194
imp 14195 2084
imp 14196 89
imp 14197 89
imp 262 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
all 14204
imp 14205 89
imp 14206 1262
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
imp 14211 4671
imp 14212 89
imp 14213 89
imp 3252 14214
imp 14215 89
imp 14216 89
imp 14192 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
imp 4616 14222
imp 4684 1023
imp 14224 89
imp 14223 14225
imp 14226 89
imp 14227 89
imp 14191 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
= 184 5366
imp 14234 89
all 14235
imp 14236 89
imp 14237 301
all 14238
all 14239
s 5290
* 14241 5
s 14242
= 751 14243
imp 14244 89
all 14245
imp 14246 89
* 1 14243
+ 14248 127
= 17 14249
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
imp 14247 14254
imp 14255 89
imp 14256 89
imp 14240 14257
imp 14258 89
imp 14259 89
imp 262 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
all 14266
imp 14267 89
imp 14268 4689
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 14273 119
imp 14233 14274
all 14275
all 14276
imp 14154 14277
all 14278
spec 3711 598 4599
spec 14279 142 14280
spec 14150 5 14281
+ 2841 17
= 14283 598
imp 14284 89
all 14285
imp 14286 89
imp 14287 89
imp 1028 14288
= 317 605
imp 14290 89
all 14291
imp 14292 89
= 5 450
imp 5800 14294
imp 14289 89
imp 14293 14296
imp 14297 89
imp 14295 14298
mp 14297 4599 4599
intro 14300
intro 14301
mp 14299 4599 14302
intro 14303
dne 14304
= 317 246
imp 14306 89
all 14307
imp 14308 89
imp 4078 330
imp 14309 14310
imp 123 330
imp 326 14312
all 14313
spec 140 51 4599
spec 14314 246 14315
spec 14311 598 14316
spec 117 51 4599
mp 14309 14317 14318
mp 2783 4599 4599
intro 14320
intro 14321
mp 2793 4599 14322
intro 14323
dne 14324
mp 2783 14319 14325
mp 14293 14305 14326
mp 1028 4599 4599
intro 14328
intro 14329
mp 14289 14327 14330
intro 14331
dne 14332
mp 1028 14282 14333
spec 14059 127 14334
spec 14010 1 14335
imp 858 13998
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
+ 9669 5
+ 9672 17
= 1 14343
imp 14299 89
imp 5800 1410
+ 9672 1
= 14347 598
imp 14348 89
imp 14063 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 14293 14354
imp 14355 89
imp 14346 14356
imp 14357 89
imp 5735 2795
= 317 776
imp 14360 89
all 14361
imp 14362 89
+ 3322 1
= 14364 605
imp 14365 89
imp 14154 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 14363 14371
imp 14372 89
imp 14359 14373
imp 14374 89
imp 5735 3067
+ 3331 5
= 14377 605
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 14063 14382
imp 14383 89
imp 14363 14384
imp 14385 89
imp 14376 14386
imp 14387 89
imp 14388 14348
imp 14375 14389
imp 5866 1021
= 7 1418
imp 14392 89
all 14393
imp 14394 89
+ 3318 1
= 14396 776
imp 14397 89
imp 14395 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 7825 14403
imp 14404 89
imp 14391 14405
imp 14406 89
imp 5866 2788
+ 9789 5
= 14409 776
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
imp 14154 14414
imp 14415 89
imp 7825 14416
imp 14417 89
imp 14408 14418
imp 14419 89
+ 4602 1
= 14421 605
imp 14420 14422
imp 14407 14423
all 14424
= 2546 809
imp 14426 89
imp 2545 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
imp 579 14432
imp 14433 89
imp 1024 14434
imp 14435 89
imp 1023 13286
= 2368 809
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 509 14442
imp 14443 89
imp 579 14444
imp 14445 89
imp 14437 14446
imp 14447 89
= 2353 776
imp 14448 14449
imp 14436 14450
all 14451
all 14452
spec 2615 450 4599
spec 14453 598 14454
spec 14425 142 14455
spec 14390 5 14456
mp 14358 14457 4599
mp 14345 14458 4599
refl 14342
law 14460
subst 14344 14342 450 14459 14461
subst 14341 450 14342 14462 4599
mp 13924 14336 14463
mp 13367 14464 4599
subst 13417 1 13415 13845 14465
mp 13416 4599 14466
intro 14467
gen 14468
mp 13369 13414 14469
intro 14470
dne 14471
mp 13242 4599 14472
intro 14473
gen 14474
mp 13223 13240 14475
intro 14476
dne 14477
intro 14478
intro 14479
gen 14480
gen 14481
intro 14482
intro 14483
gen 14484
gen 14485
gen 14486
mp 4209 13204 14487
intro 14488
* 809 1570
= 184 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 301
all 14495
all 14496
* 605 859
s 14498
* 14499 5
s 14500
= 751 14501
imp 14502 89
all 14503
imp 14504 89
* 1 14501
+ 14506 127
= 17 14507
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
imp 14505 14512
imp 14513 89
imp 14514 89
imp 14497 14515
imp 14516 89
imp 14517 89
imp 262 14518
imp 14519 89
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
imp 14526 3483
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
= 184 1570
imp 14532 89
all 14533
imp 14534 89
imp 14535 301
all 14536
all 14537
s 859
* 14539 5
s 14540
= 751 14541
imp 14542 89
all 14543
imp 14544 89
* 1 14541
+ 14546 127
= 17 14547
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
imp 14545 14552
imp 14553 89
imp 14554 89
imp 14538 14555
imp 14556 89
imp 14557 89
imp 262 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 14566 4164
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
+ 1 183
= 5 14572
imp 14571 14573
imp 14531 14574
all 14575
all 14576
imp 4174 14577
all 14578
* 776 0
= 184 14580
imp 14581 89
all 14582
imp 14583 89
imp 14584 301
all 14585
all 14586
* 598 0
s 14588
* 14589 5
s 14590
= 751 14591
imp 14592 89
all 14593
imp 14594 89
* 1 14591
+ 14596 127
= 17 14597
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
imp 14595 14602
imp 14603 89
imp 14604 89
imp 14587 14605
imp 14606 89
imp 14607 89
imp 262 14608
imp 14609 89
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
all 14614
imp 14615 89
imp 14616 3278
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 1323 3305
imp 14622 89
imp 14623 89
all 14624
imp 14625 89
= 5 10765
imp 14626 14627
imp 14621 14628
all 14629
all 14630
ind 4174
+ 5 0
= 1 14633
add0 1
law 14635
refl 10765
law 14637
subst 14634 10765 1 14636 14638
imp 1323 3278
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 1323 3420
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
imp 1323 4164
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
imp 14654 2592
imp 14649 14655
imp 1323 3639
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
imp 1323 3699
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
imp 14666 119
imp 14661 14667
all 14668
imp 14626 119
imp 14644 14670
all 14671
all 14672
spec 3315 0 4599
spec 14673 17 14674
spec 14669 5 14675
spec 14656 1 14676
imp 858 3420
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
* 17 0
mul0 17
law 14684
subst 14682 14683 0 14685 4599
mp 14644 14677 14686
mp 14626 14687 4599
subst 2592 1 10765 14639 14688
intro 14689
intro 14690
gen 14691
gen 14692
mp 14631 14632 14693
imp 3704 89
all 14695
* 1527 1418
= 184 14697
imp 14698 89
all 14699
imp 14700 89
imp 14701 301
all 14702
all 14703
s 4086
* 14705 5
s 14706
= 751 14707
imp 14708 89
all 14709
imp 14710 89
* 1 14707
+ 14712 127
= 17 14713
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
imp 14711 14718
imp 14719 89
imp 14720 89
imp 14704 14721
imp 14722 89
imp 14723 89
imp 262 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
imp 14732 1289
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
all 14738
imp 14739 89
spec 1298 434 4599
spec 14740 127 14741
+ 5 384
= 17 14743
= 7328 51
imp 14745 89
all 14746
imp 14747 89
imp 14748 1023
* 5 1429
s 14750
+ 14751 1
= 14752 287
imp 14753 89
all 14754
imp 14755 89
+ 292 14750
= 142 14757
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
imp 14756 14762
imp 14763 89
imp 281 14764
imp 1207 14765
all 14766
all 14767
imp 14768 1226
imp 14769 89
imp 14770 89
imp 262 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 1262
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
= 3331 5
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 1268 14789
imp 13281 14790
imp 14791 89
imp 14784 14792
imp 14793 89
imp 14794 89
imp 1246 14795
imp 14796 89
imp 14797 89
imp 14749 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
imp 2794 14803
imp 2794 89
imp 14805 1021
imp 14806 89
imp 14804 14807
imp 14808 89
imp 14809 89
imp 3371 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
all 14816
imp 11858 1289
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
spec 1298 127 4599
spec 14825 142 14826
+ 17 647
= 127 14828
imp 14748 1021
= 859 0
imp 14831 1021
imp 1028 14765
all 14833
all 14834
imp 14835 1063
imp 14836 89
imp 14837 89
imp 262 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
= 64 1404
imp 14847 89
imp 14846 14848
imp 14849 89
imp 14850 89
all 14851
imp 14852 89
imp 14831 89
imp 14854 14789
imp 13281 14855
imp 14856 89
imp 14853 14857
imp 14858 89
imp 14859 89
imp 14832 14860
imp 14861 89
imp 14862 89
imp 14830 14863
imp 14864 89
imp 14865 89
all 14866
imp 14867 89
imp 2794 14868
imp 14805 206
imp 14870 89
imp 14869 14871
imp 14872 89
imp 14873 89
all 14874
= 1404 0
imp 14876 1021
= 64 1570
imp 14878 89
imp 1161 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14876 89
imp 14885 1178
imp 1172 14886
imp 14887 89
imp 14884 14888
imp 14889 89
imp 14890 89
imp 14877 14891
imp 14892 89
imp 14893 89
imp 1129 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 1124 14899
imp 14900 1196
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
spec 1202 647 4599
spec 14905 450 14906
+ 127 649
= 142 14908
+ 25 51
+ 13 51
+ 142 859
= 14911 14912
+ 5 450
imp 13296 1130
imp 1757 13313
all 14916
all 14917
imp 14918 2084
imp 14919 89
imp 14920 89
imp 262 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
imp 14929 1262
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14934 13344
imp 14935 89
imp 14936 89
imp 3252 14937
imp 14938 89
imp 14939 89
imp 14915 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 13292 14945
imp 13357 1023
imp 14947 89
imp 14946 14948
imp 14949 89
imp 14950 89
imp 11858 14951
imp 14952 89
imp 14953 89
all 14954
imp 14955 89
* 1466 1527
= 184 14957
imp 14958 89
all 14959
imp 14960 89
imp 14961 301
all 14962
all 14963
s 3578
* 14965 5
s 14966
= 751 14967
imp 14968 89
all 14969
imp 14970 89
* 1 14967
+ 14972 127
= 17 14973
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
imp 14971 14978
imp 14979 89
imp 14980 89
imp 14964 14981
imp 14982 89
imp 14983 89
imp 262 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14992 13454
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
* 1429 1466
= 184 14998
imp 14999 89
all 15000
imp 15001 89
imp 15002 301
all 15003
all 15004
s 14697
* 15006 5
s 15007
= 751 15008
imp 15009 89
all 15010
imp 15011 89
* 1 15008
+ 15013 127
= 17 15014
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 15012 15019
imp 15020 89
imp 15021 89
imp 15005 15022
imp 15023 89
imp 15024 89
imp 262 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 13473 2795
imp 1531 13490
all 15035
all 15036
imp 15037 5313
imp 15038 89
imp 15039 89
imp 262 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 15048 1262
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 15053 13521
imp 15054 89
imp 15055 89
imp 11860 15056
imp 15057 89
imp 15058 89
imp 15034 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 13469 15064
imp 13534 1410
imp 15066 89
imp 15065 15067
imp 15068 89
imp 15069 89
imp 15033 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
imp 11942 13581
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
= 127 7119
imp 15080 15081
imp 15075 15082
* 1458 1429
= 184 15084
imp 15085 89
all 15086
imp 15087 89
imp 15088 301
all 15089
all 15090
s 14957
* 15092 5
s 15093
= 751 15094
imp 15095 89
all 15096
imp 15097 89
* 1 15094
+ 15099 127
= 17 15100
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
imp 15098 15105
imp 15106 89
imp 15107 89
imp 15091 15108
imp 15109 89
imp 15110 89
imp 262 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15119 13701
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
imp 4471 13743
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
= 5 10116
imp 15129 15130
imp 15124 15131
all 15132
spec 15133 17 4599
spec 15083 5 15134
mp 14997 15135 4599
mp 14956 15136 4599
subst 1238 17 14914 15137 8567
+ 17 598
+ 15139 5
+ 15140 51
+ 1 859
= 15141 15142
= 184 1672
imp 15144 89
all 15145
imp 15146 89
imp 15147 301
all 15148
all 15149
* 10931 5
s 15151
= 751 15152
imp 15153 89
all 15154
imp 15155 89
* 1 15152
+ 15157 127
= 17 15158
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 15156 15163
imp 15164 89
imp 15165 89
imp 15150 15166
imp 15167 89
imp 15168 89
imp 262 15169
imp 15170 89
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 15177 13919
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 13473 1410
imp 1566 13490
all 15184
all 15185
imp 15186 3360
imp 15187 89
imp 15188 89
imp 262 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
imp 15197 1262
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
imp 15202 13521
imp 15203 89
imp 15204 89
imp 3380 15205
imp 15206 89
imp 15207 89
imp 15183 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 13469 15213
imp 13534 1130
imp 15215 89
imp 15214 15216
imp 15217 89
imp 15218 89
imp 11942 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
= 184 1467
imp 15225 89
all 15226
imp 15227 89
imp 15228 301
all 15229
all 15230
* 11053 5
s 15232
= 751 15233
imp 15234 89
all 15235
imp 15236 89
* 1 15233
+ 15238 127
= 17 15239
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
imp 15237 15244
imp 15245 89
imp 15246 89
imp 15231 15247
imp 15248 89
imp 15249 89
imp 262 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 15258 13998
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
imp 13296 1021
imp 1028 13313
all 15265
all 15266
imp 15267 1063
imp 15268 89
imp 15269 89
imp 262 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15278 14879
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
imp 14885 13341
imp 13336 15284
imp 15285 89
imp 15283 15286
imp 15287 89
imp 15288 89
imp 14877 15289
imp 15290 89
imp 15291 89
imp 15264 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 13292 15297
imp 13357 206
imp 15299 89
imp 15298 15300
imp 15301 89
= 142 25
imp 15302 15303
imp 15263 15304
imp 15224 15305
imp 13639 2795
imp 1531 13656
all 15308
all 15309
imp 15310 5313
imp 15311 89
imp 15312 89
imp 262 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 15321 1262
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15326 13683
imp 15327 89
imp 15328 89
imp 11860 15329
imp 15330 89
imp 15331 89
imp 15307 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
imp 13635 15337
imp 13696 1410
imp 15339 89
imp 15338 15340
imp 15341 89
imp 15342 89
imp 4471 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
= 184 1430
imp 15349 89
all 15350
imp 15351 89
imp 15352 301
all 15353
all 15354
* 11144 5
s 15356
= 751 15357
imp 15358 89
all 15359
imp 15360 89
* 1 15357
+ 15362 127
= 17 15363
imp 15364 89
all 15365
imp 15366 89
imp 15367 89
imp 15361 15368
imp 15369 89
imp 15370 89
imp 15355 15371
imp 15372 89
imp 15373 89
imp 262 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 15382 13701
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
imp 13473 1021
= 1570 0
imp 15389 1021
imp 1028 13490
all 15391
all 15392
imp 15393 1063
imp 15394 89
imp 15395 89
imp 262 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
= 64 1535
imp 15405 89
imp 15404 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
imp 15389 89
imp 15412 13518
imp 13513 15413
imp 15414 89
imp 15411 15415
imp 15416 89
imp 15417 89
imp 15390 15418
imp 15419 89
imp 15420 89
imp 15388 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 13469 15426
imp 13534 206
imp 15428 89
imp 15427 15429
imp 15430 89
= 5 128
imp 15431 15432
imp 15387 15433
imp 15348 15434
all 15435
imp 4491 1410
imp 1566 4509
all 15438
all 15439
imp 15440 3360
imp 15441 89
imp 15442 89
imp 262 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 15451 1262
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15456 4541
imp 15457 89
imp 15458 89
imp 3380 15459
imp 15460 89
imp 15461 89
imp 15437 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 4486 15467
imp 4554 1130
imp 15469 89
imp 15468 15470
imp 15471 89
imp 15472 89
imp 4590 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
= 184 5811
imp 15479 89
all 15480
imp 15481 89
imp 15482 301
all 15483
all 15484
s 1467
* 15486 5
s 15487
= 751 15488
imp 15489 89
all 15490
imp 15491 89
* 1 15488
+ 15493 127
= 17 15494
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
imp 15492 15499
imp 15500 89
imp 15501 89
imp 15485 15502
imp 15503 89
imp 15504 89
imp 262 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
imp 15513 13824
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
imp 13639 1021
= 1535 0
imp 15520 1021
imp 1028 13656
all 15522
all 15523
imp 15524 1063
imp 15525 89
imp 15526 89
imp 262 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
= 64 3426
imp 15536 89
imp 15535 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
imp 15520 89
imp 15543 13680
imp 4475 15544
imp 15545 89
imp 15542 15546
imp 15547 89
imp 15548 89
imp 15521 15549
imp 15550 89
imp 15551 89
imp 15519 15552
imp 15553 89
imp 15554 89
all 15555
imp 15556 89
imp 13635 15557
imp 13696 206
imp 15559 89
imp 15558 15560
imp 15561 89
imp 15562 3518
imp 15518 15563
imp 15478 15564
all 15565
all 15566
imp 4901 3420
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
= 184 5813
imp 15573 89
all 15574
imp 15575 89
imp 15576 301
all 15577
all 15578
s 1430
* 15580 5
s 15581
= 751 15582
imp 15583 89
all 15584
imp 15585 89
* 1 15582
+ 15587 127
= 17 15588
imp 15589 89
all 15590
imp 15591 89
imp 15592 89
imp 15586 15593
imp 15594 89
imp 15595 89
imp 15579 15596
imp 15597 89
imp 15598 89
imp 262 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
imp 15607 3483
imp 15608 89
imp 15609 89
all 15610
imp 15611 89
= 3426 0
imp 15613 1021
= 64 1672
imp 15615 89
imp 2060 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 15613 89
imp 15622 2068
imp 2030 15623
imp 15624 89
imp 15621 15625
imp 15626 89
imp 15627 89
imp 15614 15628
imp 15629 89
imp 15630 89
imp 3161 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
imp 3250 15636
imp 15637 3515
imp 15638 89
imp 15639 3518
imp 15612 15640
imp 15572 15641
all 15642
all 15643
all 15644
spec 3525 450 4599
spec 15645 598 15646
spec 15567 5 15647
spec 15436 127 15648
spec 15306 1 15649
mp 14956 15650 4599
mp 15182 15651 4599
mp 14873 15652 4599
subst 3244 127 8 15653 8167
= 15141 1
+ 1 14914
+ 51 15656
+ 8 649
+ 18 859
= 1 15659
= 15659 1
+ 51 450
+ 13 15662
+ 5 17
+ 51 598
+ 15664 15665
= 15666 1
+ 51 14914
+ 1 15668
+ 5 317
+ 51 8
= 15670 15671
spec 34 1 4599
spec 33 51 15673
spec 15672 14914 15674
+ 5 15662
+ 1 15676
+ 17 15665
+ 5 15678
= 15679 8
+ 17 317
+ 51 25
= 15681 15682
+ 127 8
+ 5 128
= 15684 15685
all 15686
spec 34 5 4599
spec 15687 51 15688
spec 15683 450 15689
refl 15677
law 15691
subst 15680 15676 15668 15690 15692
+ 15664 1
= 15694 31
spec 23 1 4599
spec 22 5 15696
spec 15695 15662 15697
subst 15667 15677 15669 15693 15698
subst 15667 15669 15657 15675 15699
+ 13 649
+ 15664 859
= 15702 15694
= 859 1
+ 450 51
= 1412 7119
spec 15 450 4599
spec 15706 51 15707
+ 598 51
= 1 15709
= 15709 1
+ 450 0
s 15712
+ 598 0
s 15714
= 15715 208
add0 450
law 15717
refl 15713
law 15719
subst 15716 15712 450 15718 15720
addS 450 0
law 15722
subst 15711 15713 649 15721 15723
refl 15705
law 15725
subst 15710 15705 649 15724 15726
subst 15704 15705 15662 15708 15727
refl 15701
law 15729
subst 15703 649 15662 15728 15730
= 15659 15142
= 25 42
spec 15 5 4599
spec 15733 1 15734
refl 15658
law 15736
subst 15732 8 13 15735 15737
subst 15661 15701 15663 15731 15738
subst 15661 15663 15657 15700 15739
subst 15660 15658 15657 15740 15737
+ 15656 51
+ 5 15139
+ 15743 51
= 15744 1
+ 14914 51
+ 1 15746
+ 15139 51
+ 5 15748
= 15749 8
= 15748 1
+ 5 15705
+ 17 15709
= 15753 25
refl 15752
law 15755
subst 15754 15705 15662 15708 15756
+ 15139 1
+ 17 1412
= 15758 15759
= 174 15684
all 15761
spec 23 5 4599
spec 15762 450 15763
spec 15760 51 15764
subst 15751 15752 15676 15757 15765
subst 15751 15676 15668 15690 15766
refl 15747
law 15768
subst 15750 15746 15668 15767 15769
+ 15743 1
+ 5 15758
= 15771 15772
spec 22 14914 15696
spec 15773 51 15774
subst 15745 15747 15669 15770 15775
subst 15745 15669 15657 15675 15776
= 15141 3941
+ 14914 1
= 15140 1
+ 5 7118
spec 15687 1 15688
spec 32 450 15782
+ 5 1620
+ 17 11627
= 15785 25
spec 15706 1 15707
refl 15784
law 15788
subst 15786 1620 7118 15787 15789
spec 15760 1 15764
subst 15780 15784 15781 15790 15791
subst 15780 15781 15656 15783 15792
+ 15779 51
refl 15794
law 15795
subst 15778 15779 15656 15793 15796
subst 15655 15742 15657 15777 15797
subst 15655 15657 15658 15741 15798
subst 15143 8 127 15654 15799
subst 14913 14914 17 15138 15800
* 1466 1672
= 184 15802
imp 15803 89
all 15804
imp 15805 89
imp 15806 301
all 15807
all 15808
s 3951
* 15810 5
s 15811
= 751 15812
imp 15813 89
all 15814
imp 15815 89
* 1 15812
+ 15817 127
= 17 15818
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 15816 15823
imp 15824 89
imp 15825 89
imp 15809 15826
imp 15827 89
imp 15828 89
imp 262 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 13296 5800
imp 6855 13313
all 15839
all 15840
imp 15841 6874
imp 15842 89
imp 15843 89
imp 262 15844
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 15852 1262
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
imp 15857 13344
imp 15858 89
imp 15859 89
imp 6851 15860
imp 15861 89
imp 15862 89
imp 15838 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 13292 15868
imp 13357 2795
imp 15870 89
imp 15869 15871
imp 15872 89
imp 15873 89
imp 15837 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
* 1429 1467
= 184 15880
imp 15881 89
all 15882
imp 15883 89
imp 15884 301
all 15885
all 15886
* 1527 3426
s 15888
* 15889 5
s 15890
= 751 15891
imp 15892 89
all 15893
imp 15894 89
* 1 15891
+ 15896 127
= 17 15897
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
imp 15895 15902
imp 15903 89
imp 15904 89
imp 15887 15905
imp 15906 89
imp 15907 89
imp 262 15908
imp 15909 89
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
all 15914
imp 15915 89
imp 13473 5735
imp 1668 13490
all 15918
all 15919
imp 15920 4460
imp 15921 89
imp 15922 89
imp 262 15923
imp 15924 89
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
imp 15931 1262
imp 15932 89
imp 15933 89
all 15934
imp 15935 89
imp 15936 13521
imp 15937 89
imp 15938 89
imp 5737 15939
imp 15940 89
imp 15941 89
imp 15917 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 13469 15947
imp 13534 5800
imp 15949 89
imp 15948 15950
imp 15951 89
imp 15952 89
imp 15916 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
+ 128 51
= 450 15959
imp 15302 15960
imp 15075 15961
imp 15958 15962
* 1458 1430
= 184 15964
imp 15965 89
all 15966
imp 15967 89
imp 15968 301
all 15969
all 15970
s 15802
* 15972 5
s 15973
= 751 15974
imp 15975 89
all 15976
imp 15977 89
* 1 15974
+ 15979 127
= 17 15980
imp 15981 89
all 15982
imp 15983 89
imp 15984 89
imp 15978 15985
imp 15986 89
imp 15987 89
imp 15971 15988
imp 15989 89
imp 15990 89
imp 262 15991
imp 15992 89
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
all 15997
imp 15998 89
imp 13639 5866
imp 1462 13656
all 16001
all 16002
imp 16003 4579
imp 16004 89
imp 16005 89
imp 262 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 16014 1262
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 16019 13683
imp 16020 89
imp 16021 89
imp 5868 16022
imp 16023 89
imp 16024 89
imp 16000 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
imp 13635 16030
imp 13696 5735
imp 16032 89
imp 16031 16033
imp 16034 89
imp 16035 89
imp 15999 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
= 598 4064
imp 15431 16042
imp 15124 16043
imp 16041 16044
all 16045
* 1420 5811
= 184 16047
imp 16048 89
all 16049
imp 16050 89
imp 16051 301
all 16052
all 16053
s 15880
* 16055 5
s 16056
= 751 16057
imp 16058 89
all 16059
imp 16060 89
* 1 16057
+ 16062 127
= 17 16063
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
imp 16061 16068
imp 16069 89
imp 16070 89
imp 16054 16071
imp 16072 89
imp 16073 89
imp 262 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 16082 15473
imp 16083 89
imp 16084 89
all 16085
imp 16086 89
* 1420 1458
= 184 16088
imp 16089 89
all 16090
imp 16091 89
imp 16092 301
all 16093
all 16094
s 14998
* 16096 5
s 16097
= 751 16098
imp 16099 89
all 16100
imp 16101 89
* 1 16098
+ 16103 127
= 17 16104
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
imp 16102 16109
imp 16110 89
imp 16111 89
imp 16095 16112
imp 16113 89
imp 16114 89
imp 262 16115
imp 16116 89
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
imp 16123 13824
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
imp 15562 4065
imp 16128 16129
imp 16087 16130
all 16131
all 16132
* 4828 1535
= 184 16134
imp 16135 89
all 16136
imp 16137 89
imp 16138 301
all 16139
all 16140
* 1458 1404
s 16142
* 16143 5
s 16144
= 751 16145
imp 16146 89
all 16147
imp 16148 89
* 1 16145
+ 16150 127
= 17 16151
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
imp 16149 16156
imp 16157 89
imp 16158 89
imp 16141 16159
imp 16160 89
imp 16161 89
imp 262 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 4621 1410
imp 1566 4639
all 16172
all 16173
imp 16174 3360
imp 16175 89
imp 16176 89
imp 262 16177
imp 16178 89
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
imp 16185 1262
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 16190 4671
imp 16191 89
imp 16192 89
imp 3380 16193
imp 16194 89
imp 16195 89
imp 16171 16196
imp 16197 89
imp 16198 89
all 16199
imp 16200 89
imp 4616 16201
imp 4684 1130
imp 16203 89
imp 16202 16204
imp 16205 89
imp 16206 89
imp 16170 16207
imp 16208 89
imp 16209 89
all 16210
imp 16211 89
imp 14268 14228
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
imp 4491 1021
imp 1028 4509
all 16219
all 16220
imp 16221 1063
imp 16222 89
imp 16223 89
imp 262 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16232 4038
imp 16233 89
imp 16234 89
all 16235
imp 16236 89
imp 4044 4538
imp 4532 16238
imp 16239 89
imp 16237 16240
imp 16241 89
imp 16242 89
imp 4036 16243
imp 16244 89
imp 16245 89
imp 16218 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 4486 16251
imp 4554 206
imp 16253 89
imp 16252 16254
imp 16255 89
imp 16256 4065
imp 16217 16257
imp 16212 16258
all 16259
all 16260
all 16261
imp 13292 16262
spec 4073 598 4599
spec 16263 450 16264
mp 2794 16265 4599
spec 16133 142 16266
spec 16046 17 16267
spec 15963 1 16268
mp 15879 16269 4599
mp 14997 16270 4599
mp 14873 16271 4599
subst 7117 14910 14908 15801 16272
mp 14909 4599 16273
intro 16274
gen 16275
mp 14875 14907 16276
intro 16277
dne 16278
mp 14829 4599 16279
intro 16280
gen 16281
mp 14817 14827 16282
intro 16283
dne 16284
mp 14744 4599 16285
intro 16286
gen 16287
mp 14696 14742 16288
intro 16289
dne 16290
intro 16291
intro 16292
gen 16293
gen 16294
intro 16295
gen 16296
mp 14579 14694 16297
intro 16298
gen 16299
mp 4177 14489 16300
intro 16301
= 450 208
imp 16303 89
all 16304
= 317 450
imp 16306 89
all 16307
imp 16308 89
spec 423 142 4599
spec 14311 142 14316
mp 14309 16311 14318
mp 2030 4599 4599
intro 16313
intro 16314
mp 3377 4599 16315
intro 16316
dne 16317
mp 2030 16312 16318
mp 16309 16310 16319
+ 18 51
= 127 16321
+ 14957 605
= 184 16323
imp 16324 89
all 16325
imp 16326 89
imp 16327 301
all 16328
all 16329
+ 3578 450
s 16331
* 16332 5
s 16333
= 751 16334
imp 16335 89
all 16336
imp 16337 89
* 1 16334
+ 16339 127
= 17 16340
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
imp 16338 16345
imp 16346 89
imp 16347 89
imp 16330 16348
imp 16349 89
imp 16350 89
imp 262 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
all 16357
imp 16358 89
imp 16359 13362
imp 16360 89
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
all 16365
+ 14998 776
= 184 16367
imp 16368 89
all 16369
imp 16370 89
imp 16371 301
all 16372
all 16373
+ 14697 598
s 16375
* 16376 5
s 16377
= 751 16378
imp 16379 89
all 16380
imp 16381 89
* 1 16378
+ 16383 127
= 17 16384
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
imp 16382 16389
imp 16390 89
imp 16391 89
imp 16374 16392
imp 16393 89
imp 16394 89
imp 262 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
imp 16403 1289
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
+ 2898 1
spec 1298 16412 4599
spec 16411 450 16413
+ 2895 51
= 142 16415
= 3959 0
imp 16417 1021
= 64 14490
imp 16419 89
imp 15278 16420
imp 16421 89
imp 16422 89
all 16423
imp 16424 89
imp 16417 89
imp 16426 13341
imp 13336 16427
imp 16428 89
imp 16425 16429
imp 16430 89
imp 16431 89
imp 16418 16432
imp 16433 89
imp 16434 89
imp 15264 16435
imp 16436 89
imp 16437 89
all 16438
imp 16439 89
imp 13292 16440
imp 16441 15300
imp 16442 89
imp 16443 89
all 16444
= 14490 0
imp 16446 1021
= 64 3951
imp 16448 89
imp 1161 16449
imp 16450 89
imp 16451 89
all 16452
imp 16453 89
imp 16446 89
imp 16455 1178
imp 1172 16456
imp 16457 89
imp 16454 16458
imp 16459 89
imp 16460 89
imp 16447 16461
imp 16462 89
imp 16463 89
imp 1129 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
imp 1124 16469
imp 16470 1196
imp 16471 89
imp 16472 89
all 16473
imp 16474 89
* 598 649
spec 1202 16476 4599
spec 16475 598 16477
+ 142 127
+ 16479 51
= 450 16480
= 598 1
+ 4604 51
= 13 16483
imp 15033 13998
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
imp 16403 13539
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
+ 15084 809
= 184 16495
imp 16496 89
all 16497
imp 16498 89
imp 16499 301
all 16500
all 16501
s 16323
* 16503 5
s 16504
= 751 16505
imp 16506 89
all 16507
imp 16508 89
* 1 16505
+ 16510 127
= 17 16511
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
imp 16509 16516
imp 16517 89
imp 16518 89
imp 16502 16519
imp 16520 89
imp 16521 89
imp 262 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
imp 13639 1410
imp 1566 13656
all 16532
all 16533
imp 16534 3360
imp 16535 89
imp 16536 89
imp 262 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 16545 1262
imp 16546 89
imp 16547 89
all 16548
imp 16549 89
imp 16550 13683
imp 16551 89
imp 16552 89
imp 3380 16553
imp 16554 89
imp 16555 89
imp 16531 16556
imp 16557 89
imp 16558 89
all 16559
imp 16560 89
imp 13635 16561
imp 13696 1130
imp 16563 89
imp 16562 16564
imp 16565 89
imp 16566 89
imp 16530 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 15119 13743
imp 16573 89
imp 16574 89
all 16575
imp 16576 89
imp 16577 2592
imp 16572 16578
+ 16088 1418
= 184 16580
imp 16581 89
all 16582
imp 16583 89
imp 16584 301
all 16585
all 16586
s 16367
* 16588 5
s 16589
= 751 16590
imp 16591 89
all 16592
imp 16593 89
* 1 16590
+ 16595 127
= 17 16596
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
imp 16594 16601
imp 16602 89
imp 16603 89
imp 16587 16604
imp 16605 89
imp 16606 89
imp 262 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 16615 13824
imp 16616 89
imp 16617 89
all 16618
imp 16619 89
imp 16123 4559
imp 16621 89
imp 16622 89
all 16623
imp 16624 89
imp 16625 119
imp 16620 16626
all 16627
* 4828 1420
+ 16629 776
= 184 16630
imp 16631 89
all 16632
imp 16633 89
imp 16634 301
all 16635
all 16636
+ 15084 598
s 16638
* 16639 5
s 16640
= 751 16641
imp 16642 89
all 16643
imp 16644 89
* 1 16641
+ 16646 127
= 17 16647
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
imp 16645 16652
imp 16653 89
imp 16654 89
imp 16637 16655
imp 16656 89
imp 16657 89
imp 262 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
imp 16666 14228
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
= 184 16629
imp 16672 89
all 16673
imp 16674 89
imp 16675 301
all 16676
all 16677
s 15084
* 16679 5
s 16680
= 751 16681
imp 16682 89
all 16683
imp 16684 89
* 1 16681
+ 16686 127
= 17 16687
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
imp 16685 16692
imp 16693 89
imp 16694 89
imp 16678 16695
imp 16696 89
imp 16697 89
imp 262 16698
imp 16699 89
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
imp 16706 4689
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
imp 16711 119
imp 16671 16712
all 16713
all 16714
imp 14154 16715
* 4493 809
+ 16717 776
= 184 16718
imp 16719 89
all 16720
imp 16721 89
imp 16722 301
all 16723
all 16724
+ 5376 598
s 16726
* 16727 5
s 16728
= 751 16729
imp 16730 89
all 16731
imp 16732 89
* 1 16729
+ 16734 127
= 17 16735
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
imp 16733 16740
imp 16741 89
imp 16742 89
imp 16725 16743
imp 16744 89
imp 16745 89
imp 262 16746
imp 16747 89
imp 16748 89
all 16749
imp 16750 89
imp 16751 89
all 16752
imp 16753 89
imp 4752 1130
imp 1757 4770
all 16756
all 16757
imp 16758 2084
imp 16759 89
imp 16760 89
imp 262 16761
imp 16762 89
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
imp 16769 1262
imp 16770 89
imp 16771 89
all 16772
imp 16773 89
imp 16774 4802
imp 16775 89
imp 16776 89
imp 3252 16777
imp 16778 89
imp 16779 89
imp 16755 16780
imp 16781 89
imp 16782 89
all 16783
imp 16784 89
imp 4747 16785
imp 4815 1023
imp 16787 89
imp 16786 16788
imp 16789 89
imp 16790 89
imp 16754 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
= 184 16717
imp 16797 89
all 16798
imp 16799 89
imp 16800 301
all 16801
all 16802
s 5376
* 16804 5
s 16805
= 751 16806
imp 16807 89
all 16808
imp 16809 89
* 1 16806
+ 16811 127
= 17 16812
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
imp 16810 16817
imp 16818 89
imp 16819 89
imp 16803 16820
imp 16821 89
imp 16822 89
imp 262 16823
imp 16824 89
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
imp 16831 4820
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 16836 119
imp 16796 16837
all 16838
all 16839
imp 14395 16840
all 16841
spec 3711 605 4599
spec 16842 598 16843
spec 16716 17 16844
= 648 5
imp 16846 89
all 16847
imp 16848 89
refl 605
law 16850
subst 13286 605 183 4599 16851
spec 107 183 4599
subst 16849 183 605 16852 16853
mp 4335 16845 16854
spec 16628 5 16855
spec 16579 142 16856
mp 16494 16857 4599
mp 16489 16858 4599
subst 1118 5 142 16859 10506
= 1620 16483
+ 127 51
imp 14876 1410
imp 13432 14879
imp 16864 89
imp 16865 89
all 16866
imp 16867 89
imp 16868 15286
imp 16869 89
imp 16870 89
imp 16863 16871
imp 16872 89
imp 16873 89
imp 13418 16874
imp 16875 89
imp 16876 89
all 16877
imp 16878 89
imp 16446 1023
imp 13559 16449
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
imp 16455 13518
imp 13513 16886
imp 16887 89
imp 16885 16888
imp 16889 89
imp 16890 89
imp 16880 16891
imp 16892 89
imp 16893 89
imp 13545 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 15426 3942
imp 16899 16900
= 3951 0
imp 16902 1023
= 64 15888
imp 16904 89
imp 13721 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
imp 16902 89
imp 16911 13680
imp 4475 16912
imp 16913 89
imp 16910 16914
imp 16915 89
imp 16916 89
imp 16903 16917
imp 16918 89
imp 16919 89
imp 13707 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 15557 3942
imp 16925 16926
all 16927
* 1527 127
= 16929 0
imp 16930 1023
* 1466 142
= 64 16932
imp 16933 89
imp 4523 16934
imp 16935 89
imp 16936 89
all 16937
imp 16938 89
imp 16930 89
imp 16940 4538
imp 4532 16941
imp 16942 89
imp 16939 16943
imp 16944 89
imp 16945 89
imp 16931 16946
imp 16947 89
imp 16948 89
imp 4492 16949
imp 16950 89
imp 16951 89
all 16952
imp 16953 89
imp 16232 1163
imp 16955 89
imp 16956 89
all 16957
imp 16958 89
imp 1173 4538
imp 4532 16960
imp 16961 89
imp 16959 16962
imp 16963 89
imp 16964 89
imp 1131 16965
imp 16966 89
imp 16967 89
imp 16218 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
imp 16973 3942
imp 16954 16974
all 16975
all 16976
imp 207 16977
imp 13336 16978
spec 3949 605 4599
spec 16979 859 16980
mp 13281 4599 4599
intro 16982
intro 16983
mp 13291 4599 16984
intro 16985
dne 16986
mp 13281 16981 16987
= 0 859
= 317 1404
imp 16990 89
all 16991
imp 16992 89
spec 7828 859 7829
spec 321 598 4599
mp 16993 16994 16995
= 1 1404
refl 859
law 16998
subst 16997 859 0 4599 16999
mp 16989 16996 17000
intro 17001
mp 14854 16988 17002
spec 16928 1 17003
spec 16901 127 17004
mp 16441 4599 4599
intro 17006
intro 17007
mp 16442 4599 17008
intro 17009
dne 17010
mp 13292 17011 4599
mp 16440 17005 17012
imp 13292 16879
imp 17014 13451
mp 17014 4599 4599
intro 17016
intro 17017
mp 17015 4599 17018
intro 17019
dne 17020
mp 13292 17021 4599
mp 16879 17013 17022
subst 4079 1 16862 17023 8179
+ 142 51
+ 450 17025
= 17026 1
+ 127 142
+ 51 17028
= 1 16483
= 16483 1
+ 17028 51
+ 142 450
+ 17033 51
= 17034 1
+ 51 142
+ 127 17036
+ 142 317
+ 51 143
= 17038 17039
+ 450 8
= 17041 15784
all 17042
spec 34 127 4599
spec 17043 51 17044
spec 17040 142 17045
+ 127 17025
+ 142 15705
= 17048 143
= 1620 7118
spec 15 142 4599
spec 17050 51 17051
refl 17047
law 17053
subst 17049 17025 17036 17052 17054
+ 17033 1
+ 142 1620
= 17056 17057
+ 561 1
= 17059 17041
all 17060
spec 23 127 4599
spec 17061 142 17062
spec 17058 51 17063
subst 17035 17047 17037 17055 17064
subst 17035 17037 17029 17046 17065
= 16483 3941
spec 17050 127 17051
refl 16480
law 17069
subst 17067 16479 17028 17068 17070
subst 17031 17032 17029 17066 17071
subst 17030 16480 17029 17072 17070
+ 51 127
+ 142 17074
+ 450 17036
= 17076 1
+ 51 16479
+ 51 4604
= 17079 317
refl 17078
law 17081
subst 17080 16479 17028 17068 17082
+ 450 317
+ 51 1620
= 17084 17085
+ 598 8
+ 5 1412
= 17087 17088
all 17089
spec 34 142 4599
spec 17090 51 17091
spec 17086 127 17092
subst 17077 17078 17029 17083 17093
= 17026 1620
+ 1 142
= 143 17096
spec 15 127 4599
spec 17097 51 17098
+ 142 16862
refl 17100
law 17101
subst 17095 16862 17074 17099 17102
subst 17027 17075 17029 17094 17103
subst 17027 17029 16480 17073 17104
subst 16861 16862 1 17024 17105
subst 16484 142 5 16860 17106
+ 3587 127
s 17108
= 17109 0
imp 17110 1021
+ 4086 142
s 17112
= 64 17113
imp 17114 89
imp 15278 17115
imp 17116 89
imp 17117 89
all 17118
imp 17119 89
imp 17110 89
imp 17121 13341
imp 13336 17122
imp 17123 89
imp 17120 17124
imp 17125 89
imp 17126 89
imp 17111 17127
imp 17128 89
imp 17129 89
imp 15264 17130
imp 17131 89
imp 17132 89
all 17133
imp 17134 89
imp 13292 17135
imp 17136 15300
imp 17137 89
= 184 16588
imp 17139 89
all 17140
imp 17141 89
imp 17142 301
all 17143
all 17144
s 16376
* 17146 5
s 17147
= 751 17148
imp 17149 89
all 17150
imp 17151 89
* 1 17148
+ 17153 127
= 17 17154
imp 17155 89
all 17156
imp 17157 89
imp 17158 89
imp 17152 17159
imp 17160 89
imp 17161 89
imp 17145 17162
imp 17163 89
imp 17164 89
imp 262 17165
imp 17166 89
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
all 17171
imp 17172 89
imp 17173 15953
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
s 16495
= 184 17179
imp 17180 89
all 17181
imp 17182 89
imp 17183 301
all 17184
all 17185
s 16503
* 17187 5
s 17188
= 751 17189
imp 17190 89
all 17191
imp 17192 89
* 1 17189
+ 17194 127
= 17 17195
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
imp 17193 17200
imp 17201 89
imp 17202 89
imp 17186 17203
imp 17204 89
imp 17205 89
imp 262 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 17214 16036
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
= 17113 0
imp 17220 1021
= 64 16332
imp 17222 89
imp 15404 17223
imp 17224 89
imp 17225 89
all 17226
imp 17227 89
imp 17220 89
imp 17229 13518
imp 13513 17230
imp 17231 89
imp 17228 17232
imp 17233 89
imp 17234 89
imp 17221 17235
imp 17236 89
imp 17237 89
imp 15388 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 13469 17243
imp 17244 15429
imp 17245 89
= 598 25
imp 17246 17247
imp 17219 17248
imp 16572 17249
imp 4491 2795
imp 1531 4509
all 17252
all 17253
imp 17254 5313
imp 17255 89
imp 17256 89
imp 262 17257
imp 17258 89
imp 17259 89
all 17260
imp 17261 89
imp 17262 89
all 17263
imp 17264 89
imp 17265 1262
imp 17266 89
imp 17267 89
all 17268
imp 17269 89
imp 17270 4541
imp 17271 89
imp 17272 89
imp 11860 17273
imp 17274 89
imp 17275 89
imp 17251 17276
imp 17277 89
imp 17278 89
all 17279
imp 17280 89
imp 4486 17281
imp 4554 1410
imp 17283 89
imp 17282 17284
imp 17285 89
imp 17286 89
imp 16615 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
s 16580
= 184 17293
imp 17294 89
all 17295
imp 17296 89
imp 17297 301
all 17298
all 17299
s 16588
* 17301 5
s 17302
= 751 17303
imp 17304 89
all 17305
imp 17306 89
* 1 17303
+ 17308 127
= 17 17309
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
imp 17307 17314
imp 17315 89
imp 17316 89
imp 17300 17317
imp 17318 89
imp 17319 89
imp 262 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
all 17326
imp 17327 89
imp 17328 13824
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
= 16332 0
imp 17334 1021
= 64 16376
imp 17336 89
imp 15535 17337
imp 17338 89
imp 17339 89
all 17340
imp 17341 89
imp 17334 89
imp 17343 13680
imp 4475 17344
imp 17345 89
imp 17342 17346
imp 17347 89
imp 17348 89
imp 17335 17349
imp 17350 89
imp 17351 89
imp 15519 17352
imp 17353 89
imp 17354 89
all 17355
imp 17356 89
imp 13635 17357
imp 17358 15560
imp 17359 89
imp 17360 15432
imp 17333 17361
imp 17292 17362
all 17363
+ 16629 1527
= 184 17365
imp 17366 89
all 17367
imp 17368 89
imp 17369 301
all 17370
all 17371
* 17179 5
s 17373
= 751 17374
imp 17375 89
all 17376
imp 17377 89
* 1 17374
+ 17379 127
= 17 17380
imp 17381 89
all 17382
imp 17383 89
imp 17384 89
imp 17378 17385
imp 17386 89
imp 17387 89
imp 17372 17388
imp 17389 89
imp 17390 89
imp 262 17391
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
imp 17399 16207
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
s 17365
= 184 17405
imp 17406 89
all 17407
imp 17408 89
imp 17409 301
all 17410
all 17411
s 17179
* 17413 5
s 17414
= 751 17415
imp 17416 89
all 17417
imp 17418 89
* 1 17415
+ 17420 127
= 17 17421
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
imp 17419 17426
imp 17427 89
imp 17428 89
imp 17412 17429
imp 17430 89
imp 17431 89
imp 262 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17440 14228
imp 17441 89
imp 17442 89
all 17443
imp 17444 89
= 16376 0
imp 17446 1021
= 64 16503
imp 17448 89
imp 16232 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
imp 17446 89
imp 17455 4538
imp 4532 17456
imp 17457 89
imp 17454 17458
imp 17459 89
imp 17460 89
imp 17447 17461
imp 17462 89
imp 17463 89
imp 16218 17464
imp 17465 89
imp 17466 89
all 17467
imp 17468 89
imp 4486 17469
imp 17470 16254
imp 17471 89
imp 17472 3518
imp 17445 17473
imp 17404 17474
all 17475
all 17476
* 4493 4828
+ 17478 1466
= 184 17479
imp 17480 89
all 17481
imp 17482 89
imp 17483 301
all 17484
all 17485
* 17293 5
s 17487
= 751 17488
imp 17489 89
all 17490
imp 17491 89
* 1 17488
+ 17493 127
= 17 17494
imp 17495 89
all 17496
imp 17497 89
imp 17498 89
imp 17492 17499
imp 17500 89
imp 17501 89
imp 17486 17502
imp 17503 89
imp 17504 89
imp 262 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17513 3420
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
s 17479
= 184 17519
imp 17520 89
all 17521
imp 17522 89
imp 17523 301
all 17524
all 17525
s 17293
* 17527 5
s 17528
= 751 17529
imp 17530 89
all 17531
imp 17532 89
* 1 17529
+ 17534 127
= 17 17535
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
imp 17533 17540
imp 17541 89
imp 17542 89
imp 17526 17543
imp 17544 89
imp 17545 89
imp 262 17546
imp 17547 89
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
all 17552
imp 17553 89
imp 17554 3483
imp 17555 89
imp 17556 89
all 17557
imp 17558 89
= 16503 0
imp 17560 1021
= 64 16588
imp 17562 89
imp 2060 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 17560 89
imp 17569 2068
imp 2030 17570
imp 17571 89
imp 17568 17572
imp 17573 89
imp 17574 89
imp 17561 17575
imp 17576 89
imp 17577 89
imp 3161 17578
imp 17579 89
imp 17580 89
all 17581
imp 17582 89
imp 3250 17583
imp 17584 3515
imp 17585 89
imp 17586 3518
imp 17559 17587
imp 17518 17588
all 17589
all 17590
all 17591
+ 4094 17
spec 3525 17593 4599
spec 17592 605 17594
spec 17477 5 17595
spec 17364 450 17596
spec 17250 1 17597
mp 16494 17598 4599
imp 858 16036
imp 17600 89
imp 17601 89
all 17602
imp 17603 89
s 17593
= 1 17109
* 1 605
+ 17607 127
s 17608
* 1 1404
= 17609 17610
+ 10448 127
s 17612
= 17613 1
* 17 598
+ 17615 598
+ 17 17616
+ 51 17617
* 183 859
* 384 1404
= 1 17620
= 17620 1
+ 51 17
* 17623 15665
+ 51 605
* 17074 17625
= 17626 1
+ 17 17615
+ 15665 17628
* 127 605
+ 127 17630
+ 17625 17631
= 17632 1
+ 598 17628
+ 51 17634
+ 605 17631
+ 51 17636
= 17637 317
= 17636 1
+ 598 17615
+ 17 17640
+ 605 17630
+ 127 17642
= 17643 128
= 2797 10116
spec 15 598 4599
spec 17645 17615 17646
refl 17641
law 17648
subst 17644 17640 17616 17647 17649
+ 605 128
+ 127 2797
= 17651 17652
spec 8701 17 8702
spec 17653 17615 17654
subst 17639 17641 17617 17650 17655
refl 17635
law 17657
subst 17638 17634 17617 17656 17658
+ 17625 1
+ 51 2797
= 17660 17661
+ 51 5
+ 17663 1
= 17664 15671
all 17665
spec 23 51 4599
spec 17666 598 17667
spec 17662 17628 17668
subst 17633 17635 17618 17659 17669
* 51 15665
* 17 15665
+ 17671 17672
* 51 17625
* 127 17625
+ 17674 17675
= 17676 1
+ 15665 17672
+ 17625 17675
= 17679 17660
= 17675 1
* 17 51
+ 17682 17615
* 127 51
+ 17684 17630
+ 1 17630
= 17685 17686
spec 53 17 4599
refl 17683
law 17689
subst 17687 17682 17 17688 17690
* 127 317
+ 17684 339
= 17692 17693
* 142 8
+ 2483 1087
= 17695 17696
all 17697
spec 74 17 4599
spec 17698 51 17699
spec 17694 598 17700
subst 17681 17683 17628 17691 17701
refl 17678
law 17703
subst 17680 17672 17628 17702 17704
+ 1 17675
= 17676 17706
= 17674 1
* 51 51
+ 17709 10195
+ 17709 10259
= 17711 1
+ 51 10195
+ 51 10259
= 17714 317
spec 56 598 4599
refl 17713
law 17717
subst 17715 10195 598 17716 17718
+ 1 10259
= 17711 17720
spec 56 51 4599
refl 17710
law 17723
subst 17721 17709 51 17722 17724
subst 17712 17713 15665 17719 17725
* 51 317
+ 17709 55
= 17727 17728
* 51 8
+ 248 55
= 17730 17731
all 17732
spec 74 51 4599
spec 17733 51 17734
spec 17729 598 17735
subst 17708 17710 15665 17726 17736
refl 17673
law 17738
subst 17707 17671 15665 17737 17739
subst 17677 17678 17629 17705 17740
* 17074 1
+ 55 339
= 17742 17743
* 17663 1
+ 55 59
= 17745 17746
all 17747
spec 80 51 4599
spec 17748 17 17749
spec 17744 15665 17750
subst 17627 17673 17629 17741 17751
subst 17627 17629 17618 17670 17752
* 17623 859
* 17074 1404
= 17755 17742
= 1404 1
spec 17645 51 17646
+ 605 51
= 1 17759
= 17759 1
+ 605 0
s 17762
= 17763 208
add0 598
law 17765
refl 15715
law 17767
subst 17764 15714 598 17766 17768
addS 598 0
law 17770
subst 17761 15715 859 17769 17771
refl 15709
law 17773
subst 17760 15709 859 17772 17774
subst 17757 15709 15665 17758 17775
refl 17754
law 17777
subst 17756 859 15665 17776 17778
= 17620 17610
= 384 1
+ 17 51
= 128 3869
spec 15 17 4599
spec 17783 51 17784
= 1 16862
= 16862 1
+ 17 0
s 17788
+ 127 0
s 17790
= 17791 208
add0 17
law 17793
refl 17789
law 17795
subst 17792 17788 17 17794 17796
addS 17 0
law 17798
subst 17787 17789 183 17797 17799
refl 17782
law 17801
subst 17786 17782 183 17800 17802
subst 17781 17782 17623 17785 17803
refl 17619
law 17805
subst 17780 183 17623 17804 17806
subst 17622 17754 17624 17779 17807
subst 17622 17624 17618 17753 17808
subst 17621 17619 17618 17809 17806
+ 17617 51
+ 17630 605
+ 127 17812
+ 17813 51
= 17814 1
+ 51 17616
+ 17 17816
+ 127 317
+ 51 128
= 17818 17819
+ 142 8
+ 5 143
= 17821 17822
all 17823
spec 34 17 4599
spec 17824 51 17825
spec 17820 17616 17826
+ 17616 51
+ 17 17828
+ 17812 51
+ 127 17830
= 17831 128
= 17830 1
+ 17615 15665
+ 17630 317
+ 17630 1
+ 51 17836
= 17835 17837
* 142 776
+ 17839 8
+ 17839 1
+ 5 17841
= 17840 17842
all 17843
spec 34 17615 4599
spec 17844 51 17845
spec 17838 598 17846
+ 17615 15709
+ 17630 17759
= 17849 17836
refl 17848
law 17851
subst 17850 15709 15665 17758 17852
+ 17812 1
+ 17630 2797
= 17854 17855
+ 17839 5
+ 17857 1
= 17858 17840
all 17859
spec 23 17615 4599
spec 17860 598 17861
spec 17856 51 17862
subst 17833 17848 17834 17853 17863
subst 17833 17834 17816 17847 17864
refl 17829
law 17866
subst 17832 17828 17816 17865 17867
+ 17813 1
+ 127 17854
= 17869 17870
+ 3329 1
= 17872 17821
all 17873
spec 23 17 4599
spec 17874 17616 17875
spec 17871 51 17876
subst 17815 17829 17817 17868 17877
subst 17815 17817 17618 17827 17878
s 17617
= 1 17814
+ 17617 0
s 17882
+ 17813 0
s 17884
= 17885 208
add0 17617
law 17887
refl 17883
law 17889
subst 17886 17882 17617 17888 17890
addS 17617 0
law 17892
subst 17815 17883 17880 17891 17893
refl 17811
law 17895
subst 17881 17811 17880 17894 17896
= 17613 208
+ 599 17
= 17612 1
+ 17616 17
+ 17812 127
= 17902 1
+ 17615 15139
+ 17630 128
+ 127 17836
= 17905 17906
spec 17844 17 17845
spec 17907 598 17908
+ 598 17
+ 17615 17910
+ 605 127
+ 17630 17912
= 17913 17836
spec 17645 17 17646
refl 17911
law 17916
subst 17914 17910 15139 17915 17917
spec 17856 17 17862
subst 17903 17911 17904 17918 17919
subst 17903 17904 17617 17909 17920
= 17612 3869
= 10448 1
* 17623 598
* 17074 605
= 17925 1
+ 10195 17615
+ 10259 17630
= 17928 17686
refl 17927
law 17930
subst 17929 10195 598 17716 17931
spec 17744 598 17750
subst 17926 17927 17640 17932 17933
subst 17926 17640 17616 17647 17934
= 10448 17607
refl 599
law 17937
subst 17936 183 17623 17804 17938
subst 17923 17924 17616 17935 17939
refl 17899
law 17941
subst 17922 599 17616 17940 17942
subst 17900 17901 17617 17921 17943
s 17899
refl 17945
law 17946
subst 17898 17899 17617 17944 17947
subst 17614 17880 17811 17897 17948
subst 17614 17811 17618 17879 17949
subst 17614 17618 17619 17810 17950
subst 17611 183 605 16852 17951
refl 17605
law 17953
subst 17606 17605 14498 17952 17954
subst 17604 14498 17605 17955 4599
mp 17178 17599 17956
subst 13580 14498 17605 17955 4599
mp 17138 17957 17958
subst 16482 8 16480 17107 17959
mp 16481 4599 17960
intro 17961
gen 17962
mp 16445 16478 17963
intro 17964
dne 17965
mp 16416 4599 17966
intro 17967
gen 17968
mp 16366 16414 17969
intro 17970
dne 17971
mp 16322 4599 17972
intro 17973
gen 17974
mp 16305 16320 17975
intro 17976
dne 17977
intro 17978
intro 17979
intro 17980
gen 17981
gen 17982
gen 17983
intro 17984
gen 17985
gen 17986
mp 4074 16302 17987
intro 17988
imp 3885 1147
all 17990
all 17991
= 4319 3890
imp 17993 89
all 17994
imp 17995 89
+ 3895 598
= 17 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 17996 18002
imp 18003 89
imp 18004 89
imp 17992 18005
imp 18006 89
imp 18007 89
imp 262 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
imp 3885 1044
all 18017
all 18018
= 1405 3890
imp 18020 89
all 18021
imp 18022 89
+ 3895 605
= 17 18024
imp 18025 89
all 18026
imp 18027 89
imp 18028 89
imp 18023 18029
imp 18030 89
imp 18031 89
imp 18019 18032
imp 18033 89
imp 18034 89
imp 262 18035
imp 18036 89
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
all 18041
imp 18042 89
imp 2250 2977
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 2946 2307
imp 2261 18049
imp 18050 89
imp 18048 18051
imp 18052 89
imp 18053 89
imp 2975 18054
imp 18055 89
imp 18056 89
imp 2219 18057
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
= 17 3941
imp 2330 18063
imp 18062 18064
imp 18043 18065
imp 3885 2046
all 18067
all 18068
= 4276 3890
imp 18070 89
all 18071
imp 18072 89
+ 3895 776
= 17 18074
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
imp 18073 18079
imp 18080 89
imp 18081 89
imp 18069 18082
imp 18083 89
imp 18084 89
imp 262 18085
imp 18086 89
imp 18087 89
all 18088
imp 18089 89
imp 18090 89
all 18091
imp 18092 89
= 2938 0
imp 18094 1023
= 64 4094
imp 18096 89
imp 2873 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
imp 18094 89
imp 18103 2883
imp 2783 18104
imp 18105 89
imp 18102 18106
imp 18107 89
imp 18108 89
imp 18095 18109
imp 18110 89
imp 18111 89
imp 2858 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 3868 3942
imp 18117 18118
imp 18093 18119
all 18120
imp 3885 2236
all 18122
all 18123
= 1428 3890
imp 18125 89
all 18126
imp 18127 89
+ 3895 450
= 17 18129
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
imp 18128 18134
imp 18135 89
imp 18136 89
imp 18124 18137
imp 18138 89
imp 18139 89
imp 262 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
* 127 598
= 18149 0
imp 18150 1023
* 142 605
= 64 18152
imp 18153 89
imp 14779 18154
imp 18155 89
imp 18156 89
all 18157
imp 18158 89
imp 18150 89
imp 18160 14789
imp 13281 18161
imp 18162 89
imp 18159 18163
imp 18164 89
imp 18165 89
imp 18151 18166
imp 18167 89
imp 18168 89
imp 14749 18169
imp 18170 89
imp 18171 89
all 18172
imp 18173 89
imp 14846 7439
imp 18175 89
imp 18176 89
all 18177
imp 18178 89
imp 7445 14789
imp 13281 18180
imp 18181 89
imp 18179 18182
imp 18183 89
imp 18184 89
imp 7423 18185
imp 18186 89
imp 18187 89
imp 14830 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
imp 18193 3942
imp 18174 18194
imp 18148 18195
all 18196
all 18197
imp 2862 3815
imp 18199 89
imp 18200 89
imp 262 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
= 17630 0
imp 18210 1023
= 64 17839
imp 18212 89
imp 13327 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 18210 89
imp 18219 13341
imp 13336 18220
imp 18221 89
imp 18218 18222
imp 18223 89
imp 18224 89
imp 18211 18225
imp 18226 89
imp 18227 89
imp 13297 18228
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
imp 15278 7558
imp 18234 89
imp 18235 89
all 18236
imp 18237 89
imp 7564 13341
imp 13336 18239
imp 18240 89
imp 18238 18241
imp 18242 89
imp 18243 89
imp 7542 18244
imp 18245 89
imp 18246 89
imp 15264 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 18252 3870
imp 18233 18253
imp 18209 18254
all 18255
all 18256
all 18257
imp 1173 18258
imp 2030 18259
imp 14768 3815
imp 18261 89
imp 18262 89
imp 262 18263
imp 18264 89
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
all 18269
imp 18270 89
imp 13559 3831
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 3837 13518
imp 13513 18277
imp 18278 89
imp 18276 18279
imp 18280 89
imp 18281 89
imp 3828 18282
imp 18283 89
imp 18284 89
imp 13545 18285
imp 18286 89
imp 18287 89
all 18288
imp 18289 89
imp 15404 2999
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
imp 2796 13518
imp 13513 18296
imp 18297 89
imp 18295 18298
imp 18299 89
imp 18300 89
imp 3852 18301
imp 18302 89
imp 18303 89
imp 15388 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
imp 18309 3870
imp 18290 18310
imp 18271 18311
all 18312
all 18313
all 18314
imp 1268 18315
imp 2261 18316
all 18317
spec 3880 127 4599
spec 18318 17 18319
spec 18260 51 18320
mp 1085 18321 4599
mp 1086 18322 4599
spec 18198 127 18323
spec 18121 5 18324
spec 18066 1 18325
spec 3915 127 4599
mp 18016 18326 18327
mp 3940 18328 4599
mp 3177 18329 4599
intro 18330
intro 18331
gen 18332
gen 18333
intro 18334
intro 18335
gen 18336
gen 18337
mp 3950 17989 18338
intro 18339
imp 3885 1866
all 18341
all 18342
imp 18343 3904
imp 18344 89
imp 18345 89
imp 262 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
spec 56 1 4599
* 127 142
s 18356
+ 18357 1
= 18358 3890
imp 18359 89
all 18360
imp 18361 89
+ 3895 18356
= 17 18363
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
imp 18362 18368
imp 18369 89
imp 18370 89
imp 18343 18371
imp 18372 89
imp 18373 89
imp 262 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
imp 1880 18382
spec 1015 1 4599
spec 1014 0 18384
spec 18383 51 18385
spec 934 1 4599
mp 934 18386 18387
subst 18354 55 1 18355 18388
gen 18389
mp 3916 18340 18390
intro 18391
+ 5 142
= 17 18393
imp 14748 1130
= 3829 0
imp 18396 1130
imp 1757 14765
all 18398
all 18399
imp 18400 2084
imp 18401 89
imp 18402 89
imp 262 18403
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
imp 18408 89
all 18409
imp 18410 89
* 450 605
= 64 18412
imp 18413 89
imp 18411 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
imp 18396 89
imp 18420 14789
imp 13281 18421
imp 18422 89
imp 18419 18423
imp 18424 89
imp 18425 89
imp 18397 18426
imp 18427 89
imp 18428 89
imp 18395 18429
imp 18430 89
imp 18431 89
all 18432
imp 18433 89
= 18412 0
imp 18435 1021
* 598 776
= 64 18437
imp 18438 89
imp 15278 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18435 89
imp 18445 13341
imp 13336 18446
imp 18447 89
imp 18444 18448
imp 18449 89
imp 18450 89
imp 18436 18451
imp 18452 89
imp 18453 89
imp 15264 18454
imp 18455 89
imp 18456 89
all 18457
imp 18458 89
+ 17 450
= 1 18460
imp 18459 18461
= 18393 0
imp 2801 18463
imp 3827 18463
+ 605 1418
= 184 18466
imp 18467 89
all 18468
imp 18469 89
imp 18470 2819
all 18471
all 18472
+ 450 776
s 18474
* 18475 5
s 18476
= 751 18477
imp 18478 89
all 18479
imp 18480 89
* 1 18477
+ 18482 127
= 17 18483
imp 18484 89
all 18485
imp 18486 89
imp 18487 89
imp 18481 18488
imp 18489 89
imp 18490 89
imp 18473 18491
imp 18492 89
imp 18493 89
imp 262 18494
imp 18495 89
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
all 18500
imp 18501 89
imp 18502 3831
imp 18503 89
imp 18504 89
all 18505
imp 18506 89
imp 18507 3840
imp 18508 89
imp 18509 89
imp 18465 18510
imp 18511 89
imp 18512 89
imp 18464 18513
imp 18514 89
= 18460 0
imp 14748 18516
imp 18396 18516
+ 776 1527
= 184 18519
imp 18520 89
all 18521
imp 18522 89
imp 18523 14765
all 18524
all 18525
+ 598 809
s 18527
* 18528 5
s 18529
= 751 18530
imp 18531 89
all 18532
imp 18533 89
* 1 18530
+ 18535 127
= 17 18536
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
imp 18534 18541
imp 18542 89
imp 18543 89
imp 18526 18544
imp 18545 89
imp 18546 89
imp 262 18547
imp 18548 89
imp 18549 89
all 18550
imp 18551 89
imp 18552 89
all 18553
imp 18554 89
imp 18555 18414
imp 18556 89
imp 18557 89
all 18558
imp 18559 89
imp 18560 18423
imp 18561 89
imp 18562 89
imp 18518 18563
imp 18564 89
imp 18565 89
imp 18517 18566
imp 18567 89
= 18437 0
imp 18569 1021
= 64 10106
imp 18571 89
imp 15404 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
imp 18569 89
imp 18578 13518
imp 13513 18579
imp 18580 89
imp 18577 18581
imp 18582 89
imp 18583 89
imp 18570 18584
imp 18585 89
imp 18586 89
imp 15388 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
+ 127 598
= 1 18593
imp 18592 18594
all 18595
imp 18568 18596
= 10106 0
imp 18598 1021
= 64 10110
imp 18600 89
imp 15535 18601
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
imp 18598 89
imp 18607 13680
imp 4475 18608
imp 18609 89
imp 18606 18610
imp 18611 89
imp 18612 89
imp 18599 18613
imp 18614 89
imp 18615 89
imp 15519 18616
imp 18617 89
imp 18618 89
all 18619
imp 18620 89
imp 18621 1118
all 18622
imp 18456 18623
all 18624
imp 15404 1076
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
imp 1086 13518
imp 13513 18631
imp 18632 89
imp 18630 18633
imp 18634 89
imp 18635 89
imp 1024 18636
imp 18637 89
imp 18638 89
imp 15388 18639
imp 18640 89
imp 16232 2297
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
imp 2262 4538
imp 4532 18647
imp 18648 89
imp 18646 18649
imp 18650 89
imp 18651 89
imp 2281 18652
imp 18653 89
imp 18654 89
imp 16218 18655
imp 18656 89
imp 18657 89
all 18658
imp 18659 89
imp 18660 1118
all 18661
imp 18641 18662
all 18663
all 18664
spec 2336 598 4599
spec 18665 986 18666
spec 18625 18393 18667
spec 18597 1 18668
= 4319 1762
imp 18670 89
all 18671
imp 18672 89
+ 1767 598
= 17 18674
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
imp 18673 18679
imp 18680 89
imp 18681 89
imp 2239 18682
imp 18683 89
imp 18684 89
imp 262 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 5800 1023
= 2136 605
imp 18695 89
imp 14779 18696
imp 18697 89
imp 18698 89
all 18699
imp 18700 89
= 3331 17
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
imp 7445 18706
imp 13281 18707
imp 18708 89
imp 18701 18709
imp 18710 89
imp 18711 89
imp 18694 18712
imp 18713 89
imp 18714 89
imp 14749 18715
imp 18716 89
* 1 598
= 18718 0
imp 18719 18516
= 2136 953
imp 18721 89
imp 18555 18722
imp 18723 89
imp 18724 89
all 18725
imp 18726 89
imp 18719 89
imp 18728 18706
imp 13281 18729
imp 18730 89
imp 18727 18731
imp 18732 89
imp 18733 89
imp 18720 18734
imp 18735 89
imp 18736 89
imp 18517 18737
imp 18738 89
imp 4002 18739
imp 18717 18740
imp 7445 18741
imp 13281 18742
imp 5735 1130
= 1895 776
imp 18745 89
imp 14929 18746
imp 18747 89
imp 18748 89
all 18749
imp 18750 89
= 9789 127
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
imp 7564 18756
imp 13336 18757
imp 18758 89
imp 18751 18759
imp 18760 89
imp 18761 89
imp 18744 18762
imp 18763 89
imp 18764 89
imp 14915 18765
imp 18766 89
imp 769 14765
all 18768
all 18769
imp 18770 847
imp 18771 89
imp 18772 89
imp 262 18773
imp 18774 89
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
all 18779
imp 18780 89
imp 13296 3732
= 17607 0
imp 18783 3732
imp 3741 13313
all 18785
all 18786
imp 18787 3762
imp 18788 89
imp 18789 89
imp 262 18790
imp 18791 89
imp 18792 89
all 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
= 1895 1132
imp 18799 89
imp 18798 18800
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
imp 18783 89
imp 18806 18756
imp 13336 18807
imp 18808 89
imp 18805 18809
imp 18810 89
imp 18811 89
imp 18784 18812
imp 18813 89
imp 18814 89
imp 18782 18815
imp 18816 89
imp 18781 18817
imp 18767 18818
imp 7564 18819
imp 13336 18820
all 18821
imp 5866 1410
= 1895 809
imp 18824 89
imp 15197 18825
imp 18826 89
imp 18827 89
all 18828
imp 18829 89
= 9791 127
imp 18831 89
all 18832
imp 18833 89
imp 18834 89
imp 7589 18835
imp 13513 18836
imp 18837 89
imp 18830 18838
imp 18839 89
imp 18840 89
imp 18823 18841
imp 18842 89
imp 18843 89
imp 15183 18844
imp 18845 89
imp 769 13313
all 18847
all 18848
imp 18849 847
imp 18850 89
imp 18851 89
imp 262 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
all 18858
imp 18859 89
= 3329 0
imp 13473 18861
* 1 776
= 18863 0
imp 18864 18861
+ 1418 605
= 184 18866
imp 18867 89
all 18868
imp 18869 89
imp 18870 13490
all 18871
all 18872
+ 776 450
s 18874
* 18875 5
s 18876
= 751 18877
imp 18878 89
all 18879
imp 18880 89
* 1 18877
+ 18882 127
= 17 18883
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
imp 18881 18888
imp 18889 89
imp 18890 89
imp 18873 18891
imp 18892 89
imp 18893 89
imp 262 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
all 18900
imp 18901 89
= 1895 1029
imp 18903 89
imp 18902 18904
imp 18905 89
imp 18906 89
all 18907
imp 18908 89
imp 18864 89
imp 18910 18835
imp 13513 18911
imp 18912 89
imp 18909 18913
imp 18914 89
imp 18915 89
imp 18865 18916
imp 18917 89
imp 18918 89
imp 18862 18919
imp 18920 89
imp 18860 18921
imp 18846 18922
imp 7589 18923
imp 13513 18924
all 18925
all 18926
imp 6606 1130
= 1895 1418
imp 18929 89
imp 13670 18930
imp 18931 89
imp 18932 89
all 18933
imp 18934 89
= 9960 127
imp 18936 89
all 18937
imp 18938 89
imp 18939 89
imp 7185 18940
imp 4475 18941
imp 18942 89
imp 18935 18943
imp 18944 89
imp 18945 89
imp 18928 18946
imp 18947 89
imp 18948 89
imp 13640 18949
imp 18950 89
imp 769 13490
all 18952
all 18953
imp 18954 847
imp 18955 89
imp 18956 89
imp 262 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
imp 18962 89
all 18963
imp 18964 89
imp 13639 3732
* 1 809
= 18967 0
imp 18968 3732
imp 3741 13656
all 18970
all 18971
imp 18972 3762
imp 18973 89
imp 18974 89
imp 262 18975
imp 18976 89
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
all 18981
imp 18982 89
= 1895 2031
imp 18984 89
imp 18983 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
imp 18968 89
imp 18991 18940
imp 4475 18992
imp 18993 89
imp 18990 18994
imp 18995 89
imp 18996 89
imp 18969 18997
imp 18998 89
imp 18999 89
imp 18966 19000
imp 19001 89
imp 18965 19002
imp 18951 19003
imp 7185 19004
imp 4475 19005
all 19006
all 19007
all 19008
imp 13802 2252
imp 19010 89
imp 19011 89
all 19012
imp 19013 89
= 4533 127
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
imp 2262 19019
imp 4532 19020
imp 19021 89
imp 19014 19022
imp 19023 89
imp 19024 89
imp 2220 19025
imp 19026 89
imp 19027 89
imp 13788 19028
imp 19029 89
imp 769 13656
all 19031
all 19032
imp 19033 847
imp 19034 89
imp 19035 89
imp 262 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 19041 89
all 19042
imp 19043 89
imp 4491 3732
imp 3741 4509
all 19046
all 19047
imp 19048 3762
imp 19049 89
imp 19050 89
imp 262 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
imp 19059 3775
imp 19060 89
imp 19061 89
all 19062
imp 19063 89
imp 3781 19019
imp 4532 19065
imp 19066 89
imp 19064 19067
imp 19068 89
imp 19069 89
imp 3736 19070
imp 19071 89
imp 19072 89
imp 19045 19073
imp 19074 89
imp 19044 19075
imp 19030 19076
imp 2262 19077
imp 4532 19078
all 19079
all 19080
all 19081
all 19082
spec 3801 598 4599
spec 19083 450 19084
spec 19009 5 19085
spec 18927 1 19086
spec 18822 142 19087
spec 18743 127 19088
mp 2783 19089 4599
mp 2796 19090 4599
mp 3865 19091 4599
mp 18693 19092 4599
mp 18515 18669 19093
spec 18462 17 19094
mp 18434 19095 4599
mp 18394 4599 19096
intro 19097
gen 19098
mp 3867 4599 19099
intro 19100
dne 19101
intro 19102
intro 19103
intro 19104
gen 19105
gen 19106
gen 19107
intro 19108
intro 19109
gen 19110
gen 19111
gen 19112
mp 3881 18392 19113
intro 19114
= 148 0
imp 2801 19116
= 905 0
imp 19118 19116
+ 1418 776
= 184 19120
imp 19121 89
all 19122
imp 19123 89
imp 19124 2819
all 19125
all 19126
s 1938
* 19128 5
s 19129
= 751 19130
imp 19131 89
all 19132
imp 19133 89
* 1 19130
+ 19135 127
= 17 19136
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
imp 19134 19141
imp 19142 89
imp 19143 89
imp 19127 19144
imp 19145 89
imp 19146 89
imp 262 19147
imp 19148 89
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
= 3734 17615
imp 19156 89
imp 19155 19157
imp 19158 89
imp 19159 89
all 19160
imp 19161 89
imp 19118 89
= 2841 142
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
imp 19163 19168
imp 2783 19169
imp 19170 89
imp 19162 19171
imp 19172 89
imp 19173 89
imp 19119 19174
imp 19175 89
imp 19176 89
imp 19117 19177
imp 19178 89
= 247 51
imp 19180 89
all 19181
imp 19182 89
spec 196 51 4599
= 7328 5
imp 19185 89
all 19186
imp 19187 89
imp 19188 4078
imp 13281 19189
imp 123 4078
imp 1115 19191
all 19192
spec 140 246 4599
spec 19193 598 19194
spec 19190 51 19195
mp 2783 19196 4599
mp 2801 19197 4599
mp 19183 19184 19198
intro 19199
dne 19200
intro 19201
mp 19117 4599 19202
= 0 905
= 317 17615
imp 19205 89
all 19206
imp 19207 89
spec 7828 905 7829
= 317 163
imp 19210 89
all 19211
imp 19212 89
imp 330 19213
imp 579 19214
spec 337 5 4599
spec 19215 450 19216
imp 2284 1387
imp 19218 89
imp 19219 89
imp 262 19220
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
imp 19225 89
all 19226
imp 19227 89
imp 2873 330
imp 18781 330
all 19230
spec 3716 598 4599
mp 2783 14319 4599
mp 14293 19232 19233
spec 19231 17 19234
spec 19229 5 19235
mp 19228 19236 4599
mp 326 19217 19237
= 0 450
imp 19239 89
= 2 598
imp 19241 89
all 19242
imp 19243 89
imp 7827 330
imp 112 19245
spec 225 0 4599
spec 19246 450 19247
spec 112 450 4599
mp 19244 19248 19249
refl 0
law 19251
subst 206 0 450 4599 19252
mp 2795 4599 19253
intro 19254
mp 19240 19250 19255
mp 13209 19238 19256
mp 19208 19209 19257
= 1 17615
refl 905
law 19260
subst 19259 905 0 4599 19261
mp 19204 19258 19262
intro 19263
mp 19118 19264 4599
intro 19265
dne 19266
intro 19267
mp 19119 4599 19268
= 18358 3748
imp 19270 89
all 19271
imp 19272 89
+ 3753 18356
= 17 19274
imp 19275 89
all 19276
imp 19277 89
imp 19278 89
imp 19273 19279
imp 19280 89
imp 19281 89
imp 3744 19282
imp 19283 89
imp 19284 89
imp 262 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
* 64 127
= 19294 905
imp 19295 89
imp 19293 19296
imp 19297 89
spec 19160 64 4599
s 2577
+ 19300 1
= 19301 19130
imp 19302 89
all 19303
imp 19304 89
+ 19135 2577
= 17 19306
imp 19307 89
all 19308
imp 19309 89
imp 19310 89
imp 19305 19311
imp 19312 89
imp 19313 89
imp 19127 19314
imp 19315 89
imp 19316 89
imp 262 19317
imp 19318 89
imp 19319 89
all 19320
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
imp 2873 19325
+ 1527 598
= 184 19327
imp 19328 89
all 19329
imp 19330 89
imp 19331 14765
all 19332
all 19333
+ 809 142
s 19335
* 19336 5
s 19337
= 1948 19338
imp 19339 89
all 19340
imp 19341 89
* 1 19338
+ 19343 1946
= 17 19344
imp 19345 89
all 19346
imp 19347 89
imp 19348 89
imp 19342 19349
imp 19350 89
imp 19351 89
imp 19334 19352
imp 19353 89
imp 19354 89
imp 262 19355
imp 19356 89
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
all 19361
imp 19362 89
imp 18781 19363
all 19364
+ 1466 598
= 184 19366
imp 19367 89
all 19368
imp 19369 89
imp 19370 13313
all 19371
all 19372
+ 1418 142
s 19374
* 19375 5
s 19376
= 1948 19377
imp 19378 89
all 19379
imp 19380 89
* 1 19377
+ 19382 1946
= 17 19383
imp 19384 89
all 19385
imp 19386 89
imp 19387 89
imp 19381 19388
imp 19389 89
imp 19390 89
imp 19373 19391
imp 19392 89
imp 19393 89
imp 262 19394
imp 19395 89
imp 19396 89
all 19397
imp 19398 89
imp 19399 89
all 19400
imp 19401 89
imp 18860 19402
all 19403
all 19404
imp 4002 19405
imp 1942 13490
all 19407
all 19408
imp 19409 1966
imp 19410 89
imp 19411 89
imp 262 19412
imp 19413 89
imp 19414 89
all 19415
imp 19416 89
imp 19417 89
all 19418
imp 19419 89
imp 18965 19420
all 19421
all 19422
imp 18781 19423
all 19424
spec 1983 598 4599
spec 19425 142 19426
spec 19406 1 19427
mp 2250 19428 4599
spec 19365 17 19429
spec 19326 5 19430
mp 19228 19431 4599
mp 19293 4599 19432
* 5 17
* 19434 142
= 19435 1
* 5 1895
* 5 142
* 17 19438
= 19439 70
refl 19437
law 19441
subst 19440 1895 450 4599 19442
* 5 127
* 1 19444
= 1 19439
= 19439 1
* 19434 1
* 5 70
= 19448 19449
spec 86 1 4599
spec 85 5 19451
spec 19450 127 19452
* 59 127
* 69 142
= 19455 3734
= 70 2136
spec 66 5 4599
spec 19457 1 19458
refl 19454
law 19460
subst 19456 59 64 19459 19461
= 1 19455
* 163 1
* 127 59
= 19464 19465
all 19466
spec 86 5 4599
spec 19467 1 19468
spec 84 127 19469
subst 19463 19454 19437 19470 19461
subst 19447 19454 19294 19462 19471
subst 19447 19294 19445 19453 19472
subst 19446 19437 19445 19473 19442
subst 19436 19445 19437 19474 19453
subst 19436 19437 905 19443 19475
mp 19295 19433 19476
intro 19477
mp 19298 19299 19478
intro 19479
mp 19162 4599 19480
imp 2795 1410
= 3734 598
imp 19483 89
imp 4002 19484
imp 19485 89
imp 19486 89
all 19487
imp 19488 89
imp 2796 19168
imp 2783 19490
imp 19491 89
imp 19489 19492
imp 19493 89
imp 19494 89
imp 19482 19495
imp 19496 89
imp 19497 89
imp 3988 19498
imp 19499 89
imp 14748 2795
imp 5800 2795
imp 1531 14765
all 19503
all 19504
imp 19505 5313
imp 19506 89
imp 19507 89
imp 262 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
all 19514
imp 19515 89
imp 19516 7439
imp 19517 89
imp 19518 89
all 19519
imp 19520 89
imp 19521 18182
imp 19522 89
imp 19523 89
imp 19502 19524
imp 19525 89
imp 19526 89
imp 19501 19527
imp 19528 89
imp 19529 18181
imp 18249 18240
all 19531
imp 18641 18632
all 19533
all 19534
spec 2176 598 4599
spec 19535 450 19536
spec 19532 142 19537
spec 19530 127 19538
mp 19500 19539 4599
mp 2783 19540 4599
mp 2796 19541 4599
intro 19542
intro 19543
mp 19170 19481 19544
intro 19545
mp 19173 19269 19546
intro 19547
mp 19176 19203 19548
intro 19549
intro 19550
mp 2251 4599 4599
intro 19552
intro 19553
mp 2253 4599 19554
intro 19555
dne 19556
mp 2251 19551 19557
intro 19558
mp 2250 4599 4599
intro 19560
intro 19561
mp 2253 4599 19562
intro 19563
dne 19564
mp 2250 19559 19565
intro 19566
mp 2254 19567 4599
mp 19179 4599 19568
intro 19569
gen 19570
mp 2256 4599 19571
intro 19572
dne 19573
intro 19574
mp 2270 4599 4599
intro 19576
intro 19577
mp 2272 4599 19578
intro 19579
dne 19580
mp 2270 19575 19581
intro 19582
mp 2257 4599 4599
intro 19584
intro 19585
mp 2272 4599 19586
intro 19587
dne 19588
mp 2257 19583 19589
intro 19590
mp 2273 4599 4599
intro 19592
intro 19593
mp 2275 4599 19594
intro 19595
dne 19596
mp 2273 19591 19597
intro 19598
mp 2220 4599 4599
intro 19600
intro 19601
mp 2275 4599 19602
intro 19603
dne 19604
mp 2220 19599 19605
intro 19606
mp 2276 4599 4599
intro 19608
intro 19609
mp 2278 4599 19610
intro 19611
dne 19612
mp 2276 19607 19613
intro 19614
mp 2219 4599 4599
intro 19616
intro 19617
mp 2278 4599 19618
intro 19619
dne 19620
mp 2219 19615 19621
intro 19622
mp 2279 19623 4599
intro 19624
intro 19625
intro 19626
intro 19627
gen 19628
gen 19629
gen 19630
gen 19631
gen 19632
gen 19633
mp 3802 19115 19634
intro 19635
imp 1894 330
all 19637
imp 3714 19638
all 19639
imp 1880 330
all 19641
ind 3714
imp 266 968
all 19644
all 19645
imp 19646 1312
imp 19647 89
imp 19648 89
imp 262 19649
imp 19650 89
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
all 19655
imp 19656 89
imp 19657 1116
spec 1882 5 4599
spec 19658 1 19659
mp 1880 19660 4599
subst 4079 1 51 19661 8179
spec 107 51 4599
subst 330 51 1 19662 19663
intro 19664
gen 19665
mp 19642 19643 19666
= 184 1404
imp 19668 89
all 19669
imp 19670 89
imp 19671 1147
all 19672
all 19673
* 4361 5
s 19675
= 751 19676
imp 19677 89
all 19678
imp 19679 89
* 1 19676
+ 19681 127
= 17 19682
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
imp 19680 19687
imp 19688 89
imp 19689 89
imp 19674 19690
imp 19691 89
imp 19692 89
imp 262 19693
imp 19694 89
imp 19695 89
all 19696
imp 19697 89
imp 19698 89
all 19699
imp 19700 89
= 5 3734
imp 19702 89
imp 1260 19703
imp 19704 89
imp 19705 89
all 19706
imp 19707 89
imp 19701 19708
imp 863 1044
all 19710
all 19711
imp 19712 1338
imp 19713 89
imp 19714 89
imp 262 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
* 1 450
= 5 19724
imp 19725 89
imp 2060 19726
imp 19727 89
imp 19728 89
all 19729
imp 19730 89
imp 19723 19731
all 19732
spec 1905 17 4599
spec 19733 5 19734
spec 19709 1 19735
mp 1894 19736 4599
mp 1896 4599 4599
intro 19738
intro 19739
mp 1898 4599 19740
intro 19741
dne 19742
subst 1118 5 1895 19743 10506
spec 337 1 4599
spec 336 127 19745
imp 1260 330
spec 19747 1 4599
mp 1161 4599 4599
intro 19749
intro 19750
mp 1898 4599 19751
intro 19752
dne 19753
mp 1161 19748 19754
mp 330 19746 19755
mp 445 19756 4599
subst 330 1895 5 19744 19757
mp 326 4599 19758
intro 19759
gen 19760
mp 1901 19737 19761
intro 19762
dne 19763
intro 19764
gen 19765
intro 19766
gen 19767
mp 19640 19667 19768
intro 19769
gen 19770
mp 3717 19636 19771
intro 19772
s 6
+ 19774 1
= 19775 127
imp 19776 89
all 19777
imp 19778 89
+ 3578 1570
= 184 19780
imp 19781 89
all 19782
imp 19783 89
imp 19784 301
all 19785
all 19786
+ 3587 859
s 19788
* 19789 5
s 19790
= 751 19791
imp 19792 89
all 19793
imp 19794 89
* 1 19791
+ 19796 127
= 17 19797
imp 19798 89
all 19799
imp 19800 89
imp 19801 89
imp 19795 19802
imp 19803 89
imp 19804 89
imp 19787 19805
imp 19806 89
imp 19807 89
imp 262 19808
imp 19809 89
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
all 19814
imp 19815 89
imp 19816 3639
imp 19817 89
imp 19818 89
all 19819
imp 19820 89
imp 19821 3705
all 19822
all 19823
imp 19779 19824
imp 3709 19825
all 19826
+ 4086 0
= 184 19828
imp 19829 89
all 19830
imp 19831 89
imp 19832 301
all 19833
all 19834
+ 4094 0
s 19836
* 19837 5
s 19838
= 751 19839
imp 19840 89
all 19841
imp 19842 89
* 1 19839
+ 19844 127
= 17 19845
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
imp 19843 19850
imp 19851 89
imp 19852 89
imp 19835 19853
imp 19854 89
imp 19855 89
imp 262 19856
imp 19857 89
imp 19858 89
all 19859
imp 19860 89
imp 19861 89
all 19862
imp 19863 89
imp 19864 3483
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 4122 4164
imp 19870 89
imp 19871 89
all 19872
imp 19873 89
imp 19874 119
imp 19869 19875
all 19876
all 19877
imp 326 19878
ind 3709
imp 3679 4024
imp 19881 89
imp 19882 89
all 19883
imp 19884 89
imp 3704 2592
imp 19885 19886
imp 18411 1262
imp 19888 89
imp 19889 89
all 19890
imp 19891 89
imp 19892 14792
imp 19893 89
imp 19894 89
imp 3252 19895
imp 19896 89
imp 19897 89
imp 18395 19898
imp 19899 89
imp 19900 89
all 19901
imp 19902 89
imp 2794 19903
imp 14805 1023
imp 19905 89
imp 19904 19906
imp 19907 89
imp 19908 89
imp 14732 19909
imp 19910 89
imp 19911 89
all 19912
imp 19913 89
imp 14732 14810
imp 19915 89
imp 19916 89
all 19917
imp 19918 89
imp 19919 119
imp 19914 19920
all 19921
imp 14992 3278
imp 19923 89
imp 19924 89
all 19925
imp 19926 89
imp 14992 3305
imp 19928 89
imp 19929 89
all 19930
imp 19931 89
imp 19932 119
imp 19927 19933
all 19934
all 19935
spec 3315 434 4599
spec 19936 127 19937
spec 19922 5 19938
spec 19887 1 19939
imp 858 4024
imp 19941 89
imp 19942 89
all 19943
imp 19944 89
+ 434 0
+ 2577 0
= 19947 1
= 1 2577
= 1087 3734
spec 66 127 4599
spec 19950 17 19951
refl 434
law 19953
subst 19949 434 2705 19952 19954
+ 2705 0
add0 2705
law 19957
= 19947 10765
refl 19946
law 19960
subst 19959 434 2705 19952 19961
subst 19948 19956 2705 19958 19962
subst 19948 2705 434 19955 19963
subst 19945 19946 434 19964 4599
mp 4127 19940 19965
mp 19874 19966 4599
intro 19967
intro 19968
gen 19969
gen 19970
intro 19971
mp 19879 19880 19972
+ 14697 809
= 184 19974
imp 19975 89
all 19976
imp 19977 89
imp 19978 301
all 19979
all 19980
+ 4086 605
s 19982
* 19983 5
s 19984
= 751 19985
imp 19986 89
all 19987
imp 19988 89
* 1 19985
+ 19990 127
= 17 19991
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
imp 19989 19996
imp 19997 89
imp 19998 89
imp 19981 19999
imp 20000 89
imp 20001 89
imp 262 20002
imp 20003 89
imp 20004 89
all 20005
imp 20006 89
imp 20007 89
all 20008
imp 20009 89
imp 20010 14810
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
all 20016
+ 14957 1418
= 184 20018
imp 20019 89
all 20020
imp 20021 89
imp 20022 301
all 20023
all 20024
s 3579
* 20026 5
s 20027
= 751 20028
imp 20029 89
all 20030
imp 20031 89
* 1 20028
+ 20033 127
= 17 20034
imp 20035 89
all 20036
imp 20037 89
imp 20038 89
imp 20032 20039
imp 20040 89
imp 20041 89
imp 20025 20042
imp 20043 89
imp 20044 89
imp 262 20045
imp 20046 89
imp 20047 89
all 20048
imp 20049 89
imp 20050 89
all 20051
imp 20052 89
imp 20053 1289
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 20058 89
all 20059
imp 20060 89
spec 1298 2578 4599
spec 20061 142 20062
+ 4094 649
= 20064 0
imp 20065 1021
= 64 19788
imp 20067 89
imp 14846 20068
imp 20069 89
imp 20070 89
all 20071
imp 20072 89
imp 20065 89
imp 20074 14789
imp 13281 20075
imp 20076 89
imp 20073 20077
imp 20078 89
imp 20079 89
imp 20066 20080
imp 20081 89
imp 20082 89
imp 14830 20083
imp 20084 89
imp 20085 89
all 20086
imp 20087 89
imp 2794 20088
imp 20089 14871
imp 20090 89
imp 20091 89
all 20092
= 19788 0
imp 20094 1021
+ 4086 1404
= 64 20096
imp 20097 89
imp 1161 20098
imp 20099 89
imp 20100 89
all 20101
imp 20102 89
imp 20094 89
imp 20104 1178
imp 1172 20105
imp 20106 89
imp 20103 20107
imp 20108 89
imp 20109 89
imp 20095 20110
imp 20111 89
imp 20112 89
imp 1129 20113
imp 20114 89
imp 20115 89
all 20116
imp 20117 89
imp 1124 20118
imp 20119 1196
imp 20120 89
imp 20121 89
all 20122
imp 20123 89
+ 2898 384
spec 1202 20125 4599
spec 20124 450 20126
= 127 17
= 13 127
imp 20053 14951
imp 20130 89
imp 20131 89
all 20132
imp 20133 89
+ 14998 1527
= 184 20135
imp 20136 89
all 20137
imp 20138 89
imp 20139 301
all 20140
all 20141
s 19974
* 20143 5
s 20144
= 751 20145
imp 20146 89
all 20147
imp 20148 89
* 1 20145
+ 20150 127
= 17 20151
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
imp 20149 20156
imp 20157 89
imp 20158 89
imp 20142 20159
imp 20160 89
imp 20161 89
imp 262 20162
imp 20163 89
imp 20164 89
all 20165
imp 20166 89
imp 20167 89
all 20168
imp 20169 89
imp 20170 15219
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
imp 15033 13581
imp 20176 89
imp 20177 89
all 20178
imp 20179 89
imp 20180 2592
imp 20175 20181
+ 15084 1466
= 184 20183
imp 20184 89
all 20185
imp 20186 89
imp 20187 301
all 20188
all 20189
s 20018
* 20191 5
s 20192
= 751 20193
imp 20194 89
all 20195
imp 20196 89
* 1 20193
+ 20198 127
= 17 20199
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
imp 20197 20204
imp 20205 89
imp 20206 89
imp 20190 20207
imp 20208 89
imp 20209 89
imp 262 20210
imp 20211 89
imp 20212 89
all 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
imp 20218 13701
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
imp 16577 119
imp 20223 20224
all 20225
= 1428 605
imp 20227 89
all 20228
imp 20229 89
= 1428 649
imp 20231 89
all 20232
imp 20233 89
= 4319 859
imp 20235 89
all 20236
imp 20237 89
= 4319 5
imp 20239 89
all 20240
imp 20241 89
imp 20242 20242
imp 20238 20243
= 1405 17
imp 20245 89
all 20246
imp 20247 89
= 1405 5
imp 20249 89
all 20250
imp 20251 89
imp 123 20252
imp 20248 20253
all 20254
spec 140 647 4599
spec 20255 647 20256
spec 20244 598 20257
spec 107 647 4599
mp 20234 20258 20259
+ 4361 1
= 20261 605
imp 20262 89
all 20263
imp 20264 89
= 1428 4361
imp 20266 89
all 20267
imp 20268 89
= 4319 14539
imp 20270 89
all 20271
imp 20272 89
+ 14539 1
= 20274 5
imp 20275 89
all 20276
imp 20277 89
imp 20278 20242
imp 20273 20279
spec 20255 870 20256
spec 20280 598 20281
spec 117 647 4599
mp 20269 20282 20283
mp 20265 20284 4599
mp 20230 20260 20285
mp 20230 4599 20286
spec 20226 5 20287
spec 20182 17 20288
mp 20134 20289 4599
mp 14997 20290 4599
subst 1118 5 17 20291 10506
= 128 127
imp 15278 20098
imp 20294 89
imp 20295 89
all 20296
imp 20297 89
imp 20104 13341
imp 13336 20299
imp 20300 89
imp 20298 20301
imp 20302 89
imp 20303 89
imp 20095 20304
imp 20305 89
imp 20306 89
imp 15264 20307
imp 20308 89
imp 20309 89
all 20310
imp 20311 89
imp 13292 20312
imp 20313 15300
imp 20314 89
imp 20315 206
= 317 649
imp 20317 89
all 20318
imp 20319 89
+ 4086 17
= 20321 0
imp 20322 1021
+ 3578 127
= 64 20324
imp 20325 89
imp 15404 20326
imp 20327 89
imp 20328 89
all 20329
imp 20330 89
imp 20322 89
imp 20332 13518
imp 13513 20333
imp 20334 89
imp 20331 20335
imp 20336 89
imp 20337 89
imp 20323 20338
imp 20339 89
imp 20340 89
imp 15388 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
imp 13469 20346
imp 20347 15429
imp 20348 89
imp 20349 206
all 20350
imp 14063 20351
imp 330 20352
+ 4875 17
= 20354 0
imp 20355 1021
+ 4943 127
= 64 20357
imp 20358 89
imp 15535 20359
imp 20360 89
imp 20361 89
all 20362
imp 20363 89
imp 20355 89
imp 20365 13680
imp 4475 20366
imp 20367 89
imp 20364 20368
imp 20369 89
imp 20370 89
imp 20356 20371
imp 20372 89
imp 20373 89
imp 15519 20374
imp 20375 89
imp 20376 89
all 20377
imp 20378 89
imp 13635 20379
imp 20380 15560
imp 20381 89
imp 20382 206
all 20383
imp 14154 20384
imp 330 20385
all 20386
spec 3576 598 4599
spec 20387 450 20388
spec 20353 647 20389
spec 321 142 4599
mp 20320 20390 20391
mp 20265 20392 4599
spec 20316 1 20393
mp 20091 20394 4599
subst 4079 1 0 20395 8179
subst 20293 0 1 20396 17794
subst 20129 17 5 20292 20397
+ 4094 450
s 20399
= 20400 0
imp 20401 1021
= 64 3589
imp 20403 89
imp 14846 20404
imp 20405 89
imp 20406 89
all 20407
imp 20408 89
imp 20401 89
imp 20410 14789
imp 13281 20411
imp 20412 89
imp 20409 20413
imp 20414 89
imp 20415 89
imp 20402 20416
imp 20417 89
imp 20418 89
imp 14830 20419
imp 20420 89
imp 20421 89
all 20422
imp 20423 89
imp 2794 20424
imp 20425 14871
imp 20426 89
= 184 20191
imp 20428 89
all 20429
imp 20430 89
imp 20431 301
all 20432
all 20433
s 20026
* 20435 5
s 20436
= 751 20437
imp 20438 89
all 20439
imp 20440 89
* 1 20437
+ 20442 127
= 17 20443
imp 20444 89
all 20445
imp 20446 89
imp 20447 89
imp 20441 20448
imp 20449 89
imp 20450 89
imp 20434 20451
imp 20452 89
imp 20453 89
imp 262 20454
imp 20455 89
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
all 20460
imp 20461 89
imp 20462 13919
imp 20463 89
imp 20464 89
all 20465
imp 20466 89
s 20135
= 184 20468
imp 20469 89
all 20470
imp 20471 89
imp 20472 301
all 20473
all 20474
s 20143
* 20476 5
s 20477
= 751 20478
imp 20479 89
all 20480
imp 20481 89
* 1 20478
+ 20483 127
= 17 20484
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
imp 20482 20489
imp 20490 89
imp 20491 89
imp 20475 20492
imp 20493 89
imp 20494 89
imp 262 20495
imp 20496 89
imp 20497 89
all 20498
imp 20499 89
imp 20500 89
all 20501
imp 20502 89
imp 20503 13998
imp 20504 89
imp 20505 89
all 20506
imp 20507 89
= 3589 0
imp 20509 1021
= 64 19983
imp 20511 89
imp 15278 20512
imp 20513 89
imp 20514 89
all 20515
imp 20516 89
imp 20509 89
imp 20518 13341
imp 13336 20519
imp 20520 89
imp 20517 20521
imp 20522 89
imp 20523 89
imp 20510 20524
imp 20525 89
imp 20526 89
imp 15264 20527
imp 20528 89
imp 20529 89
all 20530
imp 20531 89
imp 13292 20532
imp 20533 15300
imp 20534 89
imp 20535 15303
imp 20508 20536
imp 20175 20537
imp 20218 15343
imp 20539 89
imp 20540 89
all 20541
imp 20542 89
s 20183
= 184 20544
imp 20545 89
all 20546
imp 20547 89
imp 20548 301
all 20549
all 20550
s 20191
* 20552 5
s 20553
= 751 20554
imp 20555 89
all 20556
imp 20557 89
* 1 20554
+ 20559 127
= 17 20560
imp 20561 89
all 20562
imp 20563 89
imp 20564 89
imp 20558 20565
imp 20566 89
imp 20567 89
imp 20551 20568
imp 20569 89
imp 20570 89
imp 262 20571
imp 20572 89
imp 20573 89
all 20574
imp 20575 89
imp 20576 89
all 20577
imp 20578 89
imp 20579 13701
imp 20580 89
imp 20581 89
all 20582
imp 20583 89
= 19983 0
imp 20585 1021
= 64 20026
imp 20587 89
imp 15404 20588
imp 20589 89
imp 20590 89
all 20591
imp 20592 89
imp 20585 89
imp 20594 13518
imp 13513 20595
imp 20596 89
imp 20593 20597
imp 20598 89
imp 20599 89
imp 20586 20600
imp 20601 89
imp 20602 89
imp 15388 20603
imp 20604 89
imp 20605 89
all 20606
imp 20607 89
imp 13469 20608
imp 20609 15429
imp 20610 89
imp 20611 15432
imp 20584 20612
imp 20543 20613
all 20614
+ 16088 1429
= 184 20616
imp 20617 89
all 20618
imp 20619 89
imp 20620 301
all 20621
all 20622
* 20468 5
s 20624
= 751 20625
imp 20626 89
all 20627
imp 20628 89
* 1 20625
+ 20630 127
= 17 20631
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
imp 20629 20636
imp 20637 89
imp 20638 89
imp 20623 20639
imp 20640 89
imp 20641 89
imp 262 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
all 20648
imp 20649 89
imp 20650 15473
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
s 20616
= 184 20656
imp 20657 89
all 20658
imp 20659 89
imp 20660 301
all 20661
all 20662
s 20468
* 20664 5
s 20665
= 751 20666
imp 20667 89
all 20668
imp 20669 89
* 1 20666
+ 20671 127
= 17 20672
imp 20673 89
all 20674
imp 20675 89
imp 20676 89
imp 20670 20677
imp 20678 89
imp 20679 89
imp 20663 20680
imp 20681 89
imp 20682 89
imp 262 20683
imp 20684 89
imp 20685 89
all 20686
imp 20687 89
imp 20688 89
all 20689
imp 20690 89
imp 20691 13824
imp 20692 89
imp 20693 89
all 20694
imp 20695 89
= 20026 0
imp 20697 1021
= 64 20143
imp 20699 89
imp 15535 20700
imp 20701 89
imp 20702 89
all 20703
imp 20704 89
imp 20697 89
imp 20706 13680
imp 4475 20707
imp 20708 89
imp 20705 20709
imp 20710 89
imp 20711 89
imp 20698 20712
imp 20713 89
imp 20714 89
imp 15519 20715
imp 20716 89
imp 20717 89
all 20718
imp 20719 89
imp 13635 20720
imp 20721 15560
imp 20722 89
imp 20723 3518
imp 20696 20724
imp 20655 20725
all 20726
all 20727
+ 16629 1458
= 184 20729
imp 20730 89
all 20731
imp 20732 89
imp 20733 301
all 20734
all 20735
* 20544 5
s 20737
= 751 20738
imp 20739 89
all 20740
imp 20741 89
* 1 20738
+ 20743 127
= 17 20744
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
imp 20742 20749
imp 20750 89
imp 20751 89
imp 20736 20752
imp 20753 89
imp 20754 89
imp 262 20755
imp 20756 89
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
imp 20763 3420
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
s 20729
= 184 20769
imp 20770 89
all 20771
imp 20772 89
imp 20773 301
all 20774
all 20775
s 20544
* 20777 5
s 20778
= 751 20779
imp 20780 89
all 20781
imp 20782 89
* 1 20779
+ 20784 127
= 17 20785
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
imp 20783 20790
imp 20791 89
imp 20792 89
imp 20776 20793
imp 20794 89
imp 20795 89
imp 262 20796
imp 20797 89
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
all 20802
imp 20803 89
imp 20804 3483
imp 20805 89
imp 20806 89
all 20807
imp 20808 89
= 20143 0
imp 20810 1021
= 64 20191
imp 20812 89
imp 2060 20813
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
imp 20810 89
imp 20819 2068
imp 2030 20820
imp 20821 89
imp 20818 20822
imp 20823 89
imp 20824 89
imp 20811 20825
imp 20826 89
imp 20827 89
imp 3161 20828
imp 20829 89
imp 20830 89
all 20831
imp 20832 89
imp 3250 20833
imp 20834 3515
imp 20835 89
imp 20836 3518
imp 20809 20837
imp 20768 20838
all 20839
all 20840
all 20841
+ 2938 142
spec 3525 20843 4599
spec 20842 598 20844
spec 20728 5 20845
spec 20615 127 20846
spec 20538 1 20847
mp 20134 20848 4599
+ 2938 647
s 20843
= 20064 1
* 450 598
+ 142 20853
+ 51 20854
= 1 20400
= 20400 1
+ 20854 51
* 598 605
+ 450 20859
+ 20860 51
= 20861 1
+ 51 20853
+ 142 20863
spec 17086 20853 17092
+ 20853 51
+ 142 20866
+ 20859 51
+ 450 20868
= 20869 1620
+ 20859 1
+ 1 20859
= 20871 20872
spec 15 20853 4599
spec 20873 51 20874
refl 20867
law 20876
subst 20870 20866 20863 20875 20877
+ 20860 1
+ 450 20871
= 20879 20880
+ 11627 1
= 20882 17087
all 20883
spec 23 142 4599
spec 20884 20853 20885
spec 20881 51 20886
subst 20862 20867 20864 20878 20887
subst 20862 20864 20855 20865 20888
s 20854
= 1 20861
+ 20854 0
s 20892
+ 20860 0
s 20894
= 20895 208
add0 20854
law 20897
refl 20893
law 20899
subst 20896 20892 20854 20898 20900
addS 20854 0
law 20902
subst 20862 20893 20890 20901 20903
refl 20858
law 20905
subst 20891 20858 20890 20904 20906
= 20400 208
= 20399 1
+ 20853 142
spec 20873 142 20874
= 20399 7118
= 2841 17607
spec 66 598 4599
spec 20913 450 20914
refl 20843
law 20916
subst 20912 2938 20853 20915 20917
subst 20909 20910 20854 20911 20918
refl 20851
law 20920
subst 20908 20843 20854 20919 20921
subst 20857 20890 20858 20907 20922
subst 20857 20858 20855 20889 20923
subst 20856 20851 20855 20924 20921
+ 20853 17036
+ 20859 15662
= 20927 1
+ 51 20910
+ 20859 450
+ 51 20930
= 20931 317
refl 20929
law 20933
subst 20932 20910 20854 20911 20934
+ 20859 317
+ 51 20871
= 20936 20937
* 605 776
+ 20939 8
+ 20939 1
+ 5 20941
= 20940 20942
all 20943
spec 34 20853 4599
spec 20944 51 20945
spec 20938 142 20946
subst 20928 20929 20855 20935 20947
+ 20853 647
+ 20859 649
= 20950 20871
= 649 1
= 1 15705
= 15705 1
+ 142 0
s 20955
= 15713 208
add0 142
law 20958
refl 20956
law 20960
subst 20957 20955 142 20959 20961
addS 142 0
law 20963
subst 20954 20956 647 20962 20964
refl 17025
law 20966
subst 20953 17025 647 20965 20967
subst 20952 17025 17036 17052 20968
refl 20949
law 20970
subst 20951 647 17036 20969 20971
+ 1 649
= 20064 20973
refl 20850
law 20975
subst 20974 2938 20853 20915 20976
subst 20852 20949 20926 20972 20977
subst 20852 20926 20855 20948 20978
subst 20852 20855 20851 20925 20979
subst 14341 20850 20851 20980 4599
mp 20467 20849 20981
subst 13361 20850 20851 20980 4599
mp 20427 20982 20983
subst 13417 8 17 20398 20984
mp 20128 4599 20985
intro 20986
gen 20987
mp 20093 20127 20988
intro 20989
dne 20990
mp 37 4599 20991
intro 20992
gen 20993
mp 20017 20063 20994
intro 20995
dne 20996
intro 20997
intro 20998
gen 20999
gen 21000
intro 21001
intro 21002
gen 21003
mp 19827 19973 21004
gen 21005
gen 21006
mp 3712 19773 21007
intro 21008
= 339 531
imp 21010 89
all 21011
imp 21012 89
imp 21013 89
= 59 2578
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
= 3545 0
imp 21020 1021
= 64 20843
imp 21022 89
imp 1161 21023
imp 21024 89
imp 21025 89
all 21026
imp 21027 89
imp 21020 89
imp 21029 1178
imp 1172 21030
imp 21031 89
imp 21028 21032
imp 21033 89
imp 21034 89
imp 21021 21035
imp 21036 89
imp 21037 89
imp 1129 21038
imp 21039 89
imp 21040 89
all 21041
imp 21042 89
imp 1124 21043
imp 21044 1196
imp 21045 89
imp 21046 206
all 21047
imp 21019 21048
spec 3537 2353 4599
spec 21049 17 21050
spec 196 1 4599
imp 721 201
imp 2634 21053
= 751 5
imp 21055 89
all 21056
imp 21057 89
imp 123 21058
imp 3107 21059
all 21060
spec 140 208 4599
spec 21061 17 21062
spec 21054 1 21063
mp 509 21064 4599
imp 207 721
imp 1091 21066
spec 3541 17 4599
spec 21067 1 21068
= 339 434
imp 21070 89
all 21071
imp 21072 89
= 1087 2577
imp 21074 89
all 21075
imp 21076 89
+ 2577 5
= 1087 21078
imp 21079 89
all 21080
imp 21081 89
imp 21082 1091
imp 21077 21083
= 2063 18
imp 21085 89
all 21086
imp 21087 89
imp 21088 2067
imp 2147 21089
all 21090
spec 2432 17 4599
spec 21091 69 21092
spec 21084 1 21093
= 69 69
spec 21071 5 4599
refl 69
law 21097
mp 21095 21096 21098
intro 21099
mp 21073 21094 21100
mp 21013 21101 4599
mp 1177 21069 21102
spec 7828 1 7829
mp 330 21104 4599
mp 7826 21105 13170
intro 21106
mp 207 21103 21107
mp 136 21065 21108
mp 195 21052 21109
intro 21110
mp 21014 21051 21111
intro 21112
intro 21113
gen 21114
gen 21115
gen 21116
mp 3577 21009 21117
intro 21118
all 4181
imp 21120 89
= 128 163
imp 21122 89
all 21123
imp 21124 89
= 143 161
imp 21126 89
all 21127
imp 21128 89
= 162 5
imp 21130 89
all 21131
imp 21132 89
imp 21133 721
imp 21129 21134
= 1620 17
imp 21136 89
all 21137
imp 21138 89
= 1620 5
imp 21140 89
all 21141
imp 21142 89
imp 123 21143
imp 21139 21144
all 21145
spec 140 17 4599
spec 21146 70 21147
spec 21135 5 21148
= 143 2483
imp 21150 89
all 21151
imp 21152 89
imp 330 21153
spec 360 17 4599
spec 21154 1 21155
spec 19246 1 19247
spec 112 1 4599
mp 112 21157 21158
subst 206 0 1 4599 19252
mp 206 4599 21160
intro 21161
mp 7827 21159 21162
mp 330 21156 21163
mp 21125 21149 21164
= 163 1
imp 21166 21133
spec 125 70 4599
spec 21167 5 21168
mp 1842 21169 4599
mp 21121 21165 21170
intro 21171
= 163 339
refl 70
law 21174
subst 21173 1 0 4599 21175
subst 21166 14683 0 14685 21176
= 1 163
subst 21178 70 5 4599 21175
subst 2592 70 0 21177 21179
mp 1021 4599 21180
intro 21181
mp 207 21172 21182
mp 132 4599 21183
intro 21184
gen 21185
mp 1844 4599 21186
intro 21187
dne 21188
intro 21189
intro 21190
gen 21191
gen 21192
mp 3542 21119 21193
intro 21194
mp 1197 4599 13010
intro 21196
dne 21197
mp 1194 21198 4599
mp 206 4599 21199
intro 21200
imp 3221 206
= 70 127
imp 21203 89
all 21204
imp 21205 89
imp 21206 89
imp 2060 1076
imp 21208 89
imp 21209 89
all 21210
imp 21211 89
imp 1086 2068
imp 2030 21213
imp 21214 89
imp 21212 21215
imp 21216 89
imp 21217 89
imp 1024 21218
imp 21219 89
imp 21220 89
imp 3161 21221
imp 21222 89
imp 21223 89
all 21224
imp 21225 89
imp 21226 206
all 21227
imp 1178 21228
spec 3531 5 4599
spec 21229 17 21230
mp 21207 21231 4599
spec 21202 1 21232
mp 1193 4599 4599
intro 21234
intro 21235
mp 1197 4599 21236
intro 21237
dne 21238
mp 1124 21239 4599
mp 1192 21233 21240
mp 206 4599 21241
intro 21242
mp 1194 21201 21243
intro 21244
dne 21245
intro 21246
gen 21247
intro 21248
gen 21249
gen 21250
mp 3538 21195 21251
intro 21252
imp 1020 2185
imp 1023 2185
imp 266 1044
all 21256
all 21257
imp 21258 1312
imp 21259 89
imp 21260 89
imp 262 21261
imp 21262 89
imp 21263 89
all 21264
imp 21265 89
imp 21266 89
all 21267
imp 21268 89
= 1895 127
imp 21270 89
imp 21269 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
imp 2509 89
imp 1086 21277
imp 1085 21278
imp 21279 89
imp 21276 21280
imp 21281 89
imp 21282 89
imp 21255 21283
imp 21284 89
imp 21285 89
imp 21254 21286
imp 21287 89
imp 2119 2185
imp 1130 2185
imp 266 2046
all 21291
all 21292
imp 21293 1312
imp 21294 89
imp 21295 89
imp 262 21296
imp 21297 89
imp 21298 89
all 21299
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 21304 1163
imp 21305 89
imp 21306 89
all 21307
imp 21308 89
imp 21309 3149
imp 21310 89
imp 21311 89
imp 21290 21312
imp 21313 89
imp 21314 89
imp 21289 21315
imp 21316 89
imp 21317 1023
imp 2159 21318
= 1895 598
imp 21320 89
imp 4002 21321
imp 21322 89
imp 21323 89
all 21324
imp 21325 89
= 2841 127
imp 21327 89
all 21328
imp 21329 89
imp 21330 89
imp 2796 21331
imp 2783 21332
imp 21333 89
imp 21326 21334
imp 21335 89
imp 21336 89
imp 19482 21337
imp 21338 89
imp 21339 89
imp 3988 21340
imp 21341 89
= 142 5
imp 3865 21343
imp 21342 21344
all 21345
all 21346
imp 5800 1130
= 1895 605
imp 21349 89
imp 18411 21350
imp 21351 89
imp 21352 89
all 21353
imp 21354 89
= 3331 127
imp 21356 89
all 21357
imp 21358 89
imp 21359 89
imp 7445 21360
imp 13281 21361
imp 21362 89
imp 21355 21363
imp 21364 89
imp 21365 89
imp 21348 21366
imp 21367 89
imp 21368 89
imp 18395 21369
imp 21370 89
imp 18190 2319
imp 21371 21372
all 21373
all 21374
all 21375
imp 14929 2252
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
imp 2262 18756
imp 13336 21382
imp 21383 89
imp 21381 21384
imp 21385 89
imp 21386 89
imp 2220 21387
imp 21388 89
imp 21389 89
imp 14915 21390
imp 21391 89
imp 15278 2297
imp 21393 89
imp 21394 89
all 21395
imp 21396 89
imp 2262 13341
imp 13336 21398
imp 21399 89
imp 21397 21400
imp 21401 89
imp 21402 89
imp 2281 21403
imp 21404 89
imp 21405 89
imp 15264 21406
imp 21407 89
imp 21408 2319
imp 21392 21409
all 21410
all 21411
all 21412
all 21413
spec 2326 127 4599
spec 21414 17 21415
spec 21376 5 21416
spec 21347 1 21417
spec 2322 0 21418
spec 21319 17 21419
mp 1103 21420 4599
intro 19252
mp 21254 4599 21422
mp 21255 4599 21422
imp 266 1147
all 21425
all 21426
imp 21427 305
imp 21428 89
imp 21429 89
imp 262 21430
imp 21431 89
imp 21432 89
all 21433
imp 21434 89
imp 21435 89
all 21436
imp 21437 89
* 51 17
= 21439 17
imp 21440 89
imp 21438 21441
imp 21442 89
spec 21274 51 4599
spec 934 127 4599
mp 21438 4599 21445
spec 56 17 4599
mp 21440 21446 21447
intro 21448
mp 21443 21444 21449
intro 21450
mp 21276 4599 21451
intro 4599
intro 21453
mp 21279 21452 21454
intro 21455
mp 21282 21424 21456
intro 21457
mp 21285 21423 21458
intro 21459
mp 21288 21421 21460
mp 1021 4599 21461
intro 21462
gen 21463
mp 1105 4599 21464
intro 21465
dne 21466
intro 21467
gen 21468
intro 21469
gen 21470
gen 21471
mp 3532 21253 21472
intro 21473
= 17 150
imp 15177 4024
imp 21476 89
imp 21477 89
all 21478
= 127 148
= 1 1525
spec 17050 17 17051
refl 148
law 21483
subst 21481 148 13415 21482 21484
imp 2801 2795
imp 1023 2795
imp 1531 2819
all 21488
all 21489
imp 21490 5313
imp 21491 89
imp 21492 89
imp 262 21493
imp 21494 89
imp 21495 89
all 21496
imp 21497 89
imp 21498 89
all 21499
imp 21500 89
imp 21501 1076
imp 21502 89
imp 21503 89
all 21504
imp 21505 89
imp 21506 13093
imp 21507 89
imp 21508 89
imp 21487 21509
imp 21510 89
imp 21511 89
imp 21486 21512
imp 21513 89
imp 21514 89
all 21515
imp 21516 89
imp 3073 21517
imp 3075 1410
imp 21519 89
imp 21518 21520
imp 21521 89
imp 14876 1130
imp 2833 14879
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 14885 2883
imp 2783 21529
imp 21530 89
imp 21528 21531
imp 21532 89
imp 21533 89
imp 21523 21534
imp 21535 89
imp 21536 89
imp 2802 21537
imp 21538 89
imp 21539 89
all 21540
imp 21541 89
imp 3073 21542
imp 21543 3077
imp 21544 89
* 1404 17
= 21546 0
imp 21547 1410
* 1570 127
= 64 21549
imp 21550 89
imp 4002 21551
imp 21552 89
imp 21553 89
all 21554
imp 21555 89
imp 21547 89
imp 21557 2883
imp 2783 21558
imp 21559 89
imp 21556 21560
imp 21561 89
imp 21562 89
imp 21548 21563
imp 21564 89
imp 21565 89
imp 3988 21566
imp 21567 89
imp 21568 89
all 21569
imp 21570 89
imp 3073 21571
imp 21572 4021
imp 21573 89
= 21549 0
imp 21575 2795
* 1535 142
= 64 21577
imp 21578 89
imp 19516 21579
imp 21580 89
imp 21581 89
all 21582
imp 21583 89
imp 21575 89
imp 21585 14789
imp 13281 21586
imp 21587 89
imp 21584 21588
imp 21589 89
imp 21590 89
imp 21576 21591
imp 21592 89
imp 21593 89
imp 19501 21594
imp 21595 89
imp 21596 89
all 21597
imp 21598 89
imp 2794 21599
imp 14805 1410
imp 21601 89
imp 21600 21602
imp 21603 89
imp 14748 1410
imp 15389 1410
imp 1566 14765
all 21607
all 21608
imp 21609 3360
imp 21610 89
imp 21611 89
imp 262 21612
imp 21613 89
imp 21614 89
all 21615
imp 21616 89
imp 21617 89
all 21618
imp 21619 89
imp 21620 15406
imp 21621 89
imp 21622 89
all 21623
imp 21624 89
imp 15412 14789
imp 13281 21626
imp 21627 89
imp 21625 21628
imp 21629 89
imp 21630 89
imp 21606 21631
imp 21632 89
imp 21633 89
imp 21605 21634
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
imp 2794 21639
imp 14805 1130
imp 21641 89
imp 21640 21642
imp 21643 89
imp 14846 1163
imp 21645 89
imp 21646 89
all 21647
imp 21648 89
imp 1173 14789
imp 13281 21650
imp 21651 89
imp 21649 21652
imp 21653 89
imp 21654 89
imp 1131 21655
imp 21656 89
imp 21657 89
imp 14830 21658
imp 21659 89
imp 21660 89
all 21661
imp 21662 89
imp 2794 21663
imp 21664 14871
imp 21665 89
= 142 128
imp 21666 21667
imp 21644 21668
imp 21604 21669
= 21577 0
imp 21671 5800
* 3426 450
= 64 21673
imp 21674 89
imp 15852 21675
imp 21676 89
imp 21677 89
all 21678
imp 21679 89
imp 21671 89
imp 21681 13341
imp 13336 21682
imp 21683 89
imp 21680 21684
imp 21685 89
imp 21686 89
imp 21672 21687
imp 21688 89
imp 21689 89
imp 15838 21690
imp 21691 89
imp 21692 89
all 21693
imp 21694 89
imp 13292 21695
imp 21696 15871
imp 21697 89
imp 15520 1023
imp 13327 15537
imp 21700 89
imp 21701 89
all 21702
imp 21703 89
imp 15543 13341
imp 13336 21705
imp 21706 89
imp 21704 21707
imp 21708 89
imp 21709 89
imp 21699 21710
imp 21711 89
imp 21712 89
imp 13297 21713
imp 21714 89
imp 21715 89
all 21716
imp 21717 89
imp 13292 21718
imp 21719 13359
imp 21720 89
imp 21408 89
all 21722
imp 21723 89
imp 13292 21724
imp 21725 15300
imp 21726 89
imp 21727 8274
imp 21721 21728
imp 21698 21729
all 21730
= 21673 0
imp 21732 1130
* 1672 598
= 64 21734
imp 21735 89
imp 13504 21736
imp 21737 89
imp 21738 89
all 21739
imp 21740 89
imp 21732 89
imp 21742 13518
imp 13513 21743
imp 21744 89
imp 21741 21745
imp 21746 89
imp 21747 89
imp 21733 21748
imp 21749 89
imp 21750 89
imp 13474 21751
imp 21752 89
imp 21753 89
all 21754
imp 21755 89
imp 13469 21756
imp 21757 13536
imp 21758 89
imp 15613 1023
imp 13559 15616
imp 21761 89
imp 21762 89
all 21763
imp 21764 89
imp 15622 13518
imp 13513 21766
imp 21767 89
imp 21765 21768
imp 21769 89
imp 21770 89
imp 21760 21771
imp 21772 89
imp 21773 89
imp 13545 21774
imp 21775 89
imp 21776 89
all 21777
imp 21778 89
imp 13469 21779
imp 21780 13578
imp 21781 89
imp 13469 18309
imp 21783 15429
imp 21784 89
imp 21785 3050
imp 21782 21786
imp 21759 21787
all 21788
all 21789
* 1672 142
= 21791 0
imp 21792 1130
* 1467 450
= 64 21794
imp 21795 89
imp 13670 21796
imp 21797 89
imp 21798 89
all 21799
imp 21800 89
imp 21792 89
imp 21802 13680
imp 4475 21803
imp 21804 89
imp 21801 21805
imp 21806 89
imp 21807 89
imp 21793 21808
imp 21809 89
imp 21810 89
imp 13640 21811
imp 21812 89
imp 21813 89
all 21814
imp 21815 89
imp 13635 21816
imp 21817 13698
imp 21818 89
= 1672 0
imp 21820 1023
= 64 1467
imp 21822 89
imp 13721 21823
imp 21824 89
imp 21825 89
all 21826
imp 21827 89
imp 21820 89
imp 21829 13680
imp 4475 21830
imp 21831 89
imp 21828 21832
imp 21833 89
imp 21834 89
imp 21821 21835
imp 21836 89
imp 21837 89
imp 13707 21838
imp 21839 89
imp 21840 89
all 21841
imp 21842 89
imp 13635 21843
imp 21844 13740
imp 21845 89
imp 15535 2297
imp 21847 89
imp 21848 89
all 21849
imp 21850 89
imp 2262 13680
imp 4475 21852
imp 21853 89
imp 21851 21854
imp 21855 89
imp 21856 89
imp 2281 21857
imp 21858 89
imp 21859 89
imp 15519 21860
imp 21861 89
imp 21862 89
all 21863
imp 21864 89
imp 13635 21865
imp 21866 15560
imp 21867 89
imp 21868 3050
imp 21846 21869
imp 21819 21870
all 21871
all 21872
all 21873
imp 207 21874
imp 14885 21875
imp 13802 2977
imp 21877 89
imp 21878 89
all 21879
imp 21880 89
imp 2946 4538
imp 4532 21882
imp 21883 89
imp 21881 21884
imp 21885 89
imp 21886 89
imp 2975 21887
imp 21888 89
imp 21889 89
imp 13788 21890
imp 21891 89
imp 21892 89
all 21893
imp 21894 89
imp 4486 21895
imp 21896 13821
imp 21897 89
imp 4523 2999
imp 21899 89
imp 21900 89
all 21901
imp 21902 89
imp 2796 4538
imp 4532 21904
imp 21905 89
imp 21903 21906
imp 21907 89
imp 21908 89
imp 2997 21909
imp 21910 89
imp 21911 89
imp 4492 21912
imp 21913 89
imp 21914 89
all 21915
imp 21916 89
imp 4486 21917
imp 21918 4556
imp 21919 89
imp 4486 18660
imp 21921 16254
imp 21922 89
imp 21923 3050
imp 21920 21924
imp 21898 21925
all 21926
all 21927
all 21928
imp 207 21929
imp 1268 21930
all 21931
spec 3099 450 4599
spec 21932 859 21933
spec 21876 5 21934
mp 14854 21935 17002
= 0 5
spec 7828 5 7829
= 648 1537
imp 21939 89
all 21940
imp 21941 89
+ 1542 142
= 17 21943
imp 21944 89
all 21945
imp 21946 89
imp 21947 89
imp 21942 21948
imp 21949 89
imp 21950 89
imp 1534 21951
imp 21952 89
imp 21953 89
imp 262 21954
imp 21955 89
imp 21956 89
all 21957
imp 21958 89
imp 21959 89
all 21960
imp 21961 89
imp 11942 330
spec 3102 598 4599
spec 21963 5 21964
mp 21962 21965 4599
mp 326 21938 21966
mp 21937 21967 13151
intro 21968
mp 1268 21936 21969
spec 21790 127 21970
spec 21731 17 21971
spec 21670 142 21972
imp 19516 1262
imp 21974 89
imp 21975 89
all 21976
imp 21977 89
imp 21978 14792
imp 21979 89
imp 21980 89
imp 11860 21981
imp 21982 89
imp 21983 89
imp 19501 21984
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
imp 2794 21989
imp 21990 21602
imp 21991 89
s 21577
+ 21993 1
= 21994 15152
imp 21995 89
all 21996
imp 21997 89
+ 15157 21577
= 17 21999
imp 22000 89
all 22001
imp 22002 89
imp 22003 89
imp 21998 22004
imp 22005 89
imp 22006 89
imp 15150 22007
imp 22008 89
imp 22009 89
imp 262 22010
imp 22011 89
imp 22012 89
all 22013
imp 22014 89
imp 22015 89
all 22016
imp 22017 89
= 648 15233
imp 22019 89
all 22020
imp 22021 89
+ 15238 142
= 17 22023
imp 22024 89
all 22025
imp 22026 89
imp 22027 89
imp 22022 22028
imp 22029 89
imp 22030 89
imp 15231 22031
imp 22032 89
imp 22033 89
imp 262 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
all 22040
imp 22041 89
imp 15258 119
imp 22042 22043
= 648 15357
imp 22045 89
all 22046
imp 22047 89
+ 15362 142
= 17 22049
imp 22050 89
all 22051
imp 22052 89
imp 22053 89
imp 22048 22054
imp 22055 89
imp 22056 89
imp 15355 22057
imp 22058 89
imp 22059 89
imp 262 22060
imp 22061 89
imp 22062 89
all 22063
imp 22064 89
imp 22065 89
all 22066
imp 22067 89
imp 15382 119
imp 22068 22069
all 22070
spec 1402 859 4599
spec 22071 1 22072
spec 22044 1211 22073
mp 15177 22074 4599
* 3426 127
s 22076
+ 22077 1
= 22078 15233
imp 22079 89
all 22080
imp 22081 89
+ 15238 22076
= 17 22083
imp 22084 89
all 22085
imp 22086 89
imp 22087 89
imp 22082 22088
imp 22089 89
imp 22090 89
imp 15231 22091
imp 22092 89
imp 22093 89
imp 262 22094
imp 22095 89
imp 22096 89
all 22097
imp 22098 89
imp 22099 89
all 22100
imp 22101 89
imp 11942 22102
spec 899 598 4599
spec 22103 5 22104
mp 21962 22105 4599
mp 22018 22075 22106
subst 21992 1 1211 22107 4599
mp 21574 21973 22108
mp 21545 22109 4599
mp 21522 22110 4599
subst 13417 13415 148 21485 22111
intro 22112
mp 4023 4599 4599
intro 22114
intro 22115
mp 21476 4599 22116
intro 22117
dne 22118
mp 4023 22113 22119
intro 22120
mp 15177 4599 4599
intro 22122
intro 22123
mp 21476 4599 22124
intro 22125
dne 22126
mp 15177 22121 22127
intro 22128
mp 21477 22129 4599
mp 21480 4599 22130
intro 22131
gen 22132
mp 21479 4599 22133
intro 22134
dne 22135
intro 22136
mp 3419 4599 4599
intro 22138
intro 22139
mp 3421 4599 22140
intro 22141
dne 22142
mp 3419 22137 22143
intro 22144
mp 3371 4599 4599
intro 22146
intro 22147
mp 3421 4599 22148
intro 22149
dne 22150
mp 3371 22145 22151
intro 22152
mp 3422 22153 4599
mp 21475 4599 22154
intro 22155
gen 22156
mp 3424 4599 22157
intro 22158
dne 22159
intro 22160
intro 22161
intro 22162
gen 22163
gen 22164
gen 22165
gen 22166
gen 22167
mp 3526 21474 22168
intro 22169
* 776 17
+ 3330 22171
+ 3332 22171
= 22172 22173
+ 127 9778
+ 22175 11473
+ 22176 1
* 809 5
+ 776 22178
+ 22179 1
= 22177 22180
= 22176 22179
imp 22181 22182
+ 142 9781
+ 598 127
+ 22184 22185
+ 22186 1
= 22187 8
= 22186 5
imp 22188 22189
all 22190
spec 40 3330 4599
spec 22191 3332 22192
spec 22183 22171 22193
* 809 127
+ 22176 22195
= 22196 1
+ 598 9778
+ 22198 450
= 22199 1
+ 22179 22195
= 9790 22201
subst 3244 127 42 4599 8167
* 809 13241
+ 776 22204
= 22205 1
* 17 776
+ 22207 605
+ 18863 22208
= 1 22201
= 22201 1
+ 18863 605
+ 22212 22207
+ 1029 776
* 127 809
+ 22214 22215
= 22216 1
+ 605 22207
+ 18863 22218
+ 776 22215
+ 1029 22220
+ 1029 1
= 22221 22222
spec 8709 22207 8710
refl 22219
law 22225
subst 22223 22218 22208 22224 22226
+ 22214 1
+ 1029 7328
= 22228 22229
* 17 1418
+ 22231 5
+ 22232 1
+ 22231 8
= 22233 22234
all 22235
spec 23 18863 4599
spec 22236 605 22237
spec 22230 22207 22238
subst 22217 22219 22209 22227 22239
+ 22212 22171
+ 22214 22195
= 22242 22228
= 9789 18967
spec 66 776 4599
spec 22244 17 22245
refl 22241
law 22247
subst 22243 22171 22207 22246 22248
+ 1 22195
= 22201 22250
= 22179 1
+ 605 18863
spec 8709 18863 8710
= 22179 7328
spec 22244 1 22245
refl 3332
law 22257
subst 22255 3331 18863 22256 22258
subst 22252 22253 22212 22254 22259
refl 22173
law 22261
subst 22251 3332 22212 22260 22262
subst 22211 22241 22213 22249 22263
subst 22211 22213 22209 22240 22264
subst 22210 22173 22209 22265 22262
+ 18863 22207
+ 605 22267
+ 1029 22215
+ 776 22269
= 22270 1
+ 776 22222
= 22272 22229
+ 809 8
+ 5 9810
= 22274 22275
all 22276
spec 34 605 4599
spec 22277 18863 22278
spec 22273 22207 22279
subst 22271 22219 22209 22227 22280
= 22205 7328
* 776 42
= 22204 1
+ 3331 22171
+ 22178 22195
= 22286 1
+ 18863 22171
+ 1029 22195
= 22289 22222
refl 22288
law 22291
subst 22290 22171 22207 22246 22292
= 22286 22250
refl 22285
law 22295
subst 22294 3331 18863 22256 22296
subst 22287 22288 22267 22293 22297
* 809 8
+ 22178 9789
= 22299 22300
* 1418 8
+ 8506 9791
= 22302 22303
all 22304
spec 74 776 4599
spec 22305 1 22306
spec 22301 17 22307
subst 22284 22285 22267 22298 22308
+ 605 22283
refl 22310
law 22311
subst 22282 22283 22267 22309 22312
subst 22206 22268 22209 22281 22313
subst 22206 22209 22173 22266 22314
subst 22202 42 127 22203 22315
subst 22200 3326 22173 22316 4599
+ 1 9778
+ 22318 450
= 22196 22319
refl 450
law 22321
subst 3067 450 3319 4599 22322
+ 1895 17
+ 22324 9778
+ 22325 450
= 22196 22326
refl 809
law 22328
subst 13629 809 1570 4599 22329
+ 142 18437
+ 22207 22331
+ 17 22332
+ 5 22333
* 1570 17
+ 22335 5
+ 22336 3322
+ 22337 142
* 1535 127
+ 22339 17
+ 22340 9778
+ 22341 450
= 1 22342
= 22342 1
+ 22207 18437
+ 17 22345
+ 5 22346
+ 22347 142
+ 22215 10106
+ 127 22349
+ 17 22350
+ 22351 450
= 22352 1
+ 22346 142
+ 5 22354
+ 22350 450
+ 17 22356
= 22357 25
= 22356 1
+ 22345 142
+ 17 22360
+ 22349 450
+ 127 22362
= 22363 128
= 22362 1
+ 18437 142
+ 22207 22366
+ 10106 450
+ 22215 22368
+ 22215 1
= 22369 22370
+ 10106 1
+ 1 10106
= 22372 22373
spec 15 18437 4599
spec 22374 142 22375
refl 22367
law 22377
subst 22371 22366 22331 22376 22378
+ 22349 1
+ 22215 22372
= 22380 22381
* 142 1418
+ 22383 5
+ 22384 1
+ 22383 8
= 22385 22386
all 22387
spec 23 22207 4599
spec 22388 18437 22389
spec 22382 142 22390
subst 22365 22367 22332 22379 22391
refl 22361
law 22393
subst 22364 22360 22332 22392 22394
+ 22350 1
+ 127 22380
= 22396 22397
spec 17874 22345 17875
spec 22398 142 22399
subst 22359 22361 22333 22395 22400
refl 22355
law 22402
subst 22358 22354 22333 22401 22403
+ 22351 1
+ 17 22396
= 22405 22406
spec 15762 22346 15763
spec 22407 142 22408
subst 22353 22355 22334 22404 22409
= 22342 7118
= 22341 1
+ 17 22207
+ 5 22413
+ 22414 18437
+ 127 22215
+ 17 22416
+ 22417 10106
= 22418 1
+ 22413 18437
+ 5 22420
+ 22416 10106
+ 17 22422
= 22423 25
+ 22416 1
+ 127 22370
= 22425 22426
spec 17874 22207 17875
spec 22427 18437 22428
refl 22421
law 22430
subst 22424 22420 22346 22429 22431
+ 22417 1
+ 17 22425
= 22433 22434
spec 15762 22413 15763
spec 22435 18437 22436
subst 22419 22421 22347 22432 22437
+ 22414 3322
+ 22417 9778
= 22440 22433
spec 22244 598 22245
refl 22439
law 22443
subst 22441 3322 18437 22442 22444
= 22341 22318
= 22340 1
+ 22413 5
+ 22416 17
= 22449 1
+ 5 22207
+ 17 22451
+ 127 25
+ 17 128
= 22453 22454
spec 17824 5 17825
spec 22455 22207 22456
+ 22207 5
+ 17 22458
+ 22215 17
+ 127 22460
= 22461 128
+ 1 22215
= 22370 22463
spec 15 22207 4599
spec 22464 5 22465
refl 22459
law 22467
subst 22462 22458 22451 22466 22468
spec 22427 5 22428
subst 22450 22459 22452 22469 22470
subst 22450 22452 22414 22457 22471
= 22340 42
= 22339 1
+ 51 776
* 22475 17
+ 51 809
* 22477 127
= 22478 1
+ 21439 22171
+ 4277 22195
= 22481 1
+ 17 22171
+ 127 22195
= 22484 128
refl 22483
law 22486
subst 22485 22171 22207 22246 22487
= 22481 22250
refl 22480
law 22490
subst 22489 21439 17 21447 22491
subst 22482 22483 22413 22488 22492
* 22477 1
+ 55 9789
= 22494 22495
spec 17748 776 17749
spec 22496 17 22497
subst 22479 22480 22413 22493 22498
= 22339 1895
= 1535 1
+ 776 51
+ 1 809
= 9810 22503
spec 15 776 4599
spec 22504 51 22505
+ 809 51
= 1 22507
= 22507 1
s 9807
+ 809 0
s 22511
= 22512 208
refl 22510
law 22514
subst 22513 9807 776 9809 22515
addS 776 0
law 22517
subst 22509 22510 1570 22516 22518
refl 22502
law 22520
subst 22508 22502 1570 22519 22521
subst 22501 22502 22475 22506 22522
refl 22335
law 22524
subst 22500 1570 22475 22523 22525
subst 22474 22476 22413 22499 22526
refl 22336
law 22528
subst 22473 22335 22413 22527 22529
subst 22447 22448 22414 22472 22530
refl 22337
law 22532
subst 22446 22336 22414 22531 22533
subst 22412 22439 22415 22445 22534
subst 22412 22415 22347 22438 22535
refl 22338
law 22537
subst 22411 22337 22347 22536 22538
subst 22344 22348 22334 22410 22539
subst 22343 22338 22334 22540 22538
+ 17 22331
+ 5 22542
+ 22543 22207
+ 450 10106
+ 127 22545
+ 17 22546
+ 22547 22215
= 22548 1
+ 22542 22207
+ 5 22550
+ 22546 22215
+ 17 22552
= 22553 25
= 22552 1
+ 22331 22207
+ 17 22556
+ 22545 22215
+ 127 22558
= 22559 128
= 22558 1
+ 142 22345
+ 450 22370
+ 22215 1620
= 22563 22564
spec 17090 22207 17091
spec 22565 18437 22566
+ 18437 22207
+ 142 22568
+ 10106 22215
+ 450 22570
= 22571 1620
spec 22374 22207 22375
refl 22569
law 22574
subst 22572 22568 22345 22573 22575
+ 22545 1
+ 450 22372
= 22577 22578
spec 20884 18437 20885
spec 22579 22207 22580
subst 22561 22569 22562 22576 22581
subst 22561 22562 22332 22567 22582
refl 22557
law 22584
subst 22560 22556 22332 22583 22585
+ 22546 1
+ 127 22577
= 22587 22588
spec 17874 22331 17875
spec 22589 22207 22590
subst 22555 22557 22333 22586 22591
refl 22551
law 22593
subst 22554 22550 22333 22592 22594
+ 22547 1
+ 17 22587
= 22596 22597
spec 15762 22542 15763
spec 22598 22207 22599
subst 22549 22551 22334 22595 22600
+ 22543 22171
+ 22547 22195
= 22603 22596
refl 22602
law 22605
subst 22604 22171 22207 22246 22606
= 22196 22250
= 22176 1
+ 17 18437
+ 22610 18393
+ 127 10106
+ 22612 18460
= 22613 1
+ 5 22331
+ 17 22615
spec 22455 22331 22456
+ 18437 18393
+ 17 22618
+ 10106 18460
+ 127 22620
= 22621 128
= 22620 1
+ 5 22366
+ 17 22368
= 22625 25
refl 22624
law 22627
subst 22626 22366 22331 22376 22628
+ 10106 25
+ 17 22372
= 22630 22631
+ 10110 8
+ 5 10111
= 22633 22634
all 22635
spec 34 18437 4599
spec 22636 5 22637
spec 22632 142 22638
subst 22623 22624 22615 22629 22639
refl 22619
law 22641
subst 22622 22618 22615 22640 22642
+ 22612 1
+ 127 22372
= 22644 22645
spec 17874 18437 17875
spec 22646 18393 22647
subst 22614 22619 22616 22643 22648
subst 22614 22616 22543 22617 22649
+ 22610 3329
+ 22612 11473
= 22652 22644
spec 17050 5 17051
refl 22651
law 22655
subst 22653 3329 18393 22654 22656
+ 1 11473
= 22176 22658
= 22175 128
refl 3328
law 22661
subst 22660 3322 18437 22442 22662
refl 3330
law 22664
subst 22659 3328 22610 22663 22665
subst 22609 22651 22611 22657 22666
subst 22609 22611 22543 22650 22667
refl 22172
law 22669
subst 22608 3330 22543 22668 22670
subst 22197 22602 22544 22607 22671
subst 22197 22544 22334 22601 22672
subst 22197 22334 22338 22541 22673
subst 22327 1570 809 22330 22674
subst 22320 3319 450 22323 22675
subst 22197 3324 22173 22317 22676
mp 22174 22194 22677
intro 22678
intro 22679
intro 22680
intro 22681
gen 22682
gen 22683
gen 22684
gen 22685
gen 22686
gen 22687
gen 22688
gen 22689
gen 22690
gen 22691
mp 3347 22170 22692
intro 22693
imp 3371 3483
imp 22695 89
imp 22696 89
all 22697
imp 13101 89
all 22699
imp 22700 89
imp 3073 22701
imp 22702 3087
imp 22703 89
imp 22704 13417
imp 21522 22705
imp 14779 1163
imp 22707 89
imp 22708 89
all 22709
imp 22710 89
imp 22711 21652
imp 22712 89
imp 22713 89
imp 2121 22714
imp 22715 89
imp 22716 89
imp 14749 22717
imp 22718 89
imp 22719 89
all 22720
imp 22721 89
imp 2794 22722
imp 22723 14807
imp 22724 89
imp 21666 119
imp 22725 22726
all 22727
spec 3231 1 4599
spec 3230 142 22729
spec 22728 127 22730
spec 22706 17 22731
imp 21501 1262
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
imp 22737 3624
imp 22738 89
imp 22739 89
imp 11860 22740
imp 22741 89
imp 22742 89
imp 21486 22743
imp 22744 89
imp 22745 89
all 22746
imp 22747 89
imp 3073 22748
imp 22749 21520
imp 22750 89
imp 11858 2592
imp 1562 22752
= 648 6860
imp 22754 89
all 22755
imp 22756 89
+ 6865 142
= 17 22758
imp 22759 89
all 22760
imp 22761 89
imp 22762 89
imp 22757 22763
imp 22764 89
imp 22765 89
imp 11931 22766
imp 22767 89
imp 22768 89
imp 262 22769
imp 22770 89
imp 22771 89
all 22772
imp 22773 89
imp 22774 89
all 22775
imp 22776 89
imp 11942 119
imp 22777 22778
all 22779
spec 1402 450 4599
spec 22780 5 22781
spec 22753 1 22782
mp 1597 22783 4599
mp 3371 22784 4599
subst 22751 5 1 22785 4599
mp 3419 22732 22786
mp 3482 22787 4599
intro 22788
mp 3482 4599 4599
intro 22790
intro 22791
mp 22695 4599 22792
intro 22793
dne 22794
mp 3482 22789 22795
intro 22796
mp 22695 4599 22148
intro 22798
dne 22799
mp 3371 22797 22800
intro 22801
mp 22696 22802 4599
mp 20128 4599 22803
intro 22804
gen 22805
mp 22698 4599 22806
intro 22807
dne 22808
intro 22809
mp 3277 4599 4599
intro 22811
intro 22812
mp 3279 4599 22813
intro 22814
dne 22815
mp 3277 22810 22816
intro 22817
mp 3243 4599 4599
intro 22819
intro 22820
mp 3279 4599 22821
intro 22822
dne 22823
mp 3243 22818 22824
intro 22825
mp 3280 22826 4599
mp 37 4599 22827
intro 22828
gen 22829
mp 3282 4599 22830
intro 22831
dne 22832
intro 22833
intro 22834
gen 22835
gen 22836
gen 22837
gen 22838
mp 3316 22694 22839
intro 22840
mp 3223 4599 4599
intro 22842
intro 22843
mp 3225 4599 22844
intro 22845
dne 22846
mp 1284 22847 4599
subst 4079 1 0 22848 8179
mp 1285 4599 4599
intro 22850
intro 22851
mp 3204 4599 22852
intro 22853
dne 22854
mp 1284 22855 4599
subst 2592 0 1 22849 22856
mp 119 4599 22857
intro 22858
imp 2095 2999
imp 22860 89
imp 22861 89
all 22862
imp 22863 89
imp 2796 2068
imp 2030 22865
imp 22866 89
imp 22864 22867
imp 22868 89
imp 22869 89
imp 2803 22870
imp 22871 89
imp 22872 89
imp 3251 22873
imp 22874 89
imp 22875 89
all 22876
imp 22877 89
imp 2060 2999
imp 22879 89
imp 22880 89
all 22881
imp 22882 89
imp 22883 22867
imp 22884 89
imp 22885 89
imp 3852 22886
imp 22887 89
imp 22888 89
imp 3161 22889
imp 22890 89
imp 22891 89
all 22892
imp 22893 89
imp 22894 2592
imp 22878 22895
imp 4142 7439
imp 22897 89
imp 22898 89
all 22899
imp 22900 89
imp 7445 2307
imp 2261 22902
imp 22903 89
imp 22901 22904
imp 22905 89
imp 22906 89
imp 18694 22907
imp 22908 89
imp 22909 89
imp 4128 22910
imp 22911 89
imp 22912 89
all 22913
imp 22914 89
imp 2295 7439
imp 22916 89
imp 22917 89
all 22918
imp 22919 89
imp 22920 22904
imp 22921 89
imp 22922 89
imp 7423 22923
imp 22924 89
imp 22925 89
imp 2280 22926
imp 22927 89
imp 22928 89
all 22929
imp 22930 89
imp 22931 119
imp 22915 22932
all 22933
imp 2873 1163
imp 22935 89
imp 22936 89
all 22937
imp 22938 89
imp 1173 2883
imp 2783 22940
imp 22941 89
imp 22939 22942
imp 22943 89
imp 22944 89
imp 2121 22945
imp 22946 89
imp 22947 89
imp 2858 22948
imp 22949 89
imp 22950 89
all 22951
imp 22952 89
imp 3033 1163
imp 22954 89
imp 22955 89
all 22956
imp 22957 89
imp 22958 22942
imp 22959 89
imp 22960 89
imp 1131 22961
imp 22962 89
imp 22963 89
imp 3019 22964
imp 22965 89
imp 22966 89
all 22967
imp 22968 89
imp 22969 119
imp 22953 22970
all 22971
all 22972
spec 3182 17 4599
spec 22973 127 22974
spec 22934 5 22975
spec 22896 1 22976
mp 3203 4599 4599
intro 22978
intro 22979
mp 3204 4599 22980
intro 22981
dne 22982
mp 1244 22983 4599
mp 3202 22977 22984
mp 3222 4599 4599
intro 22986
intro 22987
mp 3225 4599 22988
intro 22989
dne 22990
mp 1244 22991 4599
mp 3221 22985 22992
mp 119 4599 22993
intro 22994
mp 1284 22859 22995
intro 22996
dne 22997
intro 22998
intro 22999
gen 23000
gen 23001
gen 23002
gen 23003
mp 3232 22841 23004
intro 23005
imp 4142 2297
imp 23007 89
imp 23008 89
all 23009
imp 23010 89
imp 23011 2310
imp 23012 89
imp 23013 89
imp 2859 23014
imp 23015 89
imp 23016 89
imp 4128 23017
imp 23018 89
imp 23019 89
all 23020
= 2136 450
imp 23022 89
imp 2250 23023
imp 23024 89
imp 23025 89
all 23026
imp 23027 89
= 2263 17
imp 23029 89
all 23030
imp 23031 89
imp 23032 89
imp 2262 23033
imp 2261 23034
imp 23035 89
imp 23028 23036
imp 23037 89
imp 23038 89
imp 2220 23039
imp 23040 89
imp 23041 89
imp 2219 23042
imp 23043 89
imp 2833 2999
imp 23045 89
imp 23046 89
all 23047
imp 23048 89
imp 23049 3007
imp 23050 89
imp 23051 89
imp 2803 23052
imp 23053 89
imp 23054 89
imp 2802 23055
imp 23056 89
= 142 127
imp 23057 23058
imp 21342 23059
= 3734 605
imp 23061 89
imp 19516 23062
imp 23063 89
imp 23064 89
all 23065
imp 23066 89
= 3331 142
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
imp 7445 23072
imp 13281 23073
imp 23074 89
imp 23067 23075
imp 23076 89
imp 23077 89
imp 19502 23078
imp 23079 89
imp 23080 89
imp 19501 23081
imp 23082 89
= 450 5
imp 18190 23084
imp 23083 23085
all 23086
imp 5735 5800
imp 15852 18746
imp 23089 89
imp 23090 89
all 23091
imp 23092 89
imp 23093 18759
imp 23094 89
imp 23095 89
imp 23088 23096
imp 23097 89
imp 23098 89
imp 15838 23099
imp 23100 89
= 598 5
imp 18249 23102
imp 23101 23103
all 23104
all 23105
imp 5866 1130
imp 13504 18825
imp 23108 89
imp 23109 89
all 23110
imp 23111 89
imp 23112 18838
imp 23113 89
imp 23114 89
imp 23107 23115
imp 23116 89
imp 23117 89
imp 13474 23118
imp 23119 89
= 64 809
imp 23121 89
imp 15404 23122
imp 23123 89
imp 23124 89
all 23125
imp 23126 89
imp 7589 13518
imp 13513 23128
imp 23129 89
imp 23127 23130
imp 23131 89
imp 23132 89
imp 14391 23133
imp 23134 89
imp 23135 89
imp 15388 23136
imp 23137 89
imp 23138 2319
imp 23120 23139
all 23140
all 23141
all 23142
imp 13670 2252
imp 23144 89
imp 23145 89
all 23146
imp 23147 89
imp 2262 18940
imp 4475 23149
imp 23150 89
imp 23148 23151
imp 23152 89
imp 23153 89
imp 2220 23154
imp 23155 89
imp 23156 89
imp 13640 23157
imp 23158 89
imp 21862 2319
imp 23159 23160
all 23161
all 23162
all 23163
all 23164
spec 2326 450 4599
spec 23165 142 23166
spec 23143 127 23167
spec 23106 5 23168
spec 23087 17 23169
spec 23060 1 23170
mp 23044 23171 4599
mp 23019 23172 4599
mp 20128 4599 23173
intro 23174
gen 23175
mp 23021 4599 23176
intro 23177
dne 23178
mp 37 4599 23179
intro 23180
gen 23181
mp 3159 4599 23182
intro 23183
dne 23184
intro 23185
intro 23186
gen 23187
gen 23188
gen 23189
gen 23190
mp 3183 23006 23191
intro 23192
imp 3243 89
all 23194
spec 903 127 4599
imp 1237 89
all 23197
spec 903 17 4599
= 0 142
imp 23200 89
spec 19246 142 19247
spec 112 142 4599
mp 10194 23202 23203
spec 21963 17 21964
mp 1562 23205 4599
mp 579 8526 23206
mp 8525 23207 8568
intro 23208
= 82 0
subst 3372 142 0 4599 8580
* 69 0
= 23212 1
* 64 0
mul0 64
law 23215
* 1 0
= 23212 23217
* 59 0
refl 23219
law 23220
subst 23218 59 64 19459 23221
subst 23213 23214 0 23216 23222
subst 23210 0 142 23211 23223
* 69 450
= 1 23225
= 4276 605
imp 23227 89
all 23228
imp 23229 89
imp 23230 2795
= 2797 776
imp 23232 89
all 23233
imp 23234 89
+ 1418 127
= 23236 1527
= 1428 10518
imp 23238 89
all 23239
imp 23240 89
+ 10523 450
= 17 23242
imp 23243 89
all 23244
imp 23245 89
imp 23246 89
imp 23241 23247
imp 23248 89
imp 23249 89
imp 10516 23250
imp 23251 89
imp 23252 89
imp 262 23253
imp 23254 89
imp 23255 89
all 23256
imp 23257 89
imp 23258 89
all 23259
imp 23260 89
= 648 1432
imp 23262 89
all 23263
imp 23264 89
+ 1437 142
= 17 23266
imp 23267 89
all 23268
imp 23269 89
imp 23270 89
imp 23265 23271
imp 23272 89
imp 23273 89
imp 1427 23274
imp 23275 89
imp 23276 89
imp 262 23277
imp 23278 89
imp 23279 89
all 23280
imp 23281 89
imp 23282 89
all 23283
imp 23284 89
* 59 809
= 23286 17
imp 23287 89
imp 1237 23288
imp 23289 89
imp 23290 89
imp 23285 23291
imp 23292 89
imp 23293 89
imp 23261 23294
imp 23295 89
imp 23296 89
imp 23237 23297
imp 23298 89
imp 23299 89
all 23300
imp 23301 89
imp 23302 89
all 23303
imp 23304 89
imp 23305 89
all 23306
imp 23307 89
imp 23308 89
all 23309
imp 23310 89
imp 23235 23311
imp 23312 89
imp 23231 23313
imp 23314 89
= 1949 605
= 4319 6860
imp 23317 89
all 23318
imp 23319 89
+ 6865 598
= 17 23321
imp 23322 89
all 23323
imp 23324 89
imp 23325 89
imp 23320 23326
imp 23327 89
imp 23328 89
imp 11931 23329
imp 23330 89
imp 23331 89
imp 262 23332
imp 23333 89
imp 23334 89
all 23335
imp 23336 89
imp 23337 89
all 23338
imp 23339 89
* 70 450
= 23341 127
imp 3243 23342
imp 1562 23343
imp 23340 23344
imp 23316 23345
imp 23315 23346
= 11099 776
imp 23348 89
all 23349
imp 23350 89
imp 23351 5800
= 7328 809
imp 23353 89
all 23354
imp 23355 89
+ 1527 127
= 23357 1466
= 648 10518
imp 23359 89
all 23360
imp 23361 89
+ 10523 142
= 17 23363
imp 23364 89
all 23365
imp 23366 89
imp 23367 89
imp 23362 23368
imp 23369 89
imp 23370 89
imp 10516 23371
imp 23372 89
imp 23373 89
imp 262 23374
imp 23375 89
imp 23376 89
all 23377
imp 23378 89
imp 23379 89
all 23380
imp 23381 89
* 59 1418
= 23383 17
imp 23384 89
imp 1237 23385
imp 23386 89
imp 23387 89
imp 23382 23388
imp 23389 89
imp 23390 89
imp 8560 23391
imp 23392 89
imp 23393 89
imp 23358 23394
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
imp 23402 89
all 23403
imp 23404 89
imp 23405 89
all 23406
imp 23407 89
imp 23356 23408
imp 23409 89
imp 23352 23410
imp 23411 89
= 3745 776
= 1405 1674
imp 23414 89
all 23415
imp 23416 89
+ 1679 605
= 17 23418
imp 23419 89
all 23420
imp 23421 89
imp 23422 89
imp 23417 23423
imp 23424 89
imp 23425 89
imp 1671 23426
imp 23427 89
imp 23428 89
imp 262 23429
imp 23430 89
imp 23431 89
all 23432
imp 23433 89
imp 23434 89
all 23435
imp 23436 89
* 59 598
= 23438 142
imp 3371 23439
imp 22777 23440
imp 23437 23441
imp 23413 23442
imp 23412 23443
all 23444
= 12613 809
imp 23446 89
all 23447
imp 23448 89
imp 23449 5735
= 9810 1418
imp 23451 89
all 23452
imp 23453 89
+ 1466 127
= 23455 1429
= 1428 5693
imp 23457 89
all 23458
imp 23459 89
+ 5698 450
= 17 23461
imp 23462 89
all 23463
imp 23464 89
imp 23465 89
imp 23460 23466
imp 23467 89
imp 23468 89
imp 5691 23469
imp 23470 89
imp 23471 89
imp 262 23472
imp 23473 89
imp 23474 89
all 23475
imp 23476 89
imp 23477 89
all 23478
imp 23479 89
= 648 8535
imp 23481 89
all 23482
imp 23483 89
+ 8540 142
= 17 23485
imp 23486 89
all 23487
imp 23488 89
imp 23489 89
imp 23484 23490
imp 23491 89
imp 23492 89
imp 8533 23493
imp 23494 89
imp 23495 89
imp 262 23496
imp 23497 89
imp 23498 89
all 23499
imp 23500 89
imp 23501 89
all 23502
imp 23503 89
* 59 1527
= 23505 17
imp 23506 89
imp 1237 23507
imp 23508 89
imp 23509 89
imp 23504 23510
imp 23511 89
imp 23512 89
imp 23480 23513
imp 23514 89
imp 23515 89
imp 23456 23516
imp 23517 89
imp 23518 89
all 23519
imp 23520 89
imp 23521 89
all 23522
imp 23523 89
imp 23524 89
all 23525
imp 23526 89
imp 23527 89
all 23528
imp 23529 89
imp 23454 23530
imp 23531 89
imp 23450 23532
imp 23533 89
= 1938 809
= 1428 1469
imp 23536 89
all 23537
imp 23538 89
+ 1474 450
= 17 23540
imp 23541 89
all 23542
imp 23543 89
imp 23544 89
imp 23539 23545
imp 23546 89
imp 23547 89
imp 1465 23548
imp 23549 89
imp 23550 89
imp 262 23551
imp 23552 89
imp 23553 89
all 23554
imp 23555 89
imp 23556 89
all 23557
imp 23558 89
imp 11858 1701
imp 1699 23560
imp 23559 23561
imp 23535 23562
imp 23534 23563
all 23564
all 23565
= 10246 1418
imp 23567 89
all 23568
imp 23569 89
imp 23570 5866
= 8787 1527
imp 23572 89
all 23573
imp 23574 89
+ 1429 127
= 23576 1458
= 1428 5824
imp 23578 89
all 23579
imp 23580 89
+ 5829 450
= 17 23582
imp 23583 89
all 23584
imp 23585 89
imp 23586 89
imp 23581 23587
imp 23588 89
imp 23589 89
imp 5821 23590
imp 23591 89
imp 23592 89
imp 262 23593
imp 23594 89
imp 23595 89
all 23596
imp 23597 89
imp 23598 89
all 23599
imp 23600 89
= 648 5693
imp 23602 89
all 23603
imp 23604 89
+ 5698 142
= 17 23606
imp 23607 89
all 23608
imp 23609 89
imp 23610 89
imp 23605 23611
imp 23612 89
imp 23613 89
imp 5691 23614
imp 23615 89
imp 23616 89
imp 262 23617
imp 23618 89
imp 23619 89
all 23620
imp 23621 89
imp 23622 89
all 23623
imp 23624 89
imp 23625 7907
imp 23626 89
imp 23627 89
imp 23601 23628
imp 23629 89
imp 23630 89
imp 23577 23631
imp 23632 89
imp 23633 89
all 23634
imp 23635 89
imp 23636 89
all 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
imp 23575 23645
imp 23646 89
imp 23571 23647
imp 23648 89
imp 1237 1496
imp 1494 23650
imp 1457 23651
imp 1419 23652
imp 23649 23653
all 23654
all 23655
all 23656
+ 1467 1
= 23658 1527
imp 23659 89
all 23660
imp 23661 89
imp 23662 1410
= 5428 1466
imp 23664 89
all 23665
imp 23666 89
+ 1458 127
= 23668 1420
= 1428 6022
imp 23670 89
all 23671
imp 23672 89
+ 6027 450
= 17 23674
imp 23675 89
all 23676
imp 23677 89
imp 23678 89
imp 23673 23679
imp 23680 89
imp 23681 89
imp 6020 23682
imp 23683 89
imp 23684 89
imp 262 23685
imp 23686 89
imp 23687 89
all 23688
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 9059 1500
imp 23694 89
imp 23695 89
imp 23693 23696
imp 23697 89
imp 23698 89
imp 23669 23699
imp 23700 89
imp 23701 89
all 23702
imp 23703 89
imp 23704 89
all 23705
imp 23706 89
imp 23707 89
all 23708
imp 23709 89
imp 23710 89
all 23711
imp 23712 89
imp 23667 23713
imp 23714 89
imp 23663 23715
imp 23716 89
imp 23285 1600
imp 23261 23718
imp 23237 23719
imp 23717 23720
all 23721
all 23722
all 23723
all 23724
+ 1430 1
= 23726 598
imp 23727 89
all 23728
imp 23729 89
imp 23730 1410
= 1412 1429
imp 23732 89
all 23733
imp 23734 89
= 1417 4828
imp 9203 1503
imp 23737 89
imp 23738 89
imp 23736 23739
imp 23740 89
imp 23741 89
all 23742
imp 23743 89
imp 23744 89
all 23745
imp 23746 89
imp 23747 89
all 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 23735 23753
imp 23754 89
imp 23731 23755
imp 23756 89
= 1525 1466
imp 8560 1601
imp 23758 23759
imp 23757 23760
all 23761
all 23762
all 23763
all 23764
all 23765
spec 1610 598 4599
spec 23766 450 23767
spec 23725 142 23768
spec 23657 127 23769
spec 23566 17 23770
spec 23445 5 23771
spec 23347 1 23772
mp 1524 23773 4599
mp 1526 23774 4599
mp 1562 23775 4599
mp 1597 23776 4599
mp 1237 23777 4599
refl 1598
law 23779
subst 23226 1598 17 23778 23780
subst 10286 1598 0 23224 23781
mp 1023 23209 23782
intro 23783
subst 206 0 142 4599 19252
mp 1410 23784 23785
intro 23786
mp 23201 23204 23787
mp 16309 4599 23788
intro 23789
gen 23790
mp 23198 23199 23791
intro 23792
dne 23793
mp 445 4599 23794
intro 23795
gen 23796
mp 23195 23196 23797
intro 23798
dne 23799
mp 579 4599 23800
intro 23801
gen 23802
mp 23195 23196 23803
intro 23804
dne 23805
mp 326 4599 23806
intro 23807
gen 23808
mp 460 4599 23809
intro 23810
dne 23811
intro 23812
intro 23813
gen 23814
gen 23815
gen 23816
mp 3141 23193 23817
intro 23818
imp 1349 330
all 23820
imp 3102 23821
all 23822
imp 1323 330
all 23824
ind 3102
spec 1324 1 4599
mp 1323 23827 4599
subst 4079 1 51 23828 8179
spec 321 0 4599
subst 330 51 1 23829 23830
intro 23831
gen 23832
mp 23825 23826 23833
imp 19671 301
all 23835
all 23836
imp 23837 19690
imp 23838 89
imp 23839 89
imp 262 23840
imp 23841 89
imp 23842 89
all 23843
imp 23844 89
imp 23845 89
all 23846
imp 23847 89
= 5 389
imp 23849 89
imp 1237 23850
imp 23851 89
imp 23852 89
all 23853
imp 23854 89
imp 23848 23855
spec 1373 5 4599
spec 23856 1 23857
mp 1349 23858 4599
subst 1118 5 1364 4599 10506
= 317 384
imp 23861 89
all 23862
imp 23863 89
= 317 647
imp 23865 89
all 23866
imp 23867 89
= 317 654
imp 23869 89
all 23870
imp 23871 89
imp 330 23872
imp 23868 23873
spec 337 183 4599
spec 23874 1 23875
spec 321 17 4599
mp 23864 23876 23877
imp 1237 330
spec 23879 1 4599
mp 1363 23880 4599
mp 330 23878 23881
subst 330 1364 5 23860 23882
intro 23883
mp 1365 4599 4599
intro 23885
intro 23886
mp 1367 4599 23887
intro 23888
dne 23889
mp 1365 23884 23890
intro 23891
mp 1363 4599 4599
intro 23893
intro 23894
mp 1367 4599 23895
intro 23896
dne 23897
mp 1363 23892 23898
intro 23899
mp 1368 23900 4599
mp 326 4599 23901
intro 23902
gen 23903
mp 1370 23859 23904
intro 23905
dne 23906
intro 23907
gen 23908
intro 23909
gen 23910
mp 23823 23834 23911
mp 3103 23819 23912
intro 23913
= 1 18
= 13 0
mp 3081 4599 4599
intro 23917
intro 23918
mp 3083 4599 23919
intro 23920
dne 23921
mp 3075 23922 4599
subst 1118 5 0 23923 10506
= 2 0
mp 3086 4599 4599
intro 23926
intro 23927
mp 3088 4599 23928
intro 23929
dne 23930
mp 3075 23931 4599
subst 4079 1 0 23932 8179
add0 0
law 23934
subst 23925 0 1 23933 23935
subst 23916 0 5 23924 23936
refl 8
law 23938
subst 23915 8 0 23937 23939
mp 3076 4599 4599
intro 23941
intro 23942
mp 3078 4599 23943
intro 23944
dne 23945
mp 3075 23946 4599
subst 10286 0 8 23940 23947
mp 3050 4599 23948
intro 23949
imp 18094 1410
imp 21620 18097
imp 23952 89
imp 23953 89
all 23954
imp 23955 89
imp 18103 14789
imp 13281 23957
imp 23958 89
imp 23956 23959
imp 23960 89
imp 23961 89
imp 23951 23962
imp 23963 89
imp 23964 89
imp 21605 23965
imp 23966 89
imp 23967 89
all 23968
imp 23969 89
imp 18411 7439
imp 23971 89
imp 23972 89
all 23973
imp 23974 89
imp 23975 18182
imp 23976 89
imp 23977 89
imp 21348 23978
imp 23979 89
imp 23980 89
imp 18395 23981
imp 23982 89
imp 23983 89
all 23984
imp 23985 89
imp 14846 2999
imp 23987 89
imp 23988 89
all 23989
imp 23990 89
imp 2796 14789
imp 13281 23992
imp 23993 89
imp 23991 23994
imp 23995 89
imp 23996 89
imp 3852 23997
imp 23998 89
imp 23999 89
imp 14830 24000
imp 24001 89
imp 24002 89
all 24003
imp 24004 89
= 127 25
imp 24005 24006
imp 23986 24007
imp 23970 24008
= 4094 0
imp 24010 2795
= 64 3587
imp 24012 89
imp 13897 24013
imp 24014 89
imp 24015 89
all 24016
imp 24017 89
imp 24010 89
imp 24019 13341
imp 13336 24020
imp 24021 89
imp 24018 24022
imp 24023 89
imp 24024 89
imp 24011 24025
imp 24026 89
imp 24027 89
imp 13883 24028
imp 24029 89
imp 24030 89
all 24031
imp 24032 89
imp 5735 1023
imp 13327 7558
imp 24035 89
imp 24036 89
all 24037
imp 24038 89
imp 24039 18241
imp 24040 89
imp 24041 89
imp 24034 24042
imp 24043 89
imp 24044 89
imp 13297 24045
imp 24046 89
imp 24047 89
all 24048
imp 24049 89
imp 15278 7439
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
imp 7445 13341
imp 13336 24056
imp 24057 89
imp 24055 24058
imp 24059 89
imp 24060 89
imp 7423 24061
imp 24062 89
imp 24063 89
imp 15264 24064
imp 24065 89
imp 24066 89
all 24067
imp 24068 89
= 142 8
imp 24069 24070
imp 24050 24071
imp 24033 24072
all 24073
= 3587 0
imp 24075 1130
= 64 4086
imp 24077 89
imp 13504 24078
imp 24079 89
imp 24080 89
all 24081
imp 24082 89
imp 24075 89
imp 24084 13518
imp 13513 24085
imp 24086 89
imp 24083 24087
imp 24088 89
imp 24089 89
imp 24076 24090
imp 24091 89
imp 24092 89
imp 13474 24093
imp 24094 89
imp 24095 89
all 24096
imp 24097 89
imp 5866 1023
imp 13559 23122
imp 24100 89
imp 24101 89
all 24102
imp 24103 89
imp 24104 23130
imp 24105 89
imp 24106 89
imp 24099 24107
imp 24108 89
imp 24109 89
imp 13545 24110
imp 24111 89
imp 24112 89
all 24113
imp 24114 89
imp 15404 7558
imp 24116 89
imp 24117 89
all 24118
imp 24119 89
imp 7564 13518
imp 13513 24121
imp 24122 89
imp 24120 24123
imp 24124 89
imp 24125 89
imp 7542 24126
imp 24127 89
imp 24128 89
imp 15388 24129
imp 24130 89
imp 24131 89
all 24132
imp 24133 89
imp 24134 3050
imp 24115 24135
imp 24098 24136
all 24137
all 24138
imp 5182 1130
imp 13670 5217
imp 24141 89
imp 24142 89
all 24143
imp 24144 89
imp 5227 13680
imp 4475 24146
imp 24147 89
imp 24145 24148
imp 24149 89
imp 24150 89
imp 24140 24151
imp 24152 89
imp 24153 89
imp 13640 24154
imp 24155 89
imp 24156 89
all 24157
imp 24158 89
imp 6606 1023
imp 13721 7179
imp 24161 89
imp 24162 89
all 24163
imp 24164 89
imp 7185 13680
imp 4475 24166
imp 24167 89
imp 24165 24168
imp 24169 89
imp 24170 89
imp 24160 24171
imp 24172 89
imp 24173 89
imp 13707 24174
imp 24175 89
imp 24176 89
all 24177
imp 24178 89
imp 21865 3050
imp 24179 24180
imp 24159 24181
all 24182
all 24183
all 24184
imp 207 24185
imp 2796 24186
imp 2794 24187
imp 18660 3050
imp 21917 24189
imp 21895 24190
all 24191
all 24192
all 24193
imp 207 24194
imp 1268 24195
imp 13292 24196
all 24197
spec 3061 450 4599
spec 24198 142 24199
spec 24188 127 24200
mp 3073 24201 4599
mp 2262 24202 4599
mp 1173 24203 4599
spec 24139 17 24204
spec 24074 5 24205
spec 24009 1 24206
mp 3074 4599 4599
intro 24208
intro 24209
mp 3078 4599 24210
intro 24211
dne 24212
mp 3073 24213 4599
mp 2996 24207 24214
mp 3080 4599 4599
intro 24216
intro 24217
mp 3083 4599 24218
intro 24219
dne 24220
mp 3073 24221 4599
mp 3018 24215 24222
mp 3085 4599 4599
intro 24224
intro 24225
mp 3088 4599 24226
intro 24227
dne 24228
mp 3073 24229 4599
mp 3049 24223 24230
mp 3050 4599 24231
intro 24232
mp 3075 23950 24233
intro 24234
dne 24235
intro 24236
intro 24237
intro 24238
gen 24239
gen 24240
gen 24241
intro 24242
intro 24243
gen 24244
gen 24245
gen 24246
mp 3100 23914 24247
intro 24248
= 127 18
imp 14779 2999
imp 24251 89
imp 24252 89
all 24253
imp 24254 89
imp 24255 23994
imp 24256 89
imp 24257 89
imp 2997 24258
imp 24259 89
imp 24260 89
imp 14749 24261
imp 24262 89
imp 24263 89
all 24264
= 142 2895
imp 24075 1021
imp 15404 24078
imp 24268 89
imp 24269 89
all 24270
imp 24271 89
imp 24272 24087
imp 24273 89
imp 24274 89
imp 24267 24275
imp 24276 89
imp 24277 89
imp 15388 24278
imp 24279 89
imp 24280 89
all 24281
imp 24282 89
= 1 16479
imp 24283 24284
imp 14748 2896
imp 18094 2896
imp 2904 14765
all 24288
all 24289
imp 24290 2925
imp 24291 89
imp 24292 89
imp 262 24293
imp 24294 89
imp 24295 89
all 24296
imp 24297 89
imp 24298 89
all 24299
imp 24300 89
= 2937 4094
imp 24302 89
imp 24301 24303
imp 24304 89
imp 24305 89
all 24306
imp 24307 89
= 3331 69
imp 24309 89
all 24310
imp 24311 89
imp 24312 89
imp 18103 24313
imp 13281 24314
imp 24315 89
imp 24308 24316
imp 24317 89
imp 24318 89
imp 24287 24319
imp 24320 89
imp 24321 89
imp 24286 24322
imp 24323 89
= 16479 0
imp 13296 24325
imp 24010 24325
imp 1792 13313
all 24328
all 24329
imp 24330 1813
imp 24331 89
imp 24332 89
imp 262 24333
imp 24334 89
imp 24335 89
all 24336
imp 24337 89
imp 24338 89
all 24339
imp 24340 89
imp 24341 24013
imp 24342 89
imp 24343 89
all 24344
imp 24345 89
imp 24346 24022
imp 24347 89
imp 24348 89
imp 24327 24349
imp 24350 89
imp 24351 89
imp 24326 24352
imp 24353 89
= 4086 0
imp 24355 1021
= 64 3578
imp 24357 89
imp 15535 24358
imp 24359 89
imp 24360 89
all 24361
imp 24362 89
imp 24355 89
imp 24364 13680
imp 4475 24365
imp 24366 89
imp 24363 24367
imp 24368 89
imp 24369 89
imp 24356 24370
imp 24371 89
imp 24372 89
imp 15519 24373
imp 24374 89
imp 24375 89
all 24376
imp 24377 89
= 1 4604
imp 24378 24379
all 24380
imp 24354 24381
= 3578 0
imp 24383 1021
= 64 14697
imp 24385 89
imp 16232 24386
imp 24387 89
imp 24388 89
all 24389
imp 24390 89
imp 24383 89
imp 24392 4538
imp 4532 24393
imp 24394 89
imp 24391 24395
imp 24396 89
imp 24397 89
imp 24384 24398
imp 24399 89
imp 24400 89
imp 16218 24401
imp 24402 89
imp 24403 89
all 24404
imp 24405 89
imp 24406 1118
all 24407
imp 24280 24408
all 24409
imp 15535 1076
imp 24411 89
imp 24412 89
all 24413
imp 24414 89
imp 1086 13680
imp 4475 24416
imp 24417 89
imp 24415 24418
imp 24419 89
imp 24420 89
imp 1024 24421
imp 24422 89
imp 24423 89
imp 15519 24424
imp 24425 89
imp 4621 1021
imp 1028 4639
all 24428
all 24429
imp 24430 1063
imp 24431 89
imp 24432 89
imp 262 24433
imp 24434 89
imp 24435 89
all 24436
imp 24437 89
imp 24438 89
all 24439
imp 24440 89
imp 24441 2297
imp 24442 89
imp 24443 89
all 24444
imp 24445 89
imp 2262 4668
imp 4662 24447
imp 24448 89
imp 24446 24449
imp 24450 89
imp 24451 89
imp 2281 24452
imp 24453 89
imp 24454 89
imp 24427 24455
imp 24456 89
imp 24457 89
all 24458
imp 24459 89
imp 24460 1118
all 24461
imp 24426 24462
all 24463
all 24464
spec 2336 605 4599
spec 24465 2938 24466
spec 24410 2895 24467
spec 24382 59 24468
imp 18411 18696
imp 24470 89
imp 24471 89
all 24472
imp 24473 89
imp 24474 18709
imp 24475 89
imp 24476 89
imp 21348 24477
imp 24478 89
imp 24479 89
imp 18395 24480
imp 24481 89
imp 5735 1410
imp 13432 18746
imp 24484 89
imp 24485 89
all 24486
imp 24487 89
imp 24488 18759
imp 24489 89
imp 24490 89
imp 24483 24491
imp 24492 89
imp 24493 89
imp 13418 24494
imp 24495 89
imp 14929 7439
imp 24497 89
imp 24498 89
all 24499
imp 24500 89
imp 24501 24058
imp 24502 89
imp 24503 89
imp 21348 24504
imp 24505 89
imp 24506 89
imp 14915 24507
imp 24508 89
* 1 163
= 24510 3587
imp 24511 89
imp 24341 24512
imp 24513 89
imp 24514 89
all 24515
imp 24516 89
= 9789 163
imp 24518 89
all 24519
imp 24520 89
imp 24521 89
imp 24019 24522
imp 13336 24523
imp 24524 89
imp 24517 24525
imp 24526 89
imp 24527 89
imp 24327 24528
imp 24529 89
imp 24530 89
imp 24326 24531
imp 24532 89
imp 24509 24533
imp 24496 24534
imp 7445 24535
imp 7564 24536
imp 13469 24537
imp 5866 2795
= 2136 809
imp 24540 89
imp 15048 24541
imp 24542 89
imp 24543 89
all 24544
imp 24545 89
= 9791 17
imp 24547 89
all 24548
imp 24549 89
imp 24550 89
imp 7589 24551
imp 13513 24552
imp 24553 89
imp 24546 24554
imp 24555 89
imp 24556 89
imp 24539 24557
imp 24558 89
imp 24559 89
imp 15034 24560
imp 24561 89
imp 15197 7558
imp 24563 89
imp 24564 89
all 24565
imp 24566 89
imp 24567 24123
imp 24568 89
imp 24569 89
imp 24483 24570
imp 24571 89
imp 24572 89
imp 15183 24573
imp 24574 89
= 4604 0
imp 13473 24576
imp 24075 24576
= 184 5292
imp 24579 89
all 24580
imp 24581 89
imp 24582 13490
all 24583
all 24584
s 1626
* 24586 5
s 24587
= 751 24588
imp 24589 89
all 24590
imp 24591 89
* 1 24588
+ 24593 127
= 17 24594
imp 24595 89
all 24596
imp 24597 89
imp 24598 89
imp 24592 24599
imp 24600 89
imp 24601 89
imp 24585 24602
imp 24603 89
imp 24604 89
imp 262 24605
imp 24606 89
imp 24607 89
all 24608
imp 24609 89
imp 24610 89
all 24611
imp 24612 89
= 2937 4086
imp 24614 89
imp 24613 24615
imp 24616 89
imp 24617 89
all 24618
imp 24619 89
= 9791 69
imp 24621 89
all 24622
imp 24623 89
imp 24624 89
imp 24084 24625
imp 13513 24626
imp 24627 89
imp 24620 24628
imp 24629 89
imp 24630 89
imp 24578 24631
imp 24632 89
imp 24633 89
imp 24577 24634
imp 24635 89
imp 24575 24636
imp 24562 24637
imp 7564 24638
imp 7589 24639
imp 13635 24640
all 24641
imp 13639 5800
imp 6606 5800
imp 6855 13656
all 24645
all 24646
imp 24647 6874
imp 24648 89
imp 24649 89
imp 262 24650
imp 24651 89
imp 24652 89
all 24653
imp 24654 89
imp 24655 89
all 24656
imp 24657 89
= 2136 1418
imp 24659 89
imp 24658 24660
imp 24661 89
imp 24662 89
all 24663
imp 24664 89
= 9960 17
imp 24666 89
all 24667
imp 24668 89
imp 24669 89
imp 7185 24670
imp 4475 24671
imp 24672 89
imp 24665 24673
imp 24674 89
imp 24675 89
imp 24644 24676
imp 24677 89
imp 24678 89
imp 24643 24679
imp 24680 89
imp 13721 23122
imp 24682 89
imp 24683 89
all 24684
imp 24685 89
imp 7589 13680
imp 4475 24687
imp 24688 89
imp 24686 24689
imp 24690 89
imp 24691 89
imp 24099 24692
imp 24693 89
imp 24694 89
imp 13707 24695
imp 24696 89
= 17910 0
imp 13639 24698
imp 24355 24698
+ 1466 776
= 184 24701
imp 24702 89
all 24703
imp 24704 89
imp 24705 13656
all 24706
all 24707
+ 1418 598
s 24709
* 24710 5
s 24711
= 751 24712
imp 24713 89
all 24714
imp 24715 89
* 1 24712
+ 24717 127
= 17 24718
imp 24719 89
all 24720
imp 24721 89
imp 24722 89
imp 24716 24723
imp 24724 89
imp 24725 89
imp 24708 24726
imp 24727 89
imp 24728 89
imp 262 24729
imp 24730 89
imp 24731 89
all 24732
imp 24733 89
imp 24734 89
all 24735
imp 24736 89
= 2937 3578
imp 24738 89
imp 24737 24739
imp 24740 89
imp 24741 89
all 24742
imp 24743 89
= 9960 69
imp 24745 89
all 24746
imp 24747 89
imp 24748 89
imp 24364 24749
imp 4475 24750
imp 24751 89
imp 24744 24752
imp 24753 89
imp 24754 89
imp 24700 24755
imp 24756 89
imp 24757 89
imp 24699 24758
imp 24759 89
imp 24697 24760
imp 24681 24761
imp 7589 24762
imp 7185 24763
imp 4486 24764
all 24765
all 24766
imp 7246 1130
= 2136 1527
imp 24769 89
imp 13802 24770
imp 24771 89
imp 24772 89
all 24773
imp 24774 89
= 4533 17
imp 24776 89
all 24777
imp 24778 89
imp 24779 89
imp 7269 24780
imp 4532 24781
imp 24782 89
imp 24775 24783
imp 24784 89
imp 24785 89
imp 24768 24786
imp 24787 89
imp 24788 89
imp 13788 24789
imp 24790 89
imp 4523 7179
imp 24792 89
imp 24793 89
all 24794
imp 24795 89
imp 7185 4538
imp 4532 24797
imp 24798 89
imp 24796 24799
imp 24800 89
imp 24801 89
imp 24160 24802
imp 24803 89
imp 24804 89
imp 4492 24805
imp 24806 89
imp 4491 2896
imp 24383 2896
imp 2904 4509
all 24810
all 24811
imp 24812 2925
imp 24813 89
imp 24814 89
imp 262 24815
imp 24816 89
imp 24817 89
all 24818
imp 24819 89
imp 24820 89
all 24821
imp 24822 89
= 2937 14697
imp 24824 89
imp 24823 24825
imp 24826 89
imp 24827 89
all 24828
imp 24829 89
= 4533 69
imp 24831 89
all 24832
imp 24833 89
imp 24834 89
imp 24392 24835
imp 4532 24836
imp 24837 89
imp 24830 24838
imp 24839 89
imp 24840 89
imp 24809 24841
imp 24842 89
imp 24843 89
imp 24808 24844
imp 24845 89
imp 24807 24846
imp 24791 24847
imp 7185 24848
imp 7269 24849
imp 4616 24850
all 24851
all 24852
all 24853
imp 7379 1130
= 2136 1466
imp 24856 89
imp 14206 24857
imp 24858 89
imp 24859 89
all 24860
imp 24861 89
= 4663 17
imp 24863 89
all 24864
imp 24865 89
imp 24866 89
imp 7402 24867
imp 4662 24868
imp 24869 89
imp 24862 24870
imp 24871 89
imp 24872 89
imp 24855 24873
imp 24874 89
imp 24875 89
imp 14192 24876
imp 24877 89
imp 4653 2297
imp 24879 89
imp 24880 89
all 24881
imp 24882 89
imp 24883 24449
imp 24884 89
imp 24885 89
imp 2859 24886
imp 24887 89
imp 24888 89
imp 4622 24889
imp 24890 89
imp 4621 2896
= 4943 0
imp 24893 2896
imp 2904 4639
all 24895
all 24896
imp 24897 2925
imp 24898 89
imp 24899 89
imp 262 24900
imp 24901 89
imp 24902 89
all 24903
imp 24904 89
imp 24905 89
all 24906
imp 24907 89
= 2937 5034
imp 24909 89
imp 24908 24910
imp 24911 89
imp 24912 89
all 24913
imp 24914 89
imp 24893 89
= 4663 69
imp 24917 89
all 24918
imp 24919 89
imp 24920 89
imp 24916 24921
imp 4662 24922
imp 24923 89
imp 24915 24924
imp 24925 89
imp 24926 89
imp 24894 24927
imp 24928 89
imp 24929 89
imp 24892 24930
imp 24931 89
imp 24891 24932
imp 24878 24933
imp 2262 24934
imp 7402 24935
imp 4747 24936
all 24937
all 24938
all 24939
all 24940
imp 16769 2835
imp 24942 89
imp 24943 89
all 24944
imp 24945 89
= 4794 17
imp 24947 89
all 24948
imp 24949 89
imp 24950 89
imp 2796 24951
imp 4793 24952
imp 24953 89
imp 24946 24954
imp 24955 89
imp 24956 89
imp 2803 24957
imp 24958 89
imp 24959 89
imp 16755 24960
imp 24961 89
imp 4784 2297
imp 24963 89
imp 24964 89
all 24965
imp 24966 89
imp 2262 4799
imp 4793 24968
imp 24969 89
imp 24967 24970
imp 24971 89
imp 24972 89
imp 2859 24973
imp 24974 89
imp 24975 89
imp 4753 24976
imp 24977 89
imp 4752 2896
imp 2904 4770
all 24980
all 24981
imp 24982 2925
imp 24983 89
imp 24984 89
imp 262 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
all 24991
imp 24992 89
imp 24993 2940
imp 24994 89
imp 24995 89
all 24996
imp 24997 89
= 4794 69
imp 24999 89
all 25000
imp 25001 89
imp 25002 89
imp 2946 25003
imp 4793 25004
imp 25005 89
imp 24998 25006
imp 25007 89
imp 25008 89
imp 2900 25009
imp 25010 89
imp 25011 89
imp 24979 25012
imp 25013 89
imp 24978 25014
imp 24962 25015
imp 2262 25016
imp 2796 25017
imp 4956 25018
all 25019
all 25020
all 25021
all 25022
all 25023
spec 2973 605 4599
spec 25024 598 25025
spec 24941 450 25026
spec 24854 127 25027
spec 24767 17 25028
spec 24642 5 25029
spec 24538 1 25030
mp 13292 25031 4599
mp 7445 25032 4599
mp 2796 25033 4599
mp 24482 25034 4599
mp 24263 25035 4599
mp 24324 24469 25036
spec 24285 142 25037
mp 24033 25038 4599
mp 24266 4599 25039
intro 25040
gen 25041
mp 24265 4599 25042
intro 25043
dne 25044
mp 24250 4599 25045
intro 25046
gen 25047
mp 3017 4599 25048
intro 25049
dne 25050
intro 25051
intro 25052
intro 25053
gen 25054
gen 25055
gen 25056
intro 25057
intro 25058
intro 25059
gen 25060
gen 25061
gen 25062
mp 3062 24249 25063
intro 25064
imp 14748 24325
imp 18094 24325
imp 1792 14765
all 25068
all 25069
imp 25070 1813
imp 25071 89
imp 25072 89
imp 262 25073
imp 25074 89
imp 25075 89
all 25076
imp 25077 89
imp 25078 89
all 25079
imp 25080 89
* 1 434
= 25082 4094
imp 25083 89
imp 25081 25084
imp 25085 89
imp 25086 89
all 25087
imp 25088 89
= 3331 434
imp 25090 89
all 25091
imp 25092 89
imp 25093 89
imp 18103 25094
imp 13281 25095
imp 25096 89
imp 25089 25097
imp 25098 89
imp 25099 89
imp 25067 25100
imp 25101 89
imp 25102 89
imp 25066 25103
imp 25104 89
imp 18411 2835
imp 25106 89
imp 25107 89
all 25108
imp 25109 89
imp 2796 18706
imp 13281 25111
imp 25112 89
imp 25110 25113
imp 25114 89
imp 25115 89
imp 2803 25116
imp 25117 89
imp 25118 89
imp 18395 25119
imp 25120 89
imp 13296 24576
imp 24010 24576
imp 24582 13313
all 25124
all 25125
imp 25126 24602
imp 25127 89
imp 25128 89
imp 262 25129
imp 25130 89
imp 25131 89
all 25132
imp 25133 89
imp 25134 89
all 25135
imp 25136 89
* 1 2577
= 25138 3587
imp 25139 89
imp 25137 25140
imp 25141 89
imp 25142 89
all 25143
imp 25144 89
= 9789 2577
imp 25146 89
all 25147
imp 25148 89
imp 25149 89
imp 24019 25150
imp 13336 25151
imp 25152 89
imp 25145 25153
imp 25154 89
imp 25155 89
imp 25123 25156
imp 25157 89
imp 25158 89
imp 25122 25159
imp 25160 89
imp 12621 4078
imp 13513 25162
spec 19193 776 19194
spec 25163 51 25164
mp 13336 4599 4599
intro 25166
intro 25167
mp 13468 4599 25168
intro 25169
dne 25170
mp 13336 25165 25171
mp 13296 25172 4599
mp 19183 19184 25173
intro 25174
dne 25175
intro 25176
mp 25122 4599 25177
= 0 4094
= 317 3587
imp 25180 89
all 25181
imp 25182 89
spec 7828 4094 7829
= 317 22178
imp 25185 89
all 25186
imp 25187 89
imp 330 25188
imp 7825 25189
spec 337 605 4599
spec 25190 598 25191
= 0 605
imp 25193 89
= 2 776
imp 25195 89
all 25196
imp 25197 89
spec 19246 605 19247
spec 112 605 4599
mp 25198 25199 25200
subst 206 0 605 4599 19252
mp 5735 4599 25202
intro 25203
mp 25194 25201 25204
mp 14363 25192 25205
= 0 598
imp 25207 89
= 2 605
imp 25209 89
all 25210
imp 25211 89
spec 19246 598 19247
spec 112 598 4599
mp 25212 25213 25214
subst 206 0 598 4599 19252
mp 5800 4599 25216
intro 25217
mp 25208 25215 25218
mp 14293 25206 25219
mp 25183 25184 25220
= 1 3587
refl 4094
law 25223
subst 25222 4094 0 4599 25224
mp 25179 25221 25225
intro 25226
mp 24010 25227 4599
intro 25228
dne 25229
intro 25230
mp 25123 4599 25231
= 19301 1799
imp 25233 89
all 25234
imp 25235 89
+ 1804 2577
= 17 25237
imp 25238 89
all 25239
imp 25240 89
imp 25241 89
imp 25236 25242
imp 25243 89
imp 25244 89
imp 25070 25245
imp 25246 89
imp 25247 89
imp 262 25248
imp 25249 89
imp 25250 89
all 25251
imp 25252 89
imp 25253 89
all 25254
imp 25255 89
* 59 434
= 25257 4094
imp 25258 89
imp 25256 25259
imp 25260 89
spec 25143 59 4599
= 1948 24588
imp 25263 89
all 25264
imp 25265 89
+ 24593 1946
= 17 25267
imp 25268 89
all 25269
imp 25270 89
imp 25271 89
imp 25266 25272
imp 25273 89
imp 25274 89
imp 25126 25275
imp 25276 89
imp 25277 89
imp 262 25278
imp 25279 89
imp 25280 89
all 25281
imp 25282 89
imp 25283 89
all 25284
imp 25285 89
imp 13432 25286
imp 19370 13490
all 25288
all 25289
* 598 127
s 25291
+ 25292 1
= 25293 19377
imp 25294 89
all 25295
imp 25296 89
+ 19382 25291
= 17 25298
imp 25299 89
all 25300
imp 25301 89
imp 25302 89
imp 25297 25303
imp 25304 89
imp 25305 89
imp 25290 25306
imp 25307 89
imp 25308 89
imp 262 25309
imp 25310 89
imp 25311 89
all 25312
imp 25313 89
imp 25314 89
all 25315
imp 25316 89
imp 18965 25317
all 25318
imp 21609 1586
imp 25320 89
imp 25321 89
imp 262 25322
imp 25323 89
imp 25324 89
all 25325
imp 25326 89
imp 25327 89
all 25328
imp 25329 89
+ 1429 598
= 184 25331
imp 25332 89
all 25333
imp 25334 89
imp 25335 13656
all 25336
all 25337
+ 1527 142
s 25339
* 25340 5
s 25341
= 1948 25342
imp 25343 89
all 25344
imp 25345 89
* 1 25342
+ 25347 1946
= 17 25348
imp 25349 89
all 25350
imp 25351 89
imp 25352 89
imp 25346 25353
imp 25354 89
imp 25355 89
imp 25338 25356
imp 25357 89
imp 25358 89
imp 262 25359
imp 25360 89
imp 25361 89
all 25362
imp 25363 89
imp 25364 89
all 25365
imp 25366 89
imp 19044 25367
all 25368
all 25369
imp 13897 25370
imp 769 4509
all 25372
all 25373
imp 25374 847
imp 25375 89
imp 25376 89
imp 262 25377
imp 25378 89
imp 25379 89
all 25380
imp 25381 89
imp 25382 89
all 25383
imp 25384 89
imp 1942 4509
all 25386
all 25387
imp 25388 1966
imp 25389 89
imp 25390 89
imp 262 25391
imp 25392 89
imp 25393 89
all 25394
imp 25395 89
imp 25396 89
all 25397
imp 25398 89
imp 25385 25399
all 25400
all 25401
imp 18965 25402
all 25403
spec 1983 776 4599
spec 25404 450 25405
spec 25371 5 25406
mp 25330 25407 4599
spec 25319 142 25408
spec 25287 1 25409
mp 18411 25410 4599
mp 25256 4599 25411
* 69 2577
= 25413 1
* 19444 2136
* 2700 19444
= 25416 1
* 605 2136
* 776 19444
= 25419 3331
refl 25418
law 25421
subst 25420 2136 598 4599 25422
= 25416 19445
refl 25415
law 25425
subst 25424 19444 605 4599 25426
subst 25417 25418 4094 25423 25427
* 5 2705
* 1 25429
= 1 25416
* 1 2705
* 5 25432
* 5 18356
* 17 25434
= 25435 1
* 64 2705
spec 19450 2705 19452
* 59 2705
* 69 18356
* 1 18356
= 25440 25441
refl 25439
law 25443
subst 25442 59 64 19459 25444
= 1 25440
spec 84 2705 19469
subst 25446 25439 25433 25447 25444
subst 25436 25439 25437 25445 25448
subst 25436 25437 25430 25438 25449
* 127 2136
* 5 25451
* 142 19444
* 17 25453
= 25454 70
= 25453 1
* 5 2577
= 25457 59
refl 25082
law 25459
subst 25458 434 2705 19952 25460
* 1895 17
* 19438 1
* 5 1087
= 25463 25464
spec 85 127 19451
spec 25465 17 25466
* 339 17
* 2483 127
= 25469 1895
spec 19950 1 19951
refl 25468
law 25472
subst 25470 339 1895 25471 25473
= 1 25469
* 2483 1
* 142 59
= 25476 25477
* 2451 1
* 450 59
= 25479 25480
all 25481
spec 86 127 4599
spec 25482 1 25483
spec 25478 17 25484
subst 25475 25468 25451 25485 25473
subst 25456 25468 25462 25474 25486
subst 25456 25462 25082 25467 25487
subst 25456 25082 25432 25461 25488
refl 25452
law 25490
subst 25455 25451 25432 25489 25491
* 2700 1
* 17 1087
= 25493 25494
spec 19467 127 19468
spec 25495 2136 25496
subst 25417 25452 25433 25492 25497
subst 25417 25433 25430 25450 25498
subst 25431 25415 25430 25499 25426
* 64 434
* 19434 2577
= 25502 19448
refl 25501
law 25504
subst 25503 434 2705 19952 25505
= 25413 25138
refl 25257
law 25508
subst 25507 59 64 19459 25509
subst 25414 25501 25437 25506 25510
subst 25414 25437 25430 25438 25511
subst 25414 25430 25415 25500 25512
subst 25414 25415 4094 25428 25513
mp 25258 25412 25514
intro 25515
mp 25261 25262 25516
intro 25517
mp 25145 4599 25518
= 9789 142
imp 25520 89
all 25521
imp 25522 89
imp 25523 89
= 9791 450
imp 25525 89
all 25526
imp 25527 89
imp 25528 89
= 9791 2451
imp 25530 89
all 25531
imp 25532 89
imp 25533 89
imp 13518 25534
imp 25529 25535
imp 13635 25536
imp 13680 24749
imp 24670 25538
imp 4486 25539
all 25540
spec 2778 776 4599
spec 25541 127 25542
spec 25537 17 25543
mp 13469 25544 4599
= 3734 776
imp 25546 89
imp 13897 25547
imp 25548 89
imp 25549 89
all 25550
imp 25551 89
imp 7564 25524
imp 13336 25553
imp 25554 89
imp 25552 25555
imp 25556 89
imp 25557 89
imp 14359 25558
imp 25559 89
imp 25560 89
imp 13883 25561
imp 25562 89
imp 5866 5800
imp 13976 23122
imp 25565 89
imp 25566 89
all 25567
imp 25568 89
imp 25569 23130
imp 25570 89
imp 25571 89
imp 25564 25572
imp 25573 89
imp 25574 89
imp 13962 25575
imp 25576 89
imp 25577 23129
imp 6606 1021
imp 15535 7179
imp 25580 89
imp 25581 89
all 25582
imp 25583 89
imp 25584 24168
imp 25585 89
imp 25586 89
imp 25579 25587
imp 25588 89
imp 25589 89
imp 15519 25590
imp 25591 89
imp 25592 24167
all 25593
imp 16232 1076
imp 25595 89
imp 25596 89
all 25597
imp 25598 89
imp 1086 4538
imp 4532 25600
imp 25601 89
imp 25599 25602
imp 25603 89
imp 25604 89
imp 1024 25605
imp 25606 89
imp 25607 89
imp 16218 25608
imp 25609 89
imp 25610 25601
all 25611
all 25612
spec 2176 776 4599
spec 25613 605 25614
spec 25594 450 25615
spec 25578 127 25616
mp 25563 25617 4599
mp 13336 25618 25171
mp 7564 25619 4599
mp 25524 25545 25620
imp 13432 21350
imp 25622 89
imp 25623 89
all 25624
imp 25625 89
imp 7445 18756
imp 13336 25627
imp 25628 89
imp 25626 25629
imp 25630 89
imp 25631 89
imp 14346 25632
imp 25633 89
imp 25634 89
imp 13418 25635
imp 25636 89
imp 15048 7558
imp 25638 89
imp 25639 89
all 25640
imp 25641 89
imp 25642 24123
imp 25643 89
imp 25644 89
imp 14359 25645
imp 25646 89
imp 25647 89
imp 15034 25648
imp 25649 89
imp 25650 24122
imp 15535 23122
imp 25652 89
imp 25653 89
all 25654
imp 25655 89
imp 25656 24689
imp 25657 89
imp 25658 89
imp 14391 25659
imp 25660 89
imp 25661 89
imp 15519 25662
imp 25663 89
imp 25664 24688
all 25665
spec 25613 598 25614
spec 25666 142 25667
spec 25651 17 25668
mp 25637 25669 4599
mp 13336 25670 25171
mp 7445 25671 4599
mp 18756 25621 25672
intro 25673
intro 25674
mp 25152 25519 25675
intro 25676
mp 25155 25232 25677
intro 25678
mp 25158 25178 25679
intro 25680
intro 25681
mp 2834 4599 4599
intro 25683
intro 25684
mp 25106 4599 25685
intro 25686
dne 25687
mp 2834 25682 25688
intro 25689
mp 18411 4599 4599
intro 25691
intro 25692
mp 25106 4599 25693
intro 25694
dne 25695
mp 18411 25690 25696
intro 25697
mp 25107 25698 4599
mp 25161 4599 25699
intro 25700
gen 25701
mp 25109 4599 25702
intro 25703
dne 25704
intro 25705
mp 25112 4599 4599
intro 25707
intro 25708
mp 25114 4599 25709
intro 25710
dne 25711
mp 25112 25706 25712
intro 25713
mp 25110 4599 4599
intro 25715
intro 25716
mp 25114 4599 25717
intro 25718
dne 25719
mp 25110 25714 25720
intro 25721
mp 25115 4599 4599
intro 25723
intro 25724
mp 25117 4599 25725
intro 25726
dne 25727
mp 25115 25722 25728
intro 25729
mp 2803 4599 4599
intro 25731
intro 25732
mp 25117 4599 25733
intro 25734
dne 25735
mp 2803 25730 25736
intro 25737
mp 25118 4599 4599
intro 25739
intro 25740
mp 25120 4599 25741
intro 25742
dne 25743
mp 25118 25738 25744
intro 25745
mp 18395 4599 4599
intro 25747
intro 25748
mp 25120 4599 25749
intro 25750
dne 25751
mp 18395 25746 25752
intro 25753
mp 25121 25754 4599
intro 25755
mp 2836 4599 25685
intro 25757
dne 25758
mp 2834 25756 25759
intro 25760
mp 2833 4599 4599
intro 25762
intro 25763
mp 2836 4599 25764
intro 25765
dne 25766
mp 2833 25761 25767
intro 25768
mp 2837 25769 4599
mp 25105 4599 25770
intro 25771
gen 25772
mp 2839 4599 25773
intro 25774
dne 25775
intro 25776
mp 2848 4599 4599
intro 25778
intro 25779
mp 2850 4599 25780
intro 25781
dne 25782
mp 2848 25777 25783
intro 25784
mp 2840 4599 4599
intro 25786
intro 25787
mp 2850 4599 25788
intro 25789
dne 25790
mp 2840 25785 25791
intro 25792
mp 2851 4599 4599
intro 25794
intro 25795
mp 2853 4599 25796
intro 25797
dne 25798
mp 2851 25793 25799
intro 25800
mp 2853 4599 25733
intro 25802
dne 25803
mp 2803 25801 25804
intro 25805
mp 2854 4599 4599
intro 25807
intro 25808
mp 2856 4599 25809
intro 25810
dne 25811
mp 2854 25806 25812
intro 25813
mp 2802 4599 4599
intro 25815
intro 25816
mp 2856 4599 25817
intro 25818
dne 25819
mp 2802 25814 25820
intro 25821
mp 2857 25822 4599
intro 25823
intro 25824
intro 25825
intro 25826
intro 25827
gen 25828
gen 25829
gen 25830
gen 25831
gen 25832
gen 25833
gen 25834
mp 2974 25065 25835
intro 25836
imp 347 1177
imp 1177 347
imp 25839 89
imp 25838 25840
imp 583 2744
all 25842
imp 454 1116
imp 369 25844
all 25845
= 59 161
imp 25847 89
all 25848
imp 25849 89
imp 25850 369
imp 369 25850
imp 25852 89
imp 25851 25853
imp 25854 89
imp 25846 25855
all 25856
spec 2770 5 4599
spec 25857 1 25858
spec 2768 17 25859
mp 3247 4599 4599
intro 25861
intro 25862
mp 3249 4599 25863
intro 25864
dne 25865
spec 3246 1 25866
mp 583 25867 4599
mp 1117 25868 4599
subst 583 1 127 25869 4599
mp 2509 4599 25870
intro 25871
dne 25872
intro 25873
intro 25874
gen 25875
mp 25843 25860 25876
mp 25838 4599 4599
intro 25878
intro 25879
mp 25841 25877 25880
intro 25881
dne 25882
mp 347 25883 4599
mp 1177 4599 25884
intro 25885
intro 25886
intro 25887
intro 25888
gen 25889
gen 25890
gen 25891
mp 2779 25837 25892
intro 25893
imp 2709 369
imp 369 2709
imp 25896 89
imp 25895 25897
= 59 18356
imp 25899 89
all 25900
imp 25901 89
imp 25902 502
imp 502 25902
imp 25904 89
imp 25903 25905
imp 25906 89
imp 25846 25907
imp 25850 583
imp 583 25850
imp 25910 89
imp 25909 25911
imp 25912 89
imp 2746 25913
all 25914
spec 2758 5 4599
spec 25915 17 25916
spec 25908 1 25917
mp 2762 25918 4599
mp 25895 4599 4599
intro 25920
intro 25921
mp 25898 25919 25922
intro 25923
dne 25924
= 339 1895
spec 66 17 4599
spec 25926 5 25927
subst 1845 69 19434 25928 4599
mp 2709 25925 25929
intro 25930
mp 2763 4599 25931
= 1 434
subst 25933 69 19434 25928 21098
= 70 163
imp 25935 89
all 25936
imp 25937 89
imp 21206 25938
spec 350 1 4599
spec 349 5 25940
spec 25939 17 25941
mp 369 25942 4599
subst 1845 19434 69 25934 25943
intro 25944
mp 2764 25932 25945
intro 25946
intro 25947
gen 25948
gen 25949
gen 25950
mp 2771 25894 25951
intro 25952
= 59 163
imp 25954 89
all 25955
imp 25956 89
imp 502 2731
imp 369 25958
all 25959
imp 25960 89
imp 2727 25961
imp 25962 89
imp 25963 89
imp 97 25964
imp 25965 89
= 55 127
imp 25967 89
all 25968
imp 25969 89
imp 583 2731
imp 502 25971
all 25972
imp 25973 89
imp 25970 25974
imp 25975 89
imp 25976 89
imp 2727 25977
imp 25978 89
= 59 2577
imp 25980 89
all 25981
imp 25982 89
* 142 51
= 59 25984
imp 25985 89
all 25986
imp 25987 89
imp 25983 25988
imp 25850 25989
imp 25979 25990
= 55 142
imp 25992 89
all 25993
imp 25994 89
imp 454 2731
imp 583 25996
all 25997
imp 25998 89
imp 25995 25999
imp 26000 89
imp 26001 89
imp 25970 26002
imp 26003 89
= 59 17682
imp 26005 89
all 26006
imp 26007 89
imp 2704 26008
imp 2709 26009
imp 26004 26010
all 26011
imp 2685 583
imp 454 26013
all 26014
imp 26015 89
imp 2677 26016
imp 26017 89
imp 26018 89
imp 2681 26019
imp 26020 89
imp 2699 2709
imp 2704 26022
imp 26021 26023
all 26024
all 26025
spec 2716 1 4599
spec 2715 5 26027
spec 26026 51 26028
spec 26012 17 26029
spec 25991 1 26030
spec 2742 1 4599
spec 2741 5 26032
mp 2746 26033 4599
mp 25966 26031 26034
= 2136 70
spec 25955 17 4599
spec 25926 1 25927
subst 21178 70 2136 26038 21175
mp 26036 26037 26039
intro 26040
mp 25957 26035 26041
mp 2750 26042 4599
subst 1845 17682 17 17688 26043
intro 26044
mp 2751 4599 26045
= 70 142
imp 26047 89
all 26048
imp 26049 89
= 70 2483
imp 26051 89
all 26052
imp 26053 89
imp 26050 26054
spec 349 17 25940
spec 26055 5 26056
mp 502 26057 4599
intro 26058
mp 2752 26046 26059
intro 26060
intro 26061
gen 26062
gen 26063
gen 26064
mp 2759 25953 26065
intro 26066
spec 97 5 4599
mp 2727 4599 26068
mp 97 4599 13127
spec 2719 1 4599
spec 2718 51 26071
spec 25842 1 4599
mp 502 26073 4599
mp 369 26074 4599
mp 1116 26072 26075
intro 26076
intro 26077
gen 26078
mp 2734 26070 26079
intro 26080
mp 2737 26069 26081
intro 26082
intro 26083
gen 26084
gen 26085
mp 2743 26067 26086
intro 26087
spec 92 5 4599
subst 1177 5 1 4599 26089
intro 26090
gen 26091
gen 26092
mp 2720 26088 26093
intro 26094
= 59 18149
imp 26096 89
all 26097
imp 26098 89
= 59 986
imp 26100 89
all 26101
imp 26102 89
= 59 18152
imp 26104 89
all 26105
imp 26106 89
= 59 3829
imp 26108 89
all 26109
imp 26110 89
imp 26111 369
imp 26107 26112
all 26113
imp 26114 89
imp 26103 26115
imp 26116 89
imp 26117 89
imp 26099 26118
imp 26119 89
imp 26120 89
all 26121
* 450 776
= 59 26123
imp 26124 89
all 26125
imp 26126 89
imp 26127 2403
all 26128
imp 26129 89
imp 369 26130
imp 26131 89
imp 26132 89
imp 26107 26133
imp 26134 89
imp 26135 89
all 26136
imp 26137 89
spec 2668 19438 4599
spec 26138 19444 26139
= 70 18356
imp 26141 89
all 26142
imp 26143 89
= 339 986
imp 26145 89
all 26146
imp 26147 89
= 339 18149
imp 26149 89
all 26150
imp 26151 89
mp 26117 4599 4599
intro 26153
intro 26154
mp 26119 4599 26155
intro 26156
dne 26157
mp 26114 4599 4599
intro 26159
intro 26160
mp 26116 26158 26161
intro 26162
dne 26163
spec 26113 17 26164
= 2695 2695
spec 26150 450 4599
refl 2695
law 26168
mp 26166 26167 26169
intro 26170
mp 26152 26165 26171
= 2700 2700
spec 26146 142 4599
refl 2700
law 26175
mp 26173 26174 26176
intro 26177
mp 26148 26172 26178
* 142 450
= 339 26180
imp 26181 89
all 26182
imp 26183 89
= 70 26180
imp 26185 89
all 26186
imp 26187 89
imp 1177 1091
imp 2509 26189
imp 1845 2067
imp 2147 26191
all 26192
spec 1849 17 4599
spec 26193 5 26194
spec 26190 18356 26195
= 339 3829
imp 26197 89
all 26198
imp 26199 89
= 339 18152
imp 26201 89
all 26202
imp 26203 89
= 59 18412
imp 26205 89
all 26206
imp 26207 89
imp 26208 502
imp 26127 26209
= 70 3829
imp 26211 89
all 26212
imp 26213 89
all 26210
imp 26215 89
imp 26214 26216
= 70 18152
imp 26218 89
all 26219
imp 26220 89
imp 26217 89
imp 26222 89
imp 26221 26223
mp 26222 4599 4599
intro 26225
intro 26226
mp 26224 4599 26227
intro 26228
dne 26229
mp 26215 4599 4599
intro 26231
intro 26232
mp 26217 26230 26233
intro 26234
dne 26235
spec 26210 17 26236
mp 26204 26237 4599
mp 26200 26238 4599
mp 343 26196 26239
= 59 20853
imp 26241 89
all 26242
imp 26243 89
* 450 17
* 26245 1
= 26246 2451
imp 26247 89
all 26248
imp 26249 89
imp 1845 26250
* 598 17
* 26252 1
* 598 5
= 26253 26254
imp 26255 89
all 26256
imp 26257 89
imp 1845 26258
all 26259
spec 2672 127 4599
spec 26260 1 26261
spec 26251 142 26262
imp 3066 2685
imp 2787 26264
= 2063 598
imp 26266 89
all 26267
imp 26268 89
all 26265
imp 26270 89
imp 26269 26271
= 2063 605
imp 26273 89
all 26274
imp 26275 89
imp 26272 89
imp 26277 89
imp 26276 26278
mp 26277 4599 4599
intro 26280
intro 26281
mp 26279 4599 26282
intro 26283
dne 26284
mp 26270 4599 4599
intro 26286
intro 26287
mp 26272 26285 26288
intro 26289
dne 26290
spec 26265 1 26291
= 25476 18152
imp 26293 89
all 26294
imp 26295 89
imp 26250 1845
imp 2262 26297
imp 26258 1845
imp 2796 26299
all 26300
spec 2025 127 4599
spec 26301 1 26302
spec 26298 598 26303
mp 1173 26304 4599
= 1 2483
refl 339
law 26307
subst 26306 339 5 4599 26308
mp 26221 4599 4599
intro 26310
intro 26311
mp 26224 4599 26312
intro 26313
dne 26314
subst 26127 5 339 26309 26315
mp 26296 26305 26316
mp 3066 26292 26317
= 25476 3829
imp 26319 89
all 26320
imp 26321 89
spec 26298 450 26303
mp 1173 26323 4599
mp 26214 4599 4599
intro 26325
intro 26326
mp 26217 26230 26327
intro 26328
dne 26329
subst 26208 5 339 26309 26330
mp 26322 26324 26331
mp 2685 26318 26332
mp 454 26263 26333
subst 26244 339 5 4599 26334
mp 26188 26240 26335
mp 26184 4599 26336
intro 26337
gen 26338
mp 1176 26179 26339
intro 26340
dne 26341
mp 26144 4599 26342
intro 26343
gen 26344
mp 26122 26140 26345
intro 26346
dne 26347
mp 2709 4599 26348
intro 26349
= 1 2705
= 1895 0
spec 49 17 4599
subst 26352 0 5 13151 26353
refl 19434
law 26355
subst 26351 19434 0 26354 26356
spec 102 1 4599
subst 1845 0 19434 26357 26358
mp 2709 4599 26359
intro 26360
mp 1268 26350 26361
intro 26362
dne 26363
intro 26364
intro 26365
intro 26366
gen 26367
gen 26368
gen 26369
gen 26370
gen 26371
mp 2717 26095 26372
intro 26373
* 2577 1
= 26375 161
imp 26376 89
all 26377
imp 26378 89
spec 26377 1 4599
* 2577 5
= 26381 1
* 127 70
* 142 163
= 26384 1087
refl 26383
law 26386
subst 26385 70 5 4599 26387
= 1 26384
= 26384 1
subst 26385 70 2136 26038 26387
subst 26390 25451 25432 25489 26391
subst 26389 26383 25432 26392 26387
* 2705 1
* 18356 5
= 26395 1
* 17 1895
* 127 19438
= 26398 1
* 2136 127
* 19444 1
* 5 339
= 26401 26402
spec 85 17 19451
spec 26403 127 26404
* 70 127
* 163 142
= 26407 3734
refl 26406
law 26409
subst 26408 70 2136 26038 26410
= 1 26407
all 25478
spec 86 17 4599
spec 26413 1 26414
spec 19466 127 26415
subst 26412 26406 26397 26416 26410
subst 26399 26406 26400 26411 26417
subst 26399 26400 25432 26405 26418
* 17 339
* 127 2483
= 26421 339
refl 26420
law 26423
subst 26422 339 1895 25471 26424
* 18356 1
* 127 1087
= 26426 26427
spec 26413 127 26414
spec 26428 1 26429
subst 26396 26420 26397 26425 26430
subst 26396 26397 25432 26419 26431
= 26381 64
refl 2017
law 26434
subst 26433 434 2705 19952 26435
subst 26382 26394 25432 26432 26436
subst 26382 25432 26383 26393 26437
subst 26382 26383 163 26388 26438
mp 2018 26380 26439
intro 26440
mp 26379 4599 26441
intro 26442
gen 26443
mp 1844 4599 26444
intro 26445
dne 26446
intro 26447
gen 26448
gen 26449
gen 26450
mp 2673 26374 26451
intro 26452
= 25 17
imp 26454 89
all 26455
imp 26456 89
imp 20293 89
all 26458
imp 26459 89
imp 454 2403
all 26461
imp 26462 89
imp 369 26463
imp 26464 89
imp 26465 89
imp 583 26466
imp 26467 89
imp 26468 89
all 26469
imp 26470 89
imp 26460 26471
= 25 142
imp 26473 89
all 26474
imp 26475 89
imp 26476 2663
all 26477
spec 2666 5 4599
spec 26478 5 26479
spec 26472 1 26480
spec 107 5 4599
mp 26457 26481 26482
gen 26483
gen 26484
mp 2669 26453 26485
intro 26486
= 25 384
imp 26488 89
all 26489
imp 26490 89
imp 26491 2663
all 26492
all 26493
imp 2666 26494
all 26495
= 25 0
imp 26497 89
all 26498
imp 26499 89
imp 26500 2663
all 26501
all 26502
ind 2666
imp 502 2343
all 26505
imp 26506 89
imp 92 26507
imp 26508 89
imp 26509 89
imp 369 26510
imp 26511 89
spec 2661 1 4599
= 70 17
imp 26514 89
all 26515
imp 26516 89
imp 502 502
imp 369 26518
all 26519
imp 26520 89
imp 26517 26521
imp 26522 89
imp 26523 89
imp 1845 26524
imp 26525 89
spec 2341 5 4599
mp 26500 26527 4599
subst 1118 5 0 26528 10506
spec 2351 1 4599
subst 26526 0 5 26529 26530
mp 26512 26513 26531
intro 26532
intro 26533
gen 26534
gen 26535
mp 26503 26504 26536
imp 1023 4079
= 2368 17
imp 26539 89
all 26540
imp 26541 89
imp 26542 89
imp 509 26543
imp 26544 89
imp 579 26545
imp 26546 89
imp 26538 26547
imp 26548 89
imp 26549 89
all 26550
spec 2401 1 4599
spec 2400 5 26552
imp 2654 89
all 26554
imp 26555 89
imp 2535 89
all 26557
= 25 450
imp 26559 89
all 26560
imp 26561 89
imp 26562 2663
= 25 598
imp 26564 89
all 26565
imp 26566 89
imp 26567 2663
all 26568
spec 26569 1 4599
spec 26563 17 26570
= 7 647
imp 26572 89
all 26573
imp 26574 89
spec 353 1 4599
spec 352 127 26576
= 128 647
imp 26578 89
all 26579
imp 26580 89
spec 21054 384 21063
mp 26546 4599 4599
intro 26583
intro 26584
mp 26548 4599 26585
intro 26586
dne 26587
imp 8525 89
= 2 127
imp 26590 89
all 26591
imp 26592 89
spec 19246 17 19247
spec 112 17 4599
mp 26593 26594 26595
subst 206 0 17 4599 19252
mp 1023 4599 26597
intro 26598
mp 26589 26596 26599
mp 579 26588 26600
mp 509 4599 4599
intro 26602
intro 26603
mp 26544 26601 26604
intro 26605
dne 26606
mp 509 26582 26607
mp 26581 26608 4599
mp 26575 26577 26609
mp 449 26571 26610
imp 2685 2519
all 26612
imp 26613 89
imp 583 26614
imp 26615 89
imp 26616 89
imp 454 26617
imp 26618 89
imp 26619 89
all 26620
imp 26621 89
spec 26620 1 4599
= 17 127
imp 1410 26624
+ 2063 127
= 26626 142
imp 26627 89
all 26628
imp 26629 89
imp 26630 89
imp 2576 26631
imp 26632 89
imp 16309 26633
imp 26634 89
imp 26625 26635
imp 26636 89
imp 2685 369
imp 583 26638
all 26639
imp 26640 89
imp 454 26641
imp 26642 89
imp 26643 89
imp 502 26644
imp 26645 89
imp 26646 26619
imp 26637 26647
= 5 142
imp 2795 26649
+ 2263 17
= 26651 450
imp 26652 89
all 26653
imp 26654 89
imp 26655 89
imp 769 26656
imp 26657 89
imp 13209 26658
imp 26659 89
imp 26650 26660
imp 26661 89
imp 3066 369
imp 502 26663
all 26664
imp 26665 89
imp 2685 26666
imp 26667 89
imp 26668 89
imp 369 26669
imp 26670 89
imp 3066 26638
all 26672
imp 26673 89
imp 454 26674
imp 26675 89
imp 26676 89
imp 2685 26677
imp 26678 89
imp 26671 26679
imp 26662 26680
all 26681
imp 5800 2629
= 14283 127
imp 26684 89
all 26685
imp 26686 89
imp 26687 89
imp 1028 26688
imp 26689 89
imp 14293 26690
imp 26691 89
imp 26683 26692
imp 26693 89
imp 2787 369
imp 502 26695
all 26696
imp 26697 89
imp 3066 26698
imp 26699 89
imp 26700 89
imp 369 26701
imp 26702 89
imp 2787 2412
all 26704
imp 26705 89
imp 502 26706
imp 26707 89
imp 26708 89
imp 3066 26709
imp 26710 89
imp 26703 26711
imp 26694 26712
all 26713
all 26714
spec 2659 127 4599
spec 26715 17 26716
spec 26682 5 26717
spec 26648 1 26718
mp 2646 26719 4599
mp 2535 26720 4599
mp 2654 26623 26721
intro 26722
mp 26622 4599 26723
intro 26724
gen 26725
mp 26558 26611 26726
intro 26727
dne 26728
mp 26556 4599 26729
intro 26730
gen 26731
mp 26551 26553 26732
intro 26733
dne 26734
mp 2663 4599 26735
intro 26736
subst 26526 0 5 13151 26530
mp 26512 26513 26738
intro 26739
mp 2663 4599 26740
intro 26741
mp 1268 26737 26742
intro 26743
dne 26744
intro 26745
gen 26746
gen 26747
intro 26748
gen 26749
mp 26496 26537 26750
mp 2667 26487 26751
intro 26752
imp 454 26638
all 26754
imp 26755 89
imp 454 26756
imp 26757 89
imp 26758 89
imp 583 26759
imp 26760 89
imp 26761 26619
imp 2685 2403
all 26763
imp 26764 89
imp 369 26765
imp 26766 89
imp 26767 89
imp 454 26768
imp 26769 89
imp 502 26638
all 26771
imp 26772 89
imp 454 26773
imp 26774 89
imp 26775 89
imp 369 26776
imp 26777 89
imp 26770 26778
all 26779
spec 2423 17 4599
spec 26780 127 26781
spec 26762 1 26782
+ 142 2063
= 2461 26784
imp 26785 89
all 26786
imp 26787 89
imp 26788 89
all 26789
imp 26790 89
+ 142 26254
+ 450 2263
= 26792 26793
imp 26794 89
all 26795
imp 26796 89
imp 26797 89
all 26798
imp 26799 89
imp 26646 26761
imp 26800 26801
* 605 5
+ 450 26803
+ 127 2841
= 26804 26805
imp 26806 89
all 26807
imp 26808 89
imp 26809 89
all 26810
imp 26811 89
imp 454 26663
all 26813
imp 26814 89
imp 2685 26815
imp 26816 89
imp 26817 89
imp 583 26818
imp 26819 89
imp 26820 26671
imp 26812 26821
all 26822
+ 142 4602
+ 127 3331
= 26824 26825
imp 26826 89
all 26827
imp 26828 89
imp 26829 89
all 26830
imp 26831 89
imp 583 26695
all 26833
imp 26834 89
imp 3066 26835
imp 26836 89
imp 26837 89
imp 502 26838
imp 26839 89
imp 26840 26703
imp 26832 26841
all 26842
all 26843
spec 2540 127 4599
spec 26844 5 26845
spec 26823 17 26846
spec 26802 1 26847
imp 1410 1238
+ 2063 5
= 26850 142
imp 26851 89
all 26852
imp 26853 89
imp 26854 89
imp 2586 26855
imp 26856 89
imp 16309 26857
imp 26858 89
imp 26849 26859
imp 26860 89
+ 17 26254
= 26862 26793
imp 26863 89
all 26864
imp 26865 89
imp 26866 89
all 26867
imp 26868 89
imp 26861 26869
imp 1021 3244
= 2386 450
imp 26872 89
all 26873
imp 26874 89
imp 26875 89
imp 465 26876
imp 26877 89
imp 326 26878
imp 26879 89
imp 26871 26880
imp 26881 89
+ 598 339
= 2439 26883
imp 26884 89
all 26885
imp 26886 89
imp 26887 89
all 26888
imp 26889 89
imp 26882 26890
all 26891
spec 2627 17 4599
spec 26892 127 26893
spec 26870 5 26894
mp 2646 26895 4599
mp 26791 26848 26896
mp 2535 26897 4599
mp 2527 26783 26898
intro 26899
intro 26900
gen 26901
gen 26902
gen 26903
gen 26904
mp 2660 26753 26905
intro 26906
= 4179 142
imp 26908 89
imp 2545 26909
imp 26910 89
imp 26911 89
all 26912
imp 26913 89
imp 579 26914
imp 26915 89
imp 4178 26916
imp 26917 89
imp 26918 89
all 26919
= 2353 450
imp 26921 89
imp 509 26922
imp 26923 89
imp 26924 89
all 26925
imp 26926 89
imp 326 26927
imp 26928 89
imp 2563 26929
imp 26930 89
imp 26931 89
all 26932
imp 26933 89
spec 2571 17 4599
spec 26934 5 26935
+ 450 1087
= 2484 26937
imp 26938 89
all 26939
imp 26940 89
imp 26941 89
all 26942
imp 26943 89
spec 26942 1 4599
+ 5 70
+ 127 14683
= 26946 26947
spec 2619 0 4599
= 2439 1
+ 163 17
= 26951 1
* 127 0
+ 142 26953
= 1 26954
= 26954 1
add0 127
law 26957
= 26954 143
refl 26947
law 26960
subst 26959 14683 0 14685 26961
subst 26956 17790 127 26958 26962
subst 26955 26947 127 26963 26961
= 5 127
imp 1023 26965
+ 339 17
= 26967 142
imp 26968 89
all 26969
imp 26970 89
imp 26971 89
imp 826 26972
imp 26973 89
imp 579 26974
imp 26975 89
imp 26966 26976
imp 26977 89
= 162 450
imp 26979 89
imp 2586 26980
imp 26981 89
imp 26982 89
all 26983
imp 26984 89
imp 445 26985
imp 26986 89
imp 1131 26987
imp 26988 89
imp 1130 3244
+ 1087 5
= 26991 450
imp 26992 89
all 26993
imp 26994 89
imp 26995 89
imp 2545 26996
imp 26997 89
imp 445 26998
imp 26999 89
imp 26990 27000
imp 27001 89
imp 27002 26908
imp 26989 27003
+ 26245 1
= 27005 598
imp 27006 89
imp 10152 27007
imp 27008 89
imp 27009 89
all 27010
imp 27011 89
imp 16309 27012
imp 27013 89
imp 2281 27014
imp 27015 89
imp 1410 3372
= 26850 598
imp 27018 89
all 27019
imp 27020 89
imp 27021 89
imp 2586 27022
imp 27023 89
imp 16309 27024
imp 27025 89
imp 27017 27026
imp 27027 89
imp 27028 2588
imp 27016 27029
all 27030
= 2546 605
imp 27032 89
imp 2545 27033
imp 27034 89
imp 27035 89
all 27036
imp 27037 89
imp 579 27038
imp 27039 89
imp 1024 27040
imp 27041 89
imp 1023 3067
= 2368 605
imp 27044 89
all 27045
imp 27046 89
imp 27047 89
imp 509 27048
imp 27049 89
imp 579 27050
imp 27051 89
imp 27043 27052
imp 27053 89
= 2353 598
imp 27054 27055
imp 27042 27056
all 27057
all 27058
spec 2615 127 4599
spec 27059 17 27060
spec 27031 1 27061
spec 27004 5 27062
mp 26918 27063 4599
mp 26978 27064 4599
subst 26952 127 26947 26964 27065
+ 2136 5
= 1 26951
= 26951 42
refl 2386
law 27070
subst 27069 70 2136 26038 27071
subst 27068 2386 27067 27072 27071
+ 5 2136
spec 15733 2136 15734
= 2439 25
refl 26946
law 27077
subst 27076 70 2136 26038 27078
subst 26950 27074 27067 27075 27079
subst 26950 27067 2386 27073 27080
subst 26950 2386 26947 27066 27081
mp 26948 26949 27082
intro 27083
mp 2621 26945 27084
intro 27085
mp 26944 4599 27086
intro 27087
gen 27088
mp 26920 26936 27089
intro 27090
dne 27091
intro 27092
gen 27093
gen 27094
gen 27095
mp 2628 26907 27096
intro 27097
+ 2577 1
= 27099 450
imp 27100 89
imp 2586 27101
imp 27102 89
imp 27103 89
all 27104
imp 27105 89
imp 445 27106
imp 27107 89
imp 2121 27108
imp 27109 89
imp 27002 2550
imp 27110 27111
imp 445 27112
imp 27028 2591
imp 27016 27114
imp 16309 27115
all 27116
imp 27055 89
imp 509 27118
imp 27119 89
imp 27054 27120
imp 27042 27121
imp 579 27122
all 27123
all 27124
spec 2609 127 4599
spec 27125 17 27126
spec 27117 5 27127
spec 27113 1 27128
mp 579 27129 26600
mp 2557 27130 4599
mp 2379 27131 4599
mp 2354 4599 4599
intro 27133
intro 27134
mp 2356 27132 27135
intro 27136
dne 27137
mp 2354 4599 27138
intro 27139
= 531 1
mp 2367 4599 4599
intro 27142
intro 27143
mp 2378 4599 27144
intro 27145
dne 27146
mp 1023 27147 4599
spec 3 1 4599
= 531 13
= 434 1
spec 49 5 4599
= 434 2136
subst 27153 17 0 4599 21098
subst 27151 13189 0 27152 27154
refl 2353
law 27156
subst 27150 69 0 27155 27157
subst 27141 2 1 27149 27158
subst 27141 1 127 27148 27159
mp 2354 4599 27160
intro 27161
mp 1086 27140 27162
intro 27163
dne 27164
intro 27165
intro 27166
gen 27167
gen 27168
gen 27169
gen 27170
mp 2616 27098 27171
intro 27172
mp 2554 4599 4599
intro 27174
intro 27175
mp 2556 4599 27176
intro 27177
dne 27178
mp 579 27179 4599
= 531 142
imp 27181 89
imp 2634 27182
imp 27183 89
= 2635 450
imp 27185 89
all 27186
imp 27187 89
imp 27188 89
imp 2634 27189
imp 27190 89
imp 2576 27186
imp 27192 89
= 16412 598
imp 27194 89
imp 10152 27195
imp 27196 89
imp 2629 89
imp 10286 27198
= 21078 450
imp 27200 89
imp 597 27201
imp 27202 89
= 751 598
imp 27204 89
all 27205
imp 27206 89
+ 2898 17
= 27208 598
imp 27209 89
imp 27207 27210
imp 27211 89
+ 2451 1
= 27213 598
imp 27214 89
imp 10152 27215
imp 27216 89
imp 21343 2593
imp 27218 89
imp 27217 27219
imp 27212 27220
= 648 605
imp 27222 89
all 27223
imp 27224 89
+ 2938 127
= 27226 605
imp 27227 89
imp 27225 27228
imp 27229 89
= 7 605
imp 27231 89
all 27232
imp 27233 89
+ 26254 1
= 27235 605
imp 27236 89
imp 27234 27237
imp 27238 89
imp 10286 89
imp 23084 27240
imp 27241 89
imp 27239 27242
imp 27230 27243
all 27244
= 17593 776
imp 27246 89
imp 4335 27247
imp 27248 89
+ 26803 1
= 27250 776
imp 27251 89
imp 14063 27252
imp 27253 89
imp 23102 2593
imp 27255 89
imp 27254 27256
imp 27249 27257
all 27258
all 27259
= 751 809
imp 27261 89
all 27262
imp 27263 89
+ 3325 17
= 27265 809
imp 27266 89
imp 27264 27267
imp 27268 89
= 14421 809
imp 27270 89
imp 14154 27271
imp 27272 89
imp 27273 2595
imp 27269 27274
all 27275
all 27276
all 27277
= 2578 1418
imp 27279 89
imp 2576 27280
imp 27281 89
= 2587 1418
imp 27283 89
imp 2586 27284
imp 27285 89
imp 27286 2595
imp 27282 27287
all 27288
all 27289
all 27290
all 27291
spec 2602 450 4599
spec 27292 142 27293
spec 27278 127 27294
spec 27260 5 27295
spec 27245 1 27296
spec 27221 17 27297
mp 27203 27298 4599
mp 27193 27299 4599
mp 2629 4599 4599
intro 27301
intro 27302
mp 27199 27300 27303
intro 27304
dne 27305
subst 27197 5 17 27306 4599
intro 27307
mp 2576 4599 4599
mp 27185 27309 4599
intro 27310
mp 27193 27308 27311
mp 2582 4599 27312
intro 27313
gen 27314
mp 27187 4599 27315
intro 27316
dne 27317
intro 27318
mp 27188 4599 4599
intro 27320
intro 27321
mp 27190 4599 27322
intro 27323
dne 27324
mp 27188 27319 27325
intro 27326
mp 2634 4599 4599
intro 27328
intro 27329
mp 27190 4599 27330
intro 27331
dne 27332
mp 2634 27327 27333
intro 27334
imp 1130 26649
imp 445 27191
imp 27337 89
imp 27336 27338
mp 27337 4599 4599
intro 27340
intro 27341
mp 27339 4599 27342
intro 27343
dne 27344
mp 445 27345 4599
mp 27191 27335 27346
intro 27347
mp 2547 4599 4599
intro 27349
intro 27350
mp 2549 4599 27351
intro 27352
dne 27353
mp 2547 27348 27354
intro 27355
mp 2545 4599 4599
intro 27357
intro 27358
mp 2549 4599 27359
intro 27360
dne 27361
mp 2545 27356 27362
intro 27363
mp 2550 27364 4599
mp 27184 4599 27365
intro 27366
gen 27367
mp 2552 27180 27368
intro 27369
dne 27370
intro 27371
intro 27372
intro 27373
gen 27374
gen 27375
gen 27376
gen 27377
mp 2610 27173 27378
intro 27379
imp 16849 330
imp 23868 27381
spec 14314 183 14315
spec 27382 142 27383
imp 112 321
spec 190 0 4599
spec 27385 17 27386
mp 26593 27387 26595
mp 23864 27384 27388
intro 27309
intro 27390
mp 2581 4599 27391
intro 27392
dne 27393
mp 2576 27389 27394
mp 16309 16310 27395
= 142 17
imp 2319 89
imp 27397 27398
imp 27399 89
= 648 6
imp 27401 89
all 27402
imp 27403 89
* 208 142
+ 27405 127
= 27406 598
imp 27407 89
imp 27404 27408
imp 27409 89
* 208 17
+ 27411 5
= 27412 598
imp 27413 89
imp 188 27414
imp 27415 89
= 128 450
imp 27417 89
all 27418
imp 27419 89
= 1620 127
imp 27421 89
all 27422
imp 27423 89
= 1412 5
imp 27425 89
all 27426
imp 27427 89
imp 9680 7117
imp 27428 27429
spec 229 142 4599
spec 27430 17 27431
= 751 183
imp 27433 89
all 27434
imp 27435 89
* 6 127
+ 27437 17
= 27438 605
+ 58 142
= 27440 605
imp 27441 449
imp 27439 27442
imp 27436 27443
= 648 384
imp 27445 89
all 27446
imp 27447 89
+ 282 127
= 27449 776
+ 1364 450
= 27451 776
imp 27452 219
imp 27450 27453
imp 27448 27454
all 27455
= 1428 647
imp 27457 89
all 27458
imp 27459 89
* 384 5
+ 27461 142
= 27462 809
= 673 809
imp 27464 219
imp 27463 27465
imp 27460 27466
all 27467
all 27468
= 655 1418
= 658 1418
imp 27471 219
imp 27470 27472
imp 653 27473
all 27474
all 27475
all 27476
= 655 1527
= 658 1527
imp 27479 219
imp 27478 27480
imp 653 27481
all 27482
all 27483
all 27484
all 27485
spec 667 598 4599
spec 27486 1 27487
spec 27477 5 27488
spec 27469 127 27489
spec 27456 17 27490
spec 27444 142 27491
mp 188 27492 4599
mp 27413 27493 4599
mp 27407 27494 4599
mp 27424 27432 27495
= 1428 183
imp 27497 89
all 27498
imp 27499 89
* 6 450
+ 27501 142
= 27502 605
+ 58 17
= 27504 605
imp 27505 9680
imp 27503 27506
imp 27500 27507
= 4319 384
imp 27509 89
all 27510
imp 27511 89
+ 282 450
= 27513 776
+ 1364 127
= 27515 776
imp 27516 219
imp 27514 27517
imp 27512 27518
all 27519
= 1405 647
imp 27521 89
all 27522
imp 27523 89
+ 27461 598
= 27525 809
imp 27526 27465
imp 27524 27527
all 27528
all 27529
spec 27477 127 27488
spec 27530 5 27531
spec 27520 142 27532
spec 27508 17 27533
mp 27404 27534 4599
mp 27407 27535 4599
mp 27413 27536 4599
mp 27420 27496 27537
mp 27397 4599 27538
+ 27405 5
= 27406 27540
= 17096 42
imp 27542 27397
= 7118 13
imp 27544 23084
all 27545
spec 46 127 4599
spec 27546 5 27547
spec 27543 27405 27548
= 27502 1
= 605 1
= 27438 27504
subst 3372 142 17 27538 8580
refl 27412
law 27554
subst 27552 17 142 27553 27555
= 1 27438
subst 27557 27412 598 4599 27555
subst 27551 27412 27540 27556 27558
subst 27550 598 27540 27559 4599
mp 27541 27549 27560
mp 2319 27539 27561
intro 27562
intro 27563
mp 27413 4599 4599
intro 27565
intro 27566
mp 27415 4599 27567
intro 27568
dne 27569
mp 27413 27564 27570
intro 27571
mp 188 4599 4599
intro 27573
intro 27574
mp 27415 4599 27575
intro 27576
dne 27577
mp 188 27572 27578
intro 27579
= 22324 605
imp 27581 89
imp 21058 27582
imp 27583 89
subst 27584 450 208 4599 4599
mp 27416 27580 27585
intro 27586
mp 27407 4599 4599
intro 27588
intro 27589
mp 27409 4599 27590
intro 27591
dne 27592
mp 27407 27587 27593
intro 27594
mp 27404 4599 4599
intro 27596
intro 27597
mp 27409 4599 27598
intro 27599
dne 27600
mp 27404 27595 27601
intro 27602
= 1428 5
imp 27604 89
all 27605
imp 27606 89
+ 19724 142
= 27608 605
imp 27609 89
imp 27607 27610
imp 27611 89
subst 27612 450 208 4599 4599
mp 27410 27603 27613
mp 27400 4599 27614
intro 27615
gen 27616
mp 16305 27396 27617
intro 27618
dne 27619
intro 27620
intro 27621
gen 27622
gen 27623
gen 27624
gen 27625
gen 27626
gen 27627
mp 2603 27380 27628
intro 27629
= 2353 142
imp 27631 89
imp 509 27632
imp 27633 89
imp 27634 89
all 27635
imp 27636 89
imp 27637 89
all 27638
imp 27639 89
imp 330 27640
spec 2365 5 4599
spec 27641 1 27642
mp 330 27643 21163
imp 26920 89
imp 1130 206
imp 2591 89
all 27647
imp 27648 89
imp 445 27649
imp 27650 89
imp 27646 27651
imp 27652 89
imp 27653 89
all 27654
imp 27655 89
spec 27654 5 4599
imp 2550 27110
imp 2591 27016
all 27659
imp 27120 27042
all 27661
all 27662
spec 2561 127 4599
spec 27663 17 27664
spec 27660 5 27665
spec 27658 1 27666
mp 2357 27667 4599
mp 2557 27657 27668
intro 27669
mp 27656 4599 27670
intro 27671
gen 27672
mp 2359 4599 27673
intro 27674
dne 27675
mp 27645 4599 27676
intro 27677
gen 27678
mp 2362 27644 27679
intro 27680
dne 27681
mp 2570 4599 27682
intro 27683
imp 206 2185
* 5 0
+ 27686 1
= 27687 17
imp 27688 89
imp 465 27689
imp 27690 89
imp 27691 89
all 27692
imp 27693 89
imp 330 27694
imp 27695 89
imp 27685 27696
imp 27697 89
spec 2568 0 4599
mp 27685 4599 21422
dne 21107
intro 27701
mp 27695 27700 27702
intro 27703
mp 27698 27699 27704
intro 27705
mp 2570 4599 27706
intro 27707
mp 207 27684 27708
intro 27709
dne 27710
gen 27711
gen 27712
mp 2572 27630 27713
intro 27714
= 317 183
imp 27716 89
all 27717
imp 27718 89
imp 201 330
imp 27719 27720
spec 14314 208 14315
spec 27721 17 27722
spec 27385 1 27386
mp 112 27724 21158
mp 321 27723 27725
mp 2356 4599 26604
intro 27727
dne 27728
mp 509 27726 27729
mp 579 8526 27730
mp 8525 27731 8568
intro 27732
dne 27733
intro 27734
mp 1024 4599 27735
spec 2551 1 4599
mp 2357 27737 4599
intro 27738
intro 27739
mp 2554 27736 27740
intro 27741
intro 27742
gen 27743
gen 27744
gen 27745
gen 27746
mp 2562 27715 27747
intro 27748
+ 127 69
+ 0 70
= 27750 27751
imp 27752 89
all 27753
imp 27754 89
imp 27755 89
all 27756
imp 27757 89
spec 2449 1 4599
spec 2448 5 27759
+ 142 69
= 27761 27751
imp 27762 89
all 27763
imp 27764 89
imp 27765 89
all 27766
imp 27767 89
+ 142 70
= 27750 27769
imp 27770 89
all 27771
imp 27772 89
imp 27773 89
all 27774
imp 27775 89
+ 142 163
+ 450 339
= 27777 27778
imp 27779 89
all 27780
imp 27781 89
imp 27782 89
all 27783
imp 27784 89
+ 450 163
+ 17 339
= 27786 27787
imp 27788 89
all 27789
imp 27790 89
imp 27791 89
all 27792
imp 27793 89
= 27777 27787
imp 27795 89
all 27796
imp 27797 89
imp 27798 89
all 27799
imp 27800 89
imp 27794 27801
imp 27785 27802
+ 450 2483
= 27804 2494
imp 27805 89
all 27806
imp 27807 89
imp 27808 89
all 27809
imp 27810 89
= 27804 2485
imp 27812 89
all 27813
imp 27814 89
imp 27815 89
all 27816
imp 27817 89
imp 2492 27818
imp 27811 27819
all 27820
spec 2481 1 4599
spec 2480 5 27822
spec 27821 17 27823
spec 27803 0 27824
+ 127 70
= 27761 27826
imp 27827 89
all 27828
imp 27829 89
imp 27830 89
all 27831
imp 27832 89
= 2439 27778
imp 27834 89
all 27835
imp 27836 89
imp 27837 89
all 27838
imp 27839 89
imp 27794 27840
spec 2504 1 4599
spec 2503 17 27842
spec 27841 5 27843
= 70 450
imp 27845 89
all 27846
imp 27847 89
+ 450 26254
+ 17 2263
= 27849 27850
imp 27851 89
all 27852
imp 27853 89
imp 27854 89
all 27855
imp 27856 89
imp 27857 27794
imp 27848 27858
= 339 598
imp 27860 89
all 27861
imp 27862 89
+ 127 26803
+ 17 2841
= 27864 27865
imp 27866 89
all 27867
imp 27868 89
imp 27869 89
all 27870
imp 27871 89
imp 27872 2492
imp 27863 27873
all 27874
spec 2514 1 4599
spec 2513 127 27876
spec 27875 17 27877
spec 27859 5 27878
mp 2524 4599 4599
intro 27880
intro 27881
mp 2526 4599 27882
intro 27883
dne 27884
mp 583 4599 4599
intro 27886
intro 27887
mp 2523 27885 27888
intro 27889
dne 27890
mp 583 27879 27891
mp 2460 27892 4599
mp 27833 27844 27893
mp 27776 27825 27894
spec 2517 1 4599
spec 2516 17 27896
mp 502 4599 4599
intro 27898
intro 27899
mp 2526 4599 27900
intro 27901
dne 27902
mp 502 27897 27903
mp 27768 27895 27904
mp 27758 27760 27905
mp 369 4599 27906
mp 583 4599 27891
imp 2685 502
imp 454 27909
all 27910
imp 27911 89
imp 27848 27912
imp 27913 89
imp 27914 89
imp 26050 27915
mp 27914 4599 4599
intro 27917
intro 27918
mp 27916 4599 27919
intro 27920
dne 27921
mp 27911 4599 4599
intro 27923
intro 27924
mp 27913 27922 27925
intro 27926
dne 27927
spec 27910 1 27928
+ 450 69
= 27930 27751
imp 27931 89
all 27932
imp 27933 89
imp 27934 89
all 27935
imp 27936 89
spec 2448 127 27759
= 27930 27769
imp 27939 89
all 27940
imp 27941 89
imp 27942 89
all 27943
imp 27944 89
+ 598 163
= 27946 27778
imp 27947 89
all 27948
imp 27949 89
imp 27950 89
all 27951
imp 27952 89
= 27946 27787
imp 27954 89
all 27955
imp 27956 89
imp 27957 89
all 27958
imp 27959 89
imp 27794 27960
imp 27953 27961
+ 605 2483
= 27963 2494
imp 27964 89
all 27965
imp 27966 89
imp 27967 89
all 27968
imp 27969 89
= 27963 2485
imp 27971 89
all 27972
imp 27973 89
imp 27974 89
all 27975
imp 27976 89
imp 2492 27977
imp 27970 27978
all 27979
spec 2480 127 27822
spec 27980 17 27981
spec 27962 0 27982
+ 450 70
= 27761 27984
imp 27985 89
all 27986
imp 27987 89
imp 27988 89
all 27989
imp 27990 89
spec 27841 127 27843
= 70 598
imp 27993 89
all 27994
imp 27995 89
= 26804 27865
imp 27997 89
all 27998
imp 27999 89
imp 28000 89
all 28001
imp 28002 89
imp 28003 27794
imp 27996 28004
= 339 605
imp 28006 89
all 28007
imp 28008 89
+ 127 4602
+ 17 3331
= 28010 28011
imp 28012 89
all 28013
imp 28014 89
imp 28015 89
all 28016
imp 28017 89
imp 28018 2492
imp 28009 28019
all 28020
spec 2513 142 27876
spec 28021 17 28022
spec 28005 127 28023
mp 454 28024 4599
+ 142 2263
= 27849 28026
imp 28027 89
all 28028
imp 28029 89
imp 28030 89
all 28031
imp 28032 89
+ 598 26803
= 28034 27865
imp 28035 89
all 28036
imp 28037 89
imp 28038 89
all 28039
imp 28040 89
+ 17 26803
+ 598 2841
= 28042 28043
imp 28044 89
all 28045
imp 28046 89
imp 28047 89
all 28048
imp 28049 89
imp 28041 28050
+ 17 4602
= 28052 26825
imp 28053 89
all 28054
imp 28055 89
imp 28056 89
all 28057
imp 28058 89
imp 28018 28059
all 28060
spec 2504 142 4599
spec 28061 127 28062
spec 28051 17 28063
mp 28033 28064 4599
mp 26800 28025 28065
mp 27991 27992 28066
mp 27945 27983 28067
mp 502 27897 4599
mp 27768 28068 28069
mp 27937 27938 28070
mp 583 27929 28071
mp 454 28072 4599
intro 28073
intro 28074
gen 28075
mp 2529 27908 28076
intro 28077
mp 2532 27907 28078
intro 28079
intro 28080
intro 28081
gen 28082
gen 28083
gen 28084
gen 28085
mp 2541 27749 28086
intro 28087
+ 0 1087
= 2484 28089
imp 28090 89
all 28091
imp 28092 89
imp 28093 89
all 28094
imp 28095 89
+ 17 26953
= 28097 2440
imp 28098 89
all 28099
imp 28100 89
spec 28094 0 4599
+ 5 14683
= 28103 27751
spec 28099 1 4599
= 28097 1
+ 0 163
= 1 28107
= 28107 1
+ 0 2136
spec 3 2136 4599
= 28107 2
refl 27751
law 28113
subst 28112 70 2136 26038 28114
subst 28109 28110 2136 28111 28115
subst 28108 27751 2136 28116 28114
subst 21166 2136 27751 28117 26038
subst 2592 70 27751 28118 21179
add0 5
law 28120
= 28097 25
refl 28103
law 28123
subst 28122 14683 0 14685 28124
subst 28106 14633 5 28121 28125
subst 28106 5 27751 28119 28126
mp 28104 28105 28127
intro 28128
mp 28101 28102 28129
intro 28130
mp 28096 4599 28131
intro 28132
gen 28133
mp 1844 4599 28134
intro 28135
dne 28136
intro 28137
gen 28138
gen 28139
mp 2518 28088 28140
intro 28141
+ 127 2263
= 26792 28143
imp 28144 89
all 28145
imp 28146 89
imp 28147 89
all 28148
imp 28149 89
+ 142 2841
= 26804 28151
imp 28152 89
all 28153
imp 28154 89
imp 28155 89
all 28156
imp 28157 89
+ 598 4602
+ 450 3331
= 28159 28160
imp 28161 89
all 28162
imp 28163 89
imp 28164 89
all 28165
imp 28166 89
* 605 434
+ 450 28168
= 28169 28151
imp 28170 89
all 28171
imp 28172 89
spec 28165 69 4599
* 598 69
+ 142 28175
* 598 70
+ 127 28177
= 28176 28178
spec 28171 70 4599
= 28169 1
* 26252 5
+ 142 28182
* 605 127
* 28184 17
+ 450 28185
= 28186 1
+ 450 26252
= 28188 1
= 26792 1
+ 127 26253
* 28184 5
+ 142 28192
= 28193 1
* 1 17615
+ 28195 127
* 605 163
+ 142 28197
= 1 28198
= 28198 1
+ 127 28195
spec 17097 28195 17098
= 28198 143
= 28197 1
* 598 2136
* 605 19444
= 28206 1
* 1 26252
* 5 28184
= 28209 59
spec 20913 17 20914
refl 28208
law 28212
subst 28210 26252 17615 28211 28213
* 18718 17
* 953 1
* 5 2841
= 28216 28217
spec 85 598 19451
spec 28218 17 28219
* 2263 17
* 26803 127
= 28222 1895
spec 20913 1 20914
refl 28221
law 28225
subst 28223 2263 18718 28224 28226
= 1 28222
* 26803 1
* 605 59
= 28229 28230
* 4602 1
* 776 59
= 28232 28233
all 28234
spec 86 598 4599
spec 28235 1 28236
spec 28231 17 28237
subst 28228 28221 28205 28238 28226
subst 28207 28221 28215 28227 28239
subst 28207 28215 28208 28220 28240
subst 28207 28208 28195 28214 28241
= 28197 2841
refl 28177
law 28244
subst 28243 70 2136 26038 28245
subst 28204 28205 28195 28242 28246
refl 28178
law 28248
subst 28203 28177 28195 28247 28249
subst 28200 28201 28196 28202 28250
subst 28199 28178 28196 28251 28249
= 28193 143
= 28192 1
* 17615 1
* 17630 5
= 28256 1
* 17 18718
* 127 953
= 28259 1
* 2136 598
spec 26403 598 26404
* 70 598
* 163 605
= 28264 17607
refl 28263
law 28266
subst 28265 70 2136 26038 28267
= 1 28264
spec 19466 598 26415
subst 28269 28263 28258 28270 28267
subst 28260 28263 28261 28268 28271
subst 28260 28261 28195 28262 28272
* 17 2263
* 127 26803
= 28275 339
refl 28274
law 28277
subst 28276 2263 18718 28224 28278
* 17630 1
* 127 2841
= 28280 28281
spec 26413 598 26414
spec 28282 1 28283
subst 28257 28274 28258 28279 28284
subst 28257 28258 28195 28273 28285
= 28192 64
refl 26253
law 28288
subst 28287 26252 17615 28211 28289
subst 28254 28255 28195 28286 28290
refl 28191
law 28292
subst 28253 26253 28195 28291 28293
subst 28194 28201 28196 28202 28294
subst 28194 28196 28178 28252 28295
+ 142 64
= 26792 28297
= 1 28184
refl 26252
law 28300
subst 28299 26252 450 4599 28301
refl 2453
law 28303
subst 28298 450 26252 28302 28304
subst 28190 28191 28178 28296 28305
subst 28189 2453 28178 28306 4599
+ 450 2136
= 28186 28308
refl 28183
law 28310
subst 28309 26252 450 4599 28311
subst 28187 2452 28178 28307 28312
* 5 17615
+ 28314 142
= 1 28186
+ 142 28314
spec 17050 28314 17051
= 28186 1620
= 28185 1
* 17615 5
* 17630 17
= 28322 1
* 17 1851
* 17 605
* 127 28325
= 28326 1
* 19434 598
= 26394 26420
spec 19467 17 19468
spec 28329 598 28330
* 69 598
* 434 605
= 28333 17607
refl 28332
law 28335
subst 28334 69 19434 25928 28336
= 1 28333
= 2017 26383
spec 26413 5 26414
spec 28339 598 28340
subst 28338 28332 28324 28341 28336
subst 28327 28332 28328 28337 28342
subst 28327 28328 28314 28331 28343
* 17 26254
* 127 5287
= 28346 339
spec 20913 5 20914
refl 28345
law 28349
subst 28347 26254 1851 28348 28350
spec 28282 5 28283
subst 28323 28345 28324 28351 28352
subst 28323 28324 28314 28344 28353
= 28185 2136
refl 28182
law 28356
subst 28355 26252 17615 28211 28357
subst 28320 28321 28314 28354 28358
subst 28319 28182 28314 28359 28311
subst 28187 28317 28315 28318 28360
subst 28316 28183 28315 28361 28311
= 28169 1620
= 28168 1
* 598 19434
* 605 2705
= 28366 1
* 5 26252
* 17 28184
= 28369 70
refl 28368
law 28371
subst 28370 26252 17615 28211 28372
* 1851 17
* 28325 1
* 17 2841
= 28375 28376
spec 19467 598 19468
spec 28377 17 28378
* 26254 17
* 5287 127
= 28381 1895
refl 28380
law 28383
subst 28382 26254 1851 28348 28384
= 1 28381
* 5287 1
* 605 70
= 28387 28388
spec 28235 5 28236
spec 28389 17 28390
subst 28386 28380 28365 28391 28384
subst 28367 28380 28374 28385 28392
subst 28367 28374 28368 28379 28393
subst 28367 28368 28314 28373 28394
= 28168 2841
refl 28175
law 28397
subst 28396 69 19434 25928 28398
subst 28364 28365 28314 28395 28399
refl 28176
law 28401
subst 28363 28175 28314 28400 28402
subst 28181 28317 28315 28318 28403
subst 28181 28315 28183 28362 28404
subst 28181 28183 28178 28313 28405
mp 28179 28180 28406
intro 28407
mp 28173 28174 28408
intro 28409
mp 28167 4599 28410
intro 28411
gen 28412
mp 2456 4599 28413
intro 28414
dne 28415
mp 28158 4599 28416
intro 28417
gen 28418
mp 2459 4599 28419
intro 28420
dne 28421
mp 28150 4599 28422
intro 28423
gen 28424
mp 2508 4599 28425
intro 28426
dne 28427
intro 28428
intro 28429
gen 28430
gen 28431
gen 28432
gen 28433
mp 2515 28142 28434
intro 28435
spec 26798 1 4599
= 2485 2484
spec 26786 5 4599
+ 142 26245
= 1 28440
refl 2484
law 28442
subst 28441 2484 2485 4599 28443
mp 28438 28439 28444
intro 28445
mp 26788 28437 28446
intro 28447
mp 26800 4599 28448
intro 28449
gen 28450
mp 2488 4599 28451
intro 28452
dne 28453
mp 26791 4599 28454
intro 28455
gen 28456
mp 2491 4599 28457
intro 28458
dne 28459
intro 28460
gen 28461
gen 28462
gen 28463
mp 2505 28436 28464
intro 28465
= 27849 28143
imp 28467 89
all 28468
imp 28469 89
imp 28470 89
all 28471
imp 28472 89
= 28034 28151
imp 28474 89
all 28475
imp 28476 89
imp 28477 89
all 28478
imp 28479 89
+ 605 4602
= 28481 28160
imp 28482 89
all 28483
imp 28484 89
imp 28485 89
all 28486
imp 28487 89
+ 598 9789
= 22179 28489
imp 28490 89
all 28491
imp 28492 89
imp 28493 89
all 28494
imp 28495 89
* 776 148
+ 605 28497
= 28498 28160
imp 28499 89
all 28500
imp 28501 89
spec 28494 150 4599
* 605 150
+ 598 28504
* 605 25
+ 142 28506
= 28505 28507
spec 28500 25 4599
= 28498 1
+ 598 28184
+ 28511 26803
* 776 142
+ 605 28513
+ 28514 22171
= 28515 1
+ 450 5287
+ 28517 26803
+ 598 3325
+ 28519 22171
= 28520 1
+ 26804 5287
+ 598 22171
+ 28523 3325
= 28524 1
+ 28151 5287
+ 450 4602
+ 28527 3325
= 28528 1
+ 28325 142
+ 17607 28530
* 776 150
+ 450 28532
= 1 28533
= 28533 1
+ 17607 28325
+ 142 28536
* 127 776
+ 1132 28538
+ 450 28539
= 28540 1
+ 142 28325
+ 17607 28542
+ 450 28538
+ 1132 28544
+ 1132 1
= 28545 28546
spec 17050 28325 17051
refl 28543
law 28549
subst 28547 28542 28530 28548 28550
+ 450 28546
+ 1132 1620
= 28552 28553
spec 17090 17607 17091
spec 28554 28325 28555
subst 28541 28543 28531 28551 28556
= 28533 1620
= 28532 1
* 605 42
* 776 13241
= 28561 1
+ 2841 5287
+ 4602 3325
= 28564 1
+ 17607 5287
+ 1132 3325
= 28567 28546
= 3331 18863
spec 66 605 4599
spec 28569 17 28570
refl 28566
law 28572
subst 28568 5287 28325 28571 28573
+ 1 3325
= 28564 28575
spec 28569 1 28570
refl 28563
law 28578
subst 28576 2841 17607 28577 28579
subst 28565 28566 28536 28574 28580
* 776 8
+ 4602 3331
= 28582 28583
all 22301
spec 74 605 4599
spec 28585 1 28586
spec 28584 17 28587
subst 28562 28563 28536 28581 28588
= 28532 3331
spec 17783 1 17784
refl 28506
law 28592
subst 28590 25 42 28591 28593
subst 28559 28560 28536 28589 28594
refl 28507
law 28596
subst 28558 28506 28536 28595 28597
subst 28535 28537 28531 28557 28598
subst 28534 28507 28531 28599 28597
+ 17607 142
+ 28601 28325
+ 1132 450
+ 28603 28538
= 28604 1
+ 28603 1
= 28606 28553
* 17 809
+ 28608 5
+ 28609 1
+ 28608 8
= 28610 28611
all 28612
spec 23 17607 4599
spec 28613 142 28614
spec 28607 28325 28615
subst 28605 28543 28531 28551 28616
+ 28601 5287
+ 28603 3325
= 28619 28606
refl 28618
law 28621
subst 28620 5287 28325 28571 28622
= 28528 28575
= 28527 1
+ 142 17607
spec 17050 17607 17051
= 28527 1620
refl 28151
law 28629
subst 28628 2841 17607 28577 28630
subst 28625 28626 28601 28627 28631
refl 28526
law 28633
subst 28624 28151 28601 28632 28634
subst 28529 28618 28602 28623 28635
subst 28529 28602 28531 28617 28636
subst 28529 28531 28507 28600 28637
= 28524 28575
refl 28522
law 28640
subst 28639 26804 28151 4599 28641
subst 28525 28526 28507 28638 28642
+ 28325 450
+ 953 28644
= 1 28524
+ 953 450
+ 28647 28325
+ 22207 598
+ 28649 28538
= 28650 1
+ 450 28325
+ 953 28652
+ 598 28538
+ 22207 28654
+ 22207 1
= 28655 28656
spec 15706 28325 15707
refl 28653
law 28659
subst 28657 28652 28644 28658 28660
+ 28649 1
+ 22207 1412
= 28662 28663
+ 22215 5
+ 28665 1
+ 22215 8
= 28666 28667
all 28668
spec 23 953 4599
spec 28669 450 28670
spec 28664 28325 28671
subst 28651 28653 28645 28661 28672
+ 28647 5287
+ 28649 3325
= 28675 28662
refl 28674
law 28677
subst 28676 5287 28325 28571 28678
= 28523 1
+ 450 953
spec 15706 953 15707
= 28523 1412
spec 28569 5 28570
refl 26804
law 28685
subst 28683 26803 953 28684 28686
subst 28680 28681 28647 28682 28687
subst 28639 26804 28647 28688 28641
subst 28525 28674 28648 28679 28689
subst 28525 28648 28645 28673 28690
subst 28646 28522 28645 28691 28641
+ 28644 953
+ 28538 598
+ 28694 22207
= 28695 1
+ 28325 28647
+ 28538 28656
+ 28538 1
+ 22207 28699
= 28698 28700
* 142 809
+ 28702 8
+ 28702 1
+ 5 28704
= 28703 28705
all 28706
spec 34 28325 4599
spec 28707 953 28708
spec 28701 450 28709
+ 28325 28681
+ 598 22207
+ 28538 28712
= 28713 28699
refl 28711
law 28715
subst 28714 28681 28647 28682 28716
+ 28694 1
+ 28538 1412
= 28718 28719
+ 28702 5
+ 28721 1
= 28722 28703
all 28723
spec 23 28325 4599
spec 28724 450 28725
spec 28720 953 28726
subst 28696 28711 28697 28717 28727
subst 28696 28697 28645 28710 28728
+ 28644 26803
+ 28694 22171
= 28731 28718
refl 28730
law 28733
subst 28732 26803 953 28684 28734
+ 1 22171
= 28520 28736
= 28519 1
= 28519 1412
refl 28517
law 28740
subst 28739 5287 28325 28571 28741
subst 28738 28652 28644 28658 28742
refl 28518
law 28744
subst 28737 28517 28644 28743 28745
subst 28521 28730 28693 28735 28746
subst 28521 28693 28645 28729 28747
subst 28521 28645 28522 28692 28748
subst 28521 28522 28507 28643 28749
= 28515 28736
refl 28512
law 28752
subst 28751 28511 28517 4599 28753
subst 28516 28518 28507 28750 28754
+ 17630 598
+ 953 28756
= 1 28515
+ 28756 953
+ 17839 605
+ 28760 22207
= 28761 1
+ 953 598
+ 17630 28763
+ 17839 28656
+ 22207 17841
= 28765 28766
* 450 809
+ 28768 8
+ 28768 1
+ 5 28770
= 28769 28771
all 28772
spec 34 17630 4599
spec 28773 953 28774
spec 28767 598 28775
+ 598 953
+ 17630 28777
+ 17839 22218
= 28779 17841
spec 17645 953 17646
refl 28778
law 28782
subst 28780 28777 28763 28781 28783
+ 28760 1
+ 17839 2797
= 28785 28786
+ 28768 5
+ 28788 1
= 28789 28769
all 28790
spec 23 17630 4599
spec 28791 598 28792
spec 28787 953 28793
subst 28762 28778 28764 28784 28794
subst 28762 28764 28757 28776 28795
+ 28756 26803
+ 28760 22171
= 28798 28785
refl 28797
law 28800
subst 28799 26803 953 28684 28801
= 28514 1
+ 598 17630
spec 17645 17630 17646
= 28514 2797
spec 28569 127 28570
refl 28511
law 28808
subst 28806 28184 17630 28807 28809
subst 28803 28804 28756 28805 28810
subst 28751 28511 28756 28811 28753
subst 28516 28797 28759 28802 28812
subst 28516 28759 28757 28796 28813
subst 28758 28512 28757 28814 28753
+ 953 17630
+ 598 28816
+ 22207 17839
+ 605 28818
= 28819 1
+ 953 28804
+ 605 17839
+ 22207 28822
= 28823 28656
refl 28821
law 28825
subst 28824 28804 28756 28805 28826
+ 605 28656
+ 22207 2797
= 28828 28829
spec 8701 953 8702
spec 28830 17630 28831
subst 28820 28821 28757 28827 28832
= 28498 2797
= 28497 1
* 605 13241
* 776 13415
= 28837 1
+ 26803 28184
+ 22171 28513
= 28840 1
+ 953 28184
+ 22207 28513
= 28843 28656
refl 28842
law 28845
subst 28844 28184 17630 28807 28846
+ 1 28513
= 28840 28848
refl 28839
law 28850
subst 28849 26803 953 28684 28851
subst 28841 28842 28816 28847 28852
* 776 25
+ 22171 3331
= 28854 28855
spec 28585 5 28586
spec 28856 127 28857
subst 28838 28839 28816 28853 28858
= 28497 3331
spec 17097 5 17098
refl 28504
law 28862
subst 28860 150 13241 28861 28863
subst 28835 28836 28816 28859 28864
refl 28505
law 28866
subst 28834 28504 28816 28865 28867
subst 28510 28817 28757 28833 28868
subst 28510 28757 28512 28815 28869
subst 28510 28512 28507 28755 28870
mp 28508 28509 28871
intro 28872
mp 28502 28503 28873
intro 28874
mp 28496 4599 28875
intro 28876
gen 28877
mp 28154 4599 28878
intro 28879
dne 28880
mp 28488 4599 28881
intro 28882
gen 28883
mp 28157 4599 28884
intro 28885
dne 28886
mp 28480 4599 28887
intro 28888
gen 28889
mp 2456 4599 28890
intro 28891
dne 28892
mp 28473 4599 28893
intro 28894
gen 28895
mp 2459 4599 28896
intro 28897
dne 28898
intro 28899
intro 28900
gen 28901
gen 28902
gen 28903
gen 28904
mp 2482 28466 28905
intro 28906
+ 127 161
= 1087 28908
imp 28909 89
all 28910
imp 28911 89
= 1087 161
imp 28913 89
all 28914
imp 28915 89
= 2063 3329
imp 28917 89
all 28918
imp 28919 89
= 2063 142
imp 28921 89
all 28922
imp 28923 89
imp 28920 28924
imp 2067 28925
= 2263 18
imp 28927 89
all 28928
imp 28929 89
imp 28930 23032
imp 2306 28931
all 28932
spec 2437 127 4599
spec 28933 17 28934
spec 28926 163 28935
= 163 163
spec 28914 5 4599
refl 163
law 28939
mp 28937 28938 28940
intro 28941
mp 28916 28936 28942
= 339 2439
spec 28910 1 4599
= 2483 1
= 1 28908
refl 2439
law 28948
subst 28947 2439 2440 4599 28949
+ 0 2483
= 1 28951
= 28951 1
+ 0 1895
spec 3 1895 4599
= 28951 2
refl 2440
law 28957
subst 28956 339 1895 25471 28958
subst 28953 28954 1895 28955 28959
subst 28952 2440 1895 28960 28958
subst 28946 1895 2440 28961 25471
subst 28946 2440 2439 28950 28962
mp 28944 28945 28963
intro 28964
mp 28912 28943 28965
mp 2509 4599 28966
intro 28967
gen 28968
mp 2443 4599 28969
intro 28970
dne 28971
mp 343 4599 28972
intro 28973
gen 28974
mp 2446 4599 28975
intro 28976
dne 28977
intro 28978
gen 28979
gen 28980
mp 2450 28907 28981
intro 28982
= 339 15664
imp 28984 89
all 28985
imp 28986 89
= 1087 17
imp 28988 89
all 28989
imp 28990 89
= 1087 18
imp 28992 89
all 28993
imp 28994 89
imp 28995 1091
imp 28991 28996
spec 21091 1 21092
spec 28997 5 28998
mp 1177 28999 4599
subst 1091 8 13 15735 4599
mp 28987 29000 29001
intro 29002
intro 29003
gen 29004
gen 29005
gen 29006
mp 2438 28983 29007
intro 29008
= 1087 2895
imp 29010 89
all 29011
= 2063 127
imp 29013 89
all 29014
imp 29015 89
+ 16479 1
= 29017 142
imp 29018 89
all 29019
imp 29020 89
spec 102 142 4599
subst 2306 0 17 8568 29022
intro 29023
= 128 0
imp 29025 89
all 29026
imp 29027 89
spec 2341 17 4599
+ 17028 1
+ 0 142
= 29030 29031
imp 29032 89
all 29033
imp 29034 89
+ 0 5
= 17872 29036
imp 29037 89
all 29038
imp 29039 89
= 143 0
imp 29041 89
all 29042
imp 29043 89
imp 29040 29044
= 17059 18
imp 29046 89
all 29047
imp 29048 89
imp 29049 21139
all 29050
spec 181 17 4599
spec 29051 0 29052
spec 29045 127 29053
= 29017 29031
imp 29055 89
all 29056
imp 29057 89
= 29030 16479
imp 29059 89
all 29060
imp 29061 89
= 17056 4604
imp 29063 89
all 29064
imp 29065 89
+ 4604 1
= 29067 5
imp 29068 89
all 29069
imp 29070 89
= 17056 5
imp 29072 89
all 29073
imp 29074 89
imp 29071 29075
imp 29066 29076
+ 0 127
+ 450 598
+ 29079 1
= 29080 17
imp 29081 89
all 29082
imp 29083 89
= 29080 5
imp 29085 89
all 29086
imp 29087 89
imp 123 29088
imp 29084 29089
all 29090
+ 17 127
spec 140 29092 4599
spec 29091 2895 29093
spec 29077 29078 29094
= 29092 2895
= 17028 1
imp 29097 29075
spec 125 29092 4599
spec 29098 2895 29099
spec 17097 17 17098
refl 2895
law 29102
subst 24284 2895 29092 29101 29103
mp 29096 29100 29104
mp 29062 29095 29105
= 143 29031
imp 29107 89
all 29108
imp 29109 89
= 29067 450
imp 29111 89
all 29112
imp 29113 89
imp 21143 29071
imp 29114 29115
+ 1612 1
= 29117 17
imp 29118 89
all 29119
imp 29120 89
= 29117 5
imp 29122 89
all 29123
imp 29124 89
imp 123 29125
imp 29121 29126
all 29127
spec 140 2895 4599
spec 29128 127 29129
spec 29116 29078 29130
mp 29021 29131 4599
= 127 29078
imp 13417 21143
spec 125 127 4599
spec 29134 29078 29135
= 1 29031
spec 3 127 4599
refl 29078
law 29139
subst 29137 29078 127 29138 29140
mp 29133 29136 29141
mp 29110 29132 29142
mp 29058 29106 29143
mp 29035 29054 29144
mp 29028 29029 29145
mp 1023 29024 29146
intro 29147
= 27213 142
imp 29149 89
all 29150
imp 29151 89
= 29017 2451
imp 29153 89
all 29154
imp 29155 89
= 29067 26252
imp 29157 89
all 29158
imp 29159 89
+ 26252 1
= 29161 5
imp 29162 89
all 29163
imp 29164 89
imp 29165 29071
imp 29160 29166
spec 29128 1087 29129
spec 29167 127 29168
= 2895 1087
= 16479 1
imp 29171 29071
spec 125 2895 4599
spec 29172 1087 29173
= 1 2451
refl 1087
law 29176
subst 29175 1087 2895 4599 29177
mp 29170 29174 29178
mp 29156 29169 29179
= 27005 142
imp 29181 89
all 29182
imp 29183 89
= 27213 26245
imp 29185 89
all 29186
imp 29187 89
= 29161 25291
imp 29189 89
all 29190
imp 29191 89
+ 25291 1
= 29193 5
imp 29194 89
all 29195
imp 29196 89
imp 29197 29165
imp 29192 29198
+ 28184 1
= 29200 17
imp 29201 89
all 29202
imp 29203 89
= 29200 5
imp 29205 89
all 29206
imp 29207 89
imp 123 29208
imp 29204 29209
all 29210
spec 140 1087 4599
spec 29211 2483 29212
spec 29199 127 29213
= 1620 450
imp 29215 89
all 29216
imp 29217 89
= 29161 26254
imp 29219 89
all 29220
imp 29221 89
imp 123 29222
imp 10004 29223
= 2797 605
imp 29225 89
all 29226
imp 29227 89
+ 5287 1
= 29229 26803
imp 29230 89
all 29231
imp 29232 89
imp 123 29233
imp 29228 29234
all 29235
= 7328 127
imp 29237 89
all 29238
imp 29239 89
+ 22171 1
= 29241 163
imp 29242 89
all 29243
imp 29244 89
imp 123 29245
imp 29240 29246
all 29247
all 29248
spec 172 142 4599
spec 29249 142 29250
spec 29236 1 29251
spec 29224 5 29252
spec 107 142 4599
mp 29218 29253 29254
imp 373 365
spec 221 5 4599
spec 29256 1 29257
mp 215 29258 4599
mp 219 29255 29259
mp 29188 29214 29260
= 2483 127
= 26245 1
imp 29263 29197
spec 125 2483 4599
spec 29264 127 29265
mp 29262 29266 4599
mp 29184 29261 29267
mp 29152 29180 29268
mp 29021 29148 29269
mp 29016 4599 29270
intro 29271
= 2263 142
imp 29273 89
all 29274
imp 29275 89
spec 29274 1 4599
= 26784 16479
+ 1 26254
= 29279 17096
= 26254 142
imp 29280 29281
+ 1 5287
= 29283 13
= 5287 5
imp 29284 29285
all 29286
spec 46 2063 4599
spec 29287 127 29288
spec 29282 142 29289
= 27849 1
+ 26245 2063
+ 25291 26254
= 29293 1
* 450 25
* 598 150
= 29296 1
= 29296 2263
refl 29295
law 29299
subst 29298 25 5 4599 29300
subst 29297 2451 16479 4599 29301
= 1 29296
* 598 128
+ 25291 2263
= 29304 29305
* 605 8
+ 26803 2841
= 29307 29308
all 29309
spec 74 450 4599
spec 29310 17 29311
spec 29306 1 29312
subst 29303 29295 29292 29313 29300
subst 29294 29295 16479 29302 29314
= 27849 29279
= 1 25291
refl 26245
law 29318
subst 29317 26245 142 4599 29319
refl 26784
law 29321
subst 29316 142 26245 29320 29322
subst 29291 29292 16479 29315 29323
mp 29278 29290 29324
mp 29013 29277 29325
intro 29326
mp 29276 4599 29327
intro 29328
gen 29329
mp 122 4599 29330
intro 29331
dne 29332
mp 29016 4599 29333
intro 29334
mp 215 29272 29335
intro 29336
dne 29337
mp 29016 4599 29338
intro 29339
gen 29340
mp 29012 4599 29341
intro 29342
dne 29343
mp 28991 4599 29344
intro 29345
gen 29346
mp 342 4599 29347
intro 29348
dne 29349
intro 29350
intro 29351
gen 29352
gen 29353
gen 29354
mp 2433 29009 29355
intro 29356
mp 2408 4599 4599
intro 29358
intro 29359
mp 2410 4599 29360
intro 29361
dne 29362
mp 369 4599 4599
intro 29364
intro 29365
mp 2407 29363 29366
intro 29367
dne 29368
mp 369 4599 29369
mp 2410 4599 27900
intro 29371
dne 29372
mp 502 4599 29373
imp 583 502
imp 454 29375
all 29376
imp 29377 89
imp 21206 29378
imp 29379 89
imp 29380 89
imp 26050 29381
mp 29380 4599 4599
intro 29383
intro 29384
mp 29382 4599 29385
intro 29386
dne 29387
mp 29377 4599 4599
intro 29389
intro 29390
mp 29379 29388 29391
intro 29392
dne 29393
spec 29376 1 29394
mp 583 29395 4599
mp 502 29396 4599
intro 29397
intro 29398
gen 29399
mp 2414 29374 29400
intro 29401
mp 2417 29370 29402
intro 29403
intro 29404
gen 29405
gen 29406
gen 29407
mp 2424 29357 29408
intro 29409
imp 2379 89
all 29411
imp 29412 89
imp 27002 89
all 29414
imp 29415 89
spec 29414 1 4599
imp 2550 27002
imp 2591 27028
all 29419
imp 27120 27054
all 29421
all 29422
spec 2383 127 4599
spec 29423 17 29424
spec 29420 5 29425
spec 29418 1 29426
mp 2357 29427 4599
mp 2379 29417 29428
intro 29429
mp 29416 4599 29430
intro 29431
gen 29432
mp 2359 4599 29433
intro 29434
dne 29435
mp 29413 4599 29436
intro 29437
gen 29438
mp 2362 27644 29439
intro 29440
dne 29441
mp 2400 4599 29442
intro 29443
= 5 5
imp 206 29445
+ 59 17
= 29447 17
imp 29448 89
all 29449
imp 29450 89
imp 29451 89
imp 201 29452
imp 29453 89
imp 330 29454
imp 29455 89
imp 29446 29456
imp 29457 89
spec 2398 5 4599
intro 10506
mp 29446 4599 29460
mp 29455 29461 27702
intro 29462
mp 29458 29459 29463
intro 29464
mp 2400 4599 29465
intro 29466
mp 207 29444 29467
intro 29468
dne 29469
gen 29470
gen 29471
mp 2402 29410 29472
intro 29473
mp 2367 4599 27735
mp 509 4599 27729
spec 2370 5 4599
mp 2356 4599 27135
intro 29478
dne 29479
mp 2354 29477 29480
intro 29481
mp 2372 29476 29482
intro 29483
intro 29484
mp 2376 29475 29485
intro 29486
intro 29487
gen 29488
gen 29489
gen 29490
gen 29491
mp 2384 29474 29492
intro 29493
spec 423 1 4599
mp 330 29495 4599
imp 26914 89
all 29497
imp 29498 89
imp 26927 89
all 29500
imp 29501 89
subst 1118 5 208 4599 10506
= 7 183
imp 29504 89
all 29505
imp 29506 89
+ 1364 5
= 29508 142
imp 29509 89
all 29510
imp 29511 89
imp 29512 89
imp 29507 29513
imp 29514 89
imp 29515 89
all 29516
spec 401 1 4599
spec 400 17 29518
+ 27461 1
= 29520 450
imp 29521 89
imp 26575 29522
imp 29523 89
imp 29524 89
all 29525
imp 29526 89
imp 29527 89
all 29528
imp 29529 89
= 7 649
imp 29531 89
all 29532
imp 29533 89
+ 654 1
= 29535 598
imp 29536 89
imp 29534 29537
imp 29538 89
imp 29539 89
all 29540
imp 29541 89
imp 29542 89
all 29543
imp 29544 89
spec 29543 1 4599
imp 672 29510
imp 29547 89
spec 29525 5 4599
mp 672 4599 4599
mp 29509 29550 4599
intro 29551
mp 29548 29549 29552
intro 29553
mp 29527 29546 29554
intro 29555
mp 29545 4599 29556
intro 29557
gen 29558
mp 29511 4599 29559
intro 29560
dne 29561
intro 29562
mp 29512 4599 4599
intro 29564
intro 29565
mp 29514 4599 29566
intro 29567
dne 29568
mp 29512 29563 29569
intro 29570
mp 29507 4599 4599
intro 29572
intro 29573
mp 29514 4599 29574
intro 29575
dne 29576
mp 29507 29571 29577
intro 29578
mp 29515 29579 4599
mp 29530 4599 29580
intro 29581
gen 29582
mp 29517 29519 29583
intro 29584
dne 29585
subst 29502 208 5 29503 29586
mp 29499 4599 29587
intro 29588
gen 29589
mp 211 29496 29590
intro 29591
dne 29592
intro 29593
gen 29594
gen 29595
mp 2366 29494 29596
intro 29597
mp 102 4599 26358
spec 92 1 4599
mp 92 4599 29600
gen 21454
mp 2345 29601 29602
intro 29603
mp 2348 29599 29604
intro 29605
gen 29606
mp 2352 29598 29607
intro 29608
spec 229 1 4599
spec 228 0 29610
mp 2340 29611 4599
mp 112 29612 21158
intro 29613
gen 29614
mp 2342 29609 29615
intro 29616
imp 2873 2835
imp 29618 89
imp 29619 89
all 29620
imp 29621 89
imp 29622 2849
imp 29623 89
imp 29624 89
imp 2997 29625
imp 29626 89
imp 29627 89
imp 2858 29628
imp 29629 89
imp 4002 2999
imp 29631 89
imp 29632 89
all 29633
imp 29634 89
imp 29635 3007
imp 29636 89
imp 29637 89
imp 19482 29638
imp 29639 89
imp 29640 89
imp 3988 29641
imp 29642 89
= 17 142
imp 29643 29644
imp 29630 29645
imp 18249 21343
imp 24496 29647
all 29648
all 29649
spec 23143 5 23167
spec 29650 1 29651
spec 21374 127 29652
spec 29646 17 29653
mp 2318 29654 4599
mp 2279 29655 4599
mp 26965 4599 29656
intro 29657
gen 29658
mp 2329 4599 29659
intro 29660
dne 29661
intro 29662
gen 29663
intro 29664
gen 29665
gen 29666
gen 29667
gen 29668
mp 2337 29617 29669
intro 29670
imp 2218 89
= 8 450
imp 29673 89
all 29674
imp 29675 89
imp 29676 13417
imp 21143 29677
spec 229 127 4599
spec 29678 5 29679
imp 2250 2685
all 29681
imp 29682 2101
imp 2101 29682
imp 29684 89
imp 29683 29685
imp 2295 2296
all 29687
imp 2873 2998
all 29689
imp 4002 3066
all 29691
imp 29692 27424
imp 27424 29692
imp 29694 89
imp 29693 29695
imp 29696 89
imp 2883 29697
imp 29690 29698
imp 2796 29699
imp 2783 29700
imp 14846 7438
all 29702
imp 19516 2787
all 29704
= 1412 17
imp 29706 89
all 29707
imp 29708 89
imp 29705 29709
imp 29709 29705
imp 29711 89
imp 29710 29712
imp 29713 89
imp 14789 29714
imp 29703 29715
imp 7445 29716
imp 13281 29717
all 29718
imp 15278 1075
all 29720
imp 15852 583
all 29722
= 2797 17
imp 29724 89
all 29725
imp 29726 89
imp 29723 29727
imp 29727 29723
imp 29729 89
imp 29728 29730
imp 29731 89
imp 13341 29732
imp 29721 29733
imp 1086 29734
imp 13336 29735
all 29736
all 29737
imp 15404 1075
all 29739
imp 13504 583
all 29741
imp 29742 2101
imp 2101 29742
imp 29744 89
imp 29743 29745
imp 29746 89
imp 13518 29747
imp 29740 29748
imp 1086 29749
imp 13513 29750
all 29751
all 29752
all 29753
spec 2114 450 4599
spec 29754 127 29755
spec 29738 142 29756
spec 29719 5 29757
spec 29701 1 29758
= 2797 5
imp 29760 89
all 29761
imp 29762 89
imp 29763 89
imp 29764 27234
spec 645 450 4599
spec 29765 51 29766
mp 29672 29767 4599
mp 2261 29759 29768
mp 2262 29769 4599
imp 3015 29690
imp 18190 29703
all 29772
imp 15278 1076
imp 29774 89
imp 29775 89
all 29776
imp 29777 89
imp 1086 13341
imp 13336 29779
imp 29780 89
imp 29778 29781
imp 29782 89
imp 29783 89
imp 1024 29784
imp 29785 89
imp 29786 89
imp 15264 29787
imp 29788 89
imp 29789 29721
all 29790
all 29791
spec 2171 450 4599
spec 29792 142 29793
spec 29773 5 29794
spec 29771 1 29795
mp 2318 29796 4599
mp 29688 29770 29797
imp 3015 3006
imp 18190 18181
all 29800
imp 29789 29780
all 29802
all 29803
spec 2176 450 4599
spec 29804 142 29805
spec 29801 5 29806
spec 29799 1 29807
mp 2318 29808 4599
mp 2261 29809 29768
mp 2262 29810 4599
mp 2307 29798 29811
mp 29683 4599 4599
intro 29813
intro 29814
mp 29686 29812 29815
intro 29816
dne 29817
imp 29643 29692
imp 14846 2787
all 29820
imp 18190 29821
all 29822
imp 15278 583
all 29824
imp 29789 29825
all 29826
all 29827
spec 2183 450 4599
spec 29828 142 29829
spec 29823 127 29830
spec 29819 17 29831
mp 2279 29832 4599
mp 29682 29818 29833
mp 2101 29680 29834
imp 2295 2685
all 29836
imp 29837 26476
imp 26476 29837
imp 29839 89
imp 29838 29840
imp 2250 2251
all 29842
imp 4002 2998
all 29844
imp 2873 3066
all 29846
imp 29847 27420
imp 27420 29847
imp 29849 89
imp 29848 29850
imp 29851 89
imp 2883 29852
imp 29845 29853
imp 2796 29854
imp 2783 29855
imp 18411 2787
all 29857
imp 29858 2101
imp 2101 29858
imp 29860 89
imp 29859 29861
imp 29862 89
imp 14789 29863
imp 29703 29864
imp 7445 29865
imp 13281 29866
all 29867
imp 13432 583
all 29869
imp 29870 21139
imp 21139 29870
imp 29872 89
imp 29871 29873
imp 29874 89
imp 13341 29875
imp 29721 29876
imp 1086 29877
imp 13336 29878
all 29879
all 29880
spec 29754 5 29755
spec 29881 142 29882
spec 29868 127 29883
spec 29856 17 29884
mp 2261 29885 29768
mp 2262 29886 4599
imp 29643 29845
spec 29773 127 29794
spec 29888 17 29889
mp 2279 29890 4599
mp 29843 29887 29891
imp 29643 3006
spec 29801 127 29806
spec 29893 17 29894
mp 2279 29895 4599
mp 2261 29896 29768
mp 2262 29897 4599
mp 2268 29892 29898
mp 29838 4599 4599
intro 29900
intro 29901
mp 29841 29899 29902
intro 29903
dne 29904
imp 3015 29847
spec 29823 5 29830
spec 29906 1 29907
mp 2318 29908 4599
mp 29837 29905 29909
mp 26476 29835 29910
mp 2319 4599 29911
intro 29912
imp 2295 2188
imp 29914 89
imp 29915 89
all 29916
imp 29917 89
imp 2194 2307
imp 2261 29919
imp 29920 89
imp 29918 29921
imp 29922 89
imp 29923 89
imp 2186 29924
imp 29925 89
imp 29926 89
imp 2280 29927
imp 29928 89
imp 2185 1023
imp 2873 2188
imp 29931 89
imp 29932 89
all 29933
imp 29934 89
imp 2194 2883
imp 2783 29936
imp 29937 89
imp 29935 29938
imp 29939 89
imp 29940 89
imp 29930 29941
imp 29942 89
imp 29943 89
imp 2858 29944
imp 29945 89
imp 29946 1023
imp 14846 2188
imp 29948 89
imp 29949 89
all 29950
imp 29951 89
imp 2194 14789
imp 13281 29953
imp 29954 89
imp 29952 29955
imp 29956 89
imp 29957 89
imp 2186 29958
imp 29959 89
imp 29960 89
imp 14830 29961
imp 29962 89
imp 29963 1021
all 29964
spec 2208 450 4599
spec 29965 5 29966
spec 29947 1 29967
imp 206 1023
= 2136 5
imp 29970 89
imp 2873 29971
imp 29972 89
imp 29973 89
all 29974
imp 29975 89
imp 207 2846
imp 2783 29977
imp 29978 89
imp 29976 29979
imp 29980 89
imp 29981 89
imp 29969 29982
imp 29983 89
imp 29984 89
imp 2858 29985
imp 29986 89
subst 29987 142 0 4599 4599
mp 29929 29968 29988
subst 1118 5 0 29989 10506
imp 2185 1130
imp 26352 89
imp 2250 29992
imp 29993 89
imp 29994 89
all 29995
imp 29996 89
imp 2194 2268
imp 2261 29998
imp 29999 89
imp 29997 30000
imp 30001 89
imp 30002 89
imp 29991 30003
imp 30004 89
imp 30005 89
imp 2219 30006
imp 30007 89
imp 2185 1410
imp 4002 2188
imp 30010 89
imp 30011 89
all 30012
imp 30013 89
imp 30014 29938
imp 30015 89
imp 30016 89
imp 30009 30017
imp 30018 89
imp 30019 89
imp 3988 30020
imp 30021 89
imp 30022 1410
spec 29965 127 29966
spec 30023 17 30024
imp 206 1410
= 3734 5
imp 30027 89
imp 4002 30028
imp 30029 89
imp 30030 89
all 30031
imp 30032 89
imp 207 19168
imp 2783 30034
imp 30035 89
imp 30033 30036
imp 30037 89
imp 30038 89
imp 30026 30039
imp 30040 89
imp 30041 89
imp 3988 30042
imp 30043 89
subst 30044 142 0 4599 4599
mp 30008 30025 30045
subst 13417 0 5 29990 30046
mp 2319 4599 30047
intro 30048
mp 2262 29913 30049
intro 30050
dne 30051
mp 2319 4599 30052
intro 30053
imp 3015 2858
imp 18190 14830
all 30056
imp 29789 15264
all 30058
all 30059
spec 2213 450 4599
spec 30060 142 30061
spec 30057 5 30062
spec 30055 1 30063
mp 2318 30064 4599
mp 2218 30065 4599
subst 1118 5 0 30066 10506
imp 29643 3988
spec 30057 127 30062
spec 30068 17 30069
mp 2279 30070 4599
mp 2218 30071 4599
subst 13417 0 5 30067 30072
mp 2319 4599 30073
intro 30074
mp 29672 30054 30075
intro 30076
dne 30077
intro 30078
intro 30079
gen 30080
gen 30081
gen 30082
gen 30083
gen 30084
gen 30085
mp 2327 29671 30086
intro 30087
mp 1020 4599 4599
intro 30089
mp 1094 4599 4599
intro 30091
intro 30092
mp 1096 4599 30093
intro 30094
dne 30095
mp 1094 30090 30096
intro 30097
mp 1081 4599 4599
intro 30099
intro 30100
mp 1096 4599 30101
intro 30102
dne 30103
mp 1081 30098 30104
intro 30105
mp 1097 4599 4599
intro 30107
intro 30108
mp 1099 4599 30109
intro 30110
dne 30111
mp 1097 30106 30112
intro 30113
mp 1024 4599 4599
intro 30115
intro 30116
mp 1099 4599 30117
intro 30118
dne 30119
mp 1024 30114 30120
intro 30121
mp 1100 4599 4599
intro 30123
intro 30124
mp 1102 4599 30125
intro 30126
dne 30127
mp 1100 30122 30128
intro 30129
mp 1022 4599 4599
intro 30131
intro 30132
mp 1102 4599 30133
intro 30134
dne 30135
mp 1022 30130 30136
intro 30137
mp 1103 30138 4599
intro 30139
intro 30140
gen 30141
gen 30142
gen 30143
gen 30144
mp 2214 30088 30145
intro 30146
mp 2185 4599 19252
intro 30148
mp 2196 4599 4599
intro 30150
intro 30151
mp 2198 4599 30152
intro 30153
dne 30154
mp 2196 30149 30155
intro 30156
mp 2193 4599 4599
intro 30158
intro 30159
mp 2198 4599 30160
intro 30161
dne 30162
mp 2193 30157 30163
intro 30164
mp 2199 4599 4599
intro 30166
intro 30167
mp 2201 4599 30168
intro 30169
dne 30170
mp 2199 30165 30171
intro 30172
mp 2186 4599 4599
intro 30174
intro 30175
mp 2201 4599 30176
intro 30177
dne 30178
mp 2186 30173 30179
intro 30180
mp 2202 4599 4599
intro 30182
intro 30183
mp 2204 4599 30184
intro 30185
dne 30186
mp 2202 30181 30187
intro 30188
mp 1129 4599 4599
intro 30190
intro 30191
mp 2204 4599 30192
intro 30193
dne 30194
mp 1129 30189 30195
intro 30196
mp 2205 30197 4599
intro 30198
gen 30199
gen 30200
gen 30201
mp 2209 30147 30202
intro 30203
spec 581 5 4599
imp 2135 2137
imp 2279 30206
imp 4002 2835
imp 30208 89
imp 30209 89
all 30210
imp 30211 89
imp 30212 2849
imp 30213 89
imp 30214 89
imp 19482 30215
imp 30216 89
imp 30217 89
imp 3988 30218
imp 30219 89
imp 2250 2296
imp 30220 30221
all 30222
imp 3033 2998
imp 18717 30224
all 30225
all 30226
imp 13327 2138
imp 30228 89
imp 30229 89
all 30230
imp 30231 89
= 9789 17
imp 30233 89
all 30234
imp 30235 89
imp 30236 89
imp 1173 30237
imp 13336 30238
imp 30239 89
imp 30232 30240
imp 30241 89
imp 30242 89
imp 2121 30243
imp 30244 89
imp 30245 89
imp 13297 30246
imp 30247 89
imp 14846 1075
imp 30248 30249
all 30250
all 30251
all 30252
spec 2165 142 4599
spec 30253 127 30254
spec 30227 17 30255
spec 30223 5 30256
spec 30207 1 30257
mp 2159 30258 4599
mp 1074 30259 4599
mp 1075 30205 30260
intro 30261
intro 30262
gen 30263
intro 30264
gen 30265
gen 30266
gen 30267
gen 30268
mp 2184 30204 30269
intro 30270
mp 1085 4599 4599
mp 1086 30272 4599
intro 30273
mp 1094 30274 30096
intro 30275
mp 1081 30276 30104
intro 30277
mp 1097 30278 30112
intro 30279
mp 1024 30280 30120
intro 30281
mp 1100 30282 30128
intro 30283
mp 1022 30284 30136
intro 30285
mp 1103 30286 4599
intro 30287
intro 30288
intro 30289
gen 30290
gen 30291
gen 30292
gen 30293
mp 2177 30271 30294
intro 30295
intro 30260
gen 30297
intro 30298
gen 30299
gen 30300
gen 30301
gen 30302
mp 2172 30296 30303
intro 30304
= 19434 142
imp 2124 1997
imp 30307 89
imp 30308 89
imp 262 30309
imp 30310 89
imp 30311 89
all 30312
imp 30313 89
imp 30314 89
all 30315
imp 30316 89
imp 2239 1776
imp 30318 89
imp 30319 89
imp 262 30320
imp 30321 89
imp 30322 89
all 30323
imp 30324 89
imp 30325 89
all 30326
imp 30327 89
imp 2250 119
imp 30328 30329
imp 3991 1586
imp 30331 89
imp 30332 89
imp 262 30333
imp 30334 89
imp 30335 89
all 30336
imp 30337 89
imp 30338 89
all 30339
imp 30340 89
imp 4002 119
imp 30341 30342
all 30343
imp 14835 1387
imp 30345 89
imp 30346 89
imp 262 30347
imp 30348 89
imp 30349 89
all 30350
imp 30351 89
imp 30352 89
all 30353
imp 30354 89
imp 14846 119
imp 30355 30356
all 30357
all 30358
spec 1922 450 4599
spec 30359 127 30360
spec 30344 1 30361
spec 30330 5 30362
mp 2135 30363 4599
mp 30317 30364 4599
subst 2251 1 5 30365 4599
intro 30366
mp 2137 4599 4599
intro 30368
intro 30369
mp 2139 4599 30370
intro 30371
dne 30372
mp 2137 30367 30373
intro 30374
mp 2135 4599 4599
intro 30376
intro 30377
mp 2139 4599 30378
intro 30379
dne 30380
mp 2135 30375 30381
intro 30382
mp 2140 30383 4599
mp 30306 4599 30384
intro 30385
gen 30386
mp 2142 4599 30387
intro 30388
dne 30389
intro 30390
mp 2150 4599 4599
intro 30392
intro 30393
mp 2152 4599 30394
intro 30395
dne 30396
mp 2150 30391 30397
intro 30398
mp 2143 4599 4599
intro 30400
intro 30401
mp 2152 4599 30402
intro 30403
dne 30404
mp 2143 30399 30405
intro 30406
mp 2153 4599 4599
intro 30408
intro 30409
mp 2155 4599 30410
intro 30411
dne 30412
mp 2153 30407 30413
intro 30414
mp 2121 4599 4599
intro 30416
intro 30417
mp 2155 4599 30418
intro 30419
dne 30420
mp 2121 30415 30421
intro 30422
mp 2156 4599 4599
intro 30424
intro 30425
mp 2158 4599 30426
intro 30427
dne 30428
mp 2156 30423 30429
intro 30430
mp 2120 4599 4599
intro 30432
intro 30433
mp 2158 4599 30434
intro 30435
dne 30436
mp 2120 30431 30437
intro 30438
mp 2159 30439 4599
intro 30440
intro 30441
gen 30442
gen 30443
gen 30444
gen 30445
gen 30446
mp 2166 30305 30447
intro 30448
imp 2060 89
all 30450
imp 769 2236
all 30452
all 30453
imp 30454 847
imp 30455 89
imp 30456 89
imp 262 30457
imp 30458 89
imp 30459 89
all 30460
imp 30461 89
imp 30462 89
all 30463
imp 30464 89
imp 30465 89
all 30466
imp 30467 89
spec 1840 142 4599
spec 30468 5 30469
imp 3394 89
all 30471
imp 769 2819
all 30473
all 30474
imp 30475 847
imp 30476 89
imp 30477 89
imp 262 30478
imp 30479 89
imp 30480 89
all 30481
imp 30482 89
imp 30483 89
all 30484
imp 30485 89
imp 30486 89
all 30487
imp 30488 89
spec 1840 450 4599
spec 30489 142 30490
= 28375 450
imp 30492 89
all 30493
imp 30494 89
= 28375 2705
imp 30496 89
all 30497
imp 30498 89
* 28538 1
= 30500 163
imp 30501 89
all 30502
imp 30503 89
imp 30504 14788
imp 1086 30505
* 161 1
= 30507 2483
imp 30508 89
all 30509
imp 30510 89
imp 30511 1845
imp 1173 30512
all 30513
spec 2025 5 4599
spec 30514 598 30515
spec 30506 17 30516
subst 26351 19434 142 4599 26356
subst 7117 19434 0 26354 30518
mp 1410 4599 30519
intro 30520
mp 1268 30517 30521
= 30500 5
imp 30523 89
all 30524
imp 30525 89
subst 30526 142 19434 30518 4599
mp 30499 30522 30527
mp 21330 4599 30528
intro 30529
= 28375 5
imp 30531 89
all 30532
imp 30533 89
= 30500 17
imp 30535 89
all 30536
imp 30537 89
imp 1845 30526
imp 30538 30539
* 28702 1
= 30541 17
imp 30542 89
all 30543
imp 30544 89
= 30541 5
imp 30546 89
all 30547
imp 30548 89
imp 1845 30549
imp 30545 30550
all 30551
spec 1849 1851 4599
spec 30552 1 30553
spec 30540 142 30554
imp 14535 2236
all 30556
all 30557
s 28702
+ 30559 1
= 30560 14541
imp 30561 89
all 30562
imp 30563 89
+ 14546 28702
= 17 30565
imp 30566 89
all 30567
imp 30568 89
imp 30569 89
imp 30564 30570
imp 30571 89
imp 30572 89
imp 30558 30573
imp 30574 89
imp 30575 89
imp 262 30576
imp 30577 89
imp 30578 89
all 30579
imp 30580 89
imp 30581 89
all 30582
imp 30583 89
= 648 598
imp 30585 89
all 30586
imp 30587 89
= 184 1535
imp 30589 89
all 30590
imp 30591 89
imp 30592 2819
all 30593
all 30594
* 450 1418
s 30596
+ 30597 1
s 1404
* 30599 5
s 30600
= 30598 30601
imp 30602 89
all 30603
imp 30604 89
* 1 30601
+ 30606 30596
= 17 30607
imp 30608 89
all 30609
imp 30610 89
imp 30611 89
imp 30605 30612
imp 30613 89
imp 30614 89
imp 30595 30615
imp 30616 89
imp 30617 89
imp 262 30618
imp 30619 89
imp 30620 89
all 30621
imp 30622 89
imp 30623 89
all 30624
imp 30625 89
imp 21501 30526
imp 30626 30627
imp 20230 30628
= 4319 776
imp 30630 89
all 30631
imp 30632 89
imp 3430 14765
all 30634
all 30635
= 648 3436
imp 30637 89
all 30638
imp 30639 89
+ 3441 142
= 17 30641
imp 30642 89
all 30643
imp 30644 89
imp 30645 89
imp 30640 30646
imp 30647 89
imp 30648 89
imp 30636 30649
imp 30650 89
imp 30651 89
imp 262 30652
imp 30653 89
imp 30654 89
all 30655
imp 30656 89
imp 30657 89
all 30658
imp 30659 89
imp 6855 14765
all 30661
all 30662
imp 30663 6874
imp 30664 89
imp 30665 89
imp 262 30666
imp 30667 89
imp 30668 89
all 30669
imp 30670 89
imp 30671 89
all 30672
imp 30673 89
imp 30674 1845
imp 30660 30675
imp 30633 30676
all 30677
= 1405 127
imp 30679 89
all 30680
imp 30681 89
imp 15147 13313
all 30683
all 30684
= 648 15152
imp 30686 89
all 30687
imp 30688 89
+ 15157 142
= 17 30690
imp 30691 89
all 30692
imp 30693 89
imp 30694 89
imp 30689 30695
imp 30696 89
imp 30697 89
imp 30685 30698
imp 30699 89
imp 30700 89
imp 262 30701
imp 30702 89
imp 30703 89
all 30704
imp 30705 89
imp 30706 89
all 30707
imp 30708 89
imp 15278 1845
imp 30709 30710
imp 30682 30711
all 30712
all 30713
imp 13548 1997
imp 30715 89
imp 30716 89
imp 262 30717
imp 30718 89
imp 30719 89
all 30720
imp 30721 89
imp 30722 89
all 30723
imp 30724 89
imp 15404 1845
imp 30725 30726
imp 147 30727
all 30728
all 30729
all 30730
spec 2015 598 4599
spec 30731 384 30732
spec 30714 450 30733
spec 30678 1851 30734
spec 30629 1 30735
= 1412 142
imp 30737 89
all 30738
imp 30739 89
imp 30740 89
spec 29765 127 29766
mp 30741 30742 4599
mp 30588 30736 30743
imp 4131 1997
imp 30745 89
imp 30746 89
imp 262 30747
imp 30748 89
imp 30749 89
all 30750
imp 30751 89
imp 30752 89
all 30753
imp 30754 89
* 127 1418
s 30756
+ 30757 1
= 30758 30601
imp 30759 89
all 30760
imp 30761 89
+ 30606 30756
= 17 30763
imp 30764 89
all 30765
imp 30766 89
imp 30767 89
imp 30762 30768
imp 30769 89
imp 30770 89
imp 30595 30771
imp 30772 89
imp 30773 89
imp 262 30774
imp 30775 89
imp 30776 89
all 30777
imp 30778 89
imp 30779 89
all 30780
imp 30781 89
imp 2833 30782
imp 863 14765
all 30784
all 30785
* 127 1527
s 30787
+ 30788 1
= 30789 872
imp 30790 89
all 30791
imp 30792 89
+ 877 30787
= 17 30794
imp 30795 89
all 30796
imp 30797 89
imp 30798 89
imp 30793 30799
imp 30800 89
imp 30801 89
imp 30786 30802
imp 30803 89
imp 30804 89
imp 262 30805
imp 30806 89
imp 30807 89
all 30808
imp 30809 89
imp 30810 89
all 30811
imp 30812 89
imp 18781 30813
all 30814
spec 1015 598 4599
spec 30815 127 30816
spec 30783 5 30817
mp 30755 30818 4599
mp 30584 30744 30819
mp 3394 30820 4599
mp 30534 30555 30821
imp 21501 2685
spec 30823 1 4599
mp 3394 30824 4599
mp 454 30822 30825
mp 30495 30530 30826
intro 30827
imp 2833 2251
spec 30829 5 4599
mp 30755 30830 4599
mp 30306 30828 30831
mp 89 4599 30832
intro 30833
gen 30834
mp 30472 30491 30835
intro 30836
dne 30837
mp 89 4599 30838
intro 30839
gen 30840
mp 30451 30470 30841
intro 30842
dne 30843
intro 30844
dne 30845
intro 30846
mp 2102 4599 30847
imp 4142 89
all 30849
spec 30489 17 30490
imp 1845 1091
imp 28991 30852
all 30853
spec 1849 5 4599
spec 30854 1 30855
spec 1847 142 30856
imp 3383 1586
imp 30858 89
imp 30859 89
imp 262 30860
imp 30861 89
imp 30862 89
all 30863
imp 30864 89
imp 30865 89
all 30866
imp 30867 89
= 2797 450
imp 30869 89
all 30870
imp 30871 89
imp 21490 1551
imp 30873 89
imp 30874 89
imp 262 30875
imp 30876 89
imp 30877 89
all 30878
imp 30879 89
imp 30880 89
all 30881
imp 30882 89
imp 2833 1177
imp 30883 30884
imp 30872 30885
= 7328 598
imp 30887 89
all 30888
imp 30889 89
imp 30663 22766
imp 30891 89
imp 30892 89
imp 262 30893
imp 30894 89
imp 30895 89
all 30896
imp 30897 89
imp 30898 89
all 30899
imp 30900 89
imp 21620 1845
imp 30901 30902
imp 30890 30903
all 30904
= 9810 127
imp 30906 89
all 30907
imp 30908 89
imp 1668 13313
all 30910
all 30911
imp 30912 1688
imp 30913 89
imp 30914 89
imp 262 30915
imp 30916 89
imp 30917 89
all 30918
imp 30919 89
imp 30920 89
all 30921
imp 30922 89
imp 30923 30710
imp 30909 30924
all 30925
all 30926
spec 30731 450 30732
spec 30927 127 30928
spec 30905 5 30929
spec 30886 1 30930
mp 30740 30931 4599
mp 30868 30932 4599
mp 4142 30933 4599
mp 1845 30857 30934
spec 452 17 4599
spec 30829 1 4599
mp 4142 30937 4599
mp 2137 30936 30938
intro 30939
mp 454 30935 30940
mp 27848 4599 30941
intro 30942
gen 30943
mp 30850 30851 30944
intro 30945
dne 30946
intro 30947
gen 30948
intro 30949
mp 2103 30848 30950
intro 30951
intro 30952
intro 30953
intro 30954
intro 30955
gen 30956
gen 30957
gen 30958
gen 30959
gen 30960
mp 2115 30449 30961
intro 30962
spec 341 1 4599
= 142 208
imp 30965 89
all 30966
spec 213 127 4599
mp 1173 30968 4599
= 163 17
* 163 208
= 30971 235
* 161 208
* 127 208
= 30973 30974
= 161 127
imp 30975 30976
* 1946 208
= 30978 236
= 1946 5
imp 30979 30980
all 30981
spec 244 163 4599
spec 30982 17 30983
spec 30977 1 30984
= 30507 339
* 161 450
= 30987 1
* 2898 17
= 30989 1
= 2063 19724
spec 66 142 4599
spec 30991 17 30992
subst 30990 161 2700 30993 4599
= 1 30989
* 26180 17
= 30996 1
* 142 2695
= 30998 1
* 19444 142
spec 25495 142 25496
= 30987 19724
spec 19950 5 19951
refl 26407
law 31004
subst 31002 163 19444 31003 31005
= 1 30987
* 142 70
= 30507 31008
spec 25482 5 25483
spec 31009 142 31010
subst 31007 26407 26398 31011 31005
subst 30999 26407 31000 31006 31012
subst 30999 31000 25434 31001 31013
* 142 26245
= 31015 1087
spec 30991 5 30992
refl 26421
law 31018
subst 31016 2483 19438 31017 31019
* 26180 1
* 142 2063
= 31021 31022
spec 25482 142 25483
spec 31023 5 31024
subst 30997 26421 26398 31020 31025
subst 30997 26398 25434 31014 31026
= 30989 2136
spec 30991 127 30992
refl 26381
law 31030
subst 31028 2577 18356 31029 31031
subst 30990 26395 25434 31027 31032
subst 30995 26381 25434 31033 31031
subst 30988 31000 25434 31001 31006
subst 30988 25434 26381 31034 31035
subst 30988 26381 2700 30994 31036
subst 30986 142 208 4599 31037
mp 30972 30985 31038
mp 30970 4599 31039
intro 31040
gen 31041
mp 30967 30969 31042
intro 31043
dne 31044
mp 1842 30964 31045
intro 31046
mp 343 4599 31047
intro 31048
gen 31049
mp 2020 4599 31050
intro 31051
dne 31052
intro 31053
intro 31054
gen 31055
gen 31056
gen 31057
mp 2026 30963 31058
intro 31059
spec 30489 1 30490
= 1428 1762
imp 31062 89
all 31063
imp 31064 89
+ 1767 450
= 17 31066
imp 31067 89
all 31068
imp 31069 89
imp 31070 89
imp 31065 31071
imp 31072 89
imp 31073 89
imp 2239 31074
imp 31075 89
imp 31076 89
imp 262 31077
imp 31078 89
imp 31079 89
all 31080
imp 31081 89
imp 31082 89
all 31083
imp 31084 89
= 25293 1762
imp 31086 89
all 31087
imp 31088 89
+ 1767 25291
= 17 31090
imp 31091 89
all 31092
imp 31093 89
imp 31094 89
imp 31089 31095
imp 31096 89
imp 31097 89
imp 2239 31098
imp 31099 89
imp 31100 89
imp 262 31101
imp 31102 89
imp 31103 89
all 31104
imp 31105 89
imp 31106 89
all 31107
imp 31108 89
* 605 142
s 31110
+ 31111 1
= 31112 1572
imp 31113 89
all 31114
imp 31115 89
+ 1577 31110
= 17 31117
imp 31118 89
all 31119
imp 31120 89
imp 31121 89
imp 31116 31122
imp 31123 89
imp 31124 89
imp 3991 31125
imp 31126 89
imp 31127 89
imp 262 31128
imp 31129 89
imp 31130 89
all 31131
imp 31132 89
imp 31133 89
all 31134
imp 31135 89
imp 4002 28946
imp 31136 31137
imp 19505 21951
imp 31139 89
imp 31140 89
imp 262 31141
imp 31142 89
imp 31143 89
all 31144
imp 31145 89
imp 31146 89
all 31147
imp 31148 89
imp 19516 119
imp 31149 31150
all 31151
imp 15267 1387
imp 31153 89
imp 31154 89
imp 262 31155
imp 31156 89
imp 31157 89
all 31158
imp 31159 89
imp 31160 89
all 31161
imp 31162 89
imp 15278 119
imp 31163 31164
all 31165
all 31166
spec 1922 598 4599
spec 31167 142 31168
spec 31152 339 31169
spec 31138 17 31170
imp 597 2819
all 31172
all 31173
s 27461
= 31112 31175
imp 31176 89
all 31177
imp 31178 89
* 1 31175
+ 31180 31110
= 17 31181
imp 31182 89
all 31183
imp 31184 89
imp 31185 89
imp 31179 31186
imp 31187 89
imp 31188 89
imp 31174 31189
imp 31190 89
imp 31191 89
imp 262 31192
imp 31193 89
imp 31194 89
all 31195
imp 31196 89
imp 31197 89
all 31198
imp 31199 89
+ 1527 605
= 184 31201
imp 31202 89
all 31203
imp 31204 89
imp 31205 2819
all 31206
all 31207
s 28184
+ 31209 1
+ 809 450
s 31211
* 31212 5
s 31213
= 31210 31214
imp 31215 89
all 31216
imp 31217 89
* 1 31214
+ 31219 28184
= 17 31220
imp 31221 89
all 31222
imp 31223 89
imp 31224 89
imp 31218 31225
imp 31226 89
imp 31227 89
imp 31208 31228
imp 31229 89
imp 31230 89
imp 262 31231
imp 31232 89
imp 31233 89
all 31234
imp 31235 89
imp 31236 89
all 31237
imp 31238 89
imp 3033 31239
imp 19370 14765
all 31241
all 31242
s 3325
+ 31244 1
= 31245 19377
imp 31246 89
all 31247
imp 31248 89
+ 19382 3325
= 17 31250
imp 31251 89
all 31252
imp 31253 89
imp 31254 89
imp 31249 31255
imp 31256 89
imp 31257 89
imp 31243 31258
imp 31259 89
imp 31260 89
imp 262 31261
imp 31262 89
imp 31263 89
all 31264
imp 31265 89
imp 31266 89
all 31267
imp 31268 89
imp 18781 31269
all 31270
= 4319 1572
imp 31272 89
all 31273
imp 31274 89
+ 1577 598
= 17 31276
imp 31277 89
all 31278
imp 31279 89
imp 31280 89
imp 31275 31281
imp 31282 89
imp 31283 89
imp 3383 31284
imp 31285 89
imp 31286 89
imp 262 31287
imp 31288 89
imp 31289 89
all 31290
imp 31291 89
imp 31292 89
all 31293
imp 31294 89
imp 25335 13313
all 31296
all 31297
imp 31298 25356
imp 31299 89
imp 31300 89
imp 262 31301
imp 31302 89
imp 31303 89
all 31304
imp 31305 89
imp 31306 89
all 31307
imp 31308 89
imp 18860 31309
all 31310
all 31311
imp 21501 31312
spec 19425 450 19426
spec 31313 127 31314
mp 31295 31315 4599
spec 31271 5 31316
spec 31240 1 31317
mp 30465 31318 4599
subst 31200 561 142 4599 31319
mp 31109 31171 31320
mp 31085 31321 4599
= 339 339
= 1087 2483
imp 31324 89
spec 31325 1 4599
mp 31323 31326 26308
intro 31327
subst 2067 339 17 31322 31328
mp 2509 4599 31329
intro 31330
gen 31331
mp 30467 31061 31332
intro 31333
dne 31334
mp 343 4599 31335
intro 31336
gen 31337
mp 146 4599 31338
intro 31339
dne 31340
intro 31341
intro 31342
intro 31343
gen 31344
gen 31345
gen 31346
gen 31347
gen 31348
mp 2016 31060 31349
intro 31350
+ 776 859
= 184 31352
imp 31353 89
all 31354
imp 31355 89
imp 31356 1044
all 31357
all 31358
+ 598 647
s 31360
* 31361 5
s 31362
= 1948 31363
imp 31364 89
all 31365
imp 31366 89
* 1 31363
+ 31368 1946
= 17 31369
imp 31370 89
all 31371
imp 31372 89
imp 31373 89
imp 31367 31374
imp 31375 89
imp 31376 89
imp 31359 31377
imp 31378 89
imp 31379 89
imp 262 31380
imp 31381 89
imp 31382 89
all 31383
imp 31384 89
imp 31385 89
all 31386
imp 31387 89
imp 19723 31388
all 31389
imp 1979 31390
all 31391
imp 21427 1312
imp 31393 89
imp 31394 89
imp 262 31395
imp 31396 89
imp 31397 89
all 31398
imp 31399 89
imp 31400 89
all 31401
imp 31402 89
= 184 17762
imp 31404 89
all 31405
imp 31406 89
imp 31407 1147
all 31408
all 31409
* 15713 5
s 31411
= 19301 31412
imp 31413 89
all 31414
imp 31415 89
* 1 31412
+ 31417 2577
= 17 31418
imp 31419 89
all 31420
imp 31421 89
imp 31422 89
imp 31416 31423
imp 31424 89
imp 31425 89
imp 31410 31426
imp 31427 89
imp 31428 89
imp 262 31429
imp 31430 89
imp 31431 89
all 31432
imp 31433 89
imp 31434 89
all 31435
imp 31436 89
imp 31403 31437
all 31438
ind 1979
= 184 9807
imp 31441 89
all 31442
imp 31443 89
imp 31444 1044
all 31445
all 31446
* 15715 5
s 31448
= 751 31449
imp 31450 89
all 31451
imp 31452 89
* 1 31449
+ 31454 127
= 17 31455
imp 31456 89
all 31457
imp 31458 89
imp 31459 89
imp 31453 31460
imp 31461 89
imp 31462 89
imp 31447 31463
imp 31464 89
imp 31465 89
imp 262 31466
imp 31467 89
imp 31468 89
all 31469
imp 31470 89
imp 31471 89
all 31472
imp 31473 89
= 1 69
imp 21269 1116
spec 1882 127 4599
spec 31476 1 31477
mp 31403 31478 4599
subst 4079 1 51 31479 8179
spec 53 5 4599
subst 26514 51 1 31480 31481
refl 59
law 31483
subst 31475 59 5 31482 31484
imp 597 1044
all 31486
all 31487
= 1428 31175
imp 31489 89
all 31490
imp 31491 89
+ 31180 450
= 17 31493
imp 31494 89
all 31495
imp 31496 89
imp 31497 89
imp 31492 31498
imp 31499 89
imp 31500 89
imp 31488 31501
imp 31502 89
imp 31503 89
imp 262 31504
imp 31505 89
imp 31506 89
all 31507
imp 31508 89
imp 31509 89
all 31510
imp 31511 89
= 1 17790
refl 17788
law 31514
subst 31513 17788 17 17794 31515
subst 31512 17 17788 31516 4599
subst 31474 5 59 31485 31517
intro 31518
gen 31519
mp 31439 31440 31520
imp 19671 2046
all 31522
all 31523
imp 31524 19690
imp 31525 89
imp 31526 89
imp 262 31527
imp 31528 89
imp 31529 89
all 31530
imp 31531 89
imp 31532 89
all 31533
imp 31534 89
= 5 18718
imp 31536 89
imp 4142 31537
imp 31538 89
imp 31539 89
all 31540
imp 31541 89
imp 31535 31542
imp 863 2236
all 31544
all 31545
imp 31546 1338
imp 31547 89
imp 31548 89
imp 262 31549
imp 31550 89
imp 31551 89
all 31552
imp 31553 89
imp 31554 89
all 31555
imp 31556 89
= 5 17607
imp 31558 89
imp 3033 31559
imp 31560 89
imp 31561 89
all 31562
imp 31563 89
imp 31557 31564
all 31565
spec 1905 142 4599
spec 31566 5 31567
spec 31543 1 31568
mp 19723 31569 4599
+ 809 1404
= 184 31571
imp 31572 89
all 31573
imp 31574 89
imp 31575 2046
all 31576
all 31577
s 9669
+ 31579 1
+ 605 649
s 31581
* 31582 5
s 31583
= 31580 31584
imp 31585 89
all 31586
imp 31587 89
* 1 31584
+ 31589 9669
= 17 31590
imp 31591 89
all 31592
imp 31593 89
imp 31594 89
imp 31588 31595
imp 31596 89
imp 31597 89
imp 31578 31598
imp 31599 89
imp 31600 89
imp 262 31601
imp 31602 89
imp 31603 89
all 31604
imp 31605 89
imp 31606 89
all 31607
imp 31608 89
+ 1418 1570
= 184 31610
imp 31611 89
all 31612
imp 31613 89
imp 31614 2236
all 31615
all 31616
s 31352
* 31618 5
s 31619
= 751 31620
imp 31621 89
all 31622
imp 31623 89
* 1 31620
+ 31625 127
= 17 31626
imp 31627 89
all 31628
imp 31629 89
imp 31630 89
imp 31624 31631
imp 31632 89
imp 31633 89
imp 31617 31634
imp 31635 89
imp 31636 89
imp 262 31637
imp 31638 89
imp 31639 89
all 31640
imp 31641 89
imp 31642 89
all 31643
imp 31644 89
* 339 450
* 2483 598
= 31647 1
* 127 19724
* 142 1851
= 31650 1087
subst 1118 5 19724 4599 10506
refl 31649
law 31653
subst 31651 19724 5 31652 31654
* 1 986
= 1 31650
= 31650 1
* 1895 450
spec 25465 450 25466
= 31647 18718
refl 31646
law 31662
subst 31661 339 1895 25471 31663
= 1 31647
spec 25478 450 25484
subst 31665 31646 31649 31666 31663
subst 31658 31646 31659 31664 31667
subst 31658 31659 31656 31660 31668
subst 31657 31649 31656 31669 31654
subst 31648 31659 31656 31660 31664
subst 31648 31656 31649 31670 31671
subst 31648 31649 163 31655 31672
imp 597 2236
all 31674
all 31675
* 31110 809
s 31677
+ 31678 1
= 31679 31175
imp 31680 89
all 31681
imp 31682 89
+ 31180 31677
= 17 31684
imp 31685 89
all 31686
imp 31687 89
imp 31688 89
imp 31683 31689
imp 31690 89
imp 31691 89
imp 31676 31692
imp 31693 89
imp 31694 89
imp 262 31695
imp 31696 89
imp 31697 89
all 31698
imp 31699 89
imp 31700 89
all 31701
imp 31702 89
s 148
+ 142 183
s 1525
= 31706 1
+ 51 13415
+ 450 384
= 1 31709
= 31709 1
+ 142 17623
+ 450 17074
= 31713 1
+ 51 148
+ 51 1525
= 31716 317
refl 31715
law 31718
subst 31717 148 13415 21482 31719
spec 17086 17 17092
subst 31714 31715 31708 31720 31721
= 31709 1620
refl 31705
law 31724
subst 31723 183 17623 17804 31725
subst 31711 31712 31708 31722 31726
subst 31710 31705 31708 31727 31725
+ 13415 51
+ 127 450
+ 31730 51
= 31731 1
+ 17 17036
spec 17820 142 17826
+ 17 17025
+ 127 15705
= 31736 128
refl 31735
law 31738
subst 31737 17025 17036 17052 31739
+ 31730 1
+ 127 1620
= 31741 31742
spec 17874 142 17875
spec 31743 51 31744
subst 31732 31735 31733 31740 31745
subst 31732 31733 31708 31734 31746
s 13415
= 1 31731
+ 13415 0
s 31750
+ 31730 0
s 31752
= 31753 208
add0 13415
law 31755
refl 31751
law 31757
subst 31754 31750 13415 31756 31758
addS 13415 0
law 31760
subst 31732 31751 31748 31759 31761
refl 31729
law 31763
subst 31749 31729 31748 31762 31764
= 31706 208
refl 31704
law 31767
subst 31766 148 13415 21482 31768
subst 31707 31748 31729 31765 31769
subst 31707 31729 31708 31747 31770
subst 31707 31708 31705 31728 31771
imp 3741 2046
all 31773
all 31774
= 25293 3748
imp 31776 89
all 31777
imp 31778 89
+ 3753 25291
= 17 31780
imp 31781 89
all 31782
imp 31783 89
imp 31784 89
imp 31779 31785
imp 31786 89
imp 31787 89
imp 31775 31788
imp 31789 89
imp 31790 89
imp 262 31791
imp 31792 89
imp 31793 89
all 31794
imp 31795 89
imp 31796 89
all 31797
imp 31798 89
imp 19124 2236
all 31800
all 31801
imp 31802 19144
imp 31803 89
imp 31804 89
imp 262 31805
imp 31806 89
imp 31807 89
all 31808
imp 31809 89
imp 31810 89
all 31811
imp 31812 89
s 19120
= 184 31814
imp 31815 89
all 31816
imp 31817 89
imp 31818 2236
all 31819
all 31820
s 22215
+ 31822 1
s 19128
* 31824 5
s 31825
= 31823 31826
imp 31827 89
all 31828
imp 31829 89
* 1 31826
+ 31831 22215
= 17 31832
imp 31833 89
all 31834
imp 31835 89
imp 31836 89
imp 31830 31837
imp 31838 89
imp 31839 89
imp 31821 31840
imp 31841 89
imp 31842 89
imp 262 31843
imp 31844 89
imp 31845 89
all 31846
imp 31847 89
imp 31848 89
all 31849
imp 31850 89
imp 31813 31851
imp 863 2819
all 31853
all 31854
= 30758 872
imp 31856 89
all 31857
imp 31858 89
+ 877 30756
= 17 31860
imp 31861 89
all 31862
imp 31863 89
imp 31864 89
imp 31859 31865
imp 31866 89
imp 31867 89
imp 31855 31868
imp 31869 89
imp 31870 89
imp 262 31871
imp 31872 89
imp 31873 89
all 31874
imp 31875 89
imp 31876 89
all 31877
imp 31878 89
imp 30486 31879
all 31880
spec 1015 450 4599
spec 31881 148 31882
spec 31852 339 31883
= 31210 19130
imp 31885 89
all 31886
imp 31887 89
+ 19135 28184
= 17 31889
imp 31890 89
all 31891
imp 31892 89
imp 31893 89
imp 31888 31894
imp 31895 89
imp 31896 89
imp 31802 31897
imp 31898 89
imp 31899 89
imp 262 31900
imp 31901 89
imp 31902 89
all 31903
imp 31904 89
imp 31905 89
all 31906
imp 31907 89
imp 4142 31908
spec 31909 1 4599
mp 2060 31910 4599
mp 31799 31884 31911
subst 31703 31704 31705 31772 31912
subst 31645 31646 163 31673 31913
intro 31914
mp 19725 4599 4599
intro 31916
intro 31917
mp 19727 4599 31918
intro 31919
dne 31920
mp 19725 31915 31921
intro 31922
mp 2060 4599 4599
intro 31924
intro 31925
mp 19727 4599 31926
intro 31927
dne 31928
mp 2060 31923 31929
intro 31930
mp 19728 31931 4599
mp 31609 4599 31932
intro 31933
gen 31934
mp 19730 31570 31935
intro 31936
dne 31937
intro 31938
gen 31939
intro 31940
gen 31941
mp 31392 31521 31942
intro 31943
gen 31944
gen 31945
gen 31946
mp 1984 31351 31947
intro 31948
= 648 19676
imp 31950 89
all 31951
imp 31952 89
+ 19681 142
= 17 31954
imp 31955 89
all 31956
imp 31957 89
imp 31958 89
imp 31953 31959
imp 31960 89
imp 31961 89
imp 19674 31962
imp 31963 89
imp 31964 89
imp 262 31965
imp 31966 89
imp 31967 89
all 31968
imp 31969 89
imp 31970 89
all 31971
imp 31972 89
imp 19701 119
imp 31973 31974
all 31975
all 31976
imp 1921 31977
all 31978
imp 19646 12957
imp 31980 89
imp 31981 89
imp 262 31982
imp 31983 89
imp 31984 89
all 31985
imp 31986 89
imp 31987 89
all 31988
imp 31989 89
imp 19657 119
imp 31990 31991
all 31992
all 31993
ind 1921
imp 31403 1116
spec 1882 17 4599
spec 31996 1 31997
mp 19657 31998 4599
subst 4079 1 51 31999 8179
spec 31996 5 31997
mp 31990 32001 4599
subst 2592 51 1 32000 32002
intro 32003
intro 32004
gen 32005
gen 32006
mp 31994 31995 32007
= 17 3734
imp 32009 89
imp 1260 32010
imp 32011 89
imp 32012 89
all 32013
imp 14535 1044
all 32015
all 32016
imp 32017 14555
imp 32018 89
imp 32019 89
imp 262 32020
imp 32021 89
imp 32022 89
all 32023
imp 32024 89
imp 32025 89
all 32026
imp 32027 89
imp 2095 19726
imp 32029 89
imp 32030 89
all 32031
imp 32032 89
imp 32028 32033
imp 863 2046
all 32035
all 32036
imp 32037 1338
imp 32038 89
imp 32039 89
imp 262 32040
imp 32041 89
imp 32042 89
all 32043
imp 32044 89
imp 32045 89
all 32046
imp 32047 89
imp 2295 31537
imp 32049 89
imp 32050 89
all 32051
imp 32052 89
imp 32048 32053
all 32054
spec 1905 127 4599
spec 32055 17 32056
spec 32034 5 32057
mp 31973 32058 4599
= 17 19724
imp 32060 89
imp 2095 32061
imp 32062 89
imp 32063 89
all 32064
= 648 14541
imp 32066 89
all 32067
imp 32068 89
+ 14546 142
= 17 32070
imp 32071 89
all 32072
imp 32073 89
imp 32074 89
imp 32069 32075
imp 32076 89
imp 32077 89
imp 32017 32078
imp 32079 89
imp 32080 89
imp 262 32081
imp 32082 89
imp 32083 89
all 32084
imp 32085 89
imp 32086 89
all 32087
imp 32088 89
imp 30592 2046
all 32090
all 32091
= 751 30601
imp 32093 89
all 32094
imp 32095 89
+ 30606 127
= 17 32097
imp 32098 89
all 32099
imp 32100 89
imp 32101 89
imp 32096 32102
imp 32103 89
imp 32104 89
imp 32092 32105
imp 32106 89
imp 32107 89
imp 262 32108
imp 32109 89
imp 32110 89
all 32111
imp 32112 89
imp 32113 89
all 32114
imp 32115 89
imp 3394 31537
imp 32117 89
imp 32118 89
all 32119
imp 32120 89
imp 32116 32121
spec 31566 127 31567
spec 32122 5 32123
mp 32089 32124 4599
= 17615 1
mp 32060 4599 4599
intro 32127
intro 32128
mp 32062 4599 32129
intro 32130
dne 32131
subst 1238 17 19724 32132 8567
= 17615 18718
imp 2071 1776
imp 32135 89
imp 32136 89
imp 262 32137
imp 32138 89
imp 32139 89
all 32140
imp 32141 89
imp 32142 89
all 32143
imp 32144 89
imp 3383 1742
imp 32146 89
imp 32147 89
imp 262 32148
imp 32149 89
imp 32150 89
all 32151
imp 32152 89
imp 32153 89
all 32154
imp 32155 89
imp 3394 2592
imp 32156 32157
imp 21490 21951
imp 32159 89
imp 32160 89
imp 262 32161
imp 32162 89
imp 32163 89
all 32164
imp 32165 89
imp 32166 89
all 32167
imp 32168 89
imp 21501 119
imp 32169 32170
all 32171
spec 32172 5 4599
spec 32158 1 32173
= 127 905
imp 32175 89
imp 32145 32176
mp 32145 4599 4599
intro 32178
intro 32179
mp 32177 4599 32180
intro 32181
dne 32182
mp 32145 32174 32183
mp 2095 4599 4599
intro 32185
intro 32186
mp 32062 4599 32187
intro 32188
dne 32189
mp 2095 32184 32190
subst 32134 5 1 32191 19261
subst 32126 19724 17 32133 32192
mp 32175 4599 4599
intro 32194
intro 32195
mp 32177 4599 32196
intro 32197
dne 32198
subst 13417 905 17 32193 32199
mp 20128 4599 32200
intro 32201
gen 32202
mp 32065 32125 32203
intro 32204
dne 32205
mp 37 4599 32206
intro 32207
gen 32208
mp 32014 32059 32209
intro 32210
dne 32211
intro 32212
intro 32213
gen 32214
gen 32215
intro 32216
gen 32217
mp 31979 32008 32218
gen 32219
mp 1923 31949 32220
intro 32221
imp 32014 89
= 127 19724
imp 32224 89
imp 2095 32225
imp 32226 89
imp 32227 89
all 32228
imp 32229 89
* 649 17
s 32231
= 7 32232
imp 32233 89
all 32234
imp 32235 89
* 1 32232
+ 32237 5
= 127 32238
imp 32239 89
all 32240
imp 32241 89
imp 32242 89
imp 32236 32243
imp 32244 89
imp 32245 89
all 32246
= 450 274
imp 32248 89
all 32249
imp 32250 89
imp 32251 89
imp 272 32252
imp 32253 89
imp 32254 89
all 32255
imp 32256 89
all 32257
spec 421 5 4599
spec 32258 1 32259
spec 419 127 32260
= 142 18718
imp 32262 89
imp 3394 32263
imp 32264 89
imp 32265 89
all 32266
imp 32267 89
spec 32266 1 4599
= 142 255
imp 32270 89
all 32271
imp 32272 89
imp 32273 89
imp 253 32274
imp 32275 89
= 598 274
imp 32277 89
all 32278
imp 32279 89
imp 32280 89
imp 272 32281
imp 32282 89
= 598 1036
imp 32284 89
all 32285
imp 32286 89
imp 32287 89
imp 1035 32288
imp 32289 89
imp 32283 32290
imp 1207 32291
all 32292
all 32293
= 184 1212
imp 32295 89
all 32296
imp 32297 89
+ 1217 17
= 142 32299
imp 32300 89
all 32301
imp 32302 89
imp 32303 89
imp 32298 32304
imp 32305 89
imp 32306 89
imp 32294 32307
imp 32308 89
imp 32309 89
imp 32276 32310
imp 32311 89
imp 32312 89
all 32313
imp 32314 89
spec 2093 17 4599
s 21439
= 247 32317
imp 32318 89
all 32319
imp 32320 89
* 1 32317
+ 32322 51
= 127 32323
imp 32324 89
all 32325
imp 32326 89
imp 32327 89
imp 32321 32328
imp 32329 89
* 285 142
s 32331
= 1134 32332
imp 32333 89
all 32334
imp 32335 89
* 1 32332
+ 32337 1132
= 450 32338
imp 32339 89
all 32340
imp 32341 89
imp 32342 89
imp 32336 32343
imp 32344 89
imp 833 32345
imp 1028 32346
all 32347
all 32348
imp 32349 32246
imp 32350 89
imp 32351 89
imp 32330 32352
imp 32353 89
spec 32313 5 4599
mp 32330 4599 4599
= 751 1570
imp 32357 89
all 32358
imp 32359 89
= 7 470
imp 32361 89
all 32362
imp 32363 89
* 1 470
+ 32365 5
= 598 32366
imp 32367 89
all 32368
imp 32369 89
imp 32370 89
imp 32364 32371
imp 32372 89
s 384
* 32374 450
s 32375
= 1031 32376
imp 32377 89
all 32378
imp 32379 89
* 1 32376
+ 32381 1029
= 598 32382
imp 32383 89
all 32384
imp 32385 89
imp 32386 89
imp 32380 32387
imp 32388 89
imp 32373 32389
imp 32360 32390
* 285 598
s 32392
= 2033 32393
imp 32394 89
all 32395
imp 32396 89
* 1 32393
+ 32398 2031
= 605 32399
imp 32400 89
all 32401
imp 32402 89
imp 32403 89
imp 32397 32404
imp 32405 89
imp 614 32406
imp 30592 32407
all 32408
spec 32409 5 4599
spec 32391 1 32410
= 2797 1404
imp 32412 89
all 32413
imp 32414 89
imp 19188 21058
imp 4335 32416
= 648 17
imp 32418 89
all 32419
imp 32420 89
imp 123 16849
imp 32421 32422
all 32423
spec 140 6 4599
spec 32424 598 32425
spec 32417 859 32426
mp 1028 32427 4599
spec 117 598 4599
mp 32415 32428 32429
mp 19671 32411 32430
mp 833 32431 4599
intro 32432
intro 32433
gen 32434
gen 32435
mp 32349 4599 32436
mp 32245 32437 4599
intro 32438
mp 32351 32356 32439
intro 32440
mp 32354 32355 32441
intro 32442
mp 32315 32316 32443
intro 32444
mp 2095 4599 32445
* 4361 17
s 32447
= 1853 32448
imp 32449 89
all 32450
imp 32451 89
* 1 32448
+ 32453 1851
= 127 32454
imp 32455 89
all 32456
imp 32457 89
imp 32458 89
imp 32452 32459
imp 32460 89
= 648 32448
imp 32462 89
all 32463
imp 32464 89
+ 32453 142
= 127 32466
imp 32467 89
all 32468
imp 32469 89
imp 32470 89
imp 32465 32471
imp 32472 89
* 14539 127
s 32474
= 1428 32475
imp 32476 89
all 32477
imp 32478 89
* 1 32475
+ 32480 450
= 142 32481
imp 32482 89
all 32483
imp 32484 89
imp 32485 89
imp 32479 32486
imp 32487 89
= 7 32475
imp 32489 89
all 32490
imp 32491 89
+ 32480 5
= 142 32493
imp 32494 89
all 32495
imp 32496 89
imp 32497 89
imp 32492 32498
imp 32499 89
imp 32500 13417
imp 32488 32501
* 30599 142
s 32503
= 184 32504
imp 32505 89
all 32506
imp 32507 89
* 1 32504
+ 32509 17
= 450 32510
imp 32511 89
all 32512
imp 32513 89
imp 32514 89
imp 32508 32515
imp 32516 89
= 7 32504
imp 32518 89
all 32519
imp 32520 89
+ 32509 5
= 450 32522
imp 32523 89
all 32524
imp 32525 89
imp 32526 89
imp 32521 32527
imp 32528 89
imp 32529 119
imp 32517 32530
all 32531
= 184 470
imp 32533 89
all 32534
imp 32535 89
+ 32365 17
= 598 32537
imp 32538 89
all 32539
imp 32540 89
imp 32541 89
imp 32536 32542
imp 32543 89
imp 32373 119
imp 32544 32545
all 32546
all 32547
= 605 548
imp 32549 89
all 32550
imp 32551 89
imp 32552 89
imp 546 32553
imp 32554 89
= 605 703
imp 32556 89
all 32557
imp 32558 89
imp 32559 89
imp 702 32560
imp 32561 89
imp 32562 119
imp 32555 32563
all 32564
all 32565
all 32566
spec 716 17 4599
spec 32567 5 32568
spec 32548 647 32569
spec 32532 127 32570
spec 32502 19724 32571
mp 32473 32572 4599
* 859 127
s 32574
= 7 32575
imp 32576 89
all 32577
imp 32578 89
* 1 32575
+ 32580 5
= 142 32581
imp 32582 89
all 32583
imp 32584 89
imp 32585 89
imp 32579 32586
imp 32587 89
= 955 32475
imp 32589 89
all 32590
imp 32591 89
+ 32480 953
= 142 32593
imp 32594 89
all 32595
imp 32596 89
imp 32597 89
imp 32592 32598
imp 32599 89
imp 32588 32600
imp 20238 32601
imp 19671 32346
all 32603
spec 32604 142 4599
spec 32602 1 32605
mp 20234 32606 20259
mp 32245 32607 4599
mp 32461 32573 32608
mp 32224 32446 32609
intro 32610
mp 32227 32269 32611
intro 32612
mp 32268 4599 32613
intro 32614
gen 32615
mp 32247 32261 32616
intro 32617
dne 32618
intro 32619
mp 1337 4599 4599
intro 32621
intro 32622
mp 1884 4599 32623
intro 32624
dne 32625
mp 1337 32620 32626
intro 32627
mp 985 4599 4599
intro 32629
intro 32630
mp 1884 4599 32631
intro 32632
dne 32633
mp 985 32628 32634
intro 32635
mp 1885 4599 4599
intro 32637
intro 32638
mp 1887 4599 32639
intro 32640
dne 32641
mp 1885 32636 32642
intro 32643
mp 262 4599 4599
intro 32645
intro 32646
mp 1887 4599 32647
intro 32648
dne 32649
mp 262 32644 32650
intro 32651
mp 1888 32652 4599
mp 32230 4599 32653
intro 32654
gen 32655
mp 1890 4599 32656
intro 32657
dne 32658
mp 32223 4599 32659
intro 32660
gen 32661
mp 1893 4599 32662
intro 32663
dne 32664
intro 32665
gen 32666
gen 32667
gen 32668
mp 1906 32222 32669
intro 32670
= 5 51
= 17 51
= 648 32317
imp 32674 89
all 32675
imp 32676 89
+ 32322 142
= 127 32678
imp 32679 89
all 32680
imp 32681 89
imp 32682 89
imp 32677 32683
imp 32684 89
= 7 32317
imp 32686 89
all 32687
imp 32688 89
+ 32322 5
= 127 32690
imp 32691 89
all 32692
imp 32693 89
imp 32694 89
imp 32689 32695
imp 32696 89
imp 32697 10286
imp 32685 32698
= 184 4278
imp 32700 89
all 32701
imp 32702 89
+ 4283 17
= 142 32704
imp 32705 89
all 32706
imp 32707 89
imp 32708 89
imp 32703 32709
imp 32710 89
= 7 4278
imp 32712 89
all 32713
imp 32714 89
+ 4283 5
= 142 32716
imp 32717 89
all 32718
imp 32719 89
imp 32720 89
imp 32715 32721
imp 32722 89
imp 32723 119
imp 32711 32724
all 32725
= 598 548
imp 32727 89
all 32728
imp 32729 89
imp 32730 89
imp 546 32731
imp 32732 89
= 598 703
imp 32734 89
all 32735
imp 32736 89
imp 32737 89
imp 702 32738
imp 32739 89
imp 32740 119
imp 32733 32741
all 32742
all 32743
all 32744
spec 716 5 4599
spec 32745 1 32746
spec 714 0 32747
spec 32726 17 32748
spec 32699 51 32749
mp 1311 32750 4599
mp 262 32751 4599
intro 32752
mp 1311 4599 4599
intro 32754
intro 32755
mp 1870 4599 32756
intro 32757
dne 32758
mp 1311 32753 32759
intro 32760
mp 1869 4599 4599
intro 32762
intro 32763
mp 1870 4599 32764
intro 32765
dne 32766
mp 1869 32761 32767
intro 32768
mp 1871 4599 4599
intro 32770
intro 32771
mp 1873 4599 32772
intro 32773
dne 32774
mp 1871 32769 32775
intro 32776
mp 1873 4599 32647
intro 32778
dne 32779
mp 262 32777 32780
intro 32781
mp 1874 32782 4599
mp 32673 4599 32783
intro 32784
gen 32785
mp 1876 4599 32786
intro 32787
dne 32788
mp 32672 4599 32789
intro 32790
gen 32791
mp 1879 4599 32792
intro 32793
dne 32794
intro 32795
gen 32796
gen 32797
mp 1883 32671 32798
intro 32799
= 25477 17
spec 29014 59 4599
* 450 69
= 32803 1
* 26245 5
= 32805 1
= 32805 64
refl 25476
law 32808
subst 32807 2483 127 4599 32809
subst 32806 339 17 4599 32810
= 1 32805
* 450 70
= 26246 32813
* 26254 1
* 598 59
= 32815 32816
all 32817
spec 86 142 4599
spec 32818 5 32819
spec 32814 1 32820
subst 32812 25476 25477 32821 32809
subst 32804 25476 17 32811 32822
mp 32801 32802 32823
intro 32824
mp 29016 4599 32825
intro 32826
gen 32827
mp 342 4599 32828
intro 32829
dne 32830
mp 28991 4599 32831
intro 32832
gen 32833
mp 342 4599 32834
intro 32835
dne 32836
intro 32837
intro 32838
gen 32839
gen 32840
gen 32841
mp 1850 32800 32842
intro 32843
imp 1894 89
all 32845
imp 32846 89
imp 1839 32847
all 32848
imp 1880 89
all 32850
imp 32851 89
ind 1839
spec 32850 51 4599
mp 934 32854 18387
intro 32855
mp 32852 32853 32856
imp 19701 89
all 32858
imp 32859 89
spec 32858 2136 4599
s 18149
+ 32862 1
= 32863 19676
imp 32864 89
all 32865
imp 32866 89
+ 19681 18149
= 17 32868
imp 32869 89
all 32870
imp 32871 89
imp 32872 89
imp 32867 32873
imp 32874 89
imp 32875 89
imp 19674 32876
imp 32877 89
imp 32878 89
imp 262 32879
imp 32880 89
imp 32881 89
all 32882
imp 32883 89
imp 32884 89
all 32885
imp 32886 89
imp 1161 32887
s 17630
+ 32889 1
= 32890 872
imp 32891 89
all 32892
imp 32893 89
+ 877 17630
= 17 32895
imp 32896 89
all 32897
imp 32898 89
imp 32899 89
imp 32894 32900
imp 32901 89
imp 32902 89
imp 19712 32903
imp 32904 89
imp 32905 89
imp 262 32906
imp 32907 89
imp 32908 89
all 32909
imp 32910 89
imp 32911 89
all 32912
imp 32913 89
imp 1937 32914
all 32915
spec 1015 17 4599
spec 32916 5 32917
spec 32888 1 32918
mp 982 32919 4599
mp 1012 32861 32920
intro 32921
mp 32860 4599 32922
intro 32923
gen 32924
mp 1838 4599 32925
intro 32926
dne 32927
intro 32928
gen 32929
mp 32849 32857 32930
gen 32931
mp 1841 32844 32932
intro 32933
* 2577 17
= 32935 1
* 69 127
* 434 142
= 32938 1
* 19434 127
= 17033 4604
+ 2909 1
= 32942 598
imp 32943 89
all 32944
imp 32945 89
imp 32946 1410
= 1412 2908
imp 32948 89
all 32949
imp 32950 89
= 1417 1788
= 1428 4711
imp 32953 89
all 32954
imp 32955 89
+ 4716 450
= 17 32957
imp 32958 89
all 32959
imp 32960 89
imp 32961 89
imp 32956 32962
imp 32963 89
imp 32964 89
imp 4707 32965
imp 32966 89
imp 32967 89
imp 262 32968
imp 32969 89
imp 32970 89
all 32971
imp 32972 89
imp 32973 89
all 32974
imp 32975 89
imp 32976 1503
imp 32977 89
imp 32978 89
imp 32952 32979
imp 32980 89
imp 32981 89
all 32982
imp 32983 89
imp 32984 89
all 32985
imp 32986 89
imp 32987 89
all 32988
imp 32989 89
imp 32990 89
all 32991
imp 32992 89
imp 32951 32993
imp 32994 89
imp 32947 32995
imp 32996 89
= 29079 1612
imp 24582 301
all 32999
all 33000
= 648 24588
imp 33002 89
all 33003
imp 33004 89
+ 24593 142
= 17 33006
imp 33007 89
all 33008
imp 33009 89
imp 33010 89
imp 33005 33011
imp 33012 89
imp 33013 89
imp 33001 33014
imp 33015 89
imp 33016 89
imp 262 33017
imp 33018 89
imp 33019 89
all 33020
imp 33021 89
imp 33022 89
all 33023
imp 33024 89
* 70 142
= 33026 5
imp 11858 33027
imp 1753 33028
imp 33025 33029
imp 32998 33030
imp 32997 33031
+ 1797 1
= 33033 605
imp 33034 89
all 33035
imp 33036 89
imp 33037 2795
= 2797 1796
imp 33039 89
all 33040
imp 33041 89
= 23236 5292
= 1428 4839
imp 33044 89
all 33045
imp 33046 89
+ 4844 450
= 17 33048
imp 33049 89
all 33050
imp 33051 89
imp 33052 89
imp 33047 33053
imp 33054 89
imp 33055 89
imp 4836 33056
imp 33057 89
imp 33058 89
imp 262 33059
imp 33060 89
imp 33061 89
all 33062
imp 33063 89
imp 33064 89
all 33065
imp 33066 89
imp 33067 23294
imp 33068 89
imp 33069 89
imp 33043 33070
imp 33071 89
imp 33072 89
all 33073
imp 33074 89
imp 33075 89
all 33076
imp 33077 89
imp 33078 89
all 33079
imp 33080 89
imp 33081 89
all 33082
imp 33083 89
imp 33042 33084
imp 33085 89
imp 33038 33086
imp 33087 89
= 8630 2908
= 184 1636
imp 33090 89
all 33091
imp 33092 89
imp 33093 301
all 33094
all 33095
s 1788
* 33097 5
s 33098
= 1428 33099
imp 33100 89
all 33101
imp 33102 89
* 1 33099
+ 33104 450
= 17 33105
imp 33106 89
all 33107
imp 33108 89
imp 33109 89
imp 33103 33110
imp 33111 89
imp 33112 89
imp 33096 33113
imp 33114 89
imp 33115 89
imp 262 33116
imp 33117 89
imp 33118 89
all 33119
imp 33120 89
imp 33121 89
all 33122
imp 33123 89
* 59 450
= 33125 17
imp 11942 33126
imp 21962 33127
imp 33124 33128
imp 33089 33129
imp 33088 33130
all 33131
+ 24586 1
= 33133 776
imp 33134 89
all 33135
imp 33136 89
imp 33137 5800
= 7328 1626
imp 33139 89
all 33140
imp 33141 89
= 23357 1636
= 1428 5047
imp 33144 89
all 33145
imp 33146 89
+ 5052 450
= 17 33148
imp 33149 89
all 33150
imp 33151 89
imp 33152 89
imp 33147 33153
imp 33154 89
imp 33155 89
imp 5044 33156
imp 33157 89
imp 33158 89
imp 262 33159
imp 33160 89
imp 33161 89
all 33162
imp 33163 89
imp 33164 89
all 33165
imp 33166 89
imp 33167 23391
imp 33168 89
imp 33169 89
imp 33143 33170
imp 33171 89
imp 33172 89
all 33173
imp 33174 89
imp 33175 89
all 33176
imp 33177 89
imp 33178 89
all 33179
imp 33180 89
imp 33181 89
all 33182
imp 33183 89
imp 33142 33184
imp 33185 89
imp 33138 33186
imp 33187 89
= 8633 1796
= 184 4708
imp 33190 89
all 33191
imp 33192 89
imp 33193 301
all 33194
all 33195
s 5292
* 33197 5
s 33198
= 1428 33199
imp 33200 89
all 33201
imp 33202 89
* 1 33199
+ 33204 450
= 17 33205
imp 33206 89
all 33207
imp 33208 89
imp 33209 89
imp 33203 33210
imp 33211 89
imp 33212 89
imp 33196 33213
imp 33214 89
imp 33215 89
imp 262 33216
imp 33217 89
imp 33218 89
all 33219
imp 33220 89
imp 33221 89
all 33222
imp 33223 89
= 23438 17
imp 4471 33225
imp 22777 33226
imp 33224 33227
imp 33189 33228
imp 33188 33229
all 33230
all 33231
+ 33097 1
= 33233 809
imp 33234 89
all 33235
imp 33236 89
imp 33237 5735
= 9810 1788
imp 33239 89
all 33240
imp 33241 89
= 23455 4708
= 1428 8851
imp 33244 89
all 33245
imp 33246 89
+ 8856 450
= 17 33248
imp 33249 89
all 33250
imp 33251 89
imp 33252 89
imp 33247 33253
imp 33254 89
imp 33255 89
imp 8849 33256
imp 33257 89
imp 33258 89
imp 262 33259
imp 33260 89
imp 33261 89
all 33262
imp 33263 89
imp 33264 89
all 33265
imp 33266 89
imp 33267 23513
imp 33268 89
imp 33269 89
imp 33243 33270
imp 33271 89
imp 33272 89
all 33273
imp 33274 89
imp 33275 89
all 33276
imp 33277 89
imp 33278 89
all 33279
imp 33280 89
imp 33281 89
all 33282
imp 33283 89
imp 33242 33284
imp 33285 89
imp 33238 33286
imp 33287 89
imp 1237 1701
imp 1699 33289
imp 1664 33290
imp 1627 33291
imp 33288 33292
all 33293
all 33294
all 33295
+ 33197 1
= 33297 1418
imp 33298 89
all 33299
imp 33300 89
imp 33301 1410
= 8787 5292
imp 33303 89
all 33304
imp 33305 89
= 23576 1628
= 1428 6824
imp 33308 89
all 33309
imp 33310 89
+ 6829 450
= 17 33312
imp 33313 89
all 33314
imp 33315 89
imp 33316 89
imp 33311 33317
imp 33318 89
imp 33319 89
imp 6821 33320
imp 33321 89
imp 33322 89
imp 262 33323
imp 33324 89
imp 33325 89
all 33326
imp 33327 89
imp 33328 89
all 33329
imp 33330 89
imp 23625 1500
imp 33332 89
imp 33333 89
imp 33331 33334
imp 33335 89
imp 33336 89
imp 33307 33337
imp 33338 89
imp 33339 89
all 33340
imp 33341 89
imp 33342 89
all 33343
imp 33344 89
imp 33345 89
all 33346
imp 33347 89
imp 33348 89
all 33349
imp 33350 89
imp 33306 33351
imp 33352 89
imp 33302 33353
imp 33354 89
imp 1494 1600
imp 32976 33356
imp 32952 33357
imp 33355 33358
all 33359
all 33360
all 33361
all 33362
+ 1637 1
= 33364 598
imp 33365 89
all 33366
imp 33367 89
imp 33368 1410
= 1412 1636
imp 33370 89
all 33371
imp 33372 89
= 1417 4700
= 1428 6924
imp 33375 89
all 33376
imp 33377 89
+ 6929 450
= 17 33379
imp 33380 89
all 33381
imp 33382 89
imp 33383 89
imp 33378 33384
imp 33385 89
imp 33386 89
imp 6920 33387
imp 33388 89
imp 33389 89
imp 262 33390
imp 33391 89
imp 33392 89
all 33393
imp 33394 89
imp 33395 89
all 33396
imp 33397 89
imp 33398 1503
imp 33399 89
imp 33400 89
imp 33374 33401
imp 33402 89
imp 33403 89
all 33404
imp 33405 89
imp 33406 89
all 33407
imp 33408 89
imp 33409 89
all 33410
imp 33411 89
imp 33412 89
all 33413
imp 33414 89
imp 33373 33415
imp 33416 89
imp 33369 33417
imp 33418 89
= 1525 5292
imp 33067 1601
imp 33420 33421
imp 33419 33422
all 33423
all 33424
all 33425
all 33426
all 33427
spec 1610 4604 4599
spec 33428 142 33429
spec 33363 127 33430
spec 33296 450 33431
spec 33232 1 33432
spec 33132 5 33433
spec 33032 17 33434
mp 1729 33435 4599
= 1 1612
spec 15706 142 15707
refl 4604
law 33439
subst 33437 4604 17033 33438 33440
mp 32941 33436 33441
mp 1824 33442 4599
mp 1787 33443 4599
mp 1753 33444 4599
* 2705 142
= 1 33446
spec 28329 127 28330
refl 32940
law 33449
subst 33447 32940 25429 33448 33450
= 32938 3734
refl 32937
law 33453
subst 33452 69 19434 25928 33454
subst 32939 32940 25429 33448 33455
subst 32939 25429 32940 33451 33456
subst 32939 32940 1 33445 33457
= 1 32938
subst 33459 32937 25429 33456 33454
* 2705 5
* 18356 17
= 33462 1
* 17 19444
* 127 2700
= 33465 1
spec 28339 127 28340
subst 33459 32937 33464 33467 33454
subst 33466 32937 32940 33455 33468
subst 33466 32940 25429 33448 33469
* 17 163
* 127 161
= 33472 339
refl 33471
law 33474
subst 33473 163 19444 31003 33475
spec 26428 5 26429
subst 33463 33471 33464 33476 33477
subst 33463 33464 25429 33470 33478
= 32935 2136
refl 1825
law 33481
subst 33480 434 2705 19952 33482
subst 32936 33461 25429 33479 33483
subst 32936 25429 32937 33460 33484
subst 32936 32937 1 33458 33485
intro 33486
intro 33487
intro 33488
intro 33489
gen 33490
gen 33491
gen 33492
gen 33493
gen 33494
gen 33495
mp 1836 32934 33496
intro 33497
mp 1521 4599 4599
intro 33499
intro 33500
mp 1523 4599 33501
intro 33502
dne 33503
spec 1414 127 4599
mp 1526 33505 4599
intro 33506
mp 1416 33504 33507
= 23225 127
* 434 598
= 33510 142
* 2577 605
= 33512 450
* 2898 776
= 33514 598
* 2938 809
= 33516 1
= 11099 1432
imp 33518 89
all 33519
imp 33520 89
+ 1437 809
= 17 33522
imp 33523 89
all 33524
imp 33525 89
imp 33526 89
imp 33521 33527
imp 33528 89
imp 33529 89
imp 1427 33530
imp 33531 89
imp 33532 89
imp 262 33533
imp 33534 89
imp 33535 89
all 33536
imp 33537 89
imp 33538 89
all 33539
imp 33540 89
= 12613 10518
imp 33542 89
all 33543
imp 33544 89
+ 10523 1418
= 17 33546
imp 33547 89
all 33548
imp 33549 89
imp 33550 89
imp 33545 33551
imp 33552 89
imp 33553 89
imp 10516 33554
imp 33555 89
imp 33556 89
imp 262 33557
imp 33558 89
imp 33559 89
all 33560
imp 33561 89
imp 33562 89
all 33563
imp 33564 89
imp 10543 27551
imp 33565 33566
imp 10615 119
imp 23504 33568
all 33569
spec 1402 1418 4599
spec 33570 598 33571
spec 33567 17 33572
mp 33541 33573 4599
mp 1457 33574 4599
refl 598
law 33576
subst 2788 598 17 33575 33577
* 19724 809
= 33579 127
= 4276 1469
imp 33581 89
all 33582
imp 33583 89
+ 1474 776
= 17 33585
imp 33586 89
all 33587
imp 33588 89
imp 33589 89
imp 33584 33590
imp 33591 89
imp 33592 89
imp 1465 33593
imp 33594 89
imp 33595 89
imp 262 33596
imp 33597 89
imp 33598 89
all 33599
imp 33600 89
imp 33601 89
all 33602
imp 33603 89
imp 4901 16482
imp 33541 33605
imp 10543 119
imp 23382 33607
all 33608
spec 1402 809 4599
spec 33609 450 33610
spec 33606 5 33611
mp 33604 33612 4599
mp 1494 33613 4599
subst 3067 450 5 33614 22322
* 70 809
= 33616 127
= 1405 6860
imp 33618 89
all 33619
imp 33620 89
+ 6865 605
= 17 33622
imp 33623 89
all 33624
imp 33625 89
imp 33626 89
imp 33621 33627
imp 33628 89
imp 33629 89
imp 11931 33630
imp 33631 89
imp 33632 89
imp 262 33633
imp 33634 89
imp 33635 89
all 33636
imp 33637 89
imp 33638 89
all 33639
imp 33640 89
= 4276 1674
imp 33642 89
all 33643
imp 33644 89
+ 1679 776
= 17 33646
imp 33647 89
all 33648
imp 33649 89
imp 33650 89
imp 33645 33651
imp 33652 89
imp 33653 89
imp 1671 33654
imp 33655 89
imp 33656 89
imp 262 33657
imp 33658 89
imp 33659 89
all 33660
imp 33661 89
imp 33662 89
all 33663
imp 33664 89
imp 4471 7117
imp 33665 33666
imp 4590 119
imp 1494 33668
all 33669
spec 1402 605 4599
spec 33670 142 33671
spec 33667 1 33672
mp 33641 33673 4599
imp 597 301
all 33675
all 33676
= 648 31175
imp 33678 89
all 33679
imp 33680 89
+ 31180 142
= 17 33682
imp 33683 89
all 33684
imp 33685 89
imp 33686 89
imp 33681 33687
imp 33688 89
imp 33689 89
imp 33677 33690
imp 33691 89
imp 33692 89
imp 262 33693
imp 33694 89
imp 33695 89
all 33696
imp 33697 89
imp 33698 89
all 33699
imp 33700 89
= 1417 3737
= 17096 8708
= 142 776
imp 33703 33704
spec 27546 605 27547
spec 33705 809 33706
= 19374 1
= 1 19120
refl 3737
law 33710
subst 33709 3737 1418 4599 33711
subst 33708 1418 3737 33712 4599
mp 33702 33707 33713
subst 33701 127 605 33714 4599
mp 11942 33674 33715
subst 3372 142 1 33716 8580
subst 33617 1 142 33717 4599
subst 33580 5 450 33615 33718
subst 33517 17 598 33578 33719
intro 33720
mp 1496 4599 4599
intro 33722
intro 33723
mp 1498 4599 33724
intro 33725
dne 33726
mp 1496 33721 33727
intro 33728
mp 1237 4599 4599
intro 33730
intro 33731
mp 1498 4599 33732
intro 33733
dne 33734
mp 1237 33729 33735
intro 33736
mp 1499 4599 4599
intro 33738
intro 33739
mp 1501 4599 33740
intro 33741
dne 33742
mp 1499 33737 33743
intro 33744
mp 1494 4599 4599
intro 33746
intro 33747
mp 1501 4599 33748
intro 33749
dne 33750
mp 1494 33745 33751
intro 33752
mp 1502 4599 4599
intro 33754
intro 33755
mp 1504 4599 33756
intro 33757
dne 33758
mp 1502 33753 33759
intro 33760
mp 1457 4599 4599
intro 33762
intro 33763
mp 1504 4599 33764
intro 33765
dne 33766
mp 1457 33761 33767
intro 33768
mp 1505 4599 4599
intro 33770
intro 33771
mp 1507 4599 33772
intro 33773
dne 33774
mp 1505 33769 33775
intro 33776
mp 1419 4599 4599
intro 33778
intro 33779
mp 1507 4599 33780
intro 33781
dne 33782
mp 1419 33777 33783
intro 33784
mp 1508 33785 4599
mp 33515 4599 33786
intro 33787
gen 33788
mp 1510 4599 33789
intro 33790
dne 33791
mp 33513 4599 33792
intro 33793
gen 33794
mp 1513 4599 33795
intro 33796
dne 33797
mp 33511 4599 33798
intro 33799
gen 33800
mp 1516 4599 33801
intro 33802
dne 33803
mp 33509 4599 33804
intro 33805
gen 33806
mp 1519 33508 33807
intro 33808
dne 33809
intro 33810
intro 33811
intro 33812
intro 33813
intro 33814
gen 33815
gen 33816
gen 33817
gen 33818
gen 33819
gen 33820
gen 33821
mp 1611 33498 33822
intro 33823
imp 23837 31962
imp 33825 89
imp 33826 89
imp 262 33827
imp 33828 89
imp 33829 89
all 33830
imp 33831 89
imp 33832 89
all 33833
imp 33834 89
imp 23848 119
imp 33835 33836
all 33837
all 33838
imp 1402 33839
all 33840
all 12971
ind 1402
spec 1324 5 4599
mp 12968 33844 4599
subst 2592 51 1 23829 33845
intro 33846
intro 33847
gen 33848
gen 33849
mp 33842 33843 33850
= 17 389
imp 33852 89
imp 1237 33853
imp 33854 89
imp 33855 89
all 33856
= 5 657
imp 33858 89
imp 3243 33859
imp 33860 89
imp 33861 89
all 33862
imp 33863 89
imp 14566 33864
spec 1373 17 4599
spec 33865 5 33866
mp 33835 33867 4599
= 17 657
imp 33869 89
imp 3243 33870
imp 33871 89
imp 33872 89
all 33873
imp 14538 32078
imp 33875 89
imp 33876 89
imp 262 33877
imp 33878 89
imp 33879 89
all 33880
imp 33881 89
imp 33882 89
all 33883
imp 33884 89
imp 30592 301
all 33886
all 33887
imp 33888 32105
imp 33889 89
imp 33890 89
imp 262 33891
imp 33892 89
imp 33893 89
all 33894
imp 33895 89
imp 33896 89
all 33897
imp 33898 89
* 649 1
= 5 33900
imp 33901 89
imp 3371 33902
imp 33903 89
imp 33904 89
all 33905
imp 33906 89
imp 33899 33907
spec 1373 127 4599
spec 33908 5 33909
mp 33885 33910 4599
= 32231 1
mp 33869 4599 4599
intro 33913
intro 33914
mp 33871 4599 33915
intro 33916
dne 33917
subst 1238 17 657 33918 8567
= 32231 33900
imp 3371 2592
imp 1753 33921
imp 11858 119
imp 21962 33923
all 33924
spec 33925 5 4599
spec 33922 1 33926
= 127 654
imp 33928 89
imp 1787 33929
mp 1787 4599 4599
intro 33931
intro 33932
mp 33930 4599 33933
intro 33934
dne 33935
mp 1787 33927 33936
mp 33871 4599 22821
intro 33938
dne 33939
mp 3243 33937 33940
refl 654
law 33942
subst 33920 5 1 33941 33943
subst 33912 657 17 33919 33944
mp 33928 4599 4599
intro 33946
intro 33947
mp 33930 4599 33948
intro 33949
dne 33950
subst 13417 654 17 33945 33951
mp 20128 4599 33952
intro 33953
gen 33954
mp 33874 33911 33955
intro 33956
dne 33957
mp 37 4599 33958
intro 33959
gen 33960
mp 33857 33868 33961
intro 33962
dne 33963
intro 33964
intro 33965
gen 33966
gen 33967
intro 33968
gen 33969
mp 33841 33851 33970
mp 1403 33824 33971
intro 33972
imp 33857 89
= 127 657
imp 33975 89
imp 3243 33976
imp 33977 89
imp 33978 89
all 33979
imp 33980 89
= 142 33900
imp 33982 89
imp 3371 33983
imp 33984 89
imp 33985 89
all 33986
imp 33987 89
spec 33986 1 4599
= 598 293
imp 33990 89
all 33991
imp 33992 89
imp 33993 89
imp 291 33994
imp 33995 89
imp 32283 33996
imp 1207 33997
all 33998
all 33999
imp 34000 32307
imp 34001 89
imp 34002 89
imp 32276 34003
imp 34004 89
imp 34005 89
all 34006
imp 34007 89
spec 3241 17 4599
= 284 32332
imp 34010 89
all 34011
imp 34012 89
+ 32337 282
= 450 34014
imp 34015 89
all 34016
imp 34017 89
imp 34018 89
imp 34013 34019
imp 34020 89
imp 833 34021
imp 1028 34022
all 34023
all 34024
imp 34025 32246
imp 34026 89
imp 34027 89
imp 32330 34028
imp 34029 89
spec 34006 5 4599
+ 31175 1
= 34032 32376
imp 34033 89
all 34034
imp 34035 89
+ 32381 27461
= 598 34037
imp 34038 89
all 34039
imp 34040 89
imp 34041 89
imp 34036 34042
imp 34043 89
imp 32373 34044
imp 32360 34045
= 284 32393
imp 34047 89
all 34048
imp 34049 89
+ 32398 282
= 605 34051
imp 34052 89
all 34053
imp 34054 89
imp 34055 89
imp 34050 34056
imp 34057 89
imp 614 34058
imp 30592 34059
all 34060
spec 34061 5 4599
spec 34046 1 34062
mp 19671 34063 32430
mp 833 34064 4599
intro 34065
intro 34066
gen 34067
gen 34068
mp 34025 4599 34069
mp 32245 34070 4599
intro 34071
mp 34027 32356 34072
intro 34073
mp 34030 34031 34074
intro 34075
mp 34008 34009 34076
intro 34077
mp 3243 4599 34078
+ 1049 1
= 34080 32448
imp 34081 89
all 34082
imp 34083 89
+ 32453 1048
= 127 34085
imp 34086 89
all 34087
imp 34088 89
imp 34089 89
imp 34084 34090
imp 34091 89
spec 32502 657 32571
mp 32473 34093 4599
+ 1212 1
= 34095 32475
imp 34096 89
all 34097
imp 34098 89
+ 32480 1211
= 142 34100
imp 34101 89
all 34102
imp 34103 89
imp 34104 89
imp 34099 34105
imp 34106 89
imp 32588 34107
imp 20238 34108
imp 19671 34022
all 34110
spec 34111 142 4599
spec 34109 1 34112
mp 20234 34113 20259
mp 32245 34114 4599
mp 34092 34094 34115
mp 33975 34079 34116
intro 34117
mp 33978 33989 34118
intro 34119
mp 33988 4599 34120
intro 34121
gen 34122
mp 32247 32261 34123
intro 34124
dne 34125
intro 34126
mp 1339 4599 32623
intro 34128
dne 34129
mp 1337 34127 34130
intro 34131
mp 866 4599 4599
intro 34133
intro 34134
mp 1339 4599 34135
intro 34136
dne 34137
mp 866 34132 34138
intro 34139
mp 1340 4599 4599
intro 34141
intro 34142
mp 1342 4599 34143
intro 34144
dne 34145
mp 1340 34140 34146
intro 34147
mp 1342 4599 32647
intro 34149
dne 34150
mp 262 34148 34151
intro 34152
mp 1343 34153 4599
mp 33981 4599 34154
intro 34155
gen 34156
mp 1345 4599 34157
intro 34158
dne 34159
mp 33974 4599 34160
intro 34161
gen 34162
mp 1348 4599 34163
intro 34164
dne 34165
intro 34166
gen 34167
gen 34168
mp 1374 33973 34169
intro 34170
mp 1313 4599 32756
intro 34172
dne 34173
mp 1311 32753 34174
intro 34175
mp 304 4599 4599
intro 34177
intro 34178
mp 1313 4599 34179
intro 34180
dne 34181
mp 304 34176 34182
intro 34183
mp 1314 4599 4599
intro 34185
intro 34186
mp 1316 4599 34187
intro 34188
dne 34189
mp 1314 34184 34190
intro 34191
mp 1316 4599 32647
intro 34193
dne 34194
mp 262 34192 34195
intro 34196
mp 1317 34197 4599
mp 32673 4599 34198
intro 34199
gen 34200
mp 1319 4599 34201
intro 34202
dne 34203
mp 32672 4599 34204
intro 34205
gen 34206
mp 1322 4599 34207
intro 34208
dne 34209
intro 34210
gen 34211
mp 1325 34171 34212
intro 34213
imp 1363 89
all 34215
spec 903 5 4599
imp 3310 89
all 34218
imp 34219 89
imp 1244 1106
imp 34221 3224
imp 34222 89
imp 34223 89
all 34224
spec 1202 1 4599
spec 1201 5 34226
imp 3371 4164
imp 34228 89
imp 34229 89
all 34230
imp 34231 89
imp 34232 89
all 34233
imp 34234 89
spec 34233 1 4599
imp 1210 1997
imp 34237 89
imp 34238 89
imp 262 34239
imp 34240 89
imp 34241 89
all 34242
imp 34243 89
imp 34244 89
all 34245
imp 34246 89
imp 34247 34224
imp 34248 89
spec 3308 5 4599
mp 34247 4599 4599
mp 34223 34251 4599
intro 34252
mp 34249 34250 34253
intro 34254
mp 3310 34236 34255
intro 34256
mp 34235 4599 34257
intro 34258
gen 34259
mp 34225 34227 34260
intro 34261
dne 34262
mp 34220 4599 34263
intro 34264
gen 34265
mp 34216 34217 34266
intro 34267
dne 34268
gen 34269
gen 34270
mp 1299 34214 34271
intro 34272
imp 4085 89
imp 4225 2185
imp 19657 1076
imp 34276 89
imp 34277 89
all 34278
imp 34279 89
imp 1086 3527
imp 1115 34281
imp 34282 89
imp 34280 34283
imp 34284 89
imp 34285 89
imp 21255 34286
imp 34287 89
imp 34288 89
imp 34275 34289
imp 34290 89
imp 34291 89
all 34292
imp 34293 89
imp 4085 34294
imp 34274 2185
imp 34296 89
imp 34295 34297
imp 34298 89
spec 1199 0 4599
mp 4085 4599 4599
intro 34301
dne 34302
intro 34303
mp 34295 4599 34304
mp 34296 34305 21422
intro 34306
mp 34299 34300 34307
intro 34308
mp 1201 4599 34309
intro 34310
imp 1192 89
all 34312
spec 1110 1 4599
spec 1109 5 34314
imp 3226 89
all 34316
imp 34317 89
spec 34316 1 4599
mp 1193 4599 21453
mp 1124 4599 4599
intro 34321
dne 34322
intro 34323
mp 1195 34320 34324
intro 34325
mp 1198 34319 34326
intro 34327
mp 34318 4599 34328
intro 34329
gen 34330
mp 34313 34315 34331
intro 34332
dne 34333
mp 1201 4599 34334
intro 34335
mp 34274 34311 34336
intro 34337
dne 34338
gen 34339
gen 34340
mp 1203 34273 34341
intro 34342
imp 21226 89
all 34344
imp 34345 89
spec 1110 5 4599
spec 34346 1 34347
imp 3177 89
all 34349
imp 34350 89
imp 2330 89
all 34352
imp 34353 89
spec 34352 5 4599
spec 3158 1 4599
mp 1103 34356 4599
intro 34357
mp 3160 34355 34358
intro 34359
mp 34354 4599 34360
intro 34361
gen 34362
mp 1105 4599 34363
intro 34364
dne 34365
mp 34351 4599 34366
intro 34367
gen 34368
mp 1108 34348 34369
intro 34370
dne 34371
gen 34372
gen 34373
mp 1111 34343 34374
intro 34375
imp 465 34346
all 34377
all 34378
= 7 6
imp 34380 89
all 34381
imp 34382 89
imp 29507 34346
imp 2295 1076
imp 34385 89
imp 34386 89
all 34387
imp 34388 89
imp 1086 2307
imp 2261 34390
imp 34391 89
imp 34389 34392
imp 34393 89
imp 34394 89
imp 1024 34395
imp 34396 89
imp 34397 89
imp 2280 34398
imp 34399 89
imp 34400 89
all 34401
imp 34402 89
imp 34403 89
all 34404
imp 34405 89
imp 465 34406
all 34407
spec 34408 208 4599
spec 34384 1 34409
spec 107 208 4599
mp 34383 34410 34411
gen 34412
intro 34413
all 34384
imp 34378 34415
all 34416
= 7 0
imp 34418 89
all 34419
imp 34420 89
imp 34421 1109
all 34422
ind 34378
imp 112 201
imp 266 34425
spec 21061 0 21062
spec 34426 1 34427
mp 34421 34428 4599
mp 112 34429 21158
mp 195 21052 34430
intro 34431
dne 34432
intro 34433
gen 34434
mp 34423 34424 34435
imp 1128 89
imp 1021 2185
imp 21269 1262
imp 34439 89
imp 34440 89
all 34441
imp 34442 89
imp 34443 1271
imp 34444 89
imp 34445 89
imp 34438 34446
imp 34447 89
imp 34448 89
imp 21254 34449
imp 34450 89
imp 34451 89
all 34452
imp 34453 89
spec 34344 0 4599
imp 1128 2185
= 64 5
imp 34457 89
imp 31403 34458
imp 34459 89
imp 34460 89
all 34461
imp 34462 89
imp 207 1178
imp 1172 34464
imp 34465 89
imp 34463 34466
imp 34467 89
imp 34468 89
imp 27685 34469
imp 34470 89
imp 34471 89
imp 34456 34472
imp 34473 89
spec 34452 1 4599
mp 34456 4599 21422
imp 19646 305
imp 34477 89
imp 34478 89
imp 262 34479
imp 34480 89
imp 34481 89
all 34482
imp 34483 89
imp 34484 89
all 34485
imp 34486 89
imp 56 89
imp 34487 34488
imp 34489 89
spec 34461 51 4599
spec 934 17 4599
mp 34487 4599 34492
mp 56 34493 18355
intro 34494
mp 34490 34491 34495
intro 34496
mp 34463 4599 34497
mp 34465 34498 21454
intro 34499
mp 34468 27700 34500
intro 34501
mp 34471 34476 34502
intro 34503
mp 34474 34475 34504
intro 34505
mp 34454 34455 34506
intro 34507
mp 34346 4599 34508
intro 34509
imp 2295 1163
imp 34511 89
imp 34512 89
all 34513
imp 34514 89
imp 1173 2307
imp 2261 34516
imp 34517 89
imp 34515 34518
imp 34519 89
imp 34520 89
imp 1131 34521
imp 34522 89
imp 34523 89
imp 2280 34524
imp 34525 89
imp 34526 89
all 34527
imp 34528 89
imp 34529 89
all 34530
imp 34531 89
imp 22701 89
all 34533
imp 34534 89
imp 509 34535
spec 34536 1 4599
+ 249 1
= 34538 17
imp 34539 89
all 34540
imp 34541 89
= 7 249
imp 34543 89
all 34544
imp 34545 89
= 184 32317
imp 34547 89
all 34548
imp 34549 89
+ 32317 1
= 34551 5
imp 34552 89
all 34553
imp 34554 89
imp 34555 201
imp 34550 34556
s 55
spec 21061 34558 21062
spec 34557 5 34559
= 208 34558
= 6 1
imp 34562 201
spec 125 208 4599
spec 34563 34558 34564
= 1 249
= 249 1
spec 15 1 4599
spec 14 51 34568
+ 5 51
= 1 34570
= 34570 1
s 10765
s 14633
= 34574 208
refl 34573
law 34576
subst 34575 10765 1 14636 34577
addS 1 0
law 34579
subst 34572 34573 208 34578 34580
refl 3941
law 34582
subst 34571 3941 208 34581 34583
= 249 208
refl 34558
law 34586
subst 34585 55 1 18355 34587
subst 34567 208 3941 34584 34588
subst 34567 3941 317 34569 34589
subst 34566 34558 317 34590 34587
subst 34562 3941 317 34569 34584
subst 34562 317 34558 34591 34592
mp 34561 34565 34593
mp 34546 34560 34594
= 2587 17
imp 34596 89
all 34597
imp 34598 89
= 34538 2483
imp 34600 89
all 34601
imp 34602 89
= 34551 26245
imp 34604 89
all 34605
imp 34606 89
= 27005 5
imp 34608 89
all 34609
imp 34610 89
imp 34611 34555
imp 34607 34612
+ 4278 1
= 34614 17
imp 34615 89
all 34616
imp 34617 89
= 34614 5
imp 34619 89
all 34620
imp 34621 89
imp 123 34622
imp 34618 34623
all 34624
spec 140 34558 4599
spec 34625 339 34626
spec 34613 5 34627
= 34551 2451
imp 34629 89
all 34630
imp 34631 89
imp 123 34632
imp 326 34633
imp 2030 34634
= 34551 26254
imp 34636 89
all 34637
imp 34638 89
imp 123 34639
imp 326 34640
imp 2261 34641
all 34642
= 34551 163
imp 34644 89
all 34645
imp 34646 89
imp 123 34647
imp 326 34648
imp 1172 34649
all 34650
all 34651
spec 951 51 4599
spec 34652 127 34653
spec 34643 1 34654
spec 34635 1 34655
imp 1020 89
imp 21143 89
imp 34658 2586
spec 645 127 4599
spec 34659 51 34660
mp 34657 34661 4599
mp 1085 34656 34662
= 1087 0
mul0 127
law 34665
subst 34664 0 1 13170 34666
subst 2592 339 0 34667 26309
mp 1021 4599 34668
intro 34669
mp 206 34670 21160
intro 34671
mp 7827 21159 34672
mp 330 34663 34673
spec 107 1 4599
mp 107 34674 34675
mp 34603 34628 34676
imp 28946 34611
spec 125 339 4599
spec 34678 5 34679
mp 1174 34680 4599
mp 34599 34677 34681
mp 34542 34595 34682
mp 465 34537 34683
imp 3049 89
all 34685
imp 34686 89
imp 24005 89
all 34688
imp 34689 89
imp 24069 89
all 34691
imp 34692 89
= 384 0
imp 14748 34694
imp 2795 34694
imp 30592 14765
all 34697
all 34698
imp 34699 32105
imp 34700 89
imp 34701 89
imp 262 34702
imp 34703 89
imp 34704 89
all 34705
imp 34706 89
imp 34707 89
all 34708
imp 34709 89
imp 34710 2999
imp 34711 89
imp 34712 89
all 34713
imp 34714 89
imp 34715 23994
imp 34716 89
imp 34717 89
imp 34696 34718
imp 34719 89
imp 34720 89
imp 34695 34721
imp 34722 89
imp 34723 89
all 34724
imp 34725 89
spec 34691 183 4599
= 183 0
imp 2801 34728
imp 1410 34728
imp 14535 2819
all 34731
all 34732
imp 34733 14555
imp 34734 89
imp 34735 89
imp 262 34736
imp 34737 89
imp 34738 89
all 34739
imp 34740 89
imp 34741 89
all 34742
imp 34743 89
imp 34744 23023
imp 34745 89
imp 34746 89
all 34747
imp 34748 89
imp 2262 2846
imp 2783 34750
imp 34751 89
imp 34749 34752
imp 34753 89
imp 34754 89
imp 34730 34755
imp 34756 89
imp 34757 89
imp 34729 34758
imp 34759 89
spec 34724 5 4599
mp 2801 4599 4599
intro 34762
dne 34763
intro 34764
mp 34729 4599 34765
mp 1410 4599 4599
intro 34767
dne 34768
intro 34769
mp 34730 4599 34770
imp 19671 2236
all 34772
all 34773
= 31823 19676
imp 34775 89
all 34776
imp 34777 89
+ 19681 22215
= 17 34779
imp 34780 89
all 34781
imp 34782 89
imp 34783 89
imp 34778 34784
imp 34785 89
imp 34786 89
imp 34774 34787
imp 34788 89
imp 34789 89
imp 262 34790
imp 34791 89
imp 34792 89
all 34793
imp 34794 89
imp 34795 89
all 34796
imp 34797 89
* 18718 5
= 34799 142
imp 34800 89
imp 34798 34801
imp 34802 89
spec 34747 18718 4599
= 30758 14541
imp 34805 89
all 34806
imp 34807 89
+ 14546 30756
= 17 34809
imp 34810 89
all 34811
imp 34812 89
imp 34813 89
imp 34808 34814
imp 34815 89
imp 34816 89
imp 34733 34817
imp 34818 89
imp 34819 89
imp 262 34820
imp 34821 89
imp 34822 89
all 34823
imp 34824 89
imp 34825 89
all 34826
imp 34827 89
imp 2873 34828
spec 30815 17 30816
spec 34829 1 34830
mp 2295 34831 4599
mp 34798 4599 34832
* 953 17
= 34834 1
* 598 64
* 605 19434
= 34837 1
= 34837 2841
refl 34836
law 34840
subst 34839 64 127 4599 34841
subst 34838 25291 142 4599 34842
* 1 1851
= 1 34837
* 1 26254
* 5 5287
= 34847 59
refl 34846
law 34849
subst 34848 26254 1851 28348 34850
spec 28218 5 28219
* 2263 5
* 26803 17
= 34854 2136
refl 34853
law 34856
subst 34855 2263 18718 28224 34857
= 1 34854
spec 28231 5 28237
subst 34859 34853 34836 34860 34857
subst 34838 34853 34799 34858 34861
subst 34838 34799 34846 34852 34862
subst 34838 34846 34844 34851 34863
subst 34845 34836 34844 34864 34841
subst 34835 34846 34844 34851 34852
subst 34835 34844 34836 34865 34866
subst 34835 34836 142 34843 34867
mp 34800 34833 34868
intro 34869
mp 34803 34804 34870
intro 34871
mp 34749 4599 34872
= 2841 0
mul0 598
law 34875
subst 34874 0 127 8168 34876
= 1 31110
refl 25291
law 34879
subst 34878 25291 142 4599 34880
subst 7117 25291 0 34877 34881
mp 1410 4599 34882
intro 34883
mp 1173 14320 34884
intro 34885
intro 34886
mp 34751 34873 34887
intro 34888
mp 34754 34771 34889
intro 34890
mp 34757 34766 34891
intro 34892
mp 34760 34761 34893
intro 34894
mp 34726 34727 34895
intro 34896
intro 34897
mp 1075 4599 4599
intro 34899
intro 34900
mp 34385 4599 34901
intro 34902
dne 34903
mp 1075 34898 34904
intro 34905
mp 2295 4599 4599
intro 34907
intro 34908
mp 34385 4599 34909
intro 34910
dne 34911
mp 2295 34906 34912
intro 34913
mp 34386 34914 4599
mp 34693 4599 34915
intro 34916
gen 34917
mp 34388 4599 34918
intro 34919
dne 34920
intro 34921
mp 34391 4599 4599
intro 34923
intro 34924
mp 34393 4599 34925
intro 34926
dne 34927
mp 34391 34922 34928
intro 34929
mp 34389 4599 4599
intro 34931
intro 34932
mp 34393 4599 34933
intro 34934
dne 34935
mp 34389 34930 34936
intro 34937
mp 34394 4599 4599
intro 34939
intro 34940
mp 34396 4599 34941
intro 34942
dne 34943
mp 34394 34938 34944
intro 34945
mp 34396 4599 30117
intro 34947
dne 34948
mp 1024 34946 34949
intro 34950
mp 34397 4599 4599
intro 34952
intro 34953
mp 34399 4599 34954
intro 34955
dne 34956
mp 34397 34951 34957
intro 34958
mp 2280 4599 4599
intro 34960
intro 34961
mp 34399 4599 34962
intro 34963
dne 34964
mp 2280 34959 34965
intro 34966
mp 34400 34967 4599
mp 34690 4599 34968
intro 34969
gen 34970
mp 34402 4599 34971
intro 34972
dne 34973
mp 34687 4599 34974
intro 34975
gen 34976
mp 34405 34684 34977
intro 34978
dne 34979
mp 34532 4599 34980
intro 34981
gen 34982
mp 1176 4599 34983
intro 34984
dne 34985
mp 34346 4599 34986
intro 34987
mp 1178 34510 34988
intro 34989
dne 34990
mp 34346 4599 34991
intro 34992
mp 206 4599 4599
intro 34994
dne 34995
intro 34996
intro 34997
mp 34465 34498 34998
intro 34999
mp 34468 27700 35000
intro 35001
mp 34471 34476 35002
intro 35003
mp 34474 34475 35004
intro 35005
mp 34454 34455 35006
intro 35007
mp 34346 4599 35008
intro 35009
mp 207 34993 35010
intro 35011
dne 35012
mp 34346 4599 35013
intro 35014
imp 721 4078
imp 1085 35016
spec 19193 17 19194
spec 35017 51 35018
mp 1172 35019 4599
mp 1128 35020 4599
mp 19183 19184 35021
intro 35022
dne 35023
intro 35024
intro 35025
mp 34465 34498 35026
intro 35027
mp 34468 27700 35028
intro 35029
mp 34471 34476 35030
intro 35031
mp 34474 34475 35032
intro 35033
mp 34454 34455 35034
intro 35035
mp 34346 4599 35036
intro 35037
mp 34437 35015 35038
intro 35039
dne 35040
intro 35041
imp 2545 34535
spec 35043 1 4599
imp 136 201
imp 826 35045
spec 21061 5 21062
spec 35046 17 35047
mp 465 35048 4599
= 751 6
imp 35050 89
all 35051
imp 35052 89
imp 35053 136
spec 353 5 4599
spec 35054 17 35055
mp 672 35056 4599
mp 461 35049 35057
mp 509 35044 35058
intro 35059
gen 35060
mp 34408 35042 35061
intro 35062
gen 35063
intro 35064
gen 35065
mp 34417 34436 35066
mp 34379 34414 35067
gen 35068
mp 1111 34376 35069
intro 35070
s 3829
+ 35072 1
= 35073 19676
imp 35074 89
all 35075
imp 35076 89
+ 19681 3829
= 17 35078
imp 35079 89
all 35080
imp 35081 89
imp 35082 89
imp 35077 35083
imp 35084 89
imp 35085 89
imp 19674 35086
imp 35087 89
imp 35088 89
imp 262 35089
imp 35090 89
imp 35091 89
all 35092
imp 35093 89
imp 35094 89
all 35095
imp 35096 89
s 18412
+ 35098 1
= 35099 14541
imp 35100 89
all 35101
imp 35102 89
+ 14546 18412
= 17 35104
imp 35105 89
all 35106
imp 35107 89
imp 35108 89
imp 35103 35109
imp 35110 89
imp 35111 89
imp 32017 35112
imp 35113 89
imp 35114 89
imp 262 35115
imp 35116 89
imp 35117 89
all 35118
imp 35119 89
imp 35120 89
all 35121
imp 35122 89
= 7 467
imp 35124 89
all 35125
imp 35126 89
* 1 467
+ 35128 5
= 598 35129
imp 35130 89
all 35131
imp 35132 89
imp 35133 89
imp 35127 35134
imp 35135 89
imp 35136 281
imp 14535 35137
all 35138
all 35139
imp 35140 89
imp 35111 35141
imp 35142 89
imp 35143 89
all 35144
imp 35145 89
imp 35146 89
all 35147
imp 614 281
imp 30592 35149
all 35150
all 35151
imp 35152 89
imp 32104 35153
imp 35154 89
imp 35155 89
all 35156
imp 35157 89
imp 35158 89
all 35159
imp 35160 89
= 809 778
imp 35162 89
all 35163
imp 35164 89
imp 35165 89
imp 775 35166
imp 35167 89
imp 35168 281
imp 769 35169
all 35170
all 35171
imp 35172 89
imp 765 35173
imp 35174 89
imp 35175 89
all 35176
imp 35177 89
imp 35178 89
all 35179
imp 35180 89
all 35181
all 35182
spec 801 5 4599
spec 35183 1 35184
spec 799 384 35185
spec 35161 2700 35186
s 18437
+ 35188 1
= 35189 30601
imp 35190 89
all 35191
imp 35192 89
+ 30606 18437
= 17 35194
imp 35195 89
all 35196
imp 35197 89
imp 35198 89
imp 35193 35199
imp 35200 89
imp 35201 89
imp 32092 35202
imp 35203 89
imp 35204 89
imp 262 35205
imp 35206 89
imp 35207 89
all 35208
imp 35209 89
imp 35210 89
all 35211
imp 35212 89
imp 3430 2236
all 35214
all 35215
s 10106
+ 35217 1
= 35218 3436
imp 35219 89
all 35220
imp 35221 89
+ 3441 10106
= 17 35223
imp 35224 89
all 35225
imp 35226 89
imp 35227 89
imp 35222 35228
imp 35229 89
imp 35230 89
imp 35216 35231
imp 35232 89
imp 35233 89
imp 262 35234
imp 35235 89
imp 35236 89
all 35237
imp 35238 89
imp 35239 89
all 35240
imp 35241 89
= 127 255
imp 35243 89
all 35244
imp 35245 89
imp 35246 89
imp 253 35247
imp 35248 89
= 450 2038
imp 35250 89
all 35251
imp 35252 89
imp 35253 89
imp 2037 35254
imp 35255 89
imp 32254 35256
imp 30592 35257
all 35258
all 35259
= 127 35194
imp 35261 89
all 35262
imp 35263 89
imp 35264 89
imp 35193 35265
imp 35266 89
imp 35267 89
imp 35260 35268
imp 35269 89
imp 35270 89
imp 35249 35271
imp 35272 89
imp 35273 89
all 35274
imp 35275 89
spec 35240 5 4599
spec 35274 1 4599
= 247 4278
imp 35279 89
all 35280
imp 35281 89
+ 4283 51
= 142 35283
imp 35284 89
all 35285
imp 35286 89
imp 35287 89
imp 35282 35288
imp 35289 89
= 317 859
imp 35291 89
all 35292
imp 35293 89
= 7 10211
imp 35295 89
all 35296
imp 35297 89
+ 10216 5
= 450 35299
imp 35300 89
all 35301
imp 35302 89
imp 35303 89
imp 35298 35304
imp 35305 89
imp 35306 32697
imp 16993 35307
spec 35139 0 4599
spec 35308 51 35309
spec 321 450 4599
mp 35294 35310 35311
mp 35290 35312 4599
mp 262 4599 35313
= 5 605
imp 35315 89
* 285 450
s 35317
= 1031 35318
imp 35319 89
all 35320
imp 35321 89
* 1 35318
+ 35323 1029
= 598 35324
imp 35325 89
all 35326
imp 35327 89
imp 35328 89
imp 35322 35329
imp 35330 89
+ 285 1
= 35332 1570
imp 35333 89
all 35334
imp 35335 89
+ 32374 1
= 35337 1535
imp 35338 89
all 35339
imp 35340 89
* 32374 598
s 35342
= 7 35343
imp 35344 89
all 35345
imp 35346 89
* 1 35343
+ 35348 5
= 605 35349
imp 35350 89
all 35351
imp 35352 89
imp 35353 89
imp 35347 35354
imp 35355 89
* 32374 142
s 35357
= 7 35358
imp 35359 89
all 35360
imp 35361 89
* 1 35358
+ 35363 5
= 450 35364
imp 35365 89
all 35366
imp 35367 89
imp 35368 89
imp 35362 35369
imp 35370 89
imp 35356 35371
imp 35341 35372
imp 785 35136
imp 3430 35374
all 35375
spec 35376 6 4599
spec 35373 18863 35377
= 35337 6
imp 35379 89
all 35380
imp 35381 89
imp 21058 35382
spec 190 6 4599
spec 35383 605 35384
mp 1207 35385 4599
mp 35336 35378 35386
= 7 4337
imp 35388 89
all 35389
imp 35390 89
+ 4342 5
= 605 35392
imp 35393 89
all 35394
imp 35395 89
imp 35396 89
imp 35391 35397
imp 35398 89
= 2033 35343
imp 35400 89
all 35401
imp 35402 89
+ 35348 2031
= 605 35404
imp 35405 89
all 35406
imp 35407 89
imp 35408 89
imp 35403 35409
imp 35410 89
imp 35399 35411
imp 27264 35412
* 285 605
s 35414
= 2223 35415
imp 35416 89
all 35417
imp 35418 89
* 1 35415
+ 35420 2221
= 776 35421
imp 35422 89
all 35423
imp 35424 89
imp 35425 89
imp 35419 35426
imp 35427 89
imp 785 35428
imp 1566 35429
all 35430
spec 35431 5 4599
spec 35413 1 35432
mp 1207 35433 4599
all 35376
imp 15147 819
all 35436
all 35437
= 751 1535
imp 35439 89
all 35440
imp 35441 89
imp 710 35399
imp 35442 35443
imp 35438 35444
imp 10815 785
imp 15228 35446
all 35447
all 35448
imp 35136 785
imp 3430 35450
imp 35449 35451
all 35452
* 183 1418
s 35454
= 7 35455
imp 35456 89
all 35457
imp 35458 89
* 1 35455
+ 35460 5
= 1527 35461
imp 35462 89
all 35463
imp 35464 89
imp 35465 89
imp 35459 35466
imp 35467 89
imp 35468 818
imp 597 35469
all 35470
all 35471
imp 614 818
imp 826 35473
imp 35472 35474
all 35475
all 35476
* 183 1527
s 35478
= 7 35479
imp 35480 89
all 35481
imp 35482 89
* 1 35479
+ 35484 5
= 1466 35485
imp 35486 89
all 35487
imp 35488 89
imp 35489 89
imp 35483 35490
imp 35491 89
= 1418 607
imp 35493 89
all 35494
imp 35495 89
imp 35496 89
imp 604 35497
imp 35498 89
imp 35492 35499
imp 597 35500
all 35501
all 35502
= 776 729
imp 35504 89
all 35505
imp 35506 89
imp 35507 89
imp 727 35508
imp 35509 89
imp 35510 10815
imp 826 35511
imp 35503 35512
all 35513
all 35514
all 35515
* 183 1466
s 35517
= 7 35518
imp 35519 89
all 35520
imp 35521 89
* 1 35518
+ 35523 5
= 1429 35524
imp 35525 89
all 35526
imp 35527 89
imp 35528 89
imp 35522 35529
imp 35530 89
imp 35531 614
imp 597 35532
all 35533
all 35534
imp 833 35468
imp 826 35536
imp 35535 35537
all 35538
all 35539
all 35540
all 35541
= 1458 811
imp 35543 89
all 35544
imp 35545 89
imp 35546 89
imp 808 35547
imp 35548 89
imp 35549 614
imp 597 35550
all 35551
all 35552
= 1466 607
imp 35554 89
all 35555
imp 35556 89
imp 35557 89
imp 604 35558
imp 35559 89
imp 833 35560
imp 826 35561
imp 35553 35562
all 35563
all 35564
all 35565
all 35566
all 35567
spec 842 450 4599
spec 35568 142 35569
spec 35542 127 35570
spec 35516 17 35571
spec 35477 1404 35572
spec 35453 5 35573
spec 35445 1 35574
mp 35435 35575 4599
mp 14535 35576 4599
mp 281 35577 4599
mp 35136 35434 35578
mp 35331 35387 35579
intro 35580
= 25 776
imp 35582 89
all 35583
imp 35584 89
imp 2593 21058
imp 136 35586
spec 225 5 4599
spec 35587 605 35588
spec 35054 605 35055
mp 14535 35590 4599
mp 35585 35589 35591
mp 35316 35592 4599
mp 1207 35581 35593
mp 1043 4599 35594
intro 35595
s 22231
+ 35597 1
* 19774 142
s 35599
= 35598 35600
imp 35601 89
all 35602
imp 35603 89
* 1 35600
+ 35605 22231
= 450 35606
imp 35607 89
all 35608
imp 35609 89
imp 35610 89
imp 35604 35611
imp 35612 89
subst 1118 5 605 4599 10506
* 10931 142
s 35615
= 2033 35616
imp 35617 89
all 35618
imp 35619 89
* 1 35616
+ 35621 2031
= 450 35622
imp 35623 89
all 35624
imp 35625 89
imp 35626 89
imp 35620 35627
imp 35628 89
s 21549
= 7 35630
imp 35631 89
all 35632
imp 35633 89
* 1 35630
+ 35635 5
= 142 35636
imp 35637 89
all 35638
imp 35639 89
imp 35640 89
imp 35634 35641
imp 35642 89
= 1405 35630
imp 35644 89
all 35645
imp 35646 89
+ 35635 605
= 142 35648
imp 35649 89
all 35650
imp 35651 89
imp 35652 89
imp 35647 35653
imp 35654 89
= 4276 21993
imp 35656 89
all 35657
imp 35658 89
* 1 21993
+ 35660 776
= 450 35661
imp 35662 89
all 35663
imp 35664 89
imp 35665 89
imp 35659 35666
imp 35667 89
= 7 21993
imp 35669 89
all 35670
imp 35671 89
+ 35660 5
= 450 35673
imp 35674 89
all 35675
imp 35676 89
imp 35677 89
imp 35672 35678
imp 35679 89
imp 35680 27551
imp 35668 35681
s 21673
= 184 35683
imp 35684 89
all 35685
imp 35686 89
* 1 35683
+ 35688 17
= 598 35689
imp 35690 89
all 35691
imp 35692 89
imp 35693 89
imp 35687 35694
imp 35695 89
= 7 35683
imp 35697 89
all 35698
imp 35699 89
+ 35688 5
= 598 35701
imp 35702 89
all 35703
imp 35704 89
imp 35705 89
imp 35700 35706
imp 35707 89
imp 35708 119
imp 35696 35709
all 35710
imp 35399 119
imp 4350 35712
all 35713
all 35714
= 776 548
imp 35716 89
all 35717
imp 35718 89
imp 35719 89
imp 546 35720
imp 35721 89
= 776 703
imp 35723 89
all 35724
imp 35725 89
imp 35726 89
imp 702 35727
imp 35728 89
imp 35729 119
imp 35722 35730
all 35731
all 35732
all 35733
spec 716 127 4599
spec 35734 17 35735
spec 35715 605 35736
spec 35711 598 35737
spec 35682 1 35738
* 1570 450
s 35740
= 1405 35741
imp 35742 89
all 35743
imp 35744 89
* 1 35741
+ 35746 605
= 598 35747
imp 35748 89
all 35749
imp 35750 89
imp 35751 89
imp 35745 35752
imp 35753 89
= 4276 1570
imp 35755 89
all 35756
imp 35757 89
= 11099 1535
imp 35759 89
all 35760
imp 35761 89
* 1535 598
s 35763
= 7 35764
imp 35765 89
all 35766
imp 35767 89
* 1 35764
+ 35769 5
= 605 35770
imp 35771 89
all 35772
imp 35773 89
imp 35774 89
imp 35768 35775
imp 35776 89
imp 35777 35680
imp 35762 35778
spec 35376 605 4599
spec 35779 598 35780
spec 107 1404 4599
mp 35758 35781 35782
mp 35754 35783 4599
mp 35655 35739 35784
= 184 511
imp 35786 89
all 35787
imp 35788 89
* 1 511
+ 35790 17
= 450 35791
imp 35792 89
all 35793
imp 35794 89
imp 35795 89
imp 35789 35796
imp 35797 89
subst 35798 5 605 4599 4599
mp 35643 35785 35799
subst 35629 598 1 35800 4599
subst 35613 605 5 35614 35801
mp 1043 4599 35802
intro 35803
mp 35316 35596 35804
intro 35805
dne 35806
intro 35807
intro 35808
gen 35809
gen 35810
mp 32017 4599 35811
mp 35111 35812 4599
intro 35813
mp 35114 35314 35814
intro 35815
mp 35117 35278 35816
intro 35817
mp 35276 35277 35818
intro 35819
intro 35820
mp 35140 4599 4599
intro 35822
intro 35823
mp 35142 4599 35824
intro 35825
dne 35826
mp 35140 35821 35827
intro 35828
mp 35111 4599 4599
intro 35830
intro 35831
mp 35142 4599 35832
intro 35833
dne 35834
mp 35111 35829 35835
intro 35836
mp 35143 35837 4599
mp 35242 4599 35838
intro 35839
gen 35840
mp 35145 4599 35841
intro 35842
dne 35843
mp 35213 4599 35844
intro 35845
gen 35846
mp 35148 35187 35847
intro 35848
dne 35849
intro 35850
mp 765 4599 4599
intro 35852
intro 35853
mp 972 4599 35854
intro 35855
dne 35856
mp 765 35851 35857
intro 35858
mp 971 4599 4599
intro 35860
intro 35861
mp 972 4599 35862
intro 35863
dne 35864
mp 971 35859 35865
intro 35866
mp 973 4599 4599
intro 35868
intro 35869
mp 975 4599 35870
intro 35871
dne 35872
mp 973 35867 35873
intro 35874
mp 975 4599 32647
intro 35876
dne 35877
mp 262 35875 35878
intro 35879
mp 976 35880 4599
mp 35123 4599 35881
intro 35882
gen 35883
mp 978 4599 35884
intro 35885
dne 35886
mp 35097 4599 35887
intro 35888
gen 35889
mp 981 4599 35890
intro 35891
dne 35892
intro 35893
gen 35894
gen 35895
gen 35896
mp 1016 35071 35897
intro 35898
* 647 17
+ 35900 1
= 35901 163
imp 35902 89
all 35903
imp 35904 89
= 941 35900
imp 35906 89
all 35907
imp 35908 89
= 1948 4304
imp 35910 89
all 35911
imp 35912 89
+ 4304 1
= 35914 5
imp 35915 89
all 35916
imp 35917 89
= 1948 5
imp 35919 89
all 35920
imp 35921 89
imp 35918 35922
imp 35913 35923
= 31580 17
imp 35925 89
all 35926
imp 35927 89
= 31580 5
imp 35929 89
all 35930
imp 35931 89
imp 123 35932
imp 35928 35933
all 35934
s 163
spec 140 35936 4599
spec 35935 27461 35937
spec 35924 70 35938
+ 161 51
+ 35940 1
= 35941 35900
imp 35942 89
all 35943
imp 35944 89
= 941 35940
imp 35946 89
all 35947
imp 35948 89
+ 1946 51
= 1948 35950
imp 35951 89
all 35952
imp 35953 89
+ 35950 1
= 35955 5
imp 35956 89
all 35957
imp 35958 89
imp 35959 35922
imp 35954 35960
+ 163 51
spec 35935 35962 35937
spec 35961 27461 35963
= 35936 35962
= 940 1
imp 35966 35922
spec 125 35936 4599
spec 35967 35962 35968
+ 51 19444
= 1 35940
= 35940 1
+ 19444 51
+ 2700 1
+ 1 2700
= 35974 35975
spec 15 19444 4599
spec 35976 51 35977
= 35940 3941
refl 35962
law 35980
subst 35979 163 19444 31003 35981
subst 35972 35973 35970 35978 35982
subst 35971 35962 35970 35983 35981
s 19444
+ 2700 51
= 1 35986
= 35986 1
+ 19444 0
s 35989
+ 2700 0
s 35991
= 35992 208
add0 19444
law 35994
refl 35990
law 35996
subst 35993 35989 19444 35995 35997
addS 19444 0
law 35999
subst 35988 35990 35985 35998 36000
refl 35973
law 36002
subst 35987 35973 35985 36001 36003
= 940 208
refl 35936
law 36006
subst 36005 163 19444 31003 36007
subst 35966 35985 35973 36004 36008
subst 35966 35973 35970 35978 36009
subst 35966 35970 35962 35984 36010
mp 35965 35969 36011
mp 35949 35964 36012
+ 161 17
+ 36014 1
= 36015 35900
imp 36016 89
all 36017
imp 36018 89
= 35941 36014
imp 36020 89
all 36021
imp 36022 89
+ 1946 127
= 35955 36024
imp 36025 89
all 36026
imp 36027 89
+ 36024 1
= 36029 5
imp 36030 89
all 36031
imp 36032 89
imp 36033 35959
imp 36028 36034
+ 9669 51
+ 36036 1
= 36037 17
imp 36038 89
all 36039
imp 36040 89
= 36037 5
imp 36042 89
all 36043
imp 36044 89
imp 123 36045
imp 36041 36046
all 36047
+ 163 5
spec 140 35962 4599
spec 36048 36049 36050
spec 36035 27461 36051
= 162 161
imp 36053 89
all 36054
imp 36055 89
+ 1946 1
= 36057 1946
imp 36058 89
all 36059
imp 36060 89
+ 1946 5
= 35955 36062
imp 36063 89
all 36064
imp 36065 89
imp 330 36066
imp 36061 36067
+ 9669 1
= 36069 9669
imp 36070 89
all 36071
imp 36072 89
+ 9669 17
+ 36074 1
= 36075 14342
imp 36076 89
all 36077
imp 36078 89
imp 123 36079
imp 36073 36080
all 36081
= 14347 127
imp 36083 89
all 36084
imp 36085 89
+ 14343 1
= 36087 150
imp 36088 89
all 36089
imp 36090 89
imp 123 36091
imp 36086 36092
all 36093
all 36094
spec 159 163 4599
spec 36095 163 36096
spec 36082 51 36097
spec 36068 5 36098
spec 107 163 4599
mp 36056 36099 36100
mp 326 36101 4599
mp 36023 36052 36102
= 36049 27461
= 36014 1
imp 36105 36033
spec 125 36049 4599
spec 36106 27461 36107
+ 5 19444
= 1 35900
= 35900 1
* 17074 5
* 17036 17
= 36113 1
+ 248 163
+ 21439 161
= 36116 1
+ 5 163
+ 17 161
= 36119 25
refl 36118
law 36121
subst 36120 163 19444 31003 36122
+ 1 161
= 36116 36124
spec 56 5 4599
refl 36115
law 36127
subst 36125 248 5 36126 36128
subst 36117 36118 36109 36123 36129
* 17036 1
+ 55 1087
= 36131 36132
spec 17748 127 17749
spec 36133 5 36134
subst 36114 36115 36109 36130 36135
= 35900 2136
= 647 1
= 1 17025
= 17025 1
= 20956 208
refl 17791
law 36142
subst 36141 17790 127 26958 36143
addS 127 0
law 36145
subst 36140 17791 384 36144 36146
refl 16862
law 36148
subst 36139 16862 384 36147 36149
subst 36138 16862 17074 17099 36150
refl 27461
law 36152
subst 36137 384 17074 36151 36153
subst 36111 36112 36109 36136 36154
subst 36110 27461 36109 36155 36153
+ 19444 5
spec 35976 5 35977
= 36014 42
refl 36049
law 36160
subst 36159 163 19444 31003 36161
subst 36105 36157 36109 36158 36162
subst 36105 36109 27461 36156 36163
mp 36104 36108 36164
mp 36019 36103 36165
mp 35945 36013 36166
mp 35909 35939 36167
= 1428 142
imp 36169 89
all 36170
imp 36171 89
= 35914 2483
imp 36173 89
all 36174
imp 36175 89
imp 136 36176
imp 36172 36177
= 4319 450
imp 36179 89
all 36180
imp 36181 89
+ 9821 1
= 36183 2451
imp 36184 89
all 36185
imp 36186 89
imp 123 36187
imp 36182 36188
all 36189
+ 21546 1
= 36191 163
imp 36192 89
all 36193
imp 36194 89
imp 123 36195
imp 30682 36196
all 36197
all 36198
spec 172 384 4599
spec 36199 17 36200
spec 36190 5 36201
spec 36178 1 36202
mp 939 36203 4599
mp 123 36204 4599
mp 35905 36168 36205
intro 36206
intro 36207
intro 36208
gen 36209
gen 36210
gen 36211
gen 36212
mp 952 35899 36213
intro 36214
= 51 255
imp 36216 89
all 36217
imp 36218 89
imp 36219 89
imp 253 36220
imp 36221 89
= 51 274
imp 36223 89
all 36224
imp 36225 89
imp 36226 89
imp 272 36227
imp 36228 89
s 19438
+ 36230 1
= 36231 287
imp 36232 89
all 36233
imp 36234 89
+ 292 19438
= 51 36236
imp 36237 89
all 36238
imp 36239 89
imp 36240 89
imp 36235 36241
imp 36242 89
imp 36229 36243
imp 266 36244
all 36245
all 36246
imp 36222 89
imp 36247 36248
imp 36249 89
imp 36250 89
imp 36222 36251
imp 36252 89
imp 36253 89
all 36254
imp 36255 89
spec 932 51 4599
s 17709
= 247 36258
imp 36259 89
all 36260
imp 36261 89
* 1 36258
+ 36263 51
= 51 36264
imp 36265 89
all 36266
imp 36267 89
imp 36268 89
imp 36262 36269
imp 36270 89
* 183 51
s 36272
= 7 36273
imp 36274 89
all 36275
imp 36276 89
* 1 36273
+ 36278 5
= 51 36279
imp 36280 89
all 36281
imp 36282 89
imp 36283 89
imp 36277 36284
imp 36285 89
+ 35985 1
* 285 51
s 36288
= 36287 36289
imp 36290 89
all 36291
imp 36292 89
* 1 36289
+ 36294 19444
= 51 36295
imp 36296 89
all 36297
imp 36298 89
imp 36299 89
imp 36293 36300
imp 36301 89
imp 36286 36302
imp 266 36303
all 36304
all 36305
imp 36271 89
imp 36306 36307
imp 36308 89
imp 36309 89
imp 36271 36310
imp 36311 89
spec 36254 51 4599
+ 246 0
= 36314 36258
spec 36260 0 4599
= 36314 1
+ 51 51
= 1 36258
= 36258 1
= 1 36318
= 36318 1
+ 51 0
s 36323
= 36324 208
add0 51
law 36326
refl 36324
law 36328
subst 36325 36323 51 36327 36329
addS 51 0
law 36331
subst 36322 36324 246 36330 36332
refl 36318
law 36334
subst 36321 36318 246 36333 36335
= 36258 208
refl 36258
law 36338
subst 36337 17709 51 17722 36339
subst 36320 246 36318 36336 36340
subst 36319 36258 36318 36341 36339
+ 36318 0
add0 36318
law 36344
= 36314 10765
refl 36314
law 36347
subst 36346 246 36318 36336 36348
subst 36317 36343 36318 36345 36349
subst 36317 36318 36258 36342 36350
mp 36315 36316 36351
intro 36352
mp 36262 4599 36353
* 0 36258
+ 36355 51
= 51 36356
spec 36266 0 4599
= 1 36356
= 36356 1
+ 0 51
spec 3 51 4599
= 36356 3941
= 36355 1
* 0 36318
spec 49 36318 4599
= 36355 48
refl 36355
law 36368
subst 36367 36258 36318 36341 36369
subst 36364 36365 0 36366 36370
refl 36356
law 36372
subst 36363 36355 0 36371 36373
subst 36360 36361 51 36362 36374
subst 36359 36356 51 36375 36373
mp 36357 36358 36376
intro 36377
mp 36268 36354 36378
intro 36379
mp 36271 4599 36380
= 184 17
imp 36382 89
all 36383
imp 36384 89
spec 196 5 4599
= 2 17
imp 36387 89
all 36388
imp 36389 89
= 751 0
imp 36391 89
all 36392
imp 36393 89
imp 112 21058
imp 36394 36395
spec 32424 0 32425
spec 36396 5 36397
mp 266 36398 4599
spec 112 5 4599
mp 36390 36399 36400
mp 36385 36386 36401
intro 36402
dne 36403
intro 36404
intro 36405
gen 36406
gen 36407
mp 36306 4599 36408
mp 36271 36409 36380
intro 36410
mp 36309 36381 36411
intro 36412
mp 36312 36313 36413
intro 36414
mp 36256 36257 36415
intro 36416
gen 36417
mp 935 36215 36418
intro 36419
imp 1349 89
all 36421
imp 36422 89
imp 903 36423
all 36424
imp 1323 89
all 36426
imp 36427 89
ind 903
spec 36426 51 4599
mp 316 36430 4599
intro 36431
mp 36428 36429 36432
imp 23848 89
all 36434
imp 36435 89
spec 36434 58 4599
+ 4305 1
= 36438 19676
imp 36439 89
all 36440
imp 36441 89
+ 19681 4304
= 17 36443
imp 36444 89
all 36445
imp 36446 89
imp 36447 89
imp 36442 36448
imp 36449 89
imp 36450 89
imp 23837 36451
imp 36452 89
imp 36453 89
imp 262 36454
imp 36455 89
imp 36456 89
all 36457
imp 36458 89
imp 36459 89
all 36460
imp 36461 89
imp 1363 36462
spec 899 5 4599
spec 36463 1 36464
mp 858 36465 4599
mp 897 36437 36466
intro 36467
mp 36436 4599 36468
intro 36469
gen 36470
mp 902 4599 36471
intro 36472
dne 36473
intro 36474
gen 36475
mp 36425 36433 36476
mp 904 36420 36477
intro 36478
* 649 142
s 36480
+ 36481 1
= 36482 19676
imp 36483 89
all 36484
imp 36485 89
+ 19681 36480
= 17 36487
imp 36488 89
all 36489
imp 36490 89
imp 36491 89
imp 36486 36492
imp 36493 89
imp 36494 89
imp 23837 36495
imp 36496 89
imp 36497 89
imp 262 36498
imp 36499 89
imp 36500 89
all 36501
imp 36502 89
imp 36503 89
all 36504
imp 36505 89
* 859 450
s 36507
+ 36508 1
= 36509 14541
imp 36510 89
all 36511
imp 36512 89
+ 14546 36507
= 17 36514
imp 36515 89
all 36516
imp 36517 89
imp 36518 89
imp 36513 36519
imp 36520 89
imp 36521 89
imp 14538 36522
imp 36523 89
imp 36524 89
imp 262 36525
imp 36526 89
imp 36527 89
all 36528
imp 36529 89
imp 36530 89
all 36531
imp 36532 89
imp 36521 35141
imp 36534 89
imp 36535 89
all 36536
imp 36537 89
imp 36538 89
all 36539
* 384 17
spec 35161 36541 35186
* 1404 598
s 36543
+ 36544 1
= 36545 30601
imp 36546 89
all 36547
imp 36548 89
+ 30606 36543
= 17 36550
imp 36551 89
all 36552
imp 36553 89
imp 36554 89
imp 36549 36555
imp 36556 89
imp 36557 89
imp 33888 36558
imp 36559 89
imp 36560 89
imp 262 36561
imp 36562 89
imp 36563 89
all 36564
imp 36565 89
imp 36566 89
all 36567
imp 36568 89
* 1570 605
s 36570
+ 36571 1
= 36572 3436
imp 36573 89
all 36574
imp 36575 89
+ 3441 36570
= 17 36577
imp 36578 89
all 36579
imp 36580 89
imp 36581 89
imp 36576 36582
imp 36583 89
imp 36584 89
imp 3433 36585
imp 36586 89
imp 36587 89
imp 262 36588
imp 36589 89
imp 36590 89
all 36591
imp 36592 89
imp 36593 89
all 36594
imp 36595 89
= 450 293
imp 36597 89
all 36598
imp 36599 89
imp 36600 89
imp 291 36601
imp 36602 89
imp 32254 36603
imp 30592 36604
all 36605
all 36606
= 127 36550
imp 36608 89
all 36609
imp 36610 89
imp 36611 89
imp 36549 36612
imp 36613 89
imp 36614 89
imp 36607 36615
imp 36616 89
imp 36617 89
imp 35249 36618
imp 36619 89
imp 36620 89
all 36621
imp 36622 89
spec 36594 5 4599
spec 36621 1 4599
= 284 35318
imp 36626 89
all 36627
imp 36628 89
+ 35323 282
= 598 36630
imp 36631 89
all 36632
imp 36633 89
imp 36634 89
imp 36629 36635
imp 36636 89
spec 35373 58 35377
mp 35336 36638 35386
= 34032 35343
imp 36640 89
all 36641
imp 36642 89
+ 35348 27461
= 605 36644
imp 36645 89
all 36646
imp 36647 89
imp 36648 89
imp 36643 36649
imp 36650 89
imp 35399 36651
imp 27264 36652
= 284 35415
imp 36654 89
all 36655
imp 36656 89
+ 35420 282
= 776 36658
imp 36659 89
all 36660
imp 36661 89
imp 36662 89
imp 36657 36663
imp 36664 89
imp 785 36665
imp 1566 36666
all 36667
spec 36668 5 4599
spec 36653 1 36669
mp 1207 36670 4599
mp 35136 36671 35578
mp 36637 36639 36672
intro 36673
mp 1207 36674 35593
mp 300 4599 36675
intro 36676
* 6 17
s 36678
+ 36679 1
= 36680 35600
imp 36681 89
all 36682
imp 36683 89
+ 35605 36678
= 450 36685
imp 36686 89
all 36687
imp 36688 89
imp 36689 89
imp 36684 36690
imp 36691 89
+ 1537 1
= 36693 35616
imp 36694 89
all 36695
imp 36696 89
+ 35621 1536
= 450 36698
imp 36699 89
all 36700
imp 36701 89
imp 36702 89
imp 36697 36703
imp 36704 89
subst 36705 598 1 35800 4599
subst 36692 605 5 35614 36706
mp 300 4599 36707
intro 36708
mp 35316 36677 36709
intro 36710
dne 36711
intro 36712
intro 36713
gen 36714
gen 36715
mp 14538 4599 36716
mp 36521 36717 4599
intro 36718
mp 36524 35314 36719
intro 36720
mp 36527 36625 36721
intro 36722
mp 36623 36624 36723
intro 36724
intro 36725
mp 36534 4599 35824
intro 36727
dne 36728
mp 35140 36726 36729
intro 36730
mp 36521 4599 4599
intro 36732
intro 36733
mp 36534 4599 36734
intro 36735
dne 36736
mp 36521 36731 36737
intro 36738
mp 36535 36739 4599
mp 36596 4599 36740
intro 36741
gen 36742
mp 36537 4599 36743
intro 36744
dne 36745
mp 36569 4599 36746
intro 36747
gen 36748
mp 36540 36542 36749
intro 36750
dne 36751
intro 36752
mp 848 4599 35854
intro 36754
dne 36755
mp 765 36753 36756
intro 36757
mp 846 4599 4599
intro 36759
intro 36760
mp 848 4599 36761
intro 36762
dne 36763
mp 846 36758 36764
intro 36765
mp 849 4599 4599
intro 36767
intro 36768
mp 851 4599 36769
intro 36770
dne 36771
mp 849 36766 36772
intro 36773
mp 851 4599 32647
intro 36775
dne 36776
mp 262 36774 36777
intro 36778
mp 852 36779 4599
mp 36533 4599 36780
intro 36781
gen 36782
mp 854 4599 36783
intro 36784
dne 36785
mp 36506 4599 36786
intro 36787
gen 36788
mp 857 4599 36789
intro 36790
dne 36791
intro 36792
gen 36793
gen 36794
mp 900 36479 36795
intro 36796
imp 10474 89
all 36798
spec 10857 5 10870
= 7 10010
imp 36801 89
all 36802
imp 36803 89
+ 10015 5
= 809 36805
imp 36806 89
all 36807
imp 36808 89
imp 36809 89
imp 36804 36810
imp 36811 89
= 7 10025
imp 36813 89
all 36814
imp 36815 89
+ 10030 5
= 605 36817
imp 36818 89
all 36819
imp 36820 89
imp 36821 89
imp 36816 36822
imp 36823 89
imp 36824 119
imp 10038 36825
* 649 605
s 36827
= 184 36828
imp 36829 89
all 36830
imp 36831 89
* 1 36828
+ 36833 17
= 776 36834
imp 36835 89
all 36836
imp 36837 89
imp 36838 89
imp 36832 36839
imp 36840 89
= 7 36828
imp 36842 89
all 36843
imp 36844 89
+ 36833 5
= 776 36846
imp 36847 89
all 36848
imp 36849 89
imp 36850 89
imp 36845 36851
imp 36852 89
imp 36853 119
imp 36841 36854
all 36855
* 384 776
s 36857
= 184 36858
imp 36859 89
all 36860
imp 36861 89
* 1 36858
+ 36863 17
= 809 36864
imp 36865 89
all 36866
imp 36867 89
imp 36868 89
imp 36862 36869
imp 36870 89
= 7 36858
imp 36872 89
all 36873
imp 36874 89
+ 36863 5
= 809 36876
imp 36877 89
all 36878
imp 36879 89
imp 36880 89
imp 36875 36881
imp 36882 89
imp 36883 119
imp 36871 36884
all 36885
all 36886
= 1418 548
imp 36888 89
all 36889
imp 36890 89
imp 36891 89
imp 546 36892
imp 36893 89
= 1418 703
imp 36895 89
all 36896
imp 36897 89
imp 36898 89
imp 702 36899
imp 36900 89
imp 36901 119
imp 36894 36902
all 36903
all 36904
all 36905
spec 716 450 4599
spec 36906 142 36907
spec 36887 17 36908
spec 36856 1 36909
spec 36826 5 36910
= 751 142
imp 36912 89
all 36913
imp 36914 89
= 648 450
imp 36916 89
all 36917
imp 36918 89
imp 36812 36824
imp 36919 36920
imp 769 35446
all 36922
spec 36923 17 4599
spec 36921 1 36924
mp 36915 36925 4599
mp 10474 36926 4599
mp 32373 36911 36927
mp 32544 36928 4599
subst 36812 1 5 36929 4599
mp 10462 4599 36930
intro 36931
gen 36932
mp 36799 36800 36933
intro 36934
dne 36935
intro 36936
intro 36937
intro 36938
gen 36939
gen 36940
gen 36941
gen 36942
gen 36943
gen 36944
gen 36945
mp 843 36797 36946
intro 36947
imp 449 369
imp 330 36949
all 36950
+ 11473 1
= 36952 5
imp 36953 89
all 36954
imp 36955 89
imp 36956 89
imp 36951 36957
imp 36958 89
imp 36959 89
imp 330 36960
imp 36961 89
imp 36962 89
all 36963
+ 22185 1
= 36965 5
imp 36966 89
all 36967
imp 36968 89
imp 36969 89
imp 372 36970
imp 36971 89
imp 36972 89
imp 330 36973
imp 36974 89
imp 36975 89
all 36976
imp 36977 89
spec 382 128 4599
spec 36978 5 36979
imp 818 281
imp 1028 36981
all 36982
all 36983
imp 36984 89
imp 1386 36985
imp 36986 89
imp 36987 89
all 36988
imp 36989 89
imp 36990 89
all 36991
imp 36992 89
imp 785 736
imp 769 36994
all 36995
all 36996
imp 36997 89
all 36998
imp 29676 369
imp 330 37000
all 37001
imp 818 736
imp 1028 37003
all 37004
all 37005
imp 37006 89
all 37007
imp 37008 89
imp 27428 37009
imp 37002 37010
imp 330 37011
imp 10815 736
imp 597 37013
all 37014
all 37015
imp 37016 89
all 37017
imp 37018 89
imp 29763 37019
imp 372 37020
imp 330 37021
all 37022
= 1527 607
imp 37024 89
all 37025
imp 37026 89
imp 37027 89
imp 604 37028
imp 37029 89
imp 37030 736
imp 597 37031
all 37032
all 37033
imp 37034 89
all 37035
imp 37036 89
imp 19188 37037
imp 372 37038
imp 330 37039
all 37040
all 37041
spec 749 142 4599
spec 37042 127 37043
spec 37023 17 37044
spec 37012 1 37045
mp 330 37046 4599
mp 36951 37047 4599
= 1620 11473
imp 37049 89
all 37050
imp 37051 89
= 1412 22185
imp 37053 89
all 37054
imp 37055 89
imp 36969 27428
imp 37056 37057
imp 123 29763
imp 29727 37059
all 37060
spec 140 142 4599
spec 37061 3329 37062
spec 37058 1 37063
= 3329 3329
spec 37050 5 4599
refl 3329
law 37067
mp 37065 37066 37068
intro 37069
mp 37052 37064 37070
mp 36956 37071 4599
mp 21143 37048 37072
imp 10815 281
imp 1207 37074
all 37075
all 37076
imp 37077 89
imp 3814 37078
imp 37079 89
imp 37080 89
all 37081
imp 37082 89
imp 37083 89
all 37084
imp 37085 89
= 648 4305
imp 37087 89
all 37088
imp 37089 89
+ 4310 142
= 5 37091
imp 37092 89
all 37093
imp 37094 89
imp 37095 89
imp 37090 37096
imp 37097 89
= 142 35129
imp 37099 89
all 37100
imp 37101 89
imp 37102 89
imp 35127 37103
imp 37104 89
= 127 35129
imp 37106 89
all 37107
imp 37108 89
imp 37109 89
imp 35127 37110
imp 37111 89
imp 37105 37112
imp 1028 37113
all 37114
all 37115
imp 37116 89
imp 37098 37117
imp 37118 89
imp 37119 89
all 37120
imp 29676 502
imp 330 37122
all 37123
imp 9680 583
imp 330 37125
all 37126
= 184 9837
imp 37128 89
all 37129
imp 37130 89
+ 9842 17
= 5 37132
imp 37133 89
all 37134
imp 37135 89
imp 37136 89
imp 37131 37137
imp 37138 89
= 450 607
imp 37140 89
all 37141
imp 37142 89
imp 37143 89
imp 604 37144
imp 37145 89
imp 37146 621
imp 1207 37147
all 37148
all 37149
imp 37150 89
imp 37139 37151
imp 37152 89
imp 37153 89
all 37154
imp 37155 89
imp 365 37156
imp 37127 37157
imp 579 37158
imp 365 454
imp 330 37160
all 37161
= 5 32537
imp 37163 89
all 37164
imp 37165 89
imp 37166 89
imp 32536 37167
imp 37168 89
= 598 778
imp 37170 89
all 37171
imp 37172 89
imp 37173 89
imp 775 37174
imp 37175 89
= 127 778
imp 37177 89
all 37178
imp 37179 89
imp 37180 89
imp 775 37181
imp 37182 89
imp 37176 37183
imp 597 37184
all 37185
all 37186
imp 37187 89
imp 37169 37188
imp 37189 89
imp 37190 89
all 37191
imp 37192 89
imp 449 37193
imp 37162 37194
imp 445 37195
all 37196
spec 637 1 4599
spec 636 5 37198
spec 37197 127 37199
spec 37159 17 37200
mp 326 37201 4599
mp 37124 37202 4599
= 36965 17
imp 37204 89
all 37205
imp 37206 89
= 128 22185
imp 37208 89
all 37209
imp 37210 89
+ 605 142
= 143 37212
imp 37213 89
all 37214
imp 37215 89
+ 37212 1
= 37217 5
imp 37218 89
all 37219
imp 37220 89
imp 37221 721
imp 37216 37222
spec 21146 11473 21147
spec 37223 5 37224
= 18460 11473
spec 37209 450 4599
spec 17783 450 17784
mp 37226 37227 37228
intro 37229
mp 37211 37225 37230
mp 37207 37231 4599
mp 132 37203 37232
imp 35468 281
imp 1757 37234
all 37235
all 37236
imp 37237 89
imp 18681 37238
imp 37239 89
imp 37240 89
all 37241
imp 37242 89
imp 37243 89
all 37244
imp 37245 89
spec 37244 1 4599
imp 818 37112
imp 1028 37248
all 37249
all 37250
imp 37251 89
imp 37098 37252
imp 37253 89
spec 37081 17 4599
mp 37098 4599 4599
= 450 35392
imp 37257 89
all 37258
imp 37259 89
imp 37260 89
imp 35391 37261
imp 37262 89
= 142 35392
imp 37264 89
all 37265
imp 37266 89
imp 37267 89
imp 35391 37268
imp 37269 89
imp 37263 37270
imp 4335 37271
= 450 778
imp 37273 89
all 37274
imp 37275 89
imp 37276 89
imp 775 37277
imp 37278 89
imp 37176 37279
imp 1757 37280
all 37281
spec 37282 5 4599
spec 37272 1 37283
mp 1028 37284 4599
imp 10345 37263
imp 4335 37286
imp 35468 37176
imp 1757 37288
all 37289
spec 37290 5 4599
spec 37287 1 37291
mp 1028 37292 4599
mp 818 37293 4599
mp 37105 37285 37294
intro 37295
intro 37296
gen 37297
gen 37298
mp 37251 37256 37299
intro 37300
mp 37254 37255 37301
intro 37302
mp 37083 37247 37303
intro 37304
intro 37305
mp 37116 4599 4599
intro 37307
intro 37308
mp 37118 4599 37309
intro 37310
dne 37311
mp 37116 37306 37312
intro 37313
intro 37256
intro 37315
mp 37118 4599 37316
intro 37317
dne 37318
mp 37098 37314 37319
intro 37320
mp 37119 37321 4599
mp 37246 4599 37322
intro 37323
gen 37324
mp 37121 37233 37325
intro 37326
dne 37327
mp 37086 4599 37328
intro 37329
gen 37330
mp 36999 37073 37331
intro 37332
dne 37333
intro 37334
mp 36956 4599 4599
intro 37336
intro 37337
mp 36958 4599 37338
intro 37339
dne 37340
mp 36956 37335 37341
intro 37342
mp 36951 4599 4599
intro 37344
intro 37345
mp 36958 4599 37346
intro 37347
dne 37348
mp 36951 37343 37349
intro 37350
mp 36959 4599 4599
intro 37352
intro 37353
mp 36961 4599 37354
intro 37355
dne 37356
mp 36959 37351 37357
intro 37358
mp 330 4599 4599
intro 37360
intro 37361
mp 36961 4599 37362
intro 37363
dne 37364
mp 330 37359 37365
intro 37366
mp 36962 37367 4599
mp 36993 4599 37368
intro 37369
gen 37370
mp 36964 36980 37371
intro 37372
dne 37373
gen 37374
gen 37375
gen 37376
gen 37377
mp 802 36948 37378
intro 37379
imp 785 37112
imp 2634 37381
all 37382
all 37383
imp 37384 89
all 37385
imp 37386 89
imp 365 37387
all 37388
spec 37388 5 4599
mp 26457 37390 26482
intro 37391
= 184 647
imp 37393 89
all 37394
imp 37395 89
imp 37396 37381
all 37397
all 37398
imp 37399 89
all 37400
imp 37401 89
imp 509 37402
imp 37388 37403
all 37404
imp 266 737
all 37406
all 37407
imp 37408 89
all 37409
imp 37410 89
imp 36390 37411
ind 37388
= 0 274
imp 37414 89
all 37415
imp 37416 89
imp 37417 89
imp 272 37418
imp 37419 89
imp 35136 37420
imp 266 37421
all 37422
all 37423
spec 37409 0 4599
mp 37424 37425 36408
intro 37426
intro 37427
mp 37412 37413 37428
mp 365 4599 4599
= 184 649
imp 37431 89
all 37432
imp 37433 89
imp 818 621
imp 37434 37435
all 37436
all 37437
imp 37438 89
all 37439
imp 37440 89
imp 35399 89
all 37442
imp 785 89
all 37444
imp 37445 89
= 809 274
imp 37447 89
all 37448
imp 37449 89
imp 37450 89
imp 272 37451
imp 37452 89
imp 37453 89
all 37454
imp 37455 89
all 37456
spec 421 450 4599
spec 37457 142 37458
spec 37446 5 37459
imp 10815 37183
imp 863 37461
all 37462
all 37463
imp 37464 89
all 37465
imp 37466 89
= 5 9703
imp 37468 89
all 37469
imp 37470 89
imp 37471 89
imp 9701 37472
imp 37473 89
imp 37279 37183
imp 769 37475
all 37476
all 37477
imp 37478 89
imp 37474 37479
imp 37480 89
imp 37481 89
all 37482
imp 29676 2685
imp 330 37484
all 37485
* 649 598
s 37487
= 184 37488
imp 37489 89
all 37490
imp 37491 89
* 1 37488
+ 37493 17
= 5 37494
imp 37495 89
all 37496
imp 37497 89
imp 37498 89
imp 37492 37499
imp 37500 89
= 598 811
imp 37502 89
all 37503
imp 37504 89
imp 37505 89
imp 808 37506
imp 37507 89
= 127 811
imp 37509 89
all 37510
imp 37511 89
imp 37512 89
imp 808 37513
imp 37514 89
imp 37508 37515
imp 1028 37516
all 37517
all 37518
imp 37519 89
imp 37501 37520
imp 37521 89
imp 37522 89
all 37523
imp 37524 89
imp 29676 37525
imp 37486 37526
imp 16309 37527
imp 365 3066
imp 330 37529
all 37530
= 5 10455
imp 37532 89
all 37533
imp 37534 89
imp 37535 89
imp 10453 37536
imp 37537 89
= 605 10808
imp 37539 89
all 37540
imp 37541 89
imp 37542 89
imp 10806 37543
imp 37544 89
= 127 10808
imp 37546 89
all 37547
imp 37548 89
imp 37549 89
imp 10806 37550
imp 37551 89
imp 37545 37552
imp 597 37553
all 37554
all 37555
imp 37556 89
imp 37538 37557
imp 37558 89
imp 37559 89
all 37560
imp 37561 89
imp 9680 37562
imp 37531 37563
imp 13209 37564
all 37565
= 776 607
imp 37567 89
all 37568
imp 37569 89
imp 37570 89
imp 604 37571
imp 37572 89
imp 37573 621
imp 597 37574
all 37575
all 37576
imp 37577 89
imp 593 37578
imp 37579 89
imp 37580 89
all 37581
imp 37582 89
imp 365 37583
imp 586 37584
imp 579 37585
all 37586
all 37587
spec 637 5 4599
spec 37588 127 37589
spec 37566 17 37590
spec 37528 1 37591
mp 445 37592 4599
imp 10008 2685
imp 330 37594
spec 37595 1 4599
mp 330 37596 4599
= 143 598
imp 37598 89
all 37599
imp 37600 89
imp 21143 123
imp 26562 37602
spec 140 1 4599
spec 139 127 37604
spec 37603 450 37605
mp 449 37606 4599
mp 37601 37607 4599
mp 9680 37597 37608
intro 37609
intro 37610
gen 37611
mp 457 37593 37612
= 2797 142
imp 37614 89
all 37615
imp 37616 89
imp 19188 123
imp 35585 37618
spec 139 598 37604
spec 37619 127 37620
= 7 9682
imp 37622 89
all 37623
imp 37624 89
+ 9687 5
= 776 37626
imp 37627 89
all 37628
imp 37629 89
imp 37630 89
imp 37625 37631
imp 37632 89
= 8 776
imp 37634 89
all 37635
imp 37636 89
imp 37633 37637
= 8 809
imp 37639 89
all 37640
imp 37641 89
imp 818 37642
all 37643
= 8 1418
imp 37645 89
all 37646
imp 37647 89
imp 10864 37648
all 37649
all 37650
spec 642 598 4599
spec 37651 450 37652
spec 37644 17 37653
spec 37638 1 37654
mp 35399 37655 4599
mp 10008 37621 37656
mp 37617 37657 4599
mp 449 37613 37658
imp 35468 37515
imp 19671 37660
all 37661
all 37662
imp 37663 89
all 37664
imp 37665 89
spec 37664 1 4599
imp 14294 89
= 751 605
imp 37669 89
all 37670
imp 37671 89
= 598 36876
imp 37673 89
all 37674
imp 37675 89
imp 37676 89
imp 36875 37677
imp 37678 89
= 142 36876
imp 37680 89
all 37681
imp 37682 89
imp 37683 89
imp 36875 37684
imp 37685 89
imp 37679 37686
imp 37672 37687
= 450 10808
imp 37689 89
all 37690
imp 37691 89
imp 37692 89
imp 10806 37693
imp 37694 89
imp 37545 37695
imp 1207 37696
all 37697
spec 37698 5 4599
spec 37688 1 37699
mp 769 37700 4599
* 384 1418
s 37702
= 7 37703
imp 37704 89
all 37705
imp 37706 89
* 1 37703
+ 37708 5
= 1527 37709
imp 37710 89
all 37711
imp 37712 89
imp 37713 89
imp 37707 37714
imp 37715 89
imp 37716 37679
imp 37672 37717
imp 35492 37545
imp 1207 37719
all 37720
spec 37721 5 4599
spec 37718 1 37722
mp 769 37723 4599
mp 10815 37724 4599
mp 37279 37701 37725
intro 37726
spec 35587 450 35588
spec 35054 450 35055
mp 863 37729 4599
mp 26567 37728 37730
mp 37668 37731 4599
mp 769 37727 37732
mp 37183 4599 37733
intro 37734
* 6 776
s 37736
= 184 37737
imp 37738 89
all 37739
imp 37740 89
* 1 37737
+ 37742 17
= 142 37743
imp 37744 89
all 37745
imp 37746 89
imp 37747 89
imp 37741 37748
imp 37749 89
subst 1118 5 450 4599 10506
* 859 809
s 37752
= 7 37753
imp 37754 89
all 37755
imp 37756 89
* 1 37753
+ 37758 5
= 1418 37759
imp 37760 89
all 37761
imp 37762 89
imp 37763 89
imp 37757 37764
imp 37765 89
= 7 10976
imp 37767 89
all 37768
imp 37769 89
+ 10981 5
= 142 37771
imp 37772 89
all 37773
imp 37774 89
imp 37775 89
imp 37770 37776
imp 37777 89
= 648 37753
imp 37779 89
all 37780
imp 37781 89
+ 37758 142
= 1418 37783
imp 37784 89
all 37785
imp 37786 89
imp 37787 89
imp 37782 37788
imp 37789 89
= 1428 10991
imp 37791 89
all 37792
imp 37793 89
+ 10996 450
= 1527 37795
imp 37796 89
all 37797
imp 37798 89
imp 37799 89
imp 37794 37800
imp 37801 89
= 7 10991
imp 37803 89
all 37804
imp 37805 89
+ 10996 5
= 1527 37807
imp 37808 89
all 37809
imp 37810 89
imp 37811 89
imp 37806 37812
imp 37813 89
imp 37814 13417
imp 37802 37815
= 184 11014
imp 37817 89
all 37818
imp 37819 89
+ 11019 17
= 1466 37821
imp 37822 89
all 37823
imp 37824 89
imp 37825 89
imp 37820 37826
imp 37827 89
= 7 11014
imp 37829 89
all 37830
imp 37831 89
+ 11019 5
= 1466 37833
imp 37834 89
all 37835
imp 37836 89
imp 37837 89
imp 37832 37838
imp 37839 89
imp 37840 119
imp 37828 37841
all 37842
* 384 1466
s 37844
= 184 37845
imp 37846 89
all 37847
imp 37848 89
* 1 37845
+ 37850 17
= 1429 37851
imp 37852 89
all 37853
imp 37854 89
imp 37855 89
imp 37849 37856
imp 37857 89
= 7 37845
imp 37859 89
all 37860
imp 37861 89
+ 37850 5
= 1429 37863
imp 37864 89
all 37865
imp 37866 89
imp 37867 89
imp 37862 37868
imp 37869 89
imp 37870 119
imp 37858 37871
all 37872
all 37873
= 1458 548
imp 37875 89
all 37876
imp 37877 89
imp 37878 89
imp 546 37879
imp 37880 89
= 1458 703
imp 37882 89
all 37883
imp 37884 89
imp 37885 89
imp 702 37886
imp 37887 89
imp 37888 119
imp 37881 37889
all 37890
all 37891
all 37892
spec 716 809 4599
spec 37893 776 37894
spec 37874 450 37895
spec 37843 127 37896
spec 37816 1 37897
mp 37790 37898 4599
mp 37766 37899 4599
subst 37778 127 1 37900 4599
intro 37901
* 6 1418
s 37903
= 184 37904
imp 37905 89
all 37906
imp 37907 89
* 1 37904
+ 37909 17
= 1527 37910
imp 37911 89
all 37912
imp 37913 89
imp 37914 89
imp 37908 37915
imp 37916 89
subst 3067 450 5 37751 22322
subst 37917 5 450 37918 4599
mp 37766 37902 37919
subst 37750 450 5 37751 37920
mp 37183 4599 37921
intro 37922
mp 37668 37735 37923
intro 37924
dne 37925
intro 37926
intro 37927
gen 37928
gen 37929
mp 37464 37667 37930
intro 37931
intro 37932
mp 37478 4599 4599
intro 37934
intro 37935
mp 37480 4599 37936
intro 37937
dne 37938
mp 37478 37933 37939
intro 37940
mp 37474 4599 4599
intro 37942
intro 37943
mp 37480 4599 37944
intro 37945
dne 37946
mp 37474 37941 37947
intro 37948
mp 37481 37949 4599
mp 37666 4599 37950
intro 37951
gen 37952
mp 37483 37659 37953
intro 37954
dne 37955
mp 37467 4599 37956
intro 37957
gen 37958
mp 37443 37460 37959
intro 37960
dne 37961
mp 37441 4599 37962
intro 37963
gen 37964
mp 37386 37430 37965
intro 37966
dne 37967
intro 37968
= 25 183
imp 37970 89
all 37971
imp 37972 89
imp 201 123
imp 37973 37974
spec 139 208 37604
spec 37975 17 37976
spec 117 1 4599
mp 117 37977 37978
mp 509 37979 4599
mp 365 37969 37980
intro 37981
intro 37982
gen 37983
mp 37405 37429 37984
mp 37389 37392 37985
intro 37986
intro 37987
intro 37988
gen 37989
gen 37990
gen 37991
gen 37992
mp 750 37380 37993
intro 37994
+ 556 5
= 37996 450
imp 37997 89
all 37998
imp 37999 89
imp 38000 89
imp 702 38001
imp 38002 89
+ 556 17
= 38004 450
imp 38005 89
all 38006
imp 38007 89
imp 38008 89
imp 546 38009
imp 38010 89
= 751 9697
imp 38012 89
all 38013
imp 38014 89
* 9697 1
+ 38016 127
= 38017 598
imp 38018 89
all 38019
imp 38020 89
imp 38021 89
imp 38015 38022
imp 38023 89
= 7 9697
imp 38025 89
all 38026
imp 38027 89
+ 38016 5
= 38029 598
imp 38030 89
all 38031
imp 38032 89
imp 38033 89
imp 38028 38034
imp 38035 89
imp 38036 2592
imp 38024 38037
* 37488 1
+ 38039 17
= 38040 605
imp 38041 89
all 38042
imp 38043 89
imp 38044 89
imp 37492 38045
imp 38046 89
= 7 37488
imp 38048 89
all 38049
imp 38050 89
+ 38039 5
= 38052 605
imp 38053 89
all 38054
imp 38055 89
imp 38056 89
imp 38051 38057
imp 38058 89
imp 38059 119
imp 38047 38060
all 38061
= 673 776
imp 38063 89
all 38064
imp 38065 89
imp 38066 89
imp 672 38067
imp 38068 89
= 390 776
imp 38070 89
all 38071
imp 38072 89
imp 38073 89
imp 388 38074
imp 38075 89
imp 38076 119
imp 38069 38077
all 38078
all 38079
spec 692 142 4599
spec 38080 267 38081
spec 38062 5 38082
spec 38038 1 38083
+ 9702 5
= 598 38085
imp 38086 89
all 38087
imp 38088 89
imp 38089 89
imp 38028 38090
imp 38091 89
imp 38092 38036
* 600 1
+ 38094 5
= 38095 605
imp 38096 89
all 38097
imp 38098 89
imp 38099 89
imp 604 38100
imp 38101 89
imp 614 38102
all 38103
= 776 274
imp 38105 89
all 38106
imp 38107 89
imp 38108 89
imp 272 38109
imp 38110 89
= 404 776
imp 38112 89
all 38113
imp 38114 89
imp 38115 89
imp 272 38116
imp 38117 89
imp 38111 38118
all 38119
all 38120
spec 697 142 4599
spec 38121 127 38122
spec 38104 17 38123
spec 38093 5 38124
mp 555 38125 4599
mp 38011 38084 38126
spec 38093 1 38124
mp 710 38128 4599
mp 38003 38127 38129
intro 38130
intro 38131
gen 38132
gen 38133
gen 38134
gen 38135
gen 38136
mp 717 37995 38137
intro 38138
mp 272 4599 4599
intro 38140
intro 38141
mp 280 4599 38142
intro 38143
dne 38144
mp 272 4599 38145
mp 278 4599 4599
intro 38147
intro 38148
mp 280 4599 38149
intro 38150
dne 38151
spec 38006 1 4599
* 514 5
+ 38154 17
= 38155 1
subst 3372 142 274 4599 8580
= 38155 42
= 556 547
spec 66 268 4599
spec 38159 1 38160
refl 404
law 38162
subst 38158 403 273 38161 38163
subst 38156 274 142 38157 38164
mp 405 38153 38165
intro 38166
mp 38008 4599 38167
intro 38168
gen 38169
mp 277 38152 38170
intro 38171
dne 38172
mp 408 38146 38173
intro 38174
intro 38175
gen 38176
gen 38177
gen 38178
gen 38179
mp 698 38139 38180
intro 38181
imp 659 89
all 38183
+ 654 17
= 655 38185
= 17096 3869
imp 38187 23058
spec 27546 17 27547
spec 38188 654 38189
+ 32231 142
= 38191 1
+ 33900 127
+ 32231 127
= 38193 38194
= 751 649
imp 38196 89
all 38197
imp 38198 89
= 648 859
imp 38200 89
all 38201
imp 38202 89
+ 1048 127
= 38204 598
+ 33900 142
= 38206 598
imp 38207 219
imp 38205 38208
imp 38203 38209
= 1428 1404
imp 38211 89
all 38212
imp 38213 89
+ 1211 142
= 38215 605
* 859 1
+ 38217 450
= 38218 605
imp 38219 219
imp 38216 38220
imp 38214 38221
all 38222
= 4319 1570
imp 38224 89
all 38225
imp 38226 89
+ 1761 450
= 38228 776
* 1404 1
+ 38230 17
= 38231 776
imp 38232 219
imp 38229 38233
imp 38227 38234
all 38235
all 38236
= 648 1535
imp 38238 89
all 38239
imp 38240 89
+ 1571 127
= 38242 809
* 1570 1
+ 38244 17
= 38245 809
imp 38246 219
imp 38243 38247
imp 38241 38248
all 38249
all 38250
all 38251
all 27477
spec 667 450 4599
spec 38253 142 38254
spec 38252 17 38255
spec 38237 127 38256
spec 38223 1 38257
spec 38210 5 38258
mp 38199 38259 4599
mp 659 38260 4599
mp 656 38261 4599
mp 123 13136 38262
= 1428 859
imp 38264 89
all 38265
imp 38266 89
= 38191 598
= 38193 598
imp 38269 365
imp 38268 38270
imp 38267 38271
= 4319 1404
imp 38273 89
all 38274
imp 38275 89
+ 1211 450
= 38277 605
+ 38217 142
= 38279 605
imp 38280 219
imp 38278 38281
imp 38276 38282
all 38283
= 1405 1570
imp 38285 89
all 38286
imp 38287 89
+ 1761 598
= 38289 776
imp 38290 38233
imp 38288 38291
all 38292
all 38293
spec 38252 127 38255
spec 38294 17 38295
spec 38284 5 38296
spec 38272 1 38297
mp 653 38298 4599
mp 656 38299 4599
mp 659 38300 4599
mp 219 38263 38301
subst 1118 5 1 38302 10506
subst 4079 1 5 38303 8179
refl 38185
law 38305
subst 38195 5 1 38304 38306
= 1 38204
refl 658
law 38309
subst 38308 658 450 4599 38310
subst 16482 658 38185 38307 38311
subst 38192 450 38185 38312 4599
mp 38186 38190 38313
mp 20128 4599 38314
intro 38315
gen 38316
mp 38184 4599 38317
intro 38318
dne 38319
mp 37 4599 38320
intro 38321
gen 38322
mp 676 4599 38323
intro 38324
dne 38325
intro 38326
mp 684 4599 4599
intro 38328
intro 38329
mp 686 4599 38330
intro 38331
dne 38332
mp 684 38327 38333
intro 38334
mp 388 4599 4599
intro 38336
intro 38337
mp 686 4599 38338
intro 38339
dne 38340
mp 388 38335 38341
intro 38342
mp 687 38343 4599
intro 38344
mp 677 4599 4599
intro 38346
intro 38347
mp 679 4599 38348
intro 38349
dne 38350
mp 677 38345 38351
intro 38352
intro 29550
intro 38354
mp 679 4599 38355
intro 38356
dne 38357
mp 672 38353 38358
intro 38359
mp 680 38360 4599
intro 38361
intro 38362
gen 38363
gen 38364
gen 38365
gen 38366
mp 693 38182 38367
intro 38368
s 38191
+ 38370 1
= 38371 38191
imp 38372 89
all 38373
imp 38374 89
spec 196 655 4599
+ 38204 1
= 38377 38191
imp 38378 89
all 38379
imp 38380 89
= 38371 38204
imp 38382 89
all 38383
imp 38384 89
+ 32574 450
s 38386
+ 38387 1
+ 9821 142
= 38388 38389
imp 38390 89
all 38391
imp 38392 89
+ 38389 1
= 38394 5
imp 38395 89
all 38396
imp 38397 89
= 38388 5
imp 38399 89
all 38400
imp 38401 89
imp 38398 38402
imp 38393 38403
* 1404 142
+ 38405 598
s 38406
+ 38407 1
= 38408 17
imp 38409 89
all 38410
imp 38411 89
= 38408 5
imp 38413 89
all 38414
imp 38415 89
imp 123 38416
imp 38412 38417
all 38418
s 655
spec 140 38420 4599
spec 38419 658 38421
spec 38404 655 38422
+ 32231 649
+ 38424 1
= 38425 38204
imp 38426 89
all 38427
imp 38428 89
= 38371 38424
imp 38430 89
all 38431
imp 38432 89
+ 32574 859
= 38388 38434
imp 38435 89
all 38436
imp 38437 89
+ 38434 1
= 38439 5
imp 38440 89
all 38441
imp 38442 89
imp 38443 38402
imp 38438 38444
+ 654 647
spec 38419 38446 38421
spec 38445 658 38447
+ 32231 647
+ 38449 1
= 38450 38424
imp 38451 89
all 38452
imp 38453 89
= 38371 38449
imp 38455 89
all 38456
imp 38457 89
+ 32574 649
= 38388 38459
imp 38460 89
all 38461
imp 38462 89
+ 38459 1
= 38464 5
imp 38465 89
all 38466
imp 38467 89
imp 38468 38402
imp 38463 38469
+ 654 384
spec 38419 38471 38421
spec 38470 38446 38472
= 38420 38471
= 38370 1
imp 38475 38402
spec 125 38420 4599
spec 38476 38471 38477
= 1 38449
addS 654 127
law 38480
refl 38471
law 38482
subst 38479 38471 38420 38481 38483
mp 38474 38478 38484
mp 38458 38473 38485
+ 32231 1
= 38487 32231
imp 38488 89
all 38489
imp 38490 89
+ 32574 1
= 38492 32574
imp 38493 89
all 38494
imp 38495 89
+ 32574 5
= 38464 38497
imp 38498 89
all 38499
imp 38500 89
imp 27607 38501
imp 38496 38502
+ 38405 1
= 38504 38405
imp 38505 89
all 38506
imp 38507 89
+ 38405 17
+ 38509 1
+ 38405 5
= 38510 38511
imp 38512 89
all 38513
imp 38514 89
imp 123 38515
imp 38508 38516
all 38517
+ 35740 1
= 38519 127
imp 38520 89
all 38521
imp 38522 89
+ 35740 17
+ 38524 1
= 38525 150
imp 38526 89
all 38527
imp 38528 89
imp 123 38529
imp 38523 38530
all 38531
all 38532
spec 159 654 4599
spec 38533 654 38534
spec 38518 384 38535
spec 38503 647 38536
spec 107 654 4599
mp 38491 38537 38538
mp 653 38539 4599
mp 38454 38486 38540
mp 38433 38448 38541
+ 1048 1
= 38543 38204
imp 38544 89
all 38545
imp 38546 89
= 38425 1048
imp 38548 89
all 38549
imp 38550 89
= 38439 9821
imp 38552 89
all 38553
imp 38554 89
= 36183 5
imp 38556 89
all 38557
imp 38558 89
imp 38559 38443
imp 38555 38560
+ 38405 1404
+ 38562 1
= 38563 17
imp 38564 89
all 38565
imp 38566 89
= 38563 5
imp 38568 89
all 38569
imp 38570 89
imp 123 38571
imp 38567 38572
all 38573
spec 140 38446 4599
spec 38574 657 38575
spec 38561 658 38576
* 649 183
+ 38578 1
= 38579 1048
imp 38580 89
all 38581
imp 38582 89
= 38425 38578
imp 38584 89
all 38585
imp 38586 89
* 859 384
= 38439 38588
imp 38589 89
all 38590
imp 38591 89
+ 38588 1
= 38593 5
imp 38594 89
all 38595
imp 38596 89
imp 38597 38443
imp 38592 38598
* 647 6
spec 38574 38600 38575
spec 38599 657 38601
= 38446 38600
= 38424 1
imp 38604 38443
spec 125 38446 4599
spec 38605 38600 38606
= 1 38578
mulS 647 5
law 38609
refl 38600
law 38611
subst 38608 38600 38446 38610 38612
mp 38603 38607 38613
mp 38587 38602 38614
= 38593 1211
imp 38616 89
all 38617
imp 38618 89
imp 21058 38619
imp 20238 38620
= 1405 1404
imp 38622 89
all 38623
imp 38624 89
= 36191 1761
imp 38626 89
all 38627
imp 38628 89
imp 123 38629
imp 38625 38630
all 38631
= 4276 127
imp 38633 89
all 38634
imp 38635 89
+ 22335 1
= 38637 163
imp 38638 89
all 38639
imp 38640 89
imp 123 38641
imp 38636 38642
all 38643
all 38644
spec 172 647 4599
spec 38645 647 38646
spec 38632 6 38647
spec 38621 1 38648
mp 20234 38649 20259
mp 201 38650 4599
mp 38583 38615 38651
mp 38551 38577 38652
= 658 658
spec 38545 17 4599
mp 38654 38655 38310
intro 38656
mp 38547 38653 38657
mp 38429 38542 38658
mp 38385 38423 38659
= 658 655
= 38204 1
imp 38662 38398
spec 125 658 4599
spec 38663 655 38664
= 1 38191
refl 655
law 38667
subst 38666 655 450 4599 38668
subst 38662 450 655 38669 4599
mp 38661 38665 38670
mp 38381 38660 38671
mp 38375 38376 38672
intro 38673
imp 219 89
spec 645 1 4599
spec 644 5 38676
mp 38675 38677 4599
mp 201 38674 38678
intro 38679
dne 38680
intro 38681
intro 38682
intro 38683
gen 38684
gen 38685
gen 38686
gen 38687
gen 38688
gen 38689
mp 668 38369 38690
intro 38691
imp 4079 89
spec 225 1 4599
spec 224 5 38694
mp 219 38695 29259
imp 2592 136
spec 125 5 4599
spec 38697 1 38698
subst 4079 1 5 4599 8179
mp 119 38699 38700
mp 123 4599 38701
intro 38702
mp 38693 38696 38703
intro 38704
gen 38705
gen 38706
mp 646 38692 38707
intro 38708
+ 5 273
= 38710 142
spec 26560 273 4599
* 5 514
+ 17 38713
= 38714 1
spec 15733 273 15734
subst 38715 274 142 38157 38716
mp 38711 38712 38717
intro 38718
mp 26562 4599 38719
intro 38720
gen 38721
mp 277 38152 38722
intro 38723
dne 38724
intro 38725
gen 38726
gen 38727
gen 38728
gen 38729
mp 643 38709 38730
intro 38731
s 27501
* 38733 1
* 9697 17
s 38735
= 38734 38736
imp 38737 89
all 38738
imp 38739 89
imp 2545 38740
all 38741
imp 38742 89
all 38743
imp 219 454
imp 330 38745
all 38746
* 6 598
s 38748
* 38749 1
* 4337 17
s 38751
= 38750 38752
imp 38753 89
all 38754
imp 38755 89
imp 509 38756
all 38757
imp 38758 89
all 38759
imp 38760 89
imp 38747 38761
imp 445 38762
spec 528 17 4599
spec 38763 5 38764
mp 579 38765 4599
mp 586 38766 4599
+ 9702 127
= 5 38768
imp 38769 89
all 38770
imp 38771 89
imp 38772 89
imp 38015 38773
imp 38774 89
imp 785 37183
imp 769 38776
all 38777
all 38778
imp 38779 89
imp 38775 38780
imp 38781 89
imp 38782 89
all 38783
imp 38784 89
s 38154
* 513 450
+ 38787 17
* 38786 38788
+ 450 38789
= 38790 548
imp 38791 89
all 38792
imp 38793 89
imp 38794 89
imp 546 38795
imp 38796 89
* 37488 127
s 38798
* 37487 605
+ 38800 142
* 38799 38801
+ 605 38802
= 38803 607
imp 38804 89
all 38805
imp 38806 89
imp 38807 89
imp 604 38808
imp 38809 89
imp 614 38810
imp 597 38811
all 38812
all 38813
imp 38814 89
imp 38797 38815
imp 38816 89
s 403
* 267 142
+ 38819 5
* 38818 38820
+ 142 38821
spec 38783 38822 4599
= 25 513
imp 38824 89
all 38825
imp 38826 89
imp 136 35053
spec 190 5 4599
spec 38828 267 38829
= 143 513
imp 38831 89
all 38832
imp 38833 89
imp 21143 136
imp 27420 38835
imp 123 721
imp 2101 38837
all 38838
spec 140 5 4599
spec 38839 127 38840
spec 38836 267 38841
mp 26476 38842 4599
+ 10210 1
= 38844 513
imp 38845 89
all 38846
imp 38847 89
= 143 10210
imp 38849 89
all 38850
imp 38851 89
= 1620 10392
imp 38853 89
all 38854
imp 38855 89
+ 10392 1
= 38857 5
imp 38858 89
all 38859
imp 38860 89
imp 38861 21143
imp 38856 38862
imp 123 27428
imp 29709 38864
all 38865
spec 140 127 4599
spec 38866 4277 38867
spec 38863 267 38868
= 127 4277
spec 29134 4277 29135
= 1 10210
spec 56 127 4599
refl 4277
law 38874
subst 38872 4277 127 38873 38875
mp 38870 38871 38876
mp 38852 38869 38877
= 143 142
imp 38879 89
all 38880
imp 38881 89
= 38857 654
imp 38883 89
all 38884
imp 38885 89
imp 21143 38886
imp 23868 38887
+ 21439 1
= 38889 1048
imp 38890 89
all 38891
imp 38892 89
imp 123 38893
imp 20320 38894
all 38895
= 38889 163
imp 38897 89
all 38898
imp 38899 89
imp 123 38900
imp 579 38901
all 38902
all 38903
spec 172 51 4599
spec 38904 183 38905
spec 38896 127 38906
spec 38888 127 38907
mp 23864 38908 23877
spec 107 127 4599
mp 38882 38909 38910
mp 38848 38878 38911
mp 38834 38843 38912
mp 38827 38830 38913
mp 546 4599 38914
* 1 38820
+ 38916 142
* 38917 268
+ 38918 5
= 38822 38919
spec 38792 38917 4599
s 556
* 38922 38788
+ 450 38923
* 1 38788
+ 38925 450
* 38926 514
+ 38927 17
= 38924 38928
s 38016
* 9696 598
+ 38931 5
* 38930 38932
+ 598 38933
* 1 38932
+ 38935 598
* 38936 9697
+ 38937 5
= 38934 38938
all 38939
s 38039
* 37487 17
+ 38942 5
* 38941 38943
+ 17 38944
* 1 38943
+ 38946 17
* 38947 37488
+ 38948 5
= 38945 38949
all 38950
all 38951
spec 541 267 4599
spec 38952 142 38953
spec 38940 5 38954
spec 38929 1 38955
mp 38920 38921 38956
intro 38957
mp 38794 38915 38958
intro 38959
mp 38797 4599 38960
= 38094 38802
imp 38962 89
all 38963
imp 38964 89
* 10449 1
= 38966 5
imp 38967 89
all 38968
imp 38969 89
= 8718 10455
imp 38971 89
all 38972
imp 38973 89
imp 38974 89
imp 10453 38975
imp 38976 89
imp 38970 38977
imp 10462 38978
+ 38931 127
* 38736 38980
= 184 10010
imp 38982 89
all 38983
imp 38984 89
+ 10015 17
= 809 38986
imp 38987 89
all 38988
imp 38989 89
imp 38990 89
imp 38985 38991
imp 38992 89
* 10010 1
= 38994 5
imp 38995 89
all 38996
imp 38997 89
+ 809 5
= 38999 38986
imp 39000 89
all 39001
imp 39002 89
imp 39003 89
imp 38985 39004
imp 39005 89
imp 38998 39006
imp 38993 39007
all 39008
* 10320 1
= 39010 5
imp 39011 89
all 39012
imp 39013 89
+ 1418 5
= 39015 10326
imp 39016 89
all 39017
imp 39018 89
imp 39019 89
imp 10324 39020
imp 39021 89
imp 39014 39022
imp 10333 39023
all 39024
all 39025
+ 1527 5
= 39027 548
imp 39028 89
all 39029
imp 39030 89
imp 39031 89
imp 546 39032
imp 39033 89
imp 560 39034
imp 10356 39035
all 39036
all 39037
all 39038
spec 574 598 4599
spec 39039 450 39040
spec 39026 5 39041
spec 39009 1 39042
spec 38979 38981 39043
mp 614 39044 4599
= 38094 38799
imp 39046 89
all 39047
imp 39048 89
* 10839 142
s 39050
= 38966 39051
imp 39052 89
all 39053
imp 39054 89
* 39051 5
= 38966 39056
imp 39057 89
all 39058
imp 39059 89
imp 39055 39060
= 38994 17
imp 39062 89
all 39063
imp 39064 89
= 38994 69
imp 39066 89
all 39067
imp 39068 89
imp 39065 39069
all 39070
spec 350 38733 4599
spec 39071 38736 39072
spec 39061 38980 39073
* 6 605
s 39075
* 39076 1
= 39077 39051
imp 39078 89
all 39079
imp 39080 89
imp 10152 39081
spec 39082 5 4599
mp 597 39083 4599
mp 39049 39074 39084
mp 38965 39045 39085
intro 39086
intro 39087
gen 39088
gen 39089
mp 38814 38961 39090
intro 39091
mp 38817 38823 39092
intro 39093
mp 38785 4599 39094
intro 39095
gen 39096
mp 38744 38767 39097
intro 39098
dne 39099
intro 39100
intro 39101
intro 39102
gen 39103
gen 39104
gen 39105
gen 39106
mp 638 38732 39107
intro 39108
mp 546 4599 4599
intro 39110
intro 39111
mp 554 4599 39112
intro 39113
dne 39114
mp 546 4599 39115
mp 552 4599 4599
intro 39117
intro 39118
mp 554 4599 39119
intro 39120
dne 39121
= 17910 38768
imp 39123 89
all 39124
imp 39125 89
= 38016 17
imp 39127 89
all 39128
+ 37493 142
= 17912 39130
imp 39131 89
all 39132
imp 39133 89
* 8 9697
+ 39135 127
= 17910 39136
spec 39132 8 4599
* 18 37488
+ 39139 142
= 3869 39140
* 5 9697
+ 39142 127
subst 2788 598 39143 4599 33577
* 17 37488
+ 39145 142
+ 39146 1
= 39147 39140
* 37488 5
= 1 39149
refl 38016
law 39151
subst 39150 38016 17 4599 39152
subst 1238 17 38016 39153 8567
+ 39146 39149
= 39155 1
* 1 26180
* 5 26180
+ 905 127
+ 39158 39159
+ 5 39160
+ 19724 39161
+ 39157 39162
+ 1 39163
= 1 39140
= 39140 1
+ 39158 905
+ 5 39167
+ 19724 39168
+ 39157 39169
+ 1 39170
+ 39171 127
* 5 20853
* 17 20853
+ 39174 17615
+ 17 39175
+ 1851 39176
+ 39173 39177
+ 5 39178
+ 39179 142
= 39180 1
+ 39170 127
+ 1 39182
+ 39178 142
+ 5 39184
= 39185 8
= 39184 1
+ 39169 127
+ 39157 39188
+ 39177 142
+ 39173 39190
+ 39173 1
= 39191 39192
= 39190 1
+ 39168 127
+ 19724 39195
+ 39176 142
+ 1851 39197
+ 1851 1
= 39198 39199
= 39197 1
+ 39167 127
+ 5 39202
+ 39175 142
+ 17 39204
= 39205 25
+ 39175 1
+ 17615 1
+ 39174 39208
= 39207 39209
* 127 20859
+ 39211 5
+ 39212 1
+ 39211 8
= 39213 39214
all 39215
spec 23 39158 4599
spec 39216 905 39217
spec 39210 127 39218
refl 39203
law 39220
subst 39206 39202 39160 39219 39221
+ 39176 1
+ 17 39207
= 39223 39224
spec 15762 39167 15763
spec 39225 127 39226
subst 39201 39203 39161 39222 39227
refl 39196
law 39229
subst 39200 39195 39161 39228 39230
+ 39177 1
+ 1851 39223
= 39232 39233
+ 28325 5
+ 39235 1
+ 28325 8
= 39236 39237
all 39238
spec 23 19724 4599
spec 39239 39168 39240
spec 39234 127 39241
subst 39194 39196 39162 39231 39242
refl 39189
law 39244
subst 39193 39188 39162 39243 39245
+ 39178 1
+ 39173 39232
= 39247 39248
* 17 20859
+ 39250 5
+ 39251 1
+ 39250 8
= 39252 39253
all 39254
spec 23 39157 4599
spec 39255 39169 39256
spec 39249 127 39257
subst 39187 39189 39163 39246 39258
refl 39183
law 39260
subst 39186 39182 39163 39259 39261
+ 39179 1
+ 5 39247
= 39263 39264
spec 22 39170 15696
spec 39265 127 39266
subst 39181 39183 39164 39262 39267
= 39140 17096
= 39139 1
+ 26180 450
+ 51 39271
* 13 39272
+ 20853 598
+ 51 39274
* 15664 39275
= 39276 1
+ 39157 19724
+ 1 39278
+ 39279 39168
+ 39173 1851
+ 5 39281
+ 39282 39176
= 39283 1
+ 39278 39168
+ 1 39285
+ 39281 39176
+ 5 39287
= 39288 8
+ 39281 1
+ 39173 39199
= 39290 39291
spec 39255 19724 39256
spec 39292 39168 39293
refl 39286
law 39295
subst 39289 39285 39170 39294 39296
+ 39282 1
+ 5 39290
= 39298 39299
spec 22 39278 15696
spec 39300 39168 39301
subst 39284 39286 39171 39297 39302
* 1 39272
* 5 39272
+ 39304 39305
* 5 39275
* 17 39275
+ 39307 39308
= 39309 1
+ 39279 39305
+ 39282 39308
= 39312 39298
= 39308 1
* 5 51
* 5 39271
+ 39315 39316
* 17 39274
+ 17682 39318
= 39319 1
+ 5 39316
+ 17 39318
= 39322 25
+ 20853 1
* 17 39324
+ 39174 70
= 39325 39326
* 127 8
+ 163 339
= 39328 39329
all 39330
spec 74 5 4599
spec 39331 26180 39332
spec 39327 450 39333
refl 39321
law 39335
subst 39323 39316 39167 39334 39336
+ 1 39318
= 39319 39338
refl 39317
law 39340
subst 39339 39315 5 31481 39341
subst 39320 39321 39168 39337 39342
* 17 317
+ 17682 70
= 39344 39345
spec 39331 51 39332
spec 39346 39271 39347
subst 39314 39317 39168 39343 39348
refl 39311
law 39350
subst 39313 39305 39168 39349 39351
+ 1 39308
= 39309 39353
= 39307 1
* 1 39271
+ 52 39356
* 5 39274
+ 39315 39358
= 39359 1
+ 1 39356
+ 5 39358
= 39362 8
* 5 39324
+ 39173 59
= 39364 39365
spec 74 1 4599
spec 73 26180 39367
spec 39366 450 39368
refl 39361
law 39370
subst 39363 39356 39278 39369 39371
+ 1 39358
= 39359 39373
spec 53 1 4599
refl 39357
law 39376
subst 39374 52 1 39375 39377
subst 39360 39361 39279 39372 39378
* 5 317
+ 39315 59
= 39380 39381
spec 73 51 39367
spec 39382 39271 39383
subst 39355 39357 39279 39379 39384
refl 39306
law 39386
subst 39354 39304 39279 39385 39387
subst 39310 39311 39280 39352 39388
* 15664 1
+ 59 70
= 39390 39391
spec 80 1 4599
spec 79 5 39393
spec 39392 39272 39394
subst 39277 39306 39280 39389 39395
subst 39277 39280 39171 39303 39396
* 13 9697
* 15664 37488
= 39399 39390
= 37488 1
+ 39271 51
+ 39274 51
= 39403 1
+ 26180 15662
+ 20853 317
+ 51 39324
= 39406 39407
+ 20859 8
+ 5 20871
= 39409 39410
all 39411
spec 34 26180 4599
spec 39412 51 39413
spec 39408 450 39414
+ 26180 15705
+ 20853 15709
= 39417 39324
refl 39416
law 39419
subst 39418 15705 15662 15708 39420
+ 39274 1
+ 20853 1412
= 39422 39423
+ 20859 5
+ 39425 1
= 39426 39409
all 39427
spec 23 26180 4599
spec 39428 450 39429
spec 39424 51 39430
subst 39404 39416 39405 39421 39431
subst 39404 39405 39272 39415 39432
s 39271
= 1 39403
+ 39271 0
s 39436
+ 39274 0
s 39438
= 39439 208
add0 39271
law 39441
refl 39437
law 39443
subst 39440 39436 39271 39442 39444
addS 39271 0
law 39446
subst 39404 39437 39434 39445 39447
refl 39402
law 39449
subst 39435 39402 39434 39448 39450
= 37488 208
= 37487 1
* 17036 450
* 15662 598
= 39455 1
+ 450 26180
spec 15706 26180 15707
+ 10392 26180
+ 10195 20853
+ 1 20853
= 39460 39461
spec 56 450 4599
refl 39459
law 39464
subst 39462 10392 450 39463 39465
* 15662 1
+ 55 2063
= 39467 39468
spec 17748 142 17749
spec 39469 450 39470
subst 39456 39459 39457 39466 39471
subst 39456 39457 39271 39458 39472
= 37487 18718
refl 9696
law 39475
subst 39474 647 17036 20969 39476
subst 39453 39454 39271 39473 39477
refl 9697
law 39479
subst 39452 9696 39271 39478 39480
subst 39401 39434 39402 39451 39481
subst 39401 39402 39272 39433 39482
refl 39398
law 39484
subst 39400 9697 39272 39483 39485
= 39139 37493
refl 39135
law 39488
subst 39487 8 13 15735 39489
subst 39270 39398 39273 39486 39490
subst 39270 39273 39171 39397 39491
refl 39136
law 39493
subst 39269 39135 39171 39492 39494
subst 39166 39172 39164 39268 39495
subst 39165 39136 39164 39496 39494
+ 39161 39279
+ 17615 142
+ 39174 39499
+ 17 39500
+ 39501 39282
= 39502 1
+ 19724 39160
+ 39157 39504
+ 1 39505
+ 5 39506
+ 1851 39500
+ 39173 39508
+ 5 39509
+ 17 39510
= 39511 1
+ 5 39505
+ 1 39513
+ 17 39509
+ 5 39515
= 39516 8
= 39515 1
+ 5 39504
+ 39157 39519
+ 17 39508
+ 39173 39521
= 39522 39192
+ 17 39199
+ 1851 25
= 39524 39525
spec 15687 19724 15688
spec 39526 39160 39527
refl 39520
law 39529
subst 39523 39519 39162 39528 39530
+ 17 39192
+ 39173 25
= 39532 39533
spec 15687 39157 15688
spec 39534 39504 39535
subst 39518 39520 39163 39531 39536
refl 39514
law 39538
subst 39517 39513 39163 39537 39539
spec 32 39505 15782
subst 39512 39514 39164 39540 39541
+ 39160 39279
+ 5 39543
+ 39500 39282
+ 17 39545
= 39546 25
= 39545 1
+ 19724 39159
+ 39157 39549
+ 1 39550
+ 39158 39551
+ 1851 39499
+ 39173 39553
+ 5 39554
+ 39174 39555
= 39556 1
+ 39158 39550
+ 1 39558
+ 39174 39554
+ 5 39560
= 39561 8
= 39560 1
+ 39158 39549
+ 39157 39564
+ 39174 39553
+ 39173 39566
= 39567 39192
+ 39174 39199
+ 39174 1
+ 1851 39570
= 39569 39571
+ 39211 1
+ 5 39573
= 39214 39574
all 39575
spec 34 39158 4599
spec 39576 19724 39577
spec 39572 39159 39578
refl 39565
law 39580
subst 39568 39564 39504 39579 39581
+ 39174 39192
+ 39173 39570
= 39583 39584
spec 39576 39157 39577
spec 39585 39549 39586
subst 39563 39565 39505 39582 39587
refl 39559
law 39589
subst 39562 39558 39505 39588 39590
+ 39174 8
+ 5 39570
= 39592 39593
spec 39576 1 39577
spec 39594 39550 39595
subst 39557 39559 39506 39591 39596
+ 39159 39279
+ 39158 39598
+ 39499 39282
+ 39174 39600
= 39601 39570
= 39600 1
+ 19724 127
+ 39157 39604
+ 1 39605
+ 905 39606
+ 1851 142
+ 39173 39608
+ 5 39609
+ 17615 39610
= 39611 1
+ 905 39605
+ 1 39613
+ 17615 39609
+ 5 39615
= 39616 8
= 39615 1
+ 905 39604
+ 39157 39619
+ 17615 39608
+ 39173 39621
= 39622 39192
+ 17615 39199
+ 1851 39208
= 39624 39625
+ 17630 8
+ 5 17836
= 39627 39628
all 39629
spec 34 905 4599
spec 39630 19724 39631
spec 39626 127 39632
refl 39620
law 39634
subst 39623 39619 39549 39633 39635
+ 17615 39192
+ 39173 39208
= 39637 39638
spec 39630 39157 39631
spec 39639 39604 39640
subst 39618 39620 39550 39636 39641
refl 39614
law 39643
subst 39617 39613 39550 39642 39644
+ 17615 8
+ 5 39208
= 39646 39647
spec 39630 1 39631
spec 39648 39605 39649
subst 39612 39614 39551 39645 39650
+ 127 39279
+ 905 39652
+ 142 39282
+ 17615 39654
= 39655 39208
= 39654 1
+ 127 39278
+ 1 39658
+ 142 39281
+ 5 39660
= 39661 8
= 39660 1
+ 127 19724
+ 39157 39664
+ 142 1851
+ 39173 39666
= 39667 39192
spec 17097 19724 17098
refl 39665
law 39670
subst 39668 39664 39604 39669 39671
+ 142 39192
+ 39173 143
= 39673 39674
spec 17043 39157 17044
spec 39675 19724 39676
subst 39663 39665 39605 39672 39677
refl 39659
law 39679
subst 39662 39658 39605 39678 39680
spec 17043 1 17044
spec 17823 39278 39682
subst 39657 39659 39606 39681 39683
refl 39653
law 39685
subst 39656 39652 39606 39684 39686
+ 39499 1
+ 17615 143
= 39688 39689
+ 17630 5
+ 39691 1
= 39692 39627
all 39693
spec 23 905 4599
spec 39694 127 39695
spec 39690 39279 39696
subst 39603 39653 39607 39687 39697
subst 39603 39607 39551 39651 39698
refl 39599
law 39700
subst 39602 39598 39551 39699 39701
+ 39500 1
+ 39174 39688
= 39703 39704
spec 39216 39159 39217
spec 39705 39279 39706
subst 39548 39599 39552 39702 39707
subst 39548 39552 39506 39597 39708
refl 39544
law 39710
subst 39547 39543 39506 39709 39711
+ 39501 1
+ 17 39703
= 39713 39714
spec 15762 39160 15763
spec 39715 39279 39716
subst 39503 39544 39507 39712 39717
subst 39503 39507 39164 39542 39718
+ 39161 38016
+ 39501 39149
= 39721 39713
= 39149 1
* 39272 1
* 39275 5
= 39725 1
* 39271 1
+ 55 39727
* 39274 5
+ 248 39729
= 39730 1
+ 1 39727
+ 5 39729
= 39733 8
= 39729 1
+ 31021 2063
* 20853 5
+ 39737 26254
= 39738 1
+ 39157 2063
+ 39173 26254
= 39741 39192
= 2263 18718
spec 66 450 4599
spec 39743 1 39744
refl 39740
law 39746
subst 39742 2063 19724 39745 39747
= 39738 29279
= 39737 1
* 142 19724
* 450 1851
= 39752 1
* 3734 450
* 905 1
* 5 2063
= 39755 39756
spec 85 142 19451
spec 39757 450 39758
* 1087 450
* 2451 598
= 39761 18718
spec 30991 1 30992
refl 39760
law 39764
subst 39762 1087 3734 39763 39765
= 1 39761
spec 32818 1 32819
spec 25481 450 39768
subst 39767 39760 39751 39769 39765
subst 39753 39760 39754 39766 39770
subst 39753 39754 39157 39759 39771
* 450 26254
= 39773 2063
refl 31022
law 39775
subst 39774 2063 19724 39745 39776
* 20853 1
* 450 2263
= 39778 39779
spec 32818 450 32819
spec 39780 1 39781
subst 39750 31022 39751 39777 39782
subst 39750 39751 39157 39772 39783
refl 39736
law 39785
subst 39749 31021 39157 39784 39786
subst 39739 39740 39278 39748 39787
* 39274 1
+ 39778 2263
= 39789 39790
* 39425 1
* 20859 1
+ 39793 59
= 39792 39794
all 39795
spec 80 26180 4599
spec 39796 450 39797
spec 39791 1 39798
subst 39735 39736 39278 39788 39799
refl 39732
law 39801
subst 39734 39727 39278 39800 39802
+ 1 39729
= 39730 39804
refl 39728
law 39806
subst 39805 55 1 18355 39807
subst 39731 39732 39279 39803 39808
* 39275 1
+ 55 39789
= 39810 39811
spec 17748 39271 17749
spec 39812 1 39813
subst 39726 39728 39279 39809 39814
= 39149 64
subst 39816 9697 39272 39483 39152
subst 39723 39724 39279 39815 39817
refl 39720
law 39819
subst 39722 38016 39279 39818 39820
+ 1 39149
= 39155 39822
= 39146 1
= 39146 17096
= 39145 1
= 39145 70
refl 39142
law 39828
subst 39827 9697 39272 39483 39829
subst 39826 39305 39168 39349 39830
refl 39143
law 39832
subst 39825 39142 39168 39831 39833
subst 39824 39195 39161 39228 39834
+ 39143 38016
refl 39836
law 39837
subst 39823 39143 39161 39835 39838
subst 39156 39720 39498 39821 39839
subst 39156 39498 39164 39719 39840
subst 39156 39164 39136 39497 39841
subst 39148 38016 17 39154 39842
subst 39141 39143 598 39144 39843
mp 39137 39138 39844
intro 39845
mp 39134 4599 39846
intro 39847
gen 39848
mp 39129 4599 39849
intro 39850
dne 39851
mp 39126 4599 39852
intro 39853
gen 39854
mp 551 39122 39855
intro 39856
dne 39857
mp 565 39116 39858
intro 39859
intro 39860
intro 39861
gen 39862
gen 39863
gen 39864
gen 39865
gen 39866
mp 575 39109 39867
intro 39868
* 752 2578
+ 127 39870
= 39871 1
* 127 127
* 17 39873
* 1 39874
+ 17 2705
+ 5 39876
+ 39875 39877
+ 25432 39878
+ 19445 39879
+ 64 39880
* 5 2578
+ 39882 127
* 39883 647
+ 39884 17
= 1 39885
= 39885 1
+ 39875 39876
+ 25432 39888
+ 19445 39889
+ 64 39890
+ 39891 5
* 5 2700
* 142 142
* 127 39894
* 5 39895
+ 127 18356
+ 39896 39897
+ 25434 39898
+ 39893 39899
+ 19434 39900
+ 39901 17
= 39902 1
+ 39890 5
+ 64 39904
+ 39900 17
+ 19434 39906
+ 19434 1
= 39907 39908
= 39906 1
+ 39889 5
+ 19445 39911
+ 39899 17
+ 39893 39913
+ 39893 1
= 39914 39915
= 39913 1
+ 39888 5
+ 25432 39918
+ 39898 17
+ 25434 39920
+ 25434 1
= 39921 39922
= 39920 1
+ 39876 5
+ 39875 39925
+ 39897 17
+ 39896 39927
+ 39896 1
= 39928 39929
= 39927 1
+ 5 2705
+ 17 39932
spec 22455 2705 22456
+ 2705 5
+ 17 39935
+ 18356 17
+ 127 39937
= 39938 128
+ 18356 1
+ 1 18356
= 39940 39941
spec 15 2705 4599
spec 39942 5 39943
refl 39936
law 39945
subst 39939 39935 39932 39944 39946
+ 39897 1
+ 127 39940
= 39948 39949
spec 17874 2705 17875
spec 39950 5 39951
subst 39931 39936 39933 39947 39952
subst 39931 39933 39877 39934 39953
refl 39926
law 39955
subst 39930 39925 39877 39954 39956
+ 39898 1
+ 39896 39948
= 39958 39959
* 450 450
* 142 39961
* 17 39962
+ 39963 5
+ 39964 1
+ 39963 8
= 39965 39966
all 39967
spec 23 39875 4599
spec 39968 39876 39969
spec 39960 5 39970
subst 39924 39926 39878 39957 39971
refl 39919
law 39973
subst 39923 39918 39878 39972 39974
+ 39899 1
+ 25434 39958
= 39976 39977
* 17 26180
+ 39979 5
+ 39980 1
+ 39979 8
= 39981 39982
all 39983
spec 23 25432 4599
spec 39984 39888 39985
spec 39978 5 39986
subst 39917 39919 39879 39975 39987
refl 39912
law 39989
subst 39916 39911 39879 39988 39990
+ 39900 1
+ 39893 39976
= 39992 39993
* 17 986
+ 39995 5
+ 39996 1
+ 39995 8
= 39997 39998
all 39999
spec 23 19445 4599
spec 40000 39889 40001
spec 39994 5 40002
subst 39910 39912 39880 39991 40003
refl 39905
law 40005
subst 39909 39904 39880 40004 40006
+ 39901 1
+ 19434 39992
= 40008 40009
+ 39935 1
+ 2705 8
= 40011 40012
all 40013
spec 23 64 4599
spec 40014 39890 40015
spec 40010 5 40016
subst 39903 39905 39881 40007 40017
= 39885 42
= 39884 1
+ 25432 17
+ 64 40021
* 40022 17074
+ 25434 127
+ 19434 40024
* 40025 17036
= 40026 1
+ 64 19445
+ 40028 39889
+ 19434 39893
+ 40030 1
+ 19434 39915
= 40031 40032
spec 40014 19445 40015
spec 40033 39889 40034
* 64 17074
* 40021 17074
+ 40036 40037
* 19434 17036
* 40024 17036
+ 40039 40040
= 40041 1
+ 40028 40037
+ 40030 40040
= 40044 40031
= 40040 1
+ 25432 39875
+ 40047 39876
+ 25434 39896
+ 40049 1
+ 25434 39929
= 40050 40051
spec 39984 39875 39985
spec 40052 39876 40053
* 25432 17074
* 17 17074
+ 40055 40056
* 25434 17036
* 127 17036
+ 40058 40059
= 40060 1
+ 40047 40056
+ 40049 40059
= 40063 40050
= 40059 1
+ 17682 2705
+ 17684 18356
= 40067 39941
refl 40066
law 40069
subst 40068 17682 17 17688 40070
spec 17694 127 17700
subst 40065 40066 39876 40071 40072
refl 40062
law 40074
subst 40064 40056 39876 40073 40075
+ 1 40059
= 40060 40077
= 40058 1
* 25432 51
* 25432 127
+ 40080 40081
* 25434 51
* 25434 142
+ 40083 40084
= 40085 1
+ 25432 40081
+ 25434 40084
= 40088 39922
= 40084 1
* 2705 127
* 1 40091
* 18356 142
* 5 40093
= 40094 59
spec 26428 127 26429
refl 40092
law 40097
subst 40095 40091 39874 40096 40098
* 25434 1
* 5 26426
= 40100 40101
spec 85 2705 19451
spec 40102 127 40103
subst 40090 40092 39875 40099 40104
refl 40087
law 40106
subst 40089 40081 39875 40105 40107
+ 1 40084
= 40085 40109
spec 53 25432 4599
refl 40082
law 40112
subst 40110 40080 25432 40111 40113
subst 40086 40087 40047 40108 40114
* 25434 317
+ 40083 40100
= 40116 40117
* 39979 8
* 39979 5
* 39979 1
+ 40120 40121
= 40119 40122
all 40123
spec 74 25432 4599
spec 40124 51 40125
spec 40118 127 40126
subst 40079 40082 40047 40115 40127
refl 40057
law 40129
subst 40078 40055 40047 40128 40130
subst 40061 40062 40048 40076 40131
* 40024 1
+ 40100 339
= 40133 40134
* 39980 1
+ 40121 59
= 40136 40137
all 40138
spec 80 25432 4599
spec 40139 17 40140
spec 40135 17074 40141
subst 40046 40057 40048 40132 40142
subst 40046 40048 39889 40054 40143
refl 40043
law 40145
subst 40045 40037 39889 40144 40146
+ 1 40040
= 40041 40148
= 40039 1
* 64 51
+ 40151 19294
* 19434 51
+ 40153 19435
= 40154 1
+ 64 19294
+ 19434 19435
= 40157 39908
refl 40156
law 40159
subst 40158 19294 19445 19453 40160
+ 1 19435
= 40154 40162
spec 53 64 4599
refl 40152
law 40165
subst 40163 40151 64 40164 40166
subst 40155 40156 40028 40161 40167
* 19434 317
+ 40153 19448
= 40169 40170
* 2705 8
+ 33461 26394
= 40172 40173
all 40174
spec 74 64 4599
spec 40175 51 40176
spec 40171 127 40177
subst 40150 40152 40028 40168 40178
refl 40038
law 40180
subst 40149 40036 40028 40179 40181
subst 40042 40043 40029 40147 40182
* 40025 1
+ 19448 40133
= 40184 40185
* 39935 1
+ 26394 59
= 40187 40188
all 40189
spec 80 64 4599
spec 40190 40021 40191
spec 40186 17074 40192
subst 40027 40038 40029 40183 40193
subst 40027 40029 39891 40035 40194
* 40022 384
* 40025 647
= 40197 40184
refl 40196
law 40199
subst 40198 384 17074 36151 40200
* 1 647
= 39884 40202
= 39883 1
+ 64 25432
+ 40205 17
+ 19434 25434
+ 40207 1
+ 19434 39922
= 40208 40209
spec 40014 25432 40015
spec 40210 17 40211
= 39883 3869
= 39882 1
* 1 39932
* 5 25
+ 19434 59
= 40216 40217
spec 73 5 39367
spec 40218 2705 40219
= 39882 59
= 2578 1
= 2578 42
refl 531
law 40224
subst 40223 434 2705 19952 40225
subst 40222 39935 39932 39944 40226
refl 534
law 40228
subst 40221 531 39932 40227 40229
subst 40214 40215 40205 40220 40230
refl 535
law 40232
subst 40213 534 40205 40231 40233
subst 40204 40206 40022 40212 40234
refl 536
law 40236
subst 40203 535 40022 40235 40237
subst 40020 40196 40023 40201 40238
subst 40020 40023 39891 40195 40239
refl 537
law 40241
subst 40019 536 39891 40240 40242
subst 39887 39892 39881 40018 40243
subst 39886 537 39881 40244 40242
+ 39875 39932
+ 25432 40246
+ 19445 40247
+ 64 40248
+ 17 40249
+ 17 18356
+ 39896 40251
+ 25434 40252
+ 39893 40253
+ 19434 40254
+ 127 40255
= 40256 1
+ 17 40248
+ 64 40258
+ 127 40254
+ 19434 40260
= 40261 39908
= 40260 1
+ 17 40247
+ 19445 40264
+ 127 40253
+ 39893 40266
= 40267 39915
= 40266 1
+ 17 40246
+ 25432 40270
+ 127 40252
+ 25434 40272
= 40273 39922
= 40272 1
+ 39875 39933
+ 127 40251
+ 39896 40277
= 40278 39929
refl 40276
law 40280
subst 40279 39933 39877 39934 40281
+ 127 39929
+ 39896 128
= 40283 40284
spec 17824 39875 17825
spec 40285 39932 40286
subst 40275 40276 39878 40282 40287
refl 40271
law 40289
subst 40274 40270 39878 40288 40290
+ 127 39922
+ 25434 128
= 40292 40293
spec 17824 25432 17825
spec 40294 40246 40295
subst 40269 40271 39879 40291 40296
refl 40265
law 40298
subst 40268 40264 39879 40297 40299
+ 127 39915
+ 39893 128
= 40301 40302
spec 17824 19445 17825
spec 40303 40247 40304
subst 40263 40265 39880 40300 40305
refl 40259
law 40307
subst 40262 40258 39880 40306 40308
+ 127 39908
+ 19434 128
= 40310 40311
spec 17824 64 17825
spec 40312 40248 40313
subst 40257 40259 39881 40309 40314
= 39871 128
= 39870 1
+ 1 1895
+ 51 40318
* 40319 39932
+ 5 19438
+ 51 40321
* 40322 40251
= 40323 1
+ 19445 40047
+ 64 40325
+ 39932 40326
+ 39893 40049
+ 19434 40328
+ 40251 40329
= 40330 1
+ 39875 2705
+ 25432 40332
+ 19445 40333
+ 64 40334
+ 5 40335
+ 39896 18356
+ 25434 40337
+ 39893 40338
+ 19434 40339
+ 17 40340
= 40341 1
+ 5 40334
+ 64 40343
+ 17 40339
+ 19434 40345
= 40346 39908
= 40345 1
+ 5 40333
+ 19445 40349
+ 17 40338
+ 39893 40351
= 40352 39915
= 40351 1
+ 5 40332
+ 25432 40355
+ 17 40337
+ 25434 40357
= 40358 39922
+ 17 39929
+ 39896 25
= 40360 40361
spec 15687 39875 15688
spec 40362 2705 40363
refl 40356
law 40365
subst 40359 40355 40246 40364 40366
+ 17 39922
+ 25434 25
= 40368 40369
spec 15687 25432 15688
spec 40370 40332 40371
subst 40354 40356 40247 40367 40372
refl 40350
law 40374
subst 40353 40349 40247 40373 40375
+ 17 39915
+ 39893 25
= 40377 40378
spec 15687 19445 15688
spec 40379 40333 40380
subst 40348 40350 40248 40376 40381
refl 40344
law 40383
subst 40347 40343 40248 40382 40384
+ 17 39908
+ 19434 25
= 40386 40387
spec 15687 64 15688
spec 40388 40334 40389
subst 40342 40344 40249 40385 40390
+ 2705 40326
+ 5 40392
+ 18356 40329
+ 17 40394
= 40395 25
= 40394 1
+ 2705 40325
+ 64 40398
+ 18356 40328
+ 19434 40400
= 40401 39908
= 40400 1
+ 2705 40047
+ 19445 40404
+ 18356 40049
+ 39893 40406
= 40407 39915
= 40406 1
+ 2705 39875
+ 25432 40410
+ 18356 39896
+ 25434 40412
= 40413 39922
spec 39942 39875 39943
refl 40411
law 40416
subst 40414 40410 40332 40415 40417
+ 18356 39922
+ 25434 39940
= 40419 40420
+ 26180 8
+ 26180 1
+ 5 40423
= 40422 40424
all 40425
spec 34 2705 4599
spec 40426 25432 40427
spec 40421 39875 40428
subst 40409 40411 40333 40418 40429
refl 40405
law 40431
subst 40408 40404 40333 40430 40432
+ 18356 39915
+ 39893 39940
= 40434 40435
spec 40426 19445 40427
spec 40436 40047 40437
subst 40403 40405 40334 40433 40438
refl 40399
law 40440
subst 40402 40398 40334 40439 40441
+ 18356 39908
+ 19434 39940
= 40443 40444
spec 40426 64 40427
spec 40445 40325 40446
subst 40397 40399 40335 40442 40447
refl 40393
law 40449
subst 40396 40392 40335 40448 40450
+ 40251 1
+ 17 39940
= 40452 40453
spec 15762 2705 15763
spec 40454 40326 40455
subst 40331 40393 40336 40451 40456
subst 40331 40336 40249 40391 40457
* 51 39932
* 40318 39932
+ 40459 40460
* 51 40251
* 40321 40251
+ 40462 40463
= 40464 1
+ 39932 40460
+ 40251 40463
= 40467 40452
= 40463 1
+ 19445 39875
+ 40205 40470
+ 39893 39896
+ 40207 40472
= 40473 1
+ 25432 40470
+ 64 40475
+ 25434 40472
+ 19434 40477
= 40478 39908
+ 25434 39915
+ 39893 39922
= 40480 40481
+ 39979 1
+ 5 40483
= 39982 40484
all 40485
spec 34 25432 4599
spec 40486 19445 40487
spec 40482 39875 40488
refl 40476
law 40490
subst 40479 40475 40325 40489 40491
spec 40210 40470 40211
subst 40474 40476 40326 40492 40493
* 1895 39932
+ 40215 40495
* 5 40251
* 19438 40251
+ 40497 40498
= 40499 1
+ 40205 40495
+ 40207 40498
= 40502 40208
= 40498 1
* 1895 5
* 1895 2705
+ 40505 40506
* 19438 17
* 19438 18356
+ 40508 40509
= 40510 1
+ 19445 40506
+ 39893 40509
= 40513 39915
= 40509 1
* 127 2705
* 1 40516
* 142 18356
* 5 40518
= 40519 59
= 40518 1
* 434 127
* 2577 142
= 40523 3734
refl 40522
law 40525
subst 40524 434 2705 19952 40526
= 1 40523
* 142 339
= 26375 40529
spec 25482 17 25483
spec 40530 127 40531
subst 40528 40522 40516 40532 40526
subst 40521 40522 40091 40527 40533
subst 40521 40091 39874 40096 40534
refl 40517
law 40536
subst 40520 40516 39874 40535 40537
spec 25465 2705 25466
subst 40515 40517 39875 40538 40539
refl 40512
law 40541
subst 40514 40506 39875 40540 40542
+ 1 40509
= 40510 40544
= 40508 1
* 5 161
= 40547 59
refl 24510
law 40549
subst 40548 163 19444 31003 40550
spec 25465 5 25466
subst 40546 24510 19445 40551 40552
refl 40507
law 40554
subst 40545 40505 19445 40553 40555
subst 40511 40512 40470 40543 40556
* 19438 25
+ 40508 25463
= 40558 40559
* 2695 8
* 2695 5
* 2695 1
+ 40562 40563
= 40561 40564
all 40565
spec 74 1895 4599
spec 40566 5 40567
spec 40560 2705 40568
subst 40504 40507 40470 40557 40569
refl 40501
law 40571
subst 40503 40495 40470 40570 40572
+ 1 40498
= 40499 40574
refl 40496
law 40576
subst 40575 40215 40205 40220 40577
subst 40500 40501 40471 40573 40578
* 40321 1
+ 59 25463
= 40580 40581
spec 79 1895 39393
spec 40582 39932 40583
subst 40469 40496 40471 40579 40584
subst 40469 40471 40326 40494 40585
refl 40466
law 40587
subst 40468 40460 40326 40586 40588
+ 1 40463
= 40464 40590
= 40462 1
* 51 2705
+ 248 40593
* 51 18356
+ 21439 40595
= 40596 1
+ 5 40593
+ 17 40595
= 40599 25
spec 56 2705 4599
refl 40598
law 40602
subst 40600 40593 2705 40601 40603
+ 1 40595
= 40596 40605
refl 40594
law 40607
subst 40606 248 5 36126 40608
subst 40597 40598 39932 40604 40609
* 51 25
+ 21439 55
= 40611 40612
spec 17733 5 17734
spec 40613 2705 40614
subst 40592 40594 39932 40610 40615
refl 40461
law 40617
subst 40591 40459 39932 40616 40618
subst 40465 40466 40327 40589 40619
* 40322 1
+ 55 40580
= 40621 40622
spec 17748 40318 17749
spec 40623 39932 40624
subst 40324 40461 40327 40620 40625
subst 40324 40327 40249 40458 40626
* 40319 531
* 40322 2578
= 40629 40621
refl 40628
law 40631
subst 40630 531 39932 40227 40632
* 1 2578
= 39870 40634
= 752 1
+ 40318 51
+ 40321 51
= 40638 1
+ 51 1895
+ 1 40640
spec 15672 1895 15674
+ 1895 51
+ 1 40643
+ 19438 51
+ 5 40645
= 40646 8
+ 19438 1
+ 1 19438
= 40648 40649
spec 15 1895 4599
spec 40650 51 40651
refl 40644
law 40653
subst 40647 40643 40640 40652 40654
+ 40321 1
+ 5 40648
= 40656 40657
spec 22 1895 15696
spec 40658 51 40659
subst 40639 40644 40641 40655 40660
subst 40639 40641 40319 40642 40661
s 40318
= 1 40638
+ 40318 0
s 40665
+ 40321 0
s 40667
= 40668 208
add0 40318
law 40670
refl 40666
law 40672
subst 40669 40665 40318 40671 40673
addS 40318 0
law 40675
subst 40639 40666 40663 40674 40676
refl 40637
law 40678
subst 40664 40637 40663 40677 40679
= 752 208
= 654 1
* 17036 5
= 40683 1
+ 248 2483
= 40685 1
+ 1 339
+ 5 2483
= 40688 8
refl 40687
law 40690
subst 40689 339 1895 25471 40691
+ 1 2483
= 40685 40693
refl 17743
law 40695
subst 40694 55 1 18355 40696
subst 40686 40687 40318 40692 40697
spec 36133 1 36134
subst 40684 17743 40318 40698 40699
= 654 64
refl 389
law 40702
subst 40701 384 17074 36151 40703
subst 40682 17742 40318 40700 40704
refl 530
law 40706
subst 40681 389 40318 40705 40707
subst 40636 40663 40637 40680 40708
subst 40636 40637 40319 40662 40709
refl 532
law 40711
subst 40635 530 40319 40710 40712
subst 40317 40628 40320 40633 40713
subst 40317 40320 40249 40627 40714
refl 533
law 40716
subst 40316 532 40249 40715 40717
subst 39872 40250 39881 40315 40718
subst 39872 39881 537 40245 40719
gen 40720
gen 40721
gen 40722
gen 40723
mp 542 39869 40724
intro 40725
imp 509 38740
all 40727
imp 40728 89
all 40729
imp 40730 89
imp 219 40731
all 40732
spec 40732 1 4599
mp 107 40734 34675
intro 40735
imp 388 38740
all 40737
imp 40738 89
all 40739
imp 40740 89
imp 465 40741
imp 40732 40742
all 40743
imp 34421 520
all 40745
imp 40746 89
all 40747
imp 40748 89
imp 112 40749
ind 40732
s 27437
* 40752 1
* 268 0
s 40754
= 40753 40755
imp 40756 89
all 40757
imp 40758 89
imp 34421 40759
all 40760
spec 40747 0 4599
mp 40761 40762 34435
intro 40763
intro 40764
mp 40750 40751 40765
spec 37975 5 37976
mp 117 40767 37978
mp 465 40768 4599
mp 219 4599 40769
* 37488 17
s 40771
= 38750 40772
imp 40773 89
all 40774
imp 40775 89
imp 26575 40776
all 40777
imp 40778 89
all 40779
imp 40780 89
* 470 5
= 40782 38930
imp 40783 89
all 40784
imp 40785 89
imp 40786 89
all 40787
* 600 5
= 40789 38941
imp 40790 89
all 40791
imp 40792 89
imp 40793 89
all 40794
imp 40795 89
imp 2545 40796
imp 38882 40797
imp 37486 40798
imp 16309 40799
imp 9680 3066
imp 330 40801
all 40802
* 771 5
s 38966
= 40804 40805
imp 40806 89
all 40807
imp 40808 89
imp 40809 89
all 40810
imp 40811 89
imp 465 40812
imp 26562 40813
imp 40803 40814
imp 13209 40815
all 40816
imp 449 2787
imp 330 40818
all 40819
* 804 5
* 36858 1
s 40822
= 40821 40823
imp 40824 89
all 40825
imp 40826 89
imp 40827 89
all 40828
imp 40829 89
imp 465 40830
imp 461 40831
imp 40820 40832
imp 14293 40833
all 40834
all 40835
spec 486 127 4599
spec 40836 17 40837
spec 40817 17 40838
spec 40800 5 40839
mp 445 40840 4599
mp 457 40841 4599
spec 107 17 4599
mp 26460 40842 40843
mp 826 40844 4599
* 10839 17
s 40846
= 39077 40847
imp 40848 89
all 40849
imp 40850 89
imp 29534 40851
all 40852
imp 40853 89
all 40854
imp 40855 89
= 7 859
imp 40857 89
all 40858
imp 40859 89
* 37737 1
* 10976 17
s 40862
= 40861 40863
imp 40864 89
all 40865
imp 40866 89
imp 40860 40867
all 40868
imp 40869 89
all 40870
imp 40871 89
* 142 40847
+ 40873 17
* 10839 40874
s 40875
= 39077 40876
imp 40877 89
all 40878
imp 40879 89
imp 29534 40880
all 40881
* 17 38930
+ 40883 1
spec 40870 40884 4599
* 804 1
= 40886 5
imp 40887 89
all 40888
imp 40889 89
s 39149
* 38799 40891
* 127 40891
+ 40893 5
* 37488 40894
s 40895
= 1 40876
* 10839 1
s 40898
* 142 40899
+ 40900 1
* 10839 40901
s 40902
* 39051 40899
= 40903 40904
* 10976 1
s 40906
* 5 40907
+ 40908 1
* 10976 40909
s 40910
* 10976 5
s 40912
* 40913 40907
= 40911 40914
all 40915
spec 497 37488 4599
spec 40916 127 40917
spec 40905 5 40918
refl 40896
law 40920
subst 40897 40896 40892 40919 40921
imp 3244 89
* 39051 40847
= 39077 40924
imp 40925 89
all 40926
imp 40927 89
* 10976 450
s 40929
= 40886 40930
imp 40931 89
all 40932
imp 40933 89
* 40930 5
= 40886 40935
imp 40936 89
all 40937
imp 40938 89
imp 40934 40939
= 39010 17
imp 40941 89
all 40942
imp 40943 89
= 39010 69
imp 40945 89
all 40946
imp 40947 89
imp 40944 40948
all 40949
* 208 598
s 40951
spec 350 40952 4599
spec 40950 38799 40953
spec 40940 40891 40954
= 40861 40930
imp 40956 89
all 40957
imp 40958 89
imp 10152 40959
spec 40960 1 4599
spec 224 142 38694
spec 352 142 26576
mp 29534 40963 4599
mp 29676 40962 40964
mp 40923 40965 4599
mp 2586 40961 40966
mp 39081 40955 40967
mp 40928 4599 40968
intro 40969
* 10976 127
s 40971
* 40930 40972
= 40861 40973
imp 40974 89
all 40975
imp 40976 89
subst 4079 1 142 4599 8179
* 859 776
s 40979
* 40980 1
= 40981 5
imp 40982 89
all 40983
imp 40984 89
* 40891 38799
= 1 40924
* 39051 1
* 1 39051
= 40988 40989
spec 66 38799 4599
spec 40990 40891 40991
refl 40892
law 40993
subst 40987 40892 40986 40992 40994
* 36828 1
= 40996 40847
imp 40997 89
all 40998
imp 40999 89
= 40981 40972
imp 41001 89
all 41002
imp 41003 89
* 40972 5
= 40981 41005
imp 41006 89
all 41007
imp 41008 89
imp 41004 41009
* 1404 809
s 41011
* 41012 1
= 41013 17
imp 41014 89
all 41015
imp 41016 89
= 41013 69
imp 41018 89
all 41019
imp 41020 89
imp 41017 41021
all 41022
spec 350 10025 4599
spec 41023 40891 41024
spec 41010 38799 41025
* 10025 17
= 41027 40891
spec 40998 17 4599
mp 41028 41029 4599
intro 41030
mp 41000 41026 41031
subst 40985 40986 40892 40995 41032
subst 40977 142 1 40978 41033
mp 40928 4599 41034
intro 41035
mp 40923 40970 41036
intro 41037
dne 41038
subst 40890 40892 40896 40922 41039
intro 41040
gen 41041
mp 40882 40885 41042
intro 41043
mp 40872 4599 41044
intro 41045
gen 41046
mp 40785 4599 41047
intro 41048
dne 41049
mp 40856 4599 41050
intro 41051
gen 41052
mp 40788 40845 41053
intro 41054
dne 41055
mp 40781 4599 41056
intro 41057
gen 41058
mp 40730 40770 41059
intro 41060
dne 41061
intro 41062
intro 41063
gen 41064
mp 40744 40766 41065
mp 40733 40736 41066
intro 41067
intro 41068
gen 41069
gen 41070
mp 529 40726 41071
intro 41072
* 17 35936
+ 41074 5
* 127 41075
s 41076
= 41077 1
* 17 17
* 5 41079
* 1 41080
+ 2136 19434
+ 41081 41082
+ 51 41083
s 434
* 41085 35936
= 1 41086
= 41086 1
+ 51 19434
+ 51 2136
* 41089 41090
+ 51 2705
* 41092 35970
= 41093 1
+ 41081 19434
+ 41090 41095
* 5 39874
+ 41097 2705
+ 35970 41098
= 41099 1
+ 2136 41095
+ 51 41101
+ 19444 41098
+ 51 41103
= 41104 317
+ 41097 1
+ 19444 41106
+ 19444 1
+ 41097 41108
= 41107 41109
+ 2700 8
+ 5 35974
= 41111 41112
all 41113
spec 34 2136 4599
spec 41114 41081 41115
spec 41110 19434 41116
refl 41102
law 41118
subst 41105 41101 41083 41117 41119
+ 35970 1
+ 51 41108
= 41121 41122
spec 17666 2136 17667
spec 41123 41095 41124
subst 41100 41102 41084 41120 41125
* 51 41090
* 19434 41090
+ 41127 41128
* 51 35970
* 2705 35970
+ 41130 41131
= 41132 1
+ 41090 41128
+ 35970 41131
= 41135 41121
= 41131 1
+ 19434 41081
+ 2705 1
+ 1 2705
= 41139 41140
spec 15 19434 4599
spec 41141 41081 41142
* 19434 2136
+ 40153 41144
* 2705 51
* 2705 19444
+ 41146 41147
= 41148 1
+ 19434 41144
+ 2705 41147
= 41151 41139
= 41147 1
* 1 41079
* 5 41154
* 5 39873
* 17 41156
= 41157 1
* 64 41079
spec 19450 41079 19452
* 59 41079
* 69 39873
* 1 39873
= 41162 41163
refl 41161
law 41165
subst 41164 59 64 19459 41166
= 1 41162
spec 84 41079 19469
subst 41168 41161 41155 41169 41166
subst 41158 41161 41159 41167 41170
subst 41158 41159 41081 41160 41171
* 17 2136
* 5 41173
* 127 19444
* 17 41175
= 41176 70
= 41175 1
* 2136 17
spec 26403 17 26404
* 70 17
* 163 127
= 41182 1895
refl 41181
law 41184
subst 41183 70 2136 26038 41185
= 1 41182
spec 19466 17 26415
subst 41187 41181 41173 41188 41185
subst 41178 41181 41179 41186 41189
subst 41178 41179 41154 41180 41190
refl 41174
law 41192
subst 41177 41173 41154 41191 41193
spec 28329 2136 28330
subst 41153 41174 41155 41194 41195
subst 41153 41155 41081 41172 41196
refl 41150
law 41198
subst 41152 41144 41081 41197 41199
+ 1 41147
= 41148 41201
spec 53 19434 4599
refl 41145
law 41204
subst 41202 40153 19434 41203 41205
subst 41149 41150 41138 41200 41206
* 2705 317
+ 41146 26394
= 41208 41209
* 18356 8
+ 26395 26426
= 41211 41212
all 41213
spec 74 19434 4599
spec 41214 51 41215
spec 41210 2136 41216
subst 41137 41145 41138 41207 41217
subst 41137 41138 41095 41143 41218
refl 41134
law 41220
subst 41136 41128 41095 41219 41221
+ 1 41131
= 41132 41223
= 41130 1
* 51 2136
+ 17709 41226
* 51 19444
+ 17709 41228
= 41229 1
+ 51 41226
+ 51 41228
= 41232 317
spec 56 2136 4599
refl 41231
law 41235
subst 41233 41226 2136 41234 41236
+ 1 41228
= 41229 41238
refl 41227
law 41240
subst 41239 17709 51 17722 41241
subst 41230 41231 41090 41237 41242
spec 17729 2136 17735
subst 41225 41227 41090 41243 41244
refl 41129
law 41246
subst 41224 41127 41090 41245 41247
subst 41133 41134 41096 41222 41248
* 41092 1
+ 55 26394
= 41250 41251
spec 17748 19434 17749
spec 41252 41090 41253
subst 41094 41129 41096 41249 41254
subst 41094 41096 41084 41126 41255
* 41089 488
* 41092 35936
= 41258 41250
= 35936 1
+ 2136 51
+ 1 19444
= 41108 41262
spec 15 2136 4599
spec 41263 51 41264
s 2136
= 1 35973
= 35973 1
+ 2136 0
s 41269
= 35990 208
add0 2136
law 41272
refl 41270
law 41274
subst 41271 41269 2136 41273 41275
addS 2136 0
law 41277
subst 41268 41270 41266 41276 41278
refl 41261
law 41280
subst 41267 41261 41266 41279 41281
= 35936 208
refl 488
law 41284
subst 41283 70 2136 26038 41285
subst 41260 41266 41261 41282 41286
subst 41260 41261 41090 41265 41287
refl 41257
law 41289
subst 41259 488 41090 41288 41290
* 1 35936
= 41086 41292
= 41085 1
+ 19434 51
spec 41141 51 41142
s 19434
+ 2705 51
= 1 41298
= 41298 1
+ 19434 0
s 41301
s 19956
= 41303 208
add0 19434
law 41305
refl 41302
law 41307
subst 41304 41301 19434 41306 41308
addS 19434 0
law 41310
subst 41300 41302 41297 41309 41311
refl 41295
law 41313
subst 41299 41295 41297 41312 41314
= 41085 208
refl 493
law 41317
subst 41316 69 19434 25928 41318
subst 41294 41297 41295 41315 41319
subst 41294 41295 41089 41296 41320
refl 494
law 41322
subst 41293 493 41089 41321 41323
subst 41088 41257 41091 41291 41324
subst 41088 41091 41084 41256 41325
subst 41087 494 41084 41326 41323
+ 41083 51
+ 19444 2705
+ 41097 41329
+ 41330 51
= 41331 1
+ 51 41082
+ 41081 41333
+ 41097 317
+ 51 41106
= 41335 41336
* 17 39895
+ 41338 8
+ 41338 1
+ 5 41340
= 41339 41341
all 41342
spec 34 41081 4599
spec 41343 51 41344
spec 41337 41082 41345
+ 41082 51
+ 41081 41347
+ 41329 51
+ 41097 41349
= 41350 41106
= 41349 1
+ 2136 41089
+ 19444 317
= 41354 41122
spec 41114 51 41115
spec 41355 19434 41356
+ 2136 41295
+ 19444 41298
= 41359 41108
refl 41358
law 41361
subst 41360 41295 41089 41296 41362
+ 41329 1
+ 19444 41139
= 41364 41365
+ 2700 5
+ 41367 1
= 41368 41111
all 41369
spec 23 2136 4599
spec 41370 19434 41371
spec 41366 51 41372
subst 41352 41358 41353 41363 41373
subst 41352 41353 41333 41357 41374
refl 41348
law 41376
subst 41351 41347 41333 41375 41377
+ 41330 1
+ 41097 41364
= 41379 41380
+ 41338 5
+ 41382 1
= 41383 41339
all 41384
spec 23 41081 4599
spec 41385 41082 41386
spec 41381 51 41387
subst 41332 41348 41334 41378 41388
subst 41332 41334 41084 41346 41389
s 41083
= 1 41331
+ 41083 0
s 41393
+ 41330 0
s 41395
= 41396 208
add0 41083
law 41398
refl 41394
law 41400
subst 41397 41393 41083 41399 41401
addS 41083 0
law 41403
subst 41332 41394 41391 41402 41404
refl 41328
law 41406
subst 41392 41328 41391 41405 41407
= 41077 208
= 41076 1
* 1 19434
+ 41411 5
+ 1 41412
* 17 41413
+ 25429 17
+ 5 41415
* 127 41416
= 41417 1
* 17 41412
+ 70 41419
* 127 41415
+ 163 41421
= 41422 1
+ 2136 41419
+ 19444 41421
= 41425 41108
= 41421 1
* 17 41411
+ 41428 69
* 127 25429
+ 41430 434
= 41431 1
+ 41081 69
+ 41097 434
= 41434 41106
refl 41433
law 41436
subst 41435 69 19434 25928 41437
+ 1 434
= 41431 41439
= 41430 1
* 17 19434
* 1 41442
* 5 40516
= 41444 59
= 40516 1
* 19434 17
spec 28329 17 28330
* 69 17
= 40522 1895
refl 41449
law 41451
subst 41450 69 19434 25928 41452
= 1 40522
spec 28339 17 28340
subst 41454 41449 41442 41455 41452
subst 41446 41449 41447 41453 41456
subst 41446 41447 41080 41448 41457
refl 41443
law 41459
subst 41445 41442 41080 41458 41460
* 2136 19434
spec 26403 19434 26404
* 70 19434
* 163 2705
= 41465 25432
refl 41464
law 41467
subst 41466 70 2136 26038 41468
= 1 41465
spec 19466 19434 26415
subst 41470 41464 41428 41471 41468
subst 41441 41464 41462 41469 41472
subst 41441 41462 41443 41463 41473
subst 41441 41443 41081 41461 41474
refl 41429
law 41476
subst 41440 41428 41081 41475 41477
subst 41432 41433 41095 41438 41478
+ 25429 1
* 127 41480
+ 41430 339
= 41481 41482
spec 17698 41411 17699
spec 41483 5 41484
subst 41427 41429 41095 41479 41485
refl 41424
law 41487
subst 41426 41419 41095 41486 41488
+ 1 41421
= 41422 41490
refl 41420
law 41492
subst 41491 70 2136 26038 41493
subst 41423 41424 41101 41489 41494
spec 17698 1 17699
spec 39330 41412 41496
subst 41418 41420 41101 41495 41497
subst 41418 41101 41083 41117 41498
= 41076 339
= 41075 1
+ 41412 1
+ 41415 5
= 41503 1
+ 41411 13
+ 25429 8
+ 5 41480
= 41506 41507
* 17 18356
+ 41509 8
+ 41509 1
+ 5 41511
= 41510 41512
all 41513
spec 34 41411 4599
spec 41514 1 41515
spec 41508 5 41516
+ 41411 8
+ 25429 18
= 41519 41480
refl 41518
law 41521
subst 41520 8 13 15735 41522
+ 41415 1
+ 25429 25
= 41524 41525
+ 41509 5
+ 41527 1
= 41528 41510
all 41529
spec 23 41411 4599
spec 41530 5 41531
spec 41526 1 41532
subst 41504 41518 41505 41523 41533
subst 41504 41505 41413 41517 41534
= 41075 13
= 41074 1
* 5 41090
* 17 35970
= 41539 1
+ 5 41411
spec 15733 41411 15734
* 5 2136
+ 39315 41543
+ 17682 33464
= 41545 1
+ 5 41543
+ 17 33464
= 41548 25
= 33464 1
* 64 17
spec 19450 17 19452
* 59 17
= 32937 1895
refl 41553
law 41555
subst 41554 59 64 19459 41556
= 1 32937
spec 84 17 19469
subst 41558 41553 41543 41559 41556
subst 41550 41553 41551 41557 41560
subst 41550 41551 41411 41552 41561
refl 41547
law 41563
subst 41549 41543 41411 41562 41564
+ 1 33464
= 41545 41566
refl 41544
law 41568
subst 41567 39315 5 31481 41569
subst 41546 41547 41541 41565 41570
spec 39346 2136 39347
subst 41540 41544 41541 41571 41572
subst 41540 41541 41412 41542 41573
= 41074 70
refl 489
law 41576
subst 41575 488 41090 41288 41577
subst 41537 41538 41412 41574 41578
refl 490
law 41580
subst 41536 489 41412 41579 41581
subst 41501 41502 41413 41535 41582
refl 491
law 41584
subst 41500 490 41413 41583 41585
subst 41410 41414 41083 41499 41586
refl 492
law 41588
subst 41409 491 41083 41587 41589
subst 41078 41391 41328 41408 41590
subst 41078 41328 41084 41390 41591
subst 41078 41084 494 41327 41592
gen 41593
gen 41594
gen 41595
mp 498 41073 41596
intro 41597
* 4337 5
* 10025 1
s 41600
= 41599 41601
imp 41602 89
all 41603
imp 41604 89
imp 41605 89
all 41606
imp 41607 89
= 58 450
imp 41609 89
all 41610
spec 37485 208 4599
spec 321 1 4599
mp 321 41612 41613
= 128 142
imp 41615 89
all 41616
imp 41617 89
spec 21054 127 21063
+ 208 5
= 41620 17
spec 507 5 4599
+ 6 17
= 41623 1
+ 51 13
+ 183 5
= 1 41626
= 41626 1
+ 17623 5
= 41629 1
+ 51 18
= 41631 317
refl 15671
law 41633
subst 41632 8 13 15735 41634
+ 17623 1
= 41636 15682
spec 17666 5 17667
spec 41637 1 41638
subst 41630 15671 41625 41635 41639
= 41626 13
= 183 1
spec 15733 51 15734
= 1 17782
= 17782 1
= 17789 208
refl 34574
law 41647
subst 41646 14633 5 28121 41648
addS 5 0
law 41650
subst 41645 34574 6 41649 41651
refl 34570
law 41653
subst 41644 34570 6 41652 41654
subst 41642 34570 17663 41643 41655
refl 7
law 41657
subst 41641 6 17663 41656 41658
subst 41628 17664 41625 41640 41659
subst 41627 7 41625 41660 41658
+ 317 5
spec 17666 1 17667
spec 17665 5 41663
= 41623 42
refl 41620
law 41666
subst 41665 208 317 34592 41667
subst 41624 41662 41625 41664 41668
subst 41624 41625 7 41661 41669
subst 41624 7 17 4599 41670
mp 41621 41622 41671
intro 41672
mp 509 41619 41673
mp 41618 41674 4599
mp 2545 41614 41675
* 9682 5
s 40996
= 41677 41678
imp 41679 89
all 41680
imp 41681 89
imp 41682 89
all 41683
imp 41684 89
* 4337 1
* 4336 4336
* 4336 41687
s 41688
= 41686 41689
imp 41690 89
all 41691
= 317 4336
imp 41693 89
all 41694
imp 41695 89
spec 432 466 4599
spec 23874 450 23875
mp 23864 41698 23877
mp 13209 41699 4599
mp 41696 41697 41700
* 10785 5
s 40981
= 41702 41703
imp 41704 89
all 41705
imp 41706 89
imp 41707 89
all 41708
imp 41709 89
* 647 9681
* 35900 41711
+ 41712 5
* 9682 41713
= 41714 41678
imp 41715 89
all 41716
imp 41717 89
* 384 4336
* 27461 41719
+ 41720 1
spec 41708 41721 4599
* 4337 41721
* 10025 41720
s 41724
= 41723 41725
spec 41716 41720 4599
= 41714 1
* 4337 41720
+ 41729 41686
* 9682 41712
+ 41731 41677
= 41732 1
+ 41729 41689
* 9681 9681
* 9681 41735
s 41736
+ 41731 41737
= 41738 1
* 599 41720
s 41740
+ 41729 41741
* 10448 41712
s 41743
+ 41731 41744
= 41745 1
+ 4337 599
* 41747 41720
s 41748
+ 9682 10448
* 41750 41712
s 41751
* 1 41712
s 41753
= 41752 41754
= 1 36828
= 36828 1
+ 384 183
* 41758 598
s 41759
+ 647 384
* 41761 605
s 41762
= 41763 1
+ 4336 599
s 41765
= 1 41750
+ 9682 1
+ 9681 1
s 41769
= 41768 41770
spec 11 4336 4599
spec 41771 599 41772
refl 41747
law 41774
subst 41767 41747 41766 41773 41775
= 41763 208
* 41761 1
+ 657 389
= 41778 41779
+ 649 5
* 41781 1
+ 33900 59
= 41782 41783
all 41784
spec 80 384 4599
spec 41785 183 41786
spec 41780 598 41787
refl 41760
law 41789
subst 41777 41759 41765 41788 41790
subst 41764 41766 41747 41776 41791
s 17607
= 36828 41793
+ 384 17
s 41795
= 1 41761
addS 384 17
law 41798
refl 41758
law 41800
subst 41797 41758 41796 41799 41801
= 649 208
+ 647 127
= 1 41804
refl 41795
law 41806
subst 41805 41795 142 4599 41807
refl 647
law 41809
subst 41803 142 41795 41808 41810
subst 20952 41796 41758 41802 41811
refl 10025
law 41813
subst 41794 647 41758 41812 41814
subst 41757 41760 41747 41792 41815
subst 41756 10025 41747 41816 41814
refl 41749
law 41818
subst 41755 41747 10025 41817 41819
+ 41729 41740
s 41821
+ 41731 41743
s 41823
= 41824 208
= 1 41751
* 41750 1
* 9682 1
* 10448 1
+ 41828 41829
= 41827 41830
+ 10785 5
* 41832 1
* 10785 1
+ 41834 59
= 41833 41835
all 41836
spec 80 4337 4599
spec 41837 599 41838
spec 41831 41720 41839
refl 41748
law 41841
subst 41826 41748 41821 41840 41842
refl 41822
law 41844
subst 41825 41821 41748 41843 41845
addS 41729 41740
law 41847
subst 41746 41822 41749 41846 41848
subst 41746 41749 41725 41820 41849
+ 41731 208
= 41738 41851
= 1 41743
= 41743 1
* 183 27461
* 598 41719
* 41855 41856
* 605 41711
* 1 41858
= 41859 41736
* 384 35900
= 1 41861
= 41861 1
* 384 282
* 647 36541
= 41865 657
refl 41864
law 41867
subst 41866 282 598 4599 41868
+ 25429 19444
+ 19434 41870
+ 5 41871
= 1 41865
= 41865 1
+ 5 19434
* 17074 41875
* 17036 39876
= 41877 1
+ 41875 41870
+ 39876 1
+ 17 41139
= 41880 41881
spec 15762 19434 15763
spec 41882 41870 41883
* 51 41875
* 127 41875
+ 41885 41886
* 51 39876
* 142 39876
+ 41888 41889
= 41890 1
+ 41875 41886
+ 39876 41889
= 41893 41880
= 41889 1
+ 19444 25429
spec 35976 25429 35977
* 127 19434
+ 163 41898
* 142 2705
+ 161 41900
= 41901 1
+ 19444 41898
+ 2700 41900
= 41904 35974
= 41900 1
* 5 434
* 17 2577
= 41908 70
refl 41907
law 41910
subst 41909 434 2705 19952 41911
* 19444 17
spec 25495 17 25496
* 163 17
* 161 127
= 41916 1895
refl 41915
law 41918
subst 41917 163 19444 31003 41919
= 1 41916
spec 31009 17 31010
subst 41921 41915 41898 41922 41919
subst 41906 41915 41913 41920 41923
subst 41906 41913 41907 41914 41924
subst 41906 41907 25429 41912 41925
refl 41903
law 41927
subst 41905 41898 25429 41926 41928
+ 1 41900
= 41901 41930
refl 41899
law 41932
subst 41931 163 19444 31003 41933
subst 41902 41903 41896 41929 41934
* 142 25
+ 161 1087
= 41936 41937
* 450 8
+ 2451 2063
= 41939 41940
all 41941
spec 74 127 4599
spec 41942 5 41943
spec 41938 19434 41944
subst 41895 41899 41896 41935 41945
subst 41895 41896 41870 41897 41946
refl 41892
law 41948
subst 41894 41886 41870 41947 41949
+ 1 41889
= 41890 41951
= 41888 1
* 51 19434
+ 248 41954
+ 21439 40593
= 41956 1
+ 5 41954
+ 17 40593
= 41959 25
spec 56 19434 4599
refl 41958
law 41962
subst 41960 41954 19434 41961 41963
+ 1 40593
= 41956 41965
refl 41955
law 41967
subst 41966 248 5 36126 41968
subst 41957 41958 41875 41964 41969
spec 40613 19434 40614
subst 41953 41955 41875 41970 41971
refl 41887
law 41973
subst 41952 41885 41875 41972 41974
subst 41891 41892 41879 41950 41975
spec 36133 41875 36134
subst 41878 41887 41879 41976 41977
subst 41878 41879 41872 41884 41978
* 17074 282
* 17036 36541
= 41981 36131
= 36541 1
* 17623 5
* 17074 17
= 41985 1
+ 248 69
+ 21439 434
= 41988 1
+ 5 69
+ 17 434
= 41991 25
refl 41990
law 41993
subst 41992 69 19434 25928 41994
= 41988 41439
refl 41987
law 41997
subst 41996 248 5 36126 41998
subst 41989 41990 41875 41995 41999
spec 17744 5 17750
subst 41986 41987 41875 42000 42001
= 36541 2136
refl 282
law 42004
subst 42003 183 17623 17804 42005
subst 41983 41984 41875 42002 42006
refl 41980
law 42008
subst 41982 282 41875 42007 42009
* 1 36541
= 41865 42011
subst 42012 384 17074 36151 41868
subst 41874 41980 41876 42010 42013
subst 41874 41876 41872 41979 42014
subst 41873 41864 41872 42015 41868
* 17623 36109
+ 17 2700
* 17074 42018
= 42019 1
+ 19434 25429
+ 36109 42021
+ 2705 41509
+ 42018 42023
= 42024 1
+ 19444 42021
+ 5 42026
+ 2700 42023
+ 17 42028
= 42029 25
= 42028 1
+ 19434 41896
+ 2700 41509
+ 2705 42033
= 42034 41139
refl 42032
law 42036
subst 42035 41896 41870 41897 42037
+ 2700 41139
+ 2705 35974
= 42039 42040
+ 986 8
+ 986 1
+ 5 42043
= 42042 42044
all 42045
spec 34 19444 4599
spec 42046 19434 42047
spec 42041 25429 42048
subst 42031 42032 41871 42038 42049
refl 42027
law 42051
subst 42030 42026 41871 42050 42052
+ 42018 1
+ 17 35974
= 42054 42055
spec 15762 19444 15763
spec 42056 42021 42057
subst 42025 42027 41872 42053 42058
* 51 36109
* 17 36109
+ 42060 42061
* 51 42018
* 127 42018
+ 42063 42064
= 42065 1
+ 36109 42061
+ 42018 42064
= 42068 42054
= 42064 1
+ 69 33464
+ 434 33465
= 42072 1
+ 19434 33464
+ 2705 33465
= 42075 41139
refl 42074
law 42077
subst 42076 33464 25429 33470 42078
+ 1 33465
= 42072 42080
refl 42071
law 42082
subst 42081 69 19434 25928 42083
subst 42073 42074 42021 42079 42084
* 127 25
+ 434 339
= 42086 42087
spec 17698 5 17699
spec 42088 19444 42089
subst 42070 42071 42021 42085 42090
refl 42067
law 42092
subst 42069 42061 42021 42091 42093
+ 1 42064
= 42065 42095
= 42063 1
+ 248 41228
* 51 2700
+ 21439 42099
= 42100 1
+ 5 41228
+ 17 42099
= 42103 25
spec 56 19444 4599
refl 42102
law 42106
subst 42104 41228 19444 42105 42107
+ 1 42099
= 42100 42109
refl 42098
law 42111
subst 42110 248 5 36126 42112
subst 42101 42102 36109 42108 42113
spec 40613 19444 40614
subst 42097 42098 36109 42114 42115
refl 42062
law 42117
subst 42096 42060 36109 42116 42118
subst 42066 42067 42022 42094 42119
spec 17744 36109 17750
subst 42020 42062 42022 42120 42121
subst 42020 42022 41872 42059 42122
* 17623 27461
* 17074 35900
= 42125 17742
refl 42124
law 42127
subst 42126 27461 36109 36155 42128
* 1 35900
= 41861 42130
refl 41855
law 42132
subst 42131 183 17623 17804 42133
subst 41863 42124 42017 42129 42134
subst 41863 42017 41872 42123 42135
subst 41863 41872 41864 42016 42136
subst 41863 41864 4336 41869 42137
subst 41862 41855 4336 42138 42133
* 9681 1
= 42140 41736
= 1 41858
= 41858 1
* 598 384
* 42144 4336
* 605 647
* 42146 9681
* 1 9681
= 42147 42148
spec 20913 384 20914
refl 42145
law 42151
subst 42149 42144 4336 42150 42152
= 1 42147
* 42146 1
* 605 657
= 42155 42156
spec 28235 384 28236
spec 42157 4336 42158
subst 42154 42145 41856 42159 42152
subst 42143 42145 41687 42153 42160
refl 41856
law 42162
subst 42142 41856 41687 42161 42163
refl 41688
law 42165
subst 42141 41687 41856 42164 42166
subst 41860 4336 41855 42139 42167
* 35900 1
* 10448 42169
* 41861 2841
= 42170 42171
* 10009 59
* 654 3331
= 42173 42174
all 42175
* 32231 59
* 1048 70
= 42177 42178
all 42179
all 42180
spec 440 183 4599
spec 42181 598 42182
spec 42176 27461 42183
spec 42172 41719 42184
subst 41854 41857 41688 42168 42185
refl 41740
law 42187
subst 41853 41740 41688 42186 42188
refl 41734
law 42190
subst 41852 41688 41740 42189 42191
subst 41739 41742 41725 41850 42192
+ 41731 1
= 41732 42194
refl 41730
law 42196
subst 42195 41686 41689 4599 42197
subst 41733 41734 41725 42193 42198
+ 41712 1
* 9682 42200
+ 41731 41828
= 42201 42202
* 10785 8
+ 41702 41834
= 42204 42205
all 42206
spec 74 4337 4599
spec 42207 41720 42208
spec 42203 1 42209
subst 41728 41730 41725 42199 42210
mp 41726 41727 42211
intro 42212
mp 41718 41722 42213
intro 42214
mp 41710 4599 42215
intro 42216
gen 42217
mp 41692 41701 42218
intro 42219
dne 42220
mp 41685 4599 42221
intro 42222
gen 42223
mp 41611 41676 42224
intro 42225
dne 42226
mp 41608 4599 42227
intro 42228
gen 42229
mp 464 4599 42230
intro 42231
dne 42232
intro 42233
intro 42234
intro 42235
intro 42236
gen 42237
gen 42238
gen 42239
gen 42240
mp 487 41598 42241
intro 42242
* 2577 69
= 42244 1
* 127 83
* 127 69
* 142 42247
= 42248 1
* 127 19449
* 161 163
= 1 42251
spec 31009 70 31010
refl 436
law 42254
subst 42252 436 42250 42253 42255
= 42248 1087
= 42247 1
= 1 33471
= 33471 1
= 33471 70
refl 19449
law 42262
subst 42261 70 2136 26038 42263
subst 42260 41543 41411 41562 42264
subst 42259 19449 41411 42265 42263
* 17 64
= 41898 1
= 41907 59
refl 2937
law 42270
subst 42269 69 19434 25928 42271
* 2136 5
spec 26403 5 26404
* 70 5
= 41915 2136
refl 42275
law 42277
subst 42276 70 2136 26038 42278
= 1 41915
spec 19466 5 26415
subst 42280 42275 42267 42281 42278
subst 42268 42275 42273 42279 42282
subst 42268 42273 2937 42274 42283
subst 42268 2937 41411 42272 42284
= 42247 339
refl 83
law 42287
subst 42286 59 64 19459 42288
subst 42258 42267 41411 42285 42289
subst 42258 41411 19449 42266 42290
refl 42246
law 42292
subst 42257 83 19449 42291 42293
subst 42249 42250 436 42256 42294
spec 40530 59 40531
subst 42245 42246 436 42295 42296
gen 42297
gen 42298
gen 42299
gen 42300
mp 441 42243 42301
intro 42302
* 17 41079
s 42304
= 1364 42305
imp 42306 89
all 42307
imp 42308 89
s 59
* 6 42310
= 42311 427
spec 42307 42310 4599
s 64
* 208 42314
* 1 1
* 1 42316
s 42317
= 42315 42318
* 6 5
s 42320
* 19774 42321
= 42322 1
+ 42316 42317
+ 42316 42324
+ 42316 42325
+ 1 42326
+ 1 42327
+ 1 42328
+ 51 42329
+ 51 42330
* 208 208
* 208 42332
s 42333
* 6 6
* 6 42335
s 42336
= 1 42337
= 42337 1
+ 42330 51
+ 425 426
+ 425 42341
+ 425 42342
+ 5 42343
+ 5 42344
+ 5 42345
+ 51 42346
+ 42347 51
= 42348 1
+ 42329 51
+ 51 42350
+ 42346 51
+ 51 42352
= 42353 317
= 42352 1
+ 51 42328
+ 1 42356
spec 15672 42328 15674
+ 42328 51
+ 1 42359
+ 42345 51
+ 5 42361
= 42362 8
= 42361 1
+ 51 42327
+ 1 42365
spec 15672 42327 15674
+ 42327 51
+ 1 42368
+ 42344 51
+ 5 42370
= 42371 8
= 42370 1
+ 51 42326
+ 1 42374
spec 15672 42326 15674
+ 42326 51
+ 1 42377
+ 42343 51
+ 5 42379
= 42380 8
= 42379 1
+ 51 42325
+ 42316 42383
+ 425 317
+ 425 1
+ 51 42386
= 42385 42387
+ 41079 8
+ 41079 1
+ 5 42390
= 42389 42391
all 42392
spec 34 42316 4599
spec 42393 51 42394
spec 42388 42325 42395
+ 42325 51
+ 42316 42397
+ 42342 51
+ 425 42399
= 42400 42386
= 42399 1
+ 51 42324
+ 42316 42403
spec 42388 42324 42395
+ 42324 51
+ 42316 42406
+ 42341 51
+ 425 42408
= 42409 42386
= 42408 1
+ 51 42317
+ 42316 42412
spec 42388 42317 42395
+ 42317 51
+ 42316 42415
+ 426 51
+ 425 42417
= 42418 42386
+ 426 1
+ 1 426
= 42420 42421
spec 15 42317 4599
spec 42422 51 42423
refl 42416
law 42425
subst 42419 42415 42412 42424 42426
+ 42341 1
+ 425 42420
= 42428 42429
+ 41079 5
+ 42431 1
= 42432 42389
all 42433
spec 23 42316 4599
spec 42434 42317 42435
spec 42430 51 42436
subst 42411 42416 42413 42427 42437
subst 42411 42413 42403 42414 42438
refl 42407
law 42440
subst 42410 42406 42403 42439 42441
+ 42342 1
+ 425 42428
= 42443 42444
spec 42434 42324 42435
spec 42445 51 42446
subst 42402 42407 42404 42442 42447
subst 42402 42404 42383 42405 42448
refl 42398
law 42450
subst 42401 42397 42383 42449 42451
+ 42343 1
+ 425 42443
= 42453 42454
spec 42434 42325 42435
spec 42455 51 42456
subst 42382 42398 42384 42452 42457
subst 42382 42384 42374 42396 42458
refl 42378
law 42460
subst 42381 42377 42374 42459 42461
+ 42344 1
+ 5 42453
= 42463 42464
spec 22 42326 15696
spec 42465 51 42466
subst 42373 42378 42375 42462 42467
subst 42373 42375 42365 42376 42468
refl 42369
law 42470
subst 42372 42368 42365 42469 42471
+ 42345 1
+ 5 42463
= 42473 42474
spec 22 42327 15696
spec 42475 51 42476
subst 42364 42369 42366 42472 42477
subst 42364 42366 42356 42367 42478
refl 42360
law 42480
subst 42363 42359 42356 42479 42481
+ 42346 1
+ 5 42473
= 42483 42484
spec 22 42328 15696
spec 42485 51 42486
subst 42355 42360 42357 42482 42487
subst 42355 42357 42330 42358 42488
refl 42351
law 42490
subst 42354 42350 42330 42489 42491
+ 42347 1
+ 51 42483
= 42493 42494
spec 17666 42329 17667
spec 42495 51 42496
subst 42349 42351 42331 42492 42497
s 42330
= 1 42348
+ 42330 0
s 42501
+ 42347 0
s 42503
= 42504 208
add0 42330
law 42506
refl 42502
law 42508
subst 42505 42501 42330 42507 42509
addS 42330 0
law 42511
subst 42349 42502 42499 42510 42512
refl 42340
law 42514
subst 42500 42340 42499 42513 42515
= 42337 208
= 42336 1
+ 1 42316
+ 1 42519
+ 51 42520
* 317 42521
+ 5 425
+ 5 42523
+ 51 42524
* 17663 42525
= 42526 1
+ 1 42325
+ 42521 42528
+ 5 42342
+ 42525 42530
= 42531 1
+ 42520 42528
+ 51 42533
+ 42524 42530
+ 51 42535
= 42536 317
= 42535 1
+ 42519 42528
+ 1 42539
+ 42523 42530
+ 5 42541
= 42542 8
= 42541 1
+ 42316 42528
+ 1 42545
+ 425 42530
+ 5 42547
= 42548 8
+ 425 8
+ 5 42386
= 42550 42551
spec 42393 1 42394
spec 42552 42325 42553
refl 42546
law 42555
subst 42549 42545 42327 42554 42556
+ 42523 1
= 42558 42551
spec 22 42316 15696
spec 42559 42528 42560
subst 42544 42546 42328 42557 42561
refl 42540
law 42563
subst 42543 42539 42328 42562 42564
+ 42524 1
+ 5 42558
= 42566 42567
spec 22 42519 15696
spec 42568 42528 42569
subst 42538 42540 42329 42565 42570
refl 42534
law 42572
subst 42537 42533 42329 42571 42573
+ 42525 1
+ 51 42566
= 42575 42576
spec 17666 42520 17667
spec 42577 42528 42578
subst 42532 42534 42330 42574 42579
* 51 42521
* 1 42521
+ 42581 42582
* 51 42525
* 5 42525
+ 42584 42585
= 42586 1
+ 42521 42582
+ 42525 42585
= 42589 42575
= 42585 1
* 1 42520
+ 52 42592
* 5 42524
+ 39315 42594
= 42595 1
+ 1 42592
+ 5 42594
= 42598 8
= 42594 1
* 1 42519
+ 42316 42601
* 5 42523
+ 425 42603
= 42604 42386
* 5 8
+ 425 59
= 42606 42607
spec 73 1 39367
spec 42608 42316 42609
refl 42602
law 42611
subst 42605 42601 42324 42610 42612
spec 42608 42519 42609
subst 42600 42602 42325 42613 42614
refl 42597
law 42616
subst 42599 42592 42325 42615 42617
+ 1 42594
= 42595 42619
refl 42593
law 42621
subst 42620 52 1 39375 42622
subst 42596 42597 42528 42618 42623
spec 39382 42520 39383
subst 42591 42593 42528 42624 42625
refl 42588
law 42627
subst 42590 42582 42528 42626 42628
+ 1 42585
= 42586 42630
= 42584 1
* 51 42520
+ 17709 42633
* 51 42524
+ 17709 42635
= 42636 1
+ 51 42633
+ 51 42635
= 42639 317
= 42635 1
* 51 42519
+ 55 42642
* 51 42523
+ 248 42644
= 42645 1
+ 1 42642
+ 5 42644
= 42648 8
= 42644 1
* 51 42316
+ 55 42651
* 51 425
+ 248 42653
= 42654 1
+ 1 42651
+ 5 42653
= 42657 8
spec 56 42316 4599
refl 42656
law 42660
subst 42658 42651 42316 42659 42661
+ 1 42653
= 42654 42663
refl 42652
law 42665
subst 42664 55 1 18355 42666
subst 42655 42656 42519 42662 42667
spec 17733 1 17734
spec 17732 42316 42669
subst 42650 42652 42519 42668 42670
refl 42647
law 42672
subst 42649 42642 42519 42671 42673
+ 1 42644
= 42645 42675
refl 42643
law 42677
subst 42676 55 1 18355 42678
subst 42646 42647 42520 42674 42679
spec 17732 42519 42669
subst 42641 42643 42520 42680 42681
refl 42638
law 42683
subst 42640 42633 42520 42682 42684
+ 1 42635
= 42636 42686
refl 42634
law 42688
subst 42687 17709 51 17722 42689
subst 42637 42638 42521 42685 42690
spec 17729 42520 17735
subst 42632 42634 42521 42691 42692
refl 42583
law 42694
subst 42631 42581 42521 42693 42695
subst 42587 42588 42529 42629 42696
spec 17748 1 17749
spec 17747 42521 42698
subst 42527 42583 42529 42697 42699
subst 42527 42529 42330 42580 42700
* 317 42332
* 17663 42335
= 42703 17745
= 42335 1
* 317 317
* 17663 17663
= 42707 1
+ 317 42519
spec 17665 42519 41663
* 1 317
+ 17727 42711
* 51 17663
* 5 17663
+ 42713 42714
= 42715 1
+ 317 42711
+ 17663 42714
= 42718 17664
= 42714 1
+ 52 42316
+ 39315 425
+ 1 425
= 42722 42723
refl 42721
law 42725
subst 42724 52 1 39375 42726
spec 39382 1 39383
subst 42720 42721 42519 42727 42728
refl 42717
law 42730
subst 42719 42711 42519 42729 42731
+ 1 42714
= 42715 42733
= 42713 1
+ 17709 248
= 42736 1
+ 51 55
+ 51 248
= 42739 317
refl 42738
law 42741
subst 42740 55 1 18355 42742
+ 1 248
= 42736 42744
refl 17728
law 42746
subst 42745 17709 51 17722 42747
subst 42737 42738 317 42743 42748
spec 17729 1 17735
subst 42735 17728 317 42749 42750
refl 42712
law 42752
subst 42734 17727 317 42751 42753
subst 42716 42717 42709 42732 42754
spec 17747 317 42698
subst 42708 42712 42709 42755 42756
subst 42708 42709 42521 42710 42757
* 317 208
* 17663 6
= 42760 17745
refl 42759
law 42762
subst 42761 208 317 34592 42763
* 1 6
= 42335 42765
refl 42332
law 42767
subst 42766 208 317 34592 42768
subst 42705 42759 42706 42764 42769
subst 42705 42706 42521 42758 42770
refl 42702
law 42772
subst 42704 42332 42521 42771 42773
* 1 42335
= 42336 42775
refl 42333
law 42777
subst 42776 208 317 34592 42778
subst 42518 42702 42522 42774 42779
subst 42518 42522 42330 42701 42780
refl 42334
law 42782
subst 42517 42333 42330 42781 42783
subst 42339 42499 42340 42516 42784
subst 42339 42340 42331 42498 42785
subst 42338 42334 42331 42786 42783
+ 51 317
+ 51 42519
* 42788 42789
+ 51 17663
+ 51 42523
* 42791 42792
= 42793 1
+ 1 42528
+ 51 42795
+ 42789 42796
+ 5 42530
+ 51 42798
+ 42792 42799
= 42800 1
+ 42519 42796
+ 51 42802
+ 42523 42799
+ 51 42804
= 42805 317
= 42804 1
+ 42316 42796
+ 1 42808
+ 425 42799
+ 5 42810
= 42811 8
= 42810 1
+ 42316 42795
+ 51 42814
+ 425 42798
+ 51 42816
= 42817 317
= 42816 1
spec 42552 42528 42553
subst 42819 42546 42328 42557 42820
refl 42815
law 42822
subst 42818 42814 42328 42821 42823
spec 42388 42795 42395
subst 42813 42815 42356 42824 42825
refl 42809
law 42827
subst 42812 42808 42356 42826 42828
spec 42559 42796 42560
subst 42807 42809 42357 42829 42830
subst 42807 42357 42330 42358 42831
refl 42803
law 42833
subst 42806 42802 42330 42832 42834
+ 42792 1
+ 51 42558
= 42836 42837
spec 17666 42519 17667
spec 42838 42796 42839
subst 42801 42803 42331 42835 42840
* 51 42789
* 317 42789
+ 42842 42843
* 51 42792
* 17663 42792
+ 42845 42846
= 42847 1
+ 42789 42843
+ 42792 42846
= 42850 42836
= 42846 1
+ 1 42324
+ 42789 42853
+ 5 42341
+ 42792 42855
= 42856 1
+ 42519 42853
+ 51 42858
+ 42523 42855
+ 51 42860
= 42861 317
= 42860 1
+ 42316 42853
+ 1 42864
+ 425 42855
+ 5 42866
= 42867 8
spec 42552 42324 42553
refl 42865
law 42870
subst 42868 42864 42528 42869 42871
spec 42559 42853 42560
subst 42863 42865 42795 42872 42873
refl 42859
law 42875
subst 42862 42858 42795 42874 42876
spec 42838 42853 42839
subst 42857 42859 42796 42877 42878
* 1 42789
+ 42842 42880
* 5 42792
+ 42845 42882
= 42883 1
+ 42789 42880
+ 42792 42882
= 42886 42836
= 42882 1
+ 52 42601
+ 39315 42603
= 42890 1
+ 1 42601
+ 5 42603
= 42893 8
refl 42892
law 42895
subst 42894 42601 42324 42610 42896
+ 1 42603
= 42890 42898
refl 42889
law 42900
subst 42899 52 1 39375 42901
subst 42891 42892 42853 42897 42902
spec 39382 42519 39383
subst 42888 42889 42853 42903 42904
refl 42885
law 42906
subst 42887 42880 42853 42905 42907
+ 1 42882
= 42883 42909
= 42845 1
+ 17709 42642
+ 17709 42644
= 42913 1
+ 51 42642
+ 51 42644
= 42916 317
refl 42915
law 42918
subst 42917 42642 42519 42671 42919
= 42913 42675
refl 42912
law 42922
subst 42921 17709 51 17722 42923
subst 42914 42915 42789 42920 42924
spec 17729 42519 17735
subst 42911 42912 42789 42925 42926
refl 42881
law 42928
subst 42910 42842 42789 42927 42929
subst 42884 42885 42854 42908 42930
spec 17747 42789 42698
subst 42852 42881 42854 42931 42932
subst 42852 42854 42796 42879 42933
refl 42849
law 42935
subst 42851 42843 42796 42934 42936
+ 1 42846
= 42847 42938
refl 42844
law 42940
subst 42939 42842 42789 42927 42941
subst 42848 42849 42797 42937 42942
* 42791 1
+ 55 17745
= 42944 42945
spec 17748 317 17749
spec 42946 42789 42947
subst 42794 42844 42797 42943 42948
subst 42794 42797 42331 42841 42949
* 208 1
s 42951
* 42788 42952
* 42791 42321
= 42954 42944
= 42321 1
+ 42519 51
+ 42523 51
= 42958 1
+ 51 42316
+ 1 42960
spec 15672 42316 15674
+ 42316 51
+ 1 42963
+ 425 51
+ 5 42965
= 42966 8
= 42386 42723
spec 15 42316 4599
spec 42968 51 42969
refl 42964
law 42971
subst 42967 42963 42960 42970 42972
spec 42559 51 42560
subst 42959 42964 42961 42973 42974
subst 42959 42961 42789 42962 42975
s 42519
= 1 42958
+ 42519 0
s 42979
+ 42523 0
s 42981
= 42982 208
add0 42519
law 42984
refl 42980
law 42986
subst 42983 42979 42519 42985 42987
addS 42519 0
law 42989
subst 42959 42980 42977 42988 42990
refl 42957
law 42992
subst 42978 42957 42977 42991 42993
= 42321 208
= 42320 1
* 317 1
* 17663 5
= 42998 1
+ 55 42316
+ 248 425
= 43001 42723
refl 43000
law 43003
subst 43002 55 1 18355 43004
spec 17747 1 42698
subst 42999 43000 42519 43005 43006
= 42320 64
refl 42951
law 43009
subst 43008 208 317 34592 43010
subst 42996 42997 42519 43007 43011
refl 42952
law 43013
subst 42995 42951 42519 43012 43014
subst 42956 42977 42957 42994 43015
subst 42956 42957 42789 42976 43016
refl 42953
law 43018
subst 42955 42952 42789 43017 43019
* 1 42321
= 42322 43021
s 208
= 19774 1
+ 317 51
+ 17663 51
= 43026 1
+ 51 3941
+ 51 34570
= 43029 317
refl 43028
law 43031
subst 43030 3941 317 34569 43032
spec 17665 51 41663
subst 43027 43028 42788 43033 43034
s 317
= 1 43026
+ 317 0
s 43038
+ 17663 0
s 43040
= 43041 208
add0 317
law 43043
refl 43039
law 43045
subst 43042 43038 317 43044 43046
addS 317 0
law 43048
subst 43027 43039 43036 43047 43049
refl 43025
law 43051
subst 43037 43025 43036 43050 43052
= 19774 208
refl 43023
law 43055
subst 43054 208 317 34592 43056
subst 43024 43036 43025 43053 43057
subst 43024 43025 42788 43035 43058
* 43023 42952
refl 43060
law 43061
subst 43022 43023 42788 43059 43062
subst 42323 42953 42790 43020 43063
subst 42323 42790 42331 42950 43064
subst 42323 42331 42334 42787 43065
subst 42319 208 5 29503 43066
mp 42312 42313 43067
intro 43068
mp 42309 4599 43069
intro 43070
gen 43071
mp 211 29496 43072
intro 43073
dne 43074
intro 43075
gen 43076
mp 433 42303 43077
intro 43078
spec 213 1 4599
mp 207 43080 21107
intro 43081
gen 43082
mp 424 43079 43083
intro 43084
imp 411 89
all 43086
= 37996 17
imp 43088 89
all 43089
imp 43090 89
imp 43091 89
imp 702 43092
imp 43093 89
imp 43094 89
all 43095
imp 43096 89
* 208 5
spec 401 43098 4599
spec 43097 17 43099
imp 710 89
all 43101
imp 43102 89
spec 43101 1 4599
imp 38003 710
* 467 1
+ 43106 5
= 43107 598
imp 43108 89
all 43109
imp 43110 89
imp 43111 89
imp 35127 43112
imp 43113 89
imp 43114 35136
all 43115
= 404 605
imp 43117 89
all 43118
imp 43119 89
imp 43120 89
imp 272 43121
imp 43122 89
= 605 274
imp 43124 89
all 43125
imp 43126 89
imp 43127 89
imp 272 43128
imp 43129 89
imp 43123 43130
all 43131
all 43132
spec 415 127 4599
spec 43133 17 43134
spec 43116 5 43135
spec 43105 1 43136
mp 411 43137 4599
mp 281 43104 43138
intro 43139
mp 43103 4599 43140
intro 43141
gen 43142
mp 43087 43100 43143
intro 43144
dne 43145
gen 43146
gen 43147
gen 43148
mp 422 43085 43149
intro 43150
mp 410 4599 38142
intro 43152
dne 43153
mp 272 4599 43154
mp 408 4599 4599
intro 43156
intro 43157
mp 410 4599 43158
intro 43159
dne 43160
spec 550 1 4599
= 1 38155
subst 43163 404 142 4599 38163
subst 7117 404 274 38164 43164
mp 275 43162 43165
intro 43166
mp 552 4599 43167
intro 43168
gen 43169
mp 407 43161 43170
intro 43171
dne 43172
mp 278 43155 43173
intro 43174
intro 43175
gen 43176
gen 43177
gen 43178
gen 43179
mp 416 43151 43180
intro 43181
= 390 183
imp 43183 89
all 43184
imp 43185 89
imp 43186 89
imp 388 43187
imp 43188 89
imp 43189 89
all 43190
imp 43191 89
imp 400 43192
all 43193
= 29508 0
imp 43195 89
all 43196
imp 43197 89
imp 43198 89
imp 29507 43199
imp 43200 89
imp 43201 89
all 43202
imp 43203 89
ind 400
+ 58 0
= 43206 0
imp 43207 89
all 43208
imp 43209 89
imp 43210 89
imp 321 43211
imp 43212 89
spec 43202 0 4599
mp 321 4599 41613
* 208 0
+ 43216 0
= 43217 0
spec 43208 0 4599
* 6 0
+ 43220 0
= 43221 1
mul0 208
law 43223
add0 43216
law 43225
subst 43222 43216 0 43224 43226
mp 43218 43219 43227
intro 43228
mp 43210 43215 43229
intro 43230
mp 43213 43214 43231
intro 43232
mp 43204 43205 43233
+ 657 5
= 43235 384
imp 43236 89
all 43237
imp 43238 89
imp 43239 89
imp 26575 43240
imp 43241 89
imp 43242 89
all 43243
imp 43244 89
mp 394 4599 4599
intro 43246
intro 43247
mp 396 4599 43248
intro 43249
dne 43250
+ 33900 5
= 43252 647
imp 43253 89
all 43254
imp 43255 89
imp 43256 89
imp 29534 43257
imp 43258 89
imp 43259 89
all 43260
imp 43261 89
= 6 384
imp 43263 89
= 35332 647
imp 43265 89
all 43266
imp 43267 89
+ 657 183
= 43269 384
imp 43270 89
all 43271
imp 43272 89
imp 43273 89
imp 43268 43274
imp 43275 89
spec 43260 6 4599
imp 41642 89
= 35337 5
imp 43279 89
all 43280
imp 43281 89
imp 43278 43282
imp 21058 43283
spec 225 6 4599
spec 43284 384 43285
mp 37396 43286 4599
mp 43264 43287 4599
mp 43268 4599 43288
+ 389 6
= 43290 183
spec 43271 1 4599
+ 654 183
= 43293 1
s 390
s 38185
= 43296 208
refl 43295
law 43298
subst 43297 390 17 4599 43299
addS 389 5
law 43301
subst 43294 43295 183 43300 43302
mp 43291 43292 43303
intro 43304
mp 43273 43289 43305
intro 43306
mp 43276 43277 43307
intro 43308
mp 43262 4599 43309
intro 43310
+ 657 0
= 43312 384
imp 43313 89
all 43314
imp 43315 89
imp 43316 89
imp 23868 43317
imp 43318 89
spec 43260 0 4599
spec 321 127 4599
mp 23868 4599 43321
* 384 208
+ 43323 0
= 43324 183
spec 43314 208 4599
+ 38600 0
= 43327 1
+ 389 384
= 38446 1
+ 64 1
+ 64 183
= 43331 43332
= 1 647
= 1 183
refl 6
law 43336
subst 43335 6 384 4599 43337
refl 384
law 43339
subst 43334 384 6 43338 43340
+ 58 6
refl 43342
law 43343
subst 43333 6 384 43341 43344
subst 43330 43290 183 43303 43345
mulS 384 1
law 43347
add0 43323
law 43349
subst 43328 43323 43329 43348 43350
subst 43328 43329 183 43346 43351
mp 43325 43326 43352
intro 43353
mp 43316 43322 43354
intro 43355
mp 43319 43320 43356
intro 43357
mp 43262 4599 43358
intro 43359
mp 43264 43311 43360
intro 43361
dne 43362
mp 43262 4599 43363
intro 43364
gen 43365
mp 393 43251 43366
intro 43367
dne 43368
intro 43369
mp 396 4599 38338
intro 43371
dne 43372
mp 388 43370 43373
mp 43245 4599 43374
intro 43375
gen 43376
mp 399 4599 43377
intro 43378
dne 43379
intro 43380
gen 43381
mp 43194 43234 43382
gen 43383
mp 402 43182 43384
intro 43385
= 8 384
imp 43387 89
all 43388
imp 43389 89
imp 43390 369
imp 330 43391
all 43392
imp 43393 373
imp 43394 89
imp 43395 89
imp 330 43396
imp 43397 89
imp 43398 89
all 43399
imp 43400 89
imp 381 43401
all 43402
imp 2340 369
imp 330 43404
all 43405
imp 43406 215
imp 43407 89
imp 43408 89
imp 330 43409
imp 43410 89
imp 43411 89
all 43412
imp 43413 89
ind 381
= 59 183
imp 43416 89
all 43417
imp 43418 89
imp 2340 43419
imp 330 43420
all 43421
imp 117 89
imp 43422 43423
imp 43424 89
imp 43425 89
imp 321 43426
imp 43427 89
spec 43412 208 4599
= 317 0
imp 43430 89
all 43431
imp 43432 89
spec 196 0 4599
spec 14314 1 14315
spec 14313 0 43435
mp 330 43436 4599
mp 2340 43437 4599
mp 43433 43434 43438
intro 43439
dne 43440
intro 43441
intro 43442
gen 43443
mp 43422 4599 43444
mp 117 43445 37978
intro 43446
mp 43425 43215 43447
intro 43448
mp 43428 43429 43449
intro 43450
mp 43414 43415 43451
= 8 647
imp 43453 89
all 43454
imp 43455 89
imp 43456 369
imp 330 43457
all 43458
imp 721 89
imp 43459 43460
imp 43461 89
imp 43462 89
imp 330 43463
imp 43464 89
imp 43465 89
all 43466
imp 43467 89
* 5 183
= 317 43469
imp 43470 89
all 43471
imp 43472 89
* 17 384
= 59 43474
imp 43475 89
all 43476
imp 43477 89
imp 43390 43478
imp 330 43479
all 43480
= 128 43469
imp 43482 89
all 43483
imp 43484 89
imp 43485 89
imp 43481 43486
imp 43487 89
imp 43488 89
imp 43473 43489
imp 43490 89
spec 43466 42765 4599
spec 336 6 19745
mp 330 43493 4599
spec 321 5 4599
mp 27719 43494 43495
mp 43473 4599 43496
imp 43335 89
spec 25939 183 25941
imp 449 502
imp 330 43500
spec 43501 1 4599
mp 330 43502 4599
spec 352 17 26576
spec 224 183 38694
mp 43390 43505 4599
mp 43498 43506 4599
mp 388 43504 43507
mp 365 43503 43508
mp 369 43499 43509
mp 43478 4599 43510
intro 43511
= 64 43469
spec 43476 5 4599
= 2136 43474
subst 4079 1 183 4599 8179
* 1 384
= 389 43517
spec 66 183 4599
spec 43518 5 43519
subst 43515 183 1 43516 43520
mp 43513 43514 43521
intro 43522
mp 43478 4599 43523
intro 43524
mp 43498 43512 43525
intro 43526
dne 43527
intro 43528
intro 43529
gen 43530
mp 43481 4599 43531
= 8 43469
imp 43533 89
all 43534
imp 43535 89
spec 21146 1 21147
spec 38838 42765 43537
mp 136 43538 4599
spec 360 1 4599
spec 359 6 43540
mp 27719 43541 43495
mp 43536 43539 43542
mp 43485 43532 43543
intro 43544
mp 43488 43497 43545
intro 43546
mp 43491 43492 43547
intro 43548
intro 43549
mp 136 4599 4599
intro 43551
intro 43552
mp 374 4599 43553
intro 43554
dne 43555
mp 136 43550 43556
intro 43557
mp 372 4599 4599
intro 43559
intro 43560
mp 374 4599 43561
intro 43562
dne 43563
mp 372 43558 43564
intro 43565
mp 375 4599 4599
intro 43567
intro 43568
mp 377 4599 43569
intro 43570
dne 43571
mp 375 43566 43572
intro 43573
mp 377 4599 37362
intro 43575
dne 43576
mp 330 43574 43577
intro 43578
mp 378 43579 4599
mp 43468 4599 43580
intro 43581
gen 43582
mp 380 4599 43583
intro 43584
dne 43585
intro 43586
gen 43587
mp 43403 43452 43588
gen 43589
mp 383 43386 43590
intro 43591
+ 17682 1
= 43593 69
imp 43594 89
all 43595
imp 43596 89
= 25 17682
imp 43598 89
all 43599
imp 43600 89
= 128 17684
imp 43602 89
all 43603
imp 43604 89
+ 17684 1
= 43606 5
imp 43607 89
all 43608
imp 43609 89
imp 43610 136
imp 43605 43611
spec 38839 39315 38840
spec 43612 59 43613
= 5 39315
spec 38697 39315 38698
= 1 17682
refl 39315
law 43618
subst 43617 39315 5 31481 43619
mp 43615 43616 43620
mp 43601 43614 43621
= 43606 163
imp 43623 89
all 43624
imp 43625 89
imp 330 43626
imp 26460 43627
= 162 2483
imp 43629 89
all 43630
imp 43631 89
imp 123 43632
imp 38882 43633
all 43634
= 27005 163
imp 43636 89
all 43637
imp 43638 89
imp 123 43639
imp 27424 43640
all 43641
all 43642
spec 172 5 4599
spec 43643 5 43644
spec 43635 51 43645
spec 43628 1 43646
mp 26457 43647 26482
mp 330 43648 4599
mp 43597 43622 43649
intro 43650
gen 43651
gen 43652
mp 361 43592 43653
intro 43654
+ 17782 1
= 43656 34570
imp 43657 89
all 43658
imp 43659 89
= 17872 18
imp 43661 89
all 43662
imp 43663 89
imp 43664 2101
all 43665
spec 181 5 4599
spec 43666 1 43667
spec 179 51 43668
= 184 34570
imp 43670 89
all 43671
imp 43672 89
= 43656 183
imp 43674 89
all 43675
imp 43676 89
+ 16862 1
= 43678 384
imp 43679 89
all 43680
imp 43681 89
= 43678 5
imp 43683 89
all 43684
imp 43685 89
imp 21058 43686
imp 43682 43687
+ 17025 1
= 43689 17
imp 43690 89
all 43691
imp 43692 89
= 43689 5
imp 43694 89
all 43695
imp 43696 89
imp 123 43697
imp 43693 43698
all 43699
spec 140 34570 4599
spec 43700 6 43701
spec 43688 3941 43702
= 34570 6
imp 41645 43686
spec 125 34570 4599
spec 43705 6 43706
subst 43335 6 17663 41656 43337
subst 41645 17663 6 43708 41643
mp 43704 43707 43709
mp 43677 43703 43710
= 7 34570
imp 43712 89
all 43713
imp 43714 89
imp 201 21058
imp 27436 43716
spec 32424 208 32425
spec 43717 3941 43718
mp 188 43719 4599
= 208 3941
spec 34563 3941 34564
subst 34571 3941 317 34569 34583
subst 34562 317 3941 43723 34592
mp 43721 43722 43724
mp 43715 43720 43725
mp 43673 43711 43726
mp 43660 43669 43727
intro 43728
gen 43729
gen 43730
mp 354 43655 43731
intro 43732
= 1087 434
imp 43734 89
all 43735
imp 43736 89
* 127 64
= 43738 69
spec 43735 64 4599
* 142 19434
= 43741 1
* 339 5
* 2483 17
= 43744 2136
refl 43743
law 43746
subst 43745 339 17 4599 43747
= 1 43744
spec 25478 5 25484
subst 43749 43743 43738 43750 43747
subst 43742 43743 69 43748 43751
mp 43739 43740 43752
intro 43753
mp 43737 4599 43754
intro 43755
gen 43756
mp 342 4599 43757
intro 43758
dne 43759
intro 43760
gen 43761
gen 43762
gen 43763
mp 351 43733 43764
intro 43765
+ 17709 1
= 43767 69
imp 43768 89
all 43769
imp 43770 89
= 317 17709
imp 43772 89
all 43773
imp 43774 89
= 43767 5
imp 43776 89
all 43777
imp 43778 89
imp 43779 330
imp 43775 43780
spec 14314 17709 14315
spec 43781 59 43782
= 51 17709
= 51 1
imp 43785 330
spec 125 51 4599
spec 43786 17709 43787
= 1 17709
refl 17709
law 43790
subst 43789 17709 51 17722 43791
mp 43784 43788 43792
mp 43775 43783 43793
= 43767 163
imp 43795 89
all 43796
imp 43797 89
imp 330 43798
imp 579 43799
= 38889 2483
imp 43801 89
all 43802
imp 43803 89
imp 123 43804
imp 445 43805
all 43806
spec 38904 5 38905
spec 43807 51 43808
spec 43800 1 43809
mp 326 43810 4599
mp 330 43811 4599
mp 43771 43794 43812
intro 43813
intro 43814
gen 43815
gen 43816
mp 338 43766 43817
intro 43818
gen 27725
mp 322 43819 43820
intro 43821
= 51 293
imp 43823 89
all 43824
imp 43825 89
imp 43826 89
imp 291 43827
imp 43828 89
imp 36229 43829
imp 266 43830
all 43831
all 43832
imp 43833 36248
imp 43834 89
imp 43835 89
imp 36222 43836
imp 43837 89
imp 43838 89
all 43839
imp 43840 89
spec 314 51 4599
= 284 36289
imp 43843 89
all 43844
imp 43845 89
+ 36294 282
= 51 43847
imp 43848 89
all 43849
imp 43850 89
imp 43851 89
imp 43846 43852
imp 43853 89
imp 36286 43854
imp 266 43855
all 43856
all 43857
imp 43858 36307
imp 43859 89
imp 43860 89
imp 36271 43861
imp 43862 89
spec 43839 51 4599
mp 43858 4599 36408
mp 36271 43865 36380
intro 43866
mp 43860 36381 43867
intro 43868
mp 43863 43864 43869
intro 43870
mp 43841 43842 43871
intro 43872
mp 316 43822 43873
intro 43874
imp 132 89
= 236 235
= 235 30974
imp 43878 26624
imp 41618 43879
= 30974 236
imp 43881 2319
imp 2101 43882
all 43883
spec 241 5 4599
spec 43884 17 43885
spec 43880 1 43886
imp 43460 449
spec 221 17 4599
spec 43888 5 43889
mp 43876 43890 4599
mp 461 43887 43891
* 127 6
= 1 43893
refl 235
law 43895
subst 43894 235 236 4599 43896
mp 43877 43892 43897
subst 1118 5 17 43898 10506
mp 37 4599 43899
intro 43900
= 30974 235
imp 43902 20128
imp 147 43903
* 142 208
= 43905 236
imp 43906 21343
imp 21139 43907
all 43908
spec 241 17 4599
spec 43909 5 43910
spec 43904 1 43911
mp 132 43912 4599
mp 237 43913 4599
mp 37 4599 43914
intro 43915
mp 43876 43901 43916
intro 43917
dne 43918
intro 43919
gen 43920
gen 43921
gen 43922
mp 245 43875 43923
intro 43924
= 42765 0
= 142 143
= 1 20955
refl 17790
law 43929
subst 43928 17790 127 26958 43930
subst 43927 0 1 13170 43931
subst 13417 128 17 4599 43932
intro 43933
= 43331 0
= 39908 0
imp 43936 206
spec 233 64 4599
spec 43937 1 43938
+ 19434 5
= 43940 1
= 1 43469
mulS 1 5
law 43943
refl 42765
law 43945
subst 43942 42765 43331 43944 43946
subst 43941 42765 0 4599 43947
mp 43935 43939 43948
mp 206 43934 43949
intro 43950
+ 43893 42765
+ 43893 0
= 43952 43953
+ 1 43469
= 43955 10765
= 43469 0
imp 43956 43957
+ 1 43474
= 43959 13
= 43474 5
imp 43960 43961
all 43962
spec 46 42765 4599
spec 43963 0 43964
spec 43958 43893 43965
* 142 183
+ 43967 43469
= 43968 1
* 128 6
* 3329 183
= 43971 1
* 17 6
* 127 183
= 43974 1
+ 43967 0
= 1 43976
add0 43893
law 43978
refl 43953
law 43980
subst 43977 43953 43893 43979 43981
= 1 43967
refl 43893
law 43984
subst 43983 43893 43973 4599 43985
subst 43975 43893 43953 43982 43986
* 1 183
= 43971 43988
refl 43970
law 43990
subst 43989 128 17 4599 43991
subst 43972 43973 43953 43987 43992
+ 19444 127
+ 64 43994
+ 1 43995
= 1 43971
* 3869 17663
* 18393 17623
= 43999 1
+ 1 64
+ 44001 43994
+ 41875 1
+ 5 39908
= 44003 44004
spec 22 64 15696
spec 44005 43994 44006
* 1 17663
* 127 17663
+ 44008 44009
* 5 17623
* 142 17623
+ 44011 44012
= 44013 1
+ 44001 44009
+ 41875 44012
= 44016 44003
= 44012 1
+ 127 19444
spec 17097 19444 17098
+ 17684 163
+ 25984 161
= 44022 1
+ 127 163
+ 142 161
= 44025 143
refl 44024
law 44027
subst 44026 163 19444 31003 44028
= 44022 36124
spec 53 127 4599
refl 44021
law 44032
subst 44030 17684 127 44031 44033
subst 44023 44024 44019 44029 44034
* 142 317
+ 25984 1087
= 44036 44037
spec 41942 51 41943
spec 44038 5 44039
subst 44018 44021 44019 44035 44040
subst 44018 44019 43994 44020 44041
refl 44015
law 44043
subst 44017 44009 43994 44042 44044
+ 1 44012
= 44013 44046
= 44011 1
+ 52 64
+ 39315 19434
+ 1 19434
= 44050 44051
refl 44049
law 44053
subst 44052 52 1 39375 44054
spec 39382 5 39383
subst 44048 44049 44001 44055 44056
refl 44010
law 44058
subst 44047 44008 44001 44057 44059
subst 44014 44015 44002 44045 44060
* 18393 1
+ 59 1087
= 44062 44063
spec 79 127 39393
spec 44064 17663 44065
subst 44000 44010 44002 44061 44066
subst 44000 44002 43996 44007 44067
* 3869 6
* 18393 183
= 44070 44062
refl 44069
law 44072
subst 44071 6 17663 41656 44073
spec 17097 1 17098
subst 43989 128 3869 44075 43991
subst 43972 44069 43998 44074 44076
subst 43972 43998 43996 44068 44077
subst 43997 43970 43996 44078 43991
+ 43994 44001
+ 2700 142
+ 44081 41875
= 44082 1
+ 64 127
+ 1 44084
+ 19444 44085
+ 19434 142
+ 5 44087
+ 2700 44088
= 44089 1
+ 19444 44084
+ 1 44091
+ 2700 44087
+ 5 44093
= 44094 8
+ 2700 39908
+ 19434 35974
= 44096 44097
spec 42046 64 42047
spec 44098 127 44099
refl 44092
law 44101
subst 44095 44091 43995 44100 44102
spec 42046 1 42047
spec 41113 44084 44104
subst 44090 44092 43996 44103 44105
+ 127 44001
+ 19444 44107
+ 142 41875
+ 2700 44109
= 44110 35974
= 44109 1
+ 127 64
+ 1 44113
+ 142 19434
+ 5 44115
= 44116 8
spec 17097 64 17098
refl 44114
law 44119
subst 44117 44113 44084 44118 44120
spec 17823 64 39682
subst 44112 44114 44085 44121 44122
refl 44108
law 44124
subst 44111 44107 44085 44123 44125
+ 44081 1
+ 2700 143
= 44127 44128
+ 986 5
+ 44130 1
= 44131 42042
all 44132
spec 23 19444 4599
spec 44133 127 44134
spec 44129 44001 44135
subst 44083 44108 44086 44126 44136
subst 44083 44086 43996 44106 44137
+ 43994 42765
+ 44081 43469
= 44140 44127
= 43469 1
= 43469 59
subst 44143 6 17663 41656 43946
subst 44142 44008 44001 44057 44144
refl 44139
law 44146
subst 44141 42765 44001 44145 44147
= 43968 43955
= 43967 1
= 43967 1087
subst 44151 6 17663 41656 43985
subst 44150 44009 43994 44042 44152
refl 43952
law 44154
subst 44149 43893 43994 44153 44155
subst 43969 44139 44080 44148 44156
subst 43969 44080 43996 44138 44157
subst 43969 43996 43970 44079 44158
subst 43969 43970 43953 43993 44159
mp 43954 43966 44160
mp 43926 43951 44161
mp 20128 4599 44162
intro 44163
gen 44164
mp 131 4599 44165
intro 44166
dne 44167
intro 44168
intro 44169
gen 44170
gen 44171
gen 44172
mp 242 43925 44173
intro 44174
+ 5 208
= 44176 0
= 208 0
imp 44177 44178
imp 232 44179
all 44180
= 10765 0
imp 44182 2185
ind 232
mp 44183 44184 21422
= 9 0
nz 8
law 44187
s 18
= 44189 1
+ 17 6
= 1 44191
addS 5 1
law 44193
refl 44176
law 44195
subst 44192 44176 9 44194 44196
subst 44190 44176 0 4599 44197
mp 44186 44188 44198
intro 44199
dne 44200
intro 44201
intro 44202
gen 44203
mp 44181 44185 44204
gen 44205
mp 234 44175 44206
intro 44207
spec 32424 1 32425
spec 21060 5 44209
spec 35587 1 35588
mp 123 44211 4599
mp 202 44212 4599
mp 201 44210 44213
mp 219 44214 4599
mp 36385 36386 44215
intro 44216
dne 44217
intro 44218
intro 44219
gen 44220
gen 44221
mp 230 44208 44222
intro 44223
mp 207 43080 4599
spec 937 1 4599
+ 647 5
= 44227 1
= 1 148
refl 150
law 44230
subst 44229 150 17 4599 44231
subst 1238 17 150 44232 8567
= 44227 143
+ 51 3869
+ 127 208
+ 142 6
= 1 44237
= 44237 1
+ 142 17663
= 44240 1
+ 51 3329
= 44242 317
refl 17819
law 44244
subst 44243 128 3869 44075 44245
spec 17040 1 17045
subst 44241 17819 44235 44246 44247
= 44237 143
refl 44236
law 44250
subst 44249 208 317 34592 44251
subst 44239 17818 44235 44248 44252
subst 44238 44236 44235 44253 44251
+ 17074 1
+ 17036 5
= 44256 1
+ 17036 1
= 44258 17039
spec 17666 127 17667
spec 44259 1 44260
subst 44257 17819 44235 44246 44261
= 44227 13
refl 751
law 44264
subst 44263 384 17074 36151 44265
subst 44228 44255 44235 44262 44266
subst 44228 44235 44236 44254 44267
subst 44234 208 5 29503 44268
subst 44228 150 17 44233 44269
mp 3104 44226 44270
intro 44271
mp 939 4599 44272
intro 44273
gen 44274
mp 211 44225 44275
intro 44276
dne 44277
mp 3107 4599 44278
intro 44279
= 127 128
subst 44281 0 1 13170 31516
subst 10286 25 5 4599 44282
mp 37 4599 44283
intro 44284
dne 44285
mp 3107 4599 44286
intro 44287
mp 207 44280 44288
intro 44289
dne 44290
mp 3107 4599 44291
intro 44292
gen 44293
mp 122 4599 44294
intro 44295
dne 44296
intro 44297
intro 44298
gen 44299
gen 44300
mp 226 44224 44301
intro 44302
imp 201 89
= 8 183
imp 44305 89
all 44306
imp 44307 89
imp 44304 44308
all 44309
imp 221 44310
all 44311
imp 112 89
imp 44313 2340
all 44314
ind 221
mp 112 4599 21158
intro 44317
dne 44318
intro 44319
gen 44320
mp 44315 44316 44321
spec 190 1 4599
spec 189 17 44323
spec 43888 1 4599
imp 721 27404
spec 190 17 4599
spec 44326 1 44327
mp 136 44328 4599
subst 16849 208 5 29503 44329
mp 3107 4599 44330
intro 44331
mp 373 44325 44332
mp 365 44324 44333
subst 43456 208 5 29503 44334
mp 26491 4599 44335
intro 44336
gen 44337
mp 211 44225 44338
intro 44339
dne 44340
mp 44308 4599 44341
intro 44342
spec 112 6 4599
subst 43390 0 1 13170 44344
mp 44308 4599 44345
intro 44346
mp 207 44343 44347
intro 44348
dne 44349
intro 44350
gen 44351
intro 44352
gen 44353
mp 44312 44322 44354
mp 222 44303 44355
intro 44356
imp 44178 89
= 6 208
imp 44359 89
all 44360
imp 44361 89
imp 44358 44362
imp 213 44363
all 44364
= 0 208
imp 44366 89
all 44367
imp 44368 89
imp 2194 44369
ind 213
dne 30149
intro 44372
mp 44370 44371 44373
= 208 208
spec 44360 1 4599
refl 208
law 44377
mp 44375 44376 44378
intro 44379
intro 44380
intro 44381
gen 44382
mp 44365 44374 44383
mp 214 44357 44384
intro 44385
mp 201 44210 4599
spec 124 5 13062
subst 1118 5 1 4599 10506
mp 4079 44388 44389
mp 219 44387 44390
mp 36385 36386 44391
intro 44392
intro 44393
gen 44394
gen 44395
mp 205 44386 44396
intro 44397
nz 1
law 44399
= 44176 14633
+ 1 6
= 44402 10765
= 6 0
imp 44403 44404
= 14572 13
= 183 5
imp 44406 44407
all 44408
spec 46 208 4599
spec 44409 0 44410
spec 44405 5 44411
= 44191 1
= 1 17788
refl 14633
law 44415
subst 44414 14633 5 28121 44416
subst 41628 5 14633 44417 4599
+ 17 17663
= 44419 1
spec 15683 1 15689
subst 44420 15671 41625 41635 44421
= 44191 25
subst 44423 208 317 34592 44196
subst 44413 15670 41625 44422 44424
subst 44413 41625 7 41661 44425
subst 44413 7 14633 44418 44426
mp 44401 44412 44427
mp 44178 44400 44428
mp 89 4599 44429
intro 44430
gen 44431
mp 194 4599 44432
intro 44433
dne 44434
intro 44435
gen 44436
mp 197 44398 44437
intro 44438
spec 27434 1 4599
+ 384 5
= 44441 208
= 1 150
refl 25
law 44444
subst 44443 25 5 4599 44445
subst 1118 5 25 44446 10506
= 44441 1
+ 51 42
s 25
= 1 4377
= 4377 1
+ 42 51
+ 13241 51
= 44454 1
+ 1 17623
spec 15672 17 15674
+ 1 17782
+ 5 16862
= 44459 8
refl 44458
law 44461
subst 44460 17782 17623 17785 44462
+ 13241 1
= 44464 15685
spec 22 17 15696
spec 44465 51 44466
subst 44455 44458 44456 44463 44467
subst 44455 44456 44449 44457 44468
s 42
= 1 44454
+ 42 0
s 44472
+ 13241 0
s 44474
= 44475 208
add0 42
law 44477
refl 44473
law 44479
subst 44476 44472 42 44478 44480
addS 42 0
law 44482
subst 44455 44473 44470 44481 44483
refl 44453
law 44485
subst 44471 44453 44470 44484 44486
= 4377 208
refl 44450
law 44489
subst 44488 25 42 28591 44490
subst 44452 44470 44453 44487 44491
subst 44452 44453 44449 44469 44492
subst 44451 44450 44449 44493 44490
+ 17074 5
= 44495 1
+ 51 150
= 44497 317
refl 15682
law 44499
subst 44498 25 42 28591 44500
= 44255 17819
spec 17666 17 17667
spec 44502 1 44503
subst 44496 15682 44449 44501 44504
= 44441 13
refl 184
law 44507
subst 44506 183 17623 17804 44508
subst 44448 41636 44449 44505 44509
subst 44448 44449 44450 44494 44510
subst 44442 25 5 44447 44511
mp 185 44440 44512
intro 44513
mp 27436 4599 44514
intro 44515
gen 44516
mp 122 4599 44517
intro 44518
dne 44519
intro 44520
gen 44521
gen 44522
mp 191 44439 44523
intro 44524
spec 145 1 4599
+ 128 5
= 44527 18
= 17872 128
= 3329 127
imp 44529 44530
= 36952 8
= 11473 5
imp 44532 44533
all 44534
spec 40 128 4599
spec 44535 17 44536
spec 44531 5 44537
+ 3329 17
= 44539 1
+ 1 13241
+ 148 5
= 1 44542
= 44542 1
+ 13415 5
= 44545 1
+ 5 3869
spec 32 127 15782
+ 17 3329
= 44549 25
refl 15685
law 44551
subst 44550 128 3869 44075 44552
+ 13415 1
+ 17 143
= 44554 44555
spec 15762 127 15763
spec 44556 1 44557
subst 44546 15685 44547 44553 44558
subst 44546 44547 44541 44548 44559
= 44542 13
refl 174
law 44562
subst 44561 150 13241 28861 44563
subst 44544 44464 44541 44560 44564
subst 44543 174 44541 44565 44563
+ 3869 5
+ 18393 17
= 44568 1
+ 1 150
+ 5 148
= 44571 8
refl 44570
law 44573
subst 44572 150 13241 28861 44574
+ 18393 1
= 44576 17822
spec 22 127 15696
spec 44577 5 44578
subst 44569 44570 44541 44575 44579
= 44539 42
refl 44527
law 44582
subst 44581 128 3869 44075 44583
subst 44540 44567 44541 44580 44584
subst 44540 44541 174 44566 44585
subst 44540 174 18 4599 44586
mp 44528 44538 44587
mp 129 44526 44588
intro 44589
mp 147 4599 44590
intro 44591
gen 44592
mp 177 4599 44593
intro 44594
dne 44595
intro 44596
gen 44597
gen 44598
gen 44599
mp 182 44525 44600
intro 44601
= 36057 161
imp 44603 89
all 44604
imp 44605 89
= 36069 1946
imp 44607 89
all 44608
imp 44609 89
+ 19444 1087
+ 1946 44611
= 44612 161
spec 44608 44611 4599
+ 2700 64
+ 9669 44615
= 44616 1895
= 1 17910
refl 561
law 44619
subst 44618 561 142 4599 44620
subst 3372 142 561 44621 8580
* 17910 5
+ 2700 44623
+ 9669 44624
* 17910 1
= 44625 44626
= 1 3329
refl 128
law 44629
subst 44628 128 17 4599 44630
subst 1238 17 128 44631 8567
= 44625 1
+ 19444 986
+ 19724 44634
+ 64 44635
* 561 128
* 17910 3329
= 1 44638
= 44638 1
* 14914 3869
* 15139 18393
= 44642 1
+ 64 19444
+ 19724 986
+ 44644 44645
+ 19434 2700
+ 1851 3829
+ 44647 44648
= 44649 1
+ 19444 44645
+ 64 44651
+ 2700 44648
+ 19434 44653
= 44654 39908
+ 2700 39199
+ 1851 35974
= 44656 44657
spec 42046 19724 42047
spec 44658 986 44659
refl 44652
law 44661
subst 44655 44651 44635 44660 44662
+ 44647 1
= 44664 44097
spec 40014 19444 40015
spec 44665 44645 44666
subst 44650 44652 44636 44663 44667
* 5 3869
* 450 3869
+ 44669 44670
* 17 18393
* 598 18393
+ 44672 44673
= 44674 1
+ 44644 44670
+ 44647 44673
= 44677 44664
= 44673 1
+ 2063 1946
+ 26254 9669
= 44681 1
+ 19724 1946
+ 1851 9669
= 44684 39199
spec 39743 127 39744
refl 44683
law 44687
subst 44685 1946 986 44686 44688
+ 1 9669
= 44681 44690
refl 44680
law 44692
subst 44691 2063 19724 39745 44693
subst 44682 44683 44645 44689 44694
* 598 8
+ 26254 2263
= 44696 44697
spec 29310 1 29311
spec 44698 127 44699
subst 44679 44680 44645 44695 44700
refl 44676
law 44702
subst 44678 44670 44645 44701 44703
+ 1 44673
= 44674 44705
= 44672 1
+ 59 19444
+ 69 2700
= 44709 35975
refl 44708
law 44711
subst 44710 59 64 19459 44712
spec 39331 1 39332
spec 72 127 44714
subst 44707 44708 44644 44713 44715
refl 44671
law 44717
subst 44706 44669 44644 44716 44718
subst 44675 44676 44646 44704 44719
* 15139 1
+ 70 2263
= 44721 44722
* 150 1
+ 339 59
= 44724 44725
all 44726
spec 80 5 4599
spec 44727 450 44728
spec 44723 3869 44729
subst 44643 44671 44646 44720 44730
subst 44643 44646 44636 44668 44731
* 14914 128
* 15139 3329
= 44734 44721
refl 44733
law 44736
subst 44735 128 3869 44075 44737
* 1 3329
= 44638 44739
spec 15706 5 15707
refl 44637
law 44742
subst 44740 561 14914 44741 44743
subst 44640 44733 44641 44738 44744
subst 44640 44641 44636 44732 44745
subst 44639 44637 44636 44746 44743
+ 19724 19444
+ 64 44748
+ 986 44749
+ 1851 2700
+ 19434 44751
+ 3829 44752
= 44753 1
+ 986 44748
+ 64 44755
+ 3829 44751
+ 19434 44757
= 44758 39908
= 44757 1
+ 986 19444
+ 19724 44761
+ 3829 2700
+ 1851 44763
= 44764 39199
+ 3829 1
+ 1 3829
= 44766 44767
spec 15 986 4599
spec 44768 19444 44769
refl 44762
law 44771
subst 44765 44761 44634 44770 44772
+ 3829 39199
+ 1851 44766
= 44774 44775
+ 18412 8
+ 18412 1
+ 5 44778
= 44777 44779
all 44780
spec 34 986 4599
spec 44781 19724 44782
spec 44776 19444 44783
subst 44760 44762 44635 44773 44784
refl 44756
law 44786
subst 44759 44755 44635 44785 44787
+ 3829 39908
+ 19434 44766
= 44789 44790
spec 44781 64 44782
spec 44791 44748 44792
subst 44754 44756 44636 44788 44793
* 561 1
+ 19444 44795
+ 986 44796
+ 3829 44624
= 44798 44766
= 44624 1
+ 64 19724
+ 19444 44801
+ 19434 1851
+ 2700 44803
= 44804 1
+ 19444 19724
+ 64 44806
+ 2700 1851
+ 19434 44808
= 44809 39908
spec 35976 19724 35977
refl 44807
law 44812
subst 44810 44806 44748 44811 44813
spec 44098 19724 44099
subst 44805 44807 44749 44814 44815
= 44624 35974
= 44623 1
* 14914 1
* 15139 5
= 44820 1
+ 59 2063
+ 69 26254
= 44823 1
+ 64 2063
+ 19434 26254
= 44826 39908
refl 44825
law 44828
subst 44827 2063 19724 39745 44829
= 44823 29279
refl 44822
law 44832
subst 44831 59 64 19459 44833
subst 44824 44825 44801 44830 44834
spec 44723 1 44729
subst 44821 44822 44801 44835 44836
= 44623 64
refl 44795
law 44839
subst 44838 561 14914 44741 44840
subst 44818 44819 44801 44837 44841
refl 44796
law 44843
subst 44817 44795 44801 44842 44844
subst 44800 44802 44749 44816 44845
refl 44797
law 44847
subst 44799 44796 44749 44846 44848
+ 1 44624
= 44625 44850
+ 1946 44796
refl 44852
law 44853
subst 44851 1946 986 44686 44854
subst 44633 44797 44750 44849 44855
subst 44633 44750 44636 44794 44856
subst 44633 44636 44637 44747 44857
subst 44627 128 17 44632 44858
subst 44617 561 142 44622 44859
mp 44613 44614 44860
intro 44861
mp 44610 4599 44862
intro 44863
gen 44864
mp 131 4599 44865
intro 44866
dne 44867
mp 44606 4599 44868
intro 44869
gen 44870
mp 146 4599 44871
intro 44872
dne 44873
intro 44874
intro 44875
gen 44876
gen 44877
gen 44878
gen 44879
mp 173 44602 44880
intro 44881
+ 1525 1
= 44883 148
imp 44884 89
all 44885
imp 44886 89
+ 1949 1
= 44888 1525
imp 44889 89
all 44890
imp 44891 89
+ 1525 8
= 44893 148
spec 44890 8 4599
+ 1949 18
= 44896 3869
+ 17910 1
= 44896 44898
= 44896 1
+ 5 31730
+ 1 44901
+ 561 128
+ 17910 3329
= 1 44904
= 44904 1
+ 14914 3869
+ 15139 18393
= 44908 1
+ 1 31730
+ 5 44910
spec 32 31730 15782
+ 450 3869
+ 5 44913
+ 598 18393
+ 17 44915
= 44916 25
= 44915 1
+ 1 1525
+ 5 1949
= 44920 8
spec 15706 127 15707
refl 44919
law 44923
subst 44921 1525 31730 44922 44924
+ 605 8
+ 5 2797
= 44926 44927
all 44928
spec 34 450 4599
spec 44929 1 44930
spec 17089 127 44931
subst 44918 44919 44910 44925 44932
refl 44914
law 44934
subst 44917 44913 44910 44933 44935
spec 15760 3869 15764
subst 44909 44914 44911 44936 44937
subst 44909 44911 44902 44912 44938
+ 14914 128
+ 15139 3329
= 44941 15758
refl 44940
law 44943
subst 44942 128 3869 44075 44944
+ 1 3329
= 44904 44946
refl 44903
law 44948
subst 44947 561 14914 44741 44949
subst 44906 44940 44907 44945 44950
subst 44906 44907 44902 44939 44951
subst 44905 44903 44902 44952 44949
+ 31730 13
+ 142 598
+ 44955 15664
= 44956 1
+ 127 15656
+ 142 15743
= 44959 1
+ 127 14914
+ 1 44961
+ 142 15139
+ 5 44963
= 44964 8
+ 142 25
= 44966 44555
spec 17043 5 17044
spec 44967 450 44968
refl 44962
law 44970
subst 44965 44961 44901 44969 44971
spec 17823 14914 39682
subst 44960 44962 44902 44972 44973
+ 450 13
+ 127 44975
+ 598 15664
+ 142 44977
= 44978 143
= 44977 1
+ 1 561
+ 5 17910
= 44982 8
refl 44981
law 44984
subst 44983 561 14914 44741 44985
spec 17089 5 44931
subst 44980 44981 15656 44986 44987
refl 44976
law 44989
subst 44979 44975 15656 44988 44990
+ 44955 1
+ 142 1412
= 44992 44993
spec 17061 450 17062
spec 44994 13 44995
subst 44957 44976 44958 44991 44996
subst 44957 44958 44902 44974 44997
+ 31730 8
+ 44955 18
= 45000 44992
refl 44999
law 45002
subst 45001 8 13 15735 45003
+ 1 18
= 44896 45005
refl 44893
law 45007
subst 45006 1525 31730 44922 45008
subst 44900 44999 44954 45004 45009
subst 44900 44954 44902 44998 45010
subst 44900 44902 44903 44953 45011
subst 44899 128 17 44632 45012
subst 44897 561 142 44622 45013
mp 44894 44895 45014
intro 45015
mp 44892 4599 45016
intro 45017
gen 45018
mp 131 4599 45019
intro 45020
dne 45021
mp 44887 4599 45022
intro 45023
gen 45024
mp 146 4599 45025
intro 45026
dne 45027
intro 45028
intro 45029
gen 45030
gen 45031
gen 45032
gen 45033
mp 160 44882 45034
intro 45035
= 17821 17
spec 27422 8 4599
+ 450 18
= 45039 1
= 45039 13
= 1 11473
subst 45042 3329 127 4599 37068
subst 3244 127 3329 45043 8167
+ 1 18393
+ 11473 5
= 1 45046
= 45046 1
+ 18460 5
= 45049 1
+ 5 17096
spec 32 142 15782
+ 17 561
= 45053 25
spec 17050 1 17051
refl 17822
law 45056
subst 45054 143 17096 45055 45057
+ 18460 1
+ 17 1620
= 45059 45060
spec 15762 142 15763
spec 45061 1 45062
subst 45050 17822 45051 45058 45063
subst 45050 45051 45045 45052 45064
= 45046 13
refl 17872
law 45067
subst 45066 3329 18393 22654 45068
subst 45048 44576 45045 45065 45069
subst 45047 17872 45045 45070 45068
+ 142 13
+ 450 15664
= 45073 1
+ 5 11473
= 45075 8
refl 44946
law 45077
subst 45076 3329 18393 22654 45078
spec 17090 1 17091
spec 17042 5 45080
subst 45074 44946 45045 45079 45081
= 45039 1620
refl 17821
law 45084
subst 45083 8 13 15735 45085
subst 45040 45072 45045 45082 45086
subst 45040 45045 17872 45071 45087
subst 45041 3329 127 45044 45088
subst 45040 128 17 44632 45089
mp 45037 45038 45090
intro 45091
mp 27424 4599 45092
intro 45093
gen 45094
mp 131 4599 45095
intro 45096
dne 45097
mp 2101 4599 45098
intro 45099
gen 45100
mp 131 4599 45101
intro 45102
dne 45103
intro 45104
intro 45105
gen 45106
gen 45107
gen 45108
mp 141 45036 45109
intro 45110
= 14633 1
spec 121 0 4599
= 17788 1
subst 45114 5 1 4599 28121
mp 45112 45113 45115
intro 45116
intro 45117
gen 45118
gen 45119
mp 126 45111 45120
intro 45121
= 3941 208
spec 115 51 4599
= 1 6
subst 45125 208 317 34592 44378
subst 34572 317 208 45126 34569
mp 45123 45124 45127
intro 45128
gen 45129
mp 118 45122 45130
intro 45131
spec 110 1 4599
mp 3 45133 27149
intro 45134
gen 45135
mp 113 45132 45136
intro 45137
= 10765 1
spec 105 0 4599
mp 45139 45140 14636
intro 45141
gen 45142
mp 108 45138 45143
intro 45144
= 23217 0
spec 100 0 4599
mul0 1
law 45148
mp 45146 45147 45149
intro 45150
gen 45151
mp 103 45145 45152
intro 45153
spec 95 1 4599
mp 56 45155 18355
intro 45156
gen 45157
mp 98 45154 45158
intro 45159
spec 90 51 4599
mp 53 45161 39375
intro 45162
gen 45163
mp 93 45160 45164
intro 45165
* 69 208
* 17 236
= 45167 45168
imp 84 45169
all 45170
* 5 23217
= 23219 45172
ind 84
= 14683 70
= 1 27686
refl 23217
law 45177
subst 45176 23217 0 45149 45178
refl 27686
law 45180
subst 45175 0 23217 45179 45181
= 1 14683
mul0 5
law 45184
subst 45183 27686 0 45185 45181
subst 7826 27686 45172 45182 45186
mul0 59
law 45188
subst 23213 0 45172 45187 45189
mp 45173 45174 45190
* 434 6
= 45192 1
+ 82 69
+ 1825 434
= 45195 1
+ 83 69
+ 42247 434
= 45198 1
+ 59 5
* 17 45200
+ 69 17
* 127 45202
= 45203 339
= 1 43973
mulS 5 1
law 45206
refl 236
law 45208
subst 45205 236 45200 45207 45209
refl 45201
law 45211
subst 45204 45200 236 45210 45212
= 1 45203
* 127 2353
+ 42247 339
= 45215 45216
spec 17698 59 17699
spec 45217 5 45218
subst 45214 45201 45197 45219 45212
subst 45199 45201 45168 45213 45220
= 45195 41439
refl 45194
law 45223
subst 45222 82 83 4599 45224
subst 45196 45197 45168 45221 45225
mulS 69 1
law 45227
subst 45193 45194 45168 45226 45228
intro 45229
gen 45230
mp 45171 45191 45231
gen 45232
gen 45233
mp 87 45166 45234
intro 45235
* 2895 5
= 45237 1
* 1 18
* 5 2895
= 45240 1
+ 2136 64
+ 19444 19434
= 45243 1
+ 70 64
+ 163 19434
= 45246 4179
spec 66 1 4599
spec 65 5 45248
refl 45245
law 45250
subst 45247 64 59 45249 45251
= 45243 44051
spec 65 17 45248
refl 45242
law 45255
subst 45253 2136 70 45254 45256
subst 45244 45245 77 45252 45257
* 5 128
+ 19444 59
= 45259 45260
spec 73 17 39367
spec 45261 5 45262
subst 45241 45242 77 45258 45263
* 2895 1
* 1 2895
= 45265 45266
spec 66 18 4599
spec 45267 1 45268
subst 45238 45239 77 45264 45269
gen 45270
gen 45271
gen 45272
mp 81 45236 45273
intro 45274
* 17 44176
+ 69 235
= 45276 45277
imp 72 45278
all 45279
* 5 10765
+ 59 27686
= 45281 45282
ind 72
* 17 14633
= 45285 1
= 69 1
+ 59 0
+ 69 0
= 45289 2353
refl 45288
law 45291
subst 45290 0 27686 45186 45292
= 1 45289
add0 59
law 45295
subst 45294 45288 59 45296 45292
subst 45287 45288 45282 45293 45297
= 45285 70
refl 45281
law 45300
subst 45299 10765 1 14636 45301
subst 45286 59 45282 45298 45302
mp 45283 45284 45303
* 127 44191
= 45305 1
* 17 9
* 127 44189
= 45308 1
+ 68 17
* 127 18
+ 45311 127
= 45312 1
+ 71 17
+ 434 163
+ 45315 127
= 45316 1
+ 70 17
+ 69 45318
+ 163 127
+ 434 45320
= 45321 2546
mulS 17 1
law 45323
subst 43894 235 45318 45324 43896
refl 45319
law 45326
subst 45322 45318 235 45325 45327
+ 45315 1
+ 434 4179
= 45329 45330
+ 21078 1
+ 2577 8
= 45332 45333
all 45334
spec 23 69 4599
spec 45335 70 45336
spec 45331 17 45337
subst 45317 45319 45277 45328 45338
= 45312 3869
refl 45310
law 45341
subst 45340 68 71 4599 45342
subst 45313 45314 45277 45339 45343
mulS 17 8
law 45345
subst 45309 45310 45277 45344 45346
= 45305 339
refl 45276
law 45349
subst 45348 44176 9 44194 45350
subst 45306 45307 45277 45347 45351
intro 45352
gen 45353
mp 45280 45304 45354
gen 45355
gen 45356
mp 75 45275 45357
intro 45358
= 236 43098
imp 65 45360
all 45361
= 23217 48
ind 65
= 27686 1
subst 13190 48 0 13188 13192
subst 45365 0 48 45366 45149
mp 45363 45364 45367
= 43973 1
= 45202 1
+ 64 5
= 1 36678
spec 62 1 4599
spec 61 5 45373
refl 43098
law 45375
subst 45372 43098 45371 45374 45376
= 45202 42
refl 45200
law 45379
subst 45378 59 64 4599 45380
subst 45370 45371 43098 45377 45381
subst 45369 45200 43098 45382 45207
intro 45383
gen 45384
mp 45362 45368 45385
gen 45386
mp 67 45359 45387
intro 45388
* 6 208
+ 236 208
= 45390 45391
imp 61 45392
all 45393
+ 23217 0
= 43216 45395
ind 61
= 43220 1
+ 27686 0
= 1 45399
add0 23217
law 45401
refl 45395
law 45403
subst 45400 45395 23217 45402 45404
subst 7826 23217 45395 45405 45179
subst 45398 0 45395 45406 43224
mp 45396 45397 45407
* 183 6
= 45409 1
+ 282 183
= 45411 1
+ 60 6
+ 69 5
+ 45414 183
= 45415 1
+ 60 5
s 45417
+ 45414 17
s 45419
= 45420 1
+ 45200 1
s 45422
+ 45202 5
s 45424
= 45425 1
+ 45200 208
+ 45202 6
= 45428 44402
refl 45427
law 45430
subst 45429 45200 236 45210 45431
= 1 45428
addS 45200 1
law 45434
subst 45433 45427 45423 45435 45431
subst 45426 45427 45391 45432 45436
= 45420 208
+ 45414 1
+ 2353 5
= 45439 45440
+ 531 1
+ 2546 5
= 45442 45443
all 45444
spec 29 59 4599
spec 45445 1 45446
spec 45441 5 45447
refl 45418
law 45449
subst 45438 45417 45422 45448 45450
subst 45421 45423 45391 45437 45451
addS 60 5
law 45453
subst 45416 45418 45391 45452 45454
= 45411 14572
subst 45456 58 60 4599 43344
subst 45412 45413 45391 45455 45457
mulS 6 1
law 45459
subst 45410 43342 45391 45458 45460
intro 45461
gen 45462
mp 45394 45408 45463
gen 45464
mp 63 45389 45465
intro 45466
* 51 208
= 45468 208
imp 56 45469
all 45470
* 51 0
= 45472 0
ind 56
mul0 51
law 45475
mp 45473 45474 45476
* 51 6
= 45478 1
+ 55 51
+ 248 51
= 45481 1
+ 55 0
s 45483
+ 248 0
s 45485
= 45486 1
subst 34585 55 1 4599 34587
= 45486 208
add0 55
law 45490
refl 45484
law 45492
subst 45489 45483 55 45491 45493
subst 45487 34558 208 45488 45494
addS 55 0
law 45496
subst 45482 45484 208 45495 45497
mulS 51 1
law 45499
subst 45479 45480 208 45498 45500
intro 45501
gen 45502
mp 45471 45477 45503
mp 57 45467 45504
intro 45505
= 39315 1
+ 23217 1
+ 27686 5
= 45509 1
= 45509 13
refl 45508
law 45512
subst 45511 23217 0 45149 45513
subst 45510 2 1 27149 45514
mulS 1 0
law 45516
subst 45507 45508 1 45515 45517
gen 45518
mp 54 45506 45519
intro 45520
* 0 208
= 45522 0
imp 49 45523
all 45524
* 0 0
= 45526 0
ind 49
mul0 0
law 45529
mp 45527 45528 45530
* 0 6
= 45532 1
+ 48 0
+ 13189 0
= 45535 1
add0 48
law 45537
subst 45536 48 0 4599 45538
mulS 0 1
law 45540
subst 45533 45534 0 45539 45541
intro 45542
gen 45543
mp 45525 45531 45544
mp 50 45521 45545
intro 45546
= 128 25
imp 45548 20128
= 143 8
imp 45550 21343
all 45551
spec 40 17 4599
spec 45552 5 45553
spec 45549 1 45554
= 150 1
= 13241 1
spec 14 5 34568
subst 45557 13 8 45558 4599
subst 45556 42 8 45559 28591
mp 36 45555 45560
intro 45561
gen 45562
gen 45563
gen 45564
mp 47 45547 45565
intro 45566
+ 17 208
= 45568 44176
imp 45569 37
imp 38 45570
all 45571
= 14633 10765
imp 45573 119
ind 38
subst 45114 10765 1 14636 4599
subst 2592 14633 1 45576 44417
intro 45577
mp 45574 45575 45578
= 44450 9
inj 25 8
law 45581
+ 127 6
= 45583 1
subst 45584 44176 9 44194 4599
= 1 45583
addS 17 1
law 45587
refl 45568
law 45589
subst 45586 45568 44450 45588 45590
subst 44452 45568 9 45585 45591
mp 45580 45582 45592
mp 36 4599 45593
intro 45594
intro 45595
gen 45596
mp 45572 45579 45597
gen 45598
gen 45599
mp 41 45567 45600
intro 45601
+ 127 18
= 45603 1
+ 2895 5
= 45605 1
+ 29092 1
= 45607 22454
spec 15762 17 15763
spec 45608 1 45609
= 45605 13
spec 17783 5 17784
refl 19
law 45613
subst 45611 18 15664 45612 45614
subst 45606 15694 31 45610 45615
= 1 45605
+ 2895 1
= 45618 22453
spec 17874 5 17875
spec 45619 1 45620
subst 45617 19 20 45621 45614
subst 45604 19 31 45616 45622
gen 45623
gen 45624
gen 45625
mp 35 45602 45626
intro 45627
+ 17 13
+ 150 17
= 1 45630
spec 17874 1 17875
spec 15761 5 45632
refl 26
law 45634
subst 45631 26 45629 45633 45635
= 45603 128
refl 20
law 45638
subst 45637 8 13 15735 45639
subst 45604 45629 26 45636 45640
subst 45606 20 26 45641 45621
gen 45642
gen 45643
gen 45644
mp 30 45628 45645
intro 45646
+ 18 208
+ 17 44176
= 45648 45649
imp 21 45650
all 45651
+ 8 0
+ 5 10765
= 45653 45654
ind 21
+ 18 0
= 45657 1
= 18 25
subst 45659 1 10765 14639 23939
add0 8
law 45661
subst 45658 8 45654 45660 45662
mp 45655 45656 45663
+ 2895 6
= 45665 1
s 19
s 45605
= 45668 1
s 20
s 45603
= 45671 1
+ 17 9
+ 127 44189
= 45674 128
refl 45673
law 45676
subst 45675 9 44176 44197 45677
= 1 45674
addS 17 8
law 45680
subst 45679 45673 45670 45681 45677
subst 45672 45673 45649 45678 45682
= 45668 208
refl 45667
law 45685
subst 45684 19 20 4599 45686
subst 45669 45670 45649 45683 45687
addS 18 1
law 45689
subst 45666 45667 45649 45688 45690
intro 45691
gen 45692
mp 45652 45664 45693
gen 45694
gen 45695
mp 24 45647 45696
intro 45697
= 44176 41620
imp 14 45699
all 45700
= 10765 2
ind 14
= 1 29036
refl 2
law 45705
subst 45704 2 1 27149 45706
subst 45112 1 2 45707 14636
mp 45702 45703 45708
s 13
= 1 41623
spec 11 1 4599
spec 10 5 45712
subst 45711 41620 45710 45713 41667
= 44189 208
refl 9
law 45716
subst 45715 8 13 4599 45717
subst 44190 45710 41620 45714 45718
subst 44413 9 41620 45719 44194
intro 45720
gen 45721
mp 45701 45709 45722
gen 45723
mp 16 45698 45724
intro 45725
+ 6 208
s 44176
= 45727 45728
imp 10 45729
all 45730
+ 208 0
= 45732 34573
ind 10
+ 6 0
= 45735 1
subst 44359 1 10765 14639 44378
add0 208
law 45738
subst 45736 208 34573 45737 45739
mp 45733 45734 45740
+ 183 6
= 45742 1
s 7
s 41626
= 45745 1
s 9
s 44189
= 45748 208
refl 45747
law 45750
subst 45749 9 44176 44197 45751
= 45745 208
refl 45744
law 45754
subst 45753 7 9 4599 45755
subst 45746 45747 45728 45752 45756
addS 6 1
law 45758
subst 45743 45744 45728 45757 45759
intro 45760
gen 45761
mp 45731 45741 45762
gen 45763
mp 12 45726 45764
intro 45765
+ 0 208
= 45767 208
imp 3 45768
all 45769
+ 0 0
= 45771 0
ind 3
mp 45772 45773 23935
+ 0 6
= 45775 1
s 2
s 29036
= 45778 208
refl 45777
law 45780
subst 45779 2 1 4599 45781
addS 0 1
law 45783
subst 45776 45777 208 45782 45784
intro 45785
gen 45786
mp 45770 45774 45787
mp 4 45766 45788"
run_cmd KummerDigitMeta.Checked.install ``target ``certificate `KummerDigitReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ KummerDigitKernel.Derives .pa [] target :=
  (KummerDigitKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : KummerDigitKernel.Env) : KummerDigitKernel.Holds ρ target :=
  KummerDigitKernel.accept_sound verified ρ
theorem paConsistent : ¬ KummerDigitKernel.Derives .pa [] .bot := KummerDigitKernel.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n0)))) → False)) → False) → ((n0 = (Nat.succ n1)) → ((((((∀ n9 : Nat, ((((Nat.succ (n2 + n3)) + n9) = n3) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = (n2 + n3)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = (n2 + n3)) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (n2 + n3)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (n2 + n3)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (n2 + n3)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n0)))) → False)) → False) → ((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n0 + n10) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → (((((n7 = 0) → (n8 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n7) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → (((n7 = 0) → False) → (((∀ n10 : Nat, (((n0 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n0)))) → False)) → False) → False) → (n8 = 0)) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + n2)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ n9) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n9) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n4) + n14) = (Nat.succ ((Nat.succ n9) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n4)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n0) → False)) → False) → ((((n0 * n17) + n18) = n15) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n19 : Nat, ((n10 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (n16 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n19 : Nat, ((n12 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n16 + n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n3) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + n3)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ n9) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n9) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n9) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n5)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n0) → False)) → False) → ((((n0 * n17) + n18) = n15) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n19 : Nat, ((n10 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (n16 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n19 : Nat, ((n12 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n16 + n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (n2 + n3)) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (n2 + n3))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ n9) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n9) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n6) + n14) = (Nat.succ ((Nat.succ n9) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n6)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n0) → False)) → False) → ((((n0 * n17) + n18) = n15) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n19 : Nat, ((n10 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (n16 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n19 : Nat, ((n12 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n16 + n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n1 * n8) + n6) = (n4 + n5)))))))))))))))))) :=
  KummerDigitKernel.export_negative verified KummerDigitKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n0)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n0))))) → ((n0 = (Nat.succ n1)) → ((((∃ n9 : Nat, (((Nat.succ (n2 + n3)) + n9) = n3)) → (n7 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = (n2 + n3))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = (n2 + n3)) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (n2 + n3))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (n2 + n3)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (n2 + n3)) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))) → (((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n0)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n0))))) → (∃ n9 : Nat, (((∃ n10 : Nat, ((n0 + n10) = (Nat.succ 0))) → (n8 = 0)) ∧ (((n7 = 0) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)))))))) ∧ ((n10 * n9) = n7))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) → (((n7 = 0) → False) → ((∃ n10 : Nat, ((n0 * n10) = n9)) → False)))))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n0)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n0))))) → False) → (n8 = 0))) → ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n2) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + n2)))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ n9) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n9) * n11))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n4) + n14) = (Nat.succ ((Nat.succ n9) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n4)))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n18) + n19) = n0)) ∧ (((n0 * n17) + n18) = n15)) ∧ (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n19 : Nat, (n10 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + n17)))) ∧ ((∃ n19 : Nat, (((Nat.succ (n16 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n19 : Nat, (n12 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n16 + n18)))))))))))))))))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n3) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + n3)))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ n9) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n9) * n11))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n9) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n5)))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n18) + n19) = n0)) ∧ (((n0 * n17) + n18) = n15)) ∧ (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n19 : Nat, (n10 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + n17)))) ∧ ((∃ n19 : Nat, (((Nat.succ (n16 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n19 : Nat, (n12 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n16 + n18)))))))))))))))))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (n2 + n3)) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + (n2 + n3))))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ n9) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n9) * n11))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n6) + n14) = (Nat.succ ((Nat.succ n9) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n6)))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n14) * n11))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n18) + n19) = n0)) ∧ (((n0 * n17) + n18) = n15)) ∧ (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n19 : Nat, (n10 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + n17)))) ∧ ((∃ n19 : Nat, (((Nat.succ (n16 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n19 : Nat, (n12 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n16 + n18)))))))))))))))))))))))) → (((n1 * n8) + n6) = (n4 + n5)))))))))))))))))) :=
  KummerDigitKernel.export_correct verified KummerDigitKernel.emptyEnv em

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
end KummerDigitReplay
