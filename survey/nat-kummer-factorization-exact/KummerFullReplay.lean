-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact KummerFullReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace KummerFullKernel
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

end KummerFullKernel



namespace KummerFullKernel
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

end KummerFullKernel



namespace KummerFullKernel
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

end KummerFullKernel



namespace KummerFullKernel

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

end KummerFullKernel



namespace KummerFullKernel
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

end KummerFullKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace KummerFullKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``KummerFullKernel.Term.var
  | "z" => some ``KummerFullKernel.Term.zero
  | "s" => some ``KummerFullKernel.Term.succ
  | "+" => some ``KummerFullKernel.Term.add
  | "*" => some ``KummerFullKernel.Term.mul
  | "bot" => some ``KummerFullKernel.Form.bot
  | "=" => some ``KummerFullKernel.Form.eq
  | "in" => some ``KummerFullKernel.Form.mem
  | "imp" => some ``KummerFullKernel.Form.imp
  | "all" => some ``KummerFullKernel.Form.allN
  | "allS" => some ``KummerFullKernel.Form.allS
  | "refl" => some ``KummerFullKernel.Law.refl
  | "inj" => some ``KummerFullKernel.Law.injective
  | "nz" => some ``KummerFullKernel.Law.nonzero
  | "add0" => some ``KummerFullKernel.Law.addZero
  | "addS" => some ``KummerFullKernel.Law.addSucc
  | "mul0" => some ``KummerFullKernel.Law.mulZero
  | "mulS" => some ``KummerFullKernel.Law.mulSucc
  | "?" => some ``KummerFullKernel.Proof.hole
  | "hyp" => some ``KummerFullKernel.Proof.hyp
  | "law" => some ``KummerFullKernel.Proof.law
  | "intro" => some ``KummerFullKernel.Proof.intro
  | "mp" => some ``KummerFullKernel.Proof.app
  | "dne" => some ``KummerFullKernel.Proof.dne
  | "gen" => some ``KummerFullKernel.Proof.genN
  | "genS" => some ``KummerFullKernel.Proof.genS
  | "spec" => some ``KummerFullKernel.Proof.specN
  | "specS" => some ``KummerFullKernel.Proof.specS
  | "subst" => some ``KummerFullKernel.Proof.subst
  | "ind" => some ``KummerFullKernel.Proof.ind
  | "comp" => some ``KummerFullKernel.Proof.comp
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

end KummerFullKernel.Export



namespace KummerFullMeta.Direct
open KummerFullKernel Lean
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
  | term (t : KummerFullKernel.Term)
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

def termM : KummerFullKernel.Term → M Expr
  | .var n => do aM ``KummerFullKernel.Term.var #[← natM n]
  | .zero => cM ``KummerFullKernel.Term.zero
  | .succ x => do aM ``KummerFullKernel.Term.succ #[← termM x]
  | .add x y => do aM ``KummerFullKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``KummerFullKernel.Term.mul #[← termM x,← termM y]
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

end KummerFullMeta.Direct

open KummerFullKernel Lean
namespace KummerFullMeta.Checked
open KummerFullMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (KummerFullKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : KummerFullKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : KummerFullKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end KummerFullMeta.Checked

namespace KummerFullMeta.Checked
open KummerFullKernel Lean Direct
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
end KummerFullMeta.Checked



namespace KummerFullReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : KummerFullKernel.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n15
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n16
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
v n14
v n13
+ 27 28
s 29
+ 30 3
= 31 28
imp 32 7
all 33
imp 34 7
v n9
= 36 0
imp 35 37
+ 28 3
= 39 29
imp 40 7
all 41
imp 42 7
v n3
+ 13 44
v n17
+ 46 13
= 45 47
* 1 11
s 49
= 4 50
imp 51 7
all 52
imp 53 7
v n2
* 3 50
+ 56 1
= 55 57
imp 58 7
all 59
imp 60 7
imp 61 7
imp 54 62
imp 63 7
s 55
+ 65 3
v n22
v n21
+ 67 68
= 66 69
imp 70 7
all 71
imp 72 7
s 11
+ 74 3
* 65 44
s 76
= 75 77
imp 78 7
all 79
imp 80 7
v n4
* 3 77
+ 83 11
= 82 84
imp 85 7
all 86
imp 87 7
imp 88 7
imp 81 89
imp 90 7
* 65 11
s 92
+ 93 3
s 65
* 95 44
s 96
= 94 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 92
= 82 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 91 110
imp 73 111
all 112
all 113
v n5
s 115
+ 116 3
v n20
v n19
+ 118 119
s 120
* 121 11
s 122
= 117 123
imp 124 7
all 125
imp 126 7
* 3 123
+ 128 115
= 55 129
imp 130 7
all 131
imp 132 7
imp 133 7
imp 127 134
imp 135 7
imp 136 7
imp 114 137
imp 138 7
imp 139 7
imp 64 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 145 7
all 146
imp 147 7
= 66 68
imp 149 7
all 150
imp 151 7
imp 152 111
all 153
all 154
s 82
+ 156 3
s 119
* 158 11
s 159
= 157 160
imp 161 7
all 162
imp 163 7
* 3 160
+ 165 82
= 55 166
imp 167 7
all 168
imp 169 7
imp 170 7
imp 164 171
imp 172 7
imp 173 7
imp 155 174
imp 175 7
imp 176 7
imp 64 177
imp 178 7
imp 179 7
all 180
imp 181 7
imp 182 7
all 183
imp 184 7
v n8
= 66 186
imp 187 7
all 188
imp 189 7
imp 190 111
all 191
all 192
s 44
+ 194 3
v n6
s 196
* 197 11
s 198
= 195 199
imp 200 7
all 201
imp 202 7
* 3 199
+ 204 44
= 55 205
imp 206 7
all 207
imp 208 7
imp 209 7
imp 203 210
imp 211 7
imp 212 7
imp 193 213
imp 214 7
imp 215 7
imp 64 216
imp 217 7
imp 218 7
all 219
imp 220 7
imp 221 7
all 222
imp 223 7
* 12 28
= 225 55
imp 226 7
imp 224 227
imp 228 7
imp 229 7
imp 185 230
imp 231 7
imp 232 7
imp 148 233
imp 234 7
imp 235 7
imp 48 236
imp 237 7
imp 238 7
all 239
imp 240 7
imp 241 7
all 242
imp 243 7
imp 244 7
all 245
imp 246 7
imp 247 7
all 248
imp 249 7
imp 43 250
imp 251 7
imp 38 252
imp 253 7
+ 13 3
= 255 1
imp 256 7
all 257
imp 258 7
imp 259 37
v n10
= 261 0
imp 262 37
= 66 5
imp 264 7
all 265
imp 266 7
* 11 68
s 268
+ 269 3
= 270 97
imp 271 7
all 272
imp 273 7
+ 102 268
= 82 275
imp 276 7
all 277
imp 278 7
imp 279 7
imp 274 280
imp 281 7
imp 91 282
imp 267 283
all 284
all 285
s 28
* 287 11
s 288
= 195 289
imp 290 7
all 291
imp 292 7
* 3 289
+ 294 44
= 55 295
imp 296 7
all 297
imp 298 7
imp 299 7
imp 293 300
imp 301 7
imp 302 7
imp 286 303
imp 304 7
imp 305 7
imp 64 306
imp 307 7
imp 308 7
all 309
imp 310 7
imp 311 7
all 312
imp 313 7
* 3 11
v n11
= 315 316
imp 317 7
imp 314 318
imp 319 7
imp 320 7
all 321
imp 322 7
= 4 13
imp 324 7
all 325
imp 326 7
imp 262 7
* 13 3
= 329 11
imp 330 7
all 331
imp 332 7
imp 333 7
imp 328 334
imp 327 335
imp 336 7
imp 323 337
imp 338 7
imp 339 7
imp 263 340
imp 341 7
imp 342 7
imp 260 343
imp 344 7
imp 345 7
all 346
imp 347 7
imp 26 348
imp 26 7
= 186 0
imp 350 351
imp 352 7
imp 349 353
imp 354 7
s 27
+ 356 3
v n7
* 1 358
s 359
= 357 360
imp 361 7
all 362
imp 363 7
* 3 360
+ 365 27
= 186 366
imp 367 7
all 368
imp 369 7
imp 370 7
imp 364 371
imp 372 7
+ 287 3
* 1 115
s 375
= 374 376
imp 377 7
all 378
imp 379 7
* 3 376
+ 381 28
= 196 382
imp 383 7
all 384
imp 385 7
imp 386 7
imp 380 387
imp 388 7
* 1 44
s 390
= 31 391
imp 392 7
all 393
imp 394 7
* 3 391
+ 396 29
= 82 397
imp 398 7
all 399
imp 400 7
imp 401 7
imp 395 402
imp 403 7
+ 1 3
= 405 50
imp 406 7
all 407
imp 408 7
+ 56 0
= 55 410
imp 411 7
all 412
imp 413 7
imp 414 7
imp 409 415
imp 416 7
v n12
s 418
* 419 358
s 420
= 405 421
imp 422 7
all 423
imp 424 7
* 3 421
+ 426 0
= 186 427
imp 428 7
all 429
imp 430 7
imp 431 7
imp 425 432
imp 433 7
* 419 115
s 435
= 405 436
imp 437 7
all 438
imp 439 7
* 3 436
+ 441 0
= 196 442
imp 443 7
all 444
imp 445 7
imp 446 7
imp 440 447
imp 448 7
* 419 44
s 450
= 405 451
imp 452 7
all 453
imp 454 7
* 3 451
+ 456 0
= 82 457
imp 458 7
all 459
imp 460 7
imp 461 7
imp 455 462
imp 463 7
s 316
+ 465 3
* 419 11
s 467
= 466 468
imp 469 7
all 470
imp 471 7
* 3 468
+ 473 316
= 55 474
imp 475 7
all 476
imp 477 7
imp 478 7
imp 472 479
imp 480 7
= 117 46
imp 482 7
all 483
imp 484 7
* 116 418
s 486
= 157 487
imp 488 7
all 489
imp 490 7
* 3 487
+ 492 82
= 28 493
imp 494 7
all 495
imp 496 7
imp 497 7
imp 491 498
imp 499 7
* 116 261
s 501
= 195 502
imp 503 7
all 504
imp 505 7
* 3 502
+ 507 44
= 316 508
imp 509 7
all 510
imp 511 7
imp 512 7
imp 506 513
imp 514 7
* 116 186
s 516
= 66 517
imp 518 7
all 519
imp 520 7
* 3 517
+ 522 55
= 36 523
imp 524 7
all 525
imp 526 7
imp 527 7
imp 521 528
imp 529 7
* 116 196
s 531
= 75 532
imp 533 7
all 534
imp 535 7
* 3 532
+ 537 11
= 358 538
imp 539 7
all 540
imp 541 7
imp 542 7
imp 536 543
imp 544 7
v n27
= 546 0
= 358 0
imp 547 548
v n28
= 405 550
imp 551 7
all 552
imp 553 7
v n29
= 75 555
imp 556 7
all 557
imp 558 7
* 550 186
+ 560 3
= 561 418
imp 562 7
imp 559 563
imp 564 7
imp 565 7
all 566
imp 567 7
imp 554 568
imp 569 7
imp 549 570
imp 571 7
= 196 0
imp 547 573
* 550 358
+ 575 3
= 576 316
imp 577 7
imp 559 578
imp 579 7
imp 580 7
all 581
imp 582 7
imp 554 583
imp 584 7
imp 574 585
imp 586 7
= 115 0
imp 547 588
* 550 196
+ 590 3
= 591 261
imp 592 7
imp 559 593
imp 594 7
imp 595 7
all 596
imp 597 7
imp 554 598
imp 599 7
imp 589 600
imp 601 7
s 46
= 66 603
imp 604 7
all 605
imp 606 7
v n32
* 11 608
s 609
+ 610 3
= 611 97
imp 612 7
all 613
imp 614 7
+ 102 609
= 82 616
imp 617 7
all 618
imp 619 7
imp 620 7
imp 615 621
imp 622 7
imp 91 623
imp 607 624
all 625
all 626
+ 197 3
s 5
s 629
* 630 11
s 631
= 628 632
imp 633 7
all 634
imp 635 7
* 3 632
+ 637 196
= 55 638
imp 639 7
all 640
imp 641 7
imp 642 7
imp 636 643
imp 644 7
imp 645 7
imp 627 646
imp 647 7
imp 648 7
imp 64 649
imp 650 7
imp 651 7
all 652
imp 653 7
imp 654 7
all 655
imp 656 7
= 195 82
imp 658 7
all 659
imp 660 7
* 44 358
+ 662 55
v n26
= 663 664
imp 665 7
imp 661 666
imp 667 7
= 66 82
imp 669 7
all 670
imp 671 7
* 44 196
+ 673 11
v n25
= 674 675
imp 676 7
imp 672 677
imp 678 7
= 75 82
imp 680 7
all 681
imp 682 7
* 44 115
+ 684 3
+ 664 675
= 685 686
imp 687 7
imp 683 688
imp 689 7
+ 44 55
s 691
+ 692 3
= 693 82
imp 694 7
all 695
imp 696 7
= 82 0
imp 697 698
+ 82 3
= 700 691
imp 701 7
all 702
imp 703 7
= 82 1
imp 704 705
s 186
+ 707 3
s 287
* 709 118
s 710
= 708 711
imp 712 7
all 713
imp 714 7
* 3 711
+ 716 186
= 68 717
imp 718 7
all 719
imp 720 7
imp 721 7
imp 715 722
imp 723 7
s 358
+ 725 3
v n18
* 709 727
s 728
= 726 729
imp 730 7
all 731
imp 732 7
* 3 729
+ 734 358
= 119 735
imp 736 7
all 737
imp 738 7
imp 739 7
imp 733 740
imp 741 7
* 709 13
s 743
= 628 744
imp 745 7
all 746
imp 747 7
* 3 744
+ 749 196
= 46 750
imp 751 7
all 752
imp 753 7
imp 754 7
imp 748 755
imp 756 7
+ 36 115
s 758
+ 759 3
* 709 27
s 761
= 760 762
imp 763 7
all 764
imp 765 7
* 3 762
+ 767 758
= 5 768
imp 769 7
all 770
imp 771 7
imp 772 7
imp 766 773
imp 774 7
imp 775 7
imp 757 776
imp 777 7
imp 778 7
imp 742 779
imp 780 7
imp 781 7
imp 724 782
imp 783 7
imp 784 7
imp 706 785
imp 786 7
imp 787 7
imp 699 788
imp 789 7
imp 790 7
imp 690 791
imp 792 7
imp 793 7
imp 679 794
imp 795 7
imp 796 7
imp 668 797
imp 798 7
imp 799 7
imp 657 800
imp 801 7
imp 802 7
imp 602 803
imp 804 7
imp 805 7
imp 587 806
imp 807 7
imp 808 7
imp 572 809
imp 810 7
imp 811 7
all 812
imp 813 7
imp 814 7
all 815
imp 816 7
imp 817 7
all 818
imp 819 7
imp 820 7
all 821
imp 822 7
imp 823 7
all 824
imp 825 7
imp 826 7
all 827
imp 828 7
imp 829 7
all 830
imp 831 7
imp 832 7
all 833
imp 834 7
imp 545 835
imp 530 836
imp 515 837
imp 500 838
imp 485 839
all 840
all 841
all 842
all 843
all 844
= 186 261
imp 845 846
imp 481 847
imp 464 848
imp 449 849
imp 434 850
imp 417 851
imp 404 852
imp 389 853
imp 373 854
imp 355 855
imp 254 856
imp 26 857
all 858
all 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
all 872"
noncomputable def certificate : KummerFullKernel.Proof :=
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
+ 776 1429
+ 3317 1466
+ 3318 5
+ 1527 1418
+ 3320 809
= 3319 3321
+ 605 142
= 1418 3323
+ 598 127
= 809 3325
+ 450 17
= 776 3327
+ 142 127
+ 3329 1
= 17 3330
+ 450 1429
+ 3332 1466
+ 3333 8
+ 1527 605
+ 3335 598
= 3334 3336
imp 3331 3337
imp 3328 3338
imp 3326 3339
imp 3324 3340
imp 3322 3341
all 3342
all 3343
all 3344
all 3345
all 3346
all 3347
all 3348
all 3349
all 3350
all 3351
all 3352
all 3353
all 3354
all 3355
= 751 1572
imp 3357 89
all 3358
imp 3359 89
+ 1577 127
= 17 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3360 3366
imp 3367 89
imp 3368 89
imp 1569 3369
imp 3370 89
imp 3371 89
imp 262 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
= 1 450
imp 1117 3381
imp 2685 3382
all 3383
imp 3384 89
imp 2030 3385
imp 3386 89
imp 2218 1410
imp 1021 1410
imp 1566 2236
all 3390
all 3391
imp 3392 3369
imp 3393 89
imp 3394 89
imp 262 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 1262
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 1268 2307
imp 2261 3409
imp 3410 89
imp 3408 3411
imp 3412 89
imp 3413 89
imp 3389 3414
imp 3415 89
imp 3416 89
imp 3388 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3387 3422
imp 3387 89
imp 3424 1130
imp 3425 89
imp 3423 3426
imp 3427 89
imp 3428 89
imp 3380 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
s 1418
= 184 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 301
all 3440
all 3441
s 1570
* 3443 5
s 3444
= 751 3445
imp 3446 89
all 3447
imp 3448 89
* 1 3445
+ 3450 127
= 17 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3449 3456
imp 3457 89
imp 3458 89
imp 3442 3459
imp 3460 89
imp 3461 89
imp 262 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 2250 1262
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 3411
imp 3476 89
imp 3477 89
imp 3252 3478
imp 3479 89
imp 3480 89
imp 2219 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3387 3486
imp 3424 1023
imp 3488 89
imp 3487 3489
imp 3490 89
imp 3491 89
imp 3470 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
= 649 0
imp 3498 1021
= 64 859
imp 3500 89
imp 2060 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3498 89
imp 3507 2068
imp 2030 3508
imp 3509 89
imp 3506 3510
imp 3511 89
imp 3512 89
imp 3499 3513
imp 3514 89
imp 3515 89
imp 3161 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3250 3521
imp 3273 206
imp 3523 89
imp 3522 3524
imp 3525 89
= 5 25
imp 3526 3527
imp 3497 3528
imp 3434 3529
all 3530
all 3531
all 3532
all 3533
all 3534
imp 1845 89
imp 1106 206
all 3537
imp 3536 3538
all 3539
all 3540
imp 369 89
imp 1198 206
all 3543
imp 3542 3544
all 3545
all 3546
imp 207 123
imp 1845 3548
all 3549
all 3550
= 2578 0
imp 3552 1021
+ 2898 127
= 64 3554
imp 3555 89
imp 2060 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3552 89
imp 3562 2068
imp 2030 3563
imp 3564 89
imp 3561 3565
imp 3566 89
imp 3567 89
imp 3553 3568
imp 3569 89
imp 3570 89
imp 3161 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3250 3576
imp 3577 3524
imp 3578 89
imp 3579 206
all 3580
imp 509 3581
imp 330 3582
all 3583
all 3584
all 3585
* 1418 809
+ 3587 776
= 184 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 301
all 3593
all 3594
* 776 605
+ 3596 598
s 3597
* 3598 5
s 3599
= 751 3600
imp 3601 89
all 3602
imp 3603 89
* 1 3600
+ 3605 127
= 17 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3604 3611
imp 3612 89
imp 3613 89
imp 3595 3614
imp 3615 89
imp 3616 89
imp 262 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 2833 1262
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 1268 2883
imp 2783 3631
imp 3632 89
imp 3630 3633
imp 3634 89
imp 3635 89
imp 3252 3636
imp 3637 89
imp 3638 89
imp 2802 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3073 3644
imp 3645 3077
imp 3646 89
imp 3647 89
imp 3625 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
= 184 3587
imp 3654 89
all 3655
imp 3656 89
imp 3657 301
all 3658
all 3659
s 3596
* 3661 5
s 3662
= 751 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 127
= 17 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
imp 3676 89
imp 3660 3677
imp 3678 89
imp 3679 89
imp 262 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 2873 1262
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 3633
imp 3694 89
imp 3695 89
imp 1246 3696
imp 3697 89
imp 3698 89
imp 2858 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3073 3704
imp 3705 3082
imp 3706 89
imp 3707 89
imp 3688 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 119
imp 3653 3714
all 3715
all 3716
imp 509 3717
all 3718
all 3719
all 3720
imp 982 330
all 3722
all 3723
imp 330 3724
all 3725
imp 769 2046
all 3727
all 3728
imp 3729 847
imp 3730 89
imp 3731 89
imp 262 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
= 150 0
imp 2218 3741
* 1 142
= 3743 0
imp 3744 3741
+ 809 605
= 184 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 2236
all 3751
all 3752
+ 605 450
s 3754
* 3755 5
s 3756
= 751 3757
imp 3758 89
all 3759
imp 3760 89
* 1 3757
+ 3762 127
= 17 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3761 3768
imp 3769 89
imp 3770 89
imp 3753 3771
imp 3772 89
imp 3773 89
imp 262 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
= 1895 905
imp 3783 89
imp 3782 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3744 89
imp 3790 2268
imp 2261 3791
imp 3792 89
imp 3789 3793
imp 3794 89
imp 3795 89
imp 3745 3796
imp 3797 89
imp 3798 89
imp 3742 3799
imp 3800 89
imp 3740 3801
imp 2279 3802
imp 2262 3803
imp 2261 3804
all 3805
all 3806
all 3807
all 3808
all 3809
all 3810
= 1428 1212
imp 3812 89
all 3813
imp 3814 89
+ 1217 450
= 17 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3815 3821
imp 3822 89
imp 3823 89
imp 2124 3824
imp 3825 89
imp 3826 89
imp 262 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
= 986 0
imp 3836 1023
* 142 598
= 64 3838
imp 3839 89
imp 2873 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3836 89
imp 3846 2883
imp 2783 3847
imp 3848 89
imp 3845 3849
imp 3850 89
imp 3851 89
imp 3837 3852
imp 3853 89
imp 3854 89
imp 2858 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 2795 1021
imp 3033 2999
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 3007
imp 3867 89
imp 3868 89
imp 3861 3869
imp 3870 89
imp 3871 89
imp 3019 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
+ 1 127
= 5 3878
imp 3877 3879
imp 3860 3880
imp 3835 3881
all 3882
all 3883
all 3884
imp 1268 3885
imp 1172 3886
all 3887
all 3888
all 3889
= 184 51
imp 3891 89
all 3892
imp 3893 89
imp 3894 920
all 3895
all 3896
* 246 5
s 3898
= 751 3899
imp 3900 89
all 3901
imp 3902 89
* 1 3899
+ 3904 127
= 17 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3903 3910
imp 3911 89
imp 3912 89
imp 3897 3913
imp 3914 89
imp 3915 89
imp 262 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
all 3924
= 2577 0
imp 3926 1023
= 64 2898
imp 3928 89
imp 2135 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3926 89
imp 3935 2068
imp 2030 3936
imp 3937 89
imp 3934 3938
imp 3939 89
imp 3940 89
imp 3927 3941
imp 3942 89
imp 3943 89
imp 2120 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
+ 1 51
= 5 3950
imp 3177 3951
imp 3949 3952
all 3953
all 3954
imp 207 3955
imp 1115 3956
all 3957
all 3958
* 1418 1535
= 184 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 301
all 3965
all 3966
* 776 1404
s 3968
* 3969 5
s 3970
= 751 3971
imp 3972 89
all 3973
imp 3974 89
* 1 3971
+ 3976 127
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3975 3982
imp 3983 89
imp 3984 89
imp 3967 3985
imp 3986 89
imp 3987 89
imp 262 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 2801 1410
imp 1566 2819
all 3998
all 3999
imp 4000 3369
imp 4001 89
imp 4002 89
imp 262 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 1262
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 3633
imp 4017 89
imp 4018 89
imp 3389 4019
imp 4020 89
imp 4021 89
imp 3997 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 3073 4027
imp 3075 1130
imp 4029 89
imp 4028 4030
imp 4031 89
imp 4032 89
imp 3996 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 3688 3648
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
= 647 0
imp 4044 1021
= 64 649
imp 4046 89
imp 2295 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4044 89
imp 4053 2307
imp 2261 4054
imp 4055 89
imp 4052 4056
imp 4057 89
imp 4058 89
imp 4045 4059
imp 4060 89
imp 4061 89
imp 2280 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 3387 4067
imp 3424 206
imp 4069 89
imp 4068 4070
imp 4071 89
+ 8 51
= 17 4073
imp 4072 4074
imp 4043 4075
imp 4038 4076
all 4077
all 4078
all 4079
imp 1124 4080
all 4081
all 4082
= 247 5
imp 4084 89
all 4085
imp 4086 89
= 1 5
imp 1117 4088
imp 369 4089
all 4090
imp 4091 89
imp 4087 4092
imp 4093 89
* 809 776
= 184 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 301
all 4100
all 4101
* 605 598
s 4103
* 4104 5
s 4105
= 751 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 127
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
imp 4119 89
imp 4102 4120
imp 4121 89
imp 4122 89
imp 262 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 3492
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 2218 1023
imp 1207 2236
all 4138
all 4139
imp 4140 1226
imp 4141 89
imp 4142 89
imp 262 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 1262
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 3411
imp 4157 89
imp 4158 89
imp 1246 4159
imp 4160 89
imp 4161 89
imp 4137 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 3387 4167
imp 3424 1021
imp 4169 89
imp 4168 4170
imp 4171 89
imp 4172 89
imp 1237 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
= 5 42
imp 4178 4179
imp 4136 4180
all 4181
all 4182
all 4183
imp 4094 4184
all 4185
imp 1023 206
+ 163 1
= 4188 17
imp 4189 89
imp 2545 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 579 4195
imp 4196 89
imp 4187 4197
imp 4198 89
imp 3243 3648
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 1237 3708
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 4179
imp 4204 4210
all 4211
all 4212
imp 4199 4213
imp 1244 4214
all 4215
all 4216
all 4217
= 4188 142
imp 4219 89
imp 2545 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 579 4225
imp 4226 89
imp 4187 4227
imp 4228 89
imp 4229 119
imp 2557 4230
all 4231
all 4232
all 4233
all 4234
s 150
+ 4236 1
= 4237 18
imp 4238 89
all 4239
imp 4240 89
imp 4241 3107
all 4242
all 4243
all 4244
s 148
+ 4246 1
= 4247 150
imp 4248 89
all 4249
imp 4250 89
imp 123 4251
imp 939 4252
all 4253
all 4254
all 4255
all 4256
* 598 5
+ 4258 1
+ 2938 127
* 598 142
+ 4261 17
+ 4260 4262
= 4259 4263
= 7 605
imp 4265 89
all 4266
imp 4267 89
= 648 605
imp 4269 89
all 4270
imp 4271 89
= 751 605
imp 4273 89
all 4274
imp 4275 89
s 3329
+ 4277 1
= 4278 605
imp 4279 89
all 4280
imp 4281 89
+ 450 142
= 5 4283
imp 4282 4284
= 2797 3329
imp 4286 89
all 4287
imp 4288 89
+ 4283 51
= 5 4290
imp 4289 4291
imp 4292 89
imp 4285 4293
imp 4294 89
imp 4276 4295
imp 4272 4296
imp 4268 4297
imp 4264 4298
all 4299
all 4300
all 4301
all 4302
all 4303
all 4304
all 4305
= 648 776
imp 4307 89
all 4308
imp 4309 89
+ 4103 127
= 4311 809
imp 4312 89
imp 4310 4313
imp 4314 89
= 751 776
imp 4316 89
all 4317
imp 4318 89
* 605 450
+ 4320 17
= 4321 776
imp 4322 89
imp 4319 4323
imp 4324 89
* 605 142
+ 4326 5
= 4327 1626
imp 4328 89
imp 1207 4329
imp 4330 89
= 4278 776
imp 4332 89
all 4333
imp 4334 89
imp 4335 206
+ 776 1
= 4337 3329
imp 4338 89
all 4339
imp 4340 89
imp 4341 1116
+ 1612 1
= 142 4343
imp 4342 4344
imp 4336 4345
imp 4331 4346
imp 4325 4347
imp 4315 4348
all 4349
all 4350
all 4351
all 4352
all 4353
all 4354
all 4355
all 4356
all 4357
all 4358
= 48 5
imp 4360 89
all 4361
imp 4362 89
imp 4363 206
all 4364
imp 369 119
imp 1845 4366
all 4367
all 4368
imp 2731 1116
all 4370
= 25 51
imp 4372 89
all 4373
imp 4374 89
imp 4375 3538
all 4376
all 4377
= 51 0
imp 4379 1021
= 64 51
imp 4381 89
imp 1161 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4379 89
imp 4388 1178
imp 1172 4389
imp 4390 89
imp 4387 4391
imp 4392 89
imp 4393 89
imp 4380 4394
imp 4395 89
imp 4396 89
imp 1129 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 206
all 4403
all 4404
imp 1124 4402
imp 4406 1196
imp 4407 89
imp 4408 206
all 4409
all 4410
imp 1323 1289
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 206
all 4417
all 4418
v n16
= 247 4420
imp 4421 89
all 4422
imp 4423 89
v n17
= 59 4425
imp 4426 89
all 4427
imp 4428 89
= 1 4420
imp 1117 4430
imp 4429 4431
all 4432
imp 4433 89
imp 4424 4434
imp 4435 89
v n20
= 184 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 301
all 4442
all 4443
v n18
s 4445
* 4446 5
s 4447
= 751 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 127
= 17 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
imp 4461 89
imp 4444 4462
imp 4463 89
imp 4464 89
imp 262 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
= 247 4425
imp 4474 89
all 4475
imp 4476 89
= 59 4445
imp 4478 89
all 4479
imp 4480 89
= 1 4425
imp 1117 4482
imp 4481 4483
all 4484
imp 4485 89
imp 4477 4486
imp 4487 89
+ 4445 1
= 4489 51
imp 4490 89
all 4491
imp 4492 89
= 1466 0
imp 4493 4494
imp 1021 4494
= 184 4445
imp 4497 89
all 4498
imp 4499 89
v n23
* 5 4501
s 4502
+ 4503 1
= 4504 287
imp 4505 89
all 4506
imp 4507 89
+ 292 4502
= 142 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4508 4514
imp 4515 89
imp 281 4516
imp 4500 4517
all 4518
all 4519
s 4420
* 4521 5
s 4522
= 751 4523
imp 4524 89
all 4525
imp 4526 89
* 1 4523
+ 4528 127
= 17 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4527 4534
imp 4535 89
imp 4536 89
imp 4520 4537
imp 4538 89
imp 4539 89
imp 262 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 1262
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
= 247 4445
imp 4554 89
all 4555
imp 4556 89
* 4445 1
= 4558 5
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 1268 4563
imp 4557 4564
imp 4565 89
imp 4553 4566
imp 4567 89
imp 4568 89
imp 4496 4569
imp 4570 89
imp 4571 89
imp 4495 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4488 4577
imp 4488 89
= 1527 0
imp 4579 4580
imp 4581 89
imp 4578 4582
imp 4583 89
imp 4584 89
imp 4473 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
v n19
= 184 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 301
all 4596
all 4597
s 4425
* 4599 5
s 4600
= 751 4601
imp 4602 89
all 4603
imp 4604 89
* 1 4601
+ 4606 127
= 17 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4605 4612
imp 4613 89
imp 4614 89
imp 4598 4615
imp 4616 89
imp 4617 89
imp 262 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4493 4580
imp 1021 4580
= 184 4425
imp 4629 89
all 4630
imp 4631 89
imp 4632 4517
all 4633
all 4634
s 1420
* 4636 5
s 4637
= 751 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 127
= 17 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 4651 89
imp 4635 4652
imp 4653 89
imp 4654 89
imp 262 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 1262
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 4566
imp 4669 89
imp 4670 89
imp 4628 4671
imp 4672 89
imp 4673 89
imp 4627 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4488 4679
= 1418 0
imp 4579 4681
imp 4682 89
imp 4680 4683
imp 4684 89
imp 4685 89
imp 4626 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
+ 4437 4591
= 184 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 301
all 4697
all 4698
+ 4445 4425
s 4700
* 4701 5
s 4702
= 751 4703
imp 4704 89
all 4705
imp 4706 89
* 1 4703
+ 4708 127
= 17 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4707 4714
imp 4715 89
imp 4716 89
imp 4699 4717
imp 4718 89
imp 4719 89
imp 262 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4493 4681
imp 1021 4681
= 184 4420
imp 4731 89
all 4732
imp 4733 89
imp 4734 4517
all 4735
all 4736
s 1458
* 4738 5
s 4739
= 751 4740
imp 4741 89
all 4742
imp 4743 89
* 1 4740
+ 4745 127
= 17 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 4744 4751
imp 4752 89
imp 4753 89
imp 4737 4754
imp 4755 89
imp 4756 89
imp 262 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 1262
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 4566
imp 4771 89
imp 4772 89
imp 4730 4773
imp 4774 89
imp 4775 89
imp 4729 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4488 4781
= 809 0
imp 4579 4783
imp 4784 89
imp 4782 4785
imp 4786 89
imp 4787 89
imp 4728 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
+ 4636 1
* 51 605
s 4795
= 4794 4796
imp 4797 89
all 4798
imp 4799 89
* 1 4796
+ 4801 1420
= 776 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4800 4807
imp 4808 89
+ 4738 1
* 51 450
s 4811
= 4810 4812
imp 4813 89
all 4814
imp 4815 89
* 1 4812
+ 4817 1458
= 598 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4816 4823
imp 4824 89
+ 1420 1458
s 4826
+ 4827 1
* 51 127
s 4829
= 4828 4830
imp 4831 89
all 4832
imp 4833 89
* 1 4830
+ 4835 4826
= 142 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4834 4841
imp 4842 89
= 317 249
imp 4844 89
all 4845
imp 4846 89
+ 254 0
= 17 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4847 4853
imp 4854 89
* 1430 605
s 4856
= 317 4857
imp 4858 89
all 4859
imp 4860 89
* 1 4857
+ 4862 0
= 776 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4861 4868
imp 4869 89
* 1430 450
s 4871
= 317 4872
imp 4873 89
all 4874
imp 4875 89
* 1 4872
+ 4877 0
= 598 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4876 4883
imp 4884 89
* 1430 127
s 4886
= 317 4887
imp 4888 89
all 4889
imp 4890 89
* 1 4887
+ 4892 0
= 142 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4891 4898
imp 4899 89
+ 1467 1
= 4901 1432
imp 4902 89
all 4903
imp 4904 89
+ 1437 1466
= 17 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4905 4911
imp 4912 89
= 1428 4445
imp 4914 89
all 4915
imp 4916 89
* 649 1466
s 4918
= 648 4919
imp 4920 89
all 4921
imp 4922 89
* 1 4919
+ 4924 142
= 1429 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
* 649 1418
s 4933
= 751 4934
imp 4935 89
all 4936
imp 4937 89
* 1 4934
+ 4939 127
= 1527 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4938 4945
imp 4946 89
* 649 776
s 4948
= 184 4949
imp 4950 89
all 4951
imp 4952 89
* 1 4949
+ 4954 17
= 809 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 4953 4960
imp 4961 89
* 649 598
s 4963
= 7 4964
imp 4965 89
all 4966
imp 4967 89
* 1 4964
+ 4969 5
= 605 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4968 4975
imp 4976 89
v n28
= 4978 0
= 605 0
imp 4979 4980
v n29
= 317 4982
imp 4983 89
all 4984
imp 4985 89
v n30
= 7 4987
imp 4988 89
all 4989
imp 4990 89
* 4982 776
+ 4992 1
= 4993 1466
imp 4994 89
imp 4991 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 4986 5000
imp 5001 89
imp 4981 5002
imp 5003 89
= 598 0
imp 4979 5005
* 4982 605
+ 5007 1
= 5008 1527
imp 5009 89
imp 4991 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 4986 5015
imp 5016 89
imp 5006 5017
imp 5018 89
imp 4979 2795
* 4982 598
+ 5021 1
= 5022 1418
imp 5023 89
imp 4991 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 4986 5029
imp 5030 89
imp 5020 5031
imp 5032 89
= 184 4599
imp 5034 89
all 5035
imp 5036 89
v n33
* 5 5038
s 5039
+ 5040 1
= 5041 287
imp 5042 89
all 5043
imp 5044 89
+ 292 5039
= 142 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5045 5051
imp 5052 89
imp 281 5053
imp 5037 5054
all 5055
all 5056
+ 859 1
s 4636
* 5059 5
s 5060
= 5058 5061
imp 5062 89
all 5063
imp 5064 89
* 1 5061
+ 5066 598
= 17 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5065 5072
imp 5073 89
imp 5074 89
imp 5057 5075
imp 5076 89
imp 5077 89
imp 262 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
= 751 142
imp 5087 89
all 5088
imp 5089 89
* 127 605
+ 5091 17
v n27
= 5092 5093
imp 5094 89
imp 5090 5095
imp 5096 89
* 127 598
+ 5098 5
v n26
= 5099 5100
imp 5101 89
imp 2634 5102
imp 5103 89
+ 986 1
+ 5093 5100
= 5105 5106
imp 5107 89
imp 2545 5108
imp 5109 89
s 2895
+ 5111 1
= 5112 142
imp 5113 89
all 5114
imp 5115 89
imp 5116 1410
= 143 2895
imp 5118 89
all 5119
imp 5120 89
= 142 51
imp 5121 5122
+ 1570 1
s 1430
* 5125 4437
s 5126
= 5124 5127
imp 5128 89
all 5129
imp 5130 89
v n21
* 1 5127
+ 5133 776
= 5132 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5131 5139
imp 5140 89
* 5125 4445
s 5142
= 1405 5143
imp 5144 89
all 5145
imp 5146 89
* 1 5143
+ 5148 605
= 4591 5149
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 5147 5154
imp 5155 89
* 5125 4420
s 5157
= 5058 5158
imp 5159 89
all 5160
imp 5161 89
* 1 5158
+ 5163 598
= 4425 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5162 5169
imp 5170 89
+ 809 450
s 5172
+ 5173 1
* 5125 1458
s 5175
= 5174 5176
imp 5177 89
all 5178
imp 5179 89
* 1 5176
+ 5181 5172
= 1420 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5180 5187
imp 5188 89
imp 5189 89
imp 5171 5190
imp 5191 89
imp 5192 89
imp 5156 5193
imp 5194 89
imp 5195 89
imp 5141 5196
imp 5197 89
imp 5198 89
imp 5123 5199
imp 5200 89
imp 5201 89
imp 5117 5202
imp 5203 89
imp 5204 89
imp 5110 5205
imp 5206 89
imp 5207 89
imp 5104 5208
imp 5209 89
imp 5210 89
imp 5097 5211
imp 5212 89
imp 5213 89
imp 5086 5214
imp 5215 89
imp 5216 89
imp 5033 5217
imp 5218 89
imp 5219 89
imp 5019 5220
imp 5221 89
imp 5222 89
imp 5004 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 4977 5249
imp 4962 5250
imp 4947 5251
imp 4932 5252
imp 4917 5253
all 5254
all 5255
all 5256
all 5257
all 5258
+ 1788 1527
= 5260 776
imp 5259 5261
imp 4913 5262
imp 4900 5263
imp 4885 5264
imp 4870 5265
imp 4855 5266
imp 4843 5267
imp 4825 5268
imp 4809 5269
imp 4793 5270
imp 4691 5271
imp 4590 5272
imp 4436 5273
all 5274
all 5275
all 5276
all 5277
all 5278
all 5279
all 5280
all 5281
all 5282
all 5283
all 5284
all 5285
all 5286
all 5287
all 5288
all 5289
imp 4493 1023
imp 1207 4517
all 5292
all 5293
imp 5294 1226
imp 5295 89
imp 5296 89
imp 262 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 1262
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 4566
imp 5311 89
imp 5312 89
imp 1246 5313
imp 5314 89
imp 5315 89
imp 5291 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 4488 5321
imp 4579 1021
imp 5323 89
imp 5322 5324
imp 5325 89
imp 5326 89
imp 4473 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
= 184 5132
imp 5335 89
all 5336
imp 5337 89
imp 5338 301
all 5339
all 5340
s 4591
* 5342 5
s 5343
= 751 5344
imp 5345 89
all 5346
imp 5347 89
* 1 5344
+ 5349 127
= 17 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5348 5355
imp 5356 89
imp 5357 89
imp 5341 5358
imp 5359 89
imp 5360 89
imp 262 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 1289
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
hyp
spec 1298 1429 5378
spec 5377 1458 5379
= 809 1527
= 59 4591
imp 5382 89
all 5383
imp 5384 89
= 1 4445
imp 1117 5386
imp 5385 5387
all 5388
imp 5389 89
imp 4557 5390
imp 5391 89
+ 4591 1
= 5393 51
imp 5394 89
all 5395
imp 5396 89
imp 5397 1023
v n24
* 5 5399
s 5400
+ 5401 1
= 5402 287
imp 5403 89
all 5404
imp 5405 89
+ 292 5400
= 142 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5406 5412
imp 5413 89
imp 281 5414
imp 1207 5415
all 5416
all 5417
imp 5418 1226
imp 5419 89
imp 5420 89
imp 262 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 1262
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
= 247 4591
imp 5435 89
all 5436
imp 5437 89
* 4591 1
= 5439 5
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 1268 5444
imp 5438 5445
imp 5446 89
imp 5434 5447
imp 5448 89
imp 5449 89
imp 1246 5450
imp 5451 89
imp 5452 89
imp 5398 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5392 5458
imp 5392 89
imp 5460 1021
imp 5461 89
imp 5459 5462
imp 5463 89
imp 5464 89
imp 4473 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
spec 5377 1420 5379
= 1418 1466
v n22
+ 5475 5132
= 184 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 301
all 5481
all 5482
s 4692
* 5484 5
s 5485
= 751 5486
imp 5487 89
all 5488
imp 5489 89
* 1 5486
+ 5491 127
= 17 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5490 5497
imp 5498 89
imp 5499 89
imp 5483 5500
imp 5501 89
imp 5502 89
imp 262 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
= 59 4437
imp 5512 89
all 5513
imp 5514 89
= 1 4591
imp 1117 5516
imp 5515 5517
all 5518
imp 5519 89
imp 5438 5520
imp 5521 89
+ 4437 1
= 5523 51
imp 5524 89
all 5525
imp 5526 89
imp 5527 1023
v n25
* 5 5529
s 5530
+ 5531 1
= 5532 287
imp 5533 89
all 5534
imp 5535 89
+ 292 5530
= 142 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
imp 281 5544
imp 1207 5545
all 5546
all 5547
imp 5548 1226
imp 5549 89
imp 5550 89
imp 262 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 1262
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
= 247 4437
imp 5565 89
all 5566
imp 5567 89
* 4437 1
= 5569 5
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 1268 5574
imp 5568 5575
imp 5576 89
imp 5564 5577
imp 5578 89
imp 5579 89
imp 1246 5580
imp 5581 89
imp 5582 89
imp 5528 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5522 5588
imp 5522 89
imp 5590 1021
imp 5591 89
imp 5589 5592
imp 5593 89
imp 5594 89
imp 5511 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
+ 4501 5475
= 184 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 301
all 5608
all 5609
+ 5132 4437
s 5611
* 5612 5
s 5613
= 751 5614
imp 5615 89
all 5616
imp 5617 89
* 1 5614
+ 5619 127
= 17 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5618 5625
imp 5626 89
imp 5627 89
imp 5610 5628
imp 5629 89
imp 5630 89
imp 262 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 1289
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
spec 1298 4826 5378
spec 5647 4420 5648
= 1527 1429
= 184 5475
imp 5651 89
all 5652
imp 5653 89
imp 5654 301
all 5655
all 5656
s 4437
* 5658 5
s 5659
= 751 5660
imp 5661 89
all 5662
imp 5663 89
* 1 5660
+ 5665 127
= 17 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5664 5671
imp 5672 89
imp 5673 89
imp 5657 5674
imp 5675 89
imp 5676 89
imp 262 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5527 1410
imp 1566 5545
all 5687
all 5688
imp 5689 3369
imp 5690 89
imp 5691 89
imp 262 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 1262
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 5577
imp 5706 89
imp 5707 89
imp 3389 5708
imp 5709 89
imp 5710 89
imp 5686 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5522 5716
imp 5590 1130
imp 5718 89
imp 5717 5719
imp 5720 89
imp 5721 89
imp 5685 5722
imp 5723 89
imp 5724 89
all 5725
= 1466 1458
= 59 5132
imp 5728 89
all 5729
imp 5730 89
= 1 4437
imp 1117 5732
imp 5731 5733
all 5734
imp 5735 89
imp 5568 5736
imp 5737 89
+ 5132 1
= 5739 51
imp 5740 89
all 5741
imp 5742 89
imp 5743 1410
* 5 5100
s 5745
+ 5746 1
= 5747 287
imp 5748 89
all 5749
imp 5750 89
+ 292 5745
= 142 5752
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 5751 5757
imp 5758 89
imp 281 5759
imp 1566 5760
all 5761
all 5762
imp 5763 3369
imp 5764 89
imp 5765 89
imp 262 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 1262
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
= 247 5132
imp 5780 89
all 5781
imp 5782 89
* 5132 1
= 5784 5
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 1268 5789
imp 5783 5790
imp 5791 89
imp 5779 5792
imp 5793 89
imp 5794 89
imp 3389 5795
imp 5796 89
imp 5797 89
imp 5744 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5738 5803
imp 5738 89
imp 5805 1130
imp 5806 89
imp 5804 5807
imp 5808 89
imp 5809 89
imp 5685 5810
imp 5811 89
imp 5812 89
all 5813
= 1429 1420
+ 5399 4501
= 184 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 301
all 5821
all 5822
s 5476
* 5824 5
s 5825
= 751 5826
imp 5827 89
all 5828
imp 5829 89
* 1 5826
+ 5831 127
= 17 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5830 5837
imp 5838 89
imp 5839 89
imp 5823 5840
imp 5841 89
imp 5842 89
imp 262 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
= 59 5475
imp 5852 89
all 5853
imp 5854 89
= 1 5132
imp 1117 5856
imp 5855 5857
all 5858
imp 5859 89
imp 5783 5860
imp 5861 89
+ 5475 1
= 5863 51
imp 5864 89
all 5865
imp 5866 89
imp 5867 1410
* 5 5093
s 5869
+ 5870 1
= 5871 287
imp 5872 89
all 5873
imp 5874 89
+ 292 5869
= 142 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5875 5881
imp 5882 89
imp 281 5883
imp 1566 5884
all 5885
all 5886
imp 5887 3369
imp 5888 89
imp 5889 89
imp 262 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 1262
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
= 247 5475
imp 5904 89
all 5905
imp 5906 89
* 5475 1
= 5908 5
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 1268 5913
imp 5907 5914
imp 5915 89
imp 5903 5916
imp 5917 89
imp 5918 89
imp 3389 5919
imp 5920 89
imp 5921 89
imp 5868 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5862 5927
imp 5862 89
imp 5929 1130
imp 5930 89
imp 5928 5931
imp 5932 89
imp 5933 89
imp 5851 5934
imp 5935 89
imp 5936 89
all 5937
= 1458 4420
= 59 4501
imp 5940 89
all 5941
imp 5942 89
= 1 5475
imp 1117 5944
imp 5943 5945
all 5946
imp 5947 89
imp 5907 5948
imp 5949 89
+ 4501 1
= 5951 51
imp 5952 89
all 5953
imp 5954 89
imp 5955 1021
* 4425 142
= 5957 0
imp 5958 1021
* 5 4978
s 5960
+ 5961 1
= 5962 287
imp 5963 89
all 5964
imp 5965 89
+ 292 5960
= 142 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5966 5972
imp 5973 89
imp 281 5974
imp 1028 5975
all 5976
all 5977
imp 5978 1063
imp 5979 89
imp 5980 89
imp 262 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
* 4445 450
= 64 5990
imp 5991 89
imp 5989 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
= 247 4501
imp 5998 89
all 5999
imp 6000 89
imp 5958 89
* 4501 1
= 6003 5
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6002 6008
imp 6001 6009
imp 6010 89
imp 5997 6011
imp 6012 89
imp 6013 89
imp 5959 6014
imp 6015 89
imp 6016 89
imp 5956 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 5950 6022
imp 5950 89
imp 6024 206
imp 6025 89
imp 6023 6026
imp 6027 89
imp 6028 89
all 6029
= 5990 0
imp 6031 1021
* 4591 598
= 64 6033
imp 6034 89
imp 1161 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6031 89
imp 6041 1178
imp 1172 6042
imp 6043 89
imp 6040 6044
imp 6045 89
imp 6046 89
imp 6032 6047
imp 6048 89
imp 6049 89
imp 1129 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 1124 6055
imp 6056 1196
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
* 1420 17
spec 1202 6062 5378
spec 6061 4437 6063
= 1420 4425
imp 5955 2795
* 5957 127
= 6067 0
imp 6068 2795
imp 1531 5975
all 6070
all 6071
= 751 1537
imp 6073 89
all 6074
imp 6075 89
+ 1542 127
= 17 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 6076 6082
imp 6083 89
imp 6084 89
imp 6072 6085
imp 6086 89
imp 6087 89
imp 262 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
* 5990 142
= 64 6097
imp 6098 89
imp 6096 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6068 89
imp 6105 6008
imp 6001 6106
imp 6107 89
imp 6104 6108
imp 6109 89
imp 6110 89
imp 6069 6111
imp 6112 89
imp 6113 89
imp 6066 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 5950 6119
imp 6024 1410
imp 6121 89
imp 6120 6122
imp 6123 89
+ 1612 1420
+ 1612 4425
= 6125 6126
+ 1 4420
+ 1 4445
= 6128 6129
= 4420 4445
imp 6130 6131
+ 1 4425
= 6133 13
= 4425 5
imp 6134 6135
all 6136
spec 46 1420 5378
spec 6137 4425 6138
spec 6132 1612 6139
+ 2908 4420
= 6141 1
+ 1420 598
+ 6143 450
+ 4420 605
+ 6145 598
= 6146 1
+ 1 450
+ 5 598
= 6149 1
+ 2908 4445
= 1 6151
= 1428 5399
imp 6153 89
all 6154
imp 6155 89
* 649 4591
s 6157
= 648 6158
imp 6159 89
all 6160
imp 6161 89
* 1 6158
+ 6163 142
= 4437 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6162 6169
imp 6170 89
* 649 4425
s 6172
= 751 6173
imp 6174 89
all 6175
imp 6176 89
* 1 6173
+ 6178 127
= 4445 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6177 6184
imp 6185 89
* 649 1420
s 6187
= 184 6188
imp 6189 89
all 6190
imp 6191 89
* 1 6188
+ 6193 17
= 4420 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6192 6199
imp 6200 89
* 649 1429
s 6202
= 7 6203
imp 6204 89
all 6205
imp 6206 89
* 1 6203
+ 6208 5
= 1458 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6207 6214
imp 6215 89
v n34
= 6217 0
imp 6218 4980
v n35
= 317 6220
imp 6221 89
all 6222
imp 6223 89
v n36
= 7 6225
imp 6226 89
all 6227
imp 6228 89
* 6220 776
+ 6230 1
= 6231 1466
imp 6232 89
imp 6229 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6224 6238
imp 6239 89
imp 6219 6240
imp 6241 89
imp 6218 5005
* 6220 605
+ 6244 1
= 6245 1527
imp 6246 89
imp 6229 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6224 6252
imp 6253 89
imp 6243 6254
imp 6255 89
imp 6218 2795
* 6220 598
+ 6258 1
= 6259 1418
imp 6260 89
imp 6229 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6224 6266
imp 6267 89
imp 6257 6268
imp 6269 89
v n39
* 5 6271
s 6272
+ 6273 1
= 6274 287
imp 6275 89
all 6276
imp 6277 89
+ 292 6272
= 142 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6278 6284
imp 6285 89
imp 281 6286
imp 5037 6287
all 6288
all 6289
imp 6290 5075
imp 6291 89
imp 6292 89
imp 262 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
= 5092 5038
imp 6302 89
imp 5090 6303
imp 6304 89
v n32
= 5099 6306
imp 6307 89
imp 2634 6308
imp 6309 89
+ 5038 6306
= 5105 6311
imp 6312 89
imp 2545 6313
imp 6314 89
* 5125 5093
s 6316
= 5124 6317
imp 6318 89
all 6319
imp 6320 89
* 1 6317
+ 6322 776
= 4978 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 6321 6328
imp 6329 89
* 5125 5529
s 6331
= 1405 6332
imp 6333 89
all 6334
imp 6335 89
* 1 6332
+ 6337 605
= 5100 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 6336 6343
imp 6344 89
* 5125 4501
s 6346
= 5058 6347
imp 6348 89
all 6349
imp 6350 89
* 1 6347
+ 6352 598
= 5399 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6351 6358
imp 6359 89
* 5125 5132
s 6361
= 5174 6362
imp 6363 89
all 6364
imp 6365 89
* 1 6362
+ 6367 5172
= 5475 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 6366 6373
imp 6374 89
imp 6375 89
imp 6360 6376
imp 6377 89
imp 6378 89
imp 6345 6379
imp 6380 89
imp 6381 89
imp 6330 6382
imp 6383 89
imp 6384 89
imp 5123 6385
imp 6386 89
imp 6387 89
imp 5117 6388
imp 6389 89
imp 6390 89
imp 6315 6391
imp 6392 89
imp 6393 89
imp 6310 6394
imp 6395 89
imp 6396 89
imp 6305 6397
imp 6398 89
imp 6399 89
imp 6301 6400
imp 6401 89
imp 6402 89
imp 6270 6403
imp 6404 89
imp 6405 89
imp 6256 6406
imp 6407 89
imp 6408 89
imp 6242 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6216 6435
imp 6201 6436
imp 6186 6437
imp 6171 6438
imp 6156 6439
all 6440
all 6441
all 6442
all 6443
all 6444
+ 4446 1
* 5342 776
s 6447
= 6446 6448
imp 6449 89
all 6450
imp 6451 89
* 1 6448
+ 6453 4445
= 809 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6452 6459
imp 6460 89
* 5342 1418
s 6462
= 317 6463
imp 6464 89
all 6465
imp 6466 89
* 1 6463
+ 6468 0
= 1527 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6467 6474
imp 6475 89
* 5342 1466
s 6477
= 317 6478
imp 6479 89
all 6480
imp 6481 89
* 1 6478
+ 6483 0
= 1429 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6482 6489
imp 6490 89
* 5342 1458
s 6492
= 317 6493
imp 6494 89
all 6495
imp 6496 89
* 1 6493
+ 6498 0
= 1420 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6497 6504
imp 6505 89
* 51 776
s 6507
= 317 6508
imp 6509 89
all 6510
imp 6511 89
* 1 6508
+ 6513 0
= 809 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6512 6519
imp 6520 89
+ 5612 1
* 51 1418
s 6523
= 6522 6524
imp 6525 89
all 6526
imp 6527 89
* 1 6524
+ 6529 5611
= 1527 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6528 6535
imp 6536 89
+ 5658 1
* 51 1466
s 6539
= 6538 6540
imp 6541 89
all 6542
imp 6543 89
* 1 6540
+ 6545 4437
= 1429 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6544 6551
imp 6552 89
s 5132
+ 6554 1
* 51 1458
s 6556
= 6555 6557
imp 6558 89
all 6559
imp 6560 89
* 1 6557
+ 6562 5132
= 1420 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 6561 6568
imp 6569 89
+ 5100 5529
= 184 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 301
all 6576
all 6577
s 5816
* 6579 5
s 6580
= 751 6581
imp 6582 89
all 6583
imp 6584 89
* 1 6581
+ 6586 127
= 17 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6585 6592
imp 6593 89
imp 6594 89
imp 6578 6595
imp 6596 89
imp 6597 89
imp 262 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
= 59 5399
imp 6607 89
all 6608
imp 6609 89
= 1 4501
imp 1117 6611
imp 6610 6612
all 6613
imp 6614 89
imp 6001 6615
imp 6616 89
+ 5399 1
= 6618 51
imp 6619 89
all 6620
imp 6621 89
imp 6622 5005
imp 1021 5005
= 184 1466
imp 6625 89
all 6626
imp 6627 89
* 5 4982
s 6629
+ 6630 1
= 6631 287
imp 6632 89
all 6633
imp 6634 89
+ 292 6629
= 142 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6635 6641
imp 6642 89
imp 281 6643
imp 6628 6644
all 6645
all 6646
* 3435 5
s 6648
= 751 6649
imp 6650 89
all 6651
imp 6652 89
* 1 6649
+ 6654 127
= 17 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6653 6660
imp 6661 89
imp 6662 89
imp 6647 6663
imp 6664 89
imp 6665 89
imp 262 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 1262
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
= 247 5399
imp 6680 89
all 6681
imp 6682 89
* 5399 1
= 6684 5
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 1268 6689
imp 6683 6690
imp 6691 89
imp 6679 6692
imp 6693 89
imp 6694 89
imp 6624 6695
imp 6696 89
imp 6697 89
imp 6623 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6617 6703
imp 6617 89
imp 6705 2795
imp 6706 89
imp 6704 6707
imp 6708 89
imp 6709 89
imp 6606 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
= 184 5529
imp 6716 89
all 6717
imp 6718 89
imp 6719 301
all 6720
all 6721
s 4501
* 6723 5
s 6724
= 751 6725
imp 6726 89
all 6727
imp 6728 89
* 1 6725
+ 6730 127
= 17 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6729 6736
imp 6737 89
imp 6738 89
imp 6722 6739
imp 6740 89
imp 6741 89
imp 262 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6622 4980
imp 1021 4980
imp 1668 6644
all 6753
all 6754
= 751 1674
imp 6756 89
all 6757
imp 6758 89
+ 1679 127
= 17 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6759 6765
imp 6766 89
imp 6767 89
imp 6755 6768
imp 6769 89
imp 6770 89
imp 262 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 1262
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 6692
imp 6785 89
imp 6786 89
imp 6752 6787
imp 6788 89
imp 6789 89
imp 6751 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6617 6795
imp 6705 5005
imp 6797 89
imp 6796 6798
imp 6799 89
imp 6800 89
imp 6750 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
= 184 5100
imp 6807 89
all 6808
imp 6809 89
imp 6810 301
all 6811
all 6812
s 5399
* 6814 5
s 6815
= 751 6816
imp 6817 89
all 6818
imp 6819 89
* 1 6816
+ 6821 127
= 17 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6820 6827
imp 6828 89
imp 6829 89
imp 6813 6830
imp 6831 89
imp 6832 89
imp 262 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
= 776 0
imp 6622 6842
imp 1021 6842
imp 1462 6644
all 6845
all 6846
= 751 1469
imp 6848 89
all 6849
imp 6850 89
+ 1474 127
= 17 6852
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6851 6857
imp 6858 89
imp 6859 89
imp 6847 6860
imp 6861 89
imp 6862 89
imp 262 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 1262
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 6692
imp 6877 89
imp 6878 89
imp 6844 6879
imp 6880 89
imp 6881 89
imp 6843 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6617 6887
imp 6705 4980
imp 6889 89
imp 6888 6890
imp 6891 89
imp 6892 89
imp 6841 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
= 184 5093
imp 6899 89
all 6900
imp 6901 89
imp 6902 301
all 6903
all 6904
s 5529
* 6906 5
s 6907
= 751 6908
imp 6909 89
all 6910
imp 6911 89
* 1 6908
+ 6913 127
= 17 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 6912 6919
imp 6920 89
imp 6921 89
imp 6905 6922
imp 6923 89
imp 6924 89
imp 262 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
= 59 5529
imp 6934 89
all 6935
imp 6936 89
= 1 5399
imp 1117 6938
imp 6937 6939
all 6940
imp 6941 89
imp 6683 6942
imp 6943 89
+ 5529 1
= 6945 51
imp 6946 89
all 6947
imp 6948 89
imp 6949 4783
imp 1021 4783
* 5 4987
s 6952
+ 6953 1
= 6954 287
imp 6955 89
all 6956
imp 6957 89
+ 292 6952
= 142 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6958 6964
imp 6965 89
imp 281 6966
imp 1424 6967
all 6968
all 6969
= 751 1432
imp 6971 89
all 6972
imp 6973 89
+ 1437 127
= 17 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6974 6980
imp 6981 89
imp 6982 89
imp 6970 6983
imp 6984 89
imp 6985 89
imp 262 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 1262
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
= 247 5529
imp 7000 89
all 7001
imp 7002 89
* 5529 1
= 7004 5
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 1268 7009
imp 7003 7010
imp 7011 89
imp 6999 7012
imp 7013 89
imp 7014 89
imp 6951 7015
imp 7016 89
imp 7017 89
imp 6950 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 6944 7023
imp 6944 89
imp 7025 6842
imp 7026 89
imp 7024 7027
imp 7028 89
imp 7029 89
imp 6933 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 6949 6842
imp 1462 6967
all 7037
all 7038
imp 7039 6860
imp 7040 89
imp 7041 89
imp 262 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 1262
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 7012
imp 7056 89
imp 7057 89
imp 6844 7058
imp 7059 89
imp 7060 89
imp 7036 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 6944 7066
imp 7025 4980
imp 7068 89
imp 7067 7069
imp 7070 89
imp 7071 89
imp 6841 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
= 184 5106
imp 7078 89
all 7079
imp 7080 89
imp 7081 301
all 7082
all 7083
+ 5529 5399
s 7085
* 7086 5
s 7087
= 751 7088
imp 7089 89
all 7090
imp 7091 89
* 1 7088
+ 7093 127
= 17 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7092 7099
imp 7100 89
imp 7101 89
imp 7084 7102
imp 7103 89
imp 7104 89
imp 262 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 6949 4980
imp 1668 6967
all 7115
all 7116
imp 7117 6768
imp 7118 89
imp 7119 89
imp 262 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 1262
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 7012
imp 7134 89
imp 7135 89
imp 6752 7136
imp 7137 89
imp 7138 89
imp 7114 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 6944 7144
imp 7025 5005
imp 7146 89
imp 7145 7147
imp 7148 89
imp 7149 89
imp 7113 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
s 5475
+ 7156 1
* 51 1420
s 7158
= 7157 7159
imp 7160 89
all 7161
imp 7162 89
* 1 7159
+ 7164 5475
= 4420 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7163 7170
imp 7171 89
* 51 1429
s 7173
= 6555 7174
imp 7175 89
all 7176
imp 7177 89
* 1 7174
+ 7179 5132
= 1458 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 7178 7185
imp 7186 89
+ 5824 1
* 51 1527
s 7189
= 7188 7190
imp 7191 89
all 7192
imp 7193 89
* 1 7190
+ 7195 5476
= 1466 7196
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 7194 7201
imp 7202 89
= 1418 4848
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 4847 7208
imp 7209 89
* 5658 1420
s 7211
= 317 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 0
= 4420 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
* 5658 1429
s 7226
= 317 7227
imp 7228 89
all 7229
imp 7230 89
* 1 7227
+ 7232 0
= 1458 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 7231 7238
imp 7239 89
* 5658 1527
s 7241
= 317 7242
imp 7243 89
all 7244
imp 7245 89
* 1 7242
+ 7247 0
= 1466 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7246 7253
imp 7254 89
+ 5342 1
= 7256 5660
imp 7257 89
all 7258
imp 7259 89
+ 5665 4591
= 1418 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7260 7266
imp 7267 89
= 1428 5529
imp 7269 89
all 7270
imp 7271 89
* 649 4437
s 7273
= 648 7274
imp 7275 89
all 7276
imp 7277 89
* 1 7274
+ 7279 142
= 5132 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7278 7285
imp 7286 89
* 649 4445
s 7288
= 751 7289
imp 7290 89
all 7291
imp 7292 89
* 1 7289
+ 7294 127
= 4591 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7293 7300
imp 7301 89
* 649 4420
s 7303
= 184 7304
imp 7305 89
all 7306
imp 7307 89
* 1 7304
+ 7309 17
= 4425 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 7308 7315
imp 7316 89
= 1420 4970
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 4968 7322
imp 7323 89
= 6220 0
imp 7325 4980
= 317 6225
imp 7327 89
all 7328
imp 7329 89
v n37
= 7 7331
imp 7332 89
all 7333
imp 7334 89
* 6225 776
+ 7336 1
= 7337 1466
imp 7338 89
imp 7335 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7330 7344
imp 7345 89
imp 7326 7346
imp 7347 89
imp 7325 5005
* 6225 605
+ 7350 1
= 7351 1527
imp 7352 89
imp 7335 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7330 7358
imp 7359 89
imp 7349 7360
imp 7361 89
imp 7325 2795
* 6225 598
+ 7364 1
= 7365 1418
imp 7366 89
imp 7335 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7330 7372
imp 7373 89
imp 7363 7374
imp 7375 89
v n40
* 5 7377
s 7378
+ 7379 1
= 7380 287
imp 7381 89
all 7382
imp 7383 89
+ 292 7378
= 142 7385
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 7384 7390
imp 7391 89
imp 281 7392
imp 5037 7393
all 7394
all 7395
imp 7396 5075
imp 7397 89
imp 7398 89
imp 262 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
= 5092 6217
imp 7408 89
imp 5090 7409
imp 7410 89
= 5099 5038
imp 7412 89
imp 2634 7413
imp 7414 89
+ 6217 5038
= 5105 7416
imp 7417 89
imp 2545 7418
imp 7419 89
* 5125 4978
s 7421
= 5124 7422
imp 7423 89
all 7424
imp 7425 89
* 1 7422
+ 7427 776
= 4982 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7426 7433
imp 7434 89
* 5125 5100
s 7436
= 1405 7437
imp 7438 89
all 7439
imp 7440 89
* 1 7437
+ 7442 605
= 5093 7443
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 7441 7448
imp 7449 89
* 5125 5399
s 7451
= 5058 7452
imp 7453 89
all 7454
imp 7455 89
* 1 7452
+ 7457 598
= 5529 7458
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 7456 7463
imp 7464 89
= 4501 5182
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 5180 7470
imp 7471 89
imp 7472 89
imp 7465 7473
imp 7474 89
imp 7475 89
imp 7450 7476
imp 7477 89
imp 7478 89
imp 7435 7479
imp 7480 89
imp 7481 89
imp 5123 7482
imp 7483 89
imp 7484 89
imp 5117 7485
imp 7486 89
imp 7487 89
imp 7420 7488
imp 7489 89
imp 7490 89
imp 7415 7491
imp 7492 89
imp 7493 89
imp 7411 7494
imp 7495 89
imp 7496 89
imp 7407 7497
imp 7498 89
imp 7499 89
imp 7376 7500
imp 7501 89
imp 7502 89
imp 7362 7503
imp 7504 89
imp 7505 89
imp 7348 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7324 7532
imp 7317 7533
imp 7302 7534
imp 7287 7535
imp 7272 7536
all 7537
all 7538
all 7539
all 7540
all 7541
= 6151 450
imp 7542 7543
imp 7268 7544
imp 7255 7545
imp 7240 7546
imp 7225 7547
imp 7210 7548
imp 7203 7549
imp 7187 7550
imp 7172 7551
imp 7155 7552
imp 7077 7553
imp 7035 7554
imp 6617 7555
= 184 4978
imp 7557 89
all 7558
imp 7559 89
imp 7560 301
all 7561
all 7562
s 5100
* 7564 5
s 7565
= 751 7566
imp 7567 89
all 7568
imp 7569 89
* 1 7566
+ 7571 127
= 17 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7570 7577
imp 7578 89
imp 7579 89
imp 7563 7580
imp 7581 89
imp 7582 89
imp 262 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
= 59 5100
imp 7592 89
all 7593
imp 7594 89
= 1 5529
imp 1117 7596
imp 7595 7597
all 7598
imp 7599 89
imp 7003 7600
imp 7601 89
+ 5100 1
= 7603 51
imp 7604 89
all 7605
imp 7606 89
imp 7607 4681
v n31
* 5 7609
s 7610
+ 7611 1
= 7612 287
imp 7613 89
all 7614
imp 7615 89
+ 292 7610
= 142 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 7616 7622
imp 7623 89
imp 281 7624
imp 4734 7625
all 7626
all 7627
imp 7628 4754
imp 7629 89
imp 7630 89
imp 262 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 1262
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
= 247 5100
imp 7645 89
all 7646
imp 7647 89
* 5100 1
= 7649 5
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 1268 7654
imp 7648 7655
imp 7656 89
imp 7644 7657
imp 7658 89
imp 7659 89
imp 4730 7660
imp 7661 89
imp 7662 89
imp 7608 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7602 7668
imp 7602 89
imp 7670 4783
imp 7671 89
imp 7669 7672
imp 7673 89
imp 7674 89
imp 7591 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7607 4783
imp 1424 7625
all 7682
all 7683
imp 7684 6983
imp 7685 89
imp 7686 89
imp 262 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 1262
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 7657
imp 7701 89
imp 7702 89
imp 6951 7703
imp 7704 89
imp 7705 89
imp 7681 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7602 7711
imp 7670 6842
imp 7713 89
imp 7712 7714
imp 7715 89
imp 7716 89
imp 6933 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
+ 4978 5093
= 184 7723
imp 7724 89
all 7725
imp 7726 89
imp 7727 301
all 7728
all 7729
s 6571
* 7731 5
s 7732
= 751 7733
imp 7734 89
all 7735
imp 7736 89
* 1 7733
+ 7738 127
= 17 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 7737 7744
imp 7745 89
imp 7746 89
imp 7730 7747
imp 7748 89
imp 7749 89
imp 262 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7607 6842
imp 1462 7625
all 7760
all 7761
imp 7762 6860
imp 7763 89
imp 7764 89
imp 262 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 1262
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 7657
imp 7779 89
imp 7780 89
imp 6844 7781
imp 7782 89
imp 7783 89
imp 7759 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7602 7789
imp 7670 4980
imp 7791 89
imp 7790 7792
imp 7793 89
imp 7794 89
imp 7758 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
+ 6723 1
* 51 4420
s 7802
= 7801 7803
imp 7804 89
all 7805
imp 7806 89
* 1 7803
+ 7808 4501
= 4425 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 7807 7814
imp 7815 89
= 7157 6557
imp 7817 89
all 7818
imp 7819 89
+ 6562 5475
= 1420 7821
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
imp 7820 7826
imp 7827 89
s 5603
+ 7829 1
= 7830 6540
imp 7831 89
all 7832
imp 7833 89
+ 6545 5603
= 1429 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7834 7840
imp 7841 89
* 6554 4420
s 7843
= 317 7844
imp 7845 89
all 7846
imp 7847 89
* 1 7844
+ 7849 0
= 4425 7850
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 7848 7855
imp 7856 89
* 6554 1458
s 7858
= 317 7859
imp 7860 89
all 7861
imp 7862 89
* 1 7859
+ 7864 0
= 1420 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7863 7870
imp 7871 89
* 6554 1466
s 7873
= 317 7874
imp 7875 89
all 7876
imp 7877 89
* 1 7874
+ 7879 0
= 1429 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7878 7885
imp 7886 89
* 6554 5
s 7888
= 6538 7889
imp 7890 89
all 7891
imp 7892 89
* 1 7889
+ 7894 4437
= 17 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
imp 7893 7900
imp 7901 89
= 1428 5100
imp 7903 89
all 7904
imp 7905 89
* 649 5132
s 7907
= 648 7908
imp 7909 89
all 7910
imp 7911 89
* 1 7908
+ 7913 142
= 5475 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7912 7919
imp 7920 89
= 751 6158
imp 7922 89
all 7923
imp 7924 89
+ 6163 127
= 4437 7926
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7925 7931
imp 7932 89
= 184 6173
imp 7934 89
all 7935
imp 7936 89
+ 6178 17
= 4445 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7937 7943
imp 7944 89
= 6225 0
imp 7946 4980
= 317 7331
imp 7948 89
all 7949
imp 7950 89
v n38
= 7 7952
imp 7953 89
all 7954
imp 7955 89
* 7331 776
+ 7957 1
= 7958 1466
imp 7959 89
imp 7956 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7951 7965
imp 7966 89
imp 7947 7967
imp 7968 89
imp 7946 5005
* 7331 605
+ 7971 1
= 7972 1527
imp 7973 89
imp 7956 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7951 7979
imp 7980 89
imp 7970 7981
imp 7982 89
imp 7946 2795
* 7331 598
+ 7985 1
= 7986 1418
imp 7987 89
imp 7956 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7951 7993
imp 7994 89
imp 7984 7995
imp 7996 89
v n41
* 5 7998
s 7999
+ 8000 1
= 8001 287
imp 8002 89
all 8003
imp 8004 89
+ 292 7999
= 142 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 8005 8011
imp 8012 89
imp 281 8013
imp 5037 8014
all 8015
all 8016
imp 8017 5075
imp 8018 89
imp 8019 89
imp 262 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
= 5092 6220
imp 8029 89
imp 5090 8030
imp 8031 89
= 5099 6217
imp 8033 89
imp 2634 8034
imp 8035 89
+ 6220 6217
= 5105 8037
imp 8038 89
imp 2545 8039
imp 8040 89
* 5125 4982
s 8042
= 5124 8043
imp 8044 89
all 8045
imp 8046 89
* 1 8043
+ 8048 776
= 4987 8049
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 8047 8054
imp 8055 89
= 1405 6317
imp 8057 89
all 8058
imp 8059 89
+ 6322 605
= 4978 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8060 8066
imp 8067 89
= 5058 6332
imp 8069 89
all 8070
imp 8071 89
+ 6337 598
= 5100 8073
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 8072 8078
imp 8079 89
imp 8080 5190
imp 8081 89
imp 8082 89
imp 8068 8083
imp 8084 89
imp 8085 89
imp 8056 8086
imp 8087 89
imp 8088 89
imp 5123 8089
imp 8090 89
imp 8091 89
imp 5117 8092
imp 8093 89
imp 8094 89
imp 8041 8095
imp 8096 89
imp 8097 89
imp 8036 8098
imp 8099 89
imp 8100 89
imp 8032 8101
imp 8102 89
imp 8103 89
imp 8028 8104
imp 8105 89
imp 8106 89
imp 7997 8107
imp 8108 89
imp 8109 89
imp 7983 8110
imp 8111 89
imp 8112 89
imp 7969 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 4977 8139
imp 7945 8140
imp 7933 8141
imp 7921 8142
imp 7906 8143
all 8144
all 8145
all 8146
all 8147
all 8148
+ 1796 4591
= 8150 598
imp 8149 8151
imp 7902 8152
imp 7887 8153
imp 7872 8154
imp 7857 8155
imp 4855 8156
imp 7842 8157
imp 7828 8158
imp 7816 8159
imp 7800 8160
imp 7722 8161
imp 7680 8162
imp 6944 8163
all 8164
= 184 4982
imp 8166 89
all 8167
imp 8168 89
imp 8169 301
all 8170
all 8171
s 5093
* 8173 5
s 8174
= 751 8175
imp 8176 89
all 8177
imp 8178 89
* 1 8175
+ 8180 127
= 17 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8179 8186
imp 8187 89
imp 8188 89
imp 8172 8189
imp 8190 89
imp 8191 89
imp 262 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
= 59 5093
imp 8201 89
all 8202
imp 8203 89
= 1 5100
imp 1117 8205
imp 8204 8206
all 8207
imp 8208 89
imp 7648 8209
imp 8210 89
+ 5093 1
= 8212 51
imp 8213 89
all 8214
imp 8215 89
imp 8216 4580
* 5 6306
s 8218
+ 8219 1
= 8220 287
imp 8221 89
all 8222
imp 8223 89
+ 292 8218
= 142 8225
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 8224 8230
imp 8231 89
imp 281 8232
imp 4632 8233
all 8234
all 8235
imp 8236 4652
imp 8237 89
imp 8238 89
imp 262 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8247 1262
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
= 247 5093
imp 8253 89
all 8254
imp 8255 89
* 5093 1
= 8257 5
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 1268 8262
imp 8256 8263
imp 8264 89
imp 8252 8265
imp 8266 89
imp 8267 89
imp 4628 8268
imp 8269 89
imp 8270 89
imp 8217 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8211 8276
imp 8211 89
imp 8278 4681
imp 8279 89
imp 8277 8280
imp 8281 89
imp 8282 89
imp 8200 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8216 4681
imp 4734 8233
all 8290
all 8291
imp 8292 4754
imp 8293 89
imp 8294 89
imp 262 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 1262
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 8265
imp 8309 89
imp 8310 89
imp 4730 8311
imp 8312 89
imp 8313 89
imp 8289 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8211 8319
imp 8278 4783
imp 8321 89
imp 8320 8322
imp 8323 89
imp 8324 89
imp 7591 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
+ 4982 4978
= 184 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 301
all 8336
all 8337
s 5106
* 8339 5
s 8340
= 751 8341
imp 8342 89
all 8343
imp 8344 89
* 1 8341
+ 8346 127
= 17 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8345 8352
imp 8353 89
imp 8354 89
imp 8338 8355
imp 8356 89
imp 8357 89
imp 262 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8216 4783
imp 1424 8233
all 8368
all 8369
imp 8370 6983
imp 8371 89
imp 8372 89
imp 262 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8381 1262
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 8265
imp 8387 89
imp 8388 89
imp 6951 8389
imp 8390 89
imp 8391 89
imp 8367 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8211 8397
imp 8278 6842
imp 8399 89
imp 8398 8400
imp 8401 89
imp 8402 89
imp 8366 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
+ 6814 1
* 51 4425
s 8410
= 8409 8411
imp 8412 89
all 8413
imp 8414 89
* 1 8411
+ 8416 5399
= 4445 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8415 8422
imp 8423 89
= 7801 7159
imp 8425 89
all 8426
imp 8427 89
+ 7164 4501
= 4420 8429
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 8428 8434
imp 8435 89
+ 6579 1
= 8437 4830
imp 8438 89
all 8439
imp 8440 89
+ 4835 5816
= 1458 8442
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
imp 8441 8447
imp 8448 89
* 7156 4425
s 8450
= 317 8451
imp 8452 89
all 8453
imp 8454 89
* 1 8451
+ 8456 0
= 4445 8457
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 8455 8462
imp 8463 89
* 7156 1420
s 8465
= 317 8466
imp 8467 89
all 8468
imp 8469 89
* 1 8466
+ 8471 0
= 4420 8472
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 8470 8477
imp 8478 89
* 7156 127
s 8480
= 317 8481
imp 8482 89
all 8483
imp 8484 89
* 1 8481
+ 8486 0
= 1458 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 8485 8492
imp 8493 89
* 7156 5
s 8495
= 6555 8496
imp 8497 89
all 8498
imp 8499 89
* 1 8496
+ 8501 5132
= 17 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8500 8507
imp 8508 89
= 1428 5093
imp 8510 89
all 8511
imp 8512 89
* 649 5475
s 8514
= 648 8515
imp 8516 89
all 8517
imp 8518 89
* 1 8515
+ 8520 142
= 4501 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8519 8526
imp 8527 89
= 751 7274
imp 8529 89
all 8530
imp 8531 89
+ 7279 127
= 5132 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 8532 8538
imp 8539 89
= 4591 4955
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 4953 8545
imp 8546 89
= 7331 0
imp 8548 4980
= 317 7952
imp 8550 89
all 8551
imp 8552 89
= 7 6271
imp 8554 89
all 8555
imp 8556 89
* 7952 776
+ 8558 1
= 8559 1466
imp 8560 89
imp 8557 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8553 8566
imp 8567 89
imp 8549 8568
imp 8569 89
imp 8548 5005
* 7952 605
+ 8572 1
= 8573 1527
imp 8574 89
imp 8557 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8553 8580
imp 8581 89
imp 8571 8582
imp 8583 89
imp 8548 2795
* 7952 598
+ 8586 1
= 8587 1418
imp 8588 89
imp 8557 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8553 8594
imp 8595 89
imp 8585 8596
imp 8597 89
v n42
* 5 8599
s 8600
+ 8601 1
= 8602 287
imp 8603 89
all 8604
imp 8605 89
+ 292 8600
= 142 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 8606 8612
imp 8613 89
imp 281 8614
imp 5037 8615
all 8616
all 8617
imp 8618 5075
imp 8619 89
imp 8620 89
imp 262 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
= 5092 6225
imp 8630 89
imp 5090 8631
imp 8632 89
= 5099 6220
imp 8634 89
imp 2634 8635
imp 8636 89
+ 6225 6220
= 5105 8638
imp 8639 89
imp 2545 8640
imp 8641 89
* 5125 4987
s 8643
= 5124 8644
imp 8645 89
all 8646
imp 8647 89
* 1 8644
+ 8649 776
= 7609 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8648 8655
imp 8656 89
= 1405 7422
imp 8658 89
all 8659
imp 8660 89
+ 7427 605
= 4982 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8661 8667
imp 8668 89
= 5093 5164
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 5162 8674
imp 8675 89
imp 8676 5190
imp 8677 89
imp 8678 89
imp 8669 8679
imp 8680 89
imp 8681 89
imp 8657 8682
imp 8683 89
imp 8684 89
imp 5123 8685
imp 8686 89
imp 8687 89
imp 5117 8688
imp 8689 89
imp 8690 89
imp 8642 8691
imp 8692 89
imp 8693 89
imp 8637 8694
imp 8695 89
imp 8696 89
imp 8633 8697
imp 8698 89
imp 8699 89
imp 8629 8700
imp 8701 89
imp 8702 89
imp 8598 8703
imp 8704 89
imp 8705 89
imp 8584 8706
imp 8707 89
imp 8708 89
imp 8570 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 4977 8735
imp 8547 8736
imp 8540 8737
imp 8528 8738
imp 8513 8739
all 8740
all 8741
all 8742
all 8743
all 8744
+ 1626 4437
= 8746 605
imp 8745 8747
imp 8509 8748
imp 8494 8749
imp 8479 8750
imp 8464 8751
imp 4855 8752
imp 8449 8753
imp 8436 8754
imp 8424 8755
imp 8408 8756
imp 8330 8757
imp 8288 8758
imp 7602 8759
all 8760
all 8761
= 184 4987
imp 8763 89
all 8764
imp 8765 89
imp 8766 301
all 8767
all 8768
s 4978
* 8770 5
s 8771
= 751 8772
imp 8773 89
all 8774
imp 8775 89
* 1 8772
+ 8777 127
= 17 8778
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8776 8783
imp 8784 89
imp 8785 89
imp 8769 8786
imp 8787 89
imp 8788 89
imp 262 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
= 59 4978
imp 8798 89
all 8799
imp 8800 89
= 1 5093
imp 1117 8802
imp 8801 8803
all 8804
imp 8805 89
imp 8256 8806
imp 8807 89
+ 4978 1
= 8809 51
imp 8810 89
all 8811
imp 8812 89
imp 8813 4494
imp 4500 5054
all 8815
all 8816
imp 8817 4537
imp 8818 89
imp 8819 89
imp 262 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 1262
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
= 247 4978
imp 8834 89
all 8835
imp 8836 89
* 4978 1
= 8838 5
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 1268 8843
imp 8837 8844
imp 8845 89
imp 8833 8846
imp 8847 89
imp 8848 89
imp 4496 8849
imp 8850 89
imp 8851 89
imp 8814 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8808 8857
imp 8808 89
imp 8859 4580
imp 8860 89
imp 8858 8861
imp 8862 89
imp 8863 89
imp 8797 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8813 4580
imp 4632 5054
all 8871
all 8872
imp 8873 4652
imp 8874 89
imp 8875 89
imp 262 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 1262
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8889 8846
imp 8890 89
imp 8891 89
imp 4628 8892
imp 8893 89
imp 8894 89
imp 8870 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8808 8900
imp 8859 4681
imp 8902 89
imp 8901 8903
imp 8904 89
imp 8905 89
imp 8200 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
+ 4987 4982
= 184 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 301
all 8917
all 8918
s 7723
* 8920 5
s 8921
= 751 8922
imp 8923 89
all 8924
imp 8925 89
* 1 8922
+ 8927 127
= 17 8928
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
imp 8926 8933
imp 8934 89
imp 8935 89
imp 8919 8936
imp 8937 89
imp 8938 89
imp 262 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8813 4681
imp 4734 5054
all 8949
all 8950
imp 8951 4754
imp 8952 89
imp 8953 89
imp 262 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 1262
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 8846
imp 8968 89
imp 8969 89
imp 4730 8970
imp 8971 89
imp 8972 89
imp 8948 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8808 8978
imp 8859 4783
imp 8980 89
imp 8979 8981
imp 8982 89
imp 8983 89
imp 8947 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
+ 6906 1
* 51 4445
s 8991
= 8990 8992
imp 8993 89
all 8994
imp 8995 89
* 1 8992
+ 8997 5529
= 4591 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 8996 9003
imp 9004 89
= 8409 7803
imp 9006 89
all 9007
imp 9008 89
+ 7808 5399
= 4425 9010
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 9009 9015
imp 9016 89
+ 7086 1
= 9018 4830
imp 9019 89
all 9020
imp 9021 89
+ 4835 7085
= 142 9023
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 9022 9028
imp 9029 89
* 6723 4445
s 9031
= 317 9032
imp 9033 89
all 9034
imp 9035 89
* 1 9032
+ 9037 0
= 4591 9038
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 9036 9043
imp 9044 89
* 6723 4420
s 9046
= 317 9047
imp 9048 89
all 9049
imp 9050 89
* 1 9047
+ 9052 0
= 4425 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 9051 9058
imp 9059 89
* 6723 127
s 9061
= 317 9062
imp 9063 89
all 9064
imp 9065 89
* 1 9062
+ 9067 0
= 142 9068
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 9066 9073
imp 9074 89
= 7157 6725
imp 9076 89
all 9077
imp 9078 89
+ 6730 5475
= 17 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9079 9085
imp 9086 89
= 1428 4978
imp 9088 89
all 9089
imp 9090 89
* 649 4501
s 9092
= 648 9093
imp 9094 89
all 9095
imp 9096 89
* 1 9093
+ 9098 142
= 5399 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 9097 9104
imp 9105 89
= 751 7908
imp 9107 89
all 9108
imp 9109 89
+ 7913 127
= 5475 9111
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 9110 9116
imp 9117 89
= 7952 0
imp 9119 4980
= 317 6271
imp 9121 89
all 9122
imp 9123 89
= 7 7377
imp 9125 89
all 9126
imp 9127 89
* 6271 776
+ 9129 1
= 9130 1466
imp 9131 89
imp 9128 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9124 9137
imp 9138 89
imp 9120 9139
imp 9140 89
imp 9119 5005
* 6271 605
+ 9143 1
= 9144 1527
imp 9145 89
imp 9128 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 9124 9151
imp 9152 89
imp 9142 9153
imp 9154 89
imp 9119 2795
* 6271 598
+ 9157 1
= 9158 1418
imp 9159 89
imp 9128 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9124 9165
imp 9166 89
imp 9156 9167
imp 9168 89
v n43
* 5 9170
s 9171
+ 9172 1
= 9173 287
imp 9174 89
all 9175
imp 9176 89
+ 292 9171
= 142 9178
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 9177 9183
imp 9184 89
imp 281 9185
imp 5037 9186
all 9187
all 9188
imp 9189 5075
imp 9190 89
imp 9191 89
imp 262 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
= 5092 7331
imp 9201 89
imp 5090 9202
imp 9203 89
= 5099 6225
imp 9205 89
imp 2634 9206
imp 9207 89
+ 7331 6225
= 5105 9209
imp 9210 89
imp 2545 9211
imp 9212 89
* 5125 7609
s 9214
= 5124 9215
imp 9216 89
all 9217
imp 9218 89
* 1 9215
+ 9220 776
= 6306 9221
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 9219 9226
imp 9227 89
= 1405 8043
imp 9229 89
all 9230
imp 9231 89
+ 8048 605
= 4987 9233
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 9232 9238
imp 9239 89
imp 9240 5193
imp 9241 89
imp 9242 89
imp 9228 9243
imp 9244 89
imp 9245 89
imp 5123 9246
imp 9247 89
imp 9248 89
imp 5117 9249
imp 9250 89
imp 9251 89
imp 9213 9252
imp 9253 89
imp 9254 89
imp 9208 9255
imp 9256 89
imp 9257 89
imp 9204 9258
imp 9259 89
imp 9260 89
imp 9200 9261
imp 9262 89
imp 9263 89
imp 9169 9264
imp 9265 89
imp 9266 89
imp 9155 9267
imp 9268 89
imp 9269 89
imp 9141 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 4977 9296
imp 4962 9297
imp 9118 9298
imp 9106 9299
imp 9091 9300
all 9301
all 9302
all 9303
all 9304
all 9305
+ 1788 5132
= 9307 776
imp 9306 9308
imp 9087 9309
imp 9075 9310
imp 9060 9311
imp 9045 9312
imp 4855 9313
imp 9030 9314
imp 9017 9315
imp 9005 9316
imp 8989 9317
imp 8911 9318
imp 8869 9319
imp 8211 9320
all 9321
all 9322
all 9323
= 184 7609
imp 9325 89
all 9326
imp 9327 89
imp 9328 301
all 9329
all 9330
s 4982
* 9332 5
s 9333
= 751 9334
imp 9335 89
all 9336
imp 9337 89
* 1 9334
+ 9339 127
= 17 9340
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 9338 9345
imp 9346 89
imp 9347 89
imp 9331 9348
imp 9349 89
imp 9350 89
imp 262 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
= 59 4982
imp 9360 89
all 9361
imp 9362 89
= 1 4978
imp 1117 9364
imp 9363 9365
all 9366
imp 9367 89
imp 8837 9368
imp 9369 89
+ 4982 1
= 9371 51
imp 9372 89
all 9373
imp 9374 89
= 1429 0
imp 9375 9376
imp 1021 9376
* 5 6217
s 9379
+ 9380 1
= 9381 287
imp 9382 89
all 9383
imp 9384 89
+ 292 9379
= 142 9386
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
imp 9385 9391
imp 9392 89
imp 281 9393
imp 4595 9394
all 9395
all 9396
imp 9397 4615
imp 9398 89
imp 9399 89
imp 262 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9408 1262
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
= 247 4982
imp 9414 89
all 9415
imp 9416 89
* 4982 1
= 9418 5
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 1268 9423
imp 9417 9424
imp 9425 89
imp 9413 9426
imp 9427 89
imp 9428 89
imp 9378 9429
imp 9430 89
imp 9431 89
imp 9377 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9370 9437
imp 9370 89
imp 9439 4494
imp 9440 89
imp 9438 9441
imp 9442 89
imp 9443 89
imp 9359 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9375 4494
imp 4500 9394
all 9451
all 9452
imp 9453 4537
imp 9454 89
imp 9455 89
imp 262 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9464 1262
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 9426
imp 9470 89
imp 9471 89
imp 4496 9472
imp 9473 89
imp 9474 89
imp 9450 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9370 9480
imp 9439 4580
imp 9482 89
imp 9481 9483
imp 9484 89
imp 9485 89
imp 8797 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
+ 7609 4987
= 184 9492
imp 9493 89
all 9494
imp 9495 89
imp 9496 301
all 9497
all 9498
s 8331
* 9500 5
s 9501
= 751 9502
imp 9503 89
all 9504
imp 9505 89
* 1 9502
+ 9507 127
= 17 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9506 9513
imp 9514 89
imp 9515 89
imp 9499 9516
imp 9517 89
imp 9518 89
imp 262 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9375 4580
imp 4632 9394
all 9529
all 9530
imp 9531 4652
imp 9532 89
imp 9533 89
imp 262 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 9542 1262
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 9426
imp 9548 89
imp 9549 89
imp 4628 9550
imp 9551 89
imp 9552 89
imp 9528 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9370 9558
imp 9439 4681
imp 9560 89
imp 9559 9561
imp 9562 89
imp 9563 89
imp 9527 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
+ 7564 1
* 51 4591
s 9571
= 9570 9572
imp 9573 89
all 9574
imp 9575 89
* 1 9572
+ 9577 5100
= 4437 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 9576 9583
imp 9584 89
= 8990 4812
imp 9586 89
all 9587
imp 9588 89
+ 4817 5529
= 4445 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9589 9595
imp 9596 89
+ 7731 1
= 9598 4830
imp 9599 89
all 9600
imp 9601 89
+ 4835 6571
= 142 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 9602 9608
imp 9609 89
* 6814 4591
s 9611
= 317 9612
imp 9613 89
all 9614
imp 9615 89
* 1 9612
+ 9617 0
= 4437 9618
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
imp 9616 9623
imp 9624 89
* 6814 450
s 9626
= 317 9627
imp 9628 89
all 9629
imp 9630 89
* 1 9627
+ 9632 0
= 4445 9633
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 9631 9638
imp 9639 89
* 6814 127
s 9641
= 317 9642
imp 9643 89
all 9644
imp 9645 89
* 1 9642
+ 9647 0
= 142 9648
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 9646 9653
imp 9654 89
= 7801 6816
imp 9656 89
all 9657
imp 9658 89
+ 6821 4501
= 17 9660
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
imp 9659 9665
imp 9666 89
= 1428 4982
imp 9668 89
all 9669
imp 9670 89
* 649 5399
s 9672
= 648 9673
imp 9674 89
all 9675
imp 9676 89
* 1 9673
+ 9678 142
= 5529 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 9677 9684
imp 9685 89
= 4501 4940
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 4938 9691
imp 9692 89
= 6271 0
imp 9694 4980
= 317 7377
imp 9696 89
all 9697
imp 9698 89
= 7 7998
imp 9700 89
all 9701
imp 9702 89
* 7377 776
+ 9704 1
= 9705 1466
imp 9706 89
imp 9703 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9699 9712
imp 9713 89
imp 9695 9714
imp 9715 89
imp 9694 5005
* 7377 605
+ 9718 1
= 9719 1527
imp 9720 89
imp 9703 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9699 9726
imp 9727 89
imp 9717 9728
imp 9729 89
imp 9694 2795
* 7377 598
+ 9732 1
= 9733 1418
imp 9734 89
imp 9703 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9699 9740
imp 9741 89
imp 9731 9742
imp 9743 89
v n44
* 5 9745
s 9746
+ 9747 1
= 9748 287
imp 9749 89
all 9750
imp 9751 89
+ 292 9746
= 142 9753
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
imp 9752 9758
imp 9759 89
imp 281 9760
imp 5037 9761
all 9762
all 9763
imp 9764 5075
imp 9765 89
imp 9766 89
imp 262 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
= 5092 7952
imp 9776 89
imp 5090 9777
imp 9778 89
= 5099 7331
imp 9780 89
imp 2634 9781
imp 9782 89
+ 7952 7331
= 5105 9784
imp 9785 89
imp 2545 9786
imp 9787 89
* 5125 6306
s 9789
= 5124 9790
imp 9791 89
all 9792
imp 9793 89
* 1 9790
+ 9795 776
= 5038 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9794 9801
imp 9802 89
= 7609 5149
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 5147 9808
imp 9809 89
imp 9810 5193
imp 9811 89
imp 9812 89
imp 9803 9813
imp 9814 89
imp 9815 89
imp 5123 9816
imp 9817 89
imp 9818 89
imp 5117 9819
imp 9820 89
imp 9821 89
imp 9788 9822
imp 9823 89
imp 9824 89
imp 9783 9825
imp 9826 89
imp 9827 89
imp 9779 9828
imp 9829 89
imp 9830 89
imp 9775 9831
imp 9832 89
imp 9833 89
imp 9744 9834
imp 9835 89
imp 9836 89
imp 9730 9837
imp 9838 89
imp 9839 89
imp 9716 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 4977 9866
imp 4962 9867
imp 9693 9868
imp 9686 9869
imp 9671 9870
all 9871
all 9872
all 9873
all 9874
all 9875
+ 3320 5475
= 9877 809
imp 9876 9878
imp 9667 9879
imp 9655 9880
imp 9640 9881
imp 9625 9882
imp 4855 9883
imp 9610 9884
imp 9597 9885
imp 9585 9886
imp 9569 9887
imp 9491 9888
imp 9449 9889
imp 8808 9890
all 9891
all 9892
all 9893
all 9894
= 184 6306
imp 9896 89
all 9897
imp 9898 89
imp 9899 301
all 9900
all 9901
s 4987
* 9903 5
s 9904
= 751 9905
imp 9906 89
all 9907
imp 9908 89
* 1 9905
+ 9910 127
= 17 9911
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9909 9916
imp 9917 89
imp 9918 89
imp 9902 9919
imp 9920 89
imp 9921 89
imp 262 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
= 59 4987
imp 9931 89
all 9932
imp 9933 89
= 1 4982
imp 1117 9935
imp 9934 9936
all 9937
imp 9938 89
imp 9417 9939
imp 9940 89
+ 4987 1
= 9942 51
imp 9943 89
all 9944
imp 9945 89
= 1458 0
imp 9946 9947
imp 1021 9947
* 5 6220
s 9950
+ 9951 1
= 9952 287
imp 9953 89
all 9954
imp 9955 89
+ 292 9950
= 142 9957
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9956 9962
imp 9963 89
imp 281 9964
imp 4441 9965
all 9966
all 9967
imp 9968 4462
imp 9969 89
imp 9970 89
imp 262 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
imp 9979 1262
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
= 247 4987
imp 9985 89
all 9986
imp 9987 89
* 4987 1
= 9989 5
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 1268 9994
imp 9988 9995
imp 9996 89
imp 9984 9997
imp 9998 89
imp 9999 89
imp 9949 10000
imp 10001 89
imp 10002 89
imp 9948 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 9941 10008
imp 9941 89
imp 10010 9376
imp 10011 89
imp 10009 10012
imp 10013 89
imp 10014 89
imp 9930 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 9946 9376
imp 4595 9965
all 10022
all 10023
imp 10024 4615
imp 10025 89
imp 10026 89
imp 262 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
imp 10035 1262
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 9997
imp 10041 89
imp 10042 89
imp 9378 10043
imp 10044 89
imp 10045 89
imp 10021 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 9941 10051
imp 10010 4494
imp 10053 89
imp 10052 10054
imp 10055 89
imp 10056 89
imp 9359 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
+ 6306 7609
= 184 10063
imp 10064 89
all 10065
imp 10066 89
imp 10067 301
all 10068
all 10069
s 8912
* 10071 5
s 10072
= 751 10073
imp 10074 89
all 10075
imp 10076 89
* 1 10073
+ 10078 127
= 17 10079
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 10077 10084
imp 10085 89
imp 10086 89
imp 10070 10087
imp 10088 89
imp 10089 89
imp 262 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 9946 4494
imp 4500 9965
all 10100
all 10101
imp 10102 4537
imp 10103 89
imp 10104 89
imp 262 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10113 1262
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10118 9997
imp 10119 89
imp 10120 89
imp 4496 10121
imp 10122 89
imp 10123 89
imp 10099 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 9941 10129
imp 10010 4580
imp 10131 89
imp 10130 10132
imp 10133 89
imp 10134 89
imp 10098 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
+ 8173 1
* 51 4437
s 10142
= 10141 10143
imp 10144 89
all 10145
imp 10146 89
* 1 10143
+ 10148 5093
= 5132 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 10147 10154
imp 10155 89
= 9570 4812
imp 10157 89
all 10158
imp 10159 89
+ 4817 5100
= 598 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10160 10166
imp 10167 89
+ 8339 1
= 10169 4830
imp 10170 89
all 10171
imp 10172 89
+ 4835 5106
= 142 10174
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 10173 10179
imp 10180 89
* 6906 4437
s 10182
= 317 10183
imp 10184 89
all 10185
imp 10186 89
* 1 10183
+ 10188 0
= 5132 10189
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 10187 10194
imp 10195 89
* 6906 450
s 10197
= 317 10198
imp 10199 89
all 10200
imp 10201 89
* 1 10198
+ 10203 0
= 598 10204
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 10202 10209
imp 10210 89
* 6906 127
s 10212
= 317 10213
imp 10214 89
all 10215
imp 10216 89
* 1 10213
+ 10218 0
= 142 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10217 10224
imp 10225 89
= 8409 6908
imp 10227 89
all 10228
imp 10229 89
+ 6913 5399
= 17 10231
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
imp 10230 10236
imp 10237 89
= 1428 4987
imp 10239 89
all 10240
imp 10241 89
* 649 5529
s 10243
= 648 10244
imp 10245 89
all 10246
imp 10247 89
* 1 10244
+ 10249 142
= 5100 10250
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
imp 10248 10255
imp 10256 89
= 7377 0
imp 10258 4980
= 317 7998
imp 10260 89
all 10261
imp 10262 89
= 7 8599
imp 10264 89
all 10265
imp 10266 89
* 7998 776
+ 10268 1
= 10269 1466
imp 10270 89
imp 10267 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10263 10276
imp 10277 89
imp 10259 10278
imp 10279 89
imp 10258 5005
* 7998 605
+ 10282 1
= 10283 1527
imp 10284 89
imp 10267 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10263 10290
imp 10291 89
imp 10281 10292
imp 10293 89
imp 10258 2795
* 7998 598
+ 10296 1
= 10297 1418
imp 10298 89
imp 10267 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10263 10304
imp 10305 89
imp 10295 10306
imp 10307 89
v n45
* 5 10309
s 10310
+ 10311 1
= 10312 287
imp 10313 89
all 10314
imp 10315 89
+ 292 10310
= 142 10317
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
imp 10316 10322
imp 10323 89
imp 281 10324
imp 5037 10325
all 10326
all 10327
imp 10328 5075
imp 10329 89
imp 10330 89
imp 262 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
= 5092 6271
imp 10340 89
imp 5090 10341
imp 10342 89
= 5099 7952
imp 10344 89
imp 2634 10345
imp 10346 89
+ 6271 7952
= 5105 10348
imp 10349 89
imp 2545 10350
imp 10351 89
* 5125 5038
s 10353
= 5124 10354
imp 10355 89
all 10356
imp 10357 89
* 1 10354
+ 10359 776
= 6217 10360
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
imp 10358 10365
imp 10366 89
imp 10367 5196
imp 10368 89
imp 10369 89
imp 5123 10370
imp 10371 89
imp 10372 89
imp 5117 10373
imp 10374 89
imp 10375 89
imp 10352 10376
imp 10377 89
imp 10378 89
imp 10347 10379
imp 10380 89
imp 10381 89
imp 10343 10382
imp 10383 89
imp 10384 89
imp 10339 10385
imp 10386 89
imp 10387 89
imp 10308 10388
imp 10389 89
imp 10390 89
imp 10294 10391
imp 10392 89
imp 10393 89
imp 10280 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 4977 10420
imp 4962 10421
imp 4947 10422
imp 10257 10423
imp 10242 10424
all 10425
all 10426
all 10427
all 10428
all 10429
+ 1636 4501
= 10431 1418
imp 10430 10432
imp 10238 10433
imp 10226 10434
imp 10211 10435
imp 10196 10436
imp 4855 10437
imp 10181 10438
imp 10168 10439
imp 10156 10440
imp 10140 10441
imp 10062 10442
imp 10020 10443
imp 9370 10444
all 10445
all 10446
all 10447
all 10448
all 10449
= 184 5038
imp 10451 89
all 10452
imp 10453 89
imp 10454 301
all 10455
all 10456
s 7609
* 10458 5
s 10459
= 751 10460
imp 10461 89
all 10462
imp 10463 89
* 1 10460
+ 10465 127
= 17 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10464 10471
imp 10472 89
imp 10473 89
imp 10457 10474
imp 10475 89
imp 10476 89
imp 262 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
= 59 7609
imp 10486 89
all 10487
imp 10488 89
= 1 4987
imp 1117 10490
imp 10489 10491
all 10492
imp 10493 89
imp 9988 10494
imp 10495 89
+ 7609 1
= 10497 51
imp 10498 89
all 10499
imp 10500 89
= 1420 0
imp 10501 10502
imp 1021 10502
* 5 6225
s 10505
+ 10506 1
= 10507 287
imp 10508 89
all 10509
imp 10510 89
+ 292 10505
= 142 10512
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
imp 10511 10517
imp 10518 89
imp 281 10519
imp 5338 10520
all 10521
all 10522
imp 10523 5358
imp 10524 89
imp 10525 89
imp 262 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 10534 1262
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
= 247 7609
imp 10540 89
all 10541
imp 10542 89
* 7609 1
= 10544 5
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 1268 10549
imp 10543 10550
imp 10551 89
imp 10539 10552
imp 10553 89
imp 10554 89
imp 10504 10555
imp 10556 89
imp 10557 89
imp 10503 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10496 10563
imp 10496 89
imp 10565 9947
imp 10566 89
imp 10564 10567
imp 10568 89
imp 10569 89
imp 10485 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 10501 9947
imp 4441 10520
all 10577
all 10578
imp 10579 4462
imp 10580 89
imp 10581 89
imp 262 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10590 1262
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 10552
imp 10596 89
imp 10597 89
imp 9949 10598
imp 10599 89
imp 10600 89
imp 10576 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 10496 10606
imp 10565 9376
imp 10608 89
imp 10607 10609
imp 10610 89
imp 10611 89
imp 9930 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
= 184 6311
imp 10618 89
all 10619
imp 10620 89
imp 10621 301
all 10622
all 10623
s 9492
* 10625 5
s 10626
= 751 10627
imp 10628 89
all 10629
imp 10630 89
* 1 10627
+ 10632 127
= 17 10633
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 10631 10638
imp 10639 89
imp 10640 89
imp 10624 10641
imp 10642 89
imp 10643 89
imp 262 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10501 9376
imp 4595 10520
all 10654
all 10655
imp 10656 4615
imp 10657 89
imp 10658 89
imp 262 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 1262
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 10552
imp 10673 89
imp 10674 89
imp 9378 10675
imp 10676 89
imp 10677 89
imp 10653 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10496 10683
imp 10565 4494
imp 10685 89
imp 10684 10686
imp 10687 89
imp 10688 89
imp 10652 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
+ 8770 1
= 10695 4796
imp 10696 89
all 10697
imp 10698 89
+ 4801 4978
= 5475 10700
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
imp 10699 10705
imp 10706 89
= 10141 4812
imp 10708 89
all 10709
imp 10710 89
+ 4817 5093
= 598 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 10711 10717
imp 10718 89
+ 8920 1
= 10720 4830
imp 10721 89
all 10722
imp 10723 89
+ 4835 7723
= 142 10725
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 10724 10730
imp 10731 89
* 7564 605
s 10733
= 317 10734
imp 10735 89
all 10736
imp 10737 89
* 1 10734
+ 10739 0
= 5475 10740
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
imp 10738 10745
imp 10746 89
* 7564 450
s 10748
= 317 10749
imp 10750 89
all 10751
imp 10752 89
* 1 10749
+ 10754 0
= 598 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10753 10760
imp 10761 89
* 7564 127
s 10763
= 317 10764
imp 10765 89
all 10766
imp 10767 89
* 1 10764
+ 10769 0
= 142 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 10768 10775
imp 10776 89
= 8990 7566
imp 10778 89
all 10779
imp 10780 89
+ 7571 5529
= 17 10782
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
imp 10781 10787
imp 10788 89
= 1428 7609
imp 10790 89
all 10791
imp 10792 89
= 5093 4925
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 4923 10798
imp 10799 89
= 7998 0
imp 10801 4980
= 317 8599
imp 10803 89
all 10804
imp 10805 89
= 7 9170
imp 10807 89
all 10808
imp 10809 89
* 8599 776
+ 10811 1
= 10812 1466
imp 10813 89
imp 10810 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 10806 10819
imp 10820 89
imp 10802 10821
imp 10822 89
imp 10801 5005
* 8599 605
+ 10825 1
= 10826 1527
imp 10827 89
imp 10810 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10806 10833
imp 10834 89
imp 10824 10835
imp 10836 89
imp 10801 2795
* 8599 598
+ 10839 1
= 10840 1418
imp 10841 89
imp 10810 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10806 10847
imp 10848 89
imp 10838 10849
imp 10850 89
v n46
* 5 10852
s 10853
+ 10854 1
= 10855 287
imp 10856 89
all 10857
imp 10858 89
+ 292 10853
= 142 10860
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
imp 10859 10865
imp 10866 89
imp 281 10867
imp 5037 10868
all 10869
all 10870
imp 10871 5075
imp 10872 89
imp 10873 89
imp 262 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
= 5092 7377
imp 10883 89
imp 5090 10884
imp 10885 89
= 5099 6271
imp 10887 89
imp 2634 10888
imp 10889 89
+ 7377 6271
= 5105 10891
imp 10892 89
imp 2545 10893
imp 10894 89
= 6220 5134
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 5131 10900
imp 10901 89
imp 10902 5196
imp 10903 89
imp 10904 89
imp 5123 10905
imp 10906 89
imp 10907 89
imp 5117 10908
imp 10909 89
imp 10910 89
imp 10895 10911
imp 10912 89
imp 10913 89
imp 10890 10914
imp 10915 89
imp 10916 89
imp 10886 10917
imp 10918 89
imp 10919 89
imp 10882 10920
imp 10921 89
imp 10922 89
imp 10851 10923
imp 10924 89
imp 10925 89
imp 10837 10926
imp 10927 89
imp 10928 89
imp 10823 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 4977 10955
imp 4962 10956
imp 4947 10957
imp 10800 10958
imp 10793 10959
all 10960
all 10961
all 10962
all 10963
all 10964
+ 1429 1466
+ 10966 5399
= 10967 1527
imp 10965 10968
imp 10789 10969
imp 10777 10970
imp 10762 10971
imp 10747 10972
imp 4855 10973
imp 10732 10974
imp 10719 10975
imp 10707 10976
imp 10694 10977
imp 10617 10978
imp 10575 10979
imp 9941 10980
all 10981
all 10982
all 10983
all 10984
all 10985
all 10986
= 184 6217
imp 10988 89
all 10989
imp 10990 89
imp 10991 301
all 10992
all 10993
s 6306
* 10995 5
s 10996
= 751 10997
imp 10998 89
all 10999
imp 11000 89
* 1 10997
+ 11002 127
= 17 11003
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 11001 11008
imp 11009 89
imp 11010 89
imp 10994 11011
imp 11012 89
imp 11013 89
imp 262 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
= 59 6306
imp 11023 89
all 11024
imp 11025 89
= 1 7609
imp 1117 11027
imp 11026 11028
all 11029
imp 11030 89
imp 10543 11031
imp 11032 89
+ 6306 1
= 11034 51
imp 11035 89
all 11036
imp 11037 89
= 4420 0
imp 11038 11039
imp 1021 11039
* 5 7331
s 11042
+ 11043 1
= 11044 287
imp 11045 89
all 11046
imp 11047 89
+ 292 11042
= 142 11049
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
imp 11048 11054
imp 11055 89
imp 281 11056
imp 5654 11057
all 11058
all 11059
imp 11060 5674
imp 11061 89
imp 11062 89
imp 262 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 11071 1262
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
= 247 6306
imp 11077 89
all 11078
imp 11079 89
* 6306 1
= 11081 5
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
imp 1268 11086
imp 11080 11087
imp 11088 89
imp 11076 11089
imp 11090 89
imp 11091 89
imp 11041 11092
imp 11093 89
imp 11094 89
imp 11040 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11033 11100
imp 11033 89
imp 11102 10502
imp 11103 89
imp 11101 11104
imp 11105 89
imp 11106 89
imp 11022 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11038 10502
imp 5338 11057
all 11114
all 11115
imp 11116 5358
imp 11117 89
imp 11118 89
imp 262 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 11127 1262
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11132 11089
imp 11133 89
imp 11134 89
imp 10504 11135
imp 11136 89
imp 11137 89
imp 11113 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11033 11143
imp 11102 9947
imp 11145 89
imp 11144 11146
imp 11147 89
imp 11148 89
imp 10485 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
= 184 7416
imp 11155 89
all 11156
imp 11157 89
imp 11158 301
all 11159
all 11160
s 10063
* 11162 5
s 11163
= 751 11164
imp 11165 89
all 11166
imp 11167 89
* 1 11164
+ 11169 127
= 17 11170
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
imp 11168 11175
imp 11176 89
imp 11177 89
imp 11161 11178
imp 11179 89
imp 11180 89
imp 262 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11038 9947
imp 4441 11057
all 11191
all 11192
imp 11193 4462
imp 11194 89
imp 11195 89
imp 262 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11204 1262
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 11089
imp 11210 89
imp 11211 89
imp 9949 11212
imp 11213 89
imp 11214 89
imp 11190 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 11033 11220
imp 11102 9376
imp 11222 89
imp 11221 11223
imp 11224 89
imp 11225 89
imp 11189 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
+ 9332 1
= 11232 4796
imp 11233 89
all 11234
imp 11235 89
+ 4801 4982
= 776 11237
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 11236 11242
imp 11243 89
= 10695 4812
imp 11245 89
all 11246
imp 11247 89
+ 4817 4978
= 598 11249
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
imp 11248 11254
imp 11255 89
+ 9500 1
= 11257 4830
imp 11258 89
all 11259
imp 11260 89
+ 4835 8331
= 142 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 11261 11267
imp 11268 89
* 8173 605
s 11270
= 317 11271
imp 11272 89
all 11273
imp 11274 89
* 1 11271
+ 11276 0
= 776 11277
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
imp 11275 11282
imp 11283 89
* 8173 450
s 11285
= 317 11286
imp 11287 89
all 11288
imp 11289 89
* 1 11286
+ 11291 0
= 598 11292
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 11290 11297
imp 11298 89
* 8173 127
s 11300
= 317 11301
imp 11302 89
all 11303
imp 11304 89
* 1 11301
+ 11306 0
= 142 11307
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 11305 11312
imp 11313 89
= 9570 8175
imp 11315 89
all 11316
imp 11317 89
+ 8180 5100
= 17 11319
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
imp 11318 11324
imp 11325 89
= 1428 6306
imp 11327 89
all 11328
imp 11329 89
= 8599 0
imp 11331 4980
= 317 9170
imp 11333 89
all 11334
imp 11335 89
= 7 9745
imp 11337 89
all 11338
imp 11339 89
* 9170 776
+ 11341 1
= 11342 1466
imp 11343 89
imp 11340 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11336 11349
imp 11350 89
imp 11332 11351
imp 11352 89
imp 11331 5005
* 9170 605
+ 11355 1
= 11356 1527
imp 11357 89
imp 11340 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11336 11363
imp 11364 89
imp 11354 11365
imp 11366 89
imp 11331 2795
* 9170 598
+ 11369 1
= 11370 1418
imp 11371 89
imp 11340 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
imp 11336 11377
imp 11378 89
imp 11368 11379
imp 11380 89
v n47
* 5 11382
s 11383
+ 11384 1
= 11385 287
imp 11386 89
all 11387
imp 11388 89
+ 292 11383
= 142 11390
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 11389 11395
imp 11396 89
imp 281 11397
imp 5037 11398
all 11399
all 11400
imp 11401 5075
imp 11402 89
imp 11403 89
imp 262 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
= 5092 7998
imp 11413 89
imp 5090 11414
imp 11415 89
= 5099 7377
imp 11417 89
imp 2634 11418
imp 11419 89
+ 7998 7377
= 5105 11421
imp 11422 89
imp 2545 11423
imp 11424 89
imp 11425 5205
imp 11426 89
imp 11427 89
imp 11420 11428
imp 11429 89
imp 11430 89
imp 11416 11431
imp 11432 89
imp 11433 89
imp 11412 11434
imp 11435 89
imp 11436 89
imp 11381 11437
imp 11438 89
imp 11439 89
imp 11367 11440
imp 11441 89
imp 11442 89
imp 11353 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 4977 11469
imp 4962 11470
imp 4947 11471
imp 4932 11472
imp 11330 11473
all 11474
all 11475
all 11476
all 11477
all 11478
+ 1628 5529
= 11480 1466
imp 11479 11481
imp 11326 11482
imp 11314 11483
imp 11299 11484
imp 11284 11485
imp 4855 11486
imp 11269 11487
imp 11256 11488
imp 11244 11489
imp 11231 11490
imp 11154 11491
imp 11112 11492
imp 10496 11493
all 11494
all 11495
all 11496
all 11497
all 11498
all 11499
all 11500
= 184 6220
imp 11502 89
all 11503
imp 11504 89
imp 11505 301
all 11506
all 11507
s 5038
* 11509 5
s 11510
= 751 11511
imp 11512 89
all 11513
imp 11514 89
* 1 11511
+ 11516 127
= 17 11517
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 11515 11522
imp 11523 89
imp 11524 89
imp 11508 11525
imp 11526 89
imp 11527 89
imp 262 11528
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
= 59 5038
imp 11537 89
all 11538
imp 11539 89
= 1 6306
imp 1117 11541
imp 11540 11542
all 11543
imp 11544 89
imp 11080 11545
imp 11546 89
+ 5038 1
= 11548 51
imp 11549 89
all 11550
imp 11551 89
= 4425 0
imp 11552 11553
imp 1021 11553
= 184 4501
imp 11556 89
all 11557
imp 11558 89
* 5 7952
s 11560
+ 11561 1
= 11562 287
imp 11563 89
all 11564
imp 11565 89
+ 292 11560
= 142 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11566 11572
imp 11573 89
imp 281 11574
imp 11559 11575
all 11576
all 11577
= 751 7889
imp 11579 89
all 11580
imp 11581 89
+ 7894 127
= 17 11583
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 11582 11588
imp 11589 89
imp 11590 89
imp 11578 11591
imp 11592 89
imp 11593 89
imp 262 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 11602 1262
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
= 247 5038
imp 11608 89
all 11609
imp 11610 89
* 5038 1
= 11612 5
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 1268 11617
imp 11611 11618
imp 11619 89
imp 11607 11620
imp 11621 89
imp 11622 89
imp 11555 11623
imp 11624 89
imp 11625 89
imp 11554 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11547 11631
imp 11547 89
imp 11633 11039
imp 11634 89
imp 11632 11635
imp 11636 89
imp 11637 89
imp 11536 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11552 11039
imp 5654 11575
all 11645
all 11646
imp 11647 5674
imp 11648 89
imp 11649 89
imp 262 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 1262
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11663 11620
imp 11664 89
imp 11665 89
imp 11041 11666
imp 11667 89
imp 11668 89
imp 11644 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11547 11674
imp 11633 10502
imp 11676 89
imp 11675 11677
imp 11678 89
imp 11679 89
imp 11022 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
= 184 8037
imp 11686 89
all 11687
imp 11688 89
imp 11689 301
all 11690
all 11691
s 6311
* 11693 5
s 11694
= 751 11695
imp 11696 89
all 11697
imp 11698 89
* 1 11695
+ 11700 127
= 17 11701
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
imp 11699 11706
imp 11707 89
imp 11708 89
imp 11692 11709
imp 11710 89
imp 11711 89
imp 262 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11552 4681
imp 4734 11575
all 11722
all 11723
imp 11724 4754
imp 11725 89
imp 11726 89
imp 262 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11735 1262
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 11620
imp 11741 89
imp 11742 89
imp 4730 11743
imp 11744 89
imp 11745 89
imp 11721 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 11547 11751
imp 11633 4783
imp 11753 89
imp 11752 11754
imp 11755 89
imp 11756 89
imp 11720 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
+ 9903 1
= 11763 4796
imp 11764 89
all 11765
imp 11766 89
+ 4801 4987
= 776 11768
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
imp 11767 11773
imp 11774 89
= 11232 4812
imp 11776 89
all 11777
imp 11778 89
+ 4817 4982
= 598 11780
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 11779 11785
imp 11786 89
+ 10071 1
= 11788 4830
imp 11789 89
all 11790
imp 11791 89
+ 4835 8912
= 142 11793
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
imp 11792 11798
imp 11799 89
* 8770 605
s 11801
= 317 11802
imp 11803 89
all 11804
imp 11805 89
* 1 11802
+ 11807 0
= 776 11808
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
imp 11806 11813
imp 11814 89
* 8770 450
s 11816
= 317 11817
imp 11818 89
all 11819
imp 11820 89
* 1 11817
+ 11822 0
= 598 11823
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
imp 11821 11828
imp 11829 89
* 8770 127
s 11831
= 317 11832
imp 11833 89
all 11834
imp 11835 89
* 1 11832
+ 11837 0
= 142 11838
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 11836 11843
imp 11844 89
= 10141 8772
imp 11846 89
all 11847
imp 11848 89
+ 8777 5093
= 17 11850
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
imp 11849 11855
imp 11856 89
= 1428 5038
imp 11858 89
all 11859
imp 11860 89
= 9170 0
imp 11862 4980
= 317 9745
imp 11864 89
all 11865
imp 11866 89
= 7 10309
imp 11868 89
all 11869
imp 11870 89
* 9745 776
+ 11872 1
= 11873 1466
imp 11874 89
imp 11871 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 11867 11880
imp 11881 89
imp 11863 11882
imp 11883 89
imp 11862 5005
* 9745 605
+ 11886 1
= 11887 1527
imp 11888 89
imp 11871 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11867 11894
imp 11895 89
imp 11885 11896
imp 11897 89
imp 11862 2795
* 9745 598
+ 11900 1
= 11901 1418
imp 11902 89
imp 11871 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11867 11908
imp 11909 89
imp 11899 11910
imp 11911 89
v n48
* 5 11913
s 11914
+ 11915 1
= 11916 287
imp 11917 89
all 11918
imp 11919 89
+ 292 11914
= 142 11921
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 11920 11926
imp 11927 89
imp 281 11928
imp 5037 11929
all 11930
all 11931
imp 11932 5075
imp 11933 89
imp 11934 89
imp 262 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
= 5092 8599
imp 11944 89
imp 5090 11945
imp 11946 89
= 5099 7998
imp 11948 89
imp 2634 11949
imp 11950 89
+ 8599 7998
= 5105 11952
imp 11953 89
imp 2545 11954
imp 11955 89
imp 11956 5205
imp 11957 89
imp 11958 89
imp 11951 11959
imp 11960 89
imp 11961 89
imp 11947 11962
imp 11963 89
imp 11964 89
imp 11943 11965
imp 11966 89
imp 11967 89
imp 11912 11968
imp 11969 89
imp 11970 89
imp 11898 11971
imp 11972 89
imp 11973 89
imp 11884 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
all 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 4977 12000
imp 4962 12001
imp 4947 12002
imp 4932 12003
imp 11861 12004
all 12005
all 12006
all 12007
all 12008
all 12009
+ 4826 5100
= 12011 776
imp 12010 12012
imp 11857 12013
imp 11845 12014
imp 11830 12015
imp 11815 12016
imp 4855 12017
imp 11800 12018
imp 11787 12019
imp 11775 12020
imp 11762 12021
imp 11685 12022
imp 11643 12023
imp 11033 12024
all 12025
all 12026
all 12027
all 12028
all 12029
all 12030
all 12031
all 12032
= 184 6225
imp 12034 89
all 12035
imp 12036 89
imp 12037 301
all 12038
all 12039
s 6217
* 12041 5
s 12042
= 751 12043
imp 12044 89
all 12045
imp 12046 89
* 1 12043
+ 12048 127
= 17 12049
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
imp 12047 12054
imp 12055 89
imp 12056 89
imp 12040 12057
imp 12058 89
imp 12059 89
imp 262 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
= 59 6217
imp 12069 89
all 12070
imp 12071 89
= 1 5038
imp 1117 12073
imp 12072 12074
all 12075
imp 12076 89
imp 11611 12077
imp 12078 89
+ 6217 1
= 12080 51
imp 12081 89
all 12082
imp 12083 89
= 4445 0
imp 12084 12085
imp 1021 12085
= 184 5399
imp 12088 89
all 12089
imp 12090 89
imp 12091 6287
all 12092
all 12093
= 751 8496
imp 12095 89
all 12096
imp 12097 89
+ 8501 127
= 17 12099
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
imp 12098 12104
imp 12105 89
imp 12106 89
imp 12094 12107
imp 12108 89
imp 12109 89
imp 262 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
imp 12118 1262
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
= 247 6217
imp 12124 89
all 12125
imp 12126 89
* 6217 1
= 12128 5
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 1268 12133
imp 12127 12134
imp 12135 89
imp 12123 12136
imp 12137 89
imp 12138 89
imp 12087 12139
imp 12140 89
imp 12141 89
imp 12086 12142
imp 12143 89
imp 12144 89
all 12145
imp 12146 89
imp 12079 12147
imp 12079 89
imp 12149 11553
imp 12150 89
imp 12148 12151
imp 12152 89
imp 12153 89
imp 12068 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 12084 4580
imp 4632 6287
all 12161
all 12162
imp 12163 4652
imp 12164 89
imp 12165 89
imp 262 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 12174 1262
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12179 12136
imp 12180 89
imp 12181 89
imp 4628 12182
imp 12183 89
imp 12184 89
imp 12160 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12079 12190
imp 12149 4681
imp 12192 89
imp 12191 12193
imp 12194 89
imp 12195 89
imp 11536 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
= 184 8638
imp 12202 89
all 12203
imp 12204 89
imp 12205 301
all 12206
all 12207
s 7416
* 12209 5
s 12210
= 751 12211
imp 12212 89
all 12213
imp 12214 89
* 1 12211
+ 12216 127
= 17 12217
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 12215 12222
imp 12223 89
imp 12224 89
imp 12208 12225
imp 12226 89
imp 12227 89
imp 262 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 12084 4681
imp 4734 6287
all 12238
all 12239
imp 12240 4754
imp 12241 89
imp 12242 89
imp 262 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12251 1262
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 12256 12136
imp 12257 89
imp 12258 89
imp 4730 12259
imp 12260 89
imp 12261 89
imp 12237 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 12079 12267
imp 12149 4783
imp 12269 89
imp 12268 12270
imp 12271 89
imp 12272 89
imp 12236 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
+ 10458 1
= 12279 4796
imp 12280 89
all 12281
imp 12282 89
+ 4801 7609
= 776 12284
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
imp 12283 12289
imp 12290 89
= 11763 4812
imp 12292 89
all 12293
imp 12294 89
+ 4817 4987
= 598 12296
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
imp 12295 12301
imp 12302 89
+ 10625 1
= 12304 4830
imp 12305 89
all 12306
imp 12307 89
+ 4835 9492
= 142 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 12308 12314
imp 12315 89
* 9332 605
s 12317
= 317 12318
imp 12319 89
all 12320
imp 12321 89
* 1 12318
+ 12323 0
= 776 12324
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 12322 12329
imp 12330 89
* 9332 450
s 12332
= 317 12333
imp 12334 89
all 12335
imp 12336 89
* 1 12333
+ 12338 0
= 598 12339
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 12337 12344
imp 12345 89
* 9332 127
s 12347
= 317 12348
imp 12349 89
all 12350
imp 12351 89
* 1 12348
+ 12353 0
= 142 12354
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
imp 12352 12359
imp 12360 89
= 10695 9334
imp 12362 89
all 12363
imp 12364 89
+ 9339 4978
= 17 12366
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
imp 12365 12371
imp 12372 89
= 1428 6217
imp 12374 89
all 12375
imp 12376 89
= 9745 0
imp 12378 4980
= 317 10309
imp 12380 89
all 12381
imp 12382 89
= 7 10852
imp 12384 89
all 12385
imp 12386 89
* 10309 776
+ 12388 1
= 12389 1466
imp 12390 89
imp 12387 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12383 12396
imp 12397 89
imp 12379 12398
imp 12399 89
imp 12378 5005
* 10309 605
+ 12402 1
= 12403 1527
imp 12404 89
imp 12387 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12383 12410
imp 12411 89
imp 12401 12412
imp 12413 89
imp 12378 2795
* 10309 598
+ 12416 1
= 12417 1418
imp 12418 89
imp 12387 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12383 12424
imp 12425 89
imp 12415 12426
imp 12427 89
v n49
* 5 12429
s 12430
+ 12431 1
= 12432 287
imp 12433 89
all 12434
imp 12435 89
+ 292 12430
= 142 12437
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
imp 12436 12442
imp 12443 89
imp 281 12444
imp 5037 12445
all 12446
all 12447
imp 12448 5075
imp 12449 89
imp 12450 89
imp 262 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
= 5092 9170
imp 12460 89
imp 5090 12461
imp 12462 89
= 5099 8599
imp 12464 89
imp 2634 12465
imp 12466 89
+ 9170 8599
= 5105 12468
imp 12469 89
imp 2545 12470
imp 12471 89
imp 12472 5205
imp 12473 89
imp 12474 89
imp 12467 12475
imp 12476 89
imp 12477 89
imp 12463 12478
imp 12479 89
imp 12480 89
imp 12459 12481
imp 12482 89
imp 12483 89
imp 12428 12484
imp 12485 89
imp 12486 89
imp 12414 12487
imp 12488 89
imp 12489 89
imp 12400 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 4977 12516
imp 4962 12517
imp 4947 12518
imp 4932 12519
imp 12377 12520
all 12521
all 12522
all 12523
all 12524
all 12525
+ 4420 809
+ 12527 5093
= 12528 776
imp 12526 12529
imp 12373 12530
imp 12361 12531
imp 12346 12532
imp 12331 12533
imp 4855 12534
imp 12316 12535
imp 12303 12536
imp 12291 12537
imp 12278 12538
imp 12201 12539
imp 12159 12540
imp 11547 12541
all 12542
all 12543
all 12544
all 12545
all 12546
all 12547
all 12548
all 12549
all 12550
= 184 7331
imp 12552 89
all 12553
imp 12554 89
imp 12555 301
all 12556
all 12557
s 6220
* 12559 5
s 12560
= 751 12561
imp 12562 89
all 12563
imp 12564 89
* 1 12561
+ 12566 127
= 17 12567
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
imp 12565 12572
imp 12573 89
imp 12574 89
imp 12558 12575
imp 12576 89
imp 12577 89
imp 262 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
= 59 6220
imp 12587 89
all 12588
imp 12589 89
= 1 6217
imp 1117 12591
imp 12590 12592
all 12593
imp 12594 89
imp 12127 12595
imp 12596 89
+ 6220 1
= 12598 51
imp 12599 89
all 12600
imp 12601 89
imp 12602 4494
imp 4500 7393
all 12604
all 12605
imp 12606 4537
imp 12607 89
imp 12608 89
imp 262 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 12617 1262
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
= 247 6220
imp 12623 89
all 12624
imp 12625 89
* 6220 1
= 12627 5
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
imp 1268 12632
imp 12626 12633
imp 12634 89
imp 12622 12635
imp 12636 89
imp 12637 89
imp 4496 12638
imp 12639 89
imp 12640 89
imp 12603 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12597 12646
imp 12597 89
imp 12648 4580
imp 12649 89
imp 12647 12650
imp 12651 89
imp 12652 89
imp 12586 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12602 4580
imp 4632 7393
all 12660
all 12661
imp 12662 4652
imp 12663 89
imp 12664 89
imp 262 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12673 1262
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 12635
imp 12679 89
imp 12680 89
imp 4628 12681
imp 12682 89
imp 12683 89
imp 12659 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 12597 12689
imp 12648 4681
imp 12691 89
imp 12690 12692
imp 12693 89
imp 12694 89
imp 12068 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
= 184 9209
imp 12701 89
all 12702
imp 12703 89
imp 12704 301
all 12705
all 12706
s 8037
* 12708 5
s 12709
= 751 12710
imp 12711 89
all 12712
imp 12713 89
* 1 12710
+ 12715 127
= 17 12716
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
imp 12714 12721
imp 12722 89
imp 12723 89
imp 12707 12724
imp 12725 89
imp 12726 89
imp 262 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12602 4681
imp 4734 7393
all 12737
all 12738
imp 12739 4754
imp 12740 89
imp 12741 89
imp 262 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12750 1262
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12755 12635
imp 12756 89
imp 12757 89
imp 4730 12758
imp 12759 89
imp 12760 89
imp 12736 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 12597 12766
imp 12648 4783
imp 12768 89
imp 12767 12769
imp 12770 89
imp 12771 89
imp 12735 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
+ 10995 1
= 12778 4796
imp 12779 89
all 12780
imp 12781 89
+ 4801 6306
= 776 12783
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
imp 12782 12788
imp 12789 89
= 12279 4812
imp 12791 89
all 12792
imp 12793 89
+ 4817 7609
= 598 12795
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 12794 12800
imp 12801 89
+ 11162 1
= 12803 4830
imp 12804 89
all 12805
imp 12806 89
+ 4835 10063
= 142 12808
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
imp 12807 12813
imp 12814 89
* 9903 605
s 12816
= 317 12817
imp 12818 89
all 12819
imp 12820 89
* 1 12817
+ 12822 0
= 776 12823
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
imp 12821 12828
imp 12829 89
* 9903 450
s 12831
= 317 12832
imp 12833 89
all 12834
imp 12835 89
* 1 12832
+ 12837 0
= 598 12838
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
imp 12836 12843
imp 12844 89
* 9903 127
s 12846
= 317 12847
imp 12848 89
all 12849
imp 12850 89
* 1 12847
+ 12852 0
= 142 12853
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
imp 12851 12858
imp 12859 89
= 11232 9905
imp 12861 89
all 12862
imp 12863 89
+ 9910 4982
= 17 12865
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 12864 12870
imp 12871 89
= 1428 6220
imp 12873 89
all 12874
imp 12875 89
= 10309 0
imp 12877 4980
= 317 10852
imp 12879 89
all 12880
imp 12881 89
= 7 11382
imp 12883 89
all 12884
imp 12885 89
* 10852 776
+ 12887 1
= 12888 1466
imp 12889 89
imp 12886 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12882 12895
imp 12896 89
imp 12878 12897
imp 12898 89
imp 12877 5005
* 10852 605
+ 12901 1
= 12902 1527
imp 12903 89
imp 12886 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12882 12909
imp 12910 89
imp 12900 12911
imp 12912 89
imp 12877 2795
* 10852 598
+ 12915 1
= 12916 1418
imp 12917 89
imp 12886 12918
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 12882 12923
imp 12924 89
imp 12914 12925
imp 12926 89
v n50
* 5 12928
s 12929
+ 12930 1
= 12931 287
imp 12932 89
all 12933
imp 12934 89
+ 292 12929
= 142 12936
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
imp 12935 12941
imp 12942 89
imp 281 12943
imp 5037 12944
all 12945
all 12946
imp 12947 5075
imp 12948 89
imp 12949 89
imp 262 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
= 5092 9745
imp 12959 89
imp 5090 12960
imp 12961 89
= 5099 9170
imp 12963 89
imp 2634 12964
imp 12965 89
+ 9745 9170
= 5105 12967
imp 12968 89
imp 2545 12969
imp 12970 89
imp 12971 5205
imp 12972 89
imp 12973 89
imp 12966 12974
imp 12975 89
imp 12976 89
imp 12962 12977
imp 12978 89
imp 12979 89
imp 12958 12980
imp 12981 89
imp 12982 89
imp 12927 12983
imp 12984 89
imp 12985 89
imp 12913 12986
imp 12987 89
imp 12988 89
imp 12899 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 4977 13015
imp 4962 13016
imp 4947 13017
imp 4932 13018
imp 12876 13019
all 13020
all 13021
all 13022
all 13023
all 13024
+ 1788 4978
= 13026 776
imp 13025 13027
imp 12872 13028
imp 12860 13029
imp 12845 13030
imp 12830 13031
imp 4855 13032
imp 12815 13033
imp 12802 13034
imp 12790 13035
imp 12777 13036
imp 12700 13037
imp 12658 13038
imp 12079 13039
all 13040
all 13041
all 13042
all 13043
all 13044
all 13045
all 13046
all 13047
all 13048
all 13049
= 184 7952
imp 13051 89
all 13052
imp 13053 89
imp 13054 301
all 13055
all 13056
s 6225
* 13058 5
s 13059
= 751 13060
imp 13061 89
all 13062
imp 13063 89
* 1 13060
+ 13065 127
= 17 13066
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 13064 13071
imp 13072 89
imp 13073 89
imp 13057 13074
imp 13075 89
imp 13076 89
imp 262 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
= 59 6225
imp 13086 89
all 13087
imp 13088 89
= 1 6220
imp 1117 13090
imp 13089 13091
all 13092
imp 13093 89
imp 12626 13094
imp 13095 89
+ 6225 1
= 13097 51
imp 13098 89
all 13099
imp 13100 89
imp 13101 4494
imp 4500 8014
all 13103
all 13104
imp 13105 4537
imp 13106 89
imp 13107 89
imp 262 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 1262
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
= 247 6225
imp 13122 89
all 13123
imp 13124 89
* 6225 1
= 13126 5
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
imp 1268 13131
imp 13125 13132
imp 13133 89
imp 13121 13134
imp 13135 89
imp 13136 89
imp 4496 13137
imp 13138 89
imp 13139 89
imp 13102 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 13096 13145
imp 13096 89
imp 13147 4580
imp 13148 89
imp 13146 13149
imp 13150 89
imp 13151 89
imp 13085 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
imp 13101 4580
imp 4632 8014
all 13159
all 13160
imp 13161 4652
imp 13162 89
imp 13163 89
imp 262 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13172 1262
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
imp 13177 13134
imp 13178 89
imp 13179 89
imp 4628 13180
imp 13181 89
imp 13182 89
imp 13158 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13096 13188
imp 13147 4681
imp 13190 89
imp 13189 13191
imp 13192 89
imp 13193 89
imp 12586 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
= 184 9784
imp 13200 89
all 13201
imp 13202 89
imp 13203 301
all 13204
all 13205
s 8638
* 13207 5
s 13208
= 751 13209
imp 13210 89
all 13211
imp 13212 89
* 1 13209
+ 13214 127
= 17 13215
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
imp 13213 13220
imp 13221 89
imp 13222 89
imp 13206 13223
imp 13224 89
imp 13225 89
imp 262 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13101 4681
imp 4734 8014
all 13236
all 13237
imp 13238 4754
imp 13239 89
imp 13240 89
imp 262 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13249 1262
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 13254 13134
imp 13255 89
imp 13256 89
imp 4730 13257
imp 13258 89
imp 13259 89
imp 13235 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13096 13265
imp 13147 4783
imp 13267 89
imp 13266 13268
imp 13269 89
imp 13270 89
imp 13234 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
+ 11509 1
= 13277 4796
imp 13278 89
all 13279
imp 13280 89
+ 4801 5038
= 776 13282
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
imp 13281 13287
imp 13288 89
= 12778 4812
imp 13290 89
all 13291
imp 13292 89
+ 4817 6306
= 598 13294
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 13293 13299
imp 13300 89
+ 11693 1
= 13302 4830
imp 13303 89
all 13304
imp 13305 89
+ 4835 6311
= 142 13307
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
imp 13306 13312
imp 13313 89
* 10458 605
s 13315
= 317 13316
imp 13317 89
all 13318
imp 13319 89
* 1 13316
+ 13321 0
= 776 13322
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 13320 13327
imp 13328 89
* 10458 450
s 13330
= 317 13331
imp 13332 89
all 13333
imp 13334 89
* 1 13331
+ 13336 0
= 598 13337
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 13335 13342
imp 13343 89
* 10458 127
s 13345
= 317 13346
imp 13347 89
all 13348
imp 13349 89
* 1 13346
+ 13351 0
= 142 13352
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
imp 13350 13357
imp 13358 89
= 4901 10460
imp 13360 89
all 13361
imp 13362 89
+ 10465 1466
= 17 13364
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
imp 13363 13369
imp 13370 89
= 1428 6225
imp 13372 89
all 13373
imp 13374 89
= 10852 0
imp 13376 4980
= 317 11382
imp 13378 89
all 13379
imp 13380 89
= 7 11913
imp 13382 89
all 13383
imp 13384 89
* 11382 776
+ 13386 1
= 13387 1466
imp 13388 89
imp 13385 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
imp 13381 13394
imp 13395 89
imp 13377 13396
imp 13397 89
imp 13376 5005
* 11382 605
+ 13400 1
= 13401 1527
imp 13402 89
imp 13385 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 13381 13408
imp 13409 89
imp 13399 13410
imp 13411 89
imp 13376 2795
* 11382 598
+ 13414 1
= 13415 1418
imp 13416 89
imp 13385 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13381 13422
imp 13423 89
imp 13413 13424
imp 13425 89
v n51
* 5 13427
s 13428
+ 13429 1
= 13430 287
imp 13431 89
all 13432
imp 13433 89
+ 292 13428
= 142 13435
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
imp 13434 13440
imp 13441 89
imp 281 13442
imp 5037 13443
all 13444
all 13445
imp 13446 5075
imp 13447 89
imp 13448 89
imp 262 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
= 5092 10309
imp 13458 89
imp 5090 13459
imp 13460 89
= 5099 9745
imp 13462 89
imp 2634 13463
imp 13464 89
+ 10309 9745
= 5105 13466
imp 13467 89
imp 2545 13468
imp 13469 89
imp 13470 5205
imp 13471 89
imp 13472 89
imp 13465 13473
imp 13474 89
imp 13475 89
imp 13461 13476
imp 13477 89
imp 13478 89
imp 13457 13479
imp 13480 89
imp 13481 89
imp 13426 13482
imp 13483 89
imp 13484 89
imp 13412 13485
imp 13486 89
imp 13487 89
imp 13398 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 4977 13514
imp 4962 13515
imp 4947 13516
imp 4932 13517
imp 13375 13518
all 13519
all 13520
all 13521
all 13522
all 13523
imp 13524 5261
imp 13371 13525
imp 13359 13526
imp 13344 13527
imp 13329 13528
imp 4855 13529
imp 13314 13530
imp 13301 13531
imp 13289 13532
imp 13276 13533
imp 13199 13534
imp 13157 13535
imp 12597 13536
all 13537
all 13538
all 13539
all 13540
all 13541
all 13542
all 13543
all 13544
all 13545
all 13546
all 13547
= 184 6271
imp 13549 89
all 13550
imp 13551 89
imp 13552 301
all 13553
all 13554
s 7331
* 13556 5
s 13557
= 751 13558
imp 13559 89
all 13560
imp 13561 89
* 1 13558
+ 13563 127
= 17 13564
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13562 13569
imp 13570 89
imp 13571 89
imp 13555 13572
imp 13573 89
imp 13574 89
imp 262 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
= 59 7331
imp 13584 89
all 13585
imp 13586 89
= 1 6225
imp 1117 13588
imp 13587 13589
all 13590
imp 13591 89
imp 13125 13592
imp 13593 89
+ 7331 1
= 13595 51
imp 13596 89
all 13597
imp 13598 89
imp 13599 4494
imp 4500 8615
all 13601
all 13602
imp 13603 4537
imp 13604 89
imp 13605 89
imp 262 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 13614 1262
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
= 247 7331
imp 13620 89
all 13621
imp 13622 89
* 7331 1
= 13624 5
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
imp 1268 13629
imp 13623 13630
imp 13631 89
imp 13619 13632
imp 13633 89
imp 13634 89
imp 4496 13635
imp 13636 89
imp 13637 89
imp 13600 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 13594 13643
imp 13594 89
imp 13645 4580
imp 13646 89
imp 13644 13647
imp 13648 89
imp 13649 89
imp 13583 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 13599 4580
imp 4632 8615
all 13657
all 13658
imp 13659 4652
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
imp 13675 13632
imp 13676 89
imp 13677 89
imp 4628 13678
imp 13679 89
imp 13680 89
imp 13656 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13594 13686
imp 13645 4681
imp 13688 89
imp 13687 13689
imp 13690 89
imp 13691 89
imp 13085 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
= 184 10348
imp 13698 89
all 13699
imp 13700 89
imp 13701 301
all 13702
all 13703
s 9209
* 13705 5
s 13706
= 751 13707
imp 13708 89
all 13709
imp 13710 89
* 1 13707
+ 13712 127
= 17 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13711 13718
imp 13719 89
imp 13720 89
imp 13704 13721
imp 13722 89
imp 13723 89
imp 262 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 13599 4681
imp 4734 8615
all 13734
all 13735
imp 13736 4754
imp 13737 89
imp 13738 89
imp 262 13739
imp 13740 89
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
imp 13747 1262
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13752 13632
imp 13753 89
imp 13754 89
imp 4730 13755
imp 13756 89
imp 13757 89
imp 13733 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
imp 13594 13763
imp 13645 4783
imp 13765 89
imp 13764 13766
imp 13767 89
imp 13768 89
imp 13732 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
+ 12041 1
= 13775 4796
imp 13776 89
all 13777
imp 13778 89
+ 4801 6217
= 776 13780
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
imp 13779 13785
imp 13786 89
= 13277 4812
imp 13788 89
all 13789
imp 13790 89
+ 4817 5038
= 598 13792
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 13791 13797
imp 13798 89
+ 12209 1
= 13800 4830
imp 13801 89
all 13802
imp 13803 89
+ 4835 7416
= 142 13805
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 13804 13810
imp 13811 89
= 11382 0
imp 13813 4980
= 317 11913
imp 13815 89
all 13816
imp 13817 89
= 7 12429
imp 13819 89
all 13820
imp 13821 89
* 11913 776
+ 13823 1
= 13824 1466
imp 13825 89
imp 13822 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 13818 13831
imp 13832 89
imp 13814 13833
imp 13834 89
imp 13813 5005
* 11913 605
+ 13837 1
= 13838 1527
imp 13839 89
imp 13822 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 13818 13845
imp 13846 89
imp 13836 13847
imp 13848 89
imp 13813 2795
* 11913 598
+ 13851 1
= 13852 1418
imp 13853 89
imp 13822 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13818 13859
imp 13860 89
imp 13850 13861
imp 13862 89
v n52
* 5 13864
s 13865
+ 13866 1
= 13867 287
imp 13868 89
all 13869
imp 13870 89
+ 292 13865
= 142 13872
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 13871 13877
imp 13878 89
imp 281 13879
imp 5037 13880
all 13881
all 13882
imp 13883 5075
imp 13884 89
imp 13885 89
imp 262 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
= 5092 10852
imp 13895 89
imp 5090 13896
imp 13897 89
= 5099 10309
imp 13899 89
imp 2634 13900
imp 13901 89
+ 10852 10309
= 5105 13903
imp 13904 89
imp 2545 13905
imp 13906 89
imp 13907 5205
imp 13908 89
imp 13909 89
imp 13902 13910
imp 13911 89
imp 13912 89
imp 13898 13913
imp 13914 89
imp 13915 89
imp 13894 13916
imp 13917 89
imp 13918 89
imp 13863 13919
imp 13920 89
imp 13921 89
imp 13849 13922
imp 13923 89
imp 13924 89
imp 13835 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 4977 13951
imp 4962 13952
imp 4947 13953
imp 4932 13954
imp 4917 13955
all 13956
all 13957
all 13958
all 13959
all 13960
imp 13961 5261
imp 4913 13962
imp 4900 13963
imp 4885 13964
imp 4870 13965
imp 4855 13966
imp 13812 13967
imp 13799 13968
imp 13787 13969
imp 13774 13970
imp 13697 13971
imp 13655 13972
imp 13096 13973
all 13974
all 13975
all 13976
all 13977
all 13978
all 13979
all 13980
all 13981
all 13982
all 13983
all 13984
all 13985
= 184 7377
imp 13987 89
all 13988
imp 13989 89
imp 13990 301
all 13991
all 13992
s 7952
* 13994 5
s 13995
= 751 13996
imp 13997 89
all 13998
imp 13999 89
* 1 13996
+ 14001 127
= 17 14002
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
imp 14000 14007
imp 14008 89
imp 14009 89
imp 13993 14010
imp 14011 89
imp 14012 89
imp 262 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
= 59 7952
imp 14022 89
all 14023
imp 14024 89
= 1 7331
imp 1117 14026
imp 14025 14027
all 14028
imp 14029 89
imp 13623 14030
imp 14031 89
+ 7952 1
= 14033 51
imp 14034 89
all 14035
imp 14036 89
imp 14037 4494
imp 4500 9186
all 14039
all 14040
imp 14041 4537
imp 14042 89
imp 14043 89
imp 262 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 1262
imp 14053 89
imp 14054 89
all 14055
imp 14056 89
= 247 7952
imp 14058 89
all 14059
imp 14060 89
* 7952 1
= 14062 5
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
imp 1268 14067
imp 14061 14068
imp 14069 89
imp 14057 14070
imp 14071 89
imp 14072 89
imp 4496 14073
imp 14074 89
imp 14075 89
imp 14038 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 14032 14081
imp 14032 89
imp 14083 4580
imp 14084 89
imp 14082 14085
imp 14086 89
imp 14087 89
imp 14021 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
imp 14037 4580
imp 4632 9186
all 14095
all 14096
imp 14097 4652
imp 14098 89
imp 14099 89
imp 262 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 14108 1262
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 14113 14070
imp 14114 89
imp 14115 89
imp 4628 14116
imp 14117 89
imp 14118 89
imp 14094 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 14032 14124
imp 14083 4681
imp 14126 89
imp 14125 14127
imp 14128 89
imp 14129 89
imp 4626 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
+ 7377 4591
= 184 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 301
all 14141
all 14142
+ 7952 4425
s 14144
* 14145 5
s 14146
= 751 14147
imp 14148 89
all 14149
imp 14150 89
* 1 14147
+ 14152 127
= 17 14153
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
imp 14151 14158
imp 14159 89
imp 14160 89
imp 14143 14161
imp 14162 89
imp 14163 89
imp 262 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
imp 14037 4681
imp 4734 9186
all 14174
all 14175
imp 14176 4754
imp 14177 89
imp 14178 89
imp 262 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 14187 1262
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 14070
imp 14193 89
imp 14194 89
imp 4730 14195
imp 14196 89
imp 14197 89
imp 14173 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
imp 14032 14203
imp 14083 4783
imp 14205 89
imp 14204 14206
imp 14207 89
imp 14208 89
imp 14172 14209
imp 14210 89
imp 14211 89
all 14212
imp 14213 89
+ 12559 1
= 14215 4796
imp 14216 89
all 14217
imp 14218 89
+ 4801 6220
= 776 14220
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
imp 14219 14225
imp 14226 89
+ 6220 1458
s 14228
+ 14229 1
= 14230 4830
imp 14231 89
all 14232
imp 14233 89
+ 4835 14228
= 142 14235
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
imp 14234 14240
imp 14241 89
= 11913 0
imp 14243 4980
= 317 12429
imp 14245 89
all 14246
imp 14247 89
= 7 12928
imp 14249 89
all 14250
imp 14251 89
* 12429 776
+ 14253 1
= 14254 1466
imp 14255 89
imp 14252 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14248 14261
imp 14262 89
imp 14244 14263
imp 14264 89
imp 14243 5005
* 12429 605
+ 14267 1
= 14268 1527
imp 14269 89
imp 14252 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 14248 14275
imp 14276 89
imp 14266 14277
imp 14278 89
imp 14243 2795
* 12429 598
+ 14281 1
= 14282 1418
imp 14283 89
imp 14252 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
imp 14248 14289
imp 14290 89
imp 14280 14291
imp 14292 89
v n53
* 5 14294
s 14295
+ 14296 1
= 14297 287
imp 14298 89
all 14299
imp 14300 89
+ 292 14295
= 142 14302
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
imp 14301 14307
imp 14308 89
imp 281 14309
imp 5037 14310
all 14311
all 14312
imp 14313 5075
imp 14314 89
imp 14315 89
imp 262 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
all 14322
imp 14323 89
= 5092 11382
imp 14325 89
imp 5090 14326
imp 14327 89
+ 11382 5100
= 5105 14329
imp 14330 89
imp 2545 14331
imp 14332 89
imp 14333 5205
imp 14334 89
imp 14335 89
imp 5104 14336
imp 14337 89
imp 14338 89
imp 14328 14339
imp 14340 89
imp 14341 89
imp 14324 14342
imp 14343 89
imp 14344 89
imp 14293 14345
imp 14346 89
imp 14347 89
imp 14279 14348
imp 14349 89
imp 14350 89
imp 14265 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 4977 14377
imp 4962 14378
imp 4947 14379
imp 4932 14380
imp 4917 14381
all 14382
all 14383
all 14384
all 14385
all 14386
imp 14387 5261
imp 4913 14388
imp 4900 14389
imp 4885 14390
imp 4870 14391
imp 4855 14392
imp 14242 14393
imp 4825 14394
imp 14227 14395
imp 14214 14396
imp 14135 14397
imp 14093 14398
imp 13594 14399
all 14400
all 14401
all 14402
all 14403
all 14404
all 14405
all 14406
all 14407
all 14408
all 14409
all 14410
all 14411
all 14412
= 59 6271
imp 14414 89
all 14415
imp 14416 89
= 1 7952
imp 1117 14418
imp 14417 14419
all 14420
imp 14421 89
imp 14061 14422
imp 14423 89
+ 6271 1
= 14425 51
imp 14426 89
all 14427
imp 14428 89
imp 14429 4494
imp 4500 9761
all 14431
all 14432
imp 14433 4537
imp 14434 89
imp 14435 89
imp 262 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
imp 14444 1262
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
= 247 6271
imp 14450 89
all 14451
imp 14452 89
* 6271 1
= 14454 5
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
imp 1268 14459
imp 14453 14460
imp 14461 89
imp 14449 14462
imp 14463 89
imp 14464 89
imp 4496 14465
imp 14466 89
imp 14467 89
imp 14430 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14424 14473
imp 14424 89
imp 14475 4580
imp 14476 89
imp 14474 14477
imp 14478 89
imp 14479 89
imp 4473 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 14429 4580
imp 4632 9761
all 14487
all 14488
imp 14489 4652
imp 14490 89
imp 14491 89
imp 262 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
imp 14500 1262
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
imp 14505 14462
imp 14506 89
imp 14507 89
imp 4628 14508
imp 14509 89
imp 14510 89
imp 14486 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14424 14516
imp 14475 4681
imp 14518 89
imp 14517 14519
imp 14520 89
imp 14521 89
imp 4626 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
imp 14429 4681
imp 4734 9761
all 14529
all 14530
imp 14531 4754
imp 14532 89
imp 14533 89
imp 262 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14542 1262
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
imp 14547 14462
imp 14548 89
imp 14549 89
imp 4730 14550
imp 14551 89
imp 14552 89
imp 14528 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 14424 14558
imp 14475 4783
imp 14560 89
imp 14559 14561
imp 14562 89
imp 14563 89
imp 4728 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
= 12429 0
imp 14570 4980
= 317 12928
imp 14572 89
all 14573
imp 14574 89
= 7 13427
imp 14576 89
all 14577
imp 14578 89
* 12928 776
+ 14580 1
= 14581 1466
imp 14582 89
imp 14579 14583
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
imp 14575 14588
imp 14589 89
imp 14571 14590
imp 14591 89
imp 14570 5005
* 12928 605
+ 14594 1
= 14595 1527
imp 14596 89
imp 14579 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
imp 14575 14602
imp 14603 89
imp 14593 14604
imp 14605 89
imp 14570 2795
* 12928 598
+ 14608 1
= 14609 1418
imp 14610 89
imp 14579 14611
imp 14612 89
imp 14613 89
all 14614
imp 14615 89
imp 14575 14616
imp 14617 89
imp 14607 14618
imp 14619 89
v n54
* 5 14621
s 14622
+ 14623 1
= 14624 287
imp 14625 89
all 14626
imp 14627 89
+ 292 14622
= 142 14629
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
imp 14628 14634
imp 14635 89
imp 281 14636
imp 5037 14637
all 14638
all 14639
imp 14640 5075
imp 14641 89
imp 14642 89
imp 262 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
imp 14651 5214
imp 14652 89
imp 14653 89
imp 14620 14654
imp 14655 89
imp 14656 89
imp 14606 14657
imp 14658 89
imp 14659 89
imp 14592 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 4977 14686
imp 4962 14687
imp 4947 14688
imp 4932 14689
imp 4917 14690
all 14691
all 14692
all 14693
all 14694
all 14695
imp 14696 5261
imp 4913 14697
imp 4900 14698
imp 4885 14699
imp 4870 14700
imp 4855 14701
imp 4843 14702
imp 4825 14703
imp 4809 14704
imp 14569 14705
imp 14527 14706
imp 14485 14707
imp 14032 14708
all 14709
all 14710
all 14711
all 14712
all 14713
all 14714
all 14715
all 14716
all 14717
all 14718
all 14719
all 14720
all 14721
all 14722
spec 5289 5132 5378
spec 14723 4437 14724
spec 14413 4591 14725
spec 13986 4445 14726
spec 13548 4425 14727
spec 13050 598 14728
spec 12551 450 14729
spec 12033 142 14730
spec 11501 1458 14731
spec 10987 1429 14732
spec 10450 1466 14733
spec 9895 1527 14734
spec 9324 1418 14735
spec 8762 809 14736
spec 8165 776 14737
spec 7556 605 14738
mp 5950 14739 5378
mp 6898 14740 5378
mp 6806 14741 5378
mp 6715 14742 5378
mp 6570 14743 5378
mp 6553 14744 5378
mp 6537 14745 5378
mp 6521 14746 5378
mp 6506 14747 5378
mp 6491 14748 5378
mp 6476 14749 5378
mp 6461 14750 5378
mp 6445 14751 5378
refl 6126
law 14753
subst 6152 6126 142 14752 14754
imp 5955 5005
imp 1130 5005
imp 6628 5975
all 14758
all 14759
imp 14760 6663
imp 14761 89
imp 14762 89
imp 262 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 14771 1163
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 1173 6008
imp 6001 14777
imp 14778 89
imp 14776 14779
imp 14780 89
imp 14781 89
imp 14757 14782
imp 14783 89
imp 14784 89
imp 14756 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 5950 14790
imp 6024 2795
imp 14792 89
imp 14791 14793
imp 14794 89
= 6097 0
imp 14796 5005
* 6033 450
= 64 14798
imp 14799 89
imp 6674 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 14796 89
imp 14806 6689
imp 6683 14807
imp 14808 89
imp 14805 14809
imp 14810 89
imp 14811 89
imp 14797 14812
imp 14813 89
imp 14814 89
imp 6623 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
imp 6617 14820
imp 14821 6707
imp 14822 89
imp 6622 1023
imp 6031 1023
imp 1207 6644
all 14826
all 14827
imp 14828 1226
imp 14829 89
imp 14830 89
imp 262 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 14839 6035
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 6041 6689
imp 6683 14845
imp 14846 89
imp 14844 14847
imp 14848 89
imp 14849 89
imp 14825 14850
imp 14851 89
imp 14852 89
imp 14824 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 6617 14858
imp 6705 1021
imp 14860 89
imp 14859 14861
imp 14862 89
imp 6622 1021
imp 1028 6644
all 14865
all 14866
imp 14867 1063
imp 14868 89
imp 14869 89
imp 262 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14878 2297
imp 14879 89
imp 14880 89
all 14881
imp 14882 89
imp 2262 6689
imp 6683 14884
imp 14885 89
imp 14883 14886
imp 14887 89
imp 14888 89
imp 2281 14889
imp 14890 89
imp 14891 89
imp 14864 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 6617 14897
imp 6705 206
imp 14899 89
imp 14898 14900
imp 14901 89
= 450 8
imp 14902 14903
imp 14863 14904
imp 14823 14905
= 14798 0
imp 14907 4980
* 4437 605
* 14909 598
= 64 14910
imp 14911 89
imp 7128 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14907 89
imp 14918 7009
imp 7003 14919
imp 14920 89
imp 14917 14921
imp 14922 89
imp 14923 89
imp 14908 14924
imp 14925 89
imp 14926 89
imp 7114 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 6944 14932
imp 14933 7147
imp 14934 89
imp 6949 1023
= 6033 0
imp 14937 1023
imp 1207 6967
all 14939
all 14940
imp 14941 1226
imp 14942 89
imp 14943 89
imp 262 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
= 64 14909
imp 14953 89
imp 14952 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
imp 14937 89
imp 14960 7009
imp 7003 14961
imp 14962 89
imp 14959 14963
imp 14964 89
imp 14965 89
imp 14938 14966
imp 14967 89
imp 14968 89
imp 14936 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
imp 6944 14974
imp 7025 1021
imp 14976 89
imp 14975 14977
imp 14978 89
imp 6949 1021
imp 1028 6967
all 14981
all 14982
imp 14983 1063
imp 14984 89
imp 14985 89
imp 262 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 2999
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
imp 2796 7009
imp 7003 15000
imp 15001 89
imp 14999 15002
imp 15003 89
imp 15004 89
imp 3861 15005
imp 15006 89
imp 15007 89
imp 14980 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 6944 15013
imp 7025 206
imp 15015 89
imp 15014 15016
imp 15017 89
= 598 8
imp 15018 15019
imp 14979 15020
imp 14935 15021
all 15022
imp 7607 1130
= 14910 0
imp 15025 1130
imp 1757 7625
all 15027
all 15028
imp 15029 2084
imp 15030 89
imp 15031 89
imp 262 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
* 5132 776
* 15041 605
= 64 15042
imp 15043 89
imp 15040 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15025 89
imp 15050 7654
imp 7648 15051
imp 15052 89
imp 15049 15053
imp 15054 89
imp 15055 89
imp 15026 15056
imp 15057 89
imp 15058 89
imp 15024 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 7602 15064
imp 7670 1023
imp 15066 89
imp 15065 15067
imp 15068 89
imp 7607 1023
= 14909 0
imp 15071 1023
imp 1207 7625
all 15073
all 15074
imp 15075 1226
imp 15076 89
imp 15077 89
imp 262 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
= 64 15041
imp 15087 89
imp 15086 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15071 89
imp 15094 7654
imp 7648 15095
imp 15096 89
imp 15093 15097
imp 15098 89
imp 15099 89
imp 15072 15100
imp 15101 89
imp 15102 89
imp 15070 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 7602 15108
imp 7670 1021
imp 15110 89
imp 15109 15111
imp 15112 89
imp 7607 1021
imp 5005 1021
imp 1028 7625
all 15116
all 15117
imp 15118 1063
imp 15119 89
imp 15120 89
imp 262 15121
imp 15122 89
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
= 64 605
imp 15130 89
imp 15129 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 5005 89
imp 15137 7654
imp 7648 15138
imp 15139 89
imp 15136 15140
imp 15141 89
imp 15142 89
imp 15115 15143
imp 15144 89
imp 15145 89
imp 15114 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 7602 15151
imp 7670 206
imp 15153 89
imp 15152 15154
imp 15155 89
imp 15156 3050
imp 15113 15157
imp 15069 15158
all 15159
all 15160
* 4420 127
= 15162 0
imp 15163 89
imp 8216 1130
* 15041 142
= 15166 0
imp 15167 1130
imp 1757 8233
all 15169
all 15170
imp 15171 2084
imp 15172 89
imp 15173 89
imp 262 15174
imp 15175 89
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
* 5475 809
* 15183 450
= 64 15184
imp 15185 89
imp 15182 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 15167 89
imp 15192 8262
imp 8256 15193
imp 15194 89
imp 15191 15195
imp 15196 89
imp 15197 89
imp 15168 15198
imp 15199 89
imp 15200 89
imp 15165 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 8211 15206
imp 8278 1023
imp 15208 89
imp 15207 15209
imp 15210 89
imp 8216 1023
= 15041 0
imp 15213 1023
imp 1207 8233
all 15215
all 15216
imp 15217 1226
imp 15218 89
imp 15219 89
imp 262 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
= 64 15183
imp 15229 89
imp 15228 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 15213 89
imp 15236 8262
imp 8256 15237
imp 15238 89
imp 15235 15239
imp 15240 89
imp 15241 89
imp 15214 15242
imp 15243 89
imp 15244 89
imp 15212 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 8211 15250
imp 8278 1021
imp 15252 89
imp 15251 15253
imp 15254 89
imp 8216 1021
imp 1028 8233
all 15257
all 15258
imp 15259 1063
imp 15260 89
imp 15261 89
imp 262 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
imp 15270 2297
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 2262 8262
imp 8256 15276
imp 15277 89
imp 15275 15278
imp 15279 89
imp 15280 89
imp 2281 15281
imp 15282 89
imp 15283 89
imp 15256 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
imp 8211 15289
imp 8278 206
imp 15291 89
imp 15290 15292
imp 15293 89
imp 15294 3050
imp 15255 15295
imp 15211 15296
all 15297
all 15298
all 15299
imp 207 15300
imp 6002 15301
imp 8813 1130
imp 1757 5054
all 15304
all 15305
imp 15306 2084
imp 15307 89
imp 15308 89
imp 262 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15317 2977
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
imp 2946 8843
imp 8837 15323
imp 15324 89
imp 15322 15325
imp 15326 89
imp 15327 89
imp 2975 15328
imp 15329 89
imp 15330 89
imp 15303 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
imp 8808 15336
imp 8859 1023
imp 15338 89
imp 15337 15339
imp 15340 89
imp 8813 1023
imp 1207 5054
all 15343
all 15344
imp 15345 1226
imp 15346 89
imp 15347 89
imp 262 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
all 15354
imp 15355 89
imp 15356 2999
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 2796 8843
imp 8837 15362
imp 15363 89
imp 15361 15364
imp 15365 89
imp 15366 89
imp 2997 15367
imp 15368 89
imp 15369 89
imp 15342 15370
imp 15371 89
imp 15372 89
all 15373
imp 15374 89
imp 8808 15375
imp 8859 1021
imp 15377 89
imp 15376 15378
imp 15379 89
imp 8813 1021
imp 1028 5054
all 15382
all 15383
imp 15384 1063
imp 15385 89
imp 15386 89
imp 262 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
all 15393
imp 15394 89
imp 15395 2297
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 2262 8843
imp 8837 15401
imp 15402 89
imp 15400 15403
imp 15404 89
imp 15405 89
imp 2281 15406
imp 15407 89
imp 15408 89
imp 15381 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 8808 15414
imp 8859 206
imp 15416 89
imp 15415 15417
imp 15418 89
imp 15419 3050
imp 15380 15420
imp 15341 15421
all 15422
all 15423
all 15424
imp 207 15425
imp 1268 15426
all 15427
spec 3099 5132 5378
spec 15428 15162 15429
spec 15302 17 15430
= 0 15162
= 317 5957
imp 15433 89
all 15434
imp 15435 89
= 0 1
imp 15437 89
imp 330 15438
spec 204 0 5378
spec 15439 15162 15440
= 317 4425
imp 15442 89
all 15443
imp 15444 89
= 317 4445
imp 15446 89
all 15447
imp 15448 89
* 4445 5
= 317 15450
imp 15451 89
all 15452
imp 15453 89
imp 330 15454
imp 15449 15455
spec 337 4420 5378
spec 15456 127 15457
= 6522 4437
imp 15459 89
all 15460
imp 15461 89
imp 15462 11039
= 5523 5611
imp 15464 89
all 15465
imp 15466 89
+ 4501 127
= 15468 5816
= 1428 8341
imp 15470 89
all 15471
imp 15472 89
+ 8346 450
= 17 15474
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15473 15479
imp 15480 89
imp 15481 89
imp 8338 15482
imp 15483 89
imp 15484 89
imp 262 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
= 648 7566
imp 15494 89
all 15495
imp 15496 89
+ 7571 142
= 17 15498
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 15497 15503
imp 15504 89
imp 15505 89
imp 7563 15506
imp 15507 89
imp 15508 89
imp 262 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
* 59 4437
= 15518 17
imp 15519 89
imp 1237 15520
imp 15521 89
imp 15522 89
imp 15517 15523
imp 15524 89
imp 15525 89
imp 15493 15526
imp 15527 89
imp 15528 89
imp 15469 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15467 15543
imp 15544 89
imp 15463 15545
imp 15546 89
= 5739 5476
imp 15548 89
all 15549
imp 15550 89
= 7188 5132
imp 15552 89
all 15553
imp 15554 89
imp 15555 206
+ 5399 127
= 15557 7085
= 1428 8922
imp 15559 89
all 15560
imp 15561 89
+ 8927 450
= 17 15563
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
imp 15562 15568
imp 15569 89
imp 15570 89
imp 8919 15571
imp 15572 89
imp 15573 89
imp 262 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
= 648 8175
imp 15583 89
all 15584
imp 15585 89
+ 8180 142
= 17 15587
imp 15588 89
all 15589
imp 15590 89
imp 15591 89
imp 15586 15592
imp 15593 89
imp 15594 89
imp 8172 15595
imp 15596 89
imp 15597 89
imp 262 15598
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 15606 3112
imp 15607 89
imp 15608 89
imp 15582 15609
imp 15610 89
imp 15611 89
imp 15558 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
imp 15551 15626
imp 15627 89
imp 15556 15628
imp 15629 89
imp 15630 330
imp 15551 15631
= 25 5603
imp 15633 89
all 15634
imp 15635 89
= 7830 17
imp 15637 89
all 15638
imp 15639 89
imp 15640 206
= 1525 6571
= 1428 9502
imp 15643 89
all 15644
imp 15645 89
+ 9507 450
= 17 15647
imp 15648 89
all 15649
imp 15650 89
imp 15651 89
imp 15646 15652
imp 15653 89
imp 15654 89
imp 9499 15655
imp 15656 89
imp 15657 89
imp 262 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 15663 89
all 15664
imp 15665 89
imp 15666 3115
imp 15667 89
imp 15668 89
imp 15642 15669
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
imp 15636 15683
imp 15684 89
imp 15641 15685
imp 15686 89
imp 15687 330
imp 15636 15688
all 15689
spec 3140 4692 5378
spec 15690 4591 15691
spec 15632 4420 15692
+ 4591 4437
= 15694 4692
spec 15465 4437 5378
= 1 5611
+ 1 5132
= 5739 15698
spec 15 4437 5378
spec 15699 4591 15700
refl 4692
law 15702
subst 15697 4692 15694 15701 15703
mp 15695 15696 15704
intro 15705
mp 15467 15693 15706
mp 15547 15707 5378
mp 15445 15458 15708
= 5058 6725
imp 15710 89
all 15711
imp 15712 89
+ 6730 598
= 17 15714
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
imp 15713 15719
imp 15720 89
imp 15721 89
imp 6722 15722
imp 15723 89
imp 15724 89
imp 262 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
imp 6841 330
spec 3102 4437 5378
spec 15734 127 15735
mp 15733 15736 5378
mp 445 15709 15737
mp 15436 15441 15738
= 1 5957
refl 15162
law 15741
subst 15740 15162 0 5378 15742
mp 15432 15739 15743
intro 15744
mp 15164 15431 15745
= 0 17
spec 15439 17 15440
imp 12091 301
all 15749
all 15750
= 1428 8496
imp 15752 89
all 15753
imp 15754 89
+ 8501 450
= 17 15756
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
imp 15755 15761
imp 15762 89
imp 15763 89
imp 15751 15764
imp 15765 89
imp 15766 89
imp 262 15767
imp 15768 89
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 6750 330
spec 3102 4591 5378
spec 15776 17 15777
mp 15775 15778 5378
mp 579 15748 15779
refl 17
law 15781
subst 1238 17 0 5378 15782
mp 15747 15780 15783
intro 15784
mp 1086 15746 15785
spec 15161 142 15786
spec 15023 1 15787
spec 14906 450 15788
mp 6124 15789 5378
mp 6028 15790 5378
mp 14795 15791 5378
refl 142
law 15793
subst 3381 142 6148 15792 15794
subst 6150 142 6126 14755 15795
+ 1 598
= 6146 15797
imp 5955 4980
imp 1410 4980
imp 1668 5975
all 15801
all 15802
imp 15803 6768
imp 15804 89
imp 15805 89
imp 262 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15814 2297
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
imp 2262 6008
imp 6001 15820
imp 15821 89
imp 15819 15822
imp 15823 89
imp 15824 89
imp 15800 15825
imp 15826 89
imp 15827 89
imp 15799 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 5950 15833
imp 6024 5005
imp 15835 89
imp 15834 15836
imp 15837 89
imp 5955 11039
imp 11553 11039
imp 5654 5975
all 15841
all 15842
imp 15843 5674
imp 15844 89
imp 15845 89
imp 262 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
= 64 4445
imp 15855 89
imp 15854 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
imp 11553 89
imp 15862 6008
imp 6001 15863
imp 15864 89
imp 15861 15865
imp 15866 89
imp 15867 89
imp 15840 15868
imp 15869 89
imp 15870 89
imp 15839 15871
imp 15872 89
imp 15873 89
all 15874
imp 15875 89
imp 5950 15876
imp 6024 10502
imp 15878 89
imp 15877 15879
imp 15880 89
imp 6622 11553
imp 12085 11553
imp 11559 6644
all 15884
all 15885
imp 15886 11591
imp 15887 89
imp 15888 89
imp 262 15889
imp 15890 89
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
= 64 4591
imp 15898 89
imp 15897 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 12085 89
imp 15905 6689
imp 6683 15906
imp 15907 89
imp 15904 15908
imp 15909 89
imp 15910 89
imp 15883 15911
imp 15912 89
imp 15913 89
imp 15882 15914
imp 15915 89
imp 15916 89
all 15917
imp 15918 89
imp 6617 15919
imp 6705 11039
imp 15921 89
imp 15920 15922
imp 15923 89
imp 14878 2999
imp 15925 89
imp 15926 89
all 15927
imp 15928 89
imp 2796 6689
imp 6683 15930
imp 15931 89
imp 15929 15932
imp 15933 89
imp 15934 89
imp 3861 15935
imp 15936 89
imp 15937 89
imp 14864 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
imp 6617 15943
imp 15944 14900
imp 15945 89
+ 4420 1
= 5 15947
imp 15946 15948
imp 15924 15949
imp 14863 15950
imp 6949 1130
imp 14937 1130
imp 1757 6967
all 15954
all 15955
imp 15956 2084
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
imp 15967 14954
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
imp 15972 14963
imp 15973 89
imp 15974 89
imp 15953 15975
imp 15976 89
imp 15977 89
imp 15952 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 6944 15983
imp 7025 1023
imp 15985 89
imp 15984 15986
imp 15987 89
= 4591 0
imp 15989 1023
= 64 4437
imp 15991 89
imp 14952 15992
imp 15993 89
imp 15994 89
all 15995
imp 15996 89
imp 15989 89
imp 15998 7009
imp 7003 15999
imp 16000 89
imp 15997 16001
imp 16002 89
imp 16003 89
imp 15990 16004
imp 16005 89
imp 16006 89
imp 14936 16007
imp 16008 89
imp 16009 89
all 16010
imp 16011 89
imp 6944 16012
imp 16013 14977
imp 16014 89
imp 14994 15131
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
imp 15137 7009
imp 7003 16021
imp 16022 89
imp 16020 16023
imp 16024 89
imp 16025 89
imp 15115 16026
imp 16027 89
imp 16028 89
imp 14980 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 6944 16034
imp 16035 15016
imp 16036 89
imp 16037 3050
imp 16015 16038
imp 15988 16039
all 16040
imp 15071 1130
imp 15040 15088
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
imp 16047 15097
imp 16048 89
imp 16049 89
imp 16042 16050
imp 16051 89
imp 16052 89
imp 15024 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 7602 16058
imp 16059 15067
imp 16060 89
= 4437 0
imp 16062 1023
= 64 5132
imp 16064 89
imp 15086 16065
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
imp 16062 89
imp 16071 7654
imp 7648 16072
imp 16073 89
imp 16070 16074
imp 16075 89
imp 16076 89
imp 16063 16077
imp 16078 89
imp 16079 89
imp 15070 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
imp 7602 16085
imp 16086 15111
imp 16087 89
imp 4980 1021
= 64 776
imp 16090 89
imp 15129 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 4980 89
imp 16097 7654
imp 7648 16098
imp 16099 89
imp 16096 16100
imp 16101 89
imp 16102 89
imp 16089 16103
imp 16104 89
imp 16105 89
imp 15114 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 7602 16111
imp 16112 15154
imp 16113 89
imp 16114 3050
imp 16088 16115
imp 16061 16116
all 16117
all 16118
imp 11039 89
* 5132 142
= 16121 0
imp 16122 1130
* 5475 450
= 64 16124
imp 16125 89
imp 15182 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 16122 89
imp 16132 8262
imp 8256 16133
imp 16134 89
imp 16131 16135
imp 16136 89
imp 16137 89
imp 16123 16138
imp 16139 89
imp 16140 89
imp 15165 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 8211 16146
imp 16147 15209
imp 16148 89
= 5132 0
imp 16150 1023
= 64 5475
imp 16152 89
imp 15228 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
imp 16150 89
imp 16159 8262
imp 8256 16160
imp 16161 89
imp 16158 16162
imp 16163 89
imp 16164 89
imp 16151 16165
imp 16166 89
imp 16167 89
imp 15212 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
imp 8211 16173
imp 16174 15253
imp 16175 89
imp 16176 15295
imp 16149 16177
all 16178
all 16179
all 16180
imp 207 16181
imp 15862 16182
spec 15428 4420 15429
spec 16183 127 16184
= 0 4420
spec 15439 4420 15440
mp 15445 16187 15708
refl 4420
law 16189
subst 4482 4420 0 5378 16190
mp 16186 16188 16191
intro 16192
mp 16120 16185 16193
= 0 127
spec 15439 127 15440
mp 445 16196 15737
refl 127
law 16198
subst 3244 127 0 5378 16199
mp 16195 16197 16200
intro 16201
mp 1173 16194 16202
spec 16119 1 16203
spec 16041 1420 16204
spec 15951 598 16205
mp 6028 16206 5378
mp 15881 16207 5378
mp 15838 16208 5378
refl 1
law 16210
subst 4088 1 6143 16209 16211
refl 6144
law 16213
subst 15798 6143 1 16212 16214
subst 6147 6148 6126 15796 16215
+ 598 1420
+ 450 16217
= 1 6146
+ 16217 450
+ 605 4420
+ 16221 598
= 16222 1
+ 450 1420
+ 598 16224
+ 605 1412
+ 598 2797
= 16226 16227
+ 776 8
+ 5 4337
= 16229 16230
all 16231
spec 34 598 5378
spec 16232 450 16233
spec 16228 1420 16234
+ 1420 450
+ 598 16236
+ 4420 598
+ 605 16238
= 16239 2797
= 15947 6128
spec 15 1420 5378
spec 16241 450 16242
refl 16237
law 16244
subst 16240 16236 16224 16243 16245
+ 16221 1
+ 605 15947
= 16247 16248
+ 776 5
+ 16250 1
= 16251 16229
all 16252
spec 23 598 5378
spec 16253 1420 16254
spec 16249 450 16255
subst 16223 16237 16225 16246 16256
subst 16223 16225 16218 16235 16257
spec 16241 598 16242
subst 15798 6143 16217 16259 16214
subst 6147 16220 16218 16258 16260
subst 16219 6144 16218 16261 16214
+ 450 598
+ 16263 1420
+ 598 605
+ 16265 1
= 16266 16227
+ 605 5
+ 16268 1
+ 605 8
= 16269 16270
all 16271
spec 23 450 5378
spec 16272 598 16273
spec 16267 1420 16274
= 6141 6128
+ 1 605
= 2797 16277
spec 15 598 5378
spec 16278 450 16279
refl 6125
law 16281
subst 16276 1612 16263 16280 16282
subst 6142 16264 16218 16275 16283
subst 6142 16218 6144 16262 16284
subst 6142 6144 6126 16216 16285
mp 6127 6140 16286
intro 16287
* 15162 17
= 1 6067
= 184 7085
imp 16291 89
all 16292
imp 16293 89
imp 16294 301
all 16295
all 16296
* 7829 5
s 16298
= 648 16299
imp 16300 89
all 16301
imp 16302 89
* 1 16299
+ 16304 142
= 17 16305
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
imp 16303 16310
imp 16311 89
imp 16312 89
imp 16297 16313
imp 16314 89
imp 16315 89
imp 262 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 15555 11553
* 59 5132
= 16326 17
imp 16327 89
imp 1237 16328
imp 16329 89
imp 16330 89
imp 15606 16331
imp 16332 89
imp 16333 89
imp 15582 16334
imp 16335 89
imp 16336 89
imp 15558 16337
imp 16338 89
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 15551 16351
imp 16352 89
imp 16325 16353
imp 16354 89
= 1405 6816
imp 16356 89
all 16357
imp 16358 89
+ 6821 605
= 17 16360
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
imp 16359 16365
imp 16366 89
imp 16367 89
imp 6813 16368
imp 16369 89
imp 16370 89
imp 262 16371
imp 16372 89
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
= 6067 1
imp 6606 16380
imp 15733 16381
imp 16379 16382
imp 16355 16383
= 7830 5475
imp 16385 89
all 16386
imp 16387 89
imp 16388 12085
= 5863 5603
imp 16390 89
all 16391
imp 16392 89
+ 5529 127
= 16394 6571
= 648 8772
imp 16396 89
all 16397
imp 16398 89
+ 8777 142
= 17 16400
imp 16401 89
all 16402
imp 16403 89
imp 16404 89
imp 16399 16405
imp 16406 89
imp 16407 89
imp 8769 16408
imp 16409 89
imp 16410 89
imp 262 16411
imp 16412 89
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
all 16417
imp 16418 89
* 59 5475
= 16420 17
imp 16421 89
imp 1237 16422
imp 16423 89
imp 16424 89
imp 16419 16425
imp 16426 89
imp 16427 89
imp 15666 16428
imp 16429 89
imp 16430 89
imp 16395 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
all 16437
imp 16438 89
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
imp 16393 16445
imp 16446 89
imp 16389 16447
imp 16448 89
= 5124 6908
imp 16450 89
all 16451
imp 16452 89
+ 6913 776
= 17 16454
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
imp 16453 16459
imp 16460 89
imp 16461 89
imp 6905 16462
imp 16463 89
imp 16464 89
imp 262 16465
imp 16466 89
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
= 648 6816
imp 16474 89
all 16475
imp 16476 89
+ 6821 142
= 17 16478
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
imp 16477 16483
imp 16484 89
imp 16485 89
imp 6813 16486
imp 16487 89
imp 16488 89
imp 262 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
all 16495
imp 16496 89
* 5990 5
= 16498 1
imp 7113 16499
imp 16497 16500
imp 16473 16501
imp 16449 16502
all 16503
= 8437 4501
imp 16505 89
all 16506
imp 16507 89
imp 16508 15989
= 5951 5816
imp 16510 89
all 16511
imp 16512 89
+ 5100 127
= 16514 5106
= 1428 10073
imp 16516 89
all 16517
imp 16518 89
+ 10078 450
= 17 16520
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
imp 16519 16525
imp 16526 89
imp 16527 89
imp 10070 16528
imp 16529 89
imp 16530 89
imp 262 16531
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
all 16537
imp 16538 89
= 648 9334
imp 16540 89
all 16541
imp 16542 89
+ 9339 142
= 17 16544
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 16543 16549
imp 16550 89
imp 16551 89
imp 9331 16552
imp 16553 89
imp 16554 89
imp 262 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
* 59 4501
= 16564 17
imp 16565 89
imp 1237 16566
imp 16567 89
imp 16568 89
imp 16563 16569
imp 16570 89
imp 16571 89
imp 16539 16572
imp 16573 89
imp 16574 89
imp 16515 16575
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
all 16587
imp 16588 89
imp 16513 16589
imp 16590 89
imp 16509 16591
imp 16592 89
= 1428 7566
imp 16594 89
all 16595
imp 16596 89
+ 7571 450
= 17 16598
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
imp 16597 16603
imp 16604 89
imp 16605 89
imp 7563 16606
imp 16607 89
imp 16608 89
imp 262 16609
imp 16610 89
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
all 16615
imp 16616 89
= 648 6908
imp 16618 89
all 16619
imp 16620 89
+ 6913 142
= 17 16622
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 16621 16627
imp 16628 89
imp 16629 89
imp 6905 16630
imp 16631 89
imp 16632 89
imp 262 16633
imp 16634 89
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
all 16639
imp 16640 89
* 4591 17
* 16642 5
= 16643 1
imp 7758 16644
imp 16641 16645
imp 16617 16646
imp 16593 16647
all 16648
all 16649
= 9018 5399
imp 16651 89
all 16652
imp 16653 89
imp 16654 1130
= 6618 7085
imp 16656 89
all 16657
imp 16658 89
+ 5093 127
= 16660 7723
= 1428 10627
imp 16662 89
all 16663
imp 16664 89
+ 10632 450
= 17 16666
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 16665 16671
imp 16672 89
imp 16673 89
imp 10624 16674
imp 16675 89
imp 16676 89
imp 262 16677
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
= 648 9905
imp 16686 89
all 16687
imp 16688 89
+ 9910 142
= 17 16690
imp 16691 89
all 16692
imp 16693 89
imp 16694 89
imp 16689 16695
imp 16696 89
imp 16697 89
imp 9902 16698
imp 16699 89
imp 16700 89
imp 262 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
imp 16709 1705
imp 16710 89
imp 16711 89
imp 16685 16712
imp 16713 89
imp 16714 89
imp 16661 16715
imp 16716 89
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 16659 16729
imp 16730 89
imp 16655 16731
imp 16732 89
= 1428 8175
imp 16734 89
all 16735
imp 16736 89
+ 8180 450
= 17 16738
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
imp 16737 16743
imp 16744 89
imp 16745 89
imp 8172 16746
imp 16747 89
imp 16748 89
imp 262 16749
imp 16750 89
imp 16751 89
all 16752
imp 16753 89
imp 16754 89
all 16755
imp 16756 89
imp 8366 1826
imp 15517 16758
imp 16757 16759
imp 16733 16760
all 16761
all 16762
all 16763
+ 5100 450
s 16765
+ 16766 1
= 16767 450
imp 16768 89
all 16769
imp 16770 89
imp 16771 1130
= 1620 16765
imp 16773 89
all 16774
imp 16775 89
+ 4982 776
= 1625 16777
+ 6217 1429
= 184 16779
imp 16780 89
all 16781
imp 16782 89
imp 16783 301
all 16784
all 16785
+ 6306 1527
s 16787
* 16788 5
s 16789
= 1428 16790
imp 16791 89
all 16792
imp 16793 89
* 1 16790
+ 16795 450
= 17 16796
imp 16797 89
all 16798
imp 16799 89
imp 16800 89
imp 16794 16801
imp 16802 89
imp 16803 89
imp 16786 16804
imp 16805 89
imp 16806 89
imp 262 16807
imp 16808 89
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
all 16813
imp 16814 89
imp 16815 1708
imp 16816 89
imp 16817 89
imp 16778 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
imp 16776 16832
imp 16833 89
imp 16772 16834
imp 16835 89
= 1428 8772
imp 16837 89
all 16838
imp 16839 89
+ 8777 450
= 17 16841
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
imp 16840 16846
imp 16847 89
imp 16848 89
imp 8769 16849
imp 16850 89
imp 16851 89
imp 262 16852
imp 16853 89
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
all 16858
imp 16859 89
+ 4987 809
= 184 16861
imp 16862 89
all 16863
imp 16864 89
imp 16865 301
all 16866
all 16867
+ 4978 605
s 16869
* 16870 5
s 16871
= 751 16872
imp 16873 89
all 16874
imp 16875 89
* 1 16872
+ 16877 127
= 17 16878
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
imp 16876 16883
imp 16884 89
imp 16885 89
imp 16868 16886
imp 16887 89
imp 16888 89
imp 262 16889
imp 16890 89
imp 16891 89
all 16892
imp 16893 89
imp 16894 89
all 16895
imp 16896 89
imp 16897 1826
imp 1787 16898
imp 16860 16899
imp 16836 16900
all 16901
all 16902
all 16903
all 16904
spec 1835 4437 5378
spec 16905 4591 16906
spec 16764 4420 16907
spec 16650 127 16908
spec 16504 17 16909
spec 16384 5 16910
mp 15547 16911 5378
mp 15733 16912 5378
mp 15775 16913 5378
mp 16324 16914 5378
refl 16289
law 16916
subst 16290 16289 5 16915 16917
subst 6709 5 16289 16918 5378
mp 6124 16288 16919
mp 6065 5378 16920
intro 16921
gen 16922
mp 6030 6064 16923
intro 16924
dne 16925
intro 16926
mp 5933 5378 5378
intro 16928
intro 16929
mp 5935 5378 16930
intro 16931
dne 16932
mp 5933 16927 16933
intro 16934
mp 5851 5378 5378
intro 16936
intro 16937
mp 5935 5378 16938
intro 16939
dne 16940
mp 5851 16935 16941
intro 16942
mp 5936 16943 5378
mp 5939 5378 16944
intro 16945
gen 16946
mp 5938 5378 16947
intro 16948
dne 16949
intro 16950
mp 5809 5378 5378
intro 16952
intro 16953
mp 5811 5378 16954
intro 16955
dne 16956
mp 5809 16951 16957
intro 16958
mp 5685 5378 5378
intro 16960
intro 16961
mp 5811 5378 16962
intro 16963
dne 16964
mp 5685 16959 16965
intro 16966
mp 5812 16967 5378
mp 5815 5378 16968
intro 16969
gen 16970
mp 5814 5378 16971
intro 16972
dne 16973
intro 16974
mp 5721 5378 5378
intro 16976
intro 16977
mp 5723 5378 16978
intro 16979
dne 16980
mp 5721 16975 16981
intro 16982
mp 5723 5378 16962
intro 16984
dne 16985
mp 5685 16983 16986
intro 16987
mp 5724 16988 5378
mp 5727 5378 16989
intro 16990
gen 16991
mp 5726 5378 16992
intro 16993
dne 16994
mp 5650 5378 16995
intro 16996
gen 16997
mp 5602 5649 16998
intro 16999
dne 17000
mp 5474 5378 17001
intro 17002
gen 17003
mp 5472 5473 17004
intro 17005
dne 17006
mp 5381 5378 17007
intro 17008
gen 17009
mp 5334 5380 17010
intro 17011
dne 17012
intro 17013
intro 17014
intro 17015
intro 17016
intro 17017
intro 17018
intro 17019
intro 17020
intro 17021
intro 17022
intro 17023
intro 17024
gen 17025
gen 17026
gen 17027
gen 17028
gen 17029
gen 17030
gen 17031
gen 17032
gen 17033
gen 17034
gen 17035
gen 17036
gen 17037
gen 17038
gen 17039
intro 17040
= 8 1458
imp 17042 89
all 17043
imp 17044 89
* 1570 1420
s 17046
= 1405 17047
imp 17048 89
all 17049
imp 17050 89
* 1 17047
+ 17052 605
= 4420 17053
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
imp 17051 17058
imp 17059 89
* 1570 1429
s 17061
= 5058 17062
imp 17063 89
all 17064
imp 17065 89
* 1 17062
+ 17067 598
= 1458 17068
imp 17069 89
all 17070
imp 17071 89
imp 17072 89
imp 17066 17073
imp 17074 89
* 1570 1527
s 17076
= 1428 17077
imp 17078 89
all 17079
imp 17080 89
* 1 17077
+ 17082 450
= 1466 17083
imp 17084 89
all 17085
imp 17086 89
imp 17087 89
imp 17081 17088
imp 17089 89
* 1570 809
s 17091
= 648 17092
imp 17093 89
all 17094
imp 17095 89
* 1 17092
+ 17097 142
= 1418 17098
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
imp 17096 17103
imp 17104 89
imp 6628 301
all 17106
all 17107
imp 17108 6663
imp 17109 89
imp 17110 89
imp 262 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 7607 1410
imp 1566 7625
all 17121
all 17122
imp 17123 3369
imp 17124 89
imp 17125 89
imp 262 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 17134 1262
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 17139 7657
imp 17140 89
imp 17141 89
imp 3389 17142
imp 17143 89
imp 17144 89
imp 17120 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 7602 17150
imp 7670 1130
imp 17152 89
imp 17151 17153
imp 17154 89
imp 17155 89
imp 17119 17156
imp 17157 89
imp 17158 89
all 17159
imp 17160 89
imp 1534 6085
imp 17162 89
imp 17163 89
imp 262 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
imp 15040 1262
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
imp 17177 7657
imp 17178 89
imp 17179 89
imp 3252 17180
imp 17181 89
imp 17182 89
imp 15024 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 7602 17188
imp 17189 15067
imp 17190 89
imp 17191 89
imp 17172 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 15086 1262
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
imp 17202 7657
imp 17203 89
imp 17204 89
imp 1246 17205
imp 17206 89
imp 17207 89
imp 15070 17208
imp 17209 89
imp 17210 89
all 17211
imp 17212 89
imp 7602 17213
imp 17214 15111
imp 17215 89
imp 17216 89
imp 3380 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
+ 6129 4425
+ 17223 127
+ 4420 17
+ 17225 5
= 17224 17226
imp 17222 17227
imp 17197 17228
imp 17161 17229
imp 17105 17230
imp 17090 17231
imp 17075 17232
imp 17060 17233
all 17234
all 17235
all 17236
all 17237
all 17238
all 17239
all 17240
imp 17045 17241
all 17242
imp 1323 5465
imp 17244 89
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
all 17249
imp 4416 89
all 17251
imp 17252 89
spec 1298 0 5378
spec 17253 1420 17254
+ 3320 1466
= 17256 809
imp 1323 5595
imp 17258 89
imp 17259 89
all 17260
imp 17261 89
imp 17262 89
all 17263
spec 17253 4420 17254
+ 1636 1429
= 17266 1418
imp 5743 1023
imp 1207 5760
all 17269
all 17270
imp 17271 1226
imp 17272 89
imp 17273 89
imp 262 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 1262
imp 17283 89
imp 17284 89
all 17285
imp 17286 89
imp 17287 5792
imp 17288 89
imp 17289 89
imp 1246 17290
imp 17291 89
imp 17292 89
imp 17268 17293
imp 17294 89
imp 17295 89
all 17296
imp 17297 89
imp 5738 17298
imp 5805 1021
imp 17300 89
imp 17299 17301
imp 17302 89
imp 17303 89
imp 1323 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
all 17310
spec 17253 4425 17254
+ 10966 1458
= 17313 1527
+ 1628 1420
= 17315 1
+ 1 1429
+ 17317 1466
+ 17318 1458
+ 5 1458
+ 17320 1429
+ 17321 1420
= 17322 1
+ 1527 17
+ 17324 5
+ 1466 1
+ 17326 17
= 17327 1466
imp 1323 5810
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
imp 5867 1023
imp 1207 5884
all 17335
all 17336
imp 17337 1226
imp 17338 89
imp 17339 89
imp 262 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
imp 17348 1262
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
imp 17353 5916
imp 17354 89
imp 17355 89
imp 1246 17356
imp 17357 89
imp 17358 89
imp 17334 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 5862 17364
imp 5929 1021
imp 17366 89
imp 17365 17367
imp 17368 89
imp 17369 89
imp 1323 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
imp 17375 206
spec 4418 4445 5378
spec 17376 17 17377
mp 17333 17378 5378
subst 1238 17 0 17379 15782
+ 1466 0
+ 17381 1
= 17382 1466
imp 5743 1130
imp 1757 5760
all 17385
all 17386
imp 17387 2084
imp 17388 89
imp 17389 89
imp 262 17390
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
imp 17398 1262
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
imp 17403 5792
imp 17404 89
imp 17405 89
imp 3252 17406
imp 17407 89
imp 17408 89
imp 17384 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
imp 5738 17414
imp 5805 1023
imp 17416 89
imp 17415 17417
imp 17418 89
imp 17419 89
imp 1323 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
spec 17376 5 17377
mp 17425 17426 5378
refl 5
law 17428
subst 1118 5 0 17427 17429
+ 17381 0
= 17431 1
+ 1527 0
add0 1527
law 17434
+ 1 0
= 17431 17436
+ 17433 0
refl 17438
law 17439
subst 17437 17433 1527 17435 17440
subst 17432 17433 1527 17435 17441
subst 17383 0 5 17430 17442
subst 17328 0 17 17380 17443
* 4521 142
s 17445
= 4794 17446
imp 17447 89
all 17448
imp 17449 89
* 1 17446
+ 17451 1420
= 450 17452
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
imp 17450 17457
imp 17458 89
* 4521 598
s 17460
= 317 17461
imp 17462 89
all 17463
imp 17464 89
* 1 17461
+ 17466 0
= 605 17467
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
imp 17465 17472
imp 17473 89
* 4521 776
s 17475
= 317 17476
imp 17477 89
all 17478
imp 17479 89
* 1 17476
+ 17481 0
= 809 17482
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
imp 17480 17487
imp 17488 89
* 4521 1418
s 17490
= 317 17491
imp 17492 89
all 17493
imp 17494 89
* 1 17491
+ 17496 0
= 1527 17497
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
imp 17495 17502
imp 17503 89
* 4599 1527
s 17505
= 317 17506
imp 17507 89
all 17508
imp 17509 89
* 1 17506
+ 17511 0
= 1466 17512
imp 17513 89
all 17514
imp 17515 89
imp 17516 89
imp 17510 17517
imp 17518 89
* 4599 809
s 17520
= 317 17521
imp 17522 89
all 17523
imp 17524 89
* 1 17521
+ 17526 0
= 1418 17527
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
imp 17525 17532
imp 17533 89
* 4599 605
s 17535
= 317 17536
imp 17537 89
all 17538
imp 17539 89
* 1 17536
+ 17541 0
= 776 17542
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
imp 17540 17547
imp 17548 89
+ 4521 1
* 4599 450
s 17551
= 17550 17552
imp 17553 89
all 17554
imp 17555 89
* 1 17552
+ 17557 4420
= 598 17558
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
imp 17556 17563
imp 17564 89
imp 5867 2795
imp 1021 2795
imp 1531 5884
all 17568
all 17569
imp 17570 6085
imp 17571 89
imp 17572 89
imp 262 17573
imp 17574 89
imp 17575 89
all 17576
imp 17577 89
imp 17578 89
all 17579
imp 17580 89
imp 17581 1262
imp 17582 89
imp 17583 89
all 17584
imp 17585 89
imp 17586 5916
imp 17587 89
imp 17588 89
imp 17567 17589
imp 17590 89
imp 17591 89
imp 17566 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 5862 17597
imp 5929 1410
imp 17599 89
imp 17598 17600
imp 17601 89
imp 17602 89
imp 1323 17603
imp 17604 89
imp 17605 89
all 17606
imp 17607 89
imp 1323 5934
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
+ 1 1458
+ 17614 1429
+ 17615 1420
+ 1466 127
+ 17617 17
= 17616 17618
imp 17375 17619
imp 17613 17620
imp 17608 17621
imp 17565 17622
imp 17549 17623
imp 17534 17624
imp 17519 17625
* 4446 1466
s 17627
= 317 17628
imp 17629 89
all 17630
imp 17631 89
* 1 17628
+ 17633 0
= 1429 17634
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
imp 17632 17639
imp 17640 89
* 4446 1418
s 17642
= 317 17643
imp 17644 89
all 17645
imp 17646 89
* 1 17643
+ 17648 0
= 1527 17649
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
imp 17647 17654
imp 17655 89
* 4446 776
s 17657
= 317 17658
imp 17659 89
all 17660
imp 17661 89
* 1 17658
+ 17663 0
= 809 17664
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
imp 17662 17669
imp 17670 89
+ 4599 1
* 4446 598
s 17673
= 17672 17674
imp 17675 89
all 17676
imp 17677 89
* 1 17674
+ 17679 4425
= 605 17680
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
imp 17678 17685
imp 17686 89
imp 14771 1262
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
imp 1268 6008
imp 6001 17693
imp 17694 89
imp 17692 17695
imp 17696 89
imp 17697 89
imp 6624 17698
imp 17699 89
imp 17700 89
imp 14756 17701
imp 17702 89
imp 17703 89
all 17704
imp 17705 89
imp 5950 17706
imp 17707 14793
imp 17708 89
imp 17709 89
imp 1323 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 5955 1130
imp 1757 5975
all 17717
all 17718
imp 17719 2084
imp 17720 89
imp 17721 89
imp 262 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
imp 17730 1262
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
imp 17735 17695
imp 17736 89
imp 17737 89
imp 3252 17738
imp 17739 89
imp 17740 89
imp 17716 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 5950 17746
imp 6024 1023
imp 17748 89
imp 17747 17749
imp 17750 89
imp 17751 89
imp 1323 17752
imp 17753 89
imp 17754 89
all 17755
imp 17756 89
imp 5955 1023
imp 1207 5975
all 17759
all 17760
imp 17761 1226
imp 17762 89
imp 17763 89
imp 262 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
all 17770
imp 17771 89
imp 17772 1262
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 17777 17695
imp 17778 89
imp 17779 89
imp 1246 17780
imp 17781 89
imp 17782 89
imp 17758 17783
imp 17784 89
imp 17785 89
all 17786
imp 17787 89
imp 5950 17788
imp 6024 1021
imp 17790 89
imp 17789 17791
imp 17792 89
imp 17793 89
imp 1323 17794
imp 17795 89
imp 17796 89
all 17797
imp 17798 89
+ 1 1420
+ 17800 1458
+ 17801 4420
+ 1429 142
+ 17803 5
= 17802 17804
imp 17799 17805
imp 17757 17806
imp 17715 17807
imp 17687 17808
imp 17671 17809
imp 17656 17810
imp 17641 17811
all 17812
* 5342 1429
s 17814
= 317 17815
imp 17816 89
all 17817
imp 17818 89
* 1 17815
+ 17820 0
= 1458 17821
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
imp 17819 17826
imp 17827 89
* 5342 1527
s 17829
= 317 17830
imp 17831 89
all 17832
imp 17833 89
* 1 17830
+ 17835 0
= 1466 17836
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
imp 17834 17841
imp 17842 89
* 5342 809
s 17844
= 317 17845
imp 17846 89
all 17847
imp 17848 89
* 1 17845
+ 17850 0
= 1418 17851
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
imp 17849 17856
imp 17857 89
* 5342 605
s 17859
= 6446 17860
imp 17861 89
all 17862
imp 17863 89
* 1 17860
+ 17865 4445
= 776 17866
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
imp 17864 17871
imp 17872 89
imp 6622 1410
imp 1566 6644
all 17875
all 17876
imp 17877 3369
imp 17878 89
imp 17879 89
imp 262 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
imp 17888 1262
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
imp 17893 6692
imp 17894 89
imp 17895 89
imp 3389 17896
imp 17897 89
imp 17898 89
imp 17874 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 6617 17904
imp 6705 1130
imp 17906 89
imp 17905 17907
imp 17908 89
imp 17909 89
imp 1323 17910
imp 17911 89
imp 17912 89
all 17913
imp 17914 89
imp 6622 1130
imp 1757 6644
all 17917
all 17918
imp 17919 2084
imp 17920 89
imp 17921 89
imp 262 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
all 17928
imp 17929 89
imp 17930 1262
imp 17931 89
imp 17932 89
all 17933
imp 17934 89
imp 17935 6692
imp 17936 89
imp 17937 89
imp 3252 17938
imp 17939 89
imp 17940 89
imp 17916 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
imp 6617 17946
imp 6705 1023
imp 17948 89
imp 17947 17949
imp 17950 89
imp 17951 89
imp 1323 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
imp 14839 1262
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
imp 17962 6692
imp 17963 89
imp 17964 89
imp 1246 17965
imp 17966 89
imp 17967 89
imp 14824 17968
imp 17969 89
imp 17970 89
all 17971
imp 17972 89
imp 6617 17973
imp 17974 14861
imp 17975 89
imp 17976 89
imp 1323 17977
imp 17978 89
imp 17979 89
all 17980
imp 17981 89
+ 6128 1420
+ 17983 4425
+ 1458 17
+ 17985 5
= 17984 17986
imp 17982 17987
imp 17957 17988
imp 17915 17989
imp 17873 17990
imp 17858 17991
imp 17843 17992
imp 17828 17993
all 17994
all 17995
* 5658 1458
s 17997
= 317 17998
imp 17999 89
all 18000
imp 18001 89
* 1 17998
+ 18003 0
= 1420 18004
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
imp 18002 18009
imp 18010 89
* 5658 1466
s 18012
= 317 18013
imp 18014 89
all 18015
imp 18016 89
* 1 18013
+ 18018 0
= 1429 18019
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
imp 18017 18024
imp 18025 89
* 5658 1418
s 18027
= 317 18028
imp 18029 89
all 18030
imp 18031 89
* 1 18028
+ 18033 0
= 1527 18034
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
imp 18032 18039
imp 18040 89
* 5658 776
s 18042
= 648 18043
imp 18044 89
all 18045
imp 18046 89
* 1 18043
+ 18048 142
= 809 18049
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
imp 18047 18054
imp 18055 89
imp 6949 1410
imp 1566 6967
all 18058
all 18059
imp 18060 3369
imp 18061 89
imp 18062 89
imp 262 18063
imp 18064 89
imp 18065 89
all 18066
imp 18067 89
imp 18068 89
all 18069
imp 18070 89
imp 18071 1262
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
imp 18076 7012
imp 18077 89
imp 18078 89
imp 3389 18079
imp 18080 89
imp 18081 89
imp 18057 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 6944 18087
imp 7025 1130
imp 18089 89
imp 18088 18090
imp 18091 89
imp 18092 89
imp 1323 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 15967 1262
imp 18099 89
imp 18100 89
all 18101
imp 18102 89
imp 18103 7012
imp 18104 89
imp 18105 89
imp 3252 18106
imp 18107 89
imp 18108 89
imp 15952 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 6944 18114
imp 18115 15986
imp 18116 89
imp 18117 89
imp 1323 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
imp 14952 1262
imp 18124 89
imp 18125 89
all 18126
imp 18127 89
imp 18128 7012
imp 18129 89
imp 18130 89
imp 1246 18131
imp 18132 89
imp 18133 89
imp 14936 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 6944 18139
imp 18140 14977
imp 18141 89
imp 18142 89
imp 1323 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
+ 6133 4420
+ 18149 127
+ 1420 17
+ 18151 5
= 18150 18152
imp 18148 18153
imp 18123 18154
imp 18098 18155
imp 18056 18156
imp 18041 18157
imp 18026 18158
imp 18011 18159
all 18160
all 18161
all 18162
* 6554 1420
s 18164
= 317 18165
imp 18166 89
all 18167
imp 18168 89
* 1 18165
+ 18170 0
= 4420 18171
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
imp 18169 18176
imp 18177 89
* 6554 1429
s 18179
= 317 18180
imp 18181 89
all 18182
imp 18183 89
* 1 18180
+ 18185 0
= 1458 18186
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
imp 18184 18191
imp 18192 89
* 6554 1527
s 18194
= 1428 18195
imp 18196 89
all 18197
imp 18198 89
* 1 18195
+ 18200 450
= 1466 18201
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
imp 18199 18206
imp 18207 89
* 6554 809
s 18209
= 648 18210
imp 18211 89
all 18212
imp 18213 89
* 1 18210
+ 18215 142
= 1418 18216
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
imp 18214 18221
imp 18222 89
imp 1323 17156
imp 18224 89
imp 18225 89
all 18226
imp 18227 89
imp 1323 17192
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
imp 18233 17228
imp 18228 18234
imp 18223 18235
imp 18208 18236
imp 18193 18237
imp 18178 18238
all 18239
all 18240
all 18241
all 18242
* 7156 4420
s 18244
= 317 18245
imp 18246 89
all 18247
imp 18248 89
* 1 18245
+ 18250 0
= 4425 18251
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
imp 18249 18256
imp 18257 89
* 7156 1458
s 18259
= 5058 18260
imp 18261 89
all 18262
imp 18263 89
* 1 18260
+ 18265 598
= 1420 18266
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
imp 18264 18271
imp 18272 89
* 7156 1466
s 18274
= 1428 18275
imp 18276 89
all 18277
imp 18278 89
* 1 18275
+ 18280 450
= 1429 18281
imp 18282 89
all 18283
imp 18284 89
imp 18285 89
imp 18279 18286
imp 18287 89
* 7156 1418
s 18289
= 648 18290
imp 18291 89
all 18292
imp 18293 89
* 1 18290
+ 18295 142
= 1527 18296
imp 18297 89
all 18298
imp 18299 89
imp 18300 89
imp 18294 18301
imp 18302 89
imp 8216 1410
imp 1566 8233
all 18305
all 18306
imp 18307 3369
imp 18308 89
imp 18309 89
imp 262 18310
imp 18311 89
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
imp 18318 1262
imp 18319 89
imp 18320 89
all 18321
imp 18322 89
imp 18323 8265
imp 18324 89
imp 18325 89
imp 3389 18326
imp 18327 89
imp 18328 89
imp 18304 18329
imp 18330 89
imp 18331 89
all 18332
imp 18333 89
imp 8211 18334
imp 8278 1130
imp 18336 89
imp 18335 18337
imp 18338 89
imp 18339 89
imp 1323 18340
imp 18341 89
imp 18342 89
all 18343
imp 18344 89
imp 15182 1262
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
imp 18350 8265
imp 18351 89
imp 18352 89
imp 3252 18353
imp 18354 89
imp 18355 89
imp 15165 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 8211 18361
imp 18362 15209
imp 18363 89
imp 18364 89
imp 17172 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 15228 1262
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 18375 8265
imp 18376 89
imp 18377 89
imp 1246 18378
imp 18379 89
imp 18380 89
imp 15212 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 8211 18386
imp 18387 15253
imp 18388 89
imp 18389 89
imp 3380 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
+ 1 4591
+ 18396 4445
+ 18397 127
+ 4425 17
+ 18399 5
= 18398 18400
imp 18395 18401
imp 18370 18402
imp 18345 18403
imp 18303 18404
imp 18288 18405
imp 18273 18406
imp 18258 18407
all 18408
all 18409
all 18410
all 18411
all 18412
* 6723 4425
s 18414
= 1405 18415
imp 18416 89
all 18417
imp 18418 89
* 1 18415
+ 18420 605
= 4445 18421
imp 18422 89
all 18423
imp 18424 89
imp 18425 89
imp 18419 18426
imp 18427 89
* 6723 1420
s 18429
= 5058 18430
imp 18431 89
all 18432
imp 18433 89
* 1 18430
+ 18435 598
= 4420 18436
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
imp 18434 18441
imp 18442 89
* 6723 1429
s 18444
= 1428 18445
imp 18446 89
all 18447
imp 18448 89
* 1 18445
+ 18450 450
= 1458 18451
imp 18452 89
all 18453
imp 18454 89
imp 18455 89
imp 18449 18456
imp 18457 89
* 6723 1527
s 18459
= 648 18460
imp 18461 89
all 18462
imp 18463 89
* 1 18460
+ 18465 142
= 1466 18466
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
imp 18464 18471
imp 18472 89
imp 8813 1410
imp 1566 5054
all 18475
all 18476
imp 18477 3369
imp 18478 89
imp 18479 89
imp 262 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18488 1262
imp 18489 89
imp 18490 89
all 18491
imp 18492 89
imp 18493 8846
imp 18494 89
imp 18495 89
imp 3389 18496
imp 18497 89
imp 18498 89
imp 18474 18499
imp 18500 89
imp 18501 89
all 18502
imp 18503 89
imp 8808 18504
imp 8859 1130
imp 18506 89
imp 18505 18507
imp 18508 89
imp 18509 89
imp 17119 18510
imp 18511 89
imp 18512 89
all 18513
imp 18514 89
imp 15317 1262
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
imp 18520 8846
imp 18521 89
imp 18522 89
imp 3252 18523
imp 18524 89
imp 18525 89
imp 15303 18526
imp 18527 89
imp 18528 89
all 18529
imp 18530 89
imp 8808 18531
imp 18532 15339
imp 18533 89
imp 18534 89
imp 17172 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 15356 1262
imp 18541 89
imp 18542 89
all 18543
imp 18544 89
imp 18545 8846
imp 18546 89
imp 18547 89
imp 1246 18548
imp 18549 89
imp 18550 89
imp 15342 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 8808 18556
imp 18557 15378
imp 18558 89
imp 18559 89
imp 3380 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
+ 1 4437
+ 18566 4591
+ 18567 127
+ 4445 17
+ 18569 5
= 18568 18570
imp 18565 18571
imp 18540 18572
imp 18515 18573
imp 18473 18574
imp 18458 18575
imp 18443 18576
imp 18428 18577
all 18578
all 18579
all 18580
all 18581
all 18582
all 18583
= 15947 4420
imp 18585 89
all 18586
imp 18587 89
= 8 4425
imp 18589 89
all 18590
imp 18591 89
* 1570 4445
s 18593
= 1405 18594
imp 18595 89
all 18596
imp 18597 89
* 1 18594
+ 18599 605
= 4591 18600
imp 18601 89
all 18602
imp 18603 89
imp 18604 89
imp 18598 18605
imp 18606 89
* 1570 4420
s 18608
= 5058 18609
imp 18610 89
all 18611
imp 18612 89
* 1 18609
+ 18614 598
= 4425 18615
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
imp 18613 18620
imp 18621 89
* 1570 1458
s 18623
= 1428 18624
imp 18625 89
all 18626
imp 18627 89
* 1 18624
+ 18629 450
= 1420 18630
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
imp 18628 18635
imp 18636 89
* 1570 1466
s 18638
= 648 18639
imp 18640 89
all 18641
imp 18642 89
* 1 18639
+ 18644 142
= 1429 18645
imp 18646 89
all 18647
imp 18648 89
imp 18649 89
imp 18643 18650
imp 18651 89
imp 9375 1410
imp 1566 9394
all 18654
all 18655
imp 18656 3369
imp 18657 89
imp 18658 89
imp 262 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
imp 18664 89
all 18665
imp 18666 89
imp 18667 1262
imp 18668 89
imp 18669 89
all 18670
imp 18671 89
imp 18672 9426
imp 18673 89
imp 18674 89
imp 3389 18675
imp 18676 89
imp 18677 89
imp 18653 18678
imp 18679 89
imp 18680 89
all 18681
imp 18682 89
imp 9370 18683
imp 9439 1130
imp 18685 89
imp 18684 18686
imp 18687 89
imp 18688 89
imp 17119 18689
imp 18690 89
imp 18691 89
all 18692
imp 18693 89
imp 9375 1130
imp 1757 9394
all 18696
all 18697
imp 18698 2084
imp 18699 89
imp 18700 89
imp 262 18701
imp 18702 89
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18709 1262
imp 18710 89
imp 18711 89
all 18712
imp 18713 89
imp 18714 9426
imp 18715 89
imp 18716 89
imp 3252 18717
imp 18718 89
imp 18719 89
imp 18695 18720
imp 18721 89
imp 18722 89
all 18723
imp 18724 89
imp 9370 18725
imp 9439 1023
imp 18727 89
imp 18726 18728
imp 18729 89
imp 18730 89
imp 17172 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
imp 9375 1023
imp 1207 9394
all 18738
all 18739
imp 18740 1226
imp 18741 89
imp 18742 89
imp 262 18743
imp 18744 89
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
all 18749
imp 18750 89
imp 18751 1262
imp 18752 89
imp 18753 89
all 18754
imp 18755 89
imp 18756 9426
imp 18757 89
imp 18758 89
imp 1246 18759
imp 18760 89
imp 18761 89
imp 18737 18762
imp 18763 89
imp 18764 89
all 18765
imp 18766 89
imp 9370 18767
imp 9439 1021
imp 18769 89
imp 18768 18770
imp 18771 89
imp 18772 89
imp 3380 18773
imp 18774 89
imp 18775 89
all 18776
imp 18777 89
+ 15698 4437
+ 18779 127
+ 4591 17
+ 18781 5
= 18780 18782
imp 18778 18783
imp 18736 18784
imp 18694 18785
imp 18652 18786
imp 18637 18787
imp 18622 18788
imp 18607 18789
all 18790
all 18791
all 18792
all 18793
all 18794
all 18795
all 18796
imp 18592 18797
spec 18798 1420 5378
spec 107 1420 5378
mp 18588 18799 18800
spec 18584 0 18801
spec 18413 0 18802
spec 18243 0 18803
spec 18163 1458 18804
spec 17996 17 18805
spec 17813 5 18806
spec 17626 1 18807
mp 17504 18808 5378
mp 17489 18809 5378
mp 17474 18810 5378
mp 17459 18811 5378
mp 17333 18812 5378
mp 17425 18813 5378
mp 17309 18814 5378
subst 17323 17325 1527 17444 18815
= 17315 17616
spec 17376 1 17377
mp 17309 18818 5378
subst 4088 1 0 18819 16211
+ 1429 1458
+ 1466 18821
+ 0 1429
+ 18823 1466
+ 18824 1458
+ 0 1458
+ 18826 1429
+ 18827 1420
= 1 18828
= 18828 1
+ 1466 1429
+ 18831 1458
+ 18821 1
+ 1458 1
+ 1429 18834
= 18833 18835
+ 1458 5
+ 18837 1
+ 1458 8
= 18838 18839
all 18840
spec 23 1466 5378
spec 18841 1429 18842
spec 18836 1458 18843
= 18828 17800
= 18827 1
= 18834 17614
spec 15 1429 5378
spec 18847 1466 18848
= 18827 17317
spec 3 1429 5378
refl 18824
law 18852
subst 18850 18823 1429 18851 18853
subst 18846 10966 18831 18849 18854
refl 18825
law 18856
subst 18845 18824 18831 18855 18857
subst 18830 18832 18822 18844 18858
subst 18829 18825 18822 18859 18857
= 17315 17800
refl 17313
law 18862
subst 18861 10966 18831 18849 18863
subst 17316 18832 18822 18844 18864
subst 17316 18822 18825 18860 18865
subst 18817 0 1 18820 18866
subst 17316 17319 1527 18816 18867
mp 17314 5378 18868
intro 18869
gen 18870
mp 17311 17312 18871
intro 18872
dne 18873
mp 17267 5378 18874
intro 18875
gen 18876
mp 17264 17265 18877
intro 18878
dne 18879
mp 17257 5378 18880
intro 18881
gen 18882
mp 17250 17255 18883
intro 18884
dne 18885
intro 18886
= 7 1458
imp 18888 89
all 18889
imp 18890 89
* 3443 1420
s 18892
= 1405 18893
imp 18894 89
all 18895
imp 18896 89
* 1 18893
+ 18898 605
= 4420 18899
imp 18900 89
all 18901
imp 18902 89
imp 18903 89
imp 18897 18904
imp 18905 89
* 3443 1429
s 18907
= 5058 18908
imp 18909 89
all 18910
imp 18911 89
* 1 18908
+ 18913 598
= 1458 18914
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
imp 18912 18919
imp 18920 89
* 3443 1527
s 18922
= 1428 18923
imp 18924 89
all 18925
imp 18926 89
* 1 18923
+ 18928 450
= 1466 18929
imp 18930 89
all 18931
imp 18932 89
imp 18933 89
imp 18927 18934
imp 18935 89
* 3443 809
s 18937
= 648 18938
imp 18939 89
all 18940
imp 18941 89
* 1 18938
+ 18943 142
= 1418 18944
imp 18945 89
all 18946
imp 18947 89
imp 18948 89
imp 18942 18949
imp 18950 89
imp 18951 17230
imp 18936 18952
imp 18921 18953
imp 18906 18954
all 18955
all 18956
all 18957
all 18958
all 18959
all 18960
all 18961
imp 18891 18962
imp 17242 18963
all 18964
= 2 1429
imp 18966 89
all 18967
imp 18968 89
= 1405 6557
imp 18970 89
all 18971
imp 18972 89
+ 6562 605
= 1420 18974
imp 18975 89
all 18976
imp 18977 89
imp 18978 89
imp 18973 18979
imp 18980 89
= 5058 6540
imp 18982 89
all 18983
imp 18984 89
+ 6545 598
= 1429 18986
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
imp 18985 18991
imp 18992 89
= 1428 6524
imp 18994 89
all 18995
imp 18996 89
+ 6529 450
= 1527 18998
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
imp 18997 19003
imp 19004 89
= 648 6508
imp 19006 89
all 19007
imp 19008 89
+ 6513 142
= 809 19010
imp 19011 89
all 19012
imp 19013 89
imp 19014 89
imp 19009 19015
imp 19016 89
imp 17119 18093
imp 19018 89
imp 19019 89
all 19020
imp 19021 89
imp 17172 18118
imp 19023 89
imp 19024 89
all 19025
imp 19026 89
imp 3380 18143
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 19032 18153
imp 19027 19033
imp 19022 19034
imp 19017 19035
imp 19005 19036
imp 18993 19037
imp 18981 19038
all 19039
all 19040
all 19041
all 19042
all 19043
all 19044
all 19045
imp 18969 19046
ind 17242
+ 5 4445
+ 19049 4425
+ 19050 142
+ 15947 17
= 19051 19052
imp 6949 15989
imp 1021 15989
imp 6719 6967
all 19056
all 19057
imp 19058 6739
imp 19059 89
imp 19060 89
imp 262 19061
imp 19062 89
imp 19063 89
all 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
imp 19069 1262
imp 19070 89
imp 19071 89
all 19072
imp 19073 89
imp 19074 7012
imp 19075 89
imp 19076 89
imp 19055 19077
imp 19078 89
imp 19079 89
imp 19054 19080
imp 19081 89
imp 19082 89
all 19083
imp 19084 89
imp 6944 19085
imp 7025 12085
imp 19087 89
imp 19086 19088
imp 19089 89
imp 19090 89
imp 6933 19091
imp 19092 89
imp 19093 89
all 19094
imp 19095 89
imp 6933 18093
imp 19097 89
imp 19098 89
all 19099
imp 19100 89
imp 7607 2795
imp 1531 7625
all 19103
all 19104
imp 19105 6085
imp 19106 89
imp 19107 89
imp 262 19108
imp 19109 89
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
all 19114
imp 19115 89
imp 19116 1262
imp 19117 89
imp 19118 89
all 19119
imp 19120 89
imp 19121 7657
imp 19122 89
imp 19123 89
imp 17567 19124
imp 19125 89
imp 19126 89
imp 19102 19127
imp 19128 89
imp 19129 89
all 19130
imp 19131 89
imp 7602 19132
imp 7670 1410
imp 19134 89
imp 19133 19135
imp 19136 89
imp 19137 89
imp 7591 19138
imp 19139 89
imp 19140 89
all 19141
imp 19142 89
imp 7591 17217
imp 19144 89
imp 19145 89
all 19146
imp 19147 89
= 127 1
imp 19148 19149
imp 19143 19150
imp 8200 18365
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
imp 8200 18390
imp 19157 89
imp 19158 89
all 19159
imp 19160 89
imp 19161 119
imp 19156 19162
all 19163
imp 8797 3278
imp 19165 89
imp 19166 89
all 19167
imp 19168 89
imp 8797 3305
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
imp 19174 119
imp 19169 19175
all 19176
all 19177
spec 3315 5132 5378
spec 19178 5475 19179
spec 19164 17 19180
spec 19151 4425 19181
imp 858 19138
imp 19183 89
imp 19184 89
all 19185
imp 19186 89
= 5124 7159
imp 19188 89
all 19189
imp 19190 89
+ 7164 776
= 4420 19192
imp 19193 89
all 19194
imp 19195 89
imp 19196 89
imp 19191 19197
imp 19198 89
= 7 7159
imp 19200 89
all 19201
imp 19202 89
+ 7164 5
= 4420 19204
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
imp 19203 19209
imp 19210 89
= 605 1
imp 19211 19212
imp 19199 19213
= 184 7803
imp 19215 89
all 19216
imp 19217 89
+ 7808 17
= 4425 19219
imp 19220 89
all 19221
imp 19222 89
imp 19223 89
imp 19218 19224
imp 19225 89
= 7 7803
imp 19227 89
all 19228
imp 19229 89
+ 7808 5
= 4425 19231
imp 19232 89
all 19233
imp 19234 89
imp 19235 89
imp 19230 19236
imp 19237 89
imp 19238 119
imp 19226 19239
all 19240
* 384 4425
s 19242
= 184 19243
imp 19244 89
all 19245
imp 19246 89
* 1 19243
+ 19248 17
= 4445 19249
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
imp 19247 19254
imp 19255 89
= 7 19243
imp 19257 89
all 19258
imp 19259 89
+ 19248 5
= 4445 19261
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
imp 19260 19266
imp 19267 89
imp 19268 119
imp 19256 19269
all 19270
all 19271
= 4591 548
imp 19273 89
all 19274
imp 19275 89
imp 19276 89
imp 546 19277
imp 19278 89
= 4591 703
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
imp 702 19284
imp 19285 89
imp 19286 119
imp 19279 19287
all 19288
all 19289
all 19290
spec 716 1458 5378
spec 19291 1429 19292
spec 19272 0 19293
spec 19241 598 19294
spec 19214 5132 19295
mp 18981 19296 5378
mp 7828 19297 5378
subst 19187 598 5132 19298 5378
mp 19101 19182 19299
mp 19096 19300 5378
subst 1238 17 4425 19301 15782
+ 4420 4445
+ 19303 1
= 19051 19304
imp 6949 12085
imp 12091 6967
all 19307
all 19308
imp 19309 12107
imp 19310 89
imp 19311 89
imp 262 19312
imp 19313 89
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
imp 19320 1262
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
imp 19325 7012
imp 19326 89
imp 19327 89
imp 12087 19328
imp 19329 89
imp 19330 89
imp 19306 19331
imp 19332 89
imp 19333 89
all 19334
imp 19335 89
imp 6944 19336
imp 7025 11553
imp 19338 89
imp 19337 19339
imp 19340 89
imp 19341 89
imp 6841 19342
imp 19343 89
imp 19344 89
all 19345
imp 19346 89
imp 6841 18118
imp 19348 89
imp 19349 89
all 19350
imp 19351 89
imp 6933 17156
imp 19353 89
imp 19354 89
all 19355
imp 19356 89
imp 6933 17217
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
imp 19362 2592
imp 19357 19363
imp 7591 18365
imp 19365 89
imp 19366 89
all 19367
imp 19368 89
imp 7591 18390
imp 19370 89
imp 19371 89
all 19372
imp 19373 89
imp 19374 119
imp 19369 19375
all 19376
imp 8200 3278
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
imp 8200 3305
imp 19383 89
imp 19384 89
all 19385
imp 19386 89
imp 19387 119
imp 19382 19388
all 19389
all 19390
spec 3315 4437 5378
spec 19391 5475 19392
spec 19377 5 19393
spec 19364 4420 19394
imp 858 17156
imp 19396 89
imp 19397 89
all 19398
imp 19399 89
= 6555 6540
imp 19401 89
all 19402
imp 19403 89
+ 6545 5132
= 1429 19405
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
imp 19404 19410
imp 19411 89
= 1405 7174
imp 19413 89
all 19414
imp 19415 89
+ 7179 605
= 1458 19417
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
imp 19416 19422
imp 19423 89
= 7 7174
imp 19425 89
all 19426
imp 19427 89
+ 7179 5
= 1458 19429
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
imp 19428 19434
imp 19435 89
= 598 1
imp 19436 19437
imp 19424 19438
= 184 6557
imp 19440 89
all 19441
imp 19442 89
+ 6562 17
= 1420 19444
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
imp 19443 19449
imp 19450 89
= 7 6557
imp 19452 89
all 19453
imp 19454 89
+ 6562 5
= 1420 19456
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
imp 19455 19461
imp 19462 89
imp 19463 119
imp 19451 19464
all 19465
* 384 1420
s 19467
= 184 19468
imp 19469 89
all 19470
imp 19471 89
* 1 19468
+ 19473 17
= 4420 19474
imp 19475 89
all 19476
imp 19477 89
imp 19478 89
imp 19472 19479
imp 19480 89
= 7 19468
imp 19482 89
all 19483
imp 19484 89
+ 19473 5
= 4420 19486
imp 19487 89
all 19488
imp 19489 89
imp 19490 89
imp 19485 19491
imp 19492 89
imp 19493 119
imp 19481 19494
all 19495
all 19496
= 4425 548
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
imp 546 19502
imp 19503 89
= 4425 703
imp 19505 89
all 19506
imp 19507 89
imp 19508 89
imp 702 19509
imp 19510 89
imp 19511 119
imp 19504 19512
all 19513
all 19514
all 19515
spec 716 1466 5378
spec 19516 1527 19517
spec 19497 0 19518
spec 19466 450 19519
spec 19439 4437 19520
mp 18993 19521 5378
mp 19412 19522 5378
subst 19400 450 4437 19523 5378
mp 19352 19395 19524
mp 19347 19525 5378
subst 1118 5 4420 19526 17429
+ 17223 142
+ 19303 4425
= 19528 19529
imp 6949 11553
imp 11559 6967
all 19532
all 19533
imp 19534 11591
imp 19535 89
imp 19536 89
imp 262 19537
imp 19538 89
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
all 19543
imp 19544 89
imp 19545 1262
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
imp 19550 7012
imp 19551 89
imp 19552 89
imp 11555 19553
imp 19554 89
imp 19555 89
imp 19531 19556
imp 19557 89
imp 19558 89
all 19559
imp 19560 89
imp 6944 19561
imp 7025 11039
imp 19563 89
imp 19562 19564
imp 19565 89
imp 19566 89
imp 7113 19567
imp 19568 89
imp 19569 89
all 19570
imp 19571 89
imp 7113 18143
imp 19573 89
imp 19574 89
all 19575
imp 19576 89
imp 7758 17192
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 7758 17217
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
imp 19587 119
imp 19582 19588
imp 8366 18365
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
imp 8366 18390
imp 19595 89
imp 19596 89
all 19597
imp 19598 89
imp 19599 119
imp 19594 19600
all 19601
imp 8947 3278
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 8947 3305
imp 19608 89
imp 19609 89
all 19610
imp 19611 89
imp 19612 119
imp 19607 19613
all 19614
all 19615
spec 3315 5611 5378
spec 19616 5475 19617
spec 19602 1 19618
spec 19589 1420 19619
imp 858 17192
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
= 7188 6524
imp 19626 89
all 19627
imp 19628 89
+ 6529 5476
= 1527 19630
imp 19631 89
all 19632
imp 19633 89
imp 19634 89
imp 19629 19635
imp 19636 89
= 5058 7190
imp 19638 89
all 19639
imp 19640 89
+ 7195 598
= 1466 19642
imp 19643 89
all 19644
imp 19645 89
imp 19646 89
imp 19641 19647
imp 19648 89
= 7 7190
imp 19650 89
all 19651
imp 19652 89
+ 7195 5
= 1466 19654
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
imp 19653 19659
imp 19660 89
= 450 1
imp 19661 19662
imp 19649 19663
= 184 6540
imp 19665 89
all 19666
imp 19667 89
+ 6545 17
= 1429 19669
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
imp 19668 19674
imp 19675 89
= 7 6540
imp 19677 89
all 19678
imp 19679 89
+ 6545 5
= 1429 19681
imp 19682 89
all 19683
imp 19684 89
imp 19685 89
imp 19680 19686
imp 19687 89
imp 19688 119
imp 19676 19689
all 19690
* 384 1429
s 19692
= 184 19693
imp 19694 89
all 19695
imp 19696 89
* 1 19693
+ 19698 17
= 1458 19699
imp 19700 89
all 19701
imp 19702 89
imp 19703 89
imp 19697 19704
imp 19705 89
= 7 19693
imp 19707 89
all 19708
imp 19709 89
+ 19698 5
= 1458 19711
imp 19712 89
all 19713
imp 19714 89
imp 19715 89
imp 19710 19716
imp 19717 89
imp 19718 119
imp 19706 19719
all 19720
all 19721
= 1420 548
imp 19723 89
all 19724
imp 19725 89
imp 19726 89
imp 546 19727
imp 19728 89
= 1420 703
imp 19730 89
all 19731
imp 19732 89
imp 19733 89
imp 702 19734
imp 19735 89
imp 19736 119
imp 19729 19737
all 19738
all 19739
all 19740
spec 716 1418 5378
spec 19741 809 19742
spec 19722 0 19743
spec 19691 142 19744
spec 19664 5611 19745
mp 19005 19746 5378
mp 19637 19747 5378
subst 19625 142 5611 19748 5378
mp 19577 19620 19749
mp 19572 19750 5378
subst 4088 1 1420 19751 16211
+ 19529 1
= 19753 19529
* 51 809
s 19755
= 1428 19756
imp 19757 89
all 19758
imp 19759 89
* 1 19756
+ 19761 450
= 1418 19762
imp 19763 89
all 19764
imp 19765 89
imp 19766 89
imp 19760 19767
imp 19768 89
= 7 19756
imp 19770 89
all 19771
imp 19772 89
+ 19761 5
= 1418 19774
imp 19775 89
all 19776
imp 19777 89
imp 19778 89
imp 19773 19779
imp 19780 89
= 142 1
imp 19781 19782
imp 19769 19783
= 184 6524
imp 19785 89
all 19786
imp 19787 89
+ 6529 17
= 1527 19789
imp 19790 89
all 19791
imp 19792 89
imp 19793 89
imp 19788 19794
imp 19795 89
= 7 6524
imp 19797 89
all 19798
imp 19799 89
+ 6529 5
= 1527 19801
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
imp 19800 19806
imp 19807 89
imp 19808 119
imp 19796 19809
all 19810
* 384 1527
s 19812
= 184 19813
imp 19814 89
all 19815
imp 19816 89
* 1 19813
+ 19818 17
= 1466 19819
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
imp 19817 19824
imp 19825 89
= 7 19813
imp 19827 89
all 19828
imp 19829 89
+ 19818 5
= 1466 19831
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
imp 19830 19836
imp 19837 89
imp 19838 119
imp 19826 19839
all 19840
all 19841
= 1429 548
imp 19843 89
all 19844
imp 19845 89
imp 19846 89
imp 546 19847
imp 19848 89
= 1429 703
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
imp 702 19854
imp 19855 89
imp 19856 119
imp 19849 19857
all 19858
all 19859
all 19860
spec 716 776 5378
spec 19861 605 19862
spec 19842 0 19863
spec 19811 127 19864
spec 19784 0 19865
mp 19017 19866 5378
mp 6521 19867 5378
subst 3244 127 0 19868 16199
+ 19529 0
= 19870 1
+ 4420 4425
+ 1420 19872
+ 1420 4425
+ 19874 4420
= 1 19529
= 19529 1
+ 4425 4420
+ 1420 19878
+ 4420 4700
= 19880 15947
= 4489 6129
spec 15 4425 5378
spec 19882 4420 19883
refl 19879
law 19885
subst 19881 19878 19872 19884 19886
+ 4420 4489
= 19304 19888
+ 4425 5
+ 19890 1
+ 4425 8
= 19891 19892
all 19893
spec 23 1420 5378
spec 19894 4425 19895
spec 19889 4420 19896
subst 19877 19879 19873 19887 19897
refl 19875
law 19899
subst 19876 19875 19873 19898 19900
+ 19873 0
add0 19873
law 19903
= 19870 17436
+ 19875 0
refl 19906
law 19907
subst 19905 19875 19873 19898 19908
subst 19871 19902 19873 19904 19909
subst 19871 19873 19875 19901 19910
subst 19754 0 127 19869 19911
subst 19530 1420 1 19752 19912
subst 19305 4420 5 19527 19913
subst 19053 4425 17 19302 19914
intro 19915
intro 19916
intro 19917
intro 19918
intro 19919
intro 19920
intro 19921
gen 19922
gen 19923
gen 19924
gen 19925
gen 19926
gen 19927
gen 19928
intro 19929
mp 19047 19048 19930
* 1535 4420
s 19932
= 7 19933
imp 19934 89
all 19935
imp 19936 89
* 1 19933
+ 19938 5
= 4425 19939
imp 19940 89
all 19941
imp 19942 89
imp 19943 89
imp 19937 19944
imp 19945 89
imp 19946 89
all 19947
* 183 4425
s 19949
= 7 19950
imp 19951 89
all 19952
imp 19953 89
* 1 19950
+ 19955 5
= 4445 19956
imp 19957 89
all 19958
imp 19959 89
imp 19960 89
imp 19954 19961
imp 19962 89
imp 19963 89
all 19964
imp 19965 89
= 4591 274
imp 19967 89
all 19968
imp 19969 89
imp 19970 89
imp 272 19971
imp 19972 89
imp 19973 89
all 19974
imp 19975 89
all 19976
spec 421 1420 5378
spec 19977 1458 19978
spec 19966 605 19979
+ 5 4591
+ 19981 4445
+ 19982 142
+ 4425 127
+ 19984 17
= 19983 19985
* 3435 1420
s 19987
= 7 19988
imp 19989 89
all 19990
imp 19991 89
* 1 19988
+ 19993 5
= 4420 19994
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
imp 19992 19999
imp 20000 89
imp 20001 89
all 20002
* 183 4420
s 20004
= 7 20005
imp 20006 89
all 20007
imp 20008 89
* 1 20005
+ 20010 5
= 4425 20011
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
imp 20009 20016
imp 20017 89
imp 20018 89
all 20019
imp 20020 89
= 4445 274
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
imp 272 20026
imp 20027 89
imp 20028 89
all 20029
imp 20030 89
all 20031
spec 421 1458 5378
spec 20032 1429 20033
spec 20021 776 20034
+ 17 4437
+ 20036 4591
+ 20037 450
+ 4445 142
+ 20039 127
= 20038 20040
* 1672 1458
s 20042
= 7 20043
imp 20044 89
all 20045
imp 20046 89
* 1 20043
+ 20048 5
= 1420 20049
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
imp 20047 20054
imp 20055 89
imp 20056 89
all 20057
* 183 1420
s 20059
= 7 20060
imp 20061 89
all 20062
imp 20063 89
* 1 20060
+ 20065 5
= 4420 20066
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
imp 20064 20071
imp 20072 89
imp 20073 89
all 20074
imp 20075 89
= 4425 274
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
imp 272 20081
imp 20082 89
imp 20083 89
all 20084
imp 20085 89
all 20086
spec 421 1429 5378
spec 20087 1466 20088
spec 20076 809 20089
+ 127 5132
+ 20091 4437
+ 20092 598
+ 4591 450
+ 20094 142
= 20093 20095
* 1467 1429
s 20097
= 7 20098
imp 20099 89
all 20100
imp 20101 89
* 1 20098
+ 20103 5
= 1458 20104
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
imp 20102 20109
imp 20110 89
imp 20111 89
all 20112
* 183 1458
s 20114
= 7 20115
imp 20116 89
all 20117
imp 20118 89
* 1 20115
+ 20120 5
= 1420 20121
imp 20122 89
all 20123
imp 20124 89
imp 20125 89
imp 20119 20126
imp 20127 89
imp 20128 89
all 20129
imp 20130 89
= 4420 274
imp 20132 89
all 20133
imp 20134 89
imp 20135 89
imp 272 20136
imp 20137 89
imp 20138 89
all 20139
imp 20140 89
all 20141
spec 421 1466 5378
spec 20142 1527 20143
spec 20131 1418 20144
+ 142 5475
+ 20146 5132
+ 20147 605
+ 4437 598
+ 20149 450
= 20148 20150
imp 10501 1023
imp 1207 10520
all 20153
all 20154
imp 20155 1226
imp 20156 89
imp 20157 89
imp 262 20158
imp 20159 89
imp 20160 89
all 20161
imp 20162 89
imp 20163 89
all 20164
imp 20165 89
imp 20166 1262
imp 20167 89
imp 20168 89
all 20169
imp 20170 89
imp 20171 10552
imp 20172 89
imp 20173 89
imp 1246 20174
imp 20175 89
imp 20176 89
imp 20152 20177
imp 20178 89
imp 20179 89
all 20180
imp 20181 89
imp 10496 20182
imp 10565 1021
imp 20184 89
imp 20183 20185
imp 20186 89
imp 20187 89
imp 3380 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
imp 20193 89
all 20194
imp 17172 1289
imp 20196 89
imp 20197 89
all 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
spec 1298 127 5378
spec 20203 5093 20204
+ 450 4501
+ 20206 5475
+ 20207 776
+ 5132 605
+ 20209 598
= 20208 20210
imp 11038 1023
imp 1207 11057
all 20213
all 20214
imp 20215 1226
imp 20216 89
imp 20217 89
imp 262 20218
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
imp 20223 89
all 20224
imp 20225 89
imp 20226 1262
imp 20227 89
imp 20228 89
all 20229
imp 20230 89
imp 20231 11089
imp 20232 89
imp 20233 89
imp 1246 20234
imp 20235 89
imp 20236 89
imp 20212 20237
imp 20238 89
imp 20239 89
all 20240
imp 20241 89
imp 11033 20242
imp 11102 1021
imp 20244 89
imp 20243 20245
imp 20246 89
imp 20247 89
imp 3380 20248
imp 20249 89
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
all 20254
spec 20203 4978 20204
+ 598 5399
+ 20257 4501
+ 20258 809
+ 5475 776
+ 20260 605
= 20259 20261
imp 11552 1023
imp 1207 11575
all 20264
all 20265
imp 20266 1226
imp 20267 89
imp 20268 89
imp 262 20269
imp 20270 89
imp 20271 89
all 20272
imp 20273 89
imp 20274 89
all 20275
imp 20276 89
imp 20277 1262
imp 20278 89
imp 20279 89
all 20280
imp 20281 89
imp 20282 11620
imp 20283 89
imp 20284 89
imp 1246 20285
imp 20286 89
imp 20287 89
imp 20263 20288
imp 20289 89
imp 20290 89
all 20291
imp 20292 89
imp 11547 20293
imp 11633 1021
imp 20295 89
imp 20294 20296
imp 20297 89
imp 20298 89
imp 3380 20299
imp 20300 89
imp 20301 89
all 20302
imp 20303 89
imp 20304 89
all 20305
spec 20203 4982 20204
+ 605 5529
+ 20308 5399
+ 20309 1418
+ 4501 809
+ 20311 776
= 20310 20312
= 9130 1420
imp 20314 89
imp 9128 20315
imp 20316 89
imp 20317 89
all 20318
imp 20319 89
imp 9124 20320
imp 20321 89
imp 9120 20322
imp 20323 89
= 9144 1458
imp 20325 89
imp 9128 20326
imp 20327 89
imp 20328 89
all 20329
imp 20330 89
imp 9124 20331
imp 20332 89
imp 9142 20333
imp 20334 89
= 9158 1429
imp 20336 89
imp 9128 20337
imp 20338 89
imp 20339 89
all 20340
imp 20341 89
imp 9124 20342
imp 20343 89
imp 9156 20344
imp 20345 89
= 184 8173
imp 20347 89
all 20348
imp 20349 89
imp 20350 9186
all 20351
all 20352
s 6906
* 20354 5
s 20355
= 5058 20356
imp 20357 89
all 20358
imp 20359 89
* 1 20356
+ 20361 598
= 17 20362
imp 20363 89
all 20364
imp 20365 89
imp 20366 89
imp 20360 20367
imp 20368 89
imp 20369 89
imp 20353 20370
imp 20371 89
imp 20372 89
imp 262 20373
imp 20374 89
imp 20375 89
all 20376
imp 20377 89
imp 20378 89
all 20379
imp 20380 89
s 6723
* 20382 4987
s 20383
= 5124 20384
imp 20385 89
all 20386
imp 20387 89
* 1 20384
+ 20389 776
= 7609 20390
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
imp 20388 20395
imp 20396 89
* 20382 4978
s 20398
= 1405 20399
imp 20400 89
all 20401
imp 20402 89
* 1 20399
+ 20404 605
= 4982 20405
imp 20406 89
all 20407
imp 20408 89
imp 20409 89
imp 20403 20410
imp 20411 89
* 20382 5100
s 20413
= 5058 20414
imp 20415 89
all 20416
imp 20417 89
* 1 20414
+ 20419 598
= 5093 20420
imp 20421 89
all 20422
imp 20423 89
imp 20424 89
imp 20418 20425
imp 20426 89
+ 1466 450
s 20428
+ 20429 1
* 20382 5399
s 20431
= 20430 20432
imp 20433 89
all 20434
imp 20435 89
* 1 20432
+ 20437 20428
= 5529 20438
imp 20439 89
all 20440
imp 20441 89
imp 20442 89
imp 20436 20443
imp 20444 89
imp 20445 89
imp 20427 20446
imp 20447 89
imp 20448 89
imp 20412 20449
imp 20450 89
imp 20451 89
imp 20397 20452
imp 20453 89
imp 20454 89
imp 5123 20455
imp 20456 89
imp 20457 89
imp 5117 20458
imp 20459 89
imp 20460 89
imp 9213 20461
imp 20462 89
imp 20463 89
imp 9208 20464
imp 20465 89
imp 20466 89
imp 9204 20467
imp 20468 89
imp 20469 89
imp 20381 20470
imp 20471 89
imp 20472 89
imp 20346 20473
imp 20474 89
imp 20475 89
imp 20335 20476
imp 20477 89
imp 20478 89
imp 20324 20479
imp 20480 89
imp 20481 89
all 20482
imp 20483 89
imp 20484 89
all 20485
imp 20486 89
imp 20487 89
all 20488
imp 20489 89
imp 20490 89
all 20491
imp 20492 89
imp 20493 89
all 20494
imp 20495 89
imp 20496 89
all 20497
imp 20498 89
imp 20499 89
all 20500
imp 20501 89
imp 20502 89
all 20503
* 4636 4420
s 20505
= 648 20506
imp 20507 89
all 20508
imp 20509 89
* 1 20506
+ 20511 142
= 4425 20512
imp 20513 89
all 20514
imp 20515 89
imp 20516 89
imp 20510 20517
imp 20518 89
* 4636 4445
s 20520
= 1428 20521
imp 20522 89
all 20523
imp 20524 89
* 1 20521
+ 20526 450
= 4591 20527
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
imp 20525 20532
imp 20533 89
* 4636 4437
s 20535
= 5058 20536
imp 20537 89
all 20538
imp 20539 89
* 1 20536
+ 20541 598
= 5132 20542
imp 20543 89
all 20544
imp 20545 89
imp 20546 89
imp 20540 20547
imp 20548 89
* 4636 5475
s 20550
= 1405 20551
imp 20552 89
all 20553
imp 20554 89
* 1 20551
+ 20556 605
= 4501 20557
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
imp 20555 20562
imp 20563 89
= 4794 4978
imp 20565 89
all 20566
imp 20567 89
= 17550 4982
imp 20569 89
all 20570
imp 20571 89
* 4521 4501
s 20573
= 5124 20574
imp 20575 89
all 20576
imp 20577 89
* 1 20574
+ 20579 776
= 5399 20580
imp 20581 89
all 20582
imp 20583 89
imp 20584 89
imp 20578 20585
imp 20586 89
* 4521 5132
s 20588
= 1405 20589
imp 20590 89
all 20591
imp 20592 89
* 1 20589
+ 20594 605
= 5475 20595
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
imp 20593 20600
imp 20601 89
* 4521 4591
s 20603
= 5058 20604
imp 20605 89
all 20606
imp 20607 89
* 1 20604
+ 20609 598
= 4437 20610
imp 20611 89
all 20612
imp 20613 89
imp 20614 89
imp 20608 20615
imp 20616 89
* 4521 4425
s 20618
= 7 20619
imp 20620 89
all 20621
imp 20622 89
* 1 20619
+ 20624 5
= 4445 20625
imp 20626 89
all 20627
imp 20628 89
imp 20629 89
imp 20623 20630
imp 20631 89
= 9705 4420
imp 20633 89
imp 9703 20634
imp 20635 89
imp 20636 89
all 20637
imp 20638 89
imp 9699 20639
imp 20640 89
imp 9695 20641
imp 20642 89
= 9719 1420
imp 20644 89
imp 9703 20645
imp 20646 89
imp 20647 89
all 20648
imp 20649 89
imp 9699 20650
imp 20651 89
imp 9717 20652
imp 20653 89
= 9733 1458
imp 20655 89
imp 9703 20656
imp 20657 89
imp 20658 89
all 20659
imp 20660 89
imp 9699 20661
imp 20662 89
imp 9731 20663
imp 20664 89
= 184 8770
imp 20666 89
all 20667
imp 20668 89
imp 20669 9761
all 20670
all 20671
s 7564
* 20673 5
s 20674
= 5058 20675
imp 20676 89
all 20677
imp 20678 89
* 1 20675
+ 20680 598
= 17 20681
imp 20682 89
all 20683
imp 20684 89
imp 20685 89
imp 20679 20686
imp 20687 89
imp 20688 89
imp 20672 20689
imp 20690 89
imp 20691 89
imp 262 20692
imp 20693 89
imp 20694 89
all 20695
imp 20696 89
imp 20697 89
all 20698
imp 20699 89
s 6814
* 20701 7609
s 20702
= 5124 20703
imp 20704 89
all 20705
imp 20706 89
* 1 20703
+ 20708 776
= 6306 20709
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
imp 20707 20714
imp 20715 89
* 20701 4982
s 20717
= 1405 20718
imp 20719 89
all 20720
imp 20721 89
* 1 20718
+ 20723 605
= 4987 20724
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
imp 20722 20729
imp 20730 89
* 20701 5093
s 20732
= 5058 20733
imp 20734 89
all 20735
imp 20736 89
* 1 20733
+ 20738 598
= 4978 20739
imp 20740 89
all 20741
imp 20742 89
imp 20743 89
imp 20737 20744
imp 20745 89
* 20701 5529
s 20747
= 5174 20748
imp 20749 89
all 20750
imp 20751 89
* 1 20748
+ 20753 5172
= 5100 20754
imp 20755 89
all 20756
imp 20757 89
imp 20758 89
imp 20752 20759
imp 20760 89
imp 20761 89
imp 20746 20762
imp 20763 89
imp 20764 89
imp 20731 20765
imp 20766 89
imp 20767 89
imp 20716 20768
imp 20769 89
imp 20770 89
imp 5123 20771
imp 20772 89
imp 20773 89
imp 5117 20774
imp 20775 89
imp 20776 89
imp 9788 20777
imp 20778 89
imp 20779 89
imp 9783 20780
imp 20781 89
imp 20782 89
imp 9779 20783
imp 20784 89
imp 20785 89
imp 20700 20786
imp 20787 89
imp 20788 89
imp 20665 20789
imp 20790 89
imp 20791 89
imp 20654 20792
imp 20793 89
imp 20794 89
imp 20643 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
imp 20632 20821
imp 20617 20822
imp 20602 20823
imp 20587 20824
imp 20572 20825
= 17672 4987
imp 20827 89
all 20828
imp 20829 89
+ 1535 1
* 4599 5399
s 20832
= 20831 20833
imp 20834 89
all 20835
imp 20836 89
* 1 20833
+ 20838 809
= 5529 20839
imp 20840 89
all 20841
imp 20842 89
imp 20843 89
imp 20837 20844
imp 20845 89
* 4599 5475
s 20847
= 5124 20848
imp 20849 89
all 20850
imp 20851 89
* 1 20848
+ 20853 776
= 4501 20854
imp 20855 89
all 20856
imp 20857 89
imp 20858 89
imp 20852 20859
imp 20860 89
* 4599 4437
s 20862
= 184 20863
imp 20864 89
all 20865
imp 20866 89
* 1 20863
+ 20868 17
= 5132 20869
imp 20870 89
all 20871
imp 20872 89
imp 20873 89
imp 20867 20874
imp 20875 89
* 4599 4445
s 20877
= 7 20878
imp 20879 89
all 20880
imp 20881 89
* 1 20878
+ 20883 5
= 4591 20884
imp 20885 89
all 20886
imp 20887 89
imp 20888 89
imp 20882 20889
imp 20890 89
= 10269 4425
imp 20892 89
imp 10267 20893
imp 20894 89
imp 20895 89
all 20896
imp 20897 89
imp 10263 20898
imp 20899 89
imp 10259 20900
imp 20901 89
= 10283 4420
imp 20903 89
imp 10267 20904
imp 20905 89
imp 20906 89
all 20907
imp 20908 89
imp 10263 20909
imp 20910 89
imp 10281 20911
imp 20912 89
= 184 9332
imp 20914 89
all 20915
imp 20916 89
imp 20917 10325
all 20918
all 20919
s 8173
* 20921 5
s 20922
= 5058 20923
imp 20924 89
all 20925
imp 20926 89
* 1 20923
+ 20928 598
= 17 20929
imp 20930 89
all 20931
imp 20932 89
imp 20933 89
imp 20927 20934
imp 20935 89
imp 20936 89
imp 20920 20937
imp 20938 89
imp 20939 89
imp 262 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
* 20354 6306
s 20949
= 5124 20950
imp 20951 89
all 20952
imp 20953 89
* 1 20950
+ 20955 776
= 5038 20956
imp 20957 89
all 20958
imp 20959 89
imp 20960 89
imp 20954 20961
imp 20962 89
* 20354 4987
s 20964
= 1405 20965
imp 20966 89
all 20967
imp 20968 89
* 1 20965
+ 20970 605
= 7609 20971
imp 20972 89
all 20973
imp 20974 89
imp 20975 89
imp 20969 20976
imp 20977 89
* 20354 4978
s 20979
= 5058 20980
imp 20981 89
all 20982
imp 20983 89
* 1 20980
+ 20985 598
= 4982 20986
imp 20987 89
all 20988
imp 20989 89
imp 20990 89
imp 20984 20991
imp 20992 89
* 20354 5100
s 20994
= 5174 20995
imp 20996 89
all 20997
imp 20998 89
* 1 20995
+ 21000 5172
= 5093 21001
imp 21002 89
all 21003
imp 21004 89
imp 21005 89
imp 20999 21006
imp 21007 89
imp 21008 89
imp 20993 21009
imp 21010 89
imp 21011 89
imp 20978 21012
imp 21013 89
imp 21014 89
imp 20963 21015
imp 21016 89
imp 21017 89
imp 5123 21018
imp 21019 89
imp 21020 89
imp 5117 21021
imp 21022 89
imp 21023 89
imp 10352 21024
imp 21025 89
imp 21026 89
imp 10347 21027
imp 21028 89
imp 21029 89
imp 10343 21030
imp 21031 89
imp 21032 89
imp 20948 21033
imp 21034 89
imp 21035 89
imp 10308 21036
imp 21037 89
imp 21038 89
imp 20913 21039
imp 21040 89
imp 21041 89
imp 20902 21042
imp 21043 89
imp 21044 89
all 21045
imp 21046 89
imp 21047 89
all 21048
imp 21049 89
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
imp 21062 89
all 21063
imp 21064 89
imp 21065 89
all 21066
imp 21067 89
imp 20891 21068
imp 20876 21069
imp 20861 21070
imp 20846 21071
imp 20830 21072
all 21073
= 6446 7609
imp 21075 89
all 21076
imp 21077 89
+ 3435 1
* 4446 5529
s 21080
= 21079 21081
imp 21082 89
all 21083
imp 21084 89
* 1 21081
+ 21086 1418
= 5100 21087
imp 21088 89
all 21089
imp 21090 89
imp 21091 89
imp 21085 21092
imp 21093 89
* 4446 4501
s 21095
= 751 21096
imp 21097 89
all 21098
imp 21099 89
* 1 21096
+ 21101 127
= 5399 21102
imp 21103 89
all 21104
imp 21105 89
imp 21106 89
imp 21100 21107
imp 21108 89
* 4446 5132
s 21110
= 184 21111
imp 21112 89
all 21113
imp 21114 89
* 1 21111
+ 21116 17
= 5475 21117
imp 21118 89
all 21119
imp 21120 89
imp 21121 89
imp 21115 21122
imp 21123 89
* 4446 4591
s 21125
= 7 21126
imp 21127 89
all 21128
imp 21129 89
* 1 21126
+ 21131 5
= 4437 21132
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
imp 21130 21137
imp 21138 89
= 10812 4445
imp 21140 89
imp 10810 21141
imp 21142 89
imp 21143 89
all 21144
imp 21145 89
imp 10806 21146
imp 21147 89
imp 10802 21148
imp 21149 89
= 184 9903
imp 21151 89
all 21152
imp 21153 89
imp 21154 10868
all 21155
all 21156
s 8770
* 21158 5
s 21159
= 5058 21160
imp 21161 89
all 21162
imp 21163 89
* 1 21160
+ 21165 598
= 17 21166
imp 21167 89
all 21168
imp 21169 89
imp 21170 89
imp 21164 21171
imp 21172 89
imp 21173 89
imp 21157 21174
imp 21175 89
imp 21176 89
imp 262 21177
imp 21178 89
imp 21179 89
all 21180
imp 21181 89
imp 21182 89
all 21183
imp 21184 89
* 20673 5038
s 21186
= 5124 21187
imp 21188 89
all 21189
imp 21190 89
* 1 21187
+ 21192 776
= 6217 21193
imp 21194 89
all 21195
imp 21196 89
imp 21197 89
imp 21191 21198
imp 21199 89
* 20673 7609
s 21201
= 1405 21202
imp 21203 89
all 21204
imp 21205 89
* 1 21202
+ 21207 605
= 6306 21208
imp 21209 89
all 21210
imp 21211 89
imp 21212 89
imp 21206 21213
imp 21214 89
* 20673 4982
s 21216
= 5058 21217
imp 21218 89
all 21219
imp 21220 89
* 1 21217
+ 21222 598
= 4987 21223
imp 21224 89
all 21225
imp 21226 89
imp 21227 89
imp 21221 21228
imp 21229 89
* 20673 5093
s 21231
= 5174 21232
imp 21233 89
all 21234
imp 21235 89
* 1 21232
+ 21237 5172
= 4978 21238
imp 21239 89
all 21240
imp 21241 89
imp 21242 89
imp 21236 21243
imp 21244 89
imp 21245 89
imp 21230 21246
imp 21247 89
imp 21248 89
imp 21215 21249
imp 21250 89
imp 21251 89
imp 21200 21252
imp 21253 89
imp 21254 89
imp 5123 21255
imp 21256 89
imp 21257 89
imp 5117 21258
imp 21259 89
imp 21260 89
imp 10895 21261
imp 21262 89
imp 21263 89
imp 10890 21264
imp 21265 89
imp 21266 89
imp 10886 21267
imp 21268 89
imp 21269 89
imp 21185 21270
imp 21271 89
imp 21272 89
imp 10851 21273
imp 21274 89
imp 21275 89
imp 10837 21276
imp 21277 89
imp 21278 89
imp 21150 21279
imp 21280 89
imp 21281 89
all 21282
imp 21283 89
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
all 21288
imp 21289 89
imp 21290 89
all 21291
imp 21292 89
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
all 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
imp 21302 89
all 21303
imp 21304 89
imp 21139 21305
imp 21124 21306
imp 21109 21307
imp 21094 21308
imp 21078 21309
all 21310
all 21311
= 7256 6306
imp 21313 89
all 21314
imp 21315 89
* 5342 5100
s 21317
= 648 21318
imp 21319 89
all 21320
imp 21321 89
* 1 21318
+ 21323 142
= 5093 21324
imp 21325 89
all 21326
imp 21327 89
imp 21328 89
imp 21322 21329
imp 21330 89
* 5342 5399
s 21332
= 751 21333
imp 21334 89
all 21335
imp 21336 89
* 1 21333
+ 21338 127
= 5529 21339
imp 21340 89
all 21341
imp 21342 89
imp 21343 89
imp 21337 21344
imp 21345 89
* 5342 5475
s 21347
= 184 21348
imp 21349 89
all 21350
imp 21351 89
* 1 21348
+ 21353 17
= 4501 21354
imp 21355 89
all 21356
imp 21357 89
imp 21358 89
imp 21352 21359
imp 21360 89
* 5342 4437
s 21362
= 7 21363
imp 21364 89
all 21365
imp 21366 89
* 1 21363
+ 21368 5
= 5132 21369
imp 21370 89
all 21371
imp 21372 89
imp 21373 89
imp 21367 21374
imp 21375 89
= 184 10458
imp 21377 89
all 21378
imp 21379 89
imp 21380 11398
all 21381
all 21382
s 9332
* 21384 5
s 21385
= 5058 21386
imp 21387 89
all 21388
imp 21389 89
* 1 21386
+ 21391 598
= 17 21392
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
imp 21390 21397
imp 21398 89
imp 21399 89
imp 21383 21400
imp 21401 89
imp 21402 89
imp 262 21403
imp 21404 89
imp 21405 89
all 21406
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
* 20921 6217
s 21412
= 5124 21413
imp 21414 89
all 21415
imp 21416 89
* 1 21413
+ 21418 776
= 6220 21419
imp 21420 89
all 21421
imp 21422 89
imp 21423 89
imp 21417 21424
imp 21425 89
* 20921 6306
s 21427
= 1405 21428
imp 21429 89
all 21430
imp 21431 89
* 1 21428
+ 21433 605
= 5038 21434
imp 21435 89
all 21436
imp 21437 89
imp 21438 89
imp 21432 21439
imp 21440 89
* 20921 4987
s 21442
= 5058 21443
imp 21444 89
all 21445
imp 21446 89
* 1 21443
+ 21448 598
= 7609 21449
imp 21450 89
all 21451
imp 21452 89
imp 21453 89
imp 21447 21454
imp 21455 89
* 20921 4978
s 21457
= 5174 21458
imp 21459 89
all 21460
imp 21461 89
* 1 21458
+ 21463 5172
= 4982 21464
imp 21465 89
all 21466
imp 21467 89
imp 21468 89
imp 21462 21469
imp 21470 89
imp 21471 89
imp 21456 21472
imp 21473 89
imp 21474 89
imp 21441 21475
imp 21476 89
imp 21477 89
imp 21426 21478
imp 21479 89
imp 21480 89
imp 5123 21481
imp 21482 89
imp 21483 89
imp 5117 21484
imp 21485 89
imp 21486 89
imp 11425 21487
imp 21488 89
imp 21489 89
imp 11420 21490
imp 21491 89
imp 21492 89
imp 11416 21493
imp 21494 89
imp 21495 89
imp 21411 21496
imp 21497 89
imp 21498 89
imp 11381 21499
imp 21500 89
imp 21501 89
imp 11367 21502
imp 21503 89
imp 21504 89
imp 11353 21505
imp 21506 89
imp 21507 89
all 21508
imp 21509 89
imp 21510 89
all 21511
imp 21512 89
imp 21513 89
all 21514
imp 21515 89
imp 21516 89
all 21517
imp 21518 89
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
all 21529
imp 21530 89
imp 21376 21531
imp 21361 21532
imp 21346 21533
imp 21331 21534
imp 21316 21535
all 21536
all 21537
all 21538
* 649 5093
s 21540
= 648 21541
imp 21542 89
all 21543
imp 21544 89
* 1 21541
+ 21546 142
= 4978 21547
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
imp 21545 21552
imp 21553 89
= 751 10244
imp 21555 89
all 21556
imp 21557 89
+ 10249 127
= 5100 21559
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
imp 21558 21564
imp 21565 89
= 184 9093
imp 21567 89
all 21568
imp 21569 89
+ 9098 17
= 5399 21571
imp 21572 89
all 21573
imp 21574 89
imp 21575 89
imp 21570 21576
imp 21577 89
= 7 7908
imp 21579 89
all 21580
imp 21581 89
+ 7913 5
= 5475 21583
imp 21584 89
all 21585
imp 21586 89
imp 21587 89
imp 21582 21588
imp 21589 89
* 5125 6220
s 21591
= 5124 21592
imp 21593 89
all 21594
imp 21595 89
* 1 21592
+ 21597 776
= 6225 21598
imp 21599 89
all 21600
imp 21601 89
imp 21602 89
imp 21596 21603
imp 21604 89
= 1405 10354
imp 21606 89
all 21607
imp 21608 89
+ 10359 605
= 6217 21610
imp 21611 89
all 21612
imp 21613 89
imp 21614 89
imp 21609 21615
imp 21616 89
= 5058 9215
imp 21618 89
all 21619
imp 21620 89
+ 9220 598
= 6306 21622
imp 21623 89
all 21624
imp 21625 89
imp 21626 89
imp 21621 21627
imp 21628 89
= 5174 8043
imp 21630 89
all 21631
imp 21632 89
+ 8048 5172
= 4987 21634
imp 21635 89
all 21636
imp 21637 89
imp 21638 89
imp 21633 21639
imp 21640 89
imp 21641 89
imp 21629 21642
imp 21643 89
imp 21644 89
imp 21617 21645
imp 21646 89
imp 21647 89
imp 21605 21648
imp 21649 89
imp 21650 89
imp 5123 21651
imp 21652 89
imp 21653 89
imp 5117 21654
imp 21655 89
imp 21656 89
imp 11956 21657
imp 21658 89
imp 21659 89
imp 11951 21660
imp 21661 89
imp 21662 89
imp 11947 21663
imp 21664 89
imp 21665 89
imp 11943 21666
imp 21667 89
imp 21668 89
imp 11912 21669
imp 21670 89
imp 21671 89
imp 11898 21672
imp 21673 89
imp 21674 89
imp 11884 21675
imp 21676 89
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
all 21684
imp 21685 89
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
all 21690
imp 21691 89
imp 21692 89
all 21693
imp 21694 89
imp 21695 89
all 21696
imp 21697 89
imp 21698 89
all 21699
imp 21700 89
imp 21590 21701
imp 21578 21702
imp 21566 21703
imp 21554 21704
imp 11861 21705
all 21706
all 21707
all 21708
all 21709
spec 21710 1458 5378
spec 21539 598 21711
spec 21312 450 21712
spec 21074 142 21713
spec 20826 127 21714
mp 20568 21715 5378
mp 20564 21716 5378
mp 20549 21717 5378
mp 20534 21718 5378
mp 20519 21719 5378
+ 776 5100
+ 21721 5529
+ 21722 1527
+ 5399 1418
+ 21724 809
= 21723 21725
+ 809 5093
+ 21727 5100
+ 21728 1466
+ 5529 1527
+ 21730 1418
= 21729 21731
+ 1418 4978
+ 21733 5093
+ 21734 1429
+ 5100 1466
+ 21736 1527
= 21735 21737
+ 1527 4982
+ 21739 4978
+ 21740 1458
+ 5093 1429
+ 21742 1466
= 21741 21743
+ 1466 4987
+ 21745 4982
+ 21746 1420
+ 4978 1458
+ 21748 1429
= 21747 21749
+ 1429 7609
+ 21751 4987
+ 21752 4420
+ 4982 1420
+ 21754 1458
= 21753 21755
+ 1458 6306
+ 21757 7609
+ 21758 4425
+ 4987 4420
+ 21760 1420
= 21759 21761
+ 1420 5038
+ 21763 6306
+ 21764 4445
+ 7609 4425
+ 21766 4420
= 21765 21767
imp 1671 6768
imp 21769 89
imp 21770 89
imp 262 21771
imp 21772 89
imp 21773 89
all 21774
imp 21775 89
imp 21776 89
all 21777
imp 21778 89
= 247 7377
imp 21780 89
all 21781
imp 21782 89
= 59 7998
imp 21784 89
all 21785
imp 21786 89
= 1 7377
imp 1117 21788
imp 21787 21789
all 21790
imp 21791 89
imp 21783 21792
imp 21793 89
+ 7998 1
= 21795 51
imp 21796 89
all 21797
imp 21798 89
imp 21799 15989
imp 6719 10868
all 21801
all 21802
imp 21803 6739
imp 21804 89
imp 21805 89
imp 262 21806
imp 21807 89
imp 21808 89
all 21809
imp 21810 89
imp 21811 89
all 21812
imp 21813 89
imp 21814 1262
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
= 247 7998
imp 21820 89
all 21821
imp 21822 89
* 7998 1
= 21824 5
imp 21825 89
all 21826
imp 21827 89
imp 21828 89
imp 1268 21829
imp 21823 21830
imp 21831 89
imp 21819 21832
imp 21833 89
imp 21834 89
imp 19055 21835
imp 21836 89
imp 21837 89
imp 21800 21838
imp 21839 89
imp 21840 89
all 21841
imp 21842 89
imp 21794 21843
imp 21794 89
imp 21845 12085
imp 21846 89
imp 21844 21847
imp 21848 89
imp 21849 89
imp 21779 21850
imp 21851 89
imp 21852 89
all 21853
imp 21854 89
imp 21799 12085
imp 12091 10868
all 21857
all 21858
imp 21859 12107
imp 21860 89
imp 21861 89
imp 262 21862
imp 21863 89
imp 21864 89
all 21865
imp 21866 89
imp 21867 89
all 21868
imp 21869 89
imp 21870 1262
imp 21871 89
imp 21872 89
all 21873
imp 21874 89
imp 21875 21832
imp 21876 89
imp 21877 89
imp 12087 21878
imp 21879 89
imp 21880 89
imp 21856 21881
imp 21882 89
imp 21883 89
all 21884
imp 21885 89
imp 21794 21886
imp 21845 11553
imp 21888 89
imp 21887 21889
imp 21890 89
imp 21891 89
imp 17119 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
imp 21799 11553
imp 11559 10868
all 21899
all 21900
imp 21901 11591
imp 21902 89
imp 21903 89
imp 262 21904
imp 21905 89
imp 21906 89
all 21907
imp 21908 89
imp 21909 89
all 21910
imp 21911 89
imp 21912 1262
imp 21913 89
imp 21914 89
all 21915
imp 21916 89
imp 21917 21832
imp 21918 89
imp 21919 89
imp 11555 21920
imp 21921 89
imp 21922 89
imp 21898 21923
imp 21924 89
imp 21925 89
all 21926
imp 21927 89
imp 21794 21928
imp 21845 11039
imp 21930 89
imp 21929 21931
imp 21932 89
imp 21933 89
imp 17172 21934
imp 21935 89
imp 21936 89
all 21937
imp 21938 89
+ 4420 6217
+ 21940 5038
+ 21941 1
+ 6306 4445
+ 21943 4425
= 21942 21944
+ 1527 142
= 7256 20432
imp 21947 89
all 21948
imp 21949 89
+ 20437 4591
= 5529 21951
imp 21952 89
all 21953
imp 21954 89
imp 21955 89
imp 21950 21956
imp 21957 89
+ 1429 598
s 21959
+ 21960 1
= 21961 20748
imp 21962 89
all 21963
imp 21964 89
+ 20753 21959
= 5100 21966
imp 21967 89
all 21968
imp 21969 89
imp 21970 89
imp 21965 21971
imp 21972 89
= 7 20748
imp 21974 89
all 21975
imp 21976 89
+ 20753 5
= 5100 21978
imp 21979 89
all 21980
imp 21981 89
imp 21982 89
imp 21977 21983
imp 21984 89
= 20428 1
imp 21985 21986
imp 21973 21987
= 184 20995
imp 21989 89
all 21990
imp 21991 89
+ 21000 17
= 5093 21993
imp 21994 89
all 21995
imp 21996 89
imp 21997 89
imp 21992 21998
imp 21999 89
= 7 20995
imp 22001 89
all 22002
imp 22003 89
+ 21000 5
= 5093 22005
imp 22006 89
all 22007
imp 22008 89
imp 22009 89
imp 22004 22010
imp 22011 89
imp 22012 119
imp 22000 22013
all 22014
* 384 5093
s 22016
= 184 22017
imp 22018 89
all 22019
imp 22020 89
* 1 22017
+ 22022 17
= 4978 22023
imp 22024 89
all 22025
imp 22026 89
imp 22027 89
imp 22021 22028
imp 22029 89
= 7 22017
imp 22031 89
all 22032
imp 22033 89
+ 22022 5
= 4978 22035
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
imp 22034 22040
imp 22041 89
imp 22042 119
imp 22030 22043
all 22044
all 22045
= 4982 548
imp 22047 89
all 22048
imp 22049 89
imp 22050 89
imp 546 22051
imp 22052 89
= 4982 703
imp 22054 89
all 22055
imp 22056 89
imp 22057 89
imp 702 22058
imp 22059 89
imp 22060 119
imp 22053 22061
all 22062
all 22063
all 22064
spec 716 5399 5378
spec 22065 4501 22066
spec 22046 7156 22067
spec 22015 21946 22068
spec 21988 4445 22069
mp 20445 22070 5378
mp 21958 22071 5378
+ 2908 142
= 450 22073
= 776 16236
= 809 16238
+ 4425 605
= 1418 22077
+ 776 5038
+ 22079 6306
+ 22080 1527
+ 7609 1418
+ 22082 809
= 22081 22083
+ 809 6217
+ 22085 5038
+ 22086 1466
+ 16787 1418
= 22087 22088
+ 4445 776
= 1527 22090
+ 1796 1
= 598 22092
+ 21941 17326
= 22094 21944
imp 22093 22095
imp 22076 22096
imp 22078 22097
imp 22091 22098
imp 22089 22099
+ 1418 6220
+ 22101 6217
+ 22102 5
+ 5038 1466
+ 22104 1527
= 22103 22105
+ 4591 809
= 1466 22107
+ 1626 1
= 605 22109
+ 4425 6220
+ 22111 6217
+ 22112 8
+ 5038 4591
+ 22114 4445
= 22113 22115
imp 22110 22116
imp 22078 22117
imp 22091 22118
imp 22108 22119
imp 22106 22120
all 22121
+ 1527 6225
+ 22123 6220
+ 22124 5
+ 16779 1466
= 22125 22126
+ 4437 1418
= 1429 22128
= 1527 18569
+ 1788 1
= 17 22131
+ 4445 6225
+ 22133 6220
+ 22134 8
+ 6217 4437
+ 22136 4591
= 22135 22137
imp 22132 22138
imp 22130 22139
imp 22108 22140
imp 22129 22141
imp 22127 22142
all 22143
all 22144
+ 1466 7331
+ 22146 6225
+ 22147 5
+ 14228 1429
= 22148 22149
+ 5132 1527
= 1458 22151
+ 4437 127
= 1429 22153
= 1466 18781
+ 1527 127
+ 22156 1
= 17 22157
+ 4591 7331
+ 22159 6225
+ 22160 8
+ 6220 5132
+ 22162 4437
= 22161 22163
imp 22158 22164
imp 22155 22165
imp 22154 22166
imp 22152 22167
imp 22150 22168
all 22169
all 22170
all 22171
+ 1429 7952
+ 22173 7331
+ 22174 5
+ 6225 1420
+ 22176 1458
= 22175 22177
+ 5475 142
= 1420 22179
+ 5132 127
= 1458 22181
+ 4437 17
= 1429 22183
+ 4437 7952
+ 22185 7331
+ 22186 8
+ 6225 5475
+ 22188 5132
= 22187 22189
imp 3331 22190
imp 22184 22191
imp 22182 22192
imp 22180 22193
imp 22178 22194
all 22195
all 22196
all 22197
all 22198
+ 1458 6271
+ 22200 7952
+ 22201 5
+ 7331 4420
+ 22203 1420
= 22202 22204
+ 4501 142
= 4420 22206
+ 5475 127
= 1420 22208
= 1458 3327
+ 450 6271
+ 22211 7952
+ 22212 8
+ 7331 4501
+ 22214 5475
= 22213 22215
imp 3331 22216
imp 22210 22217
imp 22209 22218
imp 22207 22219
imp 22205 22220
all 22221
all 22222
all 22223
all 22224
all 22225
+ 1420 7377
+ 22227 6271
+ 22228 5
+ 14144 4420
= 22229 22230
+ 5399 142
= 4425 22232
= 4420 3325
= 1420 3327
+ 450 7377
+ 22236 6271
+ 22237 8
+ 7952 5399
+ 22239 598
= 22238 22240
imp 3331 22241
imp 22235 22242
imp 22234 22243
imp 22233 22244
imp 22231 22245
all 22246
all 22247
all 22248
all 22249
all 22250
all 22251
+ 4420 7998
+ 22253 7377
+ 22254 5
+ 6271 4445
+ 22256 4425
= 22255 22257
= 4445 3323
= 4425 3325
= 4420 3327
+ 450 7998
+ 22262 7377
+ 22263 8
+ 6271 605
+ 22265 598
= 22264 22266
imp 3331 22267
imp 22261 22268
imp 22260 22269
imp 22259 22270
imp 22258 22271
all 22272
all 22273
all 22274
all 22275
all 22276
all 22277
all 22278
+ 776 8599
+ 22280 7998
+ 22281 5
+ 14136 4445
= 22282 22283
= 4591 3323
= 4445 3325
+ 450 8599
+ 22287 7998
+ 22288 8
+ 7377 605
+ 22290 598
= 22289 22291
imp 3331 22292
imp 3328 22293
imp 22286 22294
imp 22285 22295
imp 22284 22296
all 22297
all 22298
all 22299
all 22300
all 22301
all 22302
all 22303
all 22304
+ 776 9170
+ 22306 8599
+ 22307 5
+ 7998 4437
+ 22309 809
= 22308 22310
= 4437 3323
+ 450 9170
+ 22313 8599
+ 22314 8
+ 7998 605
+ 22316 598
= 22315 22317
imp 3331 22318
imp 3328 22319
imp 3326 22320
imp 22312 22321
imp 22311 22322
all 22323
all 22324
all 22325
all 22326
all 22327
all 22328
all 22329
all 22330
all 22331
+ 776 9745
+ 22333 9170
+ 22334 5
+ 8599 1418
+ 22336 809
= 22335 22337
+ 450 9745
+ 22339 9170
+ 22340 8
+ 8599 605
+ 22342 598
= 22341 22343
imp 3331 22344
imp 3328 22345
imp 3326 22346
imp 3324 22347
imp 22338 22348
all 22349
all 22350
all 22351
all 22352
all 22353
all 22354
all 22355
all 22356
all 22357
all 22358
+ 776 10309
+ 22360 9745
+ 22361 5
= 22362 3321
+ 450 10309
+ 22364 9745
+ 22365 8
= 22366 3336
imp 3331 22367
imp 3328 22368
imp 3326 22369
imp 3324 22370
imp 22363 22371
all 22372
all 22373
all 22374
all 22375
all 22376
all 22377
all 22378
all 22379
all 22380
all 22381
all 22382
+ 776 10852
+ 22384 1466
+ 22385 5
= 22386 3321
+ 450 10852
+ 22388 1466
+ 22389 8
= 22390 3336
imp 3331 22391
imp 3328 22392
imp 3326 22393
imp 3324 22394
imp 22387 22395
all 22396
all 22397
all 22398
all 22399
all 22400
all 22401
all 22402
all 22403
all 22404
all 22405
all 22406
all 22407
spec 3355 5038 5378
spec 22408 6306 22409
spec 22383 7609 22410
spec 22359 1418 22411
spec 22332 809 22412
spec 22305 776 22413
spec 22279 4425 22414
spec 22252 4420 22415
spec 22226 1420 22416
spec 22199 605 22417
spec 22172 598 22418
spec 22145 450 22419
spec 22122 1527 22420
spec 22100 142 22421
imp 4500 301
all 22423
all 22424
imp 22425 4537
imp 22426 89
imp 22427 89
imp 262 22428
imp 22429 89
imp 22430 89
all 22431
imp 22432 89
imp 22433 89
all 22434
imp 22435 89
imp 21799 4681
imp 4734 10868
all 22438
all 22439
imp 22440 4754
imp 22441 89
imp 22442 89
imp 262 22443
imp 22444 89
imp 22445 89
all 22446
imp 22447 89
imp 22448 89
all 22449
imp 22450 89
imp 22451 1262
imp 22452 89
imp 22453 89
all 22454
imp 22455 89
imp 22456 21832
imp 22457 89
imp 22458 89
imp 4730 22459
imp 22460 89
imp 22461 89
imp 22437 22462
imp 22463 89
imp 22464 89
all 22465
imp 22466 89
imp 21794 22467
imp 21845 4783
imp 22469 89
imp 22468 22470
imp 22471 89
imp 22472 89
imp 22436 22473
imp 22474 89
imp 22475 89
all 22476
imp 22477 89
imp 21799 4580
imp 4632 10868
all 22480
all 22481
imp 22482 4652
imp 22483 89
imp 22484 89
imp 262 22485
imp 22486 89
imp 22487 89
all 22488
imp 22489 89
imp 22490 89
all 22491
imp 22492 89
imp 22493 1262
imp 22494 89
imp 22495 89
all 22496
imp 22497 89
imp 22498 21832
imp 22499 89
imp 22500 89
imp 4628 22501
imp 22502 89
imp 22503 89
imp 22479 22504
imp 22505 89
imp 22506 89
all 22507
imp 22508 89
imp 21794 22509
imp 21845 4681
imp 22511 89
imp 22510 22512
imp 22513 89
imp 22514 89
imp 4626 22515
imp 22516 89
imp 22517 89
all 22518
imp 22519 89
imp 21799 4494
imp 4500 10868
all 22522
all 22523
imp 22524 4537
imp 22525 89
imp 22526 89
imp 262 22527
imp 22528 89
imp 22529 89
all 22530
imp 22531 89
imp 22532 89
all 22533
imp 22534 89
imp 22535 1262
imp 22536 89
imp 22537 89
all 22538
imp 22539 89
imp 22540 21832
imp 22541 89
imp 22542 89
imp 4496 22543
imp 22544 89
imp 22545 89
imp 22521 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
imp 21794 22551
imp 21845 4580
imp 22553 89
imp 22552 22554
imp 22555 89
imp 22556 89
imp 4473 22557
imp 22558 89
imp 22559 89
all 22560
imp 22561 89
* 6723 5399
s 22563
= 4901 22564
imp 22565 89
all 22566
imp 22567 89
* 1 22564
+ 22569 1466
= 5529 22570
imp 22571 89
all 22572
imp 22573 89
imp 22574 89
imp 22568 22575
imp 22576 89
+ 1430 1
* 6723 5100
s 22579
= 22578 22580
imp 22581 89
all 22582
imp 22583 89
* 1 22580
+ 22585 1429
= 5093 22586
imp 22587 89
all 22588
imp 22589 89
imp 22590 89
imp 22584 22591
imp 22592 89
* 6723 4978
s 22594
= 4810 22595
imp 22596 89
all 22597
imp 22598 89
* 1 22595
+ 22600 1458
= 4982 22601
imp 22602 89
all 22603
imp 22604 89
imp 22605 89
imp 22599 22606
imp 22607 89
* 6723 4987
s 22609
= 4794 22610
imp 22611 89
all 22612
imp 22613 89
* 1 22610
+ 22615 1420
= 7609 22616
imp 22617 89
all 22618
imp 22619 89
imp 22620 89
imp 22614 22621
imp 22622 89
* 6814 7609
s 22624
= 17550 22625
imp 22626 89
all 22627
imp 22628 89
* 1 22625
+ 22630 4420
= 6306 22631
imp 22632 89
all 22633
imp 22634 89
imp 22635 89
imp 22629 22636
imp 22637 89
* 6814 4982
s 22639
= 4794 22640
imp 22641 89
all 22642
imp 22643 89
* 1 22640
+ 22645 1420
= 4987 22646
imp 22647 89
all 22648
imp 22649 89
imp 22650 89
imp 22644 22651
imp 22652 89
* 6814 5093
s 22654
= 4810 22655
imp 22656 89
all 22657
imp 22658 89
* 1 22655
+ 22660 1458
= 4978 22661
imp 22662 89
all 22663
imp 22664 89
imp 22665 89
imp 22659 22666
imp 22667 89
* 6814 5529
s 22669
= 22578 22670
imp 22671 89
all 22672
imp 22673 89
* 1 22670
+ 22675 1429
= 5100 22676
imp 22677 89
all 22678
imp 22679 89
imp 22680 89
imp 22674 22681
imp 22682 89
= 59 8599
imp 22684 89
all 22685
imp 22686 89
= 1 7998
imp 1117 22688
imp 22687 22689
all 22690
imp 22691 89
imp 21823 22692
imp 22693 89
+ 8599 1
= 22695 51
imp 22696 89
all 22697
imp 22698 89
imp 22699 9376
imp 4595 11398
all 22701
all 22702
imp 22703 4615
imp 22704 89
imp 22705 89
imp 262 22706
imp 22707 89
imp 22708 89
all 22709
imp 22710 89
imp 22711 89
all 22712
imp 22713 89
imp 22714 1262
imp 22715 89
imp 22716 89
all 22717
imp 22718 89
= 247 8599
imp 22720 89
all 22721
imp 22722 89
* 8599 1
= 22724 5
imp 22725 89
all 22726
imp 22727 89
imp 22728 89
imp 1268 22729
imp 22723 22730
imp 22731 89
imp 22719 22732
imp 22733 89
imp 22734 89
imp 9378 22735
imp 22736 89
imp 22737 89
imp 22700 22738
imp 22739 89
imp 22740 89
all 22741
imp 22742 89
imp 22694 22743
imp 22694 89
imp 22745 4494
imp 22746 89
imp 22744 22747
imp 22748 89
imp 22749 89
imp 5369 22750
imp 22751 89
imp 22752 89
all 22753
imp 22754 89
imp 22699 4494
imp 4500 11398
all 22757
all 22758
imp 22759 4537
imp 22760 89
imp 22761 89
imp 262 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
imp 22767 89
all 22768
imp 22769 89
imp 22770 1262
imp 22771 89
imp 22772 89
all 22773
imp 22774 89
imp 22775 22732
imp 22776 89
imp 22777 89
imp 4496 22778
imp 22779 89
imp 22780 89
imp 22756 22781
imp 22782 89
imp 22783 89
all 22784
imp 22785 89
imp 22694 22786
imp 22745 4580
imp 22788 89
imp 22787 22789
imp 22790 89
imp 22791 89
imp 4473 22792
imp 22793 89
imp 22794 89
all 22795
imp 22796 89
imp 22699 1023
imp 1207 11398
all 22799
all 22800
imp 22801 1226
imp 22802 89
imp 22803 89
imp 262 22804
imp 22805 89
imp 22806 89
all 22807
imp 22808 89
imp 22809 89
all 22810
imp 22811 89
imp 22812 1262
imp 22813 89
imp 22814 89
all 22815
imp 22816 89
imp 22817 22732
imp 22818 89
imp 22819 89
imp 1246 22820
imp 22821 89
imp 22822 89
imp 22798 22823
imp 22824 89
imp 22825 89
all 22826
imp 22827 89
imp 22694 22828
imp 22745 1021
imp 22830 89
imp 22829 22831
imp 22832 89
imp 22833 89
imp 4626 22834
imp 22835 89
imp 22836 89
all 22837
imp 22838 89
+ 1 6217
+ 22840 5038
+ 22841 1466
= 22842 22088
imp 22839 22843
imp 22797 22844
imp 22755 22845
imp 22683 22846
imp 22668 22847
imp 22653 22848
imp 22638 22849
* 6906 6306
s 22851
= 17672 22852
imp 22853 89
all 22854
imp 22855 89
* 1 22852
+ 22857 4425
= 5038 22858
imp 22859 89
all 22860
imp 22861 89
imp 22862 89
imp 22856 22863
imp 22864 89
* 6906 4987
s 22866
= 17550 22867
imp 22868 89
all 22869
imp 22870 89
* 1 22867
+ 22872 4420
= 7609 22873
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
imp 22871 22878
imp 22879 89
* 6906 4978
s 22881
= 4794 22882
imp 22883 89
all 22884
imp 22885 89
* 1 22882
+ 22887 1420
= 4982 22888
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
imp 22886 22893
imp 22894 89
* 6906 5100
s 22896
= 4810 22897
imp 22898 89
all 22899
imp 22900 89
* 1 22897
+ 22902 1458
= 5093 22903
imp 22904 89
all 22905
imp 22906 89
imp 22907 89
imp 22901 22908
imp 22909 89
= 59 9170
imp 22911 89
all 22912
imp 22913 89
= 1 8599
imp 1117 22915
imp 22914 22916
all 22917
imp 22918 89
imp 22723 22919
imp 22920 89
+ 9170 1
= 22922 51
imp 22923 89
all 22924
imp 22925 89
imp 22926 9947
imp 4441 11929
all 22928
all 22929
imp 22930 4462
imp 22931 89
imp 22932 89
imp 262 22933
imp 22934 89
imp 22935 89
all 22936
imp 22937 89
imp 22938 89
all 22939
imp 22940 89
imp 22941 1262
imp 22942 89
imp 22943 89
all 22944
imp 22945 89
= 247 9170
imp 22947 89
all 22948
imp 22949 89
* 9170 1
= 22951 5
imp 22952 89
all 22953
imp 22954 89
imp 22955 89
imp 1268 22956
imp 22950 22957
imp 22958 89
imp 22946 22959
imp 22960 89
imp 22961 89
imp 9949 22962
imp 22963 89
imp 22964 89
imp 22927 22965
imp 22966 89
imp 22967 89
all 22968
imp 22969 89
imp 22921 22970
imp 22921 89
imp 22972 9376
imp 22973 89
imp 22971 22974
imp 22975 89
imp 22976 89
imp 5685 22977
imp 22978 89
imp 22979 89
all 22980
imp 22981 89
imp 22926 1130
imp 1757 11929
all 22984
all 22985
imp 22986 2084
imp 22987 89
imp 22988 89
imp 262 22989
imp 22990 89
imp 22991 89
all 22992
imp 22993 89
imp 22994 89
all 22995
imp 22996 89
imp 22997 1262
imp 22998 89
imp 22999 89
all 23000
imp 23001 89
imp 23002 22959
imp 23003 89
imp 23004 89
imp 3252 23005
imp 23006 89
imp 23007 89
imp 22983 23008
imp 23009 89
imp 23010 89
all 23011
imp 23012 89
imp 22921 23013
imp 22972 1023
imp 23015 89
imp 23014 23016
imp 23017 89
imp 23018 89
imp 5369 23019
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
imp 22926 1023
imp 1207 11929
all 23026
all 23027
imp 23028 1226
imp 23029 89
imp 23030 89
imp 262 23031
imp 23032 89
imp 23033 89
all 23034
imp 23035 89
imp 23036 89
all 23037
imp 23038 89
imp 23039 1262
imp 23040 89
imp 23041 89
all 23042
imp 23043 89
imp 23044 22959
imp 23045 89
imp 23046 89
imp 1246 23047
imp 23048 89
imp 23049 89
imp 23025 23050
imp 23051 89
imp 23052 89
all 23053
imp 23054 89
imp 22921 23055
imp 22972 1021
imp 23057 89
imp 23056 23058
imp 23059 89
imp 23060 89
imp 4473 23061
imp 23062 89
imp 23063 89
all 23064
imp 23065 89
+ 1 6220
+ 23067 6217
+ 23068 1429
+ 22104 5
= 23069 23070
imp 23066 23071
imp 23024 23072
imp 22982 23073
imp 22910 23074
imp 22895 23075
imp 22880 23076
imp 22865 23077
all 23078
* 7564 5038
s 23080
= 6446 23081
imp 23082 89
all 23083
imp 23084 89
* 1 23081
+ 23086 4445
= 6217 23087
imp 23088 89
all 23089
imp 23090 89
imp 23091 89
imp 23085 23092
imp 23093 89
* 7564 7609
s 23095
= 17672 23096
imp 23097 89
all 23098
imp 23099 89
* 1 23096
+ 23101 4425
= 6306 23102
imp 23103 89
all 23104
imp 23105 89
imp 23106 89
imp 23100 23107
imp 23108 89
* 7564 4982
s 23110
= 17550 23111
imp 23112 89
all 23113
imp 23114 89
* 1 23111
+ 23116 4420
= 4987 23117
imp 23118 89
all 23119
imp 23120 89
imp 23121 89
imp 23115 23122
imp 23123 89
* 7564 5093
s 23125
= 4794 23126
imp 23127 89
all 23128
imp 23129 89
* 1 23126
+ 23131 1420
= 4978 23132
imp 23133 89
all 23134
imp 23135 89
imp 23136 89
imp 23130 23137
imp 23138 89
imp 11559 301
all 23140
all 23141
imp 23142 11591
imp 23143 89
imp 23144 89
imp 262 23145
imp 23146 89
imp 23147 89
all 23148
imp 23149 89
imp 23150 89
all 23151
imp 23152 89
= 59 9745
imp 23154 89
all 23155
imp 23156 89
= 1 9170
imp 1117 23158
imp 23157 23159
all 23160
imp 23161 89
imp 22950 23162
imp 23163 89
+ 9745 1
= 23165 51
imp 23166 89
all 23167
imp 23168 89
imp 23169 1410
imp 1566 12445
all 23171
all 23172
imp 23173 3369
imp 23174 89
imp 23175 89
imp 262 23176
imp 23177 89
imp 23178 89
all 23179
imp 23180 89
imp 23181 89
all 23182
imp 23183 89
imp 23184 1262
imp 23185 89
imp 23186 89
all 23187
imp 23188 89
= 247 9745
imp 23190 89
all 23191
imp 23192 89
* 9745 1
= 23194 5
imp 23195 89
all 23196
imp 23197 89
imp 23198 89
imp 1268 23199
imp 23193 23200
imp 23201 89
imp 23189 23202
imp 23203 89
imp 23204 89
imp 3389 23205
imp 23206 89
imp 23207 89
imp 23170 23208
imp 23209 89
imp 23210 89
all 23211
imp 23212 89
imp 23164 23213
imp 23164 89
imp 23215 1130
imp 23216 89
imp 23214 23217
imp 23218 89
imp 23219 89
imp 23153 23220
imp 23221 89
imp 23222 89
all 23223
imp 23224 89
imp 23169 1130
imp 1757 12445
all 23227
all 23228
imp 23229 2084
imp 23230 89
imp 23231 89
imp 262 23232
imp 23233 89
imp 23234 89
all 23235
imp 23236 89
imp 23237 89
all 23238
imp 23239 89
imp 23240 1262
imp 23241 89
imp 23242 89
all 23243
imp 23244 89
imp 23245 23202
imp 23246 89
imp 23247 89
imp 3252 23248
imp 23249 89
imp 23250 89
imp 23226 23251
imp 23252 89
imp 23253 89
all 23254
imp 23255 89
imp 23164 23256
imp 23215 1023
imp 23258 89
imp 23257 23259
imp 23260 89
imp 23261 89
imp 5685 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
imp 23169 1023
imp 1207 12445
all 23269
all 23270
imp 23271 1226
imp 23272 89
imp 23273 89
imp 262 23274
imp 23275 89
imp 23276 89
all 23277
imp 23278 89
imp 23279 89
all 23280
imp 23281 89
imp 23282 1262
imp 23283 89
imp 23284 89
all 23285
imp 23286 89
imp 23287 23202
imp 23288 89
imp 23289 89
imp 1246 23290
imp 23291 89
imp 23292 89
imp 23268 23293
imp 23294 89
imp 23295 89
all 23296
imp 23297 89
imp 23164 23298
imp 23215 1021
imp 23300 89
imp 23299 23301
imp 23302 89
imp 23303 89
imp 5369 23304
imp 23305 89
imp 23306 89
all 23307
imp 23308 89
+ 1 6225
+ 23310 6220
+ 23311 1458
+ 6217 17
+ 23313 5
= 23312 23314
imp 23309 23315
imp 23267 23316
imp 23225 23317
imp 23139 23318
imp 23124 23319
imp 23109 23320
imp 23094 23321
all 23322
all 23323
* 8173 6217
s 23325
= 7256 23326
imp 23327 89
all 23328
imp 23329 89
* 1 23326
+ 23331 4591
= 6220 23332
imp 23333 89
all 23334
imp 23335 89
imp 23336 89
imp 23330 23337
imp 23338 89
* 8173 6306
s 23340
= 6446 23341
imp 23342 89
all 23343
imp 23344 89
* 1 23341
+ 23346 4445
= 5038 23347
imp 23348 89
all 23349
imp 23350 89
imp 23351 89
imp 23345 23352
imp 23353 89
* 8173 4987
s 23355
= 17672 23356
imp 23357 89
all 23358
imp 23359 89
* 1 23356
+ 23361 4425
= 7609 23362
imp 23363 89
all 23364
imp 23365 89
imp 23366 89
imp 23360 23367
imp 23368 89
* 8173 4978
s 23370
= 648 23371
imp 23372 89
all 23373
imp 23374 89
* 1 23371
+ 23376 142
= 4982 23377
imp 23378 89
all 23379
imp 23380 89
imp 23381 89
imp 23375 23382
imp 23383 89
imp 15751 12107
imp 23385 89
imp 23386 89
imp 262 23387
imp 23388 89
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
all 23393
imp 23394 89
= 59 10309
imp 23396 89
all 23397
imp 23398 89
= 1 9745
imp 1117 23400
imp 23399 23401
all 23402
imp 23403 89
imp 23193 23404
imp 23405 89
+ 10309 1
= 23407 51
imp 23408 89
all 23409
imp 23410 89
imp 23411 1410
imp 1566 12944
all 23413
all 23414
imp 23415 3369
imp 23416 89
imp 23417 89
imp 262 23418
imp 23419 89
imp 23420 89
all 23421
imp 23422 89
imp 23423 89
all 23424
imp 23425 89
imp 23426 1262
imp 23427 89
imp 23428 89
all 23429
imp 23430 89
= 247 10309
imp 23432 89
all 23433
imp 23434 89
* 10309 1
= 23436 5
imp 23437 89
all 23438
imp 23439 89
imp 23440 89
imp 1268 23441
imp 23435 23442
imp 23443 89
imp 23431 23444
imp 23445 89
imp 23446 89
imp 3389 23447
imp 23448 89
imp 23449 89
imp 23412 23450
imp 23451 89
imp 23452 89
all 23453
imp 23454 89
imp 23406 23455
imp 23406 89
imp 23457 1130
imp 23458 89
imp 23456 23459
imp 23460 89
imp 23461 89
imp 23395 23462
imp 23463 89
imp 23464 89
all 23465
imp 23466 89
imp 23411 1130
imp 1757 12944
all 23469
all 23470
imp 23471 2084
imp 23472 89
imp 23473 89
imp 262 23474
imp 23475 89
imp 23476 89
all 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
imp 23482 1262
imp 23483 89
imp 23484 89
all 23485
imp 23486 89
imp 23487 23444
imp 23488 89
imp 23489 89
imp 3252 23490
imp 23491 89
imp 23492 89
imp 23468 23493
imp 23494 89
imp 23495 89
all 23496
imp 23497 89
imp 23406 23498
imp 23457 1023
imp 23500 89
imp 23499 23501
imp 23502 89
imp 23503 89
imp 23153 23504
imp 23505 89
imp 23506 89
all 23507
imp 23508 89
imp 23411 1023
imp 1207 12944
all 23511
all 23512
imp 23513 1226
imp 23514 89
imp 23515 89
imp 262 23516
imp 23517 89
imp 23518 89
all 23519
imp 23520 89
imp 23521 89
all 23522
imp 23523 89
imp 23524 1262
imp 23525 89
imp 23526 89
all 23527
imp 23528 89
imp 23529 23444
imp 23530 89
imp 23531 89
imp 1246 23532
imp 23533 89
imp 23534 89
imp 23510 23535
imp 23536 89
imp 23537 89
all 23538
imp 23539 89
imp 23406 23540
imp 23457 1021
imp 23542 89
imp 23541 23543
imp 23544 89
imp 23545 89
imp 5685 23546
imp 23547 89
imp 23548 89
all 23549
imp 23550 89
+ 1 7331
+ 23552 6225
+ 23553 127
+ 6220 17
+ 23555 5
= 23554 23556
imp 23551 23557
imp 23509 23558
imp 23467 23559
imp 23384 23560
imp 23369 23561
imp 23354 23562
imp 23339 23563
all 23564
all 23565
all 23566
* 8770 6220
s 23568
= 6538 23569
imp 23570 89
all 23571
imp 23572 89
* 1 23569
+ 23574 4437
= 6225 23575
imp 23576 89
all 23577
imp 23578 89
imp 23579 89
imp 23573 23580
imp 23581 89
* 8770 5038
s 23583
= 7256 23584
imp 23585 89
all 23586
imp 23587 89
* 1 23584
+ 23589 4591
= 6217 23590
imp 23591 89
all 23592
imp 23593 89
imp 23594 89
imp 23588 23595
imp 23596 89
* 8770 7609
s 23598
= 1428 23599
imp 23600 89
all 23601
imp 23602 89
* 1 23599
+ 23604 450
= 6306 23605
imp 23606 89
all 23607
imp 23608 89
imp 23609 89
imp 23603 23610
imp 23611 89
* 8770 4982
s 23613
= 648 23614
imp 23615 89
all 23616
imp 23617 89
* 1 23614
+ 23619 142
= 4987 23620
imp 23621 89
all 23622
imp 23623 89
imp 23624 89
imp 23618 23625
imp 23626 89
= 59 10852
imp 23628 89
all 23629
imp 23630 89
= 1 10309
imp 1117 23632
imp 23631 23633
all 23634
imp 23635 89
imp 23435 23636
imp 23637 89
+ 10852 1
= 23639 51
imp 23640 89
all 23641
imp 23642 89
imp 23643 1410
imp 1566 13443
all 23645
all 23646
imp 23647 3369
imp 23648 89
imp 23649 89
imp 262 23650
imp 23651 89
imp 23652 89
all 23653
imp 23654 89
imp 23655 89
all 23656
imp 23657 89
imp 23658 1262
imp 23659 89
imp 23660 89
all 23661
imp 23662 89
= 247 10852
imp 23664 89
all 23665
imp 23666 89
* 10852 1
= 23668 5
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
imp 1268 23673
imp 23667 23674
imp 23675 89
imp 23663 23676
imp 23677 89
imp 23678 89
imp 3389 23679
imp 23680 89
imp 23681 89
imp 23644 23682
imp 23683 89
imp 23684 89
all 23685
imp 23686 89
imp 23638 23687
imp 23638 89
imp 23689 1130
imp 23690 89
imp 23688 23691
imp 23692 89
imp 23693 89
imp 6750 23694
imp 23695 89
imp 23696 89
all 23697
imp 23698 89
imp 23643 1130
imp 1757 13443
all 23701
all 23702
imp 23703 2084
imp 23704 89
imp 23705 89
imp 262 23706
imp 23707 89
imp 23708 89
all 23709
imp 23710 89
imp 23711 89
all 23712
imp 23713 89
imp 23714 1262
imp 23715 89
imp 23716 89
all 23717
imp 23718 89
imp 23719 23676
imp 23720 89
imp 23721 89
imp 3252 23722
imp 23723 89
imp 23724 89
imp 23700 23725
imp 23726 89
imp 23727 89
all 23728
imp 23729 89
imp 23638 23730
imp 23689 1023
imp 23732 89
imp 23731 23733
imp 23734 89
imp 23735 89
imp 23395 23736
imp 23737 89
imp 23738 89
all 23739
imp 23740 89
imp 23643 1023
imp 1207 13443
all 23743
all 23744
imp 23745 1226
imp 23746 89
imp 23747 89
imp 262 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 23756 1262
imp 23757 89
imp 23758 89
all 23759
imp 23760 89
imp 23761 23676
imp 23762 89
imp 23763 89
imp 1246 23764
imp 23765 89
imp 23766 89
imp 23742 23767
imp 23768 89
imp 23769 89
all 23770
imp 23771 89
imp 23638 23772
imp 23689 1021
imp 23774 89
imp 23773 23775
imp 23776 89
imp 23777 89
imp 3380 23778
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
+ 1 7952
+ 23784 7331
+ 23785 127
+ 6225 17
+ 23787 5
= 23786 23788
imp 23783 23789
imp 23741 23790
imp 23699 23791
imp 23627 23792
imp 23612 23793
imp 23597 23794
imp 23582 23795
all 23796
all 23797
all 23798
all 23799
* 9332 6225
s 23801
= 6555 23802
imp 23803 89
all 23804
imp 23805 89
* 1 23802
+ 23807 5132
= 7331 23808
imp 23809 89
all 23810
imp 23811 89
imp 23812 89
imp 23806 23813
imp 23814 89
* 9332 6217
s 23816
= 5058 23817
imp 23818 89
all 23819
imp 23820 89
* 1 23817
+ 23822 598
= 6220 23823
imp 23824 89
all 23825
imp 23826 89
imp 23827 89
imp 23821 23828
imp 23829 89
* 9332 6306
s 23831
= 1428 23832
imp 23833 89
all 23834
imp 23835 89
* 1 23832
+ 23837 450
= 5038 23838
imp 23839 89
all 23840
imp 23841 89
imp 23842 89
imp 23836 23843
imp 23844 89
* 9332 4987
s 23846
= 648 23847
imp 23848 89
all 23849
imp 23850 89
* 1 23847
+ 23852 142
= 7609 23853
imp 23854 89
all 23855
imp 23856 89
imp 23857 89
imp 23851 23858
imp 23859 89
= 59 11382
imp 23861 89
all 23862
imp 23863 89
= 1 10852
imp 1117 23865
imp 23864 23866
all 23867
imp 23868 89
imp 23667 23869
imp 23870 89
+ 11382 1
= 23872 51
imp 23873 89
all 23874
imp 23875 89
imp 23876 1410
imp 1566 13880
all 23878
all 23879
imp 23880 3369
imp 23881 89
imp 23882 89
imp 262 23883
imp 23884 89
imp 23885 89
all 23886
imp 23887 89
imp 23888 89
all 23889
imp 23890 89
imp 23891 1262
imp 23892 89
imp 23893 89
all 23894
imp 23895 89
= 247 11382
imp 23897 89
all 23898
imp 23899 89
* 11382 1
= 23901 5
imp 23902 89
all 23903
imp 23904 89
imp 23905 89
imp 1268 23906
imp 23900 23907
imp 23908 89
imp 23896 23909
imp 23910 89
imp 23911 89
imp 3389 23912
imp 23913 89
imp 23914 89
imp 23877 23915
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
imp 23871 23920
imp 23871 89
imp 23922 1130
imp 23923 89
imp 23921 23924
imp 23925 89
imp 23926 89
imp 6841 23927
imp 23928 89
imp 23929 89
all 23930
imp 23931 89
imp 23876 1130
imp 1757 13880
all 23934
all 23935
imp 23936 2084
imp 23937 89
imp 23938 89
imp 262 23939
imp 23940 89
imp 23941 89
all 23942
imp 23943 89
imp 23944 89
all 23945
imp 23946 89
imp 23947 1262
imp 23948 89
imp 23949 89
all 23950
imp 23951 89
imp 23952 23909
imp 23953 89
imp 23954 89
imp 3252 23955
imp 23956 89
imp 23957 89
imp 23933 23958
imp 23959 89
imp 23960 89
all 23961
imp 23962 89
imp 23871 23963
imp 23922 1023
imp 23965 89
imp 23964 23966
imp 23967 89
imp 23968 89
imp 17172 23969
imp 23970 89
imp 23971 89
all 23972
imp 23973 89
imp 23876 1023
imp 1207 13880
all 23976
all 23977
imp 23978 1226
imp 23979 89
imp 23980 89
imp 262 23981
imp 23982 89
imp 23983 89
all 23984
imp 23985 89
imp 23986 89
all 23987
imp 23988 89
imp 23989 1262
imp 23990 89
imp 23991 89
all 23992
imp 23993 89
imp 23994 23909
imp 23995 89
imp 23996 89
imp 1246 23997
imp 23998 89
imp 23999 89
imp 23975 24000
imp 24001 89
imp 24002 89
all 24003
imp 24004 89
imp 23871 24005
imp 23922 1021
imp 24007 89
imp 24006 24008
imp 24009 89
imp 24010 89
imp 3380 24011
imp 24012 89
imp 24013 89
all 24014
imp 24015 89
+ 1 6271
+ 24017 7952
+ 24018 127
+ 7331 17
+ 24020 5
= 24019 24021
imp 24016 24022
imp 23974 24023
imp 23932 24024
imp 23860 24025
imp 23845 24026
imp 23830 24027
imp 23815 24028
all 24029
all 24030
all 24031
all 24032
all 24033
* 9903 7331
s 24035
= 1405 24036
imp 24037 89
all 24038
imp 24039 89
* 1 24036
+ 24041 605
= 7952 24042
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
imp 24040 24047
imp 24048 89
* 9903 6220
s 24050
= 5058 24051
imp 24052 89
all 24053
imp 24054 89
* 1 24051
+ 24056 598
= 6225 24057
imp 24058 89
all 24059
imp 24060 89
imp 24061 89
imp 24055 24062
imp 24063 89
* 9903 5038
s 24065
= 1428 24066
imp 24067 89
all 24068
imp 24069 89
* 1 24066
+ 24071 450
= 6217 24072
imp 24073 89
all 24074
imp 24075 89
imp 24076 89
imp 24070 24077
imp 24078 89
* 9903 7609
s 24080
= 648 24081
imp 24082 89
all 24083
imp 24084 89
* 1 24081
+ 24086 142
= 6306 24087
imp 24088 89
all 24089
imp 24090 89
imp 24091 89
imp 24085 24092
imp 24093 89
= 59 11913
imp 24095 89
all 24096
imp 24097 89
= 1 11382
imp 1117 24099
imp 24098 24100
all 24101
imp 24102 89
imp 23900 24103
imp 24104 89
+ 11913 1
= 24106 51
imp 24107 89
all 24108
imp 24109 89
imp 24110 1410
imp 1566 14310
all 24112
all 24113
imp 24114 3369
imp 24115 89
imp 24116 89
imp 262 24117
imp 24118 89
imp 24119 89
all 24120
imp 24121 89
imp 24122 89
all 24123
imp 24124 89
imp 24125 1262
imp 24126 89
imp 24127 89
all 24128
imp 24129 89
= 247 11913
imp 24131 89
all 24132
imp 24133 89
* 11913 1
= 24135 5
imp 24136 89
all 24137
imp 24138 89
imp 24139 89
imp 1268 24140
imp 24134 24141
imp 24142 89
imp 24130 24143
imp 24144 89
imp 24145 89
imp 3389 24146
imp 24147 89
imp 24148 89
imp 24111 24149
imp 24150 89
imp 24151 89
all 24152
imp 24153 89
imp 24105 24154
imp 24105 89
imp 24156 1130
imp 24157 89
imp 24155 24158
imp 24159 89
imp 24160 89
imp 17119 24161
imp 24162 89
imp 24163 89
all 24164
imp 24165 89
imp 24110 1130
imp 1757 14310
all 24168
all 24169
imp 24170 2084
imp 24171 89
imp 24172 89
imp 262 24173
imp 24174 89
imp 24175 89
all 24176
imp 24177 89
imp 24178 89
all 24179
imp 24180 89
imp 24181 1262
imp 24182 89
imp 24183 89
all 24184
imp 24185 89
imp 24186 24143
imp 24187 89
imp 24188 89
imp 3252 24189
imp 24190 89
imp 24191 89
imp 24167 24192
imp 24193 89
imp 24194 89
all 24195
imp 24196 89
imp 24105 24197
imp 24156 1023
imp 24199 89
imp 24198 24200
imp 24201 89
imp 24202 89
imp 17172 24203
imp 24204 89
imp 24205 89
all 24206
imp 24207 89
imp 24110 1023
imp 1207 14310
all 24210
all 24211
imp 24212 1226
imp 24213 89
imp 24214 89
imp 262 24215
imp 24216 89
imp 24217 89
all 24218
imp 24219 89
imp 24220 89
all 24221
imp 24222 89
imp 24223 1262
imp 24224 89
imp 24225 89
all 24226
imp 24227 89
imp 24228 24143
imp 24229 89
imp 24230 89
imp 1246 24231
imp 24232 89
imp 24233 89
imp 24209 24234
imp 24235 89
imp 24236 89
all 24237
imp 24238 89
imp 24105 24239
imp 24156 1021
imp 24241 89
imp 24240 24242
imp 24243 89
imp 24244 89
imp 3380 24245
imp 24246 89
imp 24247 89
all 24248
imp 24249 89
+ 1 7377
+ 24251 6271
+ 24252 127
+ 7952 17
+ 24254 5
= 24253 24255
imp 24250 24256
imp 24208 24257
imp 24166 24258
imp 24094 24259
imp 24079 24260
imp 24064 24261
imp 24049 24262
all 24263
all 24264
all 24265
all 24266
all 24267
all 24268
= 5951 6225
imp 24270 89
all 24271
imp 24272 89
= 7801 6225
imp 24274 89
all 24275
imp 24276 89
= 5951 6723
imp 24278 89
all 24279
imp 24280 89
= 6618 6814
imp 24282 89
all 24283
imp 24284 89
= 8409 5
imp 24286 89
all 24287
imp 24288 89
= 6618 5
imp 24290 89
all 24291
imp 24292 89
imp 24289 24293
imp 24285 24294
= 6945 17
imp 24296 89
all 24297
imp 24298 89
= 6945 5
imp 24300 89
all 24301
imp 24302 89
imp 123 24303
imp 24299 24304
all 24305
spec 140 5475 5378
spec 24306 7156 24307
spec 24295 6220 24308
spec 117 5475 5378
mp 24281 24309 24310
mp 24277 24311 5378
mp 24273 5378 24312
spec 24269 1458 24313
spec 24034 1429 24314
spec 23800 1466 24315
spec 23567 1527 24316
spec 23324 1418 24317
spec 23079 809 24318
spec 22850 776 24319
mp 22623 24320 5378
mp 22608 24321 5378
mp 22593 24322 5378
mp 22577 24323 5378
mp 22562 24324 5378
mp 22520 24325 5378
mp 22478 24326 5378
mp 22084 22422 24327
imp 1465 6860
imp 24329 89
imp 24330 89
imp 262 24331
imp 24332 89
imp 24333 89
all 24334
imp 24335 89
imp 24336 89
all 24337
imp 24338 89
imp 24339 22834
imp 24340 89
imp 24341 89
all 24342
imp 24343 89
+ 1 776
= 1527 24345
imp 24344 24346
imp 22755 24347
imp 5685 23019
imp 24349 89
imp 24350 89
all 24351
imp 24352 89
imp 1427 6983
imp 24354 89
imp 24355 89
imp 262 24356
imp 24357 89
imp 24358 89
all 24359
imp 24360 89
imp 24361 89
all 24362
imp 24363 89
imp 24364 23061
imp 24365 89
imp 24366 89
all 24367
imp 24368 89
+ 1 809
= 5 24370
imp 24369 24371
imp 24353 24372
all 24373
= 59 7377
imp 24375 89
all 24376
imp 24377 89
= 1 6271
imp 1117 24379
imp 24378 24380
all 24381
imp 24382 89
imp 14453 24383
imp 24384 89
imp 9694 206
* 7377 5
+ 24387 1
= 24388 4420
imp 24389 89
imp 9703 24390
imp 24391 89
imp 24392 89
all 24393
imp 24394 89
imp 9699 24395
imp 24396 89
imp 24386 24397
imp 24398 89
imp 23153 23262
imp 24400 89
imp 24401 89
all 24402
imp 24403 89
imp 1237 23304
imp 24405 89
imp 24406 89
all 24407
imp 24408 89
imp 24409 4179
imp 24404 24410
all 24411
all 24412
imp 24399 24413
imp 21794 24414
imp 10258 206
* 7998 5
+ 24417 1
= 24418 17
imp 24419 89
imp 10267 24420
imp 24421 89
imp 24422 89
all 24423
imp 24424 89
imp 10263 24425
imp 24426 89
imp 24416 24427
imp 24428 89
imp 3243 23504
imp 24430 89
imp 24431 89
all 24432
imp 24433 89
imp 1237 23546
imp 24435 89
imp 24436 89
all 24437
imp 24438 89
imp 24439 4179
imp 24434 24440
all 24441
all 24442
imp 24429 24443
imp 22694 24444
all 24445
spec 4217 7952 5378
spec 24446 1458 24447
spec 24415 605 24448
mp 24385 24449 5378
mp 20324 24450 5378
spec 24374 1418 24451
spec 24348 4425 24452
mp 22562 24453 5378
mp 21855 24454 5378
mp 22078 24328 24455
imp 21779 22834
imp 24457 89
imp 24458 89
all 24459
imp 24460 89
= 1418 16277
imp 24461 24462
imp 22797 24463
imp 24339 23061
imp 24465 89
imp 24466 89
all 24467
imp 24468 89
= 5 24345
imp 24469 24470
imp 23024 24471
all 24472
= 24388 1420
imp 24474 89
imp 9703 24475
imp 24476 89
imp 24477 89
all 24478
imp 24479 89
imp 9699 24480
imp 24481 89
imp 24386 24482
imp 24483 89
imp 23267 24410
all 24485
all 24486
imp 24484 24487
imp 21794 24488
spec 24446 1429 24447
spec 24489 598 24490
mp 24385 24491 5378
mp 20335 24492 5378
spec 24473 809 24493
spec 24464 4420 24494
mp 22520 24495 5378
mp 21897 24496 5378
mp 22076 24456 24497
imp 22699 4580
imp 4632 11398
all 24500
all 24501
imp 24502 4652
imp 24503 89
imp 24504 89
imp 262 24505
imp 24506 89
imp 24507 89
all 24508
imp 24509 89
imp 24510 89
all 24511
imp 24512 89
imp 24513 1262
imp 24514 89
imp 24515 89
all 24516
imp 24517 89
imp 24518 22732
imp 24519 89
imp 24520 89
imp 4628 24521
imp 24522 89
imp 24523 89
imp 24499 24524
imp 24525 89
imp 24526 89
all 24527
imp 24528 89
imp 22694 24529
imp 22745 4681
imp 24531 89
imp 24530 24532
imp 24533 89
imp 24534 89
imp 4626 24535
imp 24536 89
imp 24537 89
all 24538
imp 24539 89
imp 17119 22834
imp 24541 89
imp 24542 89
all 24543
imp 24544 89
= 809 15797
imp 24545 24546
imp 24540 24547
imp 4473 23019
imp 24549 89
imp 24550 89
all 24551
imp 24552 89
imp 21779 23061
imp 24554 89
imp 24555 89
all 24556
imp 24557 89
= 5 16277
imp 24558 24559
imp 24553 24560
all 24561
= 24388 1458
imp 24563 89
imp 9703 24564
imp 24565 89
imp 24566 89
all 24567
imp 24568 89
imp 9699 24569
imp 24570 89
imp 24386 24571
imp 24572 89
imp 5369 23262
imp 24574 89
imp 24575 89
all 24576
imp 24577 89
imp 24578 24410
all 24579
all 24580
imp 24573 24581
imp 21794 24582
spec 24446 1466 24447
spec 24583 450 24584
mp 24385 24585 5378
mp 20346 24586 5378
spec 24562 776 24587
spec 24548 1420 24588
mp 22478 24589 5378
mp 21939 24590 5378
mp 22075 24498 24591
= 648 450
imp 24593 89
all 24594
imp 24595 89
* 142 776
+ 24597 127
= 24598 7952
imp 24599 89
imp 24596 24600
imp 24601 89
* 142 605
+ 24603 17
= 24604 7331
imp 24605 89
imp 2576 24606
imp 24607 89
+ 3838 5
= 24609 9784
imp 24610 89
imp 597 24611
imp 24612 89
= 4278 450
imp 24614 89
all 24615
imp 24616 89
imp 24617 206
= 1620 3329
imp 24619 89
all 24620
imp 24621 89
imp 24622 1116
imp 24623 22093
imp 24618 24624
imp 24613 24625
imp 24608 24626
imp 24602 24627
= 1428 598
imp 24629 89
all 24630
imp 24631 89
* 450 809
+ 24633 142
= 24634 6271
imp 24635 89
imp 24632 24636
imp 24637 89
= 648 598
imp 24639 89
all 24640
imp 24641 89
* 450 776
+ 24643 127
= 24644 7952
imp 24645 89
imp 24642 24646
imp 24647 89
* 450 605
+ 24649 5
= 24650 10348
imp 24651 89
imp 769 24652
imp 24653 89
s 4283
+ 24655 1
= 24656 598
imp 24657 89
all 24658
imp 24659 89
imp 24660 206
= 1412 4283
imp 24662 89
all 24663
imp 24664 89
imp 24665 1116
imp 24666 22110
imp 24661 24667
imp 24654 24668
imp 24648 24669
imp 24638 24670
all 24671
= 5058 605
imp 24673 89
all 24674
imp 24675 89
* 598 1418
+ 24677 450
= 24678 7377
imp 24679 89
imp 24676 24680
imp 24681 89
* 598 809
+ 24683 17
= 24684 6271
imp 24685 89
imp 4276 24686
imp 24687 89
* 598 776
+ 24689 5
= 24690 10891
imp 24691 89
imp 1028 24692
imp 24693 89
s 3325
+ 24695 1
= 24696 605
imp 24697 89
all 24698
imp 24699 89
imp 24700 206
= 2797 3325
imp 24702 89
all 24703
imp 24704 89
imp 24705 1116
= 776 22131
imp 24706 24707
imp 24701 24708
imp 24694 24709
imp 24688 24710
imp 24682 24711
all 24712
all 24713
* 605 1527
+ 24715 127
= 24716 7998
imp 24717 89
imp 4310 24718
imp 24719 89
* 605 1418
+ 24721 17
= 24722 7377
imp 24723 89
imp 4319 24724
imp 24725 89
* 605 809
+ 24727 5
= 24728 11421
imp 24729 89
imp 1207 24730
imp 24731 89
+ 3320 1
= 809 24733
imp 4342 24734
imp 4336 24735
imp 24732 24736
imp 24726 24737
imp 24720 24738
all 24739
all 24740
all 24741
= 648 809
imp 24743 89
all 24744
imp 24745 89
* 776 1466
+ 24747 127
= 24748 8599
imp 24749 89
imp 24746 24750
imp 24751 89
= 751 809
imp 24753 89
all 24754
imp 24755 89
* 776 1527
+ 24757 17
= 24758 7998
imp 24759 89
imp 24756 24760
imp 24761 89
* 776 142
+ 24763 5
= 24764 11952
imp 24765 89
imp 1757 24766
imp 24767 89
= 4278 809
imp 24769 89
all 24770
imp 24771 89
imp 24772 206
+ 809 1
= 24774 3329
imp 24775 89
all 24776
imp 24777 89
imp 24778 1116
+ 1636 1
= 142 24780
imp 24779 24781
imp 24773 24782
imp 24768 24783
imp 24762 24784
imp 24752 24785
all 24786
all 24787
all 24788
all 24789
= 648 1418
imp 24791 89
all 24792
imp 24793 89
* 809 1429
+ 24795 127
= 24796 9170
imp 24797 89
imp 24794 24798
imp 24799 89
= 751 1418
imp 24801 89
all 24802
imp 24803 89
* 809 450
+ 24805 17
= 24806 8599
imp 24807 89
imp 24804 24808
imp 24809 89
* 809 142
+ 24811 5
= 24812 12468
imp 24813 89
imp 1566 24814
imp 24815 89
= 4278 1418
imp 24817 89
all 24818
imp 24819 89
imp 24820 206
+ 1418 1
= 24822 3329
imp 24823 89
all 24824
imp 24825 89
imp 24826 1116
+ 1429 450
+ 24828 1
= 142 24829
imp 24827 24830
imp 24821 24831
imp 24816 24832
imp 24810 24833
imp 24800 24834
all 24835
all 24836
all 24837
all 24838
all 24839
= 648 1527
imp 24841 89
all 24842
imp 24843 89
* 1418 598
+ 24845 127
= 24846 9745
imp 24847 89
imp 24844 24848
imp 24849 89
= 751 1527
imp 24851 89
all 24852
imp 24853 89
* 1418 450
+ 24855 17
= 24856 9170
imp 24857 89
imp 24854 24858
imp 24859 89
* 1418 142
+ 24861 5
= 24862 12967
imp 24863 89
imp 1531 24864
imp 24865 89
= 4278 1527
imp 24867 89
all 24868
imp 24869 89
imp 24870 206
+ 1527 1
= 24872 3329
imp 24873 89
all 24874
imp 24875 89
imp 24876 1116
imp 24877 4344
imp 24871 24878
imp 24866 24879
imp 24860 24880
imp 24850 24881
all 24882
all 24883
all 24884
all 24885
all 24886
all 24887
= 4311 10309
imp 24889 89
imp 4310 24890
imp 24891 89
= 4321 9745
imp 24893 89
imp 4319 24894
imp 24895 89
= 4327 13466
imp 24897 89
imp 1207 24898
imp 24899 89
imp 24900 4346
imp 24896 24901
imp 24892 24902
all 24903
all 24904
all 24905
all 24906
all 24907
all 24908
all 24909
= 4311 10852
imp 24911 89
imp 4310 24912
imp 24913 89
+ 10852 776
= 4327 24915
imp 24916 89
imp 1207 24917
imp 24918 89
imp 24919 4346
imp 4325 24920
imp 24914 24921
all 24922
all 24923
all 24924
all 24925
all 24926
all 24927
all 24928
all 24929
spec 4358 7331 5378
spec 24930 6225 24931
spec 24910 127 24932
spec 24888 605 24933
spec 24840 598 24934
spec 24790 450 24935
spec 24742 17 24936
spec 24714 5 24937
spec 24672 1 24938
spec 24628 142 24939
mp 9204 24940 5378
mp 9208 24941 5378
mp 9213 24942 5378
mp 5117 24943 5378
mp 5123 24944 5378
mp 22074 24592 24945
subst 21945 21946 4445 22072 24946
intro 24947
imp 22699 12085
imp 12091 11398
all 24950
all 24951
imp 24952 12107
imp 24953 89
imp 24954 89
imp 262 24955
imp 24956 89
imp 24957 89
all 24958
imp 24959 89
imp 24960 89
all 24961
imp 24962 89
imp 24963 1262
imp 24964 89
imp 24965 89
all 24966
imp 24967 89
imp 24968 22732
imp 24969 89
imp 24970 89
imp 12087 24971
imp 24972 89
imp 24973 89
imp 24949 24974
imp 24975 89
imp 24976 89
all 24977
imp 24978 89
imp 22694 24979
imp 22745 11553
imp 24981 89
imp 24980 24982
imp 24983 89
imp 24984 89
imp 858 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
= 6538 20414
imp 24991 89
all 24992
imp 24993 89
+ 20419 4437
= 5093 24995
imp 24996 89
all 24997
imp 24998 89
imp 24999 89
imp 24994 25000
imp 25001 89
= 6555 20733
imp 25003 89
all 25004
imp 25005 89
+ 20738 5132
= 4978 25007
imp 25008 89
all 25009
imp 25010 89
imp 25011 89
imp 25006 25012
imp 25013 89
= 7 20733
imp 25015 89
all 25016
imp 25017 89
+ 20738 5
= 4978 25019
imp 25020 89
all 25021
imp 25022 89
imp 25023 89
imp 25018 25024
imp 25025 89
= 4437 1
imp 25026 25027
imp 25014 25028
= 184 20980
imp 25030 89
all 25031
imp 25032 89
+ 20985 17
= 4982 25034
imp 25035 89
all 25036
imp 25037 89
imp 25038 89
imp 25033 25039
imp 25040 89
= 7 20980
imp 25042 89
all 25043
imp 25044 89
+ 20985 5
= 4982 25046
imp 25047 89
all 25048
imp 25049 89
imp 25050 89
imp 25045 25051
imp 25052 89
imp 25053 119
imp 25041 25054
all 25055
* 384 4982
s 25057
= 184 25058
imp 25059 89
all 25060
imp 25061 89
* 1 25058
+ 25063 17
= 4987 25064
imp 25065 89
all 25066
imp 25067 89
imp 25068 89
imp 25062 25069
imp 25070 89
= 7 25058
imp 25072 89
all 25073
imp 25074 89
+ 25063 5
= 4987 25076
imp 25077 89
all 25078
imp 25079 89
imp 25080 89
imp 25075 25081
imp 25082 89
imp 25083 119
imp 25071 25084
all 25085
all 25086
= 7609 548
imp 25088 89
all 25089
imp 25090 89
imp 25091 89
imp 546 25092
imp 25093 89
= 7609 703
imp 25095 89
all 25096
imp 25097 89
imp 25098 89
imp 702 25099
imp 25100 89
imp 25101 119
imp 25094 25102
all 25103
all 25104
all 25105
spec 716 5100 5378
spec 25106 5529 25107
spec 25087 7156 25108
spec 25056 4591 25109
spec 25029 450 25110
mp 25002 25111 5378
mp 20427 25112 5378
subst 24990 4591 450 25113 5378
mp 21939 24948 25114
intro 25115
imp 22699 15989
imp 6719 11398
all 25118
all 25119
imp 25120 6739
imp 25121 89
imp 25122 89
imp 262 25123
imp 25124 89
imp 25125 89
all 25126
imp 25127 89
imp 25128 89
all 25129
imp 25130 89
imp 25131 1262
imp 25132 89
imp 25133 89
all 25134
imp 25135 89
imp 25136 22732
imp 25137 89
imp 25138 89
imp 19055 25139
imp 25140 89
imp 25141 89
imp 25117 25142
imp 25143 89
imp 25144 89
all 25145
imp 25146 89
imp 22694 25147
imp 22745 12085
imp 25149 89
imp 25148 25150
imp 25151 89
imp 25152 89
imp 858 25153
imp 25154 89
imp 25155 89
all 25156
imp 25157 89
= 6555 20399
imp 25159 89
all 25160
imp 25161 89
+ 20404 5132
= 4982 25163
imp 25164 89
all 25165
imp 25166 89
imp 25167 89
imp 25162 25168
imp 25169 89
= 7157 20718
imp 25171 89
all 25172
imp 25173 89
+ 20723 5475
= 4987 25175
imp 25176 89
all 25177
imp 25178 89
imp 25179 89
imp 25174 25180
imp 25181 89
= 7 20718
imp 25183 89
all 25184
imp 25185 89
+ 20723 5
= 4987 25187
imp 25188 89
all 25189
imp 25190 89
imp 25191 89
imp 25186 25192
imp 25193 89
= 5132 1
imp 25194 25195
imp 25182 25196
= 184 20965
imp 25198 89
all 25199
imp 25200 89
+ 20970 17
= 7609 25202
imp 25203 89
all 25204
imp 25205 89
imp 25206 89
imp 25201 25207
imp 25208 89
= 7 20965
imp 25210 89
all 25211
imp 25212 89
+ 20970 5
= 7609 25214
imp 25215 89
all 25216
imp 25217 89
imp 25218 89
imp 25213 25219
imp 25220 89
imp 25221 119
imp 25209 25222
all 25223
* 384 7609
s 25225
= 184 25226
imp 25227 89
all 25228
imp 25229 89
* 1 25226
+ 25231 17
= 6306 25232
imp 25233 89
all 25234
imp 25235 89
imp 25236 89
imp 25230 25237
imp 25238 89
= 7 25226
imp 25240 89
all 25241
imp 25242 89
+ 25231 5
= 6306 25244
imp 25245 89
all 25246
imp 25247 89
imp 25248 89
imp 25243 25249
imp 25250 89
imp 25251 119
imp 25239 25252
all 25253
all 25254
= 5038 548
imp 25256 89
all 25257
imp 25258 89
imp 25259 89
imp 546 25260
imp 25261 89
= 5038 703
imp 25263 89
all 25264
imp 25265 89
imp 25266 89
imp 702 25267
imp 25268 89
imp 25269 119
imp 25262 25270
all 25271
all 25272
all 25273
spec 716 4978 5378
spec 25274 5093 25275
spec 25255 7156 25276
spec 25224 4437 25277
spec 25197 598 25278
mp 25170 25279 5378
mp 20412 25280 5378
subst 25158 4437 598 25281 5378
mp 21897 25116 25282
intro 25283
imp 22699 16062
imp 1021 16062
imp 6810 11398
all 25287
all 25288
imp 25289 6830
imp 25290 89
imp 25291 89
imp 262 25292
imp 25293 89
imp 25294 89
all 25295
imp 25296 89
imp 25297 89
all 25298
imp 25299 89
imp 25300 1262
imp 25301 89
imp 25302 89
all 25303
imp 25304 89
imp 25305 22732
imp 25306 89
imp 25307 89
imp 25286 25308
imp 25309 89
imp 25310 89
imp 25285 25311
imp 25312 89
imp 25313 89
all 25314
imp 25315 89
imp 22694 25316
imp 22745 15989
imp 25318 89
imp 25317 25319
imp 25320 89
imp 25321 89
imp 858 25322
imp 25323 89
imp 25324 89
all 25325
imp 25326 89
= 7157 20384
imp 25328 89
all 25329
imp 25330 89
+ 20389 5475
= 7609 25332
imp 25333 89
all 25334
imp 25335 89
imp 25336 89
imp 25331 25337
imp 25338 89
= 7801 20703
imp 25340 89
all 25341
imp 25342 89
+ 20708 4501
= 6306 25344
imp 25345 89
all 25346
imp 25347 89
imp 25348 89
imp 25343 25349
imp 25350 89
= 7 20703
imp 25352 89
all 25353
imp 25354 89
+ 20708 5
= 6306 25356
imp 25357 89
all 25358
imp 25359 89
imp 25360 89
imp 25355 25361
imp 25362 89
= 5475 1
imp 25363 25364
imp 25351 25365
= 184 20950
imp 25367 89
all 25368
imp 25369 89
+ 20955 17
= 5038 25371
imp 25372 89
all 25373
imp 25374 89
imp 25375 89
imp 25370 25376
imp 25377 89
= 7 20950
imp 25379 89
all 25380
imp 25381 89
+ 20955 5
= 5038 25383
imp 25384 89
all 25385
imp 25386 89
imp 25387 89
imp 25382 25388
imp 25389 89
imp 25390 119
imp 25378 25391
all 25392
* 384 5038
s 25394
= 184 25395
imp 25396 89
all 25397
imp 25398 89
* 1 25395
+ 25400 17
= 6217 25401
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
imp 25399 25406
imp 25407 89
= 7 25395
imp 25409 89
all 25410
imp 25411 89
+ 25400 5
= 6217 25413
imp 25414 89
all 25415
imp 25416 89
imp 25417 89
imp 25412 25418
imp 25419 89
imp 25420 119
imp 25408 25421
all 25422
all 25423
= 6220 548
imp 25425 89
all 25426
imp 25427 89
imp 25428 89
imp 546 25429
imp 25430 89
= 6220 703
imp 25432 89
all 25433
imp 25434 89
imp 25435 89
imp 702 25436
imp 25437 89
imp 25438 119
imp 25431 25439
all 25440
all 25441
all 25442
spec 716 4987 5378
spec 25443 4982 25444
spec 25424 7156 25445
spec 25393 5132 25446
spec 25366 605 25447
mp 25339 25448 5378
mp 20397 25449 5378
subst 25327 5132 605 25450 5378
mp 21855 25284 25451
intro 25452
mp 20445 5378 5378
intro 25454
intro 25455
mp 20447 5378 25456
intro 25457
dne 25458
mp 20445 25453 25459
intro 25460
mp 20427 5378 5378
intro 25462
intro 25463
mp 20447 5378 25464
intro 25465
dne 25466
mp 20427 25461 25467
intro 25468
mp 20448 5378 5378
intro 25470
intro 25471
mp 20450 5378 25472
intro 25473
dne 25474
mp 20448 25469 25475
intro 25476
mp 20412 5378 5378
intro 25478
intro 25479
mp 20450 5378 25480
intro 25481
dne 25482
mp 20412 25477 25483
intro 25484
mp 20451 5378 5378
intro 25486
intro 25487
mp 20453 5378 25488
intro 25489
dne 25490
mp 20451 25485 25491
intro 25492
mp 20397 5378 5378
intro 25494
intro 25495
mp 20453 5378 25496
intro 25497
dne 25498
mp 20397 25493 25499
intro 25500
mp 20454 5378 5378
intro 25502
intro 25503
mp 20456 5378 25504
intro 25505
dne 25506
mp 20454 25501 25507
intro 25508
mp 5123 5378 5378
intro 25510
intro 25511
mp 20456 5378 25512
intro 25513
dne 25514
mp 5123 25509 25515
intro 25516
mp 20457 5378 5378
intro 25518
intro 25519
mp 20459 5378 25520
intro 25521
dne 25522
mp 20457 25517 25523
intro 25524
mp 5117 5378 5378
intro 25526
intro 25527
mp 20459 5378 25528
intro 25529
dne 25530
mp 5117 25525 25531
intro 25532
mp 20460 5378 5378
intro 25534
intro 25535
mp 20462 5378 25536
intro 25537
dne 25538
mp 20460 25533 25539
intro 25540
mp 9213 5378 5378
intro 25542
intro 25543
mp 20462 5378 25544
intro 25545
dne 25546
mp 9213 25541 25547
intro 25548
mp 20463 5378 5378
intro 25550
intro 25551
mp 20465 5378 25552
intro 25553
dne 25554
mp 20463 25549 25555
intro 25556
mp 9208 5378 5378
intro 25558
intro 25559
mp 20465 5378 25560
intro 25561
dne 25562
mp 9208 25557 25563
intro 25564
mp 20466 5378 5378
intro 25566
intro 25567
mp 20468 5378 25568
intro 25569
dne 25570
mp 20466 25565 25571
intro 25572
mp 9204 5378 5378
intro 25574
intro 25575
mp 20468 5378 25576
intro 25577
dne 25578
mp 9204 25573 25579
intro 25580
mp 20469 5378 5378
intro 25582
intro 25583
mp 20471 5378 25584
intro 25585
dne 25586
mp 20469 25581 25587
intro 25588
mp 20381 5378 5378
intro 25590
intro 25591
mp 20471 5378 25592
intro 25593
dne 25594
mp 20381 25589 25595
intro 25596
mp 20472 5378 5378
intro 25598
intro 25599
mp 20474 5378 25600
intro 25601
dne 25602
mp 20472 25597 25603
intro 25604
mp 20346 5378 5378
intro 25606
intro 25607
mp 20474 5378 25608
intro 25609
dne 25610
mp 20346 25605 25611
intro 25612
mp 20475 5378 5378
intro 25614
intro 25615
mp 20477 5378 25616
intro 25617
dne 25618
mp 20475 25613 25619
intro 25620
mp 20335 5378 5378
intro 25622
intro 25623
mp 20477 5378 25624
intro 25625
dne 25626
mp 20335 25621 25627
intro 25628
mp 20478 5378 5378
intro 25630
intro 25631
mp 20480 5378 25632
intro 25633
dne 25634
mp 20478 25629 25635
intro 25636
mp 20324 5378 5378
intro 25638
intro 25639
mp 20480 5378 25640
intro 25641
dne 25642
mp 20324 25637 25643
intro 25644
mp 20481 25645 5378
mp 21768 5378 25646
intro 25647
gen 25648
mp 20483 5378 25649
intro 25650
dne 25651
mp 21762 5378 25652
intro 25653
gen 25654
mp 20486 5378 25655
intro 25656
dne 25657
mp 21756 5378 25658
intro 25659
gen 25660
mp 20489 5378 25661
intro 25662
dne 25663
mp 21750 5378 25664
intro 25665
gen 25666
mp 20492 5378 25667
intro 25668
dne 25669
mp 21744 5378 25670
intro 25671
gen 25672
mp 20495 5378 25673
intro 25674
dne 25675
mp 21738 5378 25676
intro 25677
gen 25678
mp 20498 5378 25679
intro 25680
dne 25681
mp 21732 5378 25682
intro 25683
gen 25684
mp 20501 5378 25685
intro 25686
dne 25687
mp 21726 5378 25688
intro 25689
gen 25690
mp 20504 21720 25691
intro 25692
dne 25693
mp 20313 5378 25694
intro 25695
gen 25696
mp 20306 20307 25697
intro 25698
dne 25699
mp 20262 5378 25700
intro 25701
gen 25702
mp 20255 20256 25703
intro 25704
dne 25705
mp 20211 5378 25706
intro 25707
gen 25708
mp 20195 20205 25709
intro 25710
dne 25711
mp 20151 5378 25712
intro 25713
gen 25714
mp 20113 20145 25715
intro 25716
dne 25717
mp 20096 5378 25718
intro 25719
gen 25720
mp 20058 20090 25721
intro 25722
dne 25723
mp 20041 5378 25724
intro 25725
gen 25726
mp 20003 20035 25727
intro 25728
dne 25729
mp 19986 5378 25730
intro 25731
gen 25732
mp 19948 19980 25733
intro 25734
dne 25735
intro 25736
intro 25737
intro 25738
intro 25739
intro 25740
intro 25741
intro 25742
gen 25743
gen 25744
gen 25745
gen 25746
gen 25747
gen 25748
gen 25749
intro 25750
intro 25751
gen 25752
mp 18965 19931 25753
mp 17243 18887 25754
intro 25755
intro 25756
intro 25757
intro 25758
intro 25759
intro 25760
intro 25761
intro 25762
intro 25763
intro 25764
intro 25765
intro 25766
intro 25767
gen 25768
gen 25769
gen 25770
gen 25771
gen 25772
gen 25773
gen 25774
gen 25775
gen 25776
gen 25777
gen 25778
gen 25779
gen 25780
gen 25781
gen 25782
gen 25783
mp 5290 17041 25784
intro 25785
imp 4379 1023
imp 1260 4382
imp 25788 89
imp 25789 89
all 25790
imp 25791 89
imp 4388 1092
imp 1085 25793
imp 25794 89
imp 25792 25795
imp 25796 89
imp 25797 89
imp 25787 25798
imp 25799 89
imp 25800 89
imp 1245 25801
imp 25802 89
imp 25803 89
all 25804
imp 25805 89
imp 1244 25806
imp 25807 1286
imp 25808 89
imp 2060 4382
imp 25810 89
imp 25811 89
all 25812
imp 25813 89
imp 4388 2068
imp 2030 25815
imp 25816 89
imp 25814 25817
imp 25818 89
imp 25819 89
imp 4380 25820
imp 25821 89
imp 25822 89
imp 3161 25823
imp 25824 89
imp 25825 89
all 25826
imp 25827 89
imp 3250 25828
imp 25829 3524
imp 25830 89
imp 25831 206
spec 4410 17 5378
spec 25832 5 25833
= 648 249
imp 25835 89
all 25836
imp 25837 89
+ 254 142
= 17 25839
imp 25840 89
all 25841
imp 25842 89
imp 25843 89
imp 25838 25844
imp 25845 89
imp 25846 89
imp 304 25847
imp 25848 89
imp 25849 89
imp 262 25850
imp 25851 89
imp 25852 89
all 25853
imp 25854 89
imp 25855 89
all 25856
imp 25857 89
imp 1323 119
imp 25858 25859
all 25860
spec 1402 0 5378
spec 25861 1 25862
spec 25860 51 25863
mp 1323 25864 5378
mp 316 25865 5378
subst 3277 1 51 25866 5378
mp 25809 25834 25867
intro 25868
mp 1288 5378 5378
intro 25870
intro 25871
mp 4412 5378 25872
intro 25873
dne 25874
mp 1288 25869 25875
intro 25876
mp 1323 5378 5378
intro 25878
intro 25879
mp 4412 5378 25880
intro 25881
dne 25882
mp 1323 25877 25883
intro 25884
mp 4413 25885 5378
mp 1021 5378 25886
intro 25887
gen 25888
mp 4415 5378 25889
intro 25890
dne 25891
intro 25892
gen 25893
gen 25894
mp 4419 25786 25895
intro 25896
mp 1195 5378 5378
intro 25898
intro 25899
mp 4407 5378 25900
intro 25901
dne 25902
mp 1194 25903 5378
mp 206 5378 25904
intro 25905
imp 1074 4382
imp 25907 89
imp 25908 89
all 25909
imp 25910 89
imp 25911 25795
imp 25912 89
imp 25913 89
imp 4380 25914
imp 25915 89
imp 25916 89
imp 1022 25917
imp 25918 89
imp 25919 89
all 25920
imp 25921 89
imp 25922 206
spec 4404 5 5378
spec 25923 1 25924
mp 4406 5378 5378
intro 25926
intro 25927
mp 4407 5378 25928
intro 25929
dne 25930
mp 1124 25931 5378
mp 4402 25925 25932
mp 206 5378 25933
intro 25934
mp 1194 25906 25935
intro 25936
dne 25937
intro 25938
gen 25939
gen 25940
mp 4411 25897 25941
intro 25942
= 8 51
imp 25944 89
all 25945
imp 25946 89
imp 25947 89
imp 2731 89
spec 3540 1 5378
spec 3539 51 25950
spec 125 1 5378
spec 124 51 25952
spec 4370 1 5378
mp 2731 25954 5378
mp 1116 25953 25955
mp 25947 5378 25956
intro 25957
mp 25949 25951 25958
mp 4404 5378 25959
intro 25960
spec 4377 1 5378
spec 4376 51 25962
mp 25947 25963 5378
mp 4404 5378 25964
intro 25965
mp 25948 25961 25966
intro 25967
dne 25968
gen 25969
mp 4405 25943 25970
intro 25971
imp 3157 2120
imp 2318 2280
all 25974
imp 3033 1076
imp 25976 89
imp 25977 89
all 25978
imp 25979 89
imp 1086 2883
imp 2783 25981
imp 25982 89
imp 25980 25983
imp 25984 89
imp 25985 89
imp 1024 25986
imp 25987 89
imp 25988 89
imp 3019 25989
imp 25990 89
imp 25991 3019
all 25992
all 25993
spec 2213 127 5378
spec 25994 17 25995
spec 25975 5 25996
spec 25973 1 25997
mp 1103 25998 5378
mp 1020 25999 5378
mp 1021 5378 26000
intro 26001
gen 26002
mp 1105 5378 26003
intro 26004
dne 26005
intro 26006
gen 26007
intro 26008
gen 26009
gen 26010
mp 4378 25972 26011
intro 26012
spec 4368 1 5378
spec 4367 51 26014
mp 2731 26015 5378
spec 97 1 5378
mp 97 26016 26017
intro 26018
gen 26019
mp 4371 26013 26020
intro 26021
imp 365 2592
imp 136 26023
spec 229 5 5378
spec 26024 1 26025
imp 207 136
imp 1177 26027
spec 3550 5 5378
spec 26028 1 26029
mp 1845 26030 5378
mp 207 26031 5378
mp 123 26026 26032
spec 3550 1 5378
spec 3549 5 26034
mp 369 26035 5378
mp 1268 26036 5378
mp 219 26033 26037
mp 119 5378 26038
intro 26039
subst 1118 5 0 5378 17429
subst 119 0 5 26041 5378
intro 26042
= 48 17
imp 26044 89
all 26045
imp 26046 89
spec 4364 5 5378
subst 502 1 0 5378 5378
mp 26047 26048 26049
mp 1021 26043 26050
subst 4088 1 5 26051 16211
mp 119 5378 26052
intro 26053
mp 207 26040 26054
intro 26055
dne 26056
mp 119 5378 26057
intro 26058
subst 4088 1 0 5378 16211
subst 2592 0 1 26060 5378
intro 26061
spec 4364 1 5378
subst 369 5 0 5378 5378
mp 4363 26063 26064
mp 206 26062 26065
mp 119 5378 26066
intro 26067
mp 1268 26059 26068
intro 26069
dne 26070
intro 26071
intro 26072
gen 26073
gen 26074
mp 4369 26022 26075
intro 26076
spec 49 1 5378
* 0 5
= 1 26079
refl 48
law 26081
subst 26080 48 5 5378 26082
subst 2592 48 0 26078 26083
mp 1021 5378 26084
intro 26085
gen 26086
mp 4362 5378 26087
intro 26088
dne 26089
intro 26090
gen 26091
mp 4365 26077 26092
intro 26093
+ 4311 4321
= 4327 26095
= 142 1612
imp 4335 26097
+ 1612 51
= 142 26099
imp 4341 26100
imp 26101 89
imp 26098 26102
imp 26103 89
imp 4341 89
+ 2908 1
= 2908 26106
= 24774 5
imp 26108 89
all 26109
imp 26110 89
imp 26111 89
= 7 809
imp 26113 89
all 26114
imp 26115 89
imp 26112 26116
spec 645 605 5378
spec 26117 2895 26118
mp 26105 26119 5378
mp 4335 5378 26120
subst 4088 1 0 26121 16211
= 2908 1
+ 1612 0
+ 2908 0
= 1 26125
= 26125 1
+ 16263 0
add0 16263
law 26129
= 26125 17436
refl 26124
law 26132
subst 26131 1612 16263 16280 26133
subst 26127 26128 16263 26130 26134
subst 26126 26124 16263 26135 26133
subst 26123 16263 26124 26136 16280
subst 26107 0 1 26122 26137
subst 19662 1612 4343 26138 26121
mp 4344 5378 26139
intro 26140
+ 2908 51
= 26142 26106
mp 4341 5378 5378
subst 4088 1 51 26144 16211
refl 26099
law 26146
subst 26143 51 1 26145 26147
subst 19662 26099 4343 26148 26144
mp 4344 5378 26149
intro 26150
mp 26105 26141 26151
intro 26152
dne 26153
intro 26154
mp 26101 5378 5378
intro 26156
intro 26157
mp 26103 5378 26158
intro 26159
dne 26160
mp 26101 26155 26161
intro 26162
mp 26098 5378 5378
intro 26164
intro 26165
mp 26103 5378 26166
intro 26167
dne 26168
mp 26098 26163 26169
intro 26170
* 776 450
+ 26172 1
+ 3596 142
* 776 598
+ 26175 127
+ 26174 26176
= 26173 26177
= 1428 809
imp 26179 89
all 26180
imp 26181 89
= 24656 809
imp 26183 89
all 26184
imp 26185 89
= 450 2908
imp 26186 26187
= 24774 4283
imp 26189 89
all 26190
imp 26191 89
= 450 26142
imp 26192 26193
imp 26194 89
imp 26188 26195
imp 26196 89
imp 24746 26197
imp 26182 26198
imp 26116 26199
imp 26178 26200
* 809 5
+ 26202 1
+ 4095 450
* 809 605
+ 26205 142
+ 26204 26206
= 26203 26207
= 7 1418
imp 26209 89
all 26210
imp 26211 89
= 5058 1418
imp 26213 89
all 26214
imp 26215 89
= 1428 1418
imp 26217 89
all 26218
imp 26219 89
= 1614 1418
imp 26221 89
all 26222
imp 26223 89
= 5 1796
imp 26224 26225
= 24822 1612
imp 26227 89
all 26228
imp 26229 89
+ 1796 51
= 5 26231
imp 26230 26232
imp 26233 89
imp 26226 26234
imp 26235 89
imp 26220 26236
imp 26216 26237
imp 26212 26238
imp 26208 26239
all 26240
* 1418 5
+ 26242 1
+ 3587 598
* 1418 776
+ 26245 17
+ 26244 26246
= 26243 26247
= 7 1527
imp 26249 89
all 26250
imp 26251 89
= 1405 1527
imp 26253 89
all 26254
imp 26255 89
+ 605 127
s 26257
+ 26258 1
= 26259 1527
imp 26260 89
all 26261
imp 26262 89
= 5 1626
imp 26263 26264
= 24872 26257
imp 26266 89
all 26267
imp 26268 89
+ 1626 51
= 5 26270
imp 26269 26271
imp 26272 89
imp 26265 26273
imp 26274 89
imp 24854 26275
imp 26256 26276
imp 26252 26277
imp 26248 26278
all 26279
all 26280
* 1527 5
+ 26282 1
* 1527 1418
+ 26284 127
* 1527 809
+ 26286 17
+ 26285 26287
= 26283 26288
= 7 1466
imp 26290 89
all 26291
imp 26292 89
= 648 1466
imp 26294 89
all 26295
imp 26296 89
= 751 1466
imp 26298 89
all 26299
imp 26300 89
= 4278 1466
imp 26302 89
all 26303
imp 26304 89
= 5 1788
imp 26305 26306
= 17326 3329
imp 26308 89
all 26309
imp 26310 89
+ 1788 51
= 5 26312
imp 26311 26313
imp 26314 89
imp 26307 26315
imp 26316 89
imp 26301 26317
imp 26297 26318
imp 26293 26319
imp 26289 26320
all 26321
all 26322
all 26323
* 1466 5
+ 26325 1
* 1466 1527
+ 26327 127
* 1466 142
+ 26329 17
+ 26328 26330
= 26326 26331
= 7 1429
imp 26333 89
all 26334
imp 26335 89
= 648 1429
imp 26337 89
all 26338
imp 26339 89
= 751 1429
imp 26341 89
all 26342
imp 26343 89
= 4278 1429
imp 26345 89
all 26346
imp 26347 89
= 5 21946
imp 26348 26349
+ 1429 1
= 26351 3329
imp 26352 89
all 26353
imp 26354 89
+ 21946 51
= 5 26356
imp 26355 26357
imp 26358 89
imp 26350 26359
imp 26360 89
imp 26344 26361
imp 26340 26362
imp 26336 26363
imp 26332 26364
all 26365
all 26366
all 26367
all 26368
* 1429 5
+ 26370 1
* 1429 450
+ 26372 127
* 1429 142
+ 26374 17
+ 26373 26375
= 26371 26376
= 648 1458
imp 26378 89
all 26379
imp 26380 89
= 751 1458
imp 26382 89
all 26383
imp 26384 89
= 4278 1458
imp 26386 89
all 26387
imp 26388 89
imp 26389 4284
= 18834 3329
imp 26391 89
all 26392
imp 26393 89
imp 26394 4291
imp 26395 89
imp 26390 26396
imp 26397 89
imp 26385 26398
imp 26381 26399
imp 18891 26400
imp 26377 26401
all 26402
all 26403
all 26404
all 26405
all 26406
spec 4305 605 5378
spec 26407 598 26408
spec 26369 450 26409
spec 26324 127 26410
spec 26281 17 26411
spec 26241 142 26412
spec 26201 5 26413
mp 26096 26414 5378
mp 1207 26415 5378
mp 4310 26416 5378
mp 4319 26417 5378
mp 26104 26171 26418
intro 26419
+ 26172 17
= 26421 1
= 1788 1
+ 4311 776
+ 26174 809
+ 26174 1
= 26425 26426
= 1 26176
refl 4321
law 26429
subst 26428 4321 776 5378 26430
refl 26424
law 26432
subst 26427 776 4321 26431 26433
= 1788 24370
= 1 26174
refl 4311
law 26437
subst 26436 4311 809 5378 26438
refl 1626
law 26440
subst 26435 809 4311 26439 26441
subst 26423 26424 26095 26434 26442
subst 26422 1626 26095 26443 5378
mp 26096 26420 26444
intro 26445
mp 4328 5378 5378
intro 26447
intro 26448
mp 4330 5378 26449
intro 26450
dne 26451
mp 4328 26446 26452
intro 26453
mp 1207 5378 5378
intro 26455
intro 26456
mp 4330 5378 26457
intro 26458
dne 26459
mp 1207 26454 26460
intro 26461
mp 4331 26462 5378
intro 26463
mp 4322 5378 5378
intro 26465
intro 26466
mp 4324 5378 26467
intro 26468
dne 26469
mp 4322 26464 26470
intro 26471
mp 4319 5378 5378
intro 26473
intro 26474
mp 4324 5378 26475
intro 26476
dne 26477
mp 4319 26472 26478
intro 26479
mp 4325 26480 5378
intro 26481
mp 4312 5378 5378
intro 26483
intro 26484
mp 4314 5378 26485
intro 26486
dne 26487
mp 4312 26482 26488
intro 26489
mp 4310 5378 5378
intro 26491
intro 26492
mp 4314 5378 26493
intro 26494
dne 26495
mp 4310 26490 26496
intro 26497
mp 4315 26498 5378
intro 26499
intro 26500
intro 26501
intro 26502
intro 26503
gen 26504
gen 26505
gen 26506
gen 26507
gen 26508
gen 26509
gen 26510
gen 26511
gen 26512
gen 26513
mp 4359 26094 26514
intro 26515
= 4283 0
imp 5005 26517
= 317 605
imp 26519 89
all 26520
imp 26521 89
= 7 776
imp 26523 89
all 26524
imp 26525 89
* 605 1612
+ 26527 1
+ 4103 142
+ 4320 127
+ 26529 26530
= 26528 26531
imp 26532 89
imp 26526 26533
imp 26534 89
imp 26535 89
all 26536
imp 26537 89
imp 26522 26538
imp 26539 89
imp 26518 26540
imp 26541 89
* 605 17
+ 26543 1
= 26544 26531
imp 26545 89
imp 26526 26546
imp 26547 89
imp 26548 89
all 26549
imp 26550 89
imp 26522 26551
imp 26552 89
imp 15115 26553
imp 26554 89
imp 4980 1023
= 317 776
imp 26557 89
all 26558
imp 26559 89
* 776 127
+ 26561 1
+ 3596 450
+ 26175 142
+ 26563 26564
= 26562 26565
imp 26566 89
imp 26116 26567
imp 26568 89
imp 26569 89
all 26570
imp 26571 89
imp 26560 26572
imp 26573 89
imp 26556 26574
imp 26575 89
imp 4980 206
* 776 5
+ 26578 1
= 26579 26565
imp 26580 89
imp 26116 26581
imp 26582 89
imp 26583 89
all 26584
imp 26585 89
imp 26560 26586
imp 26587 89
imp 26577 26588
imp 26589 89
imp 26590 2592
imp 26576 26591
imp 6842 1021
= 317 809
imp 26594 89
all 26595
imp 26596 89
* 809 17
+ 26598 1
+ 4095 598
+ 26205 450
+ 26600 26601
= 26599 26602
imp 26603 89
imp 26212 26604
imp 26605 89
imp 26606 89
all 26607
imp 26608 89
imp 26597 26609
imp 26610 89
imp 26593 26611
imp 26612 89
imp 6842 206
= 26203 26602
imp 26615 89
imp 26212 26616
imp 26617 89
imp 26618 89
all 26619
imp 26620 89
imp 26597 26621
imp 26622 89
imp 26614 26623
imp 26624 89
imp 26625 119
imp 26613 26626
all 26627
+ 3587 605
+ 26245 598
+ 26629 26630
= 2546 26631
imp 26632 89
imp 2545 26633
imp 26634 89
imp 26635 89
all 26636
imp 26637 89
imp 579 26638
imp 26639 89
imp 1024 26640
imp 26641 89
= 4188 26631
imp 26643 89
imp 2545 26644
imp 26645 89
imp 26646 89
all 26647
imp 26648 89
imp 579 26649
imp 26650 89
imp 4187 26651
imp 26652 89
imp 26653 119
imp 26642 26654
all 26655
all 26656
spec 4234 4263 5378
spec 26657 598 26658
spec 26628 5 26659
spec 26592 4283 26660
imp 4264 89
imp 4268 26662
imp 26663 89
imp 26548 26576
imp 26583 26613
all 26666
= 2353 26602
imp 26668 89
imp 509 26669
imp 26670 89
imp 26671 26642
all 26672
all 26673
spec 2561 4263 5378
spec 26674 598 26675
spec 26667 5 26676
spec 26665 1 26677
mp 4268 5378 5378
mp 4264 26679 5378
intro 26680
mp 26664 26678 26681
mp 26555 26661 26682
* 598 4283
+ 26684 2895
= 26685 4263
imp 26686 89
imp 4282 26687
imp 26688 89
= 1612 0
imp 4980 26690
* 776 2908
+ 26692 1
= 26693 26565
imp 26694 89
imp 26116 26695
imp 26696 89
imp 26697 89
all 26698
imp 26699 89
imp 26560 26700
imp 26701 89
imp 26691 26702
imp 26703 89
imp 26535 26704
spec 26667 4283 26676
spec 26705 2895 26706
mp 4282 5378 5378
+ 26527 3329
= 26709 1
* 450 598
+ 3838 26711
+ 127 26712
+ 17 26713
= 1 26531
= 26531 1
+ 127 26711
+ 17 3838
+ 26717 26718
* 598 605
+ 142 26720
+ 127 24649
+ 26721 26722
= 26723 1
+ 17 26712
+ 127 26725
+ 142 128
+ 127 143
= 26727 26728
+ 450 8
+ 5 1620
= 26730 26731
all 26732
spec 34 127 5378
spec 26733 17 26734
spec 26729 26712 26735
+ 26711 26718
+ 127 26737
+ 26720 26722
+ 142 26739
= 26740 143
= 26739 1
+ 26711 3838
+ 17 26743
+ 26720 24649
+ 127 26745
= 26746 128
+ 26720 1
+ 1 26720
= 26748 26749
spec 15 26711 5378
spec 26750 3838 26751
refl 26744
law 26753
subst 26747 26743 26712 26752 26754
+ 26720 128
+ 127 26748
= 26756 26757
* 605 776
+ 26759 8
+ 26759 1
+ 5 26761
= 26760 26762
all 26763
spec 34 26711 5378
spec 26764 17 26765
spec 26758 3838 26766
subst 26742 26744 26725 26755 26767
refl 26738
law 26769
subst 26741 26737 26725 26768 26770
+ 26721 1
+ 142 26748
= 26772 26773
+ 561 1
= 26775 26730
all 26776
spec 23 127 5378
spec 26777 26711 26778
spec 26774 26718 26779
subst 26724 26738 26726 26771 26780
subst 26724 26726 26714 26736 26781
+ 26717 4262
+ 26721 26530
= 26784 26772
= 26530 1
+ 3838 17
+ 24649 1
+ 1 24649
= 26788 26789
spec 15 3838 5378
spec 26790 17 26791
= 26530 3878
* 1 605
= 2841 26794
spec 66 598 5378
spec 26795 142 26796
refl 4262
law 26798
subst 26793 4261 3838 26797 26799
subst 26786 26787 26718 26792 26800
refl 26783
law 26802
subst 26785 4262 26718 26801 26803
+ 1 26530
= 26531 26805
= 26529 1
+ 26711 127
spec 26750 127 26751
+ 1 142
= 26529 26810
spec 26795 450 26796
refl 4260
law 26813
subst 26811 2938 26711 26812 26814
subst 26807 26808 26717 26809 26815
refl 4263
law 26817
subst 26806 4260 26717 26816 26818
subst 26716 26783 26719 26804 26819
subst 26716 26719 26714 26782 26820
subst 26715 4263 26714 26821 26818
+ 17 127
+ 26712 26823
+ 24649 26720
+ 127 142
+ 26825 26826
= 26827 1
+ 17 26717
+ 3838 26829
+ 127 26721
+ 24649 26831
= 26832 1
+ 3838 26717
+ 17 26834
+ 24649 26721
+ 127 26836
= 26837 128
+ 24649 143
+ 142 26788
= 26839 26840
+ 24689 8
+ 24689 1
+ 5 26843
= 26842 26844
all 26845
spec 34 3838 5378
spec 26846 127 26847
spec 26841 26711 26848
refl 26835
law 26850
subst 26838 26834 26713 26849 26851
+ 24649 128
+ 127 26788
= 26853 26854
spec 26846 17 26847
spec 26855 26717 26856
subst 26833 26835 26714 26852 26857
+ 26711 26823
+ 3838 26859
+ 26720 26826
+ 24649 26861
= 26862 26788
= 26861 1
+ 17 26808
+ 26720 142
+ 127 26866
= 26867 128
refl 26865
law 26869
subst 26868 26808 26717 26809 26870
spec 26758 127 26766
subst 26864 26865 26829 26871 26872
refl 26860
law 26874
subst 26863 26859 26829 26873 26875
+ 26825 1
+ 24649 26748
= 26877 26878
+ 24690 1
= 26880 26842
all 26881
spec 23 3838 5378
spec 26882 26711 26883
spec 26879 26823 26884
subst 26828 26860 26830 26876 26885
subst 26828 26830 26714 26858 26886
+ 26712 2895
+ 26825 3329
= 26889 26877
= 143 26810
spec 15 127 5378
spec 26891 17 26892
refl 26888
law 26894
subst 26890 2895 26823 26893 26895
+ 1 3329
= 26709 26897
= 26527 1
+ 142 450
* 598 26900
* 605 16263
= 26902 1
+ 4261 2938
+ 4320 4103
= 26905 1
+ 3838 2938
+ 24649 4103
= 26908 26788
refl 26907
law 26910
subst 26909 2938 26711 26812 26911
+ 1 4103
= 26905 26913
refl 26904
law 26915
subst 26914 4261 3838 26797 26916
subst 26906 26907 26712 26912 26917
* 605 1620
+ 4320 2841
= 26919 26920
* 776 8
* 776 1
+ 26578 26923
= 26922 26924
all 26925
spec 74 598 5378
spec 26926 142 26927
spec 26921 450 26928
subst 26903 26904 26712 26918 26929
= 26527 2841
= 1412 15797
spec 15 450 5378
spec 26932 142 26933
refl 26684
law 26935
subst 26931 4283 26900 26934 26936
subst 26899 26901 26712 26930 26937
refl 26685
law 26939
subst 26898 26684 26712 26938 26940
subst 26710 26888 26824 26896 26941
subst 26710 26824 26714 26887 26942
subst 26710 26714 4263 26822 26943
mp 26686 26708 26944
intro 26945
mp 26689 26707 26946
mp 26542 26683 26947
intro 26948
mp 4285 5378 26949
= 17 26099
= 26099 0
imp 4980 26952
* 776 26142
+ 26954 1
= 26955 26565
imp 26956 89
imp 26116 26957
imp 26958 89
imp 26959 89
all 26960
imp 26961 89
imp 26560 26962
imp 26963 89
imp 26953 26964
imp 26965 89
imp 6842 1130
+ 24811 1
= 26968 26602
imp 26969 89
imp 26212 26970
imp 26971 89
imp 26972 89
all 26973
imp 26974 89
imp 26597 26975
imp 26976 89
imp 26967 26977
imp 26978 89
imp 26625 19149
imp 26979 26980
imp 4783 1021
= 317 1418
imp 26983 89
all 26984
imp 26985 89
* 1418 17
+ 26987 1
= 26988 26631
imp 26989 89
imp 26252 26990
imp 26991 89
imp 26992 89
all 26993
imp 26994 89
imp 26986 26995
imp 26996 89
imp 26982 26997
imp 26998 89
imp 4783 206
= 26243 26631
imp 27001 89
imp 26252 27002
imp 27003 89
imp 27004 89
all 27005
imp 27006 89
imp 26986 27007
imp 27008 89
imp 27000 27009
imp 27010 89
imp 27011 119
imp 26999 27012
all 27013
+ 26284 776
+ 26286 605
+ 27015 27016
= 2546 27017
imp 27018 89
imp 2545 27019
imp 27020 89
imp 27021 89
all 27022
imp 27023 89
imp 579 27024
imp 27025 89
imp 1024 27026
imp 27027 89
= 4188 27017
imp 27029 89
imp 2545 27030
imp 27031 89
imp 27032 89
all 27033
imp 27034 89
imp 579 27035
imp 27036 89
imp 4187 27037
imp 27038 89
imp 27039 119
imp 27028 27040
all 27041
all 27042
spec 4234 26531 5378
spec 27043 605 27044
spec 27014 17 27045
spec 26981 26099 27046
+ 26543 5
= 27048 26531
imp 27049 89
imp 1207 27050
imp 27051 89
imp 26569 26979
imp 26618 26999
all 27054
= 2353 26631
imp 27056 89
imp 509 27057
imp 27058 89
imp 27059 27028
all 27060
all 27061
spec 2561 26531 5378
spec 27062 605 27063
spec 27055 17 27064
spec 27053 5 27065
mp 27049 26455 5378
intro 27067
mp 27052 27066 27068
mp 26576 27047 27069
* 605 26099
+ 27071 1
= 27072 26531
imp 27073 89
imp 26526 27074
imp 27075 89
= 26142 0
imp 6842 27077
* 809 26231
+ 27079 1
= 27080 26602
imp 27081 89
imp 26212 27082
imp 27083 89
imp 27084 89
all 27085
imp 27086 89
imp 26597 27087
imp 27088 89
imp 27078 27089
imp 27090 89
imp 26959 27091
spec 27055 26099 27064
spec 27092 1 27093
+ 5 776
s 27095
+ 27096 1
+ 776 776
= 27097 27098
imp 27099 89
all 27100
imp 27101 89
s 18
+ 27103 1
+ 809 5
= 27104 27105
imp 27106 89
all 27107
imp 27108 89
imp 27109 1757
spec 4244 1 5378
spec 4243 605 27111
spec 27110 605 27112
+ 809 809
= 7 27114
imp 27115 89
all 27116
imp 27117 89
= 4283 1
= 4337 24345
spec 15 605 5378
spec 27120 1 27121
= 1 16250
refl 2797
law 27124
subst 27123 2797 3329 5378 27125
subst 27119 2797 16277 27122 27126
= 143 776
imp 27128 89
all 27129
imp 27130 89
= 1428 776
imp 27132 89
all 27133
imp 27134 89
= 5058 809
imp 27136 89
all 27137
imp 27138 89
= 1620 5
imp 27140 89
all 27141
imp 27142 89
= 1614 27105
imp 27144 89
all 27145
imp 27146 89
imp 27143 27147
imp 27139 27148
= 1405 1418
imp 27150 89
all 27151
imp 27152 89
+ 605 17
s 27154
+ 27155 1
+ 1418 5
= 27156 27157
imp 27158 89
all 27159
imp 27160 89
imp 123 27161
imp 27153 27162
all 27163
= 5124 127
imp 27165 89
all 27166
imp 27167 89
+ 776 17
s 27169
+ 27170 1
= 27171 150
imp 27172 89
all 27173
imp 27174 89
imp 123 27175
imp 27168 27176
all 27177
all 27178
spec 4256 142 5378
spec 27179 605 27180
spec 27164 127 27181
spec 27149 605 27182
mp 27135 27183 5378
= 143 647
imp 27185 89
all 27186
imp 27187 89
= 1620 649
imp 27189 89
all 27190
imp 27191 89
= 1428 5
imp 27193 89
all 27194
imp 27195 89
imp 27196 27143
imp 27192 27197
= 1412 17
imp 27199 89
all 27200
imp 27201 89
= 1412 5
imp 27203 89
all 27204
imp 27205 89
imp 123 27206
imp 27202 27207
all 27208
spec 140 127 5378
spec 27209 384 27210
spec 27198 605 27211
spec 117 127 5378
mp 27188 27212 27213
mp 4310 27214 5378
mp 27131 27184 27215
subst 27118 3329 16277 27127 27216
mp 27102 27113 27217
mp 26526 5378 27218
+ 26954 5
= 27220 1
+ 26527 2797
+ 26692 16250
= 27223 1
+ 26692 4283
= 27225 1
+ 142 26825
+ 127 27227
= 1 26565
= 26565 1
+ 450 26759
+ 142 24689
+ 27231 27232
= 27233 1
+ 127 26825
+ 142 27235
+ 450 143
+ 142 1620
= 27237 27238
+ 598 8
+ 5 1412
= 27240 27241
all 27242
spec 34 142 5378
spec 27243 127 27244
spec 27239 26825 27245
+ 26759 27232
+ 450 27247
= 27248 1620
= 27247 1
+ 26759 24689
+ 142 27251
= 27252 143
+ 1 26759
= 26761 27254
spec 15 26720 5378
spec 27255 24649 27256
refl 26746
law 27258
subst 27253 26745 26825 27257 27259
+ 26759 143
+ 142 26761
= 27261 27262
* 776 809
+ 27264 8
+ 27264 1
+ 5 27266
= 27265 27267
all 27268
spec 34 26720 5378
spec 27269 127 27270
spec 27263 24649 27271
subst 27250 26746 27235 27260 27272
refl 26740
law 27274
subst 27249 26739 27235 27273 27275
+ 27231 1
+ 450 26761
= 27277 27278
+ 598 5
+ 27280 1
= 27281 27240
all 27282
spec 23 142 5378
spec 27283 26720 27284
spec 27279 26722 27285
subst 27234 26740 27236 27276 27286
subst 27234 27236 27228 27246 27287
+ 27231 26564
= 27289 27277
= 26564 1
+ 24649 127
+ 1 24689
= 26843 27293
spec 15 24649 5378
spec 27294 127 27295
= 26564 26810
* 1 776
= 26923 27298
spec 66 605 5378
spec 27299 450 27300
refl 26530
law 27302
subst 27297 4320 24649 27301 27303
subst 27291 27292 26722 27296 27304
refl 26784
law 27306
subst 27290 26530 26722 27305 27307
+ 1 26564
= 26565 27309
= 26563 1
spec 27255 142 27256
= 26563 6148
spec 27299 598 27300
refl 26529
law 27315
subst 27313 4103 26720 27314 27316
subst 27311 26866 26721 27312 27317
refl 26531
law 27319
subst 27310 26529 26721 27318 27320
subst 27230 26784 26723 27308 27321
subst 27230 26723 27228 27288 27322
subst 27229 26531 27228 27323 27320
+ 24689 26759
+ 27325 26900
= 27326 1
+ 142 27231
+ 24689 27328
= 27329 1
+ 24689 27231
+ 142 27331
= 27332 143
+ 24689 1620
+ 450 26843
= 27334 27335
+ 24727 8
+ 24727 1
+ 5 27338
= 27337 27339
all 27340
spec 34 24649 5378
spec 27341 142 27342
spec 27336 26720 27343
refl 26837
law 27345
subst 27333 26836 27227 27344 27346
+ 24689 143
+ 142 26843
= 27348 27349
spec 27341 127 27342
spec 27350 26721 27351
subst 27330 26837 27228 27347 27352
+ 26759 26900
+ 24689 27354
= 27355 26843
= 27354 1
+ 26759 450
+ 142 27358
= 27359 143
refl 26867
law 27361
subst 27360 26866 26721 27312 27362
spec 27263 142 27271
subst 27357 26867 26831 27363 27364
refl 26862
law 27366
subst 27356 26861 26831 27365 27367
+ 27325 1
+ 24689 26761
= 27369 27370
+ 24728 1
= 27372 27337
all 27373
spec 23 24649 5378
spec 27374 26720 27375
spec 27371 26826 27376
subst 27327 26862 26832 27368 27377
subst 27327 26832 27228 27353 27378
+ 27325 4283
= 27380 27369
= 1620 6148
spec 15 142 5378
spec 27382 127 27383
refl 26889
law 27385
subst 27381 3329 26826 27384 27386
+ 1 4283
= 27225 27388
= 26692 1
* 776 16265
= 27391 1
+ 26175 3596
= 27393 1
+ 24689 3596
= 27395 26843
refl 26908
law 27397
subst 27396 4103 26720 27314 27398
+ 1 3596
= 27393 27400
refl 26905
law 27402
subst 27401 4320 24649 27301 27403
subst 27394 26908 26825 27399 27404
* 776 1412
+ 26175 26923
= 27406 27407
* 809 8
* 809 1
+ 26202 27410
= 27409 27411
all 27412
spec 74 605 5378
spec 27413 450 27414
spec 27408 598 27415
subst 27392 26905 26825 27405 27416
= 26692 26923
refl 26527
law 27419
subst 27418 1612 16263 16280 27420
subst 27390 26902 26825 27417 27421
refl 26709
law 27423
subst 27389 26527 26825 27422 27424
subst 27226 26889 26827 27387 27425
subst 27226 26827 27228 27379 27426
subst 27226 27228 26531 27324 27427
= 27223 26693
refl 27222
law 27430
subst 27429 2797 3329 5378 27431
subst 27224 26709 26531 27428 27432
+ 26720 605
+ 24649 27434
+ 1 27435
= 1 27223
+ 26825 16277
+ 27325 27095
= 27439 1
+ 1 27434
+ 24649 27441
spec 27341 1 27342
spec 26845 27434 27443
+ 26720 16277
+ 24649 27445
+ 26759 27095
+ 24689 27447
= 27448 26843
spec 27269 1 27270
spec 26763 605 27450
refl 27446
law 27452
subst 27449 27445 27441 27451 27453
spec 27371 16277 27376
subst 27440 27446 27442 27454 27455
subst 27440 27442 27436 27444 27456
+ 26825 2797
+ 27325 16250
= 27459 27369
refl 27458
law 27461
subst 27460 2797 16277 27122 27462
+ 1 16250
= 27223 27464
subst 27465 26527 26825 27422 27431
subst 27224 27458 27438 27463 27466
subst 27224 27438 27436 27457 27467
subst 27437 27222 27436 27468 27431
+ 27435 1
+ 26759 776
+ 24689 27471
+ 27472 5
= 27473 1
+ 27434 1
+ 24649 27475
+ 27471 5
+ 24689 27477
= 27478 26843
= 27477 1
+ 26720 2797
+ 26759 16250
= 27482 26761
refl 27481
law 27484
subst 27483 2797 16277 27122 27485
+ 27471 1
+ 26759 4337
= 27487 27488
+ 27264 5
+ 27490 1
= 27491 27265
all 27492
spec 23 26720 5378
spec 27493 605 27494
spec 27489 1 27495
subst 27480 27481 27445 27486 27496
subst 27480 27445 27441 27451 27497
refl 27476
law 27499
subst 27479 27475 27441 27498 27500
+ 27472 1
+ 24689 27487
= 27502 27503
spec 27374 27434 27375
spec 27504 1 27505
subst 27474 27476 27442 27501 27506
subst 27474 27442 27436 27444 27507
= 27220 13
= 26954 1
+ 51 16263
* 605 27511
+ 51 16265
* 776 27513
= 27514 1
+ 605 26825
+ 776 27325
= 27517 1
+ 605 26720
+ 24649 27519
+ 776 26759
+ 24689 27521
= 27522 26843
spec 27120 26720 27121
refl 27520
law 27525
subst 27523 27519 27434 27524 27526
+ 776 26843
+ 24689 4337
= 27528 27529
+ 809 8
+ 5 24774
= 27531 27532
all 27533
spec 34 605 5378
spec 27534 24649 27535
spec 27530 26720 27536
subst 27518 27520 27435 27527 27537
* 605 51
+ 27539 26902
* 776 51
+ 27541 27391
= 27542 1
+ 605 26902
+ 776 27391
= 27545 4337
refl 27544
law 27547
subst 27546 26902 26825 27417 27548
+ 1 27391
= 27542 27550
spec 53 605 5378
refl 27540
law 27553
subst 27551 27539 605 27552 27554
subst 27543 27544 27516 27549 27555
* 776 317
+ 27541 26923
= 27557 27558
spec 27413 51 27414
spec 27559 16263 27560
subst 27515 27540 27516 27556 27561
subst 27515 27516 27435 27538 27562
= 26954 26923
= 26142 1
+ 16263 51
+ 16265 51
= 27567 1
+ 51 598
+ 450 27569
+ 598 317
+ 51 1412
= 27571 27572
+ 5 2797
= 16270 27574
all 27575
spec 34 450 5378
spec 27576 51 27577
spec 27573 598 27578
+ 598 51
+ 450 27580
+ 605 51
+ 598 27582
= 27583 1412
spec 16278 51 16279
refl 27581
law 27586
subst 27584 27580 27569 27585 27587
spec 16267 51 16274
subst 27568 27581 27570 27588 27589
subst 27568 27570 27511 27579 27590
= 26142 3950
subst 27592 1612 16263 16280 26147
subst 27565 27566 27511 27591 27593
refl 27071
law 27595
subst 27564 26099 27511 27594 27596
subst 27510 27512 27435 27563 27597
refl 27072
law 27599
subst 27509 27071 27435 27598 27600
subst 27221 27470 27436 27508 27601
subst 27221 27436 27222 27469 27602
subst 27221 27222 26531 27433 27603
mp 27073 27219 27604
intro 27605
mp 27076 27094 27606
mp 26966 27070 27607
mp 26951 5378 27608
intro 27609
gen 27610
mp 4288 5378 27611
intro 27612
dne 27613
intro 27614
mp 4292 26950 27615
intro 27616
intro 27617
intro 27618
intro 27619
intro 27620
gen 27621
gen 27622
gen 27623
gen 27624
gen 27625
gen 27626
gen 27627
mp 4306 26516 27628
intro 27629
+ 647 17
+ 27631 1
= 27632 150
imp 27633 89
all 27634
imp 27635 89
= 4247 27631
imp 27637 89
all 27638
imp 27639 89
s 1525
+ 27641 1
+ 649 127
= 27642 27643
imp 27644 89
all 27645
imp 27646 89
+ 27643 1
= 27648 5
imp 27649 89
all 27650
imp 27651 89
= 27642 5
imp 27653 89
all 27654
imp 27655 89
imp 27652 27656
imp 27647 27657
+ 1950 1
= 27659 17
imp 27660 89
all 27661
imp 27662 89
= 27659 5
imp 27664 89
all 27665
imp 27666 89
imp 123 27667
imp 27663 27668
all 27669
+ 384 5
spec 140 4236 5378
spec 27670 27671 27672
spec 27658 25 27673
= 4236 27671
= 4246 1
imp 27676 27656
spec 125 4236 5378
spec 27677 27671 27678
= 1 27631
s 143
= 648 27681
spec 11 127 5378
spec 27682 5 27683
refl 27671
law 27685
subst 27680 27671 4236 27684 27686
mp 27675 27679 27687
mp 27640 27674 27688
= 1428 142
imp 27690 89
all 27691
imp 27692 89
+ 142 5
= 27648 27694
imp 27695 89
all 27696
imp 27697 89
imp 136 27698
imp 27693 27699
= 5058 450
imp 27701 89
all 27702
imp 27703 89
+ 859 17
+ 27705 1
= 27706 561
imp 27707 89
all 27708
imp 27709 89
imp 123 27710
imp 27704 27711
all 27712
= 1405 127
imp 27714 89
all 27715
imp 27716 89
+ 1404 17
+ 27718 1
= 27719 150
imp 27720 89
all 27721
imp 27722 89
imp 123 27723
imp 27717 27724
all 27725
all 27726
spec 159 384 5378
spec 27727 17 27728
spec 27713 5 27729
spec 27700 1 27730
mp 939 27731 5378
mp 123 27732 5378
mp 27636 27689 27733
intro 27734
intro 27735
gen 27736
gen 27737
gen 27738
gen 27739
mp 4257 27630 27740
intro 27741
+ 27671 1
= 27743 18
imp 27744 89
all 27745
imp 27746 89
+ 647 5
+ 27748 1
= 27749 150
imp 27750 89
all 27751
imp 27752 89
imp 27753 939
+ 649 5
+ 27755 1
= 27756 18
imp 27757 89
all 27758
imp 27759 89
= 1428 17
imp 27761 89
all 27762
imp 27763 89
imp 27760 27764
all 27765
spec 181 183 5378
spec 27766 5 27767
spec 27754 1 27768
= 27743 4236
imp 27770 89
all 27771
imp 27772 89
= 27632 4246
imp 27774 89
all 27775
imp 27776 89
= 4247 5
imp 27778 89
all 27779
imp 27780 89
= 27632 5
imp 27782 89
all 27783
imp 27784 89
imp 27781 27785
imp 27777 27786
= 27648 17
imp 27788 89
all 27789
imp 27790 89
imp 123 27652
imp 27791 27792
all 27793
s 25
spec 140 184 5378
spec 27794 27795 27796
spec 27787 8 27797
= 184 27795
= 27671 1
imp 27800 27785
spec 125 184 5378
spec 27801 27795 27802
s 128
= 751 27804
spec 11 17 5378
spec 27805 1 27806
mp 27799 27803 27807
mp 27773 27798 27808
mp 4241 27809 5378
mp 27747 27769 27810
intro 27811
gen 27812
gen 27813
gen 27814
mp 4245 27742 27815
intro 27816
mp 2554 5378 5378
intro 27818
intro 27819
mp 2556 5378 27820
intro 27821
dne 27822
imp 15747 89
= 2 127
imp 27825 89
all 27826
imp 27827 89
imp 15438 330
imp 112 27829
spec 225 0 5378
spec 27830 17 27831
spec 112 17 5378
mp 27828 27832 27833
refl 0
law 27835
subst 206 0 17 5378 27836
mp 1023 5378 27837
intro 27838
mp 27824 27834 27839
mp 579 27823 27840
= 162 450
imp 27842 89
imp 2586 27843
imp 27844 89
imp 27845 89
all 27846
imp 27847 89
imp 445 27848
imp 27849 89
imp 1131 27850
mp 27849 5378 5378
intro 27852
intro 27853
mp 27851 5378 27854
intro 27855
dne 27856
imp 16195 89
= 2 142
imp 27859 89
all 27860
imp 27861 89
spec 27830 127 27831
spec 112 127 5378
mp 27862 27863 27864
subst 206 0 127 5378 27836
mp 1130 5378 27866
intro 27867
mp 27858 27865 27868
mp 445 27857 27869
= 127 17
imp 27871 202
+ 2577 5
= 27873 450
imp 27874 89
imp 597 27875
imp 27876 89
= 751 598
imp 27878 89
all 27879
imp 27880 89
+ 2898 17
= 27882 598
imp 27883 89
imp 27881 27884
imp 27885 89
= 7 598
imp 27887 89
all 27888
imp 27889 89
+ 1946 1
= 27891 598
imp 27892 89
imp 27890 27893
imp 27894 89
= 142 127
imp 27896 2593
imp 27897 89
imp 27895 27898
imp 27886 27899
= 4260 605
imp 27901 89
imp 4272 27902
imp 27903 89
= 4259 605
imp 27905 89
imp 4268 27906
imp 27907 89
= 450 5
imp 19149 89
imp 27909 27910
imp 27911 89
imp 27908 27912
imp 27904 27913
all 27914
+ 4103 17
= 27916 776
imp 27917 89
imp 4319 27918
imp 27919 89
* 605 5
+ 27921 1
= 27922 776
imp 27923 89
imp 26526 27924
imp 27925 89
= 598 5
imp 27927 2593
imp 27928 89
imp 27926 27929
imp 27920 27930
all 27931
all 27932
+ 26561 17
= 27934 809
imp 27935 89
imp 24756 27936
imp 27937 89
= 26579 809
imp 27939 89
imp 26116 27940
imp 27941 89
imp 27942 2595
imp 27938 27943
all 27944
all 27945
all 27946
= 2578 1418
imp 27948 89
imp 2576 27949
imp 27950 89
= 2587 1418
imp 27952 89
imp 2586 27953
imp 27954 89
imp 27955 2595
imp 27951 27956
all 27957
all 27958
all 27959
all 27960
spec 2602 450 5378
spec 27961 142 27962
spec 27947 127 27963
spec 27933 5 27964
spec 27915 17 27965
spec 27900 1 27966
mp 27877 27967 5378
mp 27845 27968 5378
mp 27871 5378 5378
intro 27970
intro 27971
mp 27872 27969 27972
intro 27973
dne 27974
intro 27975
mp 27842 5378 5378
intro 27977
intro 27978
mp 27844 5378 27979
intro 27980
dne 27981
mp 27842 27976 27982
intro 27983
mp 2586 5378 5378
intro 27985
intro 27986
mp 27844 5378 27987
intro 27988
dne 27989
mp 2586 27984 27990
intro 27991
mp 27845 27992 5378
mp 27871 5378 27993
intro 27994
gen 27995
mp 27847 27870 27996
intro 27997
dne 27998
intro 27999
mp 2547 5378 5378
intro 28001
intro 28002
mp 2549 5378 28003
intro 28004
dne 28005
mp 2547 28000 28006
intro 28007
mp 2545 5378 5378
intro 28009
intro 28010
mp 2549 5378 28011
intro 28012
dne 28013
mp 2545 28008 28014
intro 28015
mp 2550 28016 5378
mp 37 5378 28017
intro 28018
gen 28019
mp 2552 27841 28020
intro 28021
dne 28022
mp 119 5378 28023
intro 28024
mp 4187 5378 5378
intro 28026
intro 28027
mp 4228 5378 28028
intro 28029
dne 28030
mp 1023 28031 5378
subst 4088 1 0 28032 16211
mp 1024 5378 5378
intro 28034
intro 28035
mp 2556 5378 28036
intro 28037
dne 28038
mp 1023 28039 5378
subst 2592 0 1 28033 28040
mp 119 5378 28041
intro 28042
mp 1086 28025 28043
intro 28044
dne 28045
intro 28046
intro 28047
gen 28048
gen 28049
gen 28050
gen 28051
mp 4235 27817 28052
intro 28053
imp 2795 3244
= 317 598
imp 28056 89
all 28057
imp 28058 89
+ 2263 5
= 28060 450
imp 28061 89
all 28062
imp 28063 89
imp 28064 89
imp 27890 28065
imp 28066 89
imp 28059 28067
imp 28068 89
imp 28055 28069
imp 28070 89
imp 28071 89
all 28072
imp 1021 3381
= 2386 598
imp 28075 89
all 28076
imp 28077 89
imp 28078 89
imp 465 28079
imp 28080 89
imp 326 28081
imp 28082 89
imp 28074 28083
imp 28084 89
imp 28085 89
all 28086
imp 28087 89
spec 2401 127 5378
spec 28088 142 28089
+ 5 127
= 17 28091
* 1466 1418
= 184 28093
imp 28094 89
all 28095
imp 28096 89
imp 28097 301
all 28098
all 28099
s 26245
* 28101 5
s 28102
= 751 28103
imp 28104 89
all 28105
imp 28106 89
* 1 28103
+ 28108 127
= 17 28109
imp 28110 89
all 28111
imp 28112 89
imp 28113 89
imp 28107 28114
imp 28115 89
imp 28116 89
imp 28100 28117
imp 28118 89
imp 28119 89
imp 262 28120
imp 28121 89
imp 28122 89
all 28123
imp 28124 89
imp 28125 89
all 28126
imp 28127 89
= 247 776
imp 28129 89
all 28130
imp 28131 89
= 59 809
imp 28133 89
all 28134
imp 28135 89
= 1 776
imp 1117 28137
imp 28136 28138
all 28139
imp 28140 89
imp 28132 28141
imp 28142 89
= 24774 51
imp 28144 89
all 28145
imp 28146 89
imp 28147 1023
* 5 1458
s 28149
+ 28150 1
= 28151 287
imp 28152 89
all 28153
imp 28154 89
+ 292 28149
= 142 28156
imp 28157 89
all 28158
imp 28159 89
imp 28160 89
imp 28155 28161
imp 28162 89
imp 281 28163
imp 1207 28164
all 28165
all 28166
imp 28167 1226
imp 28168 89
imp 28169 89
imp 262 28170
imp 28171 89
imp 28172 89
all 28173
imp 28174 89
imp 28175 89
all 28176
imp 28177 89
imp 28178 1262
imp 28179 89
imp 28180 89
all 28181
imp 28182 89
= 247 809
imp 28184 89
all 28185
imp 28186 89
= 27410 5
imp 28188 89
all 28189
imp 28190 89
imp 28191 89
imp 1268 28192
imp 28187 28193
imp 28194 89
imp 28183 28195
imp 28196 89
imp 28197 89
imp 1246 28198
imp 28199 89
imp 28200 89
imp 28148 28201
imp 28202 89
imp 28203 89
all 28204
imp 28205 89
imp 28143 28206
imp 28143 89
imp 28208 1021
imp 28209 89
imp 28207 28210
imp 28211 89
imp 28212 89
imp 28128 28213
imp 28214 89
imp 28215 89
all 28216
imp 28217 89
imp 28218 89
all 28219
* 1429 1527
= 184 28221
imp 28222 89
all 28223
imp 28224 89
imp 28225 301
all 28226
all 28227
s 26286
* 28229 5
s 28230
= 751 28231
imp 28232 89
all 28233
imp 28234 89
* 1 28231
+ 28236 127
= 17 28237
imp 28238 89
all 28239
imp 28240 89
imp 28241 89
imp 28235 28242
imp 28243 89
imp 28244 89
imp 28228 28245
imp 28246 89
imp 28247 89
imp 262 28248
imp 28249 89
imp 28250 89
all 28251
imp 28252 89
imp 28253 89
all 28254
imp 28255 89
imp 28256 1289
imp 28257 89
imp 28258 89
all 28259
imp 28260 89
imp 28261 89
all 28262
imp 28263 89
spec 1298 1946 5378
spec 28264 450 28265
+ 17 142
= 127 28267
imp 28147 1410
imp 1566 28164
all 28270
all 28271
imp 28272 3369
imp 28273 89
imp 28274 89
imp 262 28275
imp 28276 89
imp 28277 89
all 28278
imp 28279 89
imp 28280 89
all 28281
imp 28282 89
imp 28283 1262
imp 28284 89
imp 28285 89
all 28286
imp 28287 89
imp 28288 28195
imp 28289 89
imp 28290 89
imp 3389 28291
imp 28292 89
imp 28293 89
imp 28269 28294
imp 28295 89
imp 28296 89
all 28297
imp 28298 89
imp 28143 28299
imp 28208 1130
imp 28301 89
imp 28300 28302
imp 28303 89
imp 28304 89
imp 3380 28305
imp 28306 89
imp 28307 89
all 28308
imp 28309 89
= 59 1418
imp 28311 89
all 28312
imp 28313 89
= 1 809
imp 1117 28315
imp 28314 28316
all 28317
imp 28318 89
imp 28187 28319
imp 28320 89
= 24822 51
imp 28322 89
all 28323
imp 28324 89
imp 28325 1130
* 5 1420
s 28327
+ 28328 1
= 28329 287
imp 28330 89
all 28331
imp 28332 89
+ 292 28327
= 142 28334
imp 28335 89
all 28336
imp 28337 89
imp 28338 89
imp 28333 28339
imp 28340 89
imp 281 28341
imp 1757 28342
all 28343
all 28344
imp 28345 2084
imp 28346 89
imp 28347 89
imp 262 28348
imp 28349 89
imp 28350 89
all 28351
imp 28352 89
imp 28353 89
all 28354
imp 28355 89
imp 28356 1262
imp 28357 89
imp 28358 89
all 28359
imp 28360 89
= 247 1418
imp 28362 89
all 28363
imp 28364 89
* 1418 1
= 28366 5
imp 28367 89
all 28368
imp 28369 89
imp 28370 89
imp 1268 28371
imp 28365 28372
imp 28373 89
imp 28361 28374
imp 28375 89
imp 28376 89
imp 3252 28377
imp 28378 89
imp 28379 89
imp 28326 28380
imp 28381 89
imp 28382 89
all 28383
imp 28384 89
imp 28321 28385
imp 28321 89
imp 28387 1023
imp 28388 89
imp 28386 28389
imp 28390 89
imp 28391 89
imp 28256 28392
imp 28393 89
imp 28394 89
all 28395
imp 28396 89
imp 28325 1023
imp 1207 28342
all 28399
all 28400
imp 28401 1226
imp 28402 89
imp 28403 89
imp 262 28404
imp 28405 89
imp 28406 89
all 28407
imp 28408 89
imp 28409 89
all 28410
imp 28411 89
imp 28412 1262
imp 28413 89
imp 28414 89
all 28415
imp 28416 89
imp 28417 28374
imp 28418 89
imp 28419 89
imp 1246 28420
imp 28421 89
imp 28422 89
imp 28398 28423
imp 28424 89
imp 28425 89
all 28426
imp 28427 89
imp 28321 28428
imp 28387 1021
imp 28430 89
imp 28429 28431
imp 28432 89
imp 28433 89
imp 17172 28434
imp 28435 89
imp 28436 89
all 28437
imp 28438 89
= 5 6148
imp 28439 28440
imp 28397 28441
* 1458 1466
= 184 28443
imp 28444 89
all 28445
imp 28446 89
imp 28447 301
all 28448
all 28449
s 28093
* 28451 5
s 28452
= 751 28453
imp 28454 89
all 28455
imp 28456 89
* 1 28453
+ 28458 127
= 17 28459
imp 28460 89
all 28461
imp 28462 89
imp 28463 89
imp 28457 28464
imp 28465 89
imp 28466 89
imp 28450 28467
imp 28468 89
imp 28469 89
imp 262 28470
imp 28471 89
imp 28472 89
all 28473
imp 28474 89
imp 28475 89
all 28476
imp 28477 89
= 59 1527
imp 28479 89
all 28480
imp 28481 89
= 1 1418
imp 1117 28483
imp 28482 28484
all 28485
imp 28486 89
imp 28365 28487
imp 28488 89
= 24872 51
imp 28490 89
all 28491
imp 28492 89
imp 28493 1130
* 5 4420
s 28495
+ 28496 1
= 28497 287
imp 28498 89
all 28499
imp 28500 89
+ 292 28495
= 142 28502
imp 28503 89
all 28504
imp 28505 89
imp 28506 89
imp 28501 28507
imp 28508 89
imp 281 28509
imp 1757 28510
all 28511
all 28512
imp 28513 2084
imp 28514 89
imp 28515 89
imp 262 28516
imp 28517 89
imp 28518 89
all 28519
imp 28520 89
imp 28521 89
all 28522
imp 28523 89
imp 28524 1262
imp 28525 89
imp 28526 89
all 28527
imp 28528 89
= 247 1527
imp 28530 89
all 28531
imp 28532 89
* 1527 1
= 28534 5
imp 28535 89
all 28536
imp 28537 89
imp 28538 89
imp 1268 28539
imp 28533 28540
imp 28541 89
imp 28529 28542
imp 28543 89
imp 28544 89
imp 3252 28545
imp 28546 89
imp 28547 89
imp 28494 28548
imp 28549 89
imp 28550 89
all 28551
imp 28552 89
imp 28489 28553
imp 28489 89
imp 28555 1023
imp 28556 89
imp 28554 28557
imp 28558 89
imp 28559 89
imp 28478 28560
imp 28561 89
imp 28562 89
all 28563
imp 28564 89
imp 28493 1023
imp 1207 28510
all 28567
all 28568
imp 28569 1226
imp 28570 89
imp 28571 89
imp 262 28572
imp 28573 89
imp 28574 89
all 28575
imp 28576 89
imp 28577 89
all 28578
imp 28579 89
imp 28580 1262
imp 28581 89
imp 28582 89
all 28583
imp 28584 89
imp 28585 28542
imp 28586 89
imp 28587 89
imp 1246 28588
imp 28589 89
imp 28590 89
imp 28566 28591
imp 28592 89
imp 28593 89
all 28594
imp 28595 89
imp 28489 28596
imp 28555 1021
imp 28598 89
imp 28597 28599
imp 28600 89
imp 28601 89
imp 17119 28602
imp 28603 89
imp 28604 89
all 28605
imp 28606 89
= 5 15797
imp 28607 28608
imp 28565 28609
all 28610
* 1420 776
= 184 28612
imp 28613 89
all 28614
imp 28615 89
imp 28616 301
all 28617
all 28618
* 1429 598
s 28620
* 28621 5
s 28622
= 751 28623
imp 28624 89
all 28625
imp 28626 89
* 1 28623
+ 28628 127
= 17 28629
imp 28630 89
all 28631
imp 28632 89
imp 28633 89
imp 28627 28634
imp 28635 89
imp 28636 89
imp 28619 28637
imp 28638 89
imp 28639 89
imp 262 28640
imp 28641 89
imp 28642 89
all 28643
imp 28644 89
imp 28645 89
all 28646
imp 28647 89
= 59 1466
imp 28649 89
all 28650
imp 28651 89
= 1 1527
imp 1117 28653
imp 28652 28654
all 28655
imp 28656 89
imp 28533 28657
imp 28658 89
= 17326 51
imp 28660 89
all 28661
imp 28662 89
imp 28663 1130
* 5 4425
s 28665
+ 28666 1
= 28667 287
imp 28668 89
all 28669
imp 28670 89
+ 292 28665
= 142 28672
imp 28673 89
all 28674
imp 28675 89
imp 28676 89
imp 28671 28677
imp 28678 89
imp 281 28679
imp 1757 28680
all 28681
all 28682
imp 28683 2084
imp 28684 89
imp 28685 89
imp 262 28686
imp 28687 89
imp 28688 89
all 28689
imp 28690 89
imp 28691 89
all 28692
imp 28693 89
imp 28694 1262
imp 28695 89
imp 28696 89
all 28697
imp 28698 89
= 247 1466
imp 28700 89
all 28701
imp 28702 89
* 1466 1
= 28704 5
imp 28705 89
all 28706
imp 28707 89
imp 28708 89
imp 1268 28709
imp 28703 28710
imp 28711 89
imp 28699 28712
imp 28713 89
imp 28714 89
imp 3252 28715
imp 28716 89
imp 28717 89
imp 28664 28718
imp 28719 89
imp 28720 89
all 28721
imp 28722 89
imp 28659 28723
imp 28659 89
imp 28725 1023
imp 28726 89
imp 28724 28727
imp 28728 89
imp 28729 89
imp 28648 28730
imp 28731 89
imp 28732 89
all 28733
imp 28734 89
imp 28663 1023
imp 1207 28680
all 28737
all 28738
imp 28739 1226
imp 28740 89
imp 28741 89
imp 262 28742
imp 28743 89
imp 28744 89
all 28745
imp 28746 89
imp 28747 89
all 28748
imp 28749 89
imp 28750 1262
imp 28751 89
imp 28752 89
all 28753
imp 28754 89
imp 28755 28712
imp 28756 89
imp 28757 89
imp 1246 28758
imp 28759 89
imp 28760 89
imp 28736 28761
imp 28762 89
imp 28763 89
all 28764
imp 28765 89
imp 28659 28766
imp 28725 1021
imp 28768 89
imp 28767 28769
imp 28770 89
imp 28771 89
imp 1237 28772
imp 28773 89
imp 28774 89
all 28775
imp 28776 89
imp 28777 4179
imp 28735 28778
all 28779
all 28780
spec 4185 598 5378
mp 2794 28782 5378
spec 28781 142 28783
spec 28611 1 28784
spec 28442 17 28785
mp 28218 28786 5378
mp 28310 28787 5378
+ 28093 605
= 184 28789
imp 28790 89
all 28791
imp 28792 89
imp 28793 301
all 28794
all 28795
+ 26245 450
s 28797
* 28798 5
s 28799
= 751 28800
imp 28801 89
all 28802
imp 28803 89
* 1 28800
+ 28805 127
= 17 28806
imp 28807 89
all 28808
imp 28809 89
imp 28810 89
imp 28804 28811
imp 28812 89
imp 28813 89
imp 28796 28814
imp 28815 89
imp 28816 89
imp 262 28817
imp 28818 89
imp 28819 89
all 28820
imp 28821 89
imp 28822 89
all 28823
imp 28824 89
imp 28147 2795
imp 1531 28164
all 28827
all 28828
imp 28829 6085
imp 28830 89
imp 28831 89
imp 262 28832
imp 28833 89
imp 28834 89
all 28835
imp 28836 89
imp 28837 89
all 28838
imp 28839 89
imp 28840 1262
imp 28841 89
imp 28842 89
all 28843
imp 28844 89
imp 28845 28195
imp 28846 89
imp 28847 89
imp 17567 28848
imp 28849 89
imp 28850 89
imp 28826 28851
imp 28852 89
imp 28853 89
all 28854
imp 28855 89
imp 28143 28856
imp 28208 1410
imp 28858 89
imp 28857 28859
imp 28860 89
imp 28861 89
imp 28825 28862
imp 28863 89
imp 28864 89
all 28865
imp 28866 89
+ 28221 776
= 184 28868
imp 28869 89
all 28870
imp 28871 89
imp 28872 301
all 28873
all 28874
+ 26286 598
s 28876
* 28877 5
s 28878
= 751 28879
imp 28880 89
all 28881
imp 28882 89
* 1 28879
+ 28884 127
= 17 28885
imp 28886 89
all 28887
imp 28888 89
imp 28889 89
imp 28883 28890
imp 28891 89
imp 28892 89
imp 28875 28893
imp 28894 89
imp 28895 89
imp 262 28896
imp 28897 89
imp 28898 89
all 28899
imp 28900 89
imp 28901 89
all 28902
imp 28903 89
imp 28325 5005
imp 6628 28342
all 28906
all 28907
imp 28908 6663
imp 28909 89
imp 28910 89
imp 262 28911
imp 28912 89
imp 28913 89
all 28914
imp 28915 89
imp 28916 89
all 28917
imp 28918 89
imp 28919 1262
imp 28920 89
imp 28921 89
all 28922
imp 28923 89
imp 28924 28374
imp 28925 89
imp 28926 89
imp 6624 28927
imp 28928 89
imp 28929 89
imp 28905 28930
imp 28931 89
imp 28932 89
all 28933
imp 28934 89
imp 28321 28935
imp 28387 2795
imp 28937 89
imp 28936 28938
imp 28939 89
imp 28940 89
imp 28904 28941
imp 28942 89
imp 28943 89
all 28944
imp 28945 89
imp 28256 28434
imp 28947 89
imp 28948 89
all 28949
imp 28950 89
imp 28951 19782
imp 28946 28952
+ 28443 809
= 184 28954
imp 28955 89
all 28956
imp 28957 89
imp 28958 301
all 28959
all 28960
s 28789
* 28962 5
s 28963
= 751 28964
imp 28965 89
all 28966
imp 28967 89
* 1 28964
+ 28969 127
= 17 28970
imp 28971 89
all 28972
imp 28973 89
imp 28974 89
imp 28968 28975
imp 28976 89
imp 28977 89
imp 28961 28978
imp 28979 89
imp 28980 89
imp 262 28981
imp 28982 89
imp 28983 89
all 28984
imp 28985 89
imp 28986 89
all 28987
imp 28988 89
imp 28989 28560
imp 28990 89
imp 28991 89
all 28992
imp 28993 89
imp 28478 28602
imp 28995 89
imp 28996 89
all 28997
imp 28998 89
imp 28999 119
imp 28994 29000
all 29001
* 1420 1429
+ 29003 776
= 184 29004
imp 29005 89
all 29006
imp 29007 89
imp 29008 301
all 29009
all 29010
+ 28221 598
s 29012
* 29013 5
s 29014
= 751 29015
imp 29016 89
all 29017
imp 29018 89
* 1 29015
+ 29020 127
= 17 29021
imp 29022 89
all 29023
imp 29024 89
imp 29025 89
imp 29019 29026
imp 29027 89
imp 29028 89
imp 29011 29029
imp 29030 89
imp 29031 89
imp 262 29032
imp 29033 89
imp 29034 89
all 29035
imp 29036 89
imp 29037 89
all 29038
imp 29039 89
imp 29040 28730
imp 29041 89
imp 29042 89
all 29043
imp 29044 89
= 184 29003
imp 29046 89
all 29047
imp 29048 89
imp 29049 301
all 29050
all 29051
s 28221
* 29053 5
s 29054
= 751 29055
imp 29056 89
all 29057
imp 29058 89
* 1 29055
+ 29060 127
= 17 29061
imp 29062 89
all 29063
imp 29064 89
imp 29065 89
imp 29059 29066
imp 29067 89
imp 29068 89
imp 29052 29069
imp 29070 89
imp 29071 89
imp 262 29072
imp 29073 89
imp 29074 89
all 29075
imp 29076 89
imp 29077 89
all 29078
imp 29079 89
imp 29080 28772
imp 29081 89
imp 29082 89
all 29083
imp 29084 89
imp 29085 119
imp 29045 29086
all 29087
all 29088
imp 26526 29089
* 4420 809
+ 29091 776
= 184 29092
imp 29093 89
all 29094
imp 29095 89
imp 29096 301
all 29097
all 29098
* 1458 605
+ 29100 598
s 29101
* 29102 5
s 29103
= 751 29104
imp 29105 89
all 29106
imp 29107 89
* 1 29104
+ 29109 127
= 17 29110
imp 29111 89
all 29112
imp 29113 89
imp 29114 89
imp 29108 29115
imp 29116 89
imp 29117 89
imp 29099 29118
imp 29119 89
imp 29120 89
imp 262 29121
imp 29122 89
imp 29123 89
all 29124
imp 29125 89
imp 29126 89
all 29127
imp 29128 89
= 59 1429
imp 29130 89
all 29131
imp 29132 89
= 1 1466
imp 1117 29134
imp 29133 29135
all 29136
imp 29137 89
imp 28703 29138
imp 29139 89
= 26351 51
imp 29141 89
all 29142
imp 29143 89
imp 29144 1130
* 5 4445
s 29146
+ 29147 1
= 29148 287
imp 29149 89
all 29150
imp 29151 89
+ 292 29146
= 142 29153
imp 29154 89
all 29155
imp 29156 89
imp 29157 89
imp 29152 29158
imp 29159 89
imp 281 29160
imp 1757 29161
all 29162
all 29163
imp 29164 2084
imp 29165 89
imp 29166 89
imp 262 29167
imp 29168 89
imp 29169 89
all 29170
imp 29171 89
imp 29172 89
all 29173
imp 29174 89
imp 29175 1262
imp 29176 89
imp 29177 89
all 29178
imp 29179 89
= 247 1429
imp 29181 89
all 29182
imp 29183 89
* 1429 1
= 29185 5
imp 29186 89
all 29187
imp 29188 89
imp 29189 89
imp 1268 29190
imp 29184 29191
imp 29192 89
imp 29180 29193
imp 29194 89
imp 29195 89
imp 3252 29196
imp 29197 89
imp 29198 89
imp 29145 29199
imp 29200 89
imp 29201 89
all 29202
imp 29203 89
imp 29140 29204
imp 29140 89
imp 29206 1023
imp 29207 89
imp 29205 29208
imp 29209 89
imp 29210 89
imp 29129 29211
imp 29212 89
imp 29213 89
all 29214
imp 29215 89
= 184 29091
imp 29217 89
all 29218
imp 29219 89
imp 29220 301
all 29221
all 29222
s 29100
* 29224 5
s 29225
= 751 29226
imp 29227 89
all 29228
imp 29229 89
* 1 29226
+ 29231 127
= 17 29232
imp 29233 89
all 29234
imp 29235 89
imp 29236 89
imp 29230 29237
imp 29238 89
imp 29239 89
imp 29223 29240
imp 29241 89
imp 29242 89
imp 262 29243
imp 29244 89
imp 29245 89
all 29246
imp 29247 89
imp 29248 89
all 29249
imp 29250 89
imp 29144 1023
imp 1207 29161
all 29253
all 29254
imp 29255 1226
imp 29256 89
imp 29257 89
imp 262 29258
imp 29259 89
imp 29260 89
all 29261
imp 29262 89
imp 29263 89
all 29264
imp 29265 89
imp 29266 1262
imp 29267 89
imp 29268 89
all 29269
imp 29270 89
imp 29271 29193
imp 29272 89
imp 29273 89
imp 1246 29274
imp 29275 89
imp 29276 89
imp 29252 29277
imp 29278 89
imp 29279 89
all 29280
imp 29281 89
imp 29140 29282
imp 29206 1021
imp 29284 89
imp 29283 29285
imp 29286 89
imp 29287 89
imp 29251 29288
imp 29289 89
imp 29290 89
all 29291
imp 29292 89
imp 29293 119
imp 29216 29294
all 29295
all 29296
imp 26116 29297
all 29298
spec 3720 598 5378
spec 29299 142 29300
spec 29090 5 29301
+ 2841 17
= 29303 598
imp 29304 89
all 29305
imp 29306 89
imp 29307 89
imp 1028 29308
= 5 450
imp 5005 29310
imp 29309 89
imp 26522 29312
imp 29313 89
imp 29311 29314
mp 29313 5378 5378
intro 29316
intro 29317
mp 29315 5378 29318
intro 29319
dne 29320
= 317 246
imp 29322 89
all 29323
imp 29324 89
imp 4087 330
imp 29325 29326
imp 123 330
imp 326 29328
all 29329
spec 140 51 5378
spec 29330 246 29331
spec 29327 598 29332
spec 117 51 5378
mp 29325 29333 29334
mp 2783 5378 5378
intro 29336
intro 29337
mp 2793 5378 29338
intro 29339
dne 29340
mp 2783 29335 29341
mp 26522 29321 29342
mp 1028 5378 5378
intro 29344
intro 29345
mp 29309 29343 29346
intro 29347
dne 29348
mp 1028 29302 29349
spec 29002 127 29350
spec 28953 1 29351
imp 858 28941
imp 29353 89
imp 29354 89
all 29355
imp 29356 89
+ 4261 5
= 1 4321
imp 29315 89
imp 5005 1410
+ 4320 1
= 29362 598
imp 29363 89
imp 26526 29364
imp 29365 89
imp 29366 89
all 29367
imp 29368 89
imp 26522 29369
imp 29370 89
imp 29361 29371
imp 29372 89
imp 4980 2795
+ 26175 1
= 29375 605
imp 29376 89
imp 26116 29377
imp 29378 89
imp 29379 89
all 29380
imp 29381 89
imp 26560 29382
imp 29383 89
imp 29374 29384
imp 29385 89
imp 4980 3067
+ 26923 5
= 29388 605
imp 29389 89
all 29390
imp 29391 89
imp 29392 89
imp 26526 29393
imp 29394 89
imp 26560 29395
imp 29396 89
imp 29387 29397
imp 29398 89
imp 29399 29363
imp 29386 29400
= 26599 776
imp 29402 89
imp 26212 29403
imp 29404 89
imp 29405 89
all 29406
imp 29407 89
imp 26597 29408
imp 29409 89
imp 26593 29410
imp 29411 89
imp 6842 2788
+ 27410 5
= 29414 776
imp 29415 89
all 29416
imp 29417 89
imp 29418 89
imp 26116 29419
imp 29420 89
imp 26597 29421
imp 29422 89
imp 29413 29423
imp 29424 89
= 26579 605
imp 29425 29426
imp 29412 29427
all 29428
= 2546 809
imp 29430 89
imp 2545 29431
imp 29432 89
imp 29433 89
all 29434
imp 29435 89
imp 579 29436
imp 29437 89
imp 1024 29438
imp 29439 89
imp 1023 28137
= 2368 809
imp 29442 89
all 29443
imp 29444 89
imp 29445 89
imp 509 29446
imp 29447 89
imp 579 29448
imp 29449 89
imp 29441 29450
imp 29451 89
= 2353 776
imp 29452 29453
imp 29440 29454
all 29455
all 29456
spec 2615 450 5378
spec 29457 598 29458
spec 29429 142 29459
spec 29401 5 29460
mp 29373 29461 5378
mp 29360 29462 5378
refl 29358
law 29464
subst 29359 29358 450 29463 29465
subst 29357 450 29358 29466 5378
mp 28867 29352 29467
mp 28218 29468 5378
subst 19782 1 28267 28788 29469
mp 28268 5378 29470
intro 29471
gen 29472
mp 28220 28266 29473
intro 29474
dne 29475
mp 28092 5378 29476
intro 29477
gen 29478
mp 28073 28090 29479
intro 29480
dne 29481
intro 29482
intro 29483
gen 29484
gen 29485
intro 29486
intro 29487
gen 29488
gen 29489
gen 29490
mp 4218 28054 29491
intro 29492
* 809 1570
= 184 29494
imp 29495 89
all 29496
imp 29497 89
imp 29498 301
all 29499
all 29500
* 605 859
s 29502
* 29503 5
s 29504
= 751 29505
imp 29506 89
all 29507
imp 29508 89
* 1 29505
+ 29510 127
= 17 29511
imp 29512 89
all 29513
imp 29514 89
imp 29515 89
imp 29509 29516
imp 29517 89
imp 29518 89
imp 29501 29519
imp 29520 89
imp 29521 89
imp 262 29522
imp 29523 89
imp 29524 89
all 29525
imp 29526 89
imp 29527 89
all 29528
imp 29529 89
imp 29530 3492
imp 29531 89
imp 29532 89
all 29533
imp 29534 89
= 184 1570
imp 29536 89
all 29537
imp 29538 89
imp 29539 301
all 29540
all 29541
s 859
* 29543 5
s 29544
= 751 29545
imp 29546 89
all 29547
imp 29548 89
* 1 29545
+ 29550 127
= 17 29551
imp 29552 89
all 29553
imp 29554 89
imp 29555 89
imp 29549 29556
imp 29557 89
imp 29558 89
imp 29542 29559
imp 29560 89
imp 29561 89
imp 262 29562
imp 29563 89
imp 29564 89
all 29565
imp 29566 89
imp 29567 89
all 29568
imp 29569 89
imp 29570 4173
imp 29571 89
imp 29572 89
all 29573
imp 29574 89
+ 1 183
= 5 29576
imp 29575 29577
imp 29535 29578
all 29579
all 29580
imp 4183 29581
all 29582
* 776 0
= 184 29584
imp 29585 89
all 29586
imp 29587 89
imp 29588 301
all 29589
all 29590
* 598 0
s 29592
* 29593 5
s 29594
= 751 29595
imp 29596 89
all 29597
imp 29598 89
* 1 29595
+ 29600 127
= 17 29601
imp 29602 89
all 29603
imp 29604 89
imp 29605 89
imp 29599 29606
imp 29607 89
imp 29608 89
imp 29591 29609
imp 29610 89
imp 29611 89
imp 262 29612
imp 29613 89
imp 29614 89
all 29615
imp 29616 89
imp 29617 89
all 29618
imp 29619 89
imp 29620 3278
imp 29621 89
imp 29622 89
all 29623
imp 29624 89
imp 1323 3305
imp 29626 89
imp 29627 89
all 29628
imp 29629 89
= 5 17436
imp 29630 29631
imp 29625 29632
all 29633
all 29634
ind 4183
+ 5 0
= 1 29637
add0 1
law 29639
refl 17436
law 29641
subst 29638 17436 1 29640 29642
imp 1323 3278
imp 29644 89
imp 29645 89
all 29646
imp 29647 89
imp 1323 3429
imp 29649 89
imp 29650 89
all 29651
imp 29652 89
imp 1323 4173
imp 29654 89
imp 29655 89
all 29656
imp 29657 89
imp 29658 2592
imp 29653 29659
imp 1323 3648
imp 29661 89
imp 29662 89
all 29663
imp 29664 89
imp 1323 3708
imp 29666 89
imp 29667 89
all 29668
imp 29669 89
imp 29670 119
imp 29665 29671
all 29672
imp 29630 119
imp 29648 29674
all 29675
all 29676
spec 3315 0 5378
spec 29677 17 29678
spec 29673 5 29679
spec 29660 1 29680
imp 858 3429
imp 29682 89
imp 29683 89
all 29684
imp 29685 89
* 17 0
mul0 17
law 29688
subst 29686 29687 0 29689 5378
mp 29648 29681 29690
mp 29630 29691 5378
subst 2592 1 17436 29643 29692
intro 29693
intro 29694
gen 29695
gen 29696
mp 29635 29636 29697
imp 3713 89
all 29699
= 184 26284
imp 29701 89
all 29702
imp 29703 89
imp 29704 301
all 29705
all 29706
s 4095
* 29708 5
s 29709
= 751 29710
imp 29711 89
all 29712
imp 29713 89
* 1 29710
+ 29715 127
= 17 29716
imp 29717 89
all 29718
imp 29719 89
imp 29720 89
imp 29714 29721
imp 29722 89
imp 29723 89
imp 29707 29724
imp 29725 89
imp 29726 89
imp 262 29727
imp 29728 89
imp 29729 89
all 29730
imp 29731 89
imp 29732 89
all 29733
imp 29734 89
imp 29735 1289
imp 29736 89
imp 29737 89
all 29738
imp 29739 89
imp 29740 89
all 29741
imp 29742 89
spec 1298 434 5378
spec 29743 127 29744
+ 5 384
= 17 29746
= 4337 51
imp 29748 89
all 29749
imp 29750 89
imp 29751 1023
* 5 1429
s 29753
+ 29754 1
= 29755 287
imp 29756 89
all 29757
imp 29758 89
+ 292 29753
= 142 29760
imp 29761 89
all 29762
imp 29763 89
imp 29764 89
imp 29759 29765
imp 29766 89
imp 281 29767
imp 1207 29768
all 29769
all 29770
imp 29771 1226
imp 29772 89
imp 29773 89
imp 262 29774
imp 29775 89
imp 29776 89
all 29777
imp 29778 89
imp 29779 89
all 29780
imp 29781 89
imp 29782 1262
imp 29783 89
imp 29784 89
all 29785
imp 29786 89
= 26923 5
imp 29788 89
all 29789
imp 29790 89
imp 29791 89
imp 1268 29792
imp 28132 29793
imp 29794 89
imp 29787 29795
imp 29796 89
imp 29797 89
imp 1246 29798
imp 29799 89
imp 29800 89
imp 29752 29801
imp 29802 89
imp 29803 89
all 29804
imp 29805 89
imp 2794 29806
imp 2794 89
imp 29808 1021
imp 29809 89
imp 29807 29810
imp 29811 89
imp 29812 89
imp 3380 29813
imp 29814 89
imp 29815 89
all 29816
imp 29817 89
imp 29818 89
all 29819
spec 20203 142 20204
+ 17 647
= 127 29822
imp 29751 1021
= 859 0
imp 29825 1021
imp 1028 29768
all 29827
all 29828
imp 29829 1063
imp 29830 89
imp 29831 89
imp 262 29832
imp 29833 89
imp 29834 89
all 29835
imp 29836 89
imp 29837 89
all 29838
imp 29839 89
= 64 1404
imp 29841 89
imp 29840 29842
imp 29843 89
imp 29844 89
all 29845
imp 29846 89
imp 29825 89
imp 29848 29792
imp 28132 29849
imp 29850 89
imp 29847 29851
imp 29852 89
imp 29853 89
imp 29826 29854
imp 29855 89
imp 29856 89
imp 29824 29857
imp 29858 89
imp 29859 89
all 29860
imp 29861 89
imp 2794 29862
imp 29808 206
imp 29864 89
imp 29863 29865
imp 29866 89
imp 29867 89
all 29868
= 1404 0
imp 29870 1021
= 64 1570
imp 29872 89
imp 1161 29873
imp 29874 89
imp 29875 89
all 29876
imp 29877 89
imp 29870 89
imp 29879 1178
imp 1172 29880
imp 29881 89
imp 29878 29882
imp 29883 89
imp 29884 89
imp 29871 29885
imp 29886 89
imp 29887 89
imp 1129 29888
imp 29889 89
imp 29890 89
all 29891
imp 29892 89
imp 1124 29893
imp 29894 1196
imp 29895 89
imp 29896 89
all 29897
imp 29898 89
spec 1202 647 5378
spec 29899 450 29900
+ 127 649
= 142 29902
+ 25 51
+ 13 51
+ 142 859
= 29905 29906
+ 5 450
imp 28147 1130
imp 1757 28164
all 29910
all 29911
imp 29912 2084
imp 29913 89
imp 29914 89
imp 262 29915
imp 29916 89
imp 29917 89
all 29918
imp 29919 89
imp 29920 89
all 29921
imp 29922 89
imp 29923 1262
imp 29924 89
imp 29925 89
all 29926
imp 29927 89
imp 29928 28195
imp 29929 89
imp 29930 89
imp 3252 29931
imp 29932 89
imp 29933 89
imp 29909 29934
imp 29935 89
imp 29936 89
all 29937
imp 29938 89
imp 28143 29939
imp 28208 1023
imp 29941 89
imp 29940 29942
imp 29943 89
imp 29944 89
imp 17172 29945
imp 29946 89
imp 29947 89
all 29948
imp 29949 89
= 184 26327
imp 29951 89
all 29952
imp 29953 89
imp 29954 301
all 29955
all 29956
s 3587
* 29958 5
s 29959
= 751 29960
imp 29961 89
all 29962
imp 29963 89
* 1 29960
+ 29965 127
= 17 29966
imp 29967 89
all 29968
imp 29969 89
imp 29970 89
imp 29964 29971
imp 29972 89
imp 29973 89
imp 29957 29974
imp 29975 89
imp 29976 89
imp 262 29977
imp 29978 89
imp 29979 89
all 29980
imp 29981 89
imp 29982 89
all 29983
imp 29984 89
imp 29985 28305
imp 29986 89
imp 29987 89
all 29988
imp 29989 89
* 1429 1466
= 184 29991
imp 29992 89
all 29993
imp 29994 89
imp 29995 301
all 29996
all 29997
s 26284
* 29999 5
s 30000
= 751 30001
imp 30002 89
all 30003
imp 30004 89
* 1 30001
+ 30006 127
= 17 30007
imp 30008 89
all 30009
imp 30010 89
imp 30011 89
imp 30005 30012
imp 30013 89
imp 30014 89
imp 29998 30015
imp 30016 89
imp 30017 89
imp 262 30018
imp 30019 89
imp 30020 89
all 30021
imp 30022 89
imp 30023 89
all 30024
imp 30025 89
imp 28325 2795
imp 1531 28342
all 30028
all 30029
imp 30030 6085
imp 30031 89
imp 30032 89
imp 262 30033
imp 30034 89
imp 30035 89
all 30036
imp 30037 89
imp 30038 89
all 30039
imp 30040 89
imp 30041 1262
imp 30042 89
imp 30043 89
all 30044
imp 30045 89
imp 30046 28374
imp 30047 89
imp 30048 89
imp 17567 30049
imp 30050 89
imp 30051 89
imp 30027 30052
imp 30053 89
imp 30054 89
all 30055
imp 30056 89
imp 28321 30057
imp 28387 1410
imp 30059 89
imp 30058 30060
imp 30061 89
imp 30062 89
imp 30026 30063
imp 30064 89
imp 30065 89
all 30066
imp 30067 89
imp 17119 28434
imp 30069 89
imp 30070 89
all 30071
imp 30072 89
= 127 15797
imp 30073 30074
imp 30068 30075
* 1458 1429
= 184 30077
imp 30078 89
all 30079
imp 30080 89
imp 30081 301
all 30082
all 30083
s 26327
* 30085 5
s 30086
= 751 30087
imp 30088 89
all 30089
imp 30090 89
* 1 30087
+ 30092 127
= 17 30093
imp 30094 89
all 30095
imp 30096 89
imp 30097 89
imp 30091 30098
imp 30099 89
imp 30100 89
imp 30084 30101
imp 30102 89
imp 30103 89
imp 262 30104
imp 30105 89
imp 30106 89
all 30107
imp 30108 89
imp 30109 89
all 30110
imp 30111 89
imp 30112 28560
imp 30113 89
imp 30114 89
all 30115
imp 30116 89
imp 21779 28602
imp 30118 89
imp 30119 89
all 30120
imp 30121 89
imp 30122 24559
imp 30117 30123
all 30124
spec 30125 17 5378
spec 30076 5 30126
mp 29990 30127 5378
mp 29950 30128 5378
subst 1238 17 29908 30129 15782
+ 17 598
+ 30131 5
+ 30132 51
+ 1 859
= 30133 30134
= 184 1672
imp 30136 89
all 30137
imp 30138 89
imp 30139 301
all 30140
all 30141
s 1535
* 30143 5
s 30144
= 751 30145
imp 30146 89
all 30147
imp 30148 89
* 1 30145
+ 30150 127
= 17 30151
imp 30152 89
all 30153
imp 30154 89
imp 30155 89
imp 30149 30156
imp 30157 89
imp 30158 89
imp 30142 30159
imp 30160 89
imp 30161 89
imp 262 30162
imp 30163 89
imp 30164 89
all 30165
imp 30166 89
imp 30167 89
all 30168
imp 30169 89
imp 30170 28862
imp 30171 89
imp 30172 89
all 30173
imp 30174 89
imp 28325 1410
imp 1566 28342
all 30177
all 30178
imp 30179 3369
imp 30180 89
imp 30181 89
imp 262 30182
imp 30183 89
imp 30184 89
all 30185
imp 30186 89
imp 30187 89
all 30188
imp 30189 89
imp 30190 1262
imp 30191 89
imp 30192 89
all 30193
imp 30194 89
imp 30195 28374
imp 30196 89
imp 30197 89
imp 3389 30198
imp 30199 89
imp 30200 89
imp 30176 30201
imp 30202 89
imp 30203 89
all 30204
imp 30205 89
imp 28321 30206
imp 28387 1130
imp 30208 89
imp 30207 30209
imp 30210 89
imp 30211 89
imp 17119 30212
imp 30213 89
imp 30214 89
all 30215
imp 30216 89
= 184 1467
imp 30218 89
all 30219
imp 30220 89
imp 30221 301
all 30222
all 30223
s 3435
* 30225 5
s 30226
= 751 30227
imp 30228 89
all 30229
imp 30230 89
* 1 30227
+ 30232 127
= 17 30233
imp 30234 89
all 30235
imp 30236 89
imp 30237 89
imp 30231 30238
imp 30239 89
imp 30240 89
imp 30224 30241
imp 30242 89
imp 30243 89
imp 262 30244
imp 30245 89
imp 30246 89
all 30247
imp 30248 89
imp 30249 89
all 30250
imp 30251 89
imp 30252 28941
imp 30253 89
imp 30254 89
all 30255
imp 30256 89
imp 28147 1021
imp 1028 28164
all 30259
all 30260
imp 30261 1063
imp 30262 89
imp 30263 89
imp 262 30264
imp 30265 89
imp 30266 89
all 30267
imp 30268 89
imp 30269 89
all 30270
imp 30271 89
imp 30272 29873
imp 30273 89
imp 30274 89
all 30275
imp 30276 89
imp 29879 28192
imp 28187 30278
imp 30279 89
imp 30277 30280
imp 30281 89
imp 30282 89
imp 29871 30283
imp 30284 89
imp 30285 89
imp 30258 30286
imp 30287 89
imp 30288 89
all 30289
imp 30290 89
imp 28143 30291
imp 28208 206
imp 30293 89
imp 30292 30294
imp 30295 89
= 142 25
imp 30296 30297
imp 30257 30298
imp 30217 30299
imp 28493 2795
imp 1531 28510
all 30302
all 30303
imp 30304 6085
imp 30305 89
imp 30306 89
imp 262 30307
imp 30308 89
imp 30309 89
all 30310
imp 30311 89
imp 30312 89
all 30313
imp 30314 89
imp 30315 1262
imp 30316 89
imp 30317 89
all 30318
imp 30319 89
imp 30320 28542
imp 30321 89
imp 30322 89
imp 17567 30323
imp 30324 89
imp 30325 89
imp 30301 30326
imp 30327 89
imp 30328 89
all 30329
imp 30330 89
imp 28489 30331
imp 28555 1410
imp 30333 89
imp 30332 30334
imp 30335 89
imp 30336 89
imp 21779 30337
imp 30338 89
imp 30339 89
all 30340
imp 30341 89
= 184 1430
imp 30343 89
all 30344
imp 30345 89
imp 30346 301
all 30347
all 30348
s 1672
* 30350 5
s 30351
= 751 30352
imp 30353 89
all 30354
imp 30355 89
* 1 30352
+ 30357 127
= 17 30358
imp 30359 89
all 30360
imp 30361 89
imp 30362 89
imp 30356 30363
imp 30364 89
imp 30365 89
imp 30349 30366
imp 30367 89
imp 30368 89
imp 262 30369
imp 30370 89
imp 30371 89
all 30372
imp 30373 89
imp 30374 89
all 30375
imp 30376 89
imp 30377 28560
imp 30378 89
imp 30379 89
all 30380
imp 30381 89
imp 28325 1021
= 1570 0
imp 30384 1021
imp 1028 28342
all 30386
all 30387
imp 30388 1063
imp 30389 89
imp 30390 89
imp 262 30391
imp 30392 89
imp 30393 89
all 30394
imp 30395 89
imp 30396 89
all 30397
imp 30398 89
= 64 1535
imp 30400 89
imp 30399 30401
imp 30402 89
imp 30403 89
all 30404
imp 30405 89
imp 30384 89
imp 30407 28371
imp 28365 30408
imp 30409 89
imp 30406 30410
imp 30411 89
imp 30412 89
imp 30385 30413
imp 30414 89
imp 30415 89
imp 30383 30416
imp 30417 89
imp 30418 89
all 30419
imp 30420 89
imp 28321 30421
imp 28387 206
imp 30423 89
imp 30422 30424
imp 30425 89
= 5 128
imp 30426 30427
imp 30382 30428
imp 30342 30429
all 30430
imp 28663 1410
imp 1566 28680
all 30433
all 30434
imp 30435 3369
imp 30436 89
imp 30437 89
imp 262 30438
imp 30439 89
imp 30440 89
all 30441
imp 30442 89
imp 30443 89
all 30444
imp 30445 89
imp 30446 1262
imp 30447 89
imp 30448 89
all 30449
imp 30450 89
imp 30451 28712
imp 30452 89
imp 30453 89
imp 3389 30454
imp 30455 89
imp 30456 89
imp 30432 30457
imp 30458 89
imp 30459 89
all 30460
imp 30461 89
imp 28659 30462
imp 28725 1130
imp 30464 89
imp 30463 30465
imp 30466 89
imp 30467 89
imp 24339 30468
imp 30469 89
imp 30470 89
all 30471
imp 30472 89
= 184 4738
imp 30474 89
all 30475
imp 30476 89
imp 30477 301
all 30478
all 30479
s 1467
* 30481 5
s 30482
= 751 30483
imp 30484 89
all 30485
imp 30486 89
* 1 30483
+ 30488 127
= 17 30489
imp 30490 89
all 30491
imp 30492 89
imp 30493 89
imp 30487 30494
imp 30495 89
imp 30496 89
imp 30480 30497
imp 30498 89
imp 30499 89
imp 262 30500
imp 30501 89
imp 30502 89
all 30503
imp 30504 89
imp 30505 89
all 30506
imp 30507 89
imp 30508 28730
imp 30509 89
imp 30510 89
all 30511
imp 30512 89
imp 28493 1021
= 1535 0
imp 30515 1021
imp 1028 28510
all 30517
all 30518
imp 30519 1063
imp 30520 89
imp 30521 89
imp 262 30522
imp 30523 89
imp 30524 89
all 30525
imp 30526 89
imp 30527 89
all 30528
imp 30529 89
= 64 3435
imp 30531 89
imp 30530 30532
imp 30533 89
imp 30534 89
all 30535
imp 30536 89
imp 30515 89
imp 30538 28539
imp 28533 30539
imp 30540 89
imp 30537 30541
imp 30542 89
imp 30543 89
imp 30516 30544
imp 30545 89
imp 30546 89
imp 30514 30547
imp 30548 89
imp 30549 89
all 30550
imp 30551 89
imp 28489 30552
imp 28555 206
imp 30554 89
imp 30553 30555
imp 30556 89
imp 30557 3527
imp 30513 30558
imp 30473 30559
all 30560
all 30561
imp 24364 3429
imp 30563 89
imp 30564 89
all 30565
imp 30566 89
= 184 4636
imp 30568 89
all 30569
imp 30570 89
imp 30571 301
all 30572
all 30573
* 5125 5
s 30575
= 751 30576
imp 30577 89
all 30578
imp 30579 89
* 1 30576
+ 30581 127
= 17 30582
imp 30583 89
all 30584
imp 30585 89
imp 30586 89
imp 30580 30587
imp 30588 89
imp 30589 89
imp 30574 30590
imp 30591 89
imp 30592 89
imp 262 30593
imp 30594 89
imp 30595 89
all 30596
imp 30597 89
imp 30598 89
all 30599
imp 30600 89
imp 30601 3492
imp 30602 89
imp 30603 89
all 30604
imp 30605 89
= 3435 0
imp 30607 1021
= 64 1672
imp 30609 89
imp 2060 30610
imp 30611 89
imp 30612 89
all 30613
imp 30614 89
imp 30607 89
imp 30616 2068
imp 2030 30617
imp 30618 89
imp 30615 30619
imp 30620 89
imp 30621 89
imp 30608 30622
imp 30623 89
imp 30624 89
imp 3161 30625
imp 30626 89
imp 30627 89
all 30628
imp 30629 89
imp 3250 30630
imp 30631 3524
imp 30632 89
imp 30633 3527
imp 30606 30634
imp 30567 30635
all 30636
all 30637
all 30638
spec 3534 450 5378
spec 30639 598 30640
spec 30562 5 30641
spec 30431 127 30642
spec 30300 1 30643
mp 29950 30644 5378
mp 30175 30645 5378
mp 29867 30646 5378
subst 3244 127 8 30647 16199
= 30133 1
+ 1 29908
+ 51 30650
+ 8 649
+ 18 859
= 1 30653
= 30653 1
+ 51 450
+ 13 30656
+ 5 17
+ 30658 27569
= 30659 1
+ 51 29908
+ 1 30661
+ 5 317
+ 51 8
= 30663 30664
spec 34 1 5378
spec 33 51 30666
spec 30665 29908 30667
+ 5 30656
+ 1 30669
+ 17 27569
+ 5 30671
= 30672 8
+ 17 317
+ 51 25
= 30674 30675
+ 127 8
+ 5 128
= 30677 30678
all 30679
spec 34 5 5378
spec 30680 51 30681
spec 30676 450 30682
refl 30670
law 30684
subst 30673 30669 30661 30683 30685
+ 30658 1
= 30687 31
spec 23 1 5378
spec 22 5 30689
spec 30688 30656 30690
subst 30660 30670 30662 30686 30691
subst 30660 30662 30651 30668 30692
+ 13 649
+ 30658 859
= 30695 30687
= 859 1
+ 450 51
spec 26932 51 26933
= 1 27580
= 27580 1
+ 450 0
s 30702
+ 598 0
s 30704
= 30705 208
add0 450
law 30707
refl 30703
law 30709
subst 30706 30702 450 30708 30710
addS 450 0
law 30712
subst 30701 30703 649 30711 30713
refl 30698
law 30715
subst 30700 30698 649 30714 30716
subst 30697 30698 30656 30699 30717
refl 30694
law 30719
subst 30696 649 30656 30718 30720
= 30653 30134
= 25 42
spec 15 5 5378
spec 30723 1 30724
refl 30652
law 30726
subst 30722 8 13 30725 30727
subst 30655 30694 30657 30721 30728
subst 30655 30657 30651 30693 30729
subst 30654 30652 30651 30730 30727
+ 30650 51
+ 5 30131
+ 30733 51
= 30734 1
+ 29908 51
+ 1 30736
+ 30131 51
+ 5 30738
= 30739 8
= 30738 1
+ 5 30698
+ 17 27580
= 30743 25
refl 30742
law 30745
subst 30744 30698 30656 30699 30746
+ 30131 1
+ 17 1412
= 30748 30749
= 174 30677
all 30751
spec 23 5 5378
spec 30752 450 30753
spec 30750 51 30754
subst 30741 30742 30669 30747 30755
subst 30741 30669 30661 30683 30756
refl 30737
law 30758
subst 30740 30736 30661 30757 30759
+ 30733 1
+ 5 30748
= 30761 30762
spec 22 29908 30689
spec 30763 51 30764
subst 30735 30737 30662 30760 30765
subst 30735 30662 30651 30668 30766
= 30133 3950
+ 29908 1
= 30132 1
+ 5 6148
spec 30680 1 30681
spec 32 450 30772
+ 17 27280
= 30774 25
spec 26932 1 26933
refl 26731
law 30777
subst 30775 1620 6148 30776 30778
spec 30750 1 30754
subst 30770 26731 30771 30779 30780
subst 30770 30771 30650 30773 30781
+ 30769 51
refl 30783
law 30784
subst 30768 30769 30650 30782 30785
subst 30649 30732 30651 30767 30786
subst 30649 30651 30652 30731 30787
subst 30135 8 127 30648 30788
subst 29907 29908 17 30130 30789
* 1466 1672
= 184 30791
imp 30792 89
all 30793
imp 30794 89
imp 30795 301
all 30796
all 30797
s 3960
* 30799 5
s 30800
= 751 30801
imp 30802 89
all 30803
imp 30804 89
* 1 30801
+ 30806 127
= 17 30807
imp 30808 89
all 30809
imp 30810 89
imp 30811 89
imp 30805 30812
imp 30813 89
imp 30814 89
imp 30798 30815
imp 30816 89
imp 30817 89
imp 262 30818
imp 30819 89
imp 30820 89
all 30821
imp 30822 89
imp 30823 89
all 30824
imp 30825 89
imp 28147 5005
imp 6628 28164
all 30828
all 30829
imp 30830 6663
imp 30831 89
imp 30832 89
imp 262 30833
imp 30834 89
imp 30835 89
all 30836
imp 30837 89
imp 30838 89
all 30839
imp 30840 89
imp 30841 1262
imp 30842 89
imp 30843 89
all 30844
imp 30845 89
imp 30846 28195
imp 30847 89
imp 30848 89
imp 6624 30849
imp 30850 89
imp 30851 89
imp 30827 30852
imp 30853 89
imp 30854 89
all 30855
imp 30856 89
imp 28143 30857
imp 28208 2795
imp 30859 89
imp 30858 30860
imp 30861 89
imp 30862 89
imp 30826 30863
imp 30864 89
imp 30865 89
all 30866
imp 30867 89
* 1429 1467
= 184 30869
imp 30870 89
all 30871
imp 30872 89
imp 30873 301
all 30874
all 30875
* 1527 3435
s 30877
* 30878 5
s 30879
= 751 30880
imp 30881 89
all 30882
imp 30883 89
* 1 30880
+ 30885 127
= 17 30886
imp 30887 89
all 30888
imp 30889 89
imp 30890 89
imp 30884 30891
imp 30892 89
imp 30893 89
imp 30876 30894
imp 30895 89
imp 30896 89
imp 262 30897
imp 30898 89
imp 30899 89
all 30900
imp 30901 89
imp 30902 89
all 30903
imp 30904 89
imp 28325 4980
imp 1668 28342
all 30907
all 30908
imp 30909 6768
imp 30910 89
imp 30911 89
imp 262 30912
imp 30913 89
imp 30914 89
all 30915
imp 30916 89
imp 30917 89
all 30918
imp 30919 89
imp 30920 1262
imp 30921 89
imp 30922 89
all 30923
imp 30924 89
imp 30925 28374
imp 30926 89
imp 30927 89
imp 6752 30928
imp 30929 89
imp 30930 89
imp 30906 30931
imp 30932 89
imp 30933 89
all 30934
imp 30935 89
imp 28321 30936
imp 28387 5005
imp 30938 89
imp 30937 30939
imp 30940 89
imp 30941 89
imp 30905 30942
imp 30943 89
imp 30944 89
all 30945
imp 30946 89
+ 128 51
= 450 30948
imp 30296 30949
imp 30068 30950
imp 30947 30951
* 1458 1430
= 184 30953
imp 30954 89
all 30955
imp 30956 89
imp 30957 301
all 30958
all 30959
s 30791
* 30961 5
s 30962
= 751 30963
imp 30964 89
all 30965
imp 30966 89
* 1 30963
+ 30968 127
= 17 30969
imp 30970 89
all 30971
imp 30972 89
imp 30973 89
imp 30967 30974
imp 30975 89
imp 30976 89
imp 30960 30977
imp 30978 89
imp 30979 89
imp 262 30980
imp 30981 89
imp 30982 89
all 30983
imp 30984 89
imp 30985 89
all 30986
imp 30987 89
imp 28493 6842
imp 1462 28510
all 30990
all 30991
imp 30992 6860
imp 30993 89
imp 30994 89
imp 262 30995
imp 30996 89
imp 30997 89
all 30998
imp 30999 89
imp 31000 89
all 31001
imp 31002 89
imp 31003 1262
imp 31004 89
imp 31005 89
all 31006
imp 31007 89
imp 31008 28542
imp 31009 89
imp 31010 89
imp 6844 31011
imp 31012 89
imp 31013 89
imp 30989 31014
imp 31015 89
imp 31016 89
all 31017
imp 31018 89
imp 28489 31019
imp 28555 4980
imp 31021 89
imp 31020 31022
imp 31023 89
imp 31024 89
imp 30988 31025
imp 31026 89
imp 31027 89
all 31028
imp 31029 89
= 598 4073
imp 30426 31031
imp 30117 31032
imp 31030 31033
all 31034
* 1420 4738
= 184 31036
imp 31037 89
all 31038
imp 31039 89
imp 31040 301
all 31041
all 31042
s 30869
* 31044 5
s 31045
= 751 31046
imp 31047 89
all 31048
imp 31049 89
* 1 31046
+ 31051 127
= 17 31052
imp 31053 89
all 31054
imp 31055 89
imp 31056 89
imp 31050 31057
imp 31058 89
imp 31059 89
imp 31043 31060
imp 31061 89
imp 31062 89
imp 262 31063
imp 31064 89
imp 31065 89
all 31066
imp 31067 89
imp 31068 89
all 31069
imp 31070 89
imp 31071 30468
imp 31072 89
imp 31073 89
all 31074
imp 31075 89
* 1420 1458
= 184 31077
imp 31078 89
all 31079
imp 31080 89
imp 31081 301
all 31082
all 31083
s 29991
* 31085 5
s 31086
= 751 31087
imp 31088 89
all 31089
imp 31090 89
* 1 31087
+ 31092 127
= 17 31093
imp 31094 89
all 31095
imp 31096 89
imp 31097 89
imp 31091 31098
imp 31099 89
imp 31100 89
imp 31084 31101
imp 31102 89
imp 31103 89
imp 262 31104
imp 31105 89
imp 31106 89
all 31107
imp 31108 89
imp 31109 89
all 31110
imp 31111 89
imp 31112 28730
imp 31113 89
imp 31114 89
all 31115
imp 31116 89
imp 30557 4074
imp 31117 31118
imp 31076 31119
all 31120
all 31121
* 4420 1535
= 184 31123
imp 31124 89
all 31125
imp 31126 89
imp 31127 301
all 31128
all 31129
* 1458 1404
s 31131
* 31132 5
s 31133
= 751 31134
imp 31135 89
all 31136
imp 31137 89
* 1 31134
+ 31139 127
= 17 31140
imp 31141 89
all 31142
imp 31143 89
imp 31144 89
imp 31138 31145
imp 31146 89
imp 31147 89
imp 31130 31148
imp 31149 89
imp 31150 89
imp 262 31151
imp 31152 89
imp 31153 89
all 31154
imp 31155 89
imp 31156 89
all 31157
imp 31158 89
imp 29144 1410
imp 1566 29161
all 31161
all 31162
imp 31163 3369
imp 31164 89
imp 31165 89
imp 262 31166
imp 31167 89
imp 31168 89
all 31169
imp 31170 89
imp 31171 89
all 31172
imp 31173 89
imp 31174 1262
imp 31175 89
imp 31176 89
all 31177
imp 31178 89
imp 31179 29193
imp 31180 89
imp 31181 89
imp 3389 31182
imp 31183 89
imp 31184 89
imp 31160 31185
imp 31186 89
imp 31187 89
all 31188
imp 31189 89
imp 29140 31190
imp 29206 1130
imp 31192 89
imp 31191 31193
imp 31194 89
imp 31195 89
imp 31159 31196
imp 31197 89
imp 31198 89
all 31199
imp 31200 89
imp 29251 29211
imp 31202 89
imp 31203 89
all 31204
imp 31205 89
imp 28663 1021
imp 1028 28680
all 31208
all 31209
imp 31210 1063
imp 31211 89
imp 31212 89
imp 262 31213
imp 31214 89
imp 31215 89
all 31216
imp 31217 89
imp 31218 89
all 31219
imp 31220 89
imp 31221 4047
imp 31222 89
imp 31223 89
all 31224
imp 31225 89
imp 4053 28709
imp 28703 31227
imp 31228 89
imp 31226 31229
imp 31230 89
imp 31231 89
imp 4045 31232
imp 31233 89
imp 31234 89
imp 31207 31235
imp 31236 89
imp 31237 89
all 31238
imp 31239 89
imp 28659 31240
imp 28725 206
imp 31242 89
imp 31241 31243
imp 31244 89
imp 31245 4074
imp 31206 31246
imp 31201 31247
all 31248
all 31249
all 31250
imp 28143 31251
spec 4082 598 5378
spec 31252 450 31253
mp 2794 31254 5378
spec 31122 142 31255
spec 31035 17 31256
spec 30952 1 31257
mp 30868 31258 5378
mp 29990 31259 5378
mp 29867 31260 5378
subst 19662 29904 29902 30790 31261
mp 29903 5378 31262
intro 31263
gen 31264
mp 29869 29901 31265
intro 31266
dne 31267
mp 29823 5378 31268
intro 31269
gen 31270
mp 29820 29821 31271
intro 31272
dne 31273
mp 29747 5378 31274
intro 31275
gen 31276
mp 29700 29745 31277
intro 31278
dne 31279
intro 31280
intro 31281
gen 31282
gen 31283
intro 31284
gen 31285
mp 29583 29698 31286
intro 31287
gen 31288
mp 4186 29493 31289
intro 31290
= 450 208
imp 31292 89
all 31293
= 317 450
imp 31295 89
all 31296
imp 31297 89
spec 423 142 5378
spec 29327 142 29332
mp 29325 31300 29334
mp 2030 5378 5378
intro 31302
intro 31303
mp 3386 5378 31304
intro 31305
dne 31306
mp 2030 31301 31307
mp 31298 31299 31308
+ 18 51
= 127 31310
+ 26327 605
= 184 31312
imp 31313 89
all 31314
imp 31315 89
imp 31316 301
all 31317
all 31318
+ 3587 450
s 31320
* 31321 5
s 31322
= 751 31323
imp 31324 89
all 31325
imp 31326 89
* 1 31323
+ 31328 127
= 17 31329
imp 31330 89
all 31331
imp 31332 89
imp 31333 89
imp 31327 31334
imp 31335 89
imp 31336 89
imp 31319 31337
imp 31338 89
imp 31339 89
imp 262 31340
imp 31341 89
imp 31342 89
all 31343
imp 31344 89
imp 31345 89
all 31346
imp 31347 89
imp 31348 28213
imp 31349 89
imp 31350 89
all 31351
imp 31352 89
imp 31353 89
all 31354
+ 29991 776
= 184 31356
imp 31357 89
all 31358
imp 31359 89
imp 31360 301
all 31361
all 31362
+ 26284 598
s 31364
* 31365 5
s 31366
= 751 31367
imp 31368 89
all 31369
imp 31370 89
* 1 31367
+ 31372 127
= 17 31373
imp 31374 89
all 31375
imp 31376 89
imp 31377 89
imp 31371 31378
imp 31379 89
imp 31380 89
imp 31363 31381
imp 31382 89
imp 31383 89
imp 262 31384
imp 31385 89
imp 31386 89
all 31387
imp 31388 89
imp 31389 89
all 31390
imp 31391 89
imp 31392 1289
imp 31393 89
imp 31394 89
all 31395
imp 31396 89
imp 31397 89
all 31398
imp 31399 89
+ 2898 1
spec 1298 31401 5378
spec 31400 450 31402
+ 2895 51
= 142 31404
= 3968 0
imp 31406 1021
= 64 29494
imp 31408 89
imp 30272 31409
imp 31410 89
imp 31411 89
all 31412
imp 31413 89
imp 31406 89
imp 31415 28192
imp 28187 31416
imp 31417 89
imp 31414 31418
imp 31419 89
imp 31420 89
imp 31407 31421
imp 31422 89
imp 31423 89
imp 30258 31424
imp 31425 89
imp 31426 89
all 31427
imp 31428 89
imp 28143 31429
imp 31430 30294
imp 31431 89
imp 31432 89
all 31433
= 29494 0
imp 31435 1021
= 64 3960
imp 31437 89
imp 1161 31438
imp 31439 89
imp 31440 89
all 31441
imp 31442 89
imp 31435 89
imp 31444 1178
imp 1172 31445
imp 31446 89
imp 31443 31447
imp 31448 89
imp 31449 89
imp 31436 31450
imp 31451 89
imp 31452 89
imp 1129 31453
imp 31454 89
imp 31455 89
all 31456
imp 31457 89
imp 1124 31458
imp 31459 1196
imp 31460 89
imp 31461 89
all 31462
imp 31463 89
* 598 649
spec 1202 31465 5378
spec 31464 598 31466
+ 3329 51
= 450 31468
= 13 4290
imp 30026 28941
imp 31471 89
imp 31472 89
all 31473
imp 31474 89
imp 31392 28392
imp 31476 89
imp 31477 89
all 31478
imp 31479 89
+ 30077 809
= 184 31481
imp 31482 89
all 31483
imp 31484 89
imp 31485 301
all 31486
all 31487
s 31312
* 31489 5
s 31490
= 751 31491
imp 31492 89
all 31493
imp 31494 89
* 1 31491
+ 31496 127
= 17 31497
imp 31498 89
all 31499
imp 31500 89
imp 31501 89
imp 31495 31502
imp 31503 89
imp 31504 89
imp 31488 31505
imp 31506 89
imp 31507 89
imp 262 31508
imp 31509 89
imp 31510 89
all 31511
imp 31512 89
imp 31513 89
all 31514
imp 31515 89
imp 28493 1410
imp 1566 28510
all 31518
all 31519
imp 31520 3369
imp 31521 89
imp 31522 89
imp 262 31523
imp 31524 89
imp 31525 89
all 31526
imp 31527 89
imp 31528 89
all 31529
imp 31530 89
imp 31531 1262
imp 31532 89
imp 31533 89
all 31534
imp 31535 89
imp 31536 28542
imp 31537 89
imp 31538 89
imp 3389 31539
imp 31540 89
imp 31541 89
imp 31517 31542
imp 31543 89
imp 31544 89
all 31545
imp 31546 89
imp 28489 31547
imp 28555 1130
imp 31549 89
imp 31548 31550
imp 31551 89
imp 31552 89
imp 31516 31553
imp 31554 89
imp 31555 89
all 31556
imp 31557 89
imp 30112 28602
imp 31559 89
imp 31560 89
all 31561
imp 31562 89
imp 31563 2592
imp 31558 31564
+ 31077 1418
= 184 31566
imp 31567 89
all 31568
imp 31569 89
imp 31570 301
all 31571
all 31572
s 31356
* 31574 5
s 31575
= 751 31576
imp 31577 89
all 31578
imp 31579 89
* 1 31576
+ 31581 127
= 17 31582
imp 31583 89
all 31584
imp 31585 89
imp 31586 89
imp 31580 31587
imp 31588 89
imp 31589 89
imp 31573 31590
imp 31591 89
imp 31592 89
imp 262 31593
imp 31594 89
imp 31595 89
all 31596
imp 31597 89
imp 31598 89
all 31599
imp 31600 89
imp 31601 28730
imp 31602 89
imp 31603 89
all 31604
imp 31605 89
imp 31112 28772
imp 31607 89
imp 31608 89
all 31609
imp 31610 89
imp 31611 119
imp 31606 31612
all 31613
* 4420 1420
+ 31615 776
= 184 31616
imp 31617 89
all 31618
imp 31619 89
imp 31620 301
all 31621
all 31622
+ 30077 598
s 31624
* 31625 5
s 31626
= 751 31627
imp 31628 89
all 31629
imp 31630 89
* 1 31627
+ 31632 127
= 17 31633
imp 31634 89
all 31635
imp 31636 89
imp 31637 89
imp 31631 31638
imp 31639 89
imp 31640 89
imp 31623 31641
imp 31642 89
imp 31643 89
imp 262 31644
imp 31645 89
imp 31646 89
all 31647
imp 31648 89
imp 31649 89
all 31650
imp 31651 89
imp 31652 29211
imp 31653 89
imp 31654 89
all 31655
imp 31656 89
= 184 31615
imp 31658 89
all 31659
imp 31660 89
imp 31661 301
all 31662
all 31663
s 30077
* 31665 5
s 31666
= 751 31667
imp 31668 89
all 31669
imp 31670 89
* 1 31667
+ 31672 127
= 17 31673
imp 31674 89
all 31675
imp 31676 89
imp 31677 89
imp 31671 31678
imp 31679 89
imp 31680 89
imp 31664 31681
imp 31682 89
imp 31683 89
imp 262 31684
imp 31685 89
imp 31686 89
all 31687
imp 31688 89
imp 31689 89
all 31690
imp 31691 89
imp 31692 29288
imp 31693 89
imp 31694 89
all 31695
imp 31696 89
imp 31697 119
imp 31657 31698
all 31699
all 31700
imp 26116 31701
* 4425 809
+ 31703 776
= 184 31704
imp 31705 89
all 31706
imp 31707 89
imp 31708 301
all 31709
all 31710
* 1420 605
+ 31712 598
s 31713
* 31714 5
s 31715
= 751 31716
imp 31717 89
all 31718
imp 31719 89
* 1 31716
+ 31721 127
= 17 31722
imp 31723 89
all 31724
imp 31725 89
imp 31726 89
imp 31720 31727
imp 31728 89
imp 31729 89
imp 31711 31730
imp 31731 89
imp 31732 89
imp 262 31733
imp 31734 89
imp 31735 89
all 31736
imp 31737 89
imp 31738 89
all 31739
imp 31740 89
= 59 1458
imp 31742 89
all 31743
imp 31744 89
= 1 1429
imp 1117 31746
imp 31745 31747
all 31748
imp 31749 89
imp 29184 31750
imp 31751 89
= 18834 51
imp 31753 89
all 31754
imp 31755 89
imp 31756 1130
* 5 4591
s 31758
+ 31759 1
= 31760 287
imp 31761 89
all 31762
imp 31763 89
+ 292 31758
= 142 31765
imp 31766 89
all 31767
imp 31768 89
imp 31769 89
imp 31764 31770
imp 31771 89
imp 281 31772
imp 1757 31773
all 31774
all 31775
imp 31776 2084
imp 31777 89
imp 31778 89
imp 262 31779
imp 31780 89
imp 31781 89
all 31782
imp 31783 89
imp 31784 89
all 31785
imp 31786 89
imp 31787 1262
imp 31788 89
imp 31789 89
all 31790
imp 31791 89
= 247 1458
imp 31793 89
all 31794
imp 31795 89
* 1458 1
= 31797 5
imp 31798 89
all 31799
imp 31800 89
imp 31801 89
imp 1268 31802
imp 31796 31803
imp 31804 89
imp 31792 31805
imp 31806 89
imp 31807 89
imp 3252 31808
imp 31809 89
imp 31810 89
imp 31757 31811
imp 31812 89
imp 31813 89
all 31814
imp 31815 89
imp 31752 31816
imp 31752 89
imp 31818 1023
imp 31819 89
imp 31817 31820
imp 31821 89
imp 31822 89
imp 31741 31823
imp 31824 89
imp 31825 89
all 31826
imp 31827 89
= 184 31703
imp 31829 89
all 31830
imp 31831 89
imp 31832 301
all 31833
all 31834
s 31712
* 31836 5
s 31837
= 751 31838
imp 31839 89
all 31840
imp 31841 89
* 1 31838
+ 31843 127
= 17 31844
imp 31845 89
all 31846
imp 31847 89
imp 31848 89
imp 31842 31849
imp 31850 89
imp 31851 89
imp 31835 31852
imp 31853 89
imp 31854 89
imp 262 31855
imp 31856 89
imp 31857 89
all 31858
imp 31859 89
imp 31860 89
all 31861
imp 31862 89
imp 31756 1023
imp 1207 31773
all 31865
all 31866
imp 31867 1226
imp 31868 89
imp 31869 89
imp 262 31870
imp 31871 89
imp 31872 89
all 31873
imp 31874 89
imp 31875 89
all 31876
imp 31877 89
imp 31878 1262
imp 31879 89
imp 31880 89
all 31881
imp 31882 89
imp 31883 31805
imp 31884 89
imp 31885 89
imp 1246 31886
imp 31887 89
imp 31888 89
imp 31864 31889
imp 31890 89
imp 31891 89
all 31892
imp 31893 89
imp 31752 31894
imp 31818 1021
imp 31896 89
imp 31895 31897
imp 31898 89
imp 31899 89
imp 31863 31900
imp 31901 89
imp 31902 89
all 31903
imp 31904 89
imp 31905 119
imp 31828 31906
all 31907
all 31908
imp 26212 31909
all 31910
spec 3720 605 5378
spec 31911 598 31912
spec 31702 17 31913
= 648 5
imp 31915 89
all 31916
imp 31917 89
refl 605
law 31919
subst 28137 605 183 5378 31920
spec 107 183 5378
subst 31918 183 605 31921 31922
mp 4319 31914 31923
spec 31614 5 31924
spec 31565 142 31925
mp 31480 31926 5378
mp 31475 31927 5378
subst 1118 5 142 31928 17429
= 1620 4290
+ 127 51
imp 29870 1410
imp 28283 29873
imp 31933 89
imp 31934 89
all 31935
imp 31936 89
imp 31937 30280
imp 31938 89
imp 31939 89
imp 31932 31940
imp 31941 89
imp 31942 89
imp 28269 31943
imp 31944 89
imp 31945 89
all 31946
imp 31947 89
imp 31435 1023
imp 28412 31438
imp 31950 89
imp 31951 89
all 31952
imp 31953 89
imp 31444 28371
imp 28365 31955
imp 31956 89
imp 31954 31957
imp 31958 89
imp 31959 89
imp 31949 31960
imp 31961 89
imp 31962 89
imp 28398 31963
imp 31964 89
imp 31965 89
all 31966
imp 31967 89
imp 30421 3951
imp 31968 31969
= 3960 0
imp 31971 1023
= 64 30877
imp 31973 89
imp 28580 31974
imp 31975 89
imp 31976 89
all 31977
imp 31978 89
imp 31971 89
imp 31980 28539
imp 28533 31981
imp 31982 89
imp 31979 31983
imp 31984 89
imp 31985 89
imp 31972 31986
imp 31987 89
imp 31988 89
imp 28566 31989
imp 31990 89
imp 31991 89
all 31992
imp 31993 89
imp 30552 3951
imp 31994 31995
all 31996
* 1527 127
= 31998 0
imp 31999 1023
= 64 26329
imp 32001 89
imp 28750 32002
imp 32003 89
imp 32004 89
all 32005
imp 32006 89
imp 31999 89
imp 32008 28709
imp 28703 32009
imp 32010 89
imp 32007 32011
imp 32012 89
imp 32013 89
imp 32000 32014
imp 32015 89
imp 32016 89
imp 28736 32017
imp 32018 89
imp 32019 89
all 32020
imp 32021 89
imp 31221 1163
imp 32023 89
imp 32024 89
all 32025
imp 32026 89
imp 1173 28709
imp 28703 32028
imp 32029 89
imp 32027 32030
imp 32031 89
imp 32032 89
imp 1131 32033
imp 32034 89
imp 32035 89
imp 31207 32036
imp 32037 89
imp 32038 89
all 32039
imp 32040 89
imp 32041 3951
imp 32022 32042
all 32043
all 32044
imp 207 32045
imp 28187 32046
spec 3958 605 5378
spec 32047 859 32048
mp 28132 5378 5378
intro 32050
intro 32051
mp 28142 5378 32052
intro 32053
dne 32054
mp 28132 32049 32055
= 0 859
= 317 1404
imp 32058 89
all 32059
imp 32060 89
spec 15439 859 15440
spec 321 598 5378
mp 32061 32062 32063
= 1 1404
refl 859
law 32066
subst 32065 859 0 5378 32067
mp 32057 32064 32068
intro 32069
mp 29848 32056 32070
spec 31997 1 32071
spec 31970 127 32072
mp 31430 5378 5378
intro 32074
intro 32075
mp 31431 5378 32076
intro 32077
dne 32078
mp 28143 32079 5378
mp 31429 32073 32080
imp 28143 31948
imp 32082 28302
mp 32082 5378 5378
intro 32084
intro 32085
mp 32083 5378 32086
intro 32087
dne 32088
mp 28143 32089 5378
mp 31948 32081 32090
subst 4088 1 31931 32091 16211
+ 142 51
+ 450 32093
= 32094 1
+ 51 26826
= 1 4290
= 4290 1
+ 26826 51
+ 26900 51
= 32100 1
+ 51 142
+ 127 32102
+ 142 317
+ 51 143
= 32104 32105
spec 26733 51 26734
spec 32106 142 32107
+ 127 32093
+ 142 30698
= 32110 143
spec 27382 51 27383
refl 32109
law 32113
subst 32111 32093 32102 32112 32114
+ 26900 1
= 32116 27238
spec 26777 142 26778
spec 32117 51 32118
subst 32101 32109 32103 32115 32119
subst 32101 32103 32096 32108 32120
= 4290 3950
refl 31468
law 32123
subst 32122 3329 26826 27384 32124
subst 32098 32099 32096 32121 32125
subst 32097 31468 32096 32126 32124
+ 51 127
+ 142 32128
+ 450 32102
= 32130 1
+ 51 3329
+ 51 4283
= 32133 317
refl 32132
law 32135
subst 32134 3329 26826 27384 32136
+ 450 317
+ 51 1620
= 32138 32139
spec 27243 51 27244
spec 32140 127 32141
subst 32131 32132 32096 32137 32142
= 32094 1620
spec 26891 51 26892
+ 142 31931
refl 32146
law 32147
subst 32144 31931 32128 32145 32148
subst 32095 32129 32096 32143 32149
subst 32095 32096 31468 32127 32150
subst 31930 31931 1 32092 32151
subst 31470 142 5 31929 32152
+ 3596 127
s 32154
= 32155 0
imp 32156 1021
+ 4095 142
s 32158
= 64 32159
imp 32160 89
imp 30272 32161
imp 32162 89
imp 32163 89
all 32164
imp 32165 89
imp 32156 89
imp 32167 28192
imp 28187 32168
imp 32169 89
imp 32166 32170
imp 32171 89
imp 32172 89
imp 32157 32173
imp 32174 89
imp 32175 89
imp 30258 32176
imp 32177 89
imp 32178 89
all 32179
imp 32180 89
imp 28143 32181
imp 32182 30294
imp 32183 89
= 184 31574
imp 32185 89
all 32186
imp 32187 89
imp 32188 301
all 32189
all 32190
s 31365
* 32192 5
s 32193
= 751 32194
imp 32195 89
all 32196
imp 32197 89
* 1 32194
+ 32199 127
= 17 32200
imp 32201 89
all 32202
imp 32203 89
imp 32204 89
imp 32198 32205
imp 32206 89
imp 32207 89
imp 32191 32208
imp 32209 89
imp 32210 89
imp 262 32211
imp 32212 89
imp 32213 89
all 32214
imp 32215 89
imp 32216 89
all 32217
imp 32218 89
imp 32219 30942
imp 32220 89
imp 32221 89
all 32222
imp 32223 89
s 31481
= 184 32225
imp 32226 89
all 32227
imp 32228 89
imp 32229 301
all 32230
all 32231
s 31489
* 32233 5
s 32234
= 751 32235
imp 32236 89
all 32237
imp 32238 89
* 1 32235
+ 32240 127
= 17 32241
imp 32242 89
all 32243
imp 32244 89
imp 32245 89
imp 32239 32246
imp 32247 89
imp 32248 89
imp 32232 32249
imp 32250 89
imp 32251 89
imp 262 32252
imp 32253 89
imp 32254 89
all 32255
imp 32256 89
imp 32257 89
all 32258
imp 32259 89
imp 32260 31025
imp 32261 89
imp 32262 89
all 32263
imp 32264 89
= 32159 0
imp 32266 1021
= 64 31321
imp 32268 89
imp 30399 32269
imp 32270 89
imp 32271 89
all 32272
imp 32273 89
imp 32266 89
imp 32275 28371
imp 28365 32276
imp 32277 89
imp 32274 32278
imp 32279 89
imp 32280 89
imp 32267 32281
imp 32282 89
imp 32283 89
imp 30383 32284
imp 32285 89
imp 32286 89
all 32287
imp 32288 89
imp 28321 32289
imp 32290 30424
imp 32291 89
= 598 25
imp 32292 32293
imp 32265 32294
imp 31558 32295
imp 28663 2795
imp 1531 28680
all 32298
all 32299
imp 32300 6085
imp 32301 89
imp 32302 89
imp 262 32303
imp 32304 89
imp 32305 89
all 32306
imp 32307 89
imp 32308 89
all 32309
imp 32310 89
imp 32311 1262
imp 32312 89
imp 32313 89
all 32314
imp 32315 89
imp 32316 28712
imp 32317 89
imp 32318 89
imp 17567 32319
imp 32320 89
imp 32321 89
imp 32297 32322
imp 32323 89
imp 32324 89
all 32325
imp 32326 89
imp 28659 32327
imp 28725 1410
imp 32329 89
imp 32328 32330
imp 32331 89
imp 32332 89
imp 31601 32333
imp 32334 89
imp 32335 89
all 32336
imp 32337 89
s 31566
= 184 32339
imp 32340 89
all 32341
imp 32342 89
imp 32343 301
all 32344
all 32345
s 31574
* 32347 5
s 32348
= 751 32349
imp 32350 89
all 32351
imp 32352 89
* 1 32349
+ 32354 127
= 17 32355
imp 32356 89
all 32357
imp 32358 89
imp 32359 89
imp 32353 32360
imp 32361 89
imp 32362 89
imp 32346 32363
imp 32364 89
imp 32365 89
imp 262 32366
imp 32367 89
imp 32368 89
all 32369
imp 32370 89
imp 32371 89
all 32372
imp 32373 89
imp 32374 28730
imp 32375 89
imp 32376 89
all 32377
imp 32378 89
= 31321 0
imp 32380 1021
= 64 31365
imp 32382 89
imp 30530 32383
imp 32384 89
imp 32385 89
all 32386
imp 32387 89
imp 32380 89
imp 32389 28539
imp 28533 32390
imp 32391 89
imp 32388 32392
imp 32393 89
imp 32394 89
imp 32381 32395
imp 32396 89
imp 32397 89
imp 30514 32398
imp 32399 89
imp 32400 89
all 32401
imp 32402 89
imp 28489 32403
imp 32404 30555
imp 32405 89
imp 32406 30427
imp 32379 32407
imp 32338 32408
all 32409
+ 31615 1527
= 184 32411
imp 32412 89
all 32413
imp 32414 89
imp 32415 301
all 32416
all 32417
* 32225 5
s 32419
= 751 32420
imp 32421 89
all 32422
imp 32423 89
* 1 32420
+ 32425 127
= 17 32426
imp 32427 89
all 32428
imp 32429 89
imp 32430 89
imp 32424 32431
imp 32432 89
imp 32433 89
imp 32418 32434
imp 32435 89
imp 32436 89
imp 262 32437
imp 32438 89
imp 32439 89
all 32440
imp 32441 89
imp 32442 89
all 32443
imp 32444 89
imp 32445 31196
imp 32446 89
imp 32447 89
all 32448
imp 32449 89
s 32411
= 184 32451
imp 32452 89
all 32453
imp 32454 89
imp 32455 301
all 32456
all 32457
s 32225
* 32459 5
s 32460
= 751 32461
imp 32462 89
all 32463
imp 32464 89
* 1 32461
+ 32466 127
= 17 32467
imp 32468 89
all 32469
imp 32470 89
imp 32471 89
imp 32465 32472
imp 32473 89
imp 32474 89
imp 32458 32475
imp 32476 89
imp 32477 89
imp 262 32478
imp 32479 89
imp 32480 89
all 32481
imp 32482 89
imp 32483 89
all 32484
imp 32485 89
imp 32486 29211
imp 32487 89
imp 32488 89
all 32489
imp 32490 89
= 31365 0
imp 32492 1021
= 64 31489
imp 32494 89
imp 31221 32495
imp 32496 89
imp 32497 89
all 32498
imp 32499 89
imp 32492 89
imp 32501 28709
imp 28703 32502
imp 32503 89
imp 32500 32504
imp 32505 89
imp 32506 89
imp 32493 32507
imp 32508 89
imp 32509 89
imp 31207 32510
imp 32511 89
imp 32512 89
all 32513
imp 32514 89
imp 28659 32515
imp 32516 31243
imp 32517 89
imp 32518 3527
imp 32491 32519
imp 32450 32520
all 32521
all 32522
* 4425 4420
+ 32524 1466
= 184 32525
imp 32526 89
all 32527
imp 32528 89
imp 32529 301
all 32530
all 32531
* 32339 5
s 32533
= 751 32534
imp 32535 89
all 32536
imp 32537 89
* 1 32534
+ 32539 127
= 17 32540
imp 32541 89
all 32542
imp 32543 89
imp 32544 89
imp 32538 32545
imp 32546 89
imp 32547 89
imp 32532 32548
imp 32549 89
imp 32550 89
imp 262 32551
imp 32552 89
imp 32553 89
all 32554
imp 32555 89
imp 32556 89
all 32557
imp 32558 89
imp 32559 3429
imp 32560 89
imp 32561 89
all 32562
imp 32563 89
s 32525
= 184 32565
imp 32566 89
all 32567
imp 32568 89
imp 32569 301
all 32570
all 32571
s 32339
* 32573 5
s 32574
= 751 32575
imp 32576 89
all 32577
imp 32578 89
* 1 32575
+ 32580 127
= 17 32581
imp 32582 89
all 32583
imp 32584 89
imp 32585 89
imp 32579 32586
imp 32587 89
imp 32588 89
imp 32572 32589
imp 32590 89
imp 32591 89
imp 262 32592
imp 32593 89
imp 32594 89
all 32595
imp 32596 89
imp 32597 89
all 32598
imp 32599 89
imp 32600 3492
imp 32601 89
imp 32602 89
all 32603
imp 32604 89
= 31489 0
imp 32606 1021
= 64 31574
imp 32608 89
imp 2060 32609
imp 32610 89
imp 32611 89
all 32612
imp 32613 89
imp 32606 89
imp 32615 2068
imp 2030 32616
imp 32617 89
imp 32614 32618
imp 32619 89
imp 32620 89
imp 32607 32621
imp 32622 89
imp 32623 89
imp 3161 32624
imp 32625 89
imp 32626 89
all 32627
imp 32628 89
imp 3250 32629
imp 32630 3524
imp 32631 89
imp 32632 3527
imp 32605 32633
imp 32564 32634
all 32635
all 32636
all 32637
spec 3534 27916 5378
spec 32638 605 32639
spec 32523 5 32640
spec 32410 450 32641
spec 32296 1 32642
mp 31480 32643 5378
imp 858 31025
imp 32645 89
imp 32646 89
all 32647
imp 32648 89
s 27916
= 1 32155
+ 26794 127
s 32652
* 1 1404
= 32653 32654
* 384 605
+ 32656 127
s 32657
= 32658 1
* 17 598
+ 32660 598
+ 17 32661
+ 51 32662
* 183 859
* 384 1404
= 1 32665
= 32665 1
+ 51 17
* 32668 27569
+ 51 605
* 32128 32670
= 32671 1
+ 17 32660
+ 27569 32673
+ 127 5091
+ 32670 32675
= 32676 1
+ 598 32673
+ 51 32678
+ 605 32675
+ 51 32680
= 32681 317
= 32680 1
+ 598 32660
+ 17 32684
+ 605 5091
+ 127 32686
= 32687 128
spec 16278 32660 16279
refl 32685
law 32690
subst 32688 32684 32661 32689 32691
+ 605 128
+ 127 2797
= 32693 32694
spec 16232 17 16233
spec 32695 32660 32696
subst 32683 32685 32662 32692 32697
refl 32679
law 32699
subst 32682 32678 32662 32698 32700
+ 32670 1
+ 51 2797
= 32702 32703
+ 51 5
+ 32705 1
= 32706 30664
all 32707
spec 23 51 5378
spec 32708 598 32709
spec 32704 32673 32710
subst 32677 32679 32663 32701 32711
* 51 27569
* 17 27569
+ 32713 32714
* 51 32670
* 127 32670
+ 32716 32717
= 32718 1
+ 27569 32714
+ 32670 32717
= 32721 32702
= 32717 1
* 17 51
+ 32724 32660
* 127 51
+ 32726 5091
+ 1 5091
= 32727 32728
spec 53 17 5378
refl 32725
law 32731
subst 32729 32724 17 32730 32732
* 127 317
+ 32726 339
= 32734 32735
* 142 8
+ 2483 1087
= 32737 32738
all 32739
spec 74 17 5378
spec 32740 51 32741
spec 32736 598 32742
subst 32723 32725 32673 32733 32743
refl 32720
law 32745
subst 32722 32714 32673 32744 32746
+ 1 32717
= 32718 32748
= 32716 1
* 51 51
* 51 598
+ 32751 32752
+ 32751 4795
= 32754 1
+ 51 32752
+ 51 4795
= 32757 317
spec 56 598 5378
refl 32756
law 32760
subst 32758 32752 598 32759 32761
+ 1 4795
= 32754 32763
spec 56 51 5378
refl 32753
law 32766
subst 32764 32751 51 32765 32767
subst 32755 32756 27569 32762 32768
* 51 317
+ 32751 55
= 32770 32771
* 51 8
+ 248 55
= 32773 32774
all 32775
spec 74 51 5378
spec 32776 51 32777
spec 32772 598 32778
subst 32750 32753 27569 32769 32779
refl 32715
law 32781
subst 32749 32713 27569 32780 32782
subst 32719 32720 32674 32747 32783
* 32128 1
+ 55 339
= 32785 32786
* 32705 1
+ 55 59
= 32788 32789
all 32790
spec 80 51 5378
spec 32791 17 32792
spec 32787 27569 32793
subst 32672 32715 32674 32784 32794
subst 32672 32674 32663 32712 32795
* 32668 859
* 32128 1404
= 32798 32785
= 1404 1
= 1 27582
= 27582 1
+ 605 0
s 32803
= 32804 208
add0 598
law 32806
refl 30705
law 32808
subst 32805 30704 598 32807 32809
addS 598 0
law 32811
subst 32802 30705 859 32810 32812
refl 27580
law 32814
subst 32801 27580 859 32813 32815
subst 32800 27580 27569 27585 32816
refl 32797
law 32818
subst 32799 859 27569 32817 32819
= 32665 32654
= 384 1
+ 17 51
= 128 3878
spec 15 17 5378
spec 32824 51 32825
= 1 31931
= 31931 1
+ 17 0
s 32829
+ 127 0
s 32831
= 32832 208
add0 17
law 32834
refl 32830
law 32836
subst 32833 32829 17 32835 32837
addS 17 0
law 32839
subst 32828 32830 183 32838 32840
refl 32823
law 32842
subst 32827 32823 183 32841 32843
subst 32822 32823 32668 32826 32844
refl 32664
law 32846
subst 32821 183 32668 32845 32847
subst 32667 32797 32669 32820 32848
subst 32667 32669 32663 32796 32849
subst 32666 32664 32663 32850 32847
+ 32662 51
+ 5091 605
+ 127 32853
+ 32854 51
= 32855 1
+ 51 32661
+ 17 32857
+ 127 317
+ 51 128
= 32859 32860
+ 142 8
+ 5 143
= 32862 32863
all 32864
spec 34 17 5378
spec 32865 51 32866
spec 32861 32661 32867
+ 32661 51
+ 17 32869
+ 32853 51
+ 127 32871
= 32872 128
= 32871 1
+ 32660 27569
+ 5091 317
+ 5091 1
+ 51 32877
= 32876 32878
+ 24597 8
+ 24597 1
+ 5 32881
= 32880 32882
all 32883
spec 34 32660 5378
spec 32884 51 32885
spec 32879 598 32886
+ 32660 27580
+ 5091 27582
= 32889 32877
refl 32888
law 32891
subst 32890 27580 27569 27585 32892
+ 32853 1
+ 5091 2797
= 32894 32895
+ 24597 5
+ 32897 1
= 32898 32880
all 32899
spec 23 32660 5378
spec 32900 598 32901
spec 32896 51 32902
subst 32874 32888 32875 32893 32903
subst 32874 32875 32857 32887 32904
refl 32870
law 32906
subst 32873 32869 32857 32905 32907
+ 32854 1
+ 127 32894
= 32909 32910
+ 27694 1
= 32912 32862
all 32913
spec 23 17 5378
spec 32914 32661 32915
spec 32911 51 32916
subst 32856 32870 32858 32908 32917
subst 32856 32858 32663 32868 32918
s 32662
= 1 32855
+ 32662 0
s 32922
+ 32854 0
s 32924
= 32925 208
add0 32662
law 32927
refl 32923
law 32929
subst 32926 32922 32662 32928 32930
addS 32662 0
law 32932
subst 32856 32923 32920 32931 32933
refl 32852
law 32935
subst 32921 32852 32920 32934 32936
= 32658 208
+ 599 17
= 32657 1
+ 32661 17
+ 32853 127
= 32942 1
+ 32660 30131
+ 5091 128
+ 127 32877
= 32945 32946
spec 32884 17 32885
spec 32947 598 32948
+ 598 17
+ 32660 32950
+ 5091 26257
= 32952 32877
spec 16278 17 16279
refl 32951
law 32955
subst 32953 32950 30131 32954 32956
spec 32896 17 32902
subst 32943 32951 32944 32957 32958
subst 32943 32944 32662 32949 32959
= 32657 3878
= 32656 1
* 32668 598
* 32128 605
= 32964 1
+ 32752 32660
+ 4795 5091
= 32967 32728
refl 32966
law 32969
subst 32968 32752 598 32759 32970
spec 32787 598 32793
subst 32965 32966 32684 32971 32972
subst 32965 32684 32661 32689 32973
= 32656 26794
refl 599
law 32976
subst 32975 183 32668 32845 32977
subst 32962 32963 32661 32974 32978
refl 32939
law 32980
subst 32961 599 32661 32979 32981
subst 32940 32941 32662 32960 32982
s 32939
refl 32984
law 32985
subst 32938 32939 32662 32983 32986
subst 32659 32920 32852 32937 32987
subst 32659 32852 32663 32919 32988
subst 32659 32663 32664 32851 32989
subst 32655 183 605 31921 32990
refl 32650
law 32992
subst 32651 32650 29502 32991 32993
subst 32649 29502 32650 32994 5378
mp 32224 32644 32995
subst 28433 29502 32650 32994 5378
mp 32184 32996 32997
subst 19437 8 31468 32153 32998
mp 31469 5378 32999
intro 33000
gen 33001
mp 31434 31467 33002
intro 33003
dne 33004
mp 31405 5378 33005
intro 33006
gen 33007
mp 31355 31403 33008
intro 33009
dne 33010
mp 31311 5378 33011
intro 33012
gen 33013
mp 31294 31309 33014
intro 33015
dne 33016
intro 33017
intro 33018
intro 33019
gen 33020
gen 33021
gen 33022
intro 33023
gen 33024
gen 33025
mp 4083 31291 33026
intro 33027
imp 3894 1147
all 33029
all 33030
= 5058 3899
imp 33032 89
all 33033
imp 33034 89
+ 3904 598
= 17 33036
imp 33037 89
all 33038
imp 33039 89
imp 33040 89
imp 33035 33041
imp 33042 89
imp 33043 89
imp 33031 33044
imp 33045 89
imp 33046 89
imp 262 33047
imp 33048 89
imp 33049 89
all 33050
imp 33051 89
imp 33052 89
all 33053
imp 33054 89
imp 3894 1044
all 33056
all 33057
= 1405 3899
imp 33059 89
all 33060
imp 33061 89
+ 3904 605
= 17 33063
imp 33064 89
all 33065
imp 33066 89
imp 33067 89
imp 33062 33068
imp 33069 89
imp 33070 89
imp 33058 33071
imp 33072 89
imp 33073 89
imp 262 33074
imp 33075 89
imp 33076 89
all 33077
imp 33078 89
imp 33079 89
all 33080
imp 33081 89
imp 2250 2977
imp 33083 89
imp 33084 89
all 33085
imp 33086 89
imp 2946 2307
imp 2261 33088
imp 33089 89
imp 33087 33090
imp 33091 89
imp 33092 89
imp 2975 33093
imp 33094 89
imp 33095 89
imp 2219 33096
imp 33097 89
imp 33098 89
all 33099
imp 33100 89
= 17 3950
imp 2330 33102
imp 33101 33103
imp 33082 33104
imp 3894 2046
all 33106
all 33107
= 5124 3899
imp 33109 89
all 33110
imp 33111 89
+ 3904 776
= 17 33113
imp 33114 89
all 33115
imp 33116 89
imp 33117 89
imp 33112 33118
imp 33119 89
imp 33120 89
imp 33108 33121
imp 33122 89
imp 33123 89
imp 262 33124
imp 33125 89
imp 33126 89
all 33127
imp 33128 89
imp 33129 89
all 33130
imp 33131 89
= 2938 0
imp 33133 1023
= 64 4103
imp 33135 89
imp 2873 33136
imp 33137 89
imp 33138 89
all 33139
imp 33140 89
imp 33133 89
imp 33142 2883
imp 2783 33143
imp 33144 89
imp 33141 33145
imp 33146 89
imp 33147 89
imp 33134 33148
imp 33149 89
imp 33150 89
imp 2858 33151
imp 33152 89
imp 33153 89
all 33154
imp 33155 89
imp 3877 3951
imp 33156 33157
imp 33132 33158
all 33159
imp 3894 2236
all 33161
all 33162
= 1428 3899
imp 33164 89
all 33165
imp 33166 89
+ 3904 450
= 17 33168
imp 33169 89
all 33170
imp 33171 89
imp 33172 89
imp 33167 33173
imp 33174 89
imp 33175 89
imp 33163 33176
imp 33177 89
imp 33178 89
imp 262 33179
imp 33180 89
imp 33181 89
all 33182
imp 33183 89
imp 33184 89
all 33185
imp 33186 89
= 5098 0
imp 33188 1023
= 64 24603
imp 33190 89
imp 29782 33191
imp 33192 89
imp 33193 89
all 33194
imp 33195 89
imp 33188 89
imp 33197 29792
imp 28132 33198
imp 33199 89
imp 33196 33200
imp 33201 89
imp 33202 89
imp 33189 33203
imp 33204 89
imp 33205 89
imp 29752 33206
imp 33207 89
imp 33208 89
all 33209
imp 33210 89
imp 29840 15131
imp 33212 89
imp 33213 89
all 33214
imp 33215 89
imp 15137 29792
imp 28132 33217
imp 33218 89
imp 33216 33219
imp 33220 89
imp 33221 89
imp 15115 33222
imp 33223 89
imp 33224 89
imp 29824 33225
imp 33226 89
imp 33227 89
all 33228
imp 33229 89
imp 33230 3951
imp 33211 33231
imp 33187 33232
all 33233
all 33234
imp 2862 3824
imp 33236 89
imp 33237 89
imp 262 33238
imp 33239 89
imp 33240 89
all 33241
imp 33242 89
imp 33243 89
all 33244
imp 33245 89
= 5091 0
imp 33247 1023
= 64 24597
imp 33249 89
imp 28178 33250
imp 33251 89
imp 33252 89
all 33253
imp 33254 89
imp 33247 89
imp 33256 28192
imp 28187 33257
imp 33258 89
imp 33255 33259
imp 33260 89
imp 33261 89
imp 33248 33262
imp 33263 89
imp 33264 89
imp 28148 33265
imp 33266 89
imp 33267 89
all 33268
imp 33269 89
imp 30272 16091
imp 33271 89
imp 33272 89
all 33273
imp 33274 89
imp 16097 28192
imp 28187 33276
imp 33277 89
imp 33275 33278
imp 33279 89
imp 33280 89
imp 16089 33281
imp 33282 89
imp 33283 89
imp 30258 33284
imp 33285 89
imp 33286 89
all 33287
imp 33288 89
imp 33289 3879
imp 33270 33290
imp 33246 33291
all 33292
all 33293
all 33294
imp 1173 33295
imp 2030 33296
imp 29771 3824
imp 33298 89
imp 33299 89
imp 262 33300
imp 33301 89
imp 33302 89
all 33303
imp 33304 89
imp 33305 89
all 33306
imp 33307 89
imp 28412 3840
imp 33309 89
imp 33310 89
all 33311
imp 33312 89
imp 3846 28371
imp 28365 33314
imp 33315 89
imp 33313 33316
imp 33317 89
imp 33318 89
imp 3837 33319
imp 33320 89
imp 33321 89
imp 28398 33322
imp 33323 89
imp 33324 89
all 33325
imp 33326 89
imp 30399 2999
imp 33328 89
imp 33329 89
all 33330
imp 33331 89
imp 2796 28371
imp 28365 33333
imp 33334 89
imp 33332 33335
imp 33336 89
imp 33337 89
imp 3861 33338
imp 33339 89
imp 33340 89
imp 30383 33341
imp 33342 89
imp 33343 89
all 33344
imp 33345 89
imp 33346 3879
imp 33327 33347
imp 33308 33348
all 33349
all 33350
all 33351
imp 1268 33352
imp 2261 33353
all 33354
spec 3889 127 5378
spec 33355 17 33356
spec 33297 51 33357
mp 1085 33358 5378
mp 1086 33359 5378
spec 33235 127 33360
spec 33160 5 33361
spec 33105 1 33362
spec 3924 127 5378
mp 33055 33363 33364
mp 3949 33365 5378
mp 3177 33366 5378
intro 33367
intro 33368
gen 33369
gen 33370
intro 33371
intro 33372
gen 33373
gen 33374
mp 3959 33028 33375
intro 33376
imp 3894 1866
all 33378
all 33379
imp 33380 3913
imp 33381 89
imp 33382 89
imp 262 33383
imp 33384 89
imp 33385 89
all 33386
imp 33387 89
imp 33388 89
all 33389
imp 33390 89
spec 56 1 5378
* 127 142
s 33393
+ 33394 1
= 33395 3899
imp 33396 89
all 33397
imp 33398 89
+ 3904 33393
= 17 33400
imp 33401 89
all 33402
imp 33403 89
imp 33404 89
imp 33399 33405
imp 33406 89
imp 33407 89
imp 33380 33408
imp 33409 89
imp 33410 89
imp 262 33411
imp 33412 89
imp 33413 89
all 33414
imp 33415 89
imp 33416 89
all 33417
imp 33418 89
imp 1880 33419
spec 1015 1 5378
spec 1014 0 33421
spec 33420 51 33422
spec 934 1 5378
mp 934 33423 33424
subst 33391 55 1 33392 33425
gen 33426
mp 3925 33377 33427
intro 33428
+ 5 142
= 17 33430
imp 29751 1130
= 3838 0
imp 33433 1130
imp 1757 29768
all 33435
all 33436
imp 33437 2084
imp 33438 89
imp 33439 89
imp 262 33440
imp 33441 89
imp 33442 89
all 33443
imp 33444 89
imp 33445 89
all 33446
imp 33447 89
= 64 24649
imp 33449 89
imp 33448 33450
imp 33451 89
imp 33452 89
all 33453
imp 33454 89
imp 33433 89
imp 33456 29792
imp 28132 33457
imp 33458 89
imp 33455 33459
imp 33460 89
imp 33461 89
imp 33434 33462
imp 33463 89
imp 33464 89
imp 33432 33465
imp 33466 89
imp 33467 89
all 33468
imp 33469 89
= 24649 0
imp 33471 1021
= 64 24689
imp 33473 89
imp 30272 33474
imp 33475 89
imp 33476 89
all 33477
imp 33478 89
imp 33471 89
imp 33480 28192
imp 28187 33481
imp 33482 89
imp 33479 33483
imp 33484 89
imp 33485 89
imp 33472 33486
imp 33487 89
imp 33488 89
imp 30258 33489
imp 33490 89
imp 33491 89
all 33492
imp 33493 89
+ 17 450
= 1 33495
imp 33494 33496
= 33430 0
imp 2801 33498
imp 3836 33498
+ 605 1418
= 184 33501
imp 33502 89
all 33503
imp 33504 89
imp 33505 2819
all 33506
all 33507
+ 450 776
s 33509
* 33510 5
s 33511
= 751 33512
imp 33513 89
all 33514
imp 33515 89
* 1 33512
+ 33517 127
= 17 33518
imp 33519 89
all 33520
imp 33521 89
imp 33522 89
imp 33516 33523
imp 33524 89
imp 33525 89
imp 33508 33526
imp 33527 89
imp 33528 89
imp 262 33529
imp 33530 89
imp 33531 89
all 33532
imp 33533 89
imp 33534 89
all 33535
imp 33536 89
imp 33537 3840
imp 33538 89
imp 33539 89
all 33540
imp 33541 89
imp 33542 3849
imp 33543 89
imp 33544 89
imp 33500 33545
imp 33546 89
imp 33547 89
imp 33499 33548
imp 33549 89
= 33495 0
imp 29751 33551
imp 33433 33551
+ 776 1527
= 184 33554
imp 33555 89
all 33556
imp 33557 89
imp 33558 29768
all 33559
all 33560
+ 598 809
s 33562
* 33563 5
s 33564
= 751 33565
imp 33566 89
all 33567
imp 33568 89
* 1 33565
+ 33570 127
= 17 33571
imp 33572 89
all 33573
imp 33574 89
imp 33575 89
imp 33569 33576
imp 33577 89
imp 33578 89
imp 33561 33579
imp 33580 89
imp 33581 89
imp 262 33582
imp 33583 89
imp 33584 89
all 33585
imp 33586 89
imp 33587 89
all 33588
imp 33589 89
imp 33590 33450
imp 33591 89
imp 33592 89
all 33593
imp 33594 89
imp 33595 33459
imp 33596 89
imp 33597 89
imp 33553 33598
imp 33599 89
imp 33600 89
imp 33552 33601
imp 33602 89
= 24689 0
imp 33604 1021
= 64 24727
imp 33606 89
imp 30399 33607
imp 33608 89
imp 33609 89
all 33610
imp 33611 89
imp 33604 89
imp 33613 28371
imp 28365 33614
imp 33615 89
imp 33612 33616
imp 33617 89
imp 33618 89
imp 33605 33619
imp 33620 89
imp 33621 89
imp 30383 33622
imp 33623 89
imp 33624 89
all 33625
imp 33626 89
+ 127 598
= 1 33628
imp 33627 33629
all 33630
imp 33603 33631
= 24727 0
imp 33633 1021
* 776 1418
= 64 33635
imp 33636 89
imp 30530 33637
imp 33638 89
imp 33639 89
all 33640
imp 33641 89
imp 33633 89
imp 33643 28539
imp 28533 33644
imp 33645 89
imp 33642 33646
imp 33647 89
imp 33648 89
imp 33634 33649
imp 33650 89
imp 33651 89
imp 30514 33652
imp 33653 89
imp 33654 89
all 33655
imp 33656 89
imp 33657 1118
all 33658
imp 33491 33659
all 33660
imp 30399 1076
imp 33662 89
imp 33663 89
all 33664
imp 33665 89
imp 1086 28371
imp 28365 33667
imp 33668 89
imp 33666 33669
imp 33670 89
imp 33671 89
imp 1024 33672
imp 33673 89
imp 33674 89
imp 30383 33675
imp 33676 89
imp 31221 2297
imp 33678 89
imp 33679 89
all 33680
imp 33681 89
imp 2262 28709
imp 28703 33683
imp 33684 89
imp 33682 33685
imp 33686 89
imp 33687 89
imp 2281 33688
imp 33689 89
imp 33690 89
imp 31207 33691
imp 33692 89
imp 33693 89
all 33694
imp 33695 89
imp 33696 1118
all 33697
imp 33677 33698
all 33699
all 33700
spec 2336 598 5378
spec 33701 986 33702
spec 33661 33430 33703
spec 33632 1 33704
= 5058 1762
imp 33706 89
all 33707
imp 33708 89
+ 1767 598
= 17 33710
imp 33711 89
all 33712
imp 33713 89
imp 33714 89
imp 33709 33715
imp 33716 89
imp 33717 89
imp 2239 33718
imp 33719 89
imp 33720 89
imp 262 33721
imp 33722 89
imp 33723 89
all 33724
imp 33725 89
imp 33726 89
all 33727
imp 33728 89
imp 5005 1023
= 2136 605
imp 33731 89
imp 29782 33732
imp 33733 89
imp 33734 89
all 33735
imp 33736 89
= 26923 17
imp 33738 89
all 33739
imp 33740 89
imp 33741 89
imp 15137 33742
imp 28132 33743
imp 33744 89
imp 33737 33745
imp 33746 89
imp 33747 89
imp 33730 33748
imp 33749 89
imp 33750 89
imp 29752 33751
imp 33752 89
* 1 598
= 33754 0
imp 33755 33551
= 2136 953
imp 33757 89
imp 33590 33758
imp 33759 89
imp 33760 89
all 33761
imp 33762 89
imp 33755 89
imp 33764 33742
imp 28132 33765
imp 33766 89
imp 33763 33767
imp 33768 89
imp 33769 89
imp 33756 33770
imp 33771 89
imp 33772 89
imp 33552 33773
imp 33774 89
imp 4011 33775
imp 33753 33776
imp 15137 33777
imp 28132 33778
imp 4980 1130
= 1895 776
imp 33781 89
imp 29923 33782
imp 33783 89
imp 33784 89
all 33785
imp 33786 89
= 27410 127
imp 33788 89
all 33789
imp 33790 89
imp 33791 89
imp 16097 33792
imp 28187 33793
imp 33794 89
imp 33787 33795
imp 33796 89
imp 33797 89
imp 33780 33798
imp 33799 89
imp 33800 89
imp 29909 33801
imp 33802 89
imp 769 29768
all 33804
all 33805
imp 33806 847
imp 33807 89
imp 33808 89
imp 262 33809
imp 33810 89
imp 33811 89
all 33812
imp 33813 89
imp 33814 89
all 33815
imp 33816 89
imp 28147 3741
= 26794 0
imp 33819 3741
imp 3750 28164
all 33821
all 33822
imp 33823 3771
imp 33824 89
imp 33825 89
imp 262 33826
imp 33827 89
imp 33828 89
all 33829
imp 33830 89
imp 33831 89
all 33832
imp 33833 89
= 1895 1132
imp 33835 89
imp 33834 33836
imp 33837 89
imp 33838 89
all 33839
imp 33840 89
imp 33819 89
imp 33842 33792
imp 28187 33843
imp 33844 89
imp 33841 33845
imp 33846 89
imp 33847 89
imp 33820 33848
imp 33849 89
imp 33850 89
imp 33818 33851
imp 33852 89
imp 33817 33853
imp 33803 33854
imp 16097 33855
imp 28187 33856
all 33857
imp 6842 89
imp 6842 1410
= 1895 809
imp 33861 89
imp 30190 33862
imp 33863 89
imp 33864 89
all 33865
imp 33866 89
= 28366 127
imp 33868 89
all 33869
imp 33870 89
imp 33871 89
imp 33859 33872
imp 28365 33873
imp 33874 89
imp 33867 33875
imp 33876 89
imp 33877 89
imp 33860 33878
imp 33879 89
imp 33880 89
imp 30176 33881
imp 33882 89
imp 769 28164
all 33884
all 33885
imp 33886 847
imp 33887 89
imp 33888 89
imp 262 33889
imp 33890 89
imp 33891 89
all 33892
imp 33893 89
imp 33894 89
all 33895
imp 33896 89
= 27694 0
imp 28325 33898
= 27298 0
imp 33900 33898
+ 1418 605
= 184 33902
imp 33903 89
all 33904
imp 33905 89
imp 33906 28342
all 33907
all 33908
+ 776 450
s 33910
* 33911 5
s 33912
= 751 33913
imp 33914 89
all 33915
imp 33916 89
* 1 33913
+ 33918 127
= 17 33919
imp 33920 89
all 33921
imp 33922 89
imp 33923 89
imp 33917 33924
imp 33925 89
imp 33926 89
imp 33909 33927
imp 33928 89
imp 33929 89
imp 262 33930
imp 33931 89
imp 33932 89
all 33933
imp 33934 89
imp 33935 89
all 33936
imp 33937 89
= 1895 1029
imp 33939 89
imp 33938 33940
imp 33941 89
imp 33942 89
all 33943
imp 33944 89
imp 33900 89
imp 33946 33872
imp 28365 33947
imp 33948 89
imp 33945 33949
imp 33950 89
imp 33951 89
imp 33901 33952
imp 33953 89
imp 33954 89
imp 33899 33955
imp 33956 89
imp 33897 33957
imp 33883 33958
imp 33859 33959
imp 28365 33960
all 33961
all 33962
imp 4783 89
imp 4783 1130
= 1895 1418
imp 33966 89
imp 28524 33967
imp 33968 89
imp 33969 89
all 33970
imp 33971 89
= 28534 127
imp 33973 89
all 33974
imp 33975 89
imp 33976 89
imp 33964 33977
imp 28533 33978
imp 33979 89
imp 33972 33980
imp 33981 89
imp 33982 89
imp 33965 33983
imp 33984 89
imp 33985 89
imp 28494 33986
imp 33987 89
imp 769 28342
all 33989
all 33990
imp 33991 847
imp 33992 89
imp 33993 89
imp 262 33994
imp 33995 89
imp 33996 89
all 33997
imp 33998 89
imp 33999 89
all 34000
imp 34001 89
imp 28493 3741
* 1 809
= 34004 0
imp 34005 3741
imp 3750 28510
all 34007
all 34008
imp 34009 3771
imp 34010 89
imp 34011 89
imp 262 34012
imp 34013 89
imp 34014 89
all 34015
imp 34016 89
imp 34017 89
all 34018
imp 34019 89
= 1895 2031
imp 34021 89
imp 34020 34022
imp 34023 89
imp 34024 89
all 34025
imp 34026 89
imp 34005 89
imp 34028 33977
imp 28533 34029
imp 34030 89
imp 34027 34031
imp 34032 89
imp 34033 89
imp 34006 34034
imp 34035 89
imp 34036 89
imp 34003 34037
imp 34038 89
imp 34002 34039
imp 33988 34040
imp 33964 34041
imp 28533 34042
all 34043
all 34044
all 34045
imp 28694 2252
imp 34047 89
imp 34048 89
all 34049
imp 34050 89
= 28704 127
imp 34052 89
all 34053
imp 34054 89
imp 34055 89
imp 2262 34056
imp 28703 34057
imp 34058 89
imp 34051 34059
imp 34060 89
imp 34061 89
imp 2220 34062
imp 34063 89
imp 34064 89
imp 28664 34065
imp 34066 89
imp 769 28510
all 34068
all 34069
imp 34070 847
imp 34071 89
imp 34072 89
imp 262 34073
imp 34074 89
imp 34075 89
all 34076
imp 34077 89
imp 34078 89
all 34079
imp 34080 89
imp 28663 3741
imp 3750 28680
all 34083
all 34084
imp 34085 3771
imp 34086 89
imp 34087 89
imp 262 34088
imp 34089 89
imp 34090 89
all 34091
imp 34092 89
imp 34093 89
all 34094
imp 34095 89
imp 34096 3784
imp 34097 89
imp 34098 89
all 34099
imp 34100 89
imp 3790 34056
imp 28703 34102
imp 34103 89
imp 34101 34104
imp 34105 89
imp 34106 89
imp 3745 34107
imp 34108 89
imp 34109 89
imp 34082 34110
imp 34111 89
imp 34081 34112
imp 34067 34113
imp 2262 34114
imp 28703 34115
all 34116
all 34117
all 34118
all 34119
spec 3810 598 5378
spec 34120 450 34121
spec 34046 5 34122
spec 33963 1 34123
spec 33858 142 34124
spec 33779 127 34125
mp 2783 34126 5378
mp 2796 34127 5378
mp 3874 34128 5378
mp 33729 34129 5378
mp 33550 33705 34130
spec 33497 17 34131
mp 33470 34132 5378
mp 33431 5378 34133
intro 34134
gen 34135
mp 3876 5378 34136
intro 34137
dne 34138
intro 34139
intro 34140
intro 34141
gen 34142
gen 34143
gen 34144
intro 34145
intro 34146
gen 34147
gen 34148
gen 34149
mp 3890 33429 34150
intro 34151
= 148 0
imp 2801 34153
= 905 0
imp 34155 34153
+ 1418 776
= 184 34157
imp 34158 89
all 34159
imp 34160 89
imp 34161 2819
all 34162
all 34163
s 1938
* 34165 5
s 34166
= 751 34167
imp 34168 89
all 34169
imp 34170 89
* 1 34167
+ 34172 127
= 17 34173
imp 34174 89
all 34175
imp 34176 89
imp 34177 89
imp 34171 34178
imp 34179 89
imp 34180 89
imp 34164 34181
imp 34182 89
imp 34183 89
imp 262 34184
imp 34185 89
imp 34186 89
all 34187
imp 34188 89
imp 34189 89
all 34190
imp 34191 89
= 3743 32660
imp 34193 89
imp 34192 34194
imp 34195 89
imp 34196 89
all 34197
imp 34198 89
imp 34155 89
= 2841 142
imp 34201 89
all 34202
imp 34203 89
imp 34204 89
imp 34200 34205
imp 2783 34206
imp 34207 89
imp 34199 34208
imp 34209 89
imp 34210 89
imp 34156 34211
imp 34212 89
imp 34213 89
imp 34154 34214
imp 34215 89
= 247 51
imp 34217 89
all 34218
imp 34219 89
spec 196 51 5378
= 4337 5
imp 34222 89
all 34223
imp 34224 89
imp 34225 4087
imp 28132 34226
imp 123 4087
imp 1115 34228
all 34229
spec 140 246 5378
spec 34230 598 34231
spec 34227 51 34232
mp 2783 34233 5378
mp 2801 34234 5378
mp 34220 34221 34235
intro 34236
dne 34237
intro 34238
mp 34154 5378 34239
= 0 905
= 317 32660
imp 34242 89
all 34243
imp 34244 89
spec 15439 905 15440
= 317 163
imp 34247 89
all 34248
imp 34249 89
imp 330 34250
imp 579 34251
spec 337 5 5378
spec 34252 450 34253
imp 2284 1387
imp 34255 89
imp 34256 89
imp 262 34257
imp 34258 89
imp 34259 89
all 34260
imp 34261 89
imp 34262 89
all 34263
imp 34264 89
imp 2873 330
imp 33817 330
all 34267
spec 3725 598 5378
mp 2783 29335 5378
mp 26522 34269 34270
spec 34268 17 34271
spec 34266 5 34272
mp 34265 34273 5378
mp 326 34254 34274
= 0 450
imp 34276 89
= 2 598
imp 34278 89
all 34279
imp 34280 89
spec 27830 450 27831
spec 112 450 5378
mp 34281 34282 34283
subst 206 0 450 5378 27836
mp 2795 5378 34285
intro 34286
mp 34277 34284 34287
mp 28059 34275 34288
mp 34245 34246 34289
= 1 32660
refl 905
law 34292
subst 34291 905 0 5378 34293
mp 34241 34290 34294
intro 34295
mp 34155 34296 5378
intro 34297
dne 34298
intro 34299
mp 34156 5378 34300
= 33395 3757
imp 34302 89
all 34303
imp 34304 89
+ 3762 33393
= 17 34306
imp 34307 89
all 34308
imp 34309 89
imp 34310 89
imp 34305 34311
imp 34312 89
imp 34313 89
imp 3753 34314
imp 34315 89
imp 34316 89
imp 262 34317
imp 34318 89
imp 34319 89
all 34320
imp 34321 89
imp 34322 89
all 34323
imp 34324 89
* 64 127
= 34326 905
imp 34327 89
imp 34325 34328
imp 34329 89
spec 34197 64 5378
s 2577
+ 34332 1
= 34333 34167
imp 34334 89
all 34335
imp 34336 89
+ 34172 2577
= 17 34338
imp 34339 89
all 34340
imp 34341 89
imp 34342 89
imp 34337 34343
imp 34344 89
imp 34345 89
imp 34164 34346
imp 34347 89
imp 34348 89
imp 262 34349
imp 34350 89
imp 34351 89
all 34352
imp 34353 89
imp 34354 89
all 34355
imp 34356 89
imp 2873 34357
+ 1527 598
= 184 34359
imp 34360 89
all 34361
imp 34362 89
imp 34363 29768
all 34364
all 34365
+ 809 142
s 34367
* 34368 5
s 34369
= 1948 34370
imp 34371 89
all 34372
imp 34373 89
* 1 34370
+ 34375 1946
= 17 34376
imp 34377 89
all 34378
imp 34379 89
imp 34380 89
imp 34374 34381
imp 34382 89
imp 34383 89
imp 34366 34384
imp 34385 89
imp 34386 89
imp 262 34387
imp 34388 89
imp 34389 89
all 34390
imp 34391 89
imp 34392 89
all 34393
imp 34394 89
imp 33817 34395
all 34396
+ 1466 598
= 184 34398
imp 34399 89
all 34400
imp 34401 89
imp 34402 28164
all 34403
all 34404
+ 1418 142
s 34406
* 34407 5
s 34408
= 1948 34409
imp 34410 89
all 34411
imp 34412 89
* 1 34409
+ 34414 1946
= 17 34415
imp 34416 89
all 34417
imp 34418 89
imp 34419 89
imp 34413 34420
imp 34421 89
imp 34422 89
imp 34405 34423
imp 34424 89
imp 34425 89
imp 262 34426
imp 34427 89
imp 34428 89
all 34429
imp 34430 89
imp 34431 89
all 34432
imp 34433 89
imp 33897 34434
all 34435
all 34436
imp 4011 34437
imp 1942 28342
all 34439
all 34440
imp 34441 1966
imp 34442 89
imp 34443 89
imp 262 34444
imp 34445 89
imp 34446 89
all 34447
imp 34448 89
imp 34449 89
all 34450
imp 34451 89
imp 34002 34452
all 34453
all 34454
imp 33817 34455
all 34456
spec 1983 598 5378
spec 34457 142 34458
spec 34438 1 34459
mp 2250 34460 5378
spec 34397 17 34461
spec 34358 5 34462
mp 34265 34463 5378
mp 34325 5378 34464
* 5 17
* 34466 142
= 34467 1
* 5 1895
* 5 142
* 17 34470
= 34471 70
refl 34469
law 34473
subst 34472 1895 450 5378 34474
* 5 127
* 1 34476
= 1 34471
= 34471 1
* 34466 1
* 5 70
= 34480 34481
spec 86 1 5378
spec 85 5 34483
spec 34482 127 34484
* 59 127
* 69 142
= 34487 3743
= 70 2136
spec 66 5 5378
spec 34489 1 34490
refl 34486
law 34492
subst 34488 59 64 34491 34493
= 1 34487
* 163 1
* 127 59
= 34496 34497
all 34498
spec 86 5 5378
spec 34499 1 34500
spec 84 127 34501
subst 34495 34486 34469 34502 34493
subst 34479 34486 34326 34494 34503
subst 34479 34326 34477 34485 34504
subst 34478 34469 34477 34505 34474
subst 34468 34477 34469 34506 34485
subst 34468 34469 905 34475 34507
mp 34327 34465 34508
intro 34509
mp 34330 34331 34510
intro 34511
mp 34199 5378 34512
imp 2795 1410
= 3743 598
imp 34515 89
imp 4011 34516
imp 34517 89
imp 34518 89
all 34519
imp 34520 89
imp 2796 34205
imp 2783 34522
imp 34523 89
imp 34521 34524
imp 34525 89
imp 34526 89
imp 34514 34527
imp 34528 89
imp 34529 89
imp 3997 34530
imp 34531 89
imp 29751 2795
imp 5005 2795
imp 1531 29768
all 34535
all 34536
imp 34537 6085
imp 34538 89
imp 34539 89
imp 262 34540
imp 34541 89
imp 34542 89
all 34543
imp 34544 89
imp 34545 89
all 34546
imp 34547 89
imp 34548 15131
imp 34549 89
imp 34550 89
all 34551
imp 34552 89
imp 34553 33219
imp 34554 89
imp 34555 89
imp 34534 34556
imp 34557 89
imp 34558 89
imp 34533 34559
imp 34560 89
imp 34561 33218
imp 33286 33277
all 34563
imp 33677 33668
all 34565
all 34566
spec 2176 598 5378
spec 34567 450 34568
spec 34564 142 34569
spec 34562 127 34570
mp 34532 34571 5378
mp 2783 34572 5378
mp 2796 34573 5378
intro 34574
intro 34575
mp 34207 34513 34576
intro 34577
mp 34210 34301 34578
intro 34579
mp 34213 34240 34580
intro 34581
intro 34582
mp 2251 5378 5378
intro 34584
intro 34585
mp 2253 5378 34586
intro 34587
dne 34588
mp 2251 34583 34589
intro 34590
mp 2250 5378 5378
intro 34592
intro 34593
mp 2253 5378 34594
intro 34595
dne 34596
mp 2250 34591 34597
intro 34598
mp 2254 34599 5378
mp 34216 5378 34600
intro 34601
gen 34602
mp 2256 5378 34603
intro 34604
dne 34605
intro 34606
mp 2270 5378 5378
intro 34608
intro 34609
mp 2272 5378 34610
intro 34611
dne 34612
mp 2270 34607 34613
intro 34614
mp 2257 5378 5378
intro 34616
intro 34617
mp 2272 5378 34618
intro 34619
dne 34620
mp 2257 34615 34621
intro 34622
mp 2273 5378 5378
intro 34624
intro 34625
mp 2275 5378 34626
intro 34627
dne 34628
mp 2273 34623 34629
intro 34630
mp 2220 5378 5378
intro 34632
intro 34633
mp 2275 5378 34634
intro 34635
dne 34636
mp 2220 34631 34637
intro 34638
mp 2276 5378 5378
intro 34640
intro 34641
mp 2278 5378 34642
intro 34643
dne 34644
mp 2276 34639 34645
intro 34646
mp 2219 5378 5378
intro 34648
intro 34649
mp 2278 5378 34650
intro 34651
dne 34652
mp 2219 34647 34653
intro 34654
mp 2279 34655 5378
intro 34656
intro 34657
intro 34658
intro 34659
gen 34660
gen 34661
gen 34662
gen 34663
gen 34664
gen 34665
mp 3811 34152 34666
intro 34667
imp 1894 330
all 34669
imp 3723 34670
all 34671
imp 1880 330
all 34673
ind 3723
imp 266 968
all 34676
all 34677
imp 34678 1312
imp 34679 89
imp 34680 89
imp 262 34681
imp 34682 89
imp 34683 89
all 34684
imp 34685 89
imp 34686 89
all 34687
imp 34688 89
imp 34689 1116
spec 1882 5 5378
spec 34690 1 34691
mp 1880 34692 5378
subst 4088 1 51 34693 16211
spec 107 51 5378
subst 330 51 1 34694 34695
intro 34696
gen 34697
mp 34674 34675 34698
= 184 1404
imp 34700 89
all 34701
imp 34702 89
imp 34703 1147
all 34704
all 34705
s 649
* 34707 5
s 34708
= 751 34709
imp 34710 89
all 34711
imp 34712 89
* 1 34709
+ 34714 127
= 17 34715
imp 34716 89
all 34717
imp 34718 89
imp 34719 89
imp 34713 34720
imp 34721 89
imp 34722 89
imp 34706 34723
imp 34724 89
imp 34725 89
imp 262 34726
imp 34727 89
imp 34728 89
all 34729
imp 34730 89
imp 34731 89
all 34732
imp 34733 89
= 5 3743
imp 34735 89
imp 1260 34736
imp 34737 89
imp 34738 89
all 34739
imp 34740 89
imp 34734 34741
imp 863 1044
all 34743
all 34744
imp 34745 1338
imp 34746 89
imp 34747 89
imp 262 34748
imp 34749 89
imp 34750 89
all 34751
imp 34752 89
imp 34753 89
all 34754
imp 34755 89
* 1 450
= 5 34757
imp 34758 89
imp 2060 34759
imp 34760 89
imp 34761 89
all 34762
imp 34763 89
imp 34756 34764
all 34765
spec 1905 17 5378
spec 34766 5 34767
spec 34742 1 34768
mp 1894 34769 5378
mp 1896 5378 5378
intro 34771
intro 34772
mp 1898 5378 34773
intro 34774
dne 34775
subst 1118 5 1895 34776 17429
spec 337 1 5378
spec 336 127 34778
imp 1260 330
spec 34780 1 5378
mp 1161 5378 5378
intro 34782
intro 34783
mp 1898 5378 34784
intro 34785
dne 34786
mp 1161 34781 34787
mp 330 34779 34788
mp 445 34789 5378
subst 330 1895 5 34777 34790
mp 326 5378 34791
intro 34792
gen 34793
mp 1901 34770 34794
intro 34795
dne 34796
intro 34797
gen 34798
intro 34799
gen 34800
mp 34672 34699 34801
intro 34802
gen 34803
mp 3726 34668 34804
intro 34805
s 6
+ 34807 1
= 34808 127
imp 34809 89
all 34810
imp 34811 89
+ 3587 1570
= 184 34813
imp 34814 89
all 34815
imp 34816 89
imp 34817 301
all 34818
all 34819
+ 3596 859
s 34821
* 34822 5
s 34823
= 751 34824
imp 34825 89
all 34826
imp 34827 89
* 1 34824
+ 34829 127
= 17 34830
imp 34831 89
all 34832
imp 34833 89
imp 34834 89
imp 34828 34835
imp 34836 89
imp 34837 89
imp 34820 34838
imp 34839 89
imp 34840 89
imp 262 34841
imp 34842 89
imp 34843 89
all 34844
imp 34845 89
imp 34846 89
all 34847
imp 34848 89
imp 34849 3648
imp 34850 89
imp 34851 89
all 34852
imp 34853 89
imp 34854 3714
all 34855
all 34856
imp 34812 34857
imp 3718 34858
all 34859
+ 4095 0
= 184 34861
imp 34862 89
all 34863
imp 34864 89
imp 34865 301
all 34866
all 34867
+ 4103 0
s 34869
* 34870 5
s 34871
= 751 34872
imp 34873 89
all 34874
imp 34875 89
* 1 34872
+ 34877 127
= 17 34878
imp 34879 89
all 34880
imp 34881 89
imp 34882 89
imp 34876 34883
imp 34884 89
imp 34885 89
imp 34868 34886
imp 34887 89
imp 34888 89
imp 262 34889
imp 34890 89
imp 34891 89
all 34892
imp 34893 89
imp 34894 89
all 34895
imp 34896 89
imp 34897 3492
imp 34898 89
imp 34899 89
all 34900
imp 34901 89
imp 4131 4173
imp 34903 89
imp 34904 89
all 34905
imp 34906 89
imp 34907 119
imp 34902 34908
all 34909
all 34910
imp 326 34911
ind 3718
imp 3688 4033
imp 34914 89
imp 34915 89
all 34916
imp 34917 89
imp 3713 2592
imp 34918 34919
imp 33448 1262
imp 34921 89
imp 34922 89
all 34923
imp 34924 89
imp 34925 29795
imp 34926 89
imp 34927 89
imp 3252 34928
imp 34929 89
imp 34930 89
imp 33432 34931
imp 34932 89
imp 34933 89
all 34934
imp 34935 89
imp 2794 34936
imp 29808 1023
imp 34938 89
imp 34937 34939
imp 34940 89
imp 34941 89
imp 29735 34942
imp 34943 89
imp 34944 89
all 34945
imp 34946 89
imp 29735 29813
imp 34948 89
imp 34949 89
all 34950
imp 34951 89
imp 34952 119
imp 34947 34953
all 34954
imp 29985 3278
imp 34956 89
imp 34957 89
all 34958
imp 34959 89
imp 29985 3305
imp 34961 89
imp 34962 89
all 34963
imp 34964 89
imp 34965 119
imp 34960 34966
all 34967
all 34968
spec 3315 434 5378
spec 34969 127 34970
spec 34955 5 34971
spec 34920 1 34972
imp 858 4033
imp 34974 89
imp 34975 89
all 34976
imp 34977 89
+ 434 0
+ 2577 0
= 34980 1
= 1 2577
= 1087 3743
spec 66 127 5378
spec 34983 17 34984
refl 434
law 34986
subst 34982 434 2705 34985 34987
+ 2705 0
add0 2705
law 34990
= 34980 17436
refl 34979
law 34993
subst 34992 434 2705 34985 34994
subst 34981 34989 2705 34991 34995
subst 34981 2705 434 34988 34996
subst 34978 34979 434 34997 5378
mp 4136 34973 34998
mp 34907 34999 5378
intro 35000
intro 35001
gen 35002
gen 35003
intro 35004
mp 34912 34913 35005
+ 26284 809
= 184 35007
imp 35008 89
all 35009
imp 35010 89
imp 35011 301
all 35012
all 35013
+ 4095 605
s 35015
* 35016 5
s 35017
= 751 35018
imp 35019 89
all 35020
imp 35021 89
* 1 35018
+ 35023 127
= 17 35024
imp 35025 89
all 35026
imp 35027 89
imp 35028 89
imp 35022 35029
imp 35030 89
imp 35031 89
imp 35014 35032
imp 35033 89
imp 35034 89
imp 262 35035
imp 35036 89
imp 35037 89
all 35038
imp 35039 89
imp 35040 89
all 35041
imp 35042 89
imp 35043 29813
imp 35044 89
imp 35045 89
all 35046
imp 35047 89
imp 35048 89
all 35049
+ 26327 1418
= 184 35051
imp 35052 89
all 35053
imp 35054 89
imp 35055 301
all 35056
all 35057
s 3588
* 35059 5
s 35060
= 751 35061
imp 35062 89
all 35063
imp 35064 89
* 1 35061
+ 35066 127
= 17 35067
imp 35068 89
all 35069
imp 35070 89
imp 35071 89
imp 35065 35072
imp 35073 89
imp 35074 89
imp 35058 35075
imp 35076 89
imp 35077 89
imp 262 35078
imp 35079 89
imp 35080 89
all 35081
imp 35082 89
imp 35083 89
all 35084
imp 35085 89
imp 35086 1289
imp 35087 89
imp 35088 89
all 35089
imp 35090 89
imp 35091 89
all 35092
imp 35093 89
spec 1298 2578 5378
spec 35094 142 35095
+ 4103 649
= 35097 0
imp 35098 1021
= 64 34821
imp 35100 89
imp 29840 35101
imp 35102 89
imp 35103 89
all 35104
imp 35105 89
imp 35098 89
imp 35107 29792
imp 28132 35108
imp 35109 89
imp 35106 35110
imp 35111 89
imp 35112 89
imp 35099 35113
imp 35114 89
imp 35115 89
imp 29824 35116
imp 35117 89
imp 35118 89
all 35119
imp 35120 89
imp 2794 35121
imp 35122 29865
imp 35123 89
imp 35124 89
all 35125
= 34821 0
imp 35127 1021
+ 4095 1404
= 64 35129
imp 35130 89
imp 1161 35131
imp 35132 89
imp 35133 89
all 35134
imp 35135 89
imp 35127 89
imp 35137 1178
imp 1172 35138
imp 35139 89
imp 35136 35140
imp 35141 89
imp 35142 89
imp 35128 35143
imp 35144 89
imp 35145 89
imp 1129 35146
imp 35147 89
imp 35148 89
all 35149
imp 35150 89
imp 1124 35151
imp 35152 1196
imp 35153 89
imp 35154 89
all 35155
imp 35156 89
+ 2898 384
spec 1202 35158 5378
spec 35157 450 35159
= 13 127
imp 35086 29945
imp 35162 89
imp 35163 89
all 35164
imp 35165 89
+ 29991 1527
= 184 35167
imp 35168 89
all 35169
imp 35170 89
imp 35171 301
all 35172
all 35173
s 35007
* 35175 5
s 35176
= 751 35177
imp 35178 89
all 35179
imp 35180 89
* 1 35177
+ 35182 127
= 17 35183
imp 35184 89
all 35185
imp 35186 89
imp 35187 89
imp 35181 35188
imp 35189 89
imp 35190 89
imp 35174 35191
imp 35192 89
imp 35193 89
imp 262 35194
imp 35195 89
imp 35196 89
all 35197
imp 35198 89
imp 35199 89
all 35200
imp 35201 89
imp 35202 30212
imp 35203 89
imp 35204 89
all 35205
imp 35206 89
imp 30026 28434
imp 35208 89
imp 35209 89
all 35210
imp 35211 89
imp 35212 2592
imp 35207 35213
+ 30077 1466
= 184 35215
imp 35216 89
all 35217
imp 35218 89
imp 35219 301
all 35220
all 35221
s 35051
* 35223 5
s 35224
= 751 35225
imp 35226 89
all 35227
imp 35228 89
* 1 35225
+ 35230 127
= 17 35231
imp 35232 89
all 35233
imp 35234 89
imp 35235 89
imp 35229 35236
imp 35237 89
imp 35238 89
imp 35222 35239
imp 35240 89
imp 35241 89
imp 262 35242
imp 35243 89
imp 35244 89
all 35245
imp 35246 89
imp 35247 89
all 35248
imp 35249 89
imp 35250 28560
imp 35251 89
imp 35252 89
all 35253
imp 35254 89
imp 31563 119
imp 35255 35256
all 35257
= 1428 605
imp 35259 89
all 35260
imp 35261 89
= 1428 649
imp 35263 89
all 35264
imp 35265 89
= 5058 859
imp 35267 89
all 35268
imp 35269 89
= 5058 5
imp 35271 89
all 35272
imp 35273 89
imp 35274 35274
imp 35270 35275
= 1405 17
imp 35277 89
all 35278
imp 35279 89
= 1405 5
imp 35281 89
all 35282
imp 35283 89
imp 123 35284
imp 35280 35285
all 35286
spec 140 647 5378
spec 35287 647 35288
spec 35276 598 35289
spec 107 647 5378
mp 35266 35290 35291
+ 34707 1
= 35293 605
imp 35294 89
all 35295
imp 35296 89
= 1428 34707
imp 35298 89
all 35299
imp 35300 89
= 5058 29543
imp 35302 89
all 35303
imp 35304 89
+ 29543 1
= 35306 5
imp 35307 89
all 35308
imp 35309 89
imp 35310 35274
imp 35305 35311
spec 35287 870 35288
spec 35312 598 35313
spec 117 647 5378
mp 35301 35314 35315
mp 35297 35316 5378
mp 35262 35292 35317
mp 35262 5378 35318
spec 35258 5 35319
spec 35214 17 35320
mp 35166 35321 5378
mp 29990 35322 5378
subst 1118 5 17 35323 17429
= 128 127
imp 30272 35131
imp 35326 89
imp 35327 89
all 35328
imp 35329 89
imp 35137 28192
imp 28187 35331
imp 35332 89
imp 35330 35333
imp 35334 89
imp 35335 89
imp 35128 35336
imp 35337 89
imp 35338 89
imp 30258 35339
imp 35340 89
imp 35341 89
all 35342
imp 35343 89
imp 28143 35344
imp 35345 30294
imp 35346 89
imp 35347 206
= 317 649
imp 35349 89
all 35350
imp 35351 89
+ 4095 17
= 35353 0
imp 35354 1021
+ 3587 127
= 64 35356
imp 35357 89
imp 30399 35358
imp 35359 89
imp 35360 89
all 35361
imp 35362 89
imp 35354 89
imp 35364 28371
imp 28365 35365
imp 35366 89
imp 35363 35367
imp 35368 89
imp 35369 89
imp 35355 35370
imp 35371 89
imp 35372 89
imp 30383 35373
imp 35374 89
imp 35375 89
all 35376
imp 35377 89
imp 28321 35378
imp 35379 30424
imp 35380 89
imp 35381 206
all 35382
imp 26526 35383
imp 330 35384
* 1418 127
+ 35386 17
= 35387 0
imp 35388 1021
* 1527 142
+ 35390 127
= 64 35391
imp 35392 89
imp 30530 35393
imp 35394 89
imp 35395 89
all 35396
imp 35397 89
imp 35388 89
imp 35399 28539
imp 28533 35400
imp 35401 89
imp 35398 35402
imp 35403 89
imp 35404 89
imp 35389 35405
imp 35406 89
imp 35407 89
imp 30514 35408
imp 35409 89
imp 35410 89
all 35411
imp 35412 89
imp 28489 35413
imp 35414 30555
imp 35415 89
imp 35416 206
all 35417
imp 26116 35418
imp 330 35419
all 35420
spec 3585 598 5378
spec 35421 450 35422
spec 35385 647 35423
spec 321 142 5378
mp 35352 35424 35425
mp 35297 35426 5378
spec 35348 1 35427
mp 35124 35428 5378
subst 4088 1 0 35429 16211
subst 35325 0 1 35430 32835
subst 35161 17 5 35324 35431
+ 4103 450
s 35433
= 35434 0
imp 35435 1021
= 64 3598
imp 35437 89
imp 29840 35438
imp 35439 89
imp 35440 89
all 35441
imp 35442 89
imp 35435 89
imp 35444 29792
imp 28132 35445
imp 35446 89
imp 35443 35447
imp 35448 89
imp 35449 89
imp 35436 35450
imp 35451 89
imp 35452 89
imp 29824 35453
imp 35454 89
imp 35455 89
all 35456
imp 35457 89
imp 2794 35458
imp 35459 29865
imp 35460 89
= 184 35223
imp 35462 89
all 35463
imp 35464 89
imp 35465 301
all 35466
all 35467
s 35059
* 35469 5
s 35470
= 751 35471
imp 35472 89
all 35473
imp 35474 89
* 1 35471
+ 35476 127
= 17 35477
imp 35478 89
all 35479
imp 35480 89
imp 35481 89
imp 35475 35482
imp 35483 89
imp 35484 89
imp 35468 35485
imp 35486 89
imp 35487 89
imp 262 35488
imp 35489 89
imp 35490 89
all 35491
imp 35492 89
imp 35493 89
all 35494
imp 35495 89
imp 35496 28862
imp 35497 89
imp 35498 89
all 35499
imp 35500 89
s 35167
= 184 35502
imp 35503 89
all 35504
imp 35505 89
imp 35506 301
all 35507
all 35508
s 35175
* 35510 5
s 35511
= 751 35512
imp 35513 89
all 35514
imp 35515 89
* 1 35512
+ 35517 127
= 17 35518
imp 35519 89
all 35520
imp 35521 89
imp 35522 89
imp 35516 35523
imp 35524 89
imp 35525 89
imp 35509 35526
imp 35527 89
imp 35528 89
imp 262 35529
imp 35530 89
imp 35531 89
all 35532
imp 35533 89
imp 35534 89
all 35535
imp 35536 89
imp 35537 28941
imp 35538 89
imp 35539 89
all 35540
imp 35541 89
= 3598 0
imp 35543 1021
= 64 35016
imp 35545 89
imp 30272 35546
imp 35547 89
imp 35548 89
all 35549
imp 35550 89
imp 35543 89
imp 35552 28192
imp 28187 35553
imp 35554 89
imp 35551 35555
imp 35556 89
imp 35557 89
imp 35544 35558
imp 35559 89
imp 35560 89
imp 30258 35561
imp 35562 89
imp 35563 89
all 35564
imp 35565 89
imp 28143 35566
imp 35567 30294
imp 35568 89
imp 35569 30297
imp 35542 35570
imp 35207 35571
imp 35250 30337
imp 35573 89
imp 35574 89
all 35575
imp 35576 89
s 35215
= 184 35578
imp 35579 89
all 35580
imp 35581 89
imp 35582 301
all 35583
all 35584
s 35223
* 35586 5
s 35587
= 751 35588
imp 35589 89
all 35590
imp 35591 89
* 1 35588
+ 35593 127
= 17 35594
imp 35595 89
all 35596
imp 35597 89
imp 35598 89
imp 35592 35599
imp 35600 89
imp 35601 89
imp 35585 35602
imp 35603 89
imp 35604 89
imp 262 35605
imp 35606 89
imp 35607 89
all 35608
imp 35609 89
imp 35610 89
all 35611
imp 35612 89
imp 35613 28560
imp 35614 89
imp 35615 89
all 35616
imp 35617 89
= 35016 0
imp 35619 1021
= 64 35059
imp 35621 89
imp 30399 35622
imp 35623 89
imp 35624 89
all 35625
imp 35626 89
imp 35619 89
imp 35628 28371
imp 28365 35629
imp 35630 89
imp 35627 35631
imp 35632 89
imp 35633 89
imp 35620 35634
imp 35635 89
imp 35636 89
imp 30383 35637
imp 35638 89
imp 35639 89
all 35640
imp 35641 89
imp 28321 35642
imp 35643 30424
imp 35644 89
imp 35645 30427
imp 35618 35646
imp 35577 35647
all 35648
+ 31077 1429
= 184 35650
imp 35651 89
all 35652
imp 35653 89
imp 35654 301
all 35655
all 35656
* 35502 5
s 35658
= 751 35659
imp 35660 89
all 35661
imp 35662 89
* 1 35659
+ 35664 127
= 17 35665
imp 35666 89
all 35667
imp 35668 89
imp 35669 89
imp 35663 35670
imp 35671 89
imp 35672 89
imp 35657 35673
imp 35674 89
imp 35675 89
imp 262 35676
imp 35677 89
imp 35678 89
all 35679
imp 35680 89
imp 35681 89
all 35682
imp 35683 89
imp 35684 30468
imp 35685 89
imp 35686 89
all 35687
imp 35688 89
s 35650
= 184 35690
imp 35691 89
all 35692
imp 35693 89
imp 35694 301
all 35695
all 35696
s 35502
* 35698 5
s 35699
= 751 35700
imp 35701 89
all 35702
imp 35703 89
* 1 35700
+ 35705 127
= 17 35706
imp 35707 89
all 35708
imp 35709 89
imp 35710 89
imp 35704 35711
imp 35712 89
imp 35713 89
imp 35697 35714
imp 35715 89
imp 35716 89
imp 262 35717
imp 35718 89
imp 35719 89
all 35720
imp 35721 89
imp 35722 89
all 35723
imp 35724 89
imp 35725 28730
imp 35726 89
imp 35727 89
all 35728
imp 35729 89
= 35059 0
imp 35731 1021
= 64 35175
imp 35733 89
imp 30530 35734
imp 35735 89
imp 35736 89
all 35737
imp 35738 89
imp 35731 89
imp 35740 28539
imp 28533 35741
imp 35742 89
imp 35739 35743
imp 35744 89
imp 35745 89
imp 35732 35746
imp 35747 89
imp 35748 89
imp 30514 35749
imp 35750 89
imp 35751 89
all 35752
imp 35753 89
imp 28489 35754
imp 35755 30555
imp 35756 89
imp 35757 3527
imp 35730 35758
imp 35689 35759
all 35760
all 35761
+ 31615 1458
= 184 35763
imp 35764 89
all 35765
imp 35766 89
imp 35767 301
all 35768
all 35769
* 35578 5
s 35771
= 751 35772
imp 35773 89
all 35774
imp 35775 89
* 1 35772
+ 35777 127
= 17 35778
imp 35779 89
all 35780
imp 35781 89
imp 35782 89
imp 35776 35783
imp 35784 89
imp 35785 89
imp 35770 35786
imp 35787 89
imp 35788 89
imp 262 35789
imp 35790 89
imp 35791 89
all 35792
imp 35793 89
imp 35794 89
all 35795
imp 35796 89
imp 35797 3429
imp 35798 89
imp 35799 89
all 35800
imp 35801 89
s 35763
= 184 35803
imp 35804 89
all 35805
imp 35806 89
imp 35807 301
all 35808
all 35809
s 35578
* 35811 5
s 35812
= 751 35813
imp 35814 89
all 35815
imp 35816 89
* 1 35813
+ 35818 127
= 17 35819
imp 35820 89
all 35821
imp 35822 89
imp 35823 89
imp 35817 35824
imp 35825 89
imp 35826 89
imp 35810 35827
imp 35828 89
imp 35829 89
imp 262 35830
imp 35831 89
imp 35832 89
all 35833
imp 35834 89
imp 35835 89
all 35836
imp 35837 89
imp 35838 3492
imp 35839 89
imp 35840 89
all 35841
imp 35842 89
= 35175 0
imp 35844 1021
= 64 35223
imp 35846 89
imp 2060 35847
imp 35848 89
imp 35849 89
all 35850
imp 35851 89
imp 35844 89
imp 35853 2068
imp 2030 35854
imp 35855 89
imp 35852 35856
imp 35857 89
imp 35858 89
imp 35845 35859
imp 35860 89
imp 35861 89
imp 3161 35862
imp 35863 89
imp 35864 89
all 35865
imp 35866 89
imp 3250 35867
imp 35868 3524
imp 35869 89
imp 35870 3527
imp 35843 35871
imp 35802 35872
all 35873
all 35874
all 35875
+ 2938 142
spec 3534 35877 5378
spec 35876 598 35878
spec 35762 5 35879
spec 35649 127 35880
spec 35572 1 35881
mp 35166 35882 5378
+ 2938 647
s 35877
= 35097 1
+ 142 26711
+ 51 35887
= 1 35434
= 35434 1
+ 35887 51
+ 450 26720
+ 35892 51
= 35893 1
+ 51 26711
+ 142 35895
spec 32140 26711 32141
+ 26711 51
+ 142 35898
+ 26720 51
+ 450 35900
= 35901 1620
spec 26750 51 26751
refl 35899
law 35904
subst 35902 35898 35895 35903 35905
+ 35892 1
+ 450 26748
= 35907 35908
spec 27283 26711 27284
spec 35909 51 35910
subst 35894 35899 35896 35906 35911
subst 35894 35896 35888 35897 35912
s 35887
= 1 35893
+ 35887 0
s 35916
+ 35892 0
s 35918
= 35919 208
add0 35887
law 35921
refl 35917
law 35923
subst 35920 35916 35887 35922 35924
addS 35887 0
law 35926
subst 35894 35917 35914 35925 35927
refl 35891
law 35929
subst 35915 35891 35914 35928 35930
= 35434 208
= 35433 1
+ 26711 142
spec 26750 142 26751
= 35433 6148
refl 35877
law 35937
subst 35936 2938 26711 26812 35938
subst 35933 35934 35887 35935 35939
refl 35885
law 35941
subst 35932 35877 35887 35940 35942
subst 35890 35914 35891 35931 35943
subst 35890 35891 35888 35913 35944
subst 35889 35885 35888 35945 35942
+ 26711 32102
+ 26720 30656
= 35948 1
+ 51 35934
+ 26720 450
+ 51 35951
= 35952 317
refl 35950
law 35954
subst 35953 35934 35887 35935 35955
+ 26720 317
+ 51 26748
= 35957 35958
spec 26764 51 26765
spec 35959 142 35960
subst 35949 35950 35888 35956 35961
+ 26711 647
+ 26720 649
= 35964 26748
= 649 1
= 1 30698
= 30698 1
+ 142 0
s 35969
= 30703 208
add0 142
law 35972
refl 35970
law 35974
subst 35971 35969 142 35973 35975
addS 142 0
law 35977
subst 35968 35970 647 35976 35978
refl 32093
law 35980
subst 35967 32093 647 35979 35981
subst 35966 32093 32102 32112 35982
refl 35963
law 35984
subst 35965 647 32102 35983 35985
+ 1 649
= 35097 35987
refl 35884
law 35989
subst 35988 2938 26711 26812 35990
subst 35886 35963 35947 35986 35991
subst 35886 35947 35888 35962 35992
subst 35886 35888 35885 35946 35993
subst 29357 35884 35885 35994 5378
mp 35501 35883 35995
subst 28212 35884 35885 35994 5378
mp 35461 35996 35997
subst 19782 8 17 35432 35998
mp 27871 5378 35999
intro 36000
gen 36001
mp 35126 35160 36002
intro 36003
dne 36004
mp 37 5378 36005
intro 36006
gen 36007
mp 35050 35096 36008
intro 36009
dne 36010
intro 36011
intro 36012
gen 36013
gen 36014
intro 36015
intro 36016
gen 36017
mp 34860 35006 36018
gen 36019
gen 36020
mp 3721 34806 36021
intro 36022
= 339 531
imp 36024 89
all 36025
imp 36026 89
imp 36027 89
= 59 2578
imp 36029 89
all 36030
imp 36031 89
imp 36032 89
= 3554 0
imp 36034 1021
= 64 35877
imp 36036 89
imp 1161 36037
imp 36038 89
imp 36039 89
all 36040
imp 36041 89
imp 36034 89
imp 36043 1178
imp 1172 36044
imp 36045 89
imp 36042 36046
imp 36047 89
imp 36048 89
imp 36035 36049
imp 36050 89
imp 36051 89
imp 1129 36052
imp 36053 89
imp 36054 89
all 36055
imp 36056 89
imp 1124 36057
imp 36058 1196
imp 36059 89
imp 36060 206
all 36061
imp 36033 36062
spec 3546 2353 5378
spec 36063 17 36064
spec 196 1 5378
imp 721 201
imp 2634 36067
= 751 5
imp 36069 89
all 36070
imp 36071 89
imp 123 36072
imp 3107 36073
all 36074
spec 140 208 5378
spec 36075 17 36076
spec 36068 1 36077
mp 509 36078 5378
imp 207 721
imp 1091 36080
spec 3550 17 5378
spec 36081 1 36082
= 339 434
imp 36084 89
all 36085
imp 36086 89
= 1087 2577
imp 36088 89
all 36089
imp 36090 89
= 1087 27873
imp 36092 89
all 36093
imp 36094 89
imp 36095 1091
imp 36091 36096
= 2063 18
imp 36098 89
all 36099
imp 36100 89
imp 36101 2067
imp 2147 36102
all 36103
spec 2432 17 5378
spec 36104 69 36105
spec 36097 1 36106
= 69 69
spec 36085 5 5378
refl 69
law 36110
mp 36108 36109 36111
intro 36112
mp 36087 36107 36113
mp 36027 36114 5378
mp 1177 36083 36115
spec 15439 1 15440
mp 330 36117 5378
mp 15437 36118 26060
intro 36119
mp 207 36116 36120
mp 136 36079 36121
mp 195 36066 36122
intro 36123
mp 36028 36065 36124
intro 36125
intro 36126
gen 36127
gen 36128
gen 36129
mp 3586 36023 36130
intro 36131
all 4190
imp 36133 89
= 128 163
imp 36135 89
all 36136
imp 36137 89
= 143 161
imp 36139 89
all 36140
imp 36141 89
= 162 5
imp 36143 89
all 36144
imp 36145 89
imp 36146 721
imp 36142 36147
= 1620 17
imp 36149 89
all 36150
imp 36151 89
imp 123 27143
imp 36152 36153
all 36154
spec 140 17 5378
spec 36155 70 36156
spec 36148 5 36157
= 143 2483
imp 36159 89
all 36160
imp 36161 89
imp 330 36162
spec 360 17 5378
spec 36163 1 36164
spec 27830 1 27831
spec 112 1 5378
mp 112 36166 36167
subst 206 0 1 5378 27836
mp 206 5378 36169
intro 36170
mp 15438 36168 36171
mp 330 36165 36172
mp 36138 36158 36173
= 163 1
imp 36175 36146
spec 125 70 5378
spec 36176 5 36177
mp 1842 36178 5378
mp 36134 36174 36179
intro 36180
= 163 339
refl 70
law 36183
subst 36182 1 0 5378 36184
subst 36175 29687 0 29689 36185
= 1 163
subst 36187 70 5 5378 36184
subst 2592 70 0 36186 36188
mp 1021 5378 36189
intro 36190
mp 207 36181 36191
mp 132 5378 36192
intro 36193
gen 36194
mp 1844 5378 36195
intro 36196
dne 36197
intro 36198
intro 36199
gen 36200
gen 36201
mp 3551 36132 36202
intro 36203
mp 1197 5378 25900
intro 36205
dne 36206
mp 1194 36207 5378
mp 206 5378 36208
intro 36209
imp 3221 206
= 70 127
imp 36212 89
all 36213
imp 36214 89
imp 36215 89
imp 2060 1076
imp 36217 89
imp 36218 89
all 36219
imp 36220 89
imp 1086 2068
imp 2030 36222
imp 36223 89
imp 36221 36224
imp 36225 89
imp 36226 89
imp 1024 36227
imp 36228 89
imp 36229 89
imp 3161 36230
imp 36231 89
imp 36232 89
all 36233
imp 36234 89
imp 36235 206
all 36236
imp 1178 36237
spec 3540 5 5378
spec 36238 17 36239
mp 36216 36240 5378
spec 36211 1 36241
mp 1193 5378 5378
intro 36243
intro 36244
mp 1197 5378 36245
intro 36246
dne 36247
mp 1124 36248 5378
mp 1192 36242 36249
mp 206 5378 36250
intro 36251
mp 1194 36210 36252
intro 36253
dne 36254
intro 36255
gen 36256
intro 36257
gen 36258
gen 36259
mp 3547 36204 36260
intro 36261
imp 1020 2185
imp 1023 2185
imp 266 1044
all 36265
all 36266
imp 36267 1312
imp 36268 89
imp 36269 89
imp 262 36270
imp 36271 89
imp 36272 89
all 36273
imp 36274 89
imp 36275 89
all 36276
imp 36277 89
= 1895 127
imp 36279 89
imp 36278 36280
imp 36281 89
imp 36282 89
all 36283
imp 36284 89
imp 2509 89
imp 1086 36286
imp 1085 36287
imp 36288 89
imp 36285 36289
imp 36290 89
imp 36291 89
imp 36264 36292
imp 36293 89
imp 36294 89
imp 36263 36295
imp 36296 89
imp 2119 2185
imp 1130 2185
imp 266 2046
all 36300
all 36301
imp 36302 1312
imp 36303 89
imp 36304 89
imp 262 36305
imp 36306 89
imp 36307 89
all 36308
imp 36309 89
imp 36310 89
all 36311
imp 36312 89
imp 36313 1163
imp 36314 89
imp 36315 89
all 36316
imp 36317 89
imp 36318 3149
imp 36319 89
imp 36320 89
imp 36299 36321
imp 36322 89
imp 36323 89
imp 36298 36324
imp 36325 89
imp 36326 1023
imp 2159 36327
= 1895 598
imp 36329 89
imp 4011 36330
imp 36331 89
imp 36332 89
all 36333
imp 36334 89
= 2841 127
imp 36336 89
all 36337
imp 36338 89
imp 36339 89
imp 2796 36340
imp 2783 36341
imp 36342 89
imp 36335 36343
imp 36344 89
imp 36345 89
imp 34514 36346
imp 36347 89
imp 36348 89
imp 3997 36349
imp 36350 89
= 142 5
imp 3874 36352
imp 36351 36353
all 36354
all 36355
imp 5005 1130
= 1895 605
imp 36358 89
imp 33448 36359
imp 36360 89
imp 36361 89
all 36362
imp 36363 89
= 26923 127
imp 36365 89
all 36366
imp 36367 89
imp 36368 89
imp 15137 36369
imp 28132 36370
imp 36371 89
imp 36364 36372
imp 36373 89
imp 36374 89
imp 36357 36375
imp 36376 89
imp 36377 89
imp 33432 36378
imp 36379 89
imp 33227 2319
imp 36380 36381
all 36382
all 36383
all 36384
imp 29923 2252
imp 36386 89
imp 36387 89
all 36388
imp 36389 89
imp 2262 33792
imp 28187 36391
imp 36392 89
imp 36390 36393
imp 36394 89
imp 36395 89
imp 2220 36396
imp 36397 89
imp 36398 89
imp 29909 36399
imp 36400 89
imp 30272 2297
imp 36402 89
imp 36403 89
all 36404
imp 36405 89
imp 2262 28192
imp 28187 36407
imp 36408 89
imp 36406 36409
imp 36410 89
imp 36411 89
imp 2281 36412
imp 36413 89
imp 36414 89
imp 30258 36415
imp 36416 89
imp 36417 2319
imp 36401 36418
all 36419
all 36420
all 36421
all 36422
spec 2326 127 5378
spec 36423 17 36424
spec 36385 5 36425
spec 36356 1 36426
spec 2322 0 36427
spec 36328 17 36428
mp 1103 36429 5378
intro 27836
mp 36263 5378 36431
mp 36264 5378 36431
imp 266 1147
all 36434
all 36435
imp 36436 305
imp 36437 89
imp 36438 89
imp 262 36439
imp 36440 89
imp 36441 89
all 36442
imp 36443 89
imp 36444 89
all 36445
imp 36446 89
* 51 17
= 36448 17
imp 36449 89
imp 36447 36450
imp 36451 89
spec 36283 51 5378
spec 934 127 5378
mp 36447 5378 36454
spec 56 17 5378
mp 36449 36455 36456
intro 36457
mp 36452 36453 36458
intro 36459
mp 36285 5378 36460
intro 5378
intro 36462
mp 36288 36461 36463
intro 36464
mp 36291 36433 36465
intro 36466
mp 36294 36432 36467
intro 36468
mp 36297 36430 36469
mp 1021 5378 36470
intro 36471
gen 36472
mp 1105 5378 36473
intro 36474
dne 36475
intro 36476
gen 36477
intro 36478
gen 36479
gen 36480
mp 3541 36262 36481
intro 36482
= 17 150
imp 30170 4033
imp 36485 89
imp 36486 89
all 36487
= 127 148
= 1 1525
spec 27382 17 27383
refl 148
law 36492
subst 36490 148 28267 36491 36493
imp 2801 2795
imp 1023 2795
imp 1531 2819
all 36497
all 36498
imp 36499 6085
imp 36500 89
imp 36501 89
imp 262 36502
imp 36503 89
imp 36504 89
all 36505
imp 36506 89
imp 36507 89
all 36508
imp 36509 89
imp 36510 1076
imp 36511 89
imp 36512 89
all 36513
imp 36514 89
imp 36515 25983
imp 36516 89
imp 36517 89
imp 36496 36518
imp 36519 89
imp 36520 89
imp 36495 36521
imp 36522 89
imp 36523 89
all 36524
imp 36525 89
imp 3073 36526
imp 3075 1410
imp 36528 89
imp 36527 36529
imp 36530 89
imp 29870 1130
imp 2833 29873
imp 36533 89
imp 36534 89
all 36535
imp 36536 89
imp 29879 2883
imp 2783 36538
imp 36539 89
imp 36537 36540
imp 36541 89
imp 36542 89
imp 36532 36543
imp 36544 89
imp 36545 89
imp 2802 36546
imp 36547 89
imp 36548 89
all 36549
imp 36550 89
imp 3073 36551
imp 36552 3077
imp 36553 89
* 1404 17
= 36555 0
imp 36556 1410
* 1570 127
= 64 36558
imp 36559 89
imp 4011 36560
imp 36561 89
imp 36562 89
all 36563
imp 36564 89
imp 36556 89
imp 36566 2883
imp 2783 36567
imp 36568 89
imp 36565 36569
imp 36570 89
imp 36571 89
imp 36557 36572
imp 36573 89
imp 36574 89
imp 3997 36575
imp 36576 89
imp 36577 89
all 36578
imp 36579 89
imp 3073 36580
imp 36581 4030
imp 36582 89
= 36558 0
imp 36584 2795
* 1535 142
= 64 36586
imp 36587 89
imp 34548 36588
imp 36589 89
imp 36590 89
all 36591
imp 36592 89
imp 36584 89
imp 36594 29792
imp 28132 36595
imp 36596 89
imp 36593 36597
imp 36598 89
imp 36599 89
imp 36585 36600
imp 36601 89
imp 36602 89
imp 34533 36603
imp 36604 89
imp 36605 89
all 36606
imp 36607 89
imp 2794 36608
imp 29808 1410
imp 36610 89
imp 36609 36611
imp 36612 89
imp 29751 1410
imp 30384 1410
imp 1566 29768
all 36616
all 36617
imp 36618 3369
imp 36619 89
imp 36620 89
imp 262 36621
imp 36622 89
imp 36623 89
all 36624
imp 36625 89
imp 36626 89
all 36627
imp 36628 89
imp 36629 30401
imp 36630 89
imp 36631 89
all 36632
imp 36633 89
imp 30407 29792
imp 28132 36635
imp 36636 89
imp 36634 36637
imp 36638 89
imp 36639 89
imp 36615 36640
imp 36641 89
imp 36642 89
imp 36614 36643
imp 36644 89
imp 36645 89
all 36646
imp 36647 89
imp 2794 36648
imp 29808 1130
imp 36650 89
imp 36649 36651
imp 36652 89
imp 29840 1163
imp 36654 89
imp 36655 89
all 36656
imp 36657 89
imp 1173 29792
imp 28132 36659
imp 36660 89
imp 36658 36661
imp 36662 89
imp 36663 89
imp 1131 36664
imp 36665 89
imp 36666 89
imp 29824 36667
imp 36668 89
imp 36669 89
all 36670
imp 36671 89
imp 2794 36672
imp 36673 29865
imp 36674 89
= 142 128
imp 36675 36676
imp 36653 36677
imp 36613 36678
= 36586 0
imp 36680 5005
* 3435 450
= 64 36682
imp 36683 89
imp 30841 36684
imp 36685 89
imp 36686 89
all 36687
imp 36688 89
imp 36680 89
imp 36690 28192
imp 28187 36691
imp 36692 89
imp 36689 36693
imp 36694 89
imp 36695 89
imp 36681 36696
imp 36697 89
imp 36698 89
imp 30827 36699
imp 36700 89
imp 36701 89
all 36702
imp 36703 89
imp 28143 36704
imp 36705 30860
imp 36706 89
imp 30515 1023
imp 28178 30532
imp 36709 89
imp 36710 89
all 36711
imp 36712 89
imp 30538 28192
imp 28187 36714
imp 36715 89
imp 36713 36716
imp 36717 89
imp 36718 89
imp 36708 36719
imp 36720 89
imp 36721 89
imp 28148 36722
imp 36723 89
imp 36724 89
all 36725
imp 36726 89
imp 28143 36727
imp 36728 28210
imp 36729 89
imp 36417 89
all 36731
imp 36732 89
imp 28143 36733
imp 36734 30294
imp 36735 89
imp 36736 14903
imp 36730 36737
imp 36707 36738
all 36739
= 36682 0
imp 36741 1130
* 1672 598
= 64 36743
imp 36744 89
imp 28356 36745
imp 36746 89
imp 36747 89
all 36748
imp 36749 89
imp 36741 89
imp 36751 28371
imp 28365 36752
imp 36753 89
imp 36750 36754
imp 36755 89
imp 36756 89
imp 36742 36757
imp 36758 89
imp 36759 89
imp 28326 36760
imp 36761 89
imp 36762 89
all 36763
imp 36764 89
imp 28321 36765
imp 36766 28389
imp 36767 89
imp 30607 1023
imp 28412 30610
imp 36770 89
imp 36771 89
all 36772
imp 36773 89
imp 30616 28371
imp 28365 36775
imp 36776 89
imp 36774 36777
imp 36778 89
imp 36779 89
imp 36769 36780
imp 36781 89
imp 36782 89
imp 28398 36783
imp 36784 89
imp 36785 89
all 36786
imp 36787 89
imp 28321 36788
imp 36789 28431
imp 36790 89
imp 28321 33346
imp 36792 30424
imp 36793 89
imp 36794 3050
imp 36791 36795
imp 36768 36796
all 36797
all 36798
* 1672 142
= 36800 0
imp 36801 1130
* 1467 450
= 64 36803
imp 36804 89
imp 28524 36805
imp 36806 89
imp 36807 89
all 36808
imp 36809 89
imp 36801 89
imp 36811 28539
imp 28533 36812
imp 36813 89
imp 36810 36814
imp 36815 89
imp 36816 89
imp 36802 36817
imp 36818 89
imp 36819 89
imp 28494 36820
imp 36821 89
imp 36822 89
all 36823
imp 36824 89
imp 28489 36825
imp 36826 28557
imp 36827 89
= 1672 0
imp 36829 1023
= 64 1467
imp 36831 89
imp 28580 36832
imp 36833 89
imp 36834 89
all 36835
imp 36836 89
imp 36829 89
imp 36838 28539
imp 28533 36839
imp 36840 89
imp 36837 36841
imp 36842 89
imp 36843 89
imp 36830 36844
imp 36845 89
imp 36846 89
imp 28566 36847
imp 36848 89
imp 36849 89
all 36850
imp 36851 89
imp 28489 36852
imp 36853 28599
imp 36854 89
imp 30530 2297
imp 36856 89
imp 36857 89
all 36858
imp 36859 89
imp 2262 28539
imp 28533 36861
imp 36862 89
imp 36860 36863
imp 36864 89
imp 36865 89
imp 2281 36866
imp 36867 89
imp 36868 89
imp 30514 36869
imp 36870 89
imp 36871 89
all 36872
imp 36873 89
imp 28489 36874
imp 36875 30555
imp 36876 89
imp 36877 3050
imp 36855 36878
imp 36828 36879
all 36880
all 36881
all 36882
imp 207 36883
imp 29879 36884
imp 28694 2977
imp 36886 89
imp 36887 89
all 36888
imp 36889 89
imp 2946 28709
imp 28703 36891
imp 36892 89
imp 36890 36893
imp 36894 89
imp 36895 89
imp 2975 36896
imp 36897 89
imp 36898 89
imp 28664 36899
imp 36900 89
imp 36901 89
all 36902
imp 36903 89
imp 28659 36904
imp 36905 28727
imp 36906 89
imp 28750 2999
imp 36908 89
imp 36909 89
all 36910
imp 36911 89
imp 2796 28709
imp 28703 36913
imp 36914 89
imp 36912 36915
imp 36916 89
imp 36917 89
imp 2997 36918
imp 36919 89
imp 36920 89
imp 28736 36921
imp 36922 89
imp 36923 89
all 36924
imp 36925 89
imp 28659 36926
imp 36927 28769
imp 36928 89
imp 28659 33696
imp 36930 31243
imp 36931 89
imp 36932 3050
imp 36929 36933
imp 36907 36934
all 36935
all 36936
all 36937
imp 207 36938
imp 1268 36939
all 36940
spec 3099 450 5378
spec 36941 859 36942
spec 36885 5 36943
mp 29848 36944 32070
= 0 5
spec 15439 5 15440
= 648 1537
imp 36948 89
all 36949
imp 36950 89
+ 1542 142
= 17 36952
imp 36953 89
all 36954
imp 36955 89
imp 36956 89
imp 36951 36957
imp 36958 89
imp 36959 89
imp 1534 36960
imp 36961 89
imp 36962 89
imp 262 36963
imp 36964 89
imp 36965 89
all 36966
imp 36967 89
imp 36968 89
all 36969
imp 36970 89
imp 17119 330
spec 3102 598 5378
spec 36972 5 36973
mp 36971 36974 5378
mp 326 36947 36975
mp 36946 36976 26041
intro 36977
mp 1268 36945 36978
spec 36799 127 36979
spec 36740 17 36980
spec 36679 142 36981
imp 34548 1262
imp 36983 89
imp 36984 89
all 36985
imp 36986 89
imp 36987 29795
imp 36988 89
imp 36989 89
imp 17567 36990
imp 36991 89
imp 36992 89
imp 34533 36993
imp 36994 89
imp 36995 89
all 36996
imp 36997 89
imp 2794 36998
imp 36999 36611
imp 37000 89
s 36586
+ 37002 1
= 37003 30145
imp 37004 89
all 37005
imp 37006 89
+ 30150 36586
= 17 37008
imp 37009 89
all 37010
imp 37011 89
imp 37012 89
imp 37007 37013
imp 37014 89
imp 37015 89
imp 30142 37016
imp 37017 89
imp 37018 89
imp 262 37019
imp 37020 89
imp 37021 89
all 37022
imp 37023 89
imp 37024 89
all 37025
imp 37026 89
= 648 30227
imp 37028 89
all 37029
imp 37030 89
+ 30232 142
= 17 37032
imp 37033 89
all 37034
imp 37035 89
imp 37036 89
imp 37031 37037
imp 37038 89
imp 37039 89
imp 30224 37040
imp 37041 89
imp 37042 89
imp 262 37043
imp 37044 89
imp 37045 89
all 37046
imp 37047 89
imp 37048 89
all 37049
imp 37050 89
imp 30252 119
imp 37051 37052
= 648 30352
imp 37054 89
all 37055
imp 37056 89
+ 30357 142
= 17 37058
imp 37059 89
all 37060
imp 37061 89
imp 37062 89
imp 37057 37063
imp 37064 89
imp 37065 89
imp 30349 37066
imp 37067 89
imp 37068 89
imp 262 37069
imp 37070 89
imp 37071 89
all 37072
imp 37073 89
imp 37074 89
all 37075
imp 37076 89
imp 30377 119
imp 37077 37078
all 37079
spec 1402 859 5378
spec 37080 1 37081
spec 37053 1211 37082
mp 30170 37083 5378
* 3435 127
s 37085
+ 37086 1
= 37087 30227
imp 37088 89
all 37089
imp 37090 89
+ 30232 37085
= 17 37092
imp 37093 89
all 37094
imp 37095 89
imp 37096 89
imp 37091 37097
imp 37098 89
imp 37099 89
imp 30224 37100
imp 37101 89
imp 37102 89
imp 262 37103
imp 37104 89
imp 37105 89
all 37106
imp 37107 89
imp 37108 89
all 37109
imp 37110 89
imp 17119 37111
spec 899 598 5378
spec 37112 5 37113
mp 36971 37114 5378
mp 37027 37084 37115
subst 37001 1 1211 37116 5378
mp 36583 36982 37117
mp 36554 37118 5378
mp 36531 37119 5378
subst 19782 28267 148 36494 37120
intro 37121
mp 4032 5378 5378
intro 37123
intro 37124
mp 36485 5378 37125
intro 37126
dne 37127
mp 4032 37122 37128
intro 37129
mp 30170 5378 5378
intro 37131
intro 37132
mp 36485 5378 37133
intro 37134
dne 37135
mp 30170 37130 37136
intro 37137
mp 36486 37138 5378
mp 36489 5378 37139
intro 37140
gen 37141
mp 36488 5378 37142
intro 37143
dne 37144
intro 37145
mp 3428 5378 5378
intro 37147
intro 37148
mp 3430 5378 37149
intro 37150
dne 37151
mp 3428 37146 37152
intro 37153
mp 3380 5378 5378
intro 37155
intro 37156
mp 3430 5378 37157
intro 37158
dne 37159
mp 3380 37154 37160
intro 37161
mp 3431 37162 5378
mp 36484 5378 37163
intro 37164
gen 37165
mp 3433 5378 37166
intro 37167
dne 37168
intro 37169
intro 37170
intro 37171
gen 37172
gen 37173
gen 37174
gen 37175
gen 37176
mp 3535 36483 37177
intro 37178
+ 3334 3329
+ 3336 3329
= 37180 37181
+ 598 1458
+ 37183 1429
+ 37184 18
+ 37185 1
+ 1466 776
+ 37187 605
+ 37188 1
= 37186 37189
= 37185 37188
imp 37190 37191
+ 605 1420
+ 37193 1458
+ 37194 2895
+ 37195 1
= 37196 8
= 37195 5
imp 37197 37198
all 37199
spec 40 3334 5378
spec 37200 3336 37201
spec 37192 3329 37202
+ 37185 4283
= 37204 1
+ 809 1458
+ 37206 1429
+ 37207 17
= 37208 1
+ 17326 1418
+ 37188 4283
= 37210 37211
refl 1418
law 37213
subst 28653 1418 3323 5378 37214
+ 1466 33910
+ 37216 1
= 37217 37211
refl 809
law 37219
subst 28483 809 3325 5378 37220
+ 37216 3323
= 37222 1
+ 605 1527
+ 598 37224
+ 142 37225
+ 127 37226
= 1 37211
= 37211 1
+ 37225 26826
+ 776 1466
+ 605 37231
+ 37232 26900
= 37233 1
+ 142 37224
+ 127 37235
+ 598 37236
+ 450 37231
+ 142 37238
+ 605 37239
= 37240 1
+ 598 37235
+ 127 37242
+ 605 37238
+ 142 37244
= 37245 143
+ 605 1620
+ 450 2797
= 37247 37248
spec 16232 142 16233
spec 37249 37224 37250
refl 37243
law 37252
subst 37246 37242 37226 37251 37253
+ 605 143
+ 142 2797
= 37255 37256
spec 16232 127 16233
spec 37257 37235 37258
subst 37241 37243 37227 37254 37259
+ 37224 26826
+ 598 37261
+ 37231 26900
+ 605 37263
= 37264 2797
= 37263 1
+ 142 1527
+ 127 37267
+ 605 37268
+ 450 1466
+ 142 37270
+ 776 37271
= 37272 1
+ 605 37267
+ 127 37274
+ 776 37270
+ 142 37276
= 37277 143
+ 776 1620
+ 450 4337
= 37279 37280
spec 27534 142 27535
spec 37281 1527 37282
refl 37275
law 37284
subst 37278 37274 37235 37283 37285
+ 776 143
+ 142 4337
= 37287 37288
spec 27534 127 27535
spec 37289 37267 37290
subst 37273 37275 37236 37286 37291
+ 1527 26826
+ 605 37293
+ 1466 26900
+ 776 37295
= 37296 4337
= 37295 1
+ 127 21946
+ 142 20428
= 37300 143
+ 1 1466
= 17326 37302
spec 15 1527 5378
spec 37303 142 37304
refl 37299
law 37306
subst 37301 21946 37267 37305 37307
+ 1466 143
+ 142 17326
= 37309 37310
+ 1429 8
+ 5 26351
= 37312 37313
all 37314
spec 34 1527 5378
spec 37315 127 37316
spec 37311 142 37317
subst 37298 37299 37268 37308 37318
refl 37294
law 37320
subst 37297 37293 37268 37319 37321
+ 37231 1
+ 776 17326
= 37323 37324
+ 27105 1
= 37326 27531
all 37327
spec 23 605 5378
spec 37328 1527 37329
spec 37325 26826 37330
subst 37266 37294 37269 37322 37331
subst 37266 37269 37236 37292 37332
refl 37262
law 37334
subst 37265 37261 37236 37333 37335
+ 37232 1
+ 605 37323
= 37337 37338
spec 16253 37224 16254
spec 37339 26826 37340
subst 37234 37262 37237 37336 37341
subst 37234 37237 37227 37260 37342
+ 37225 3329
+ 37232 4283
= 37345 37337
refl 37344
law 37347
subst 37346 3329 26826 27384 37348
= 37211 27388
= 37188 1
+ 37224 598
+ 37231 605
= 37353 1
+ 598 1527
+ 605 37355
+ 776 2797
+ 605 4337
= 37357 37358
spec 27534 598 27535
spec 37359 1527 37360
+ 605 34359
+ 1466 605
+ 776 37363
= 37364 4337
spec 37303 598 37304
refl 37362
law 37367
subst 37365 34359 37355 37366 37368
spec 37325 598 37330
subst 37354 37362 37356 37369 37370
subst 37354 37356 37225 37361 37371
= 37188 16277
spec 37303 605 37304
refl 3336
law 37375
subst 37373 3335 37224 37374 37376
subst 37351 37352 37225 37372 37377
refl 37181
law 37379
subst 37350 3336 37225 37378 37380
subst 37229 37344 37230 37349 37381
subst 37229 37230 37227 37343 37382
subst 37228 37181 37227 37383 37380
+ 37235 33628
+ 142 605
+ 37238 37386
= 37387 1
+ 127 37225
+ 142 37389
spec 27239 37225 27245
+ 37224 33628
+ 142 37392
+ 37231 37386
+ 450 37394
= 37395 1620
= 37394 1
+ 127 37355
+ 605 37398
+ 605 1466
+ 142 37400
+ 776 37401
= 37402 1
+ 127 37356
+ 776 37400
+ 142 37405
= 37406 143
refl 37404
law 37408
subst 37407 37356 37225 37361 37409
spec 37289 37355 37290
subst 37403 37404 37389 37410 37411
+ 1527 33628
+ 605 37413
+ 1466 37386
+ 776 37415
= 37416 4337
= 37415 1
+ 127 34359
+ 142 37363
= 37420 143
refl 37419
law 37422
subst 37421 34359 37355 37366 37423
spec 37311 598 37317
subst 37418 37419 37398 37424 37425
refl 37414
law 37427
subst 37417 37413 37398 37426 37428
spec 37325 33628 37330
subst 37397 37414 37399 37429 37430
subst 37397 37399 37389 37412 37431
refl 37393
law 37433
subst 37396 37392 37389 37432 37434
+ 37238 1
+ 450 37323
= 37436 37437
spec 27283 37224 27284
spec 37438 33628 37439
subst 37388 37393 37390 37435 37440
subst 37388 37390 37227 37391 37441
+ 37235 3325
+ 37238 3323
= 37444 37436
spec 16278 127 16279
refl 37443
law 37447
subst 37445 3325 33628 37446 37448
+ 1 3323
= 37222 37450
+ 1527 3323
= 37216 1
+ 1527 37386
+ 1466 33509
= 37455 1
+ 142 3335
+ 450 37187
= 37458 1620
refl 37457
law 37460
subst 37459 3335 37224 37374 37461
+ 1466 1620
+ 450 17326
= 37463 37464
spec 37315 142 37316
spec 37465 605 37466
subst 37456 37457 37235 37462 37467
= 37216 17326
spec 27120 142 27121
refl 37452
law 37471
subst 37469 3323 37386 37470 37472
subst 37453 37454 37235 37468 37473
+ 37452 3325
refl 37475
law 37476
subst 37451 37452 37235 37474 37477
subst 37223 37443 37385 37449 37478
subst 37223 37385 37227 37442 37479
subst 37223 37227 37181 37384 37480
subst 37218 3325 809 37221 37481
subst 37212 3323 1418 37215 37482
subst 37209 3321 37181 37483 5378
+ 17615 17
= 37204 37485
refl 776
law 37487
subst 28315 776 3327 5378 37488
+ 1412 1458
+ 37490 1429
+ 37491 17
= 37204 37492
subst 1238 17 3330 5378 15782
+ 450 18831
+ 142 37495
+ 127 37496
+ 5 37497
+ 1 37498
+ 450 3330
+ 37500 1429
+ 37501 1466
+ 37502 5
+ 4283 5
+ 598 37504
+ 37505 1458
+ 37506 1429
+ 37507 17
= 1 37508
= 37508 1
+ 1 37497
+ 37511 5
+ 598 18821
+ 450 37513
+ 142 37514
+ 5 37515
+ 37516 17
= 37517 1
+ 37497 5
+ 1 37519
+ 37515 17
+ 5 37521
= 37522 8
= 37521 1
+ 5 37496
+ 127 37525
+ 142 25
+ 17 143
= 37527 37528
spec 26733 5 26734
spec 37529 37496 37530
+ 37496 5
+ 127 37532
+ 37514 17
+ 142 37534
= 37535 143
= 37534 1
+ 5 37495
+ 142 37538
+ 450 25
+ 17 1620
= 37540 37541
spec 27243 5 27244
spec 37542 37495 37543
+ 37495 5
+ 142 37545
+ 37513 17
+ 450 37547
= 37548 1620
= 37547 1
+ 5 18831
+ 450 37551
+ 598 25
= 37553 30749
spec 27576 5 27577
spec 37554 18831 37555
+ 18831 5
+ 450 37557
+ 18821 17
+ 598 37559
= 37560 1412
= 37559 1
+ 5 1429
+ 1466 37563
+ 1429 25
+ 17 26351
= 37565 37566
+ 5 18834
= 18839 37568
all 37569
spec 34 1466 5378
spec 37570 5 37571
spec 37567 1429 37572
+ 1429 5
+ 1466 37574
+ 1429 17985
= 37576 26351
spec 18847 5 18848
refl 37575
law 37579
subst 37577 37574 37563 37578 37580
spec 18836 5 18843
subst 37562 37575 37564 37581 37582
subst 37562 37564 37551 37573 37583
refl 37558
law 37585
subst 37561 37557 37551 37584 37586
+ 37513 1
+ 598 18833
= 37588 37589
spec 16272 18831 16273
spec 37590 5 37591
subst 37550 37558 37552 37587 37592
subst 37550 37552 37538 37556 37593
refl 37546
law 37595
subst 37549 37545 37538 37594 37596
+ 37514 1
+ 450 37588
= 37598 37599
spec 27283 37495 27284
spec 37600 5 37601
subst 37537 37546 37539 37597 37602
subst 37537 37539 37525 37544 37603
refl 37533
law 37605
subst 37536 37532 37525 37604 37606
+ 37515 1
+ 142 37598
= 37608 37609
spec 26777 37496 26778
spec 37610 5 37611
subst 37524 37533 37526 37607 37612
subst 37524 37526 37498 37531 37613
refl 37520
law 37615
subst 37523 37519 37498 37614 37616
+ 37516 1
+ 5 37608
= 37618 37619
spec 22 37497 30689
spec 37620 5 37621
subst 37518 37520 37499 37617 37622
= 37508 42
= 37507 1
+ 142 3332
+ 127 37626
+ 1 37627
+ 37628 1466
+ 450 37183
+ 142 37630
+ 5 37631
+ 37632 1429
= 37633 1
+ 37627 1466
+ 1 37635
+ 37631 1429
+ 5 37637
= 37638 8
= 37637 1
+ 37626 1466
+ 127 37641
+ 37630 1429
+ 142 37643
= 37644 143
= 37643 1
+ 142 3333
+ 450 37184
= 37648 1620
= 37184 1
+ 450 10966
+ 598 1628
= 37652 1412
refl 37651
law 37654
subst 37653 10966 18831 18849 37655
+ 37183 1
+ 598 18834
= 37657 37658
spec 16272 1429 16273
spec 37659 1466 37660
subst 37650 37651 37495 37656 37661
refl 37647
law 37663
subst 37649 3333 37495 37662 37664
+ 37630 1
+ 450 37657
= 37666 37667
spec 27283 3332 27284
spec 37668 1466 37669
subst 37646 37647 37496 37665 37670
refl 37642
law 37672
subst 37645 37641 37496 37671 37673
+ 37631 1
+ 142 37666
= 37675 37676
spec 26777 37626 26778
spec 37677 1466 37678
subst 37640 37642 37497 37674 37679
refl 37636
law 37681
subst 37639 37635 37497 37680 37682
+ 37632 1
+ 5 37675
= 37684 37685
spec 22 37627 30689
spec 37686 1466 37687
subst 37634 37636 37511 37683 37688
= 37507 17317
= 37506 1
+ 127 26900
+ 1 37692
+ 37693 1429
+ 142 16263
+ 5 37695
+ 37696 1458
= 37697 1
+ 37692 1429
+ 1 37699
+ 37695 1458
+ 5 37701
= 37702 8
= 37701 1
+ 26900 1429
+ 127 37705
+ 16263 1458
+ 142 37707
= 37708 143
+ 16263 1
+ 450 1412
= 37710 37711
spec 27283 450 27284
spec 37712 1429 37713
refl 37706
law 37715
subst 37709 37705 37626 37714 37716
+ 37695 1
+ 142 37710
= 37718 37719
spec 26777 26900 26778
spec 37720 1429 37721
subst 37704 37706 37627 37717 37722
refl 37700
law 37724
subst 37703 37699 37627 37723 37725
+ 37696 1
+ 5 37718
= 37727 37728
spec 22 37692 30689
spec 37729 1429 37730
subst 37698 37700 37628 37726 37731
= 37506 17614
= 37505 1
+ 1 26826
+ 450 37735
+ 5 26900
+ 598 37737
= 37738 1
+ 450 26826
+ 1 37740
+ 598 26900
+ 5 37742
= 37743 8
= 37742 1
+ 127 4283
+ 142 1612
= 37747 143
refl 37746
law 37749
subst 37748 4283 26900 26934 37750
+ 598 143
+ 142 1412
= 37752 37753
spec 27576 127 27577
spec 37754 142 37755
subst 37745 37746 37692 37751 37756
refl 37741
law 37758
subst 37744 37740 37692 37757 37759
spec 27576 1 27577
spec 27242 26826 37761
subst 37739 37741 37693 37760 37762
= 37505 1412
= 37504 1
+ 26826 1
+ 26900 5
= 37767 1
+ 127 26810
spec 26733 1 26734
spec 32864 142 37770
+ 142 561
= 37772 143
spec 27382 1 27383
refl 26728
law 37775
subst 37773 143 26810 37774 37776
spec 32117 1 32118
subst 37768 26728 37769 37777 37778
subst 37768 37769 37735 37771 37779
= 37504 13
refl 3330
law 37782
subst 37781 3329 26826 27384 37783
subst 37765 37766 37735 37780 37784
refl 37500
law 37786
subst 37764 3330 37735 37785 37787
subst 37734 37736 37693 37763 37788
refl 37501
law 37790
subst 37733 37500 37693 37789 37791
subst 37691 37694 37628 37732 37792
refl 37502
law 37794
subst 37690 37501 37628 37793 37795
subst 37625 37629 37511 37689 37796
refl 37503
law 37798
subst 37624 37502 37511 37797 37799
subst 37510 37512 37499 37623 37800
subst 37509 37503 37499 37801 37799
+ 1 37538
+ 37803 26826
+ 17 37513
+ 5 37805
+ 37806 26900
= 37807 1
+ 37538 26826
+ 1 37809
+ 37805 26900
+ 5 37811
= 37812 8
= 37811 1
+ 37495 26826
+ 5 37815
+ 37513 26900
+ 17 37817
= 37818 25
= 37817 1
+ 142 18831
+ 127 37821
+ 450 37822
+ 450 18821
+ 142 37824
+ 598 37825
= 37826 1
+ 450 37821
+ 127 37828
+ 598 37824
+ 142 37830
= 37831 143
+ 598 1620
= 37833 37711
spec 27576 142 27577
spec 37834 18831 37835
refl 37829
law 37837
subst 37832 37828 37496 37836 37838
spec 37754 37821 37755
subst 37827 37829 37497 37839 37840
+ 18831 26826
+ 450 37842
+ 18821 26900
+ 598 37844
= 37845 1412
= 37844 1
+ 142 1429
+ 127 37848
+ 1466 37849
+ 450 1458
+ 142 37851
+ 1429 37852
= 37853 1
+ 1466 37848
+ 127 37855
+ 1429 37851
+ 142 37857
= 37858 143
+ 1429 1620
+ 450 26351
= 37860 37861
spec 37570 142 37571
spec 37862 1429 37863
refl 37856
law 37865
subst 37859 37855 37821 37864 37866
+ 1429 143
+ 142 26351
= 37868 37869
spec 37570 127 37571
spec 37870 37848 37871
subst 37854 37856 37822 37867 37872
+ 1429 26826
+ 1466 37874
+ 1458 26900
+ 1429 37876
= 37877 26351
= 37876 1
+ 127 17803
+ 1458 450
+ 142 37881
= 37882 143
spec 18847 142 18848
refl 37880
law 37885
subst 37883 17803 37848 37884 37886
+ 1458 143
+ 142 18834
= 37888 37889
+ 1420 8
+ 1420 1
+ 5 37892
= 37891 37893
all 37894
spec 34 1429 5378
spec 37895 127 37896
spec 37890 142 37897
subst 37879 37880 37849 37887 37898
refl 37875
law 37900
subst 37878 37874 37849 37899 37901
spec 18836 26826 18843
subst 37847 37875 37850 37902 37903
subst 37847 37850 37822 37873 37904
refl 37843
law 37906
subst 37846 37842 37822 37905 37907
spec 37590 26826 37591
subst 37820 37843 37823 37908 37909
subst 37820 37823 37497 37841 37910
refl 37816
law 37912
subst 37819 37815 37497 37911 37913
+ 37805 1
+ 17 37588
= 37915 37916
spec 30752 37495 30753
spec 37917 26826 37918
subst 37814 37816 37498 37914 37919
refl 37810
law 37921
subst 37813 37809 37498 37920 37922
+ 37806 1
+ 5 37915
= 37924 37925
spec 22 37538 30689
spec 37926 26826 37927
subst 37808 37810 37499 37923 37928
+ 37803 3329
+ 37806 4283
= 37931 37924
refl 37930
law 37933
subst 37932 3329 26826 27384 37934
= 37204 27388
= 37185 1
+ 37495 13
+ 37513 30658
= 37939 1
+ 1 37551
+ 450 37941
+ 17 18821
+ 5 37943
+ 598 37944
= 37945 1
+ 1 37552
+ 598 37943
+ 5 37948
= 37949 8
refl 37947
law 37951
subst 37950 37552 37538 37556 37952
spec 27242 37551 37761
subst 37946 37947 37803 37953 37954
+ 18831 13
+ 450 37956
+ 18821 30658
+ 598 37958
= 37959 1412
= 37958 1
+ 1 37563
+ 1466 37962
+ 17 1458
+ 5 37964
+ 1429 37965
= 37966 1
+ 1 37564
+ 1429 37964
+ 5 37969
= 37970 8
refl 37968
law 37972
subst 37971 37564 37551 37573 37973
spec 37570 1 37571
spec 37314 37563 37975
subst 37967 37968 37941 37974 37976
+ 1429 13
+ 1466 37978
+ 1458 30658
+ 1429 37980
= 37981 26351
= 37980 1
+ 1 37574
+ 5 17985
= 37985 8
refl 37984
law 37987
subst 37986 37574 37563 37578 37988
spec 37895 1 37896
spec 37569 5 37990
subst 37983 37984 37962 37989 37991
refl 37979
law 37993
subst 37982 37978 37962 37992 37994
spec 18836 13 18843
subst 37961 37979 37963 37995 37996
subst 37961 37963 37941 37977 37997
refl 37957
law 37999
subst 37960 37956 37941 37998 38000
spec 37590 13 37591
subst 37940 37957 37942 38001 38002
subst 37940 37942 37803 37955 38003
+ 37495 8
+ 37513 18
= 38006 37588
refl 38005
law 38008
subst 38007 8 13 30725 38009
+ 1 18
= 37185 38011
refl 3334
law 38013
subst 38012 3333 37495 37662 38014
subst 37937 38005 37938 38010 38015
subst 37937 37938 37803 38004 38016
refl 37180
law 38018
subst 37936 3334 37803 38017 38019
subst 37205 37930 37804 37935 38020
subst 37205 37804 37499 37929 38021
subst 37205 37499 37503 37802 38022
subst 37493 3330 17 37494 38023
subst 37486 3327 776 37489 38024
subst 37205 3319 37181 37484 38025
mp 37182 37203 38026
intro 38027
intro 38028
intro 38029
intro 38030
intro 38031
gen 38032
gen 38033
gen 38034
gen 38035
gen 38036
gen 38037
gen 38038
gen 38039
gen 38040
gen 38041
gen 38042
gen 38043
gen 38044
gen 38045
mp 3356 37179 38046
intro 38047
imp 3380 3492
imp 38049 89
imp 38050 89
all 38051
imp 25991 89
all 38053
imp 38054 89
imp 3073 38055
imp 38056 3087
imp 38057 89
imp 38058 19782
imp 36531 38059
imp 29782 1163
imp 38061 89
imp 38062 89
all 38063
imp 38064 89
imp 38065 36661
imp 38066 89
imp 38067 89
imp 2121 38068
imp 38069 89
imp 38070 89
imp 29752 38071
imp 38072 89
imp 38073 89
all 38074
imp 38075 89
imp 2794 38076
imp 38077 29810
imp 38078 89
imp 36675 119
imp 38079 38080
all 38081
spec 3231 1 5378
spec 3230 142 38083
spec 38082 127 38084
spec 38060 17 38085
imp 36510 1262
imp 38087 89
imp 38088 89
all 38089
imp 38090 89
imp 38091 3633
imp 38092 89
imp 38093 89
imp 17567 38094
imp 38095 89
imp 38096 89
imp 36495 38097
imp 38098 89
imp 38099 89
all 38100
imp 38101 89
imp 3073 38102
imp 38103 36529
imp 38104 89
imp 17172 2592
imp 1562 38106
= 648 6649
imp 38108 89
all 38109
imp 38110 89
+ 6654 142
= 17 38112
imp 38113 89
all 38114
imp 38115 89
imp 38116 89
imp 38111 38117
imp 38118 89
imp 38119 89
imp 17108 38120
imp 38121 89
imp 38122 89
imp 262 38123
imp 38124 89
imp 38125 89
all 38126
imp 38127 89
imp 38128 89
all 38129
imp 38130 89
imp 17119 119
imp 38131 38132
all 38133
spec 1402 450 5378
spec 38134 5 38135
spec 38107 1 38136
mp 1597 38137 5378
mp 3380 38138 5378
subst 38105 5 1 38139 5378
mp 3428 38086 38140
mp 3491 38141 5378
intro 38142
mp 3491 5378 5378
intro 38144
intro 38145
mp 38049 5378 38146
intro 38147
dne 38148
mp 3491 38143 38149
intro 38150
mp 38049 5378 37157
intro 38152
dne 38153
mp 3380 38151 38154
intro 38155
mp 38050 38156 5378
mp 27871 5378 38157
intro 38158
gen 38159
mp 38052 5378 38160
intro 38161
dne 38162
intro 38163
mp 3277 5378 5378
intro 38165
intro 38166
mp 3279 5378 38167
intro 38168
dne 38169
mp 3277 38164 38170
intro 38171
mp 3243 5378 5378
intro 38173
intro 38174
mp 3279 5378 38175
intro 38176
dne 38177
mp 3243 38172 38178
intro 38179
mp 3280 38180 5378
mp 37 5378 38181
intro 38182
gen 38183
mp 3282 5378 38184
intro 38185
dne 38186
intro 38187
intro 38188
gen 38189
gen 38190
gen 38191
gen 38192
mp 3316 38048 38193
intro 38194
mp 3223 5378 5378
intro 38196
intro 38197
mp 3225 5378 38198
intro 38199
dne 38200
mp 1284 38201 5378
subst 4088 1 0 38202 16211
mp 1285 5378 5378
intro 38204
intro 38205
mp 3204 5378 38206
intro 38207
dne 38208
mp 1284 38209 5378
subst 2592 0 1 38203 38210
mp 119 5378 38211
intro 38212
imp 2095 2999
imp 38214 89
imp 38215 89
all 38216
imp 38217 89
imp 2796 2068
imp 2030 38219
imp 38220 89
imp 38218 38221
imp 38222 89
imp 38223 89
imp 2803 38224
imp 38225 89
imp 38226 89
imp 3251 38227
imp 38228 89
imp 38229 89
all 38230
imp 38231 89
imp 2060 2999
imp 38233 89
imp 38234 89
all 38235
imp 38236 89
imp 38237 38221
imp 38238 89
imp 38239 89
imp 3861 38240
imp 38241 89
imp 38242 89
imp 3161 38243
imp 38244 89
imp 38245 89
all 38246
imp 38247 89
imp 38248 2592
imp 38232 38249
imp 4151 15131
imp 38251 89
imp 38252 89
all 38253
imp 38254 89
imp 15137 2307
imp 2261 38256
imp 38257 89
imp 38255 38258
imp 38259 89
imp 38260 89
imp 33730 38261
imp 38262 89
imp 38263 89
imp 4137 38264
imp 38265 89
imp 38266 89
all 38267
imp 38268 89
imp 2295 15131
imp 38270 89
imp 38271 89
all 38272
imp 38273 89
imp 38274 38258
imp 38275 89
imp 38276 89
imp 15115 38277
imp 38278 89
imp 38279 89
imp 2280 38280
imp 38281 89
imp 38282 89
all 38283
imp 38284 89
imp 38285 119
imp 38269 38286
all 38287
imp 2873 1163
imp 38289 89
imp 38290 89
all 38291
imp 38292 89
imp 1173 2883
imp 2783 38294
imp 38295 89
imp 38293 38296
imp 38297 89
imp 38298 89
imp 2121 38299
imp 38300 89
imp 38301 89
imp 2858 38302
imp 38303 89
imp 38304 89
all 38305
imp 38306 89
imp 3033 1163
imp 38308 89
imp 38309 89
all 38310
imp 38311 89
imp 38312 38296
imp 38313 89
imp 38314 89
imp 1131 38315
imp 38316 89
imp 38317 89
imp 3019 38318
imp 38319 89
imp 38320 89
all 38321
imp 38322 89
imp 38323 119
imp 38307 38324
all 38325
all 38326
spec 3182 17 5378
spec 38327 127 38328
spec 38288 5 38329
spec 38250 1 38330
mp 3203 5378 5378
intro 38332
intro 38333
mp 3204 5378 38334
intro 38335
dne 38336
mp 1244 38337 5378
mp 3202 38331 38338
mp 3222 5378 5378
intro 38340
intro 38341
mp 3225 5378 38342
intro 38343
dne 38344
mp 1244 38345 5378
mp 3221 38339 38346
mp 119 5378 38347
intro 38348
mp 1284 38213 38349
intro 38350
dne 38351
intro 38352
intro 38353
gen 38354
gen 38355
gen 38356
gen 38357
mp 3232 38195 38358
intro 38359
imp 4151 2297
imp 38361 89
imp 38362 89
all 38363
imp 38364 89
imp 38365 2310
imp 38366 89
imp 38367 89
imp 2859 38368
imp 38369 89
imp 38370 89
imp 4137 38371
imp 38372 89
imp 38373 89
all 38374
= 2136 450
imp 38376 89
imp 2250 38377
imp 38378 89
imp 38379 89
all 38380
imp 38381 89
= 2263 17
imp 38383 89
all 38384
imp 38385 89
imp 38386 89
imp 2262 38387
imp 2261 38388
imp 38389 89
imp 38382 38390
imp 38391 89
imp 38392 89
imp 2220 38393
imp 38394 89
imp 38395 89
imp 2219 38396
imp 38397 89
imp 2833 2999
imp 38399 89
imp 38400 89
all 38401
imp 38402 89
imp 38403 3007
imp 38404 89
imp 38405 89
imp 2803 38406
imp 38407 89
imp 38408 89
imp 2802 38409
imp 38410 89
imp 38411 27896
imp 36351 38412
= 3743 605
imp 38414 89
imp 34548 38415
imp 38416 89
imp 38417 89
all 38418
imp 38419 89
= 26923 142
imp 38421 89
all 38422
imp 38423 89
imp 38424 89
imp 15137 38425
imp 28132 38426
imp 38427 89
imp 38420 38428
imp 38429 89
imp 38430 89
imp 34534 38431
imp 38432 89
imp 38433 89
imp 34533 38434
imp 38435 89
imp 33227 27909
imp 38436 38437
all 38438
imp 4980 5005
imp 30841 33782
imp 38441 89
imp 38442 89
all 38443
imp 38444 89
imp 38445 33795
imp 38446 89
imp 38447 89
imp 38440 38448
imp 38449 89
imp 38450 89
imp 30827 38451
imp 38452 89
imp 33286 27927
imp 38453 38454
all 38455
all 38456
imp 28356 33862
imp 38458 89
imp 38459 89
all 38460
imp 38461 89
imp 38462 33875
imp 38463 89
imp 38464 89
imp 26967 38465
imp 38466 89
imp 38467 89
imp 28326 38468
imp 38469 89
= 64 809
imp 38471 89
imp 30399 38472
imp 38473 89
imp 38474 89
all 38475
imp 38476 89
imp 33859 28371
imp 28365 38478
imp 38479 89
imp 38477 38480
imp 38481 89
imp 38482 89
imp 26593 38483
imp 38484 89
imp 38485 89
imp 30383 38486
imp 38487 89
imp 38488 2319
imp 38470 38489
all 38490
all 38491
all 38492
imp 28524 2252
imp 38494 89
imp 38495 89
all 38496
imp 38497 89
imp 2262 33977
imp 28533 38499
imp 38500 89
imp 38498 38501
imp 38502 89
imp 38503 89
imp 2220 38504
imp 38505 89
imp 38506 89
imp 28494 38507
imp 38508 89
imp 36871 2319
imp 38509 38510
all 38511
all 38512
all 38513
all 38514
spec 2326 450 5378
spec 38515 142 38516
spec 38493 127 38517
spec 38457 5 38518
spec 38439 17 38519
spec 38413 1 38520
mp 38398 38521 5378
mp 38373 38522 5378
mp 27871 5378 38523
intro 38524
gen 38525
mp 38375 5378 38526
intro 38527
dne 38528
mp 37 5378 38529
intro 38530
gen 38531
mp 3159 5378 38532
intro 38533
dne 38534
intro 38535
intro 38536
gen 38537
gen 38538
gen 38539
gen 38540
mp 3183 38360 38541
intro 38542
imp 3243 89
all 38544
spec 903 127 5378
imp 1237 89
all 38547
spec 903 17 5378
= 0 142
imp 38550 89
= 2 450
imp 38552 89
all 38553
imp 38554 89
spec 27830 142 27831
spec 112 142 5378
mp 38555 38556 38557
spec 36972 17 36973
mp 1562 38559 5378
mp 579 15748 38560
mp 15747 38561 15783
intro 38562
= 82 0
subst 3381 142 0 5378 15794
* 69 0
= 38566 1
* 64 0
mul0 64
law 38569
* 1 0
= 38566 38571
* 59 0
refl 38573
law 38574
subst 38572 59 64 34491 38575
subst 38567 38568 0 38570 38576
subst 38564 0 142 38565 38577
* 69 450
= 1 38579
= 5124 605
imp 38581 89
all 38582
imp 38583 89
imp 38584 2795
= 2797 776
imp 38586 89
all 38587
imp 38588 89
+ 1418 127
= 38590 1527
imp 4734 301
all 38592
all 38593
= 1428 4740
imp 38595 89
all 38596
imp 38597 89
+ 4745 450
= 17 38599
imp 38600 89
all 38601
imp 38602 89
imp 38603 89
imp 38598 38604
imp 38605 89
imp 38606 89
imp 38594 38607
imp 38608 89
imp 38609 89
imp 262 38610
imp 38611 89
imp 38612 89
all 38613
imp 38614 89
imp 38615 89
all 38616
imp 38617 89
= 648 1432
imp 38619 89
all 38620
imp 38621 89
+ 1437 142
= 17 38623
imp 38624 89
all 38625
imp 38626 89
imp 38627 89
imp 38622 38628
imp 38629 89
imp 38630 89
imp 1427 38631
imp 38632 89
imp 38633 89
imp 262 38634
imp 38635 89
imp 38636 89
all 38637
imp 38638 89
imp 38639 89
all 38640
imp 38641 89
* 59 809
= 38643 17
imp 38644 89
imp 1237 38645
imp 38646 89
imp 38647 89
imp 38642 38648
imp 38649 89
imp 38650 89
imp 38618 38651
imp 38652 89
imp 38653 89
imp 38591 38654
imp 38655 89
imp 38656 89
all 38657
imp 38658 89
imp 38659 89
all 38660
imp 38661 89
imp 38662 89
all 38663
imp 38664 89
imp 38665 89
all 38666
imp 38667 89
imp 38589 38668
imp 38669 89
imp 38585 38670
imp 38671 89
= 1949 605
= 5058 6649
imp 38674 89
all 38675
imp 38676 89
+ 6654 598
= 17 38678
imp 38679 89
all 38680
imp 38681 89
imp 38682 89
imp 38677 38683
imp 38684 89
imp 38685 89
imp 17108 38686
imp 38687 89
imp 38688 89
imp 262 38689
imp 38690 89
imp 38691 89
all 38692
imp 38693 89
imp 38694 89
all 38695
imp 38696 89
* 70 450
= 38698 127
imp 3243 38699
imp 1562 38700
imp 38697 38701
imp 38673 38702
imp 38672 38703
= 20831 776
imp 38705 89
all 38706
imp 38707 89
imp 38708 5005
= 4337 809
imp 38710 89
all 38711
imp 38712 89
= 22156 1466
imp 4632 301
all 38715
all 38716
= 1428 4638
imp 38718 89
all 38719
imp 38720 89
+ 4643 450
= 17 38722
imp 38723 89
all 38724
imp 38725 89
imp 38726 89
imp 38721 38727
imp 38728 89
imp 38729 89
imp 38717 38730
imp 38731 89
imp 38732 89
imp 262 38733
imp 38734 89
imp 38735 89
all 38736
imp 38737 89
imp 38738 89
all 38739
imp 38740 89
= 648 4740
imp 38742 89
all 38743
imp 38744 89
+ 4745 142
= 17 38746
imp 38747 89
all 38748
imp 38749 89
imp 38750 89
imp 38745 38751
imp 38752 89
imp 38753 89
imp 38594 38754
imp 38755 89
imp 38756 89
imp 262 38757
imp 38758 89
imp 38759 89
all 38760
imp 38761 89
imp 38762 89
all 38763
imp 38764 89
* 59 1418
= 38766 17
imp 38767 89
imp 1237 38768
imp 38769 89
imp 38770 89
imp 38765 38771
imp 38772 89
imp 38773 89
imp 38741 38774
imp 38775 89
imp 38776 89
imp 38714 38777
imp 38778 89
imp 38779 89
all 38780
imp 38781 89
imp 38782 89
all 38783
imp 38784 89
imp 38785 89
all 38786
imp 38787 89
imp 38788 89
all 38789
imp 38790 89
imp 38713 38791
imp 38792 89
imp 38709 38793
imp 38794 89
= 3754 776
= 1405 1674
imp 38797 89
all 38798
imp 38799 89
+ 1679 605
= 17 38801
imp 38802 89
all 38803
imp 38804 89
imp 38805 89
imp 38800 38806
imp 38807 89
imp 38808 89
imp 1671 38809
imp 38810 89
imp 38811 89
imp 262 38812
imp 38813 89
imp 38814 89
all 38815
imp 38816 89
imp 38817 89
all 38818
imp 38819 89
* 59 598
= 38821 142
imp 3380 38822
imp 38131 38823
imp 38820 38824
imp 38796 38825
imp 38795 38826
all 38827
= 21079 809
imp 38829 89
all 38830
imp 38831 89
imp 38832 4980
= 24774 1418
imp 38834 89
all 38835
imp 38836 89
= 17617 1429
= 1428 4523
imp 38839 89
all 38840
imp 38841 89
+ 4528 450
= 17 38843
imp 38844 89
all 38845
imp 38846 89
imp 38847 89
imp 38842 38848
imp 38849 89
imp 38850 89
imp 22425 38851
imp 38852 89
imp 38853 89
imp 262 38854
imp 38855 89
imp 38856 89
all 38857
imp 38858 89
imp 38859 89
all 38860
imp 38861 89
= 648 4638
imp 38863 89
all 38864
imp 38865 89
+ 4643 142
= 17 38867
imp 38868 89
all 38869
imp 38870 89
imp 38871 89
imp 38866 38872
imp 38873 89
imp 38874 89
imp 38717 38875
imp 38876 89
imp 38877 89
imp 262 38878
imp 38879 89
imp 38880 89
all 38881
imp 38882 89
imp 38883 89
all 38884
imp 38885 89
* 59 1527
= 38887 17
imp 38888 89
imp 1237 38889
imp 38890 89
imp 38891 89
imp 38886 38892
imp 38893 89
imp 38894 89
imp 38862 38895
imp 38896 89
imp 38897 89
imp 38838 38898
imp 38899 89
imp 38900 89
all 38901
imp 38902 89
imp 38903 89
all 38904
imp 38905 89
imp 38906 89
all 38907
imp 38908 89
imp 38909 89
all 38910
imp 38911 89
imp 38837 38912
imp 38913 89
imp 38833 38914
imp 38915 89
= 1938 809
= 1428 1469
imp 38918 89
all 38919
imp 38920 89
+ 1474 450
= 17 38922
imp 38923 89
all 38924
imp 38925 89
imp 38926 89
imp 38921 38927
imp 38928 89
imp 38929 89
imp 1465 38930
imp 38931 89
imp 38932 89
imp 262 38933
imp 38934 89
imp 38935 89
all 38936
imp 38937 89
imp 38938 89
all 38939
imp 38940 89
imp 17172 1701
imp 1699 38942
imp 38941 38943
imp 38917 38944
imp 38916 38945
all 38946
all 38947
+ 1672 1
= 38949 1418
imp 38950 89
all 38951
imp 38952 89
imp 38953 6842
= 24822 1527
imp 38955 89
all 38956
imp 38957 89
+ 1429 127
= 38959 1458
= 1428 4601
imp 38961 89
all 38962
imp 38963 89
+ 4606 450
= 17 38965
imp 38966 89
all 38967
imp 38968 89
imp 38969 89
imp 38964 38970
imp 38971 89
imp 38972 89
imp 4598 38973
imp 38974 89
imp 38975 89
imp 262 38976
imp 38977 89
imp 38978 89
all 38979
imp 38980 89
imp 38981 89
all 38982
imp 38983 89
= 648 4523
imp 38985 89
all 38986
imp 38987 89
+ 4528 142
= 17 38989
imp 38990 89
all 38991
imp 38992 89
imp 38993 89
imp 38988 38994
imp 38995 89
imp 38996 89
imp 22425 38997
imp 38998 89
imp 38999 89
imp 262 39000
imp 39001 89
imp 39002 89
all 39003
imp 39004 89
imp 39005 89
all 39006
imp 39007 89
* 59 1466
= 39009 17
imp 39010 89
imp 1237 39011
imp 39012 89
imp 39013 89
imp 39008 39014
imp 39015 89
imp 39016 89
imp 38984 39017
imp 39018 89
imp 39019 89
imp 38960 39020
imp 39021 89
imp 39022 89
all 39023
imp 39024 89
imp 39025 89
all 39026
imp 39027 89
imp 39028 89
all 39029
imp 39030 89
imp 39031 89
all 39032
imp 39033 89
imp 38958 39034
imp 39035 89
imp 38954 39036
imp 39037 89
imp 1237 1496
imp 1494 39039
imp 1457 39040
imp 1419 39041
imp 39038 39042
all 39043
all 39044
all 39045
= 4901 1527
imp 39047 89
all 39048
imp 39049 89
imp 39050 1410
= 24872 1466
imp 39052 89
all 39053
imp 39054 89
+ 1458 127
= 39056 1420
= 1428 4448
imp 39058 89
all 39059
imp 39060 89
+ 4453 450
= 17 39062
imp 39063 89
all 39064
imp 39065 89
imp 39066 89
imp 39061 39067
imp 39068 89
imp 39069 89
imp 4444 39070
imp 39071 89
imp 39072 89
imp 262 39073
imp 39074 89
imp 39075 89
all 39076
imp 39077 89
imp 39078 89
all 39079
imp 39080 89
= 648 4601
imp 39082 89
all 39083
imp 39084 89
+ 4606 142
= 17 39086
imp 39087 89
all 39088
imp 39089 89
imp 39090 89
imp 39085 39091
imp 39092 89
imp 39093 89
imp 4598 39094
imp 39095 89
imp 39096 89
imp 262 39097
imp 39098 89
imp 39099 89
all 39100
imp 39101 89
imp 39102 89
all 39103
imp 39104 89
imp 39105 1500
imp 39106 89
imp 39107 89
imp 39081 39108
imp 39109 89
imp 39110 89
imp 39057 39111
imp 39112 89
imp 39113 89
all 39114
imp 39115 89
imp 39116 89
all 39117
imp 39118 89
imp 39119 89
all 39120
imp 39121 89
imp 39122 89
all 39123
imp 39124 89
imp 39055 39125
imp 39126 89
imp 39051 39127
imp 39128 89
imp 38642 1600
imp 38618 39130
imp 38591 39131
imp 39129 39132
all 39133
all 39134
all 39135
all 39136
= 22578 598
imp 39138 89
all 39139
imp 39140 89
imp 39141 1410
= 1412 1429
imp 39143 89
all 39144
imp 39145 89
= 1417 4420
= 1428 5344
imp 39148 89
all 39149
imp 39150 89
+ 5349 450
= 17 39152
imp 39153 89
all 39154
imp 39155 89
imp 39156 89
imp 39151 39157
imp 39158 89
imp 39159 89
imp 5341 39160
imp 39161 89
imp 39162 89
imp 262 39163
imp 39164 89
imp 39165 89
all 39166
imp 39167 89
imp 39168 89
all 39169
imp 39170 89
imp 39171 1503
imp 39172 89
imp 39173 89
imp 39147 39174
imp 39175 89
imp 39176 89
all 39177
imp 39178 89
imp 39179 89
all 39180
imp 39181 89
imp 39182 89
all 39183
imp 39184 89
imp 39185 89
all 39186
imp 39187 89
imp 39146 39188
imp 39189 89
imp 39142 39190
imp 39191 89
= 1525 1466
imp 38741 1601
imp 39193 39194
imp 39192 39195
all 39196
all 39197
all 39198
all 39199
all 39200
spec 1610 598 5378
spec 39201 450 39202
spec 39137 142 39203
spec 39046 127 39204
spec 38948 17 39205
spec 38828 5 39206
spec 38704 1 39207
mp 1524 39208 5378
mp 1526 39209 5378
mp 1562 39210 5378
mp 1597 39211 5378
mp 1237 39212 5378
refl 1598
law 39214
subst 38580 1598 17 39213 39215
subst 19149 1598 0 38578 39216
mp 1023 38563 39217
intro 39218
subst 206 0 142 5378 27836
mp 1410 39219 39220
intro 39221
mp 38551 38558 39222
mp 31298 5378 39223
intro 39224
gen 39225
mp 38548 38549 39226
intro 39227
dne 39228
mp 445 5378 39229
intro 39230
gen 39231
mp 38545 38546 39232
intro 39233
dne 39234
mp 579 5378 39235
intro 39236
gen 39237
mp 38545 38546 39238
intro 39239
dne 39240
mp 326 5378 39241
intro 39242
gen 39243
mp 460 5378 39244
intro 39245
dne 39246
intro 39247
intro 39248
gen 39249
gen 39250
gen 39251
mp 3141 38543 39252
intro 39253
imp 1349 330
all 39255
imp 3102 39256
all 39257
imp 1323 330
all 39259
ind 3102
spec 1324 1 5378
mp 1323 39262 5378
subst 4088 1 51 39263 16211
spec 321 0 5378
subst 330 51 1 39264 39265
intro 39266
gen 39267
mp 39260 39261 39268
imp 34703 301
all 39270
all 39271
imp 39272 34723
imp 39273 89
imp 39274 89
imp 262 39275
imp 39276 89
imp 39277 89
all 39278
imp 39279 89
imp 39280 89
all 39281
imp 39282 89
= 5 389
imp 39284 89
imp 1237 39285
imp 39286 89
imp 39287 89
all 39288
imp 39289 89
imp 39283 39290
spec 1373 5 5378
spec 39291 1 39292
mp 1349 39293 5378
subst 1118 5 1364 5378 17429
= 317 384
imp 39296 89
all 39297
imp 39298 89
= 317 647
imp 39300 89
all 39301
imp 39302 89
= 317 654
imp 39304 89
all 39305
imp 39306 89
imp 330 39307
imp 39303 39308
spec 337 183 5378
spec 39309 1 39310
spec 321 17 5378
mp 39299 39311 39312
imp 1237 330
spec 39314 1 5378
mp 1363 39315 5378
mp 330 39313 39316
subst 330 1364 5 39295 39317
intro 39318
mp 1365 5378 5378
intro 39320
intro 39321
mp 1367 5378 39322
intro 39323
dne 39324
mp 1365 39319 39325
intro 39326
mp 1363 5378 5378
intro 39328
intro 39329
mp 1367 5378 39330
intro 39331
dne 39332
mp 1363 39327 39333
intro 39334
mp 1368 39335 5378
mp 326 5378 39336
intro 39337
gen 39338
mp 1370 39294 39339
intro 39340
dne 39341
intro 39342
gen 39343
intro 39344
gen 39345
mp 39258 39269 39346
mp 3103 39254 39347
intro 39348
= 1 18
= 13 0
mp 3081 5378 5378
intro 39352
intro 39353
mp 3083 5378 39354
intro 39355
dne 39356
mp 3075 39357 5378
subst 1118 5 0 39358 17429
= 2 0
mp 3086 5378 5378
intro 39361
intro 39362
mp 3088 5378 39363
intro 39364
dne 39365
mp 3075 39366 5378
subst 4088 1 0 39367 16211
add0 0
law 39369
subst 39360 0 1 39368 39370
subst 39351 0 5 39359 39371
refl 8
law 39373
subst 39350 8 0 39372 39374
mp 3076 5378 5378
intro 39376
intro 39377
mp 3078 5378 39378
intro 39379
dne 39380
mp 3075 39381 5378
subst 19149 0 8 39375 39382
mp 3050 5378 39383
intro 39384
imp 33133 1410
imp 36629 33136
imp 39387 89
imp 39388 89
all 39389
imp 39390 89
imp 33142 29792
imp 28132 39392
imp 39393 89
imp 39391 39394
imp 39395 89
imp 39396 89
imp 39386 39397
imp 39398 89
imp 39399 89
imp 36614 39400
imp 39401 89
imp 39402 89
all 39403
imp 39404 89
imp 33448 15131
imp 39406 89
imp 39407 89
all 39408
imp 39409 89
imp 39410 33219
imp 39411 89
imp 39412 89
imp 36357 39413
imp 39414 89
imp 39415 89
imp 33432 39416
imp 39417 89
imp 39418 89
all 39419
imp 39420 89
imp 29840 2999
imp 39422 89
imp 39423 89
all 39424
imp 39425 89
imp 2796 29792
imp 28132 39427
imp 39428 89
imp 39426 39429
imp 39430 89
imp 39431 89
imp 3861 39432
imp 39433 89
imp 39434 89
imp 29824 39435
imp 39436 89
imp 39437 89
all 39438
imp 39439 89
= 127 25
imp 39440 39441
imp 39421 39442
imp 39405 39443
= 4103 0
imp 39445 2795
= 64 3596
imp 39447 89
imp 28840 39448
imp 39449 89
imp 39450 89
all 39451
imp 39452 89
imp 39445 89
imp 39454 28192
imp 28187 39455
imp 39456 89
imp 39453 39457
imp 39458 89
imp 39459 89
imp 39446 39460
imp 39461 89
imp 39462 89
imp 28826 39463
imp 39464 89
imp 39465 89
all 39466
imp 39467 89
imp 28178 16091
imp 39469 89
imp 39470 89
all 39471
imp 39472 89
imp 39473 33278
imp 39474 89
imp 39475 89
imp 26556 39476
imp 39477 89
imp 39478 89
imp 28148 39479
imp 39480 89
imp 39481 89
all 39482
imp 39483 89
imp 30272 15131
imp 39485 89
imp 39486 89
all 39487
imp 39488 89
imp 15137 28192
imp 28187 39490
imp 39491 89
imp 39489 39492
imp 39493 89
imp 39494 89
imp 15115 39495
imp 39496 89
imp 39497 89
imp 30258 39498
imp 39499 89
imp 39500 89
all 39501
imp 39502 89
= 142 8
imp 39503 39504
imp 39484 39505
imp 39468 39506
all 39507
= 3596 0
imp 39509 1130
= 64 4095
imp 39511 89
imp 28356 39512
imp 39513 89
imp 39514 89
all 39515
imp 39516 89
imp 39509 89
imp 39518 28371
imp 28365 39519
imp 39520 89
imp 39517 39521
imp 39522 89
imp 39523 89
imp 39510 39524
imp 39525 89
imp 39526 89
imp 28326 39527
imp 39528 89
imp 39529 89
all 39530
imp 39531 89
imp 6842 1023
imp 28412 38472
imp 39534 89
imp 39535 89
all 39536
imp 39537 89
imp 39538 38480
imp 39539 89
imp 39540 89
imp 39533 39541
imp 39542 89
imp 39543 89
imp 28398 39544
imp 39545 89
imp 39546 89
all 39547
imp 39548 89
imp 30399 16091
imp 39550 89
imp 39551 89
all 39552
imp 39553 89
imp 16097 28371
imp 28365 39555
imp 39556 89
imp 39554 39557
imp 39558 89
imp 39559 89
imp 16089 39560
imp 39561 89
imp 39562 89
imp 30383 39563
imp 39564 89
imp 39565 89
all 39566
imp 39567 89
imp 39568 3050
imp 39549 39569
imp 39532 39570
all 39571
all 39572
= 24811 0
imp 39574 1130
= 64 24855
imp 39576 89
imp 28524 39577
imp 39578 89
imp 39579 89
all 39580
imp 39581 89
imp 39574 89
imp 39583 28539
imp 28533 39584
imp 39585 89
imp 39582 39586
imp 39587 89
imp 39588 89
imp 39575 39589
imp 39590 89
imp 39591 89
imp 28494 39592
imp 39593 89
imp 39594 89
all 39595
imp 39596 89
imp 4783 1023
= 64 1418
imp 39599 89
imp 28580 39600
imp 39601 89
imp 39602 89
all 39603
imp 39604 89
imp 33964 28539
imp 28533 39606
imp 39607 89
imp 39605 39608
imp 39609 89
imp 39610 89
imp 39598 39611
imp 39612 89
imp 39613 89
imp 28566 39614
imp 39615 89
imp 39616 89
all 39617
imp 39618 89
imp 36874 3050
imp 39619 39620
imp 39597 39621
all 39622
all 39623
all 39624
imp 207 39625
imp 2796 39626
imp 2794 39627
imp 33696 3050
imp 36926 39629
imp 36904 39630
all 39631
all 39632
all 39633
imp 207 39634
imp 1268 39635
imp 28143 39636
all 39637
spec 3061 450 5378
spec 39638 142 39639
spec 39628 127 39640
mp 3073 39641 5378
mp 2262 39642 5378
mp 1173 39643 5378
spec 39573 17 39644
spec 39508 5 39645
spec 39444 1 39646
mp 3074 5378 5378
intro 39648
intro 39649
mp 3078 5378 39650
intro 39651
dne 39652
mp 3073 39653 5378
mp 2996 39647 39654
mp 3080 5378 5378
intro 39656
intro 39657
mp 3083 5378 39658
intro 39659
dne 39660
mp 3073 39661 5378
mp 3018 39655 39662
mp 3085 5378 5378
intro 39664
intro 39665
mp 3088 5378 39666
intro 39667
dne 39668
mp 3073 39669 5378
mp 3049 39663 39670
mp 3050 5378 39671
intro 39672
mp 3075 39385 39673
intro 39674
dne 39675
intro 39676
intro 39677
intro 39678
gen 39679
gen 39680
gen 39681
intro 39682
intro 39683
gen 39684
gen 39685
gen 39686
mp 3100 39349 39687
intro 39688
= 127 18
imp 29782 2999
imp 39691 89
imp 39692 89
all 39693
imp 39694 89
imp 39695 39429
imp 39696 89
imp 39697 89
imp 2997 39698
imp 39699 89
imp 39700 89
imp 29752 39701
imp 39702 89
imp 39703 89
all 39704
= 142 2895
imp 39509 1021
imp 30399 39512
imp 39708 89
imp 39709 89
all 39710
imp 39711 89
imp 39712 39521
imp 39713 89
imp 39714 89
imp 39707 39715
imp 39716 89
imp 39717 89
imp 30383 39718
imp 39719 89
imp 39720 89
all 39721
imp 39722 89
= 1 3329
imp 39723 39724
imp 29751 2896
imp 33133 2896
imp 2904 29768
all 39728
all 39729
imp 39730 2925
imp 39731 89
imp 39732 89
imp 262 39733
imp 39734 89
imp 39735 89
all 39736
imp 39737 89
imp 39738 89
all 39739
imp 39740 89
= 2937 4103
imp 39742 89
imp 39741 39743
imp 39744 89
imp 39745 89
all 39746
imp 39747 89
= 26923 69
imp 39749 89
all 39750
imp 39751 89
imp 39752 89
imp 33142 39753
imp 28132 39754
imp 39755 89
imp 39748 39756
imp 39757 89
imp 39758 89
imp 39727 39759
imp 39760 89
imp 39761 89
imp 39726 39762
imp 39763 89
= 3329 0
imp 28147 39765
imp 39445 39765
imp 1792 28164
all 39768
all 39769
imp 39770 1813
imp 39771 89
imp 39772 89
imp 262 39773
imp 39774 89
imp 39775 89
all 39776
imp 39777 89
imp 39778 89
all 39779
imp 39780 89
imp 39781 39448
imp 39782 89
imp 39783 89
all 39784
imp 39785 89
imp 39786 39457
imp 39787 89
imp 39788 89
imp 39767 39789
imp 39790 89
imp 39791 89
imp 39766 39792
imp 39793 89
= 4095 0
imp 39795 1021
= 64 3587
imp 39797 89
imp 30530 39798
imp 39799 89
imp 39800 89
all 39801
imp 39802 89
imp 39795 89
imp 39804 28539
imp 28533 39805
imp 39806 89
imp 39803 39807
imp 39808 89
imp 39809 89
imp 39796 39810
imp 39811 89
imp 39812 89
imp 30514 39813
imp 39814 89
imp 39815 89
all 39816
imp 39817 89
= 1 4283
imp 39818 39819
all 39820
imp 39794 39821
= 3587 0
imp 39823 1021
= 64 26284
imp 39825 89
imp 31221 39826
imp 39827 89
imp 39828 89
all 39829
imp 39830 89
imp 39823 89
imp 39832 28709
imp 28703 39833
imp 39834 89
imp 39831 39835
imp 39836 89
imp 39837 89
imp 39824 39838
imp 39839 89
imp 39840 89
imp 31207 39841
imp 39842 89
imp 39843 89
all 39844
imp 39845 89
imp 39846 1118
all 39847
imp 39720 39848
all 39849
imp 30530 1076
imp 39851 89
imp 39852 89
all 39853
imp 39854 89
imp 1086 28539
imp 28533 39856
imp 39857 89
imp 39855 39858
imp 39859 89
imp 39860 89
imp 1024 39861
imp 39862 89
imp 39863 89
imp 30514 39864
imp 39865 89
imp 29144 1021
imp 1028 29161
all 39868
all 39869
imp 39870 1063
imp 39871 89
imp 39872 89
imp 262 39873
imp 39874 89
imp 39875 89
all 39876
imp 39877 89
imp 39878 89
all 39879
imp 39880 89
imp 39881 2297
imp 39882 89
imp 39883 89
all 39884
imp 39885 89
imp 2262 29190
imp 29184 39887
imp 39888 89
imp 39886 39889
imp 39890 89
imp 39891 89
imp 2281 39892
imp 39893 89
imp 39894 89
imp 39867 39895
imp 39896 89
imp 39897 89
all 39898
imp 39899 89
imp 39900 1118
all 39901
imp 39866 39902
all 39903
all 39904
spec 2336 605 5378
spec 39905 2938 39906
spec 39850 2895 39907
spec 39822 59 39908
imp 33448 33732
imp 39910 89
imp 39911 89
all 39912
imp 39913 89
imp 39914 33745
imp 39915 89
imp 39916 89
imp 36357 39917
imp 39918 89
imp 39919 89
imp 33432 39920
imp 39921 89
imp 4980 1410
imp 28283 33782
imp 39924 89
imp 39925 89
all 39926
imp 39927 89
imp 39928 33795
imp 39929 89
imp 39930 89
imp 39923 39931
imp 39932 89
imp 39933 89
imp 28269 39934
imp 39935 89
imp 29923 15131
imp 39937 89
imp 39938 89
all 39939
imp 39940 89
imp 39941 39492
imp 39942 89
imp 39943 89
imp 36357 39944
imp 39945 89
imp 39946 89
imp 29909 39947
imp 39948 89
* 1 163
= 39950 3596
imp 39951 89
imp 39781 39952
imp 39953 89
imp 39954 89
all 39955
imp 39956 89
= 27410 163
imp 39958 89
all 39959
imp 39960 89
imp 39961 89
imp 39454 39962
imp 28187 39963
imp 39964 89
imp 39957 39965
imp 39966 89
imp 39967 89
imp 39767 39968
imp 39969 89
imp 39970 89
imp 39766 39971
imp 39972 89
imp 39949 39973
imp 39936 39974
imp 15137 39975
imp 16097 39976
imp 28321 39977
imp 6842 2795
= 2136 809
imp 39980 89
imp 30041 39981
imp 39982 89
imp 39983 89
all 39984
imp 39985 89
= 28366 17
imp 39987 89
all 39988
imp 39989 89
imp 39990 89
imp 33859 39991
imp 28365 39992
imp 39993 89
imp 39986 39994
imp 39995 89
imp 39996 89
imp 39979 39997
imp 39998 89
imp 39999 89
imp 30027 40000
imp 40001 89
imp 30190 16091
imp 40003 89
imp 40004 89
all 40005
imp 40006 89
imp 40007 39557
imp 40008 89
imp 40009 89
imp 39923 40010
imp 40011 89
imp 40012 89
imp 30176 40013
imp 40014 89
imp 28325 26517
imp 39509 26517
= 184 3320
imp 40018 89
all 40019
imp 40020 89
imp 40021 28342
all 40022
all 40023
s 1626
* 40025 5
s 40026
= 751 40027
imp 40028 89
all 40029
imp 40030 89
* 1 40027
+ 40032 127
= 17 40033
imp 40034 89
all 40035
imp 40036 89
imp 40037 89
imp 40031 40038
imp 40039 89
imp 40040 89
imp 40024 40041
imp 40042 89
imp 40043 89
imp 262 40044
imp 40045 89
imp 40046 89
all 40047
imp 40048 89
imp 40049 89
all 40050
imp 40051 89
= 2937 4095
imp 40053 89
imp 40052 40054
imp 40055 89
imp 40056 89
all 40057
imp 40058 89
= 28366 69
imp 40060 89
all 40061
imp 40062 89
imp 40063 89
imp 39518 40064
imp 28365 40065
imp 40066 89
imp 40059 40067
imp 40068 89
imp 40069 89
imp 40017 40070
imp 40071 89
imp 40072 89
imp 40016 40073
imp 40074 89
imp 40015 40075
imp 40002 40076
imp 16097 40077
imp 33859 40078
imp 28489 40079
all 40080
imp 28493 5005
imp 4783 5005
imp 6628 28510
all 40084
all 40085
imp 40086 6663
imp 40087 89
imp 40088 89
imp 262 40089
imp 40090 89
imp 40091 89
all 40092
imp 40093 89
imp 40094 89
all 40095
imp 40096 89
= 2136 1418
imp 40098 89
imp 40097 40099
imp 40100 89
imp 40101 89
all 40102
imp 40103 89
= 28534 17
imp 40105 89
all 40106
imp 40107 89
imp 40108 89
imp 33964 40109
imp 28533 40110
imp 40111 89
imp 40104 40112
imp 40113 89
imp 40114 89
imp 40083 40115
imp 40116 89
imp 40117 89
imp 40082 40118
imp 40119 89
imp 28580 38472
imp 40121 89
imp 40122 89
all 40123
imp 40124 89
imp 33859 28539
imp 28533 40126
imp 40127 89
imp 40125 40128
imp 40129 89
imp 40130 89
imp 39533 40131
imp 40132 89
imp 40133 89
imp 28566 40134
imp 40135 89
= 32950 0
imp 28493 40137
imp 39795 40137
= 184 37187
imp 40140 89
all 40141
imp 40142 89
imp 40143 28510
all 40144
all 40145
+ 1418 598
s 40147
* 40148 5
s 40149
= 751 40150
imp 40151 89
all 40152
imp 40153 89
* 1 40150
+ 40155 127
= 17 40156
imp 40157 89
all 40158
imp 40159 89
imp 40160 89
imp 40154 40161
imp 40162 89
imp 40163 89
imp 40146 40164
imp 40165 89
imp 40166 89
imp 262 40167
imp 40168 89
imp 40169 89
all 40170
imp 40171 89
imp 40172 89
all 40173
imp 40174 89
= 2937 3587
imp 40176 89
imp 40175 40177
imp 40178 89
imp 40179 89
all 40180
imp 40181 89
= 28534 69
imp 40183 89
all 40184
imp 40185 89
imp 40186 89
imp 39804 40187
imp 28533 40188
imp 40189 89
imp 40182 40190
imp 40191 89
imp 40192 89
imp 40139 40193
imp 40194 89
imp 40195 89
imp 40138 40196
imp 40197 89
imp 40136 40198
imp 40120 40199
imp 33859 40200
imp 33964 40201
imp 28659 40202
all 40203
all 40204
imp 4681 89
imp 4681 1130
= 2136 1527
imp 40208 89
imp 28694 40209
imp 40210 89
imp 40211 89
all 40212
imp 40213 89
= 28704 17
imp 40215 89
all 40216
imp 40217 89
imp 40218 89
imp 40206 40219
imp 28703 40220
imp 40221 89
imp 40214 40222
imp 40223 89
imp 40224 89
imp 40207 40225
imp 40226 89
imp 40227 89
imp 28664 40228
imp 40229 89
imp 28750 39600
imp 40231 89
imp 40232 89
all 40233
imp 40234 89
imp 33964 28709
imp 28703 40236
imp 40237 89
imp 40235 40238
imp 40239 89
imp 40240 89
imp 39598 40241
imp 40242 89
imp 40243 89
imp 28736 40244
imp 40245 89
imp 28663 2896
imp 39823 2896
imp 2904 28680
all 40249
all 40250
imp 40251 2925
imp 40252 89
imp 40253 89
imp 262 40254
imp 40255 89
imp 40256 89
all 40257
imp 40258 89
imp 40259 89
all 40260
imp 40261 89
= 2937 26284
imp 40263 89
imp 40262 40264
imp 40265 89
imp 40266 89
all 40267
imp 40268 89
= 28704 69
imp 40270 89
all 40271
imp 40272 89
imp 40273 89
imp 39832 40274
imp 28703 40275
imp 40276 89
imp 40269 40277
imp 40278 89
imp 40279 89
imp 40248 40280
imp 40281 89
imp 40282 89
imp 40247 40283
imp 40284 89
imp 40246 40285
imp 40230 40286
imp 33964 40287
imp 40206 40288
imp 29140 40289
all 40290
all 40291
all 40292
imp 4580 89
imp 4580 1130
= 2136 1466
imp 40296 89
imp 29175 40297
imp 40298 89
imp 40299 89
all 40300
imp 40301 89
= 29185 17
imp 40303 89
all 40304
imp 40305 89
imp 40306 89
imp 40294 40307
imp 29184 40308
imp 40309 89
imp 40302 40310
imp 40311 89
imp 40312 89
imp 40295 40313
imp 40314 89
imp 40315 89
imp 29145 40316
imp 40317 89
imp 29266 2297
imp 40319 89
imp 40320 89
all 40321
imp 40322 89
imp 40323 39889
imp 40324 89
imp 40325 89
imp 2859 40326
imp 40327 89
imp 40328 89
imp 29252 40329
imp 40330 89
imp 29144 2896
= 35390 0
imp 40333 2896
imp 2904 29161
all 40335
all 40336
imp 40337 2925
imp 40338 89
imp 40339 89
imp 262 40340
imp 40341 89
imp 40342 89
all 40343
imp 40344 89
imp 40345 89
all 40346
imp 40347 89
* 1466 450
= 2937 40349
imp 40350 89
imp 40348 40351
imp 40352 89
imp 40353 89
all 40354
imp 40355 89
imp 40333 89
= 29185 69
imp 40358 89
all 40359
imp 40360 89
imp 40361 89
imp 40357 40362
imp 29184 40363
imp 40364 89
imp 40356 40365
imp 40366 89
imp 40367 89
imp 40334 40368
imp 40369 89
imp 40370 89
imp 40332 40371
imp 40372 89
imp 40331 40373
imp 40318 40374
imp 2262 40375
imp 40294 40376
imp 31752 40377
all 40378
all 40379
all 40380
all 40381
= 59 1420
imp 40383 89
all 40384
imp 40385 89
= 1 1458
imp 1117 40387
imp 40386 40388
all 40389
imp 40390 89
imp 31796 40391
imp 40392 89
imp 31787 2835
imp 40394 89
imp 40395 89
all 40396
imp 40397 89
= 31797 17
imp 40399 89
all 40400
imp 40401 89
imp 40402 89
imp 2796 40403
imp 31796 40404
imp 40405 89
imp 40398 40406
imp 40407 89
imp 40408 89
imp 2803 40409
imp 40410 89
imp 40411 89
imp 31757 40412
imp 40413 89
imp 31878 2297
imp 40415 89
imp 40416 89
all 40417
imp 40418 89
imp 2262 31802
imp 31796 40420
imp 40421 89
imp 40419 40422
imp 40423 89
imp 40424 89
imp 2859 40425
imp 40426 89
imp 40427 89
imp 31864 40428
imp 40429 89
imp 31756 2896
imp 2904 31773
all 40432
all 40433
imp 40434 2925
imp 40435 89
imp 40436 89
imp 262 40437
imp 40438 89
imp 40439 89
all 40440
imp 40441 89
imp 40442 89
all 40443
imp 40444 89
imp 40445 2940
imp 40446 89
imp 40447 89
all 40448
imp 40449 89
= 31797 69
imp 40451 89
all 40452
imp 40453 89
imp 40454 89
imp 2946 40455
imp 31796 40456
imp 40457 89
imp 40450 40458
imp 40459 89
imp 40460 89
imp 2900 40461
imp 40462 89
imp 40463 89
imp 40431 40464
imp 40465 89
imp 40430 40466
imp 40414 40467
imp 2262 40468
imp 2796 40469
imp 40393 40470
all 40471
all 40472
all 40473
all 40474
all 40475
spec 2973 605 5378
spec 40476 598 40477
spec 40382 450 40478
spec 40293 127 40479
spec 40205 17 40480
spec 40081 5 40481
spec 39978 1 40482
mp 28143 40483 5378
mp 15137 40484 5378
mp 2796 40485 5378
mp 39922 40486 5378
mp 39703 40487 5378
mp 39764 39909 40488
spec 39725 142 40489
mp 39468 40490 5378
mp 39706 5378 40491
intro 40492
gen 40493
mp 39705 5378 40494
intro 40495
dne 40496
mp 39690 5378 40497
intro 40498
gen 40499
mp 3017 5378 40500
intro 40501
dne 40502
intro 40503
intro 40504
intro 40505
gen 40506
gen 40507
gen 40508
intro 40509
intro 40510
intro 40511
gen 40512
gen 40513
gen 40514
mp 3062 39689 40515
intro 40516
imp 29751 39765
imp 33133 39765
imp 1792 29768
all 40520
all 40521
imp 40522 1813
imp 40523 89
imp 40524 89
imp 262 40525
imp 40526 89
imp 40527 89
all 40528
imp 40529 89
imp 40530 89
all 40531
imp 40532 89
* 1 434
= 40534 4103
imp 40535 89
imp 40533 40536
imp 40537 89
imp 40538 89
all 40539
imp 40540 89
= 26923 434
imp 40542 89
all 40543
imp 40544 89
imp 40545 89
imp 33142 40546
imp 28132 40547
imp 40548 89
imp 40541 40549
imp 40550 89
imp 40551 89
imp 40519 40552
imp 40553 89
imp 40554 89
imp 40518 40555
imp 40556 89
imp 33448 2835
imp 40558 89
imp 40559 89
all 40560
imp 40561 89
imp 2796 33742
imp 28132 40563
imp 40564 89
imp 40562 40565
imp 40566 89
imp 40567 89
imp 2803 40568
imp 40569 89
imp 40570 89
imp 33432 40571
imp 40572 89
imp 28147 26517
imp 39445 26517
imp 40021 28164
all 40576
all 40577
imp 40578 40041
imp 40579 89
imp 40580 89
imp 262 40581
imp 40582 89
imp 40583 89
all 40584
imp 40585 89
imp 40586 89
all 40587
imp 40588 89
* 1 2577
= 40590 3596
imp 40591 89
imp 40589 40592
imp 40593 89
imp 40594 89
all 40595
imp 40596 89
= 27410 2577
imp 40598 89
all 40599
imp 40600 89
imp 40601 89
imp 39454 40602
imp 28187 40603
imp 40604 89
imp 40597 40605
imp 40606 89
imp 40607 89
imp 40575 40608
imp 40609 89
imp 40610 89
imp 40574 40611
imp 40612 89
= 24822 5
imp 40614 89
all 40615
imp 40616 89
imp 40617 4087
imp 28365 40618
spec 34230 776 34231
spec 40619 51 40620
mp 28187 5378 5378
intro 40622
intro 40623
mp 28320 5378 40624
intro 40625
dne 40626
mp 28187 40621 40627
mp 28147 40628 5378
mp 34220 34221 40629
intro 40630
dne 40631
intro 40632
mp 40574 5378 40633
= 0 4103
= 317 3596
imp 40636 89
all 40637
imp 40638 89
spec 15439 4103 15440
= 317 26202
imp 40641 89
all 40642
imp 40643 89
imp 330 40644
imp 26597 40645
spec 337 605 5378
spec 40646 598 40647
= 0 605
imp 40649 89
= 2 776
imp 40651 89
all 40652
imp 40653 89
spec 27830 605 27831
spec 112 605 5378
mp 40654 40655 40656
subst 206 0 605 5378 27836
mp 4980 5378 40658
intro 40659
mp 40650 40657 40660
mp 26560 40648 40661
= 0 598
imp 40663 89
= 2 605
imp 40665 89
all 40666
imp 40667 89
spec 27830 598 27831
spec 112 598 5378
mp 40668 40669 40670
subst 206 0 598 5378 27836
mp 5005 5378 40672
intro 40673
mp 40664 40671 40674
mp 26522 40662 40675
mp 40639 40640 40676
= 1 3596
refl 4103
law 40679
subst 40678 4103 0 5378 40680
mp 40635 40677 40681
intro 40682
mp 39445 40683 5378
intro 40684
dne 40685
intro 40686
mp 40575 5378 40687
= 34333 1799
imp 40689 89
all 40690
imp 40691 89
+ 1804 2577
= 17 40693
imp 40694 89
all 40695
imp 40696 89
imp 40697 89
imp 40692 40698
imp 40699 89
imp 40700 89
imp 40522 40701
imp 40702 89
imp 40703 89
imp 262 40704
imp 40705 89
imp 40706 89
all 40707
imp 40708 89
imp 40709 89
all 40710
imp 40711 89
* 59 434
= 40713 4103
imp 40714 89
imp 40712 40715
imp 40716 89
spec 40595 59 5378
= 1948 40027
imp 40719 89
all 40720
imp 40721 89
+ 40032 1946
= 17 40723
imp 40724 89
all 40725
imp 40726 89
imp 40727 89
imp 40722 40728
imp 40729 89
imp 40730 89
imp 40578 40731
imp 40732 89
imp 40733 89
imp 262 40734
imp 40735 89
imp 40736 89
all 40737
imp 40738 89
imp 40739 89
all 40740
imp 40741 89
imp 28283 40742
imp 34402 28342
all 40744
all 40745
* 598 127
s 40747
+ 40748 1
= 40749 34409
imp 40750 89
all 40751
imp 40752 89
+ 34414 40747
= 17 40754
imp 40755 89
all 40756
imp 40757 89
imp 40758 89
imp 40753 40759
imp 40760 89
imp 40761 89
imp 40746 40762
imp 40763 89
imp 40764 89
imp 262 40765
imp 40766 89
imp 40767 89
all 40768
imp 40769 89
imp 40770 89
all 40771
imp 40772 89
imp 34002 40773
all 40774
imp 36618 1586
imp 40776 89
imp 40777 89
imp 262 40778
imp 40779 89
imp 40780 89
all 40781
imp 40782 89
imp 40783 89
all 40784
imp 40785 89
= 184 21959
imp 40787 89
all 40788
imp 40789 89
imp 40790 28510
all 40791
all 40792
s 21946
* 40794 5
s 40795
= 1948 40796
imp 40797 89
all 40798
imp 40799 89
* 1 40796
+ 40801 1946
= 17 40802
imp 40803 89
all 40804
imp 40805 89
imp 40806 89
imp 40800 40807
imp 40808 89
imp 40809 89
imp 40793 40810
imp 40811 89
imp 40812 89
imp 262 40813
imp 40814 89
imp 40815 89
all 40816
imp 40817 89
imp 40818 89
all 40819
imp 40820 89
imp 34081 40821
all 40822
all 40823
imp 28840 40824
imp 769 28680
all 40826
all 40827
imp 40828 847
imp 40829 89
imp 40830 89
imp 262 40831
imp 40832 89
imp 40833 89
all 40834
imp 40835 89
imp 40836 89
all 40837
imp 40838 89
imp 1942 28680
all 40840
all 40841
imp 40842 1966
imp 40843 89
imp 40844 89
imp 262 40845
imp 40846 89
imp 40847 89
all 40848
imp 40849 89
imp 40850 89
all 40851
imp 40852 89
imp 40839 40853
all 40854
all 40855
imp 34002 40856
all 40857
spec 1983 776 5378
spec 40858 450 40859
spec 40825 5 40860
mp 40786 40861 5378
spec 40775 142 40862
spec 40743 1 40863
mp 33448 40864 5378
mp 40712 5378 40865
* 69 2577
= 40867 1
* 34476 2136
* 2700 34476
= 40870 1
* 605 2136
* 776 34476
= 40873 26923
refl 40872
law 40875
subst 40874 2136 598 5378 40876
= 40870 34477
refl 40869
law 40879
subst 40878 34476 605 5378 40880
subst 40871 40872 4103 40877 40881
* 5 2705
* 1 40883
= 1 40870
* 1 2705
* 5 40886
* 5 33393
* 17 40888
= 40889 1
* 64 2705
spec 34482 2705 34484
* 59 2705
* 69 33393
* 1 33393
= 40894 40895
refl 40893
law 40897
subst 40896 59 64 34491 40898
= 1 40894
spec 84 2705 34501
subst 40900 40893 40887 40901 40898
subst 40890 40893 40891 40899 40902
subst 40890 40891 40884 40892 40903
* 127 2136
* 5 40905
* 142 34476
* 17 40907
= 40908 70
= 40907 1
* 5 2577
= 40911 59
refl 40534
law 40913
subst 40912 434 2705 34985 40914
* 1895 17
* 34470 1
* 5 1087
= 40917 40918
spec 85 127 34483
spec 40919 17 40920
* 339 17
* 2483 127
= 40923 1895
spec 34983 1 34984
refl 40922
law 40926
subst 40924 339 1895 40925 40927
= 1 40923
* 2483 1
* 142 59
= 40930 40931
* 2451 1
* 450 59
= 40933 40934
all 40935
spec 86 127 5378
spec 40936 1 40937
spec 40932 17 40938
subst 40929 40922 40905 40939 40927
subst 40910 40922 40916 40928 40940
subst 40910 40916 40534 40921 40941
subst 40910 40534 40886 40915 40942
refl 40906
law 40944
subst 40909 40905 40886 40943 40945
* 2700 1
* 17 1087
= 40947 40948
spec 34499 127 34500
spec 40949 2136 40950
subst 40871 40906 40887 40946 40951
subst 40871 40887 40884 40904 40952
subst 40885 40869 40884 40953 40880
* 64 434
* 34466 2577
= 40956 34480
refl 40955
law 40958
subst 40957 434 2705 34985 40959
= 40867 40590
refl 40713
law 40962
subst 40961 59 64 34491 40963
subst 40868 40955 40891 40960 40964
subst 40868 40891 40884 40892 40965
subst 40868 40884 40869 40954 40966
subst 40868 40869 4103 40882 40967
mp 40714 40866 40968
intro 40969
mp 40717 40718 40970
intro 40971
mp 40597 5378 40972
= 27410 142
imp 40974 89
all 40975
imp 40976 89
imp 40977 89
= 28366 450
imp 40979 89
all 40980
imp 40981 89
imp 40982 89
= 28366 2451
imp 40984 89
all 40985
imp 40986 89
imp 40987 89
imp 28371 40988
imp 40983 40989
imp 28489 40990
imp 28539 40187
imp 40109 40992
imp 28659 40993
all 40994
spec 2778 776 5378
spec 40995 127 40996
spec 40991 17 40997
mp 28321 40998 5378
= 3743 776
imp 41000 89
imp 28840 41001
imp 41002 89
imp 41003 89
all 41004
imp 41005 89
imp 16097 40978
imp 28187 41007
imp 41008 89
imp 41006 41009
imp 41010 89
imp 41011 89
imp 29374 41012
imp 41013 89
imp 41014 89
imp 28826 41015
imp 41016 89
imp 6842 5005
imp 28919 38472
imp 41019 89
imp 41020 89
all 41021
imp 41022 89
imp 41023 38480
imp 41024 89
imp 41025 89
imp 41018 41026
imp 41027 89
imp 41028 89
imp 28905 41029
imp 41030 89
imp 41031 38479
imp 30530 39600
imp 41033 89
imp 41034 89
all 41035
imp 41036 89
imp 41037 39608
imp 41038 89
imp 41039 89
imp 26982 41040
imp 41041 89
imp 41042 89
imp 30514 41043
imp 41044 89
imp 41045 39607
all 41046
imp 31221 1076
imp 41048 89
imp 41049 89
all 41050
imp 41051 89
imp 1086 28709
imp 28703 41053
imp 41054 89
imp 41052 41055
imp 41056 89
imp 41057 89
imp 1024 41058
imp 41059 89
imp 41060 89
imp 31207 41061
imp 41062 89
imp 41063 41054
all 41064
all 41065
spec 2176 776 5378
spec 41066 605 41067
spec 41047 450 41068
spec 41032 127 41069
mp 41017 41070 5378
mp 28187 41071 40627
mp 16097 41072 5378
mp 40978 40999 41073
imp 28283 36359
imp 41075 89
imp 41076 89
all 41077
imp 41078 89
imp 15137 33792
imp 28187 41080
imp 41081 89
imp 41079 41082
imp 41083 89
imp 41084 89
imp 29361 41085
imp 41086 89
imp 41087 89
imp 28269 41088
imp 41089 89
imp 30041 16091
imp 41091 89
imp 41092 89
all 41093
imp 41094 89
imp 41095 39557
imp 41096 89
imp 41097 89
imp 29374 41098
imp 41099 89
imp 41100 89
imp 30027 41101
imp 41102 89
imp 41103 39556
imp 30530 38472
imp 41105 89
imp 41106 89
all 41107
imp 41108 89
imp 41109 40128
imp 41110 89
imp 41111 89
imp 26593 41112
imp 41113 89
imp 41114 89
imp 30514 41115
imp 41116 89
imp 41117 40127
all 41118
spec 41066 598 41067
spec 41119 142 41120
spec 41104 17 41121
mp 41090 41122 5378
mp 28187 41123 40627
mp 15137 41124 5378
mp 33792 41074 41125
intro 41126
intro 41127
mp 40604 40973 41128
intro 41129
mp 40607 40688 41130
intro 41131
mp 40610 40634 41132
intro 41133
intro 41134
mp 2834 5378 5378
intro 41136
intro 41137
mp 40558 5378 41138
intro 41139
dne 41140
mp 2834 41135 41141
intro 41142
mp 33448 5378 5378
intro 41144
intro 41145
mp 40558 5378 41146
intro 41147
dne 41148
mp 33448 41143 41149
intro 41150
mp 40559 41151 5378
mp 40613 5378 41152
intro 41153
gen 41154
mp 40561 5378 41155
intro 41156
dne 41157
intro 41158
mp 40564 5378 5378
intro 41160
intro 41161
mp 40566 5378 41162
intro 41163
dne 41164
mp 40564 41159 41165
intro 41166
mp 40562 5378 5378
intro 41168
intro 41169
mp 40566 5378 41170
intro 41171
dne 41172
mp 40562 41167 41173
intro 41174
mp 40567 5378 5378
intro 41176
intro 41177
mp 40569 5378 41178
intro 41179
dne 41180
mp 40567 41175 41181
intro 41182
mp 2803 5378 5378
intro 41184
intro 41185
mp 40569 5378 41186
intro 41187
dne 41188
mp 2803 41183 41189
intro 41190
mp 40570 5378 5378
intro 41192
intro 41193
mp 40572 5378 41194
intro 41195
dne 41196
mp 40570 41191 41197
intro 41198
mp 33432 5378 5378
intro 41200
intro 41201
mp 40572 5378 41202
intro 41203
dne 41204
mp 33432 41199 41205
intro 41206
mp 40573 41207 5378
intro 41208
mp 2836 5378 41138
intro 41210
dne 41211
mp 2834 41209 41212
intro 41213
mp 2833 5378 5378
intro 41215
intro 41216
mp 2836 5378 41217
intro 41218
dne 41219
mp 2833 41214 41220
intro 41221
mp 2837 41222 5378
mp 40557 5378 41223
intro 41224
gen 41225
mp 2839 5378 41226
intro 41227
dne 41228
intro 41229
mp 2848 5378 5378
intro 41231
intro 41232
mp 2850 5378 41233
intro 41234
dne 41235
mp 2848 41230 41236
intro 41237
mp 2840 5378 5378
intro 41239
intro 41240
mp 2850 5378 41241
intro 41242
dne 41243
mp 2840 41238 41244
intro 41245
mp 2851 5378 5378
intro 41247
intro 41248
mp 2853 5378 41249
intro 41250
dne 41251
mp 2851 41246 41252
intro 41253
mp 2853 5378 41186
intro 41255
dne 41256
mp 2803 41254 41257
intro 41258
mp 2854 5378 5378
intro 41260
intro 41261
mp 2856 5378 41262
intro 41263
dne 41264
mp 2854 41259 41265
intro 41266
mp 2802 5378 5378
intro 41268
intro 41269
mp 2856 5378 41270
intro 41271
dne 41272
mp 2802 41267 41273
intro 41274
mp 2857 41275 5378
intro 41276
intro 41277
intro 41278
intro 41279
intro 41280
gen 41281
gen 41282
gen 41283
gen 41284
gen 41285
gen 41286
gen 41287
mp 2974 40517 41288
intro 41289
imp 347 1177
imp 1177 347
imp 41292 89
imp 41291 41293
imp 583 2744
all 41295
imp 454 1116
imp 369 41297
all 41298
= 59 161
imp 41300 89
all 41301
imp 41302 89
imp 41303 369
imp 369 41303
imp 41305 89
imp 41304 41306
imp 41307 89
imp 41299 41308
all 41309
spec 2770 5 5378
spec 41310 1 41311
spec 2768 17 41312
mp 3247 5378 5378
intro 41314
intro 41315
mp 3249 5378 41316
intro 41317
dne 41318
spec 3246 1 41319
mp 583 41320 5378
mp 1117 41321 5378
subst 583 1 127 41322 5378
mp 2509 5378 41323
intro 41324
dne 41325
intro 41326
intro 41327
gen 41328
mp 41296 41313 41329
mp 41291 5378 5378
intro 41331
intro 41332
mp 41294 41330 41333
intro 41334
dne 41335
mp 347 41336 5378
mp 1177 5378 41337
intro 41338
intro 41339
intro 41340
intro 41341
gen 41342
gen 41343
gen 41344
mp 2779 41290 41345
intro 41346
imp 2709 369
imp 369 2709
imp 41349 89
imp 41348 41350
= 59 33393
imp 41352 89
all 41353
imp 41354 89
imp 41355 502
imp 502 41355
imp 41357 89
imp 41356 41358
imp 41359 89
imp 41299 41360
imp 41303 583
imp 583 41303
imp 41363 89
imp 41362 41364
imp 41365 89
imp 2746 41366
all 41367
spec 2758 5 5378
spec 41368 17 41369
spec 41361 1 41370
mp 2762 41371 5378
mp 41348 5378 5378
intro 41373
intro 41374
mp 41351 41372 41375
intro 41376
dne 41377
= 339 1895
spec 66 17 5378
spec 41379 5 41380
subst 1845 69 34466 41381 5378
mp 2709 41378 41382
intro 41383
mp 2763 5378 41384
= 1 434
subst 41386 69 34466 41381 36111
= 70 163
imp 41388 89
all 41389
imp 41390 89
imp 36215 41391
spec 350 1 5378
spec 349 5 41393
spec 41392 17 41394
mp 369 41395 5378
subst 1845 34466 69 41387 41396
intro 41397
mp 2764 41385 41398
intro 41399
intro 41400
gen 41401
gen 41402
gen 41403
mp 2771 41347 41404
intro 41405
= 59 163
imp 41407 89
all 41408
imp 41409 89
imp 502 2731
imp 369 41411
all 41412
imp 41413 89
imp 2727 41414
imp 41415 89
imp 41416 89
imp 97 41417
imp 41418 89
= 55 127
imp 41420 89
all 41421
imp 41422 89
imp 583 2731
imp 502 41424
all 41425
imp 41426 89
imp 41423 41427
imp 41428 89
imp 41429 89
imp 2727 41430
imp 41431 89
= 59 2577
imp 41433 89
all 41434
imp 41435 89
* 142 51
= 59 41437
imp 41438 89
all 41439
imp 41440 89
imp 41436 41441
imp 41303 41442
imp 41432 41443
= 55 142
imp 41445 89
all 41446
imp 41447 89
imp 454 2731
imp 583 41449
all 41450
imp 41451 89
imp 41448 41452
imp 41453 89
imp 41454 89
imp 41423 41455
imp 41456 89
= 59 32724
imp 41458 89
all 41459
imp 41460 89
imp 2704 41461
imp 2709 41462
imp 41457 41463
all 41464
imp 2685 583
imp 454 41466
all 41467
imp 41468 89
imp 2677 41469
imp 41470 89
imp 41471 89
imp 2681 41472
imp 41473 89
imp 2699 2709
imp 2704 41475
imp 41474 41476
all 41477
all 41478
spec 2716 1 5378
spec 2715 5 41480
spec 41479 51 41481
spec 41465 17 41482
spec 41444 1 41483
spec 2742 1 5378
spec 2741 5 41485
mp 2746 41486 5378
mp 41419 41484 41487
= 2136 70
spec 41408 17 5378
spec 41379 1 41380
subst 36187 70 2136 41491 36184
mp 41489 41490 41492
intro 41493
mp 41410 41488 41494
mp 2750 41495 5378
subst 1845 32724 17 32730 41496
intro 41497
mp 2751 5378 41498
= 70 142
imp 41500 89
all 41501
imp 41502 89
= 70 2483
imp 41504 89
all 41505
imp 41506 89
imp 41503 41507
spec 349 17 41393
spec 41508 5 41509
mp 502 41510 5378
intro 41511
mp 2752 41499 41512
intro 41513
intro 41514
gen 41515
gen 41516
gen 41517
mp 2759 41406 41518
intro 41519
spec 97 5 5378
mp 2727 5378 41521
mp 97 5378 26017
spec 2719 1 5378
spec 2718 51 41524
spec 41295 1 5378
mp 502 41526 5378
mp 369 41527 5378
mp 1116 41525 41528
intro 41529
intro 41530
gen 41531
mp 2734 41523 41532
intro 41533
mp 2737 41522 41534
intro 41535
intro 41536
gen 41537
gen 41538
mp 2743 41520 41539
intro 41540
spec 92 5 5378
subst 1177 5 1 5378 41542
intro 41543
gen 41544
gen 41545
mp 2720 41541 41546
intro 41547
= 59 5098
imp 41549 89
all 41550
imp 41551 89
= 59 986
imp 41553 89
all 41554
imp 41555 89
= 59 24603
imp 41557 89
all 41558
imp 41559 89
= 59 3838
imp 41561 89
all 41562
imp 41563 89
imp 41564 369
imp 41560 41565
all 41566
imp 41567 89
imp 41556 41568
imp 41569 89
imp 41570 89
imp 41552 41571
imp 41572 89
imp 41573 89
all 41574
= 59 24643
imp 41576 89
all 41577
imp 41578 89
imp 41579 2403
all 41580
imp 41581 89
imp 369 41582
imp 41583 89
imp 41584 89
imp 41560 41585
imp 41586 89
imp 41587 89
all 41588
imp 41589 89
spec 2668 34470 5378
spec 41590 34476 41591
= 70 33393
imp 41593 89
all 41594
imp 41595 89
= 339 986
imp 41597 89
all 41598
imp 41599 89
= 339 5098
imp 41601 89
all 41602
imp 41603 89
mp 41570 5378 5378
intro 41605
intro 41606
mp 41572 5378 41607
intro 41608
dne 41609
mp 41567 5378 5378
intro 41611
intro 41612
mp 41569 41610 41613
intro 41614
dne 41615
spec 41566 17 41616
= 2695 2695
spec 41602 450 5378
refl 2695
law 41620
mp 41618 41619 41621
intro 41622
mp 41604 41617 41623
= 2700 2700
spec 41598 142 5378
refl 2700
law 41627
mp 41625 41626 41628
intro 41629
mp 41600 41624 41630
* 142 450
= 339 41632
imp 41633 89
all 41634
imp 41635 89
= 70 41632
imp 41637 89
all 41638
imp 41639 89
imp 1177 1091
imp 2509 41641
imp 1845 2067
imp 2147 41643
all 41644
spec 1849 17 5378
spec 41645 5 41646
spec 41642 33393 41647
= 339 3838
imp 41649 89
all 41650
imp 41651 89
= 339 24603
imp 41653 89
all 41654
imp 41655 89
= 59 24649
imp 41657 89
all 41658
imp 41659 89
imp 41660 502
imp 41579 41661
= 70 3838
imp 41663 89
all 41664
imp 41665 89
all 41662
imp 41667 89
imp 41666 41668
= 70 24603
imp 41670 89
all 41671
imp 41672 89
imp 41669 89
imp 41674 89
imp 41673 41675
mp 41674 5378 5378
intro 41677
intro 41678
mp 41676 5378 41679
intro 41680
dne 41681
mp 41667 5378 5378
intro 41683
intro 41684
mp 41669 41682 41685
intro 41686
dne 41687
spec 41662 17 41688
mp 41656 41689 5378
mp 41652 41690 5378
mp 343 41648 41691
= 59 26711
imp 41693 89
all 41694
imp 41695 89
* 450 17
* 41697 1
= 41698 2451
imp 41699 89
all 41700
imp 41701 89
imp 1845 41702
* 598 17
* 41704 1
= 41705 4258
imp 41706 89
all 41707
imp 41708 89
imp 1845 41709
all 41710
spec 2672 127 5378
spec 41711 1 41712
spec 41703 142 41713
imp 3066 2685
imp 2787 41715
= 2063 598
imp 41717 89
all 41718
imp 41719 89
all 41716
imp 41721 89
imp 41720 41722
= 2063 605
imp 41724 89
all 41725
imp 41726 89
imp 41723 89
imp 41728 89
imp 41727 41729
mp 41728 5378 5378
intro 41731
intro 41732
mp 41730 5378 41733
intro 41734
dne 41735
mp 41721 5378 5378
intro 41737
intro 41738
mp 41723 41736 41739
intro 41740
dne 41741
spec 41716 1 41742
= 40930 24603
imp 41744 89
all 41745
imp 41746 89
imp 41702 1845
imp 2262 41748
imp 41709 1845
imp 2796 41750
all 41751
spec 2025 127 5378
spec 41752 1 41753
spec 41749 598 41754
mp 1173 41755 5378
= 1 2483
refl 339
law 41758
subst 41757 339 5 5378 41759
mp 41673 5378 5378
intro 41761
intro 41762
mp 41676 5378 41763
intro 41764
dne 41765
subst 41579 5 339 41760 41766
mp 41747 41756 41767
mp 3066 41743 41768
= 40930 3838
imp 41770 89
all 41771
imp 41772 89
spec 41749 450 41754
mp 1173 41774 5378
mp 41666 5378 5378
intro 41776
intro 41777
mp 41669 41682 41778
intro 41779
dne 41780
subst 41660 5 339 41760 41781
mp 41773 41775 41782
mp 2685 41769 41783
mp 454 41714 41784
subst 41696 339 5 5378 41785
mp 41640 41692 41786
mp 41636 5378 41787
intro 41788
gen 41789
mp 1176 41631 41790
intro 41791
dne 41792
mp 41596 5378 41793
intro 41794
gen 41795
mp 41575 41592 41796
intro 41797
dne 41798
mp 2709 5378 41799
intro 41800
= 1 2705
= 1895 0
spec 49 17 5378
subst 41803 0 5 26041 41804
refl 34466
law 41806
subst 41802 34466 0 41805 41807
spec 102 1 5378
subst 1845 0 34466 41808 41809
mp 2709 5378 41810
intro 41811
mp 1268 41801 41812
intro 41813
dne 41814
intro 41815
intro 41816
intro 41817
gen 41818
gen 41819
gen 41820
gen 41821
gen 41822
mp 2717 41548 41823
intro 41824
* 2577 1
= 41826 161
imp 41827 89
all 41828
imp 41829 89
spec 41828 1 5378
* 2577 5
= 41832 1
* 127 70
* 142 163
= 41835 1087
refl 41834
law 41837
subst 41836 70 5 5378 41838
= 1 41835
= 41835 1
subst 41836 70 2136 41491 41838
subst 41841 40905 40886 40943 41842
subst 41840 41834 40886 41843 41838
* 2705 1
* 33393 5
= 41846 1
* 17 1895
* 127 34470
= 41849 1
* 2136 127
* 34476 1
* 5 339
= 41852 41853
spec 85 17 34483
spec 41854 127 41855
* 70 127
* 163 142
= 41858 3743
refl 41857
law 41860
subst 41859 70 2136 41491 41861
= 1 41858
all 40932
spec 86 17 5378
spec 41864 1 41865
spec 34498 127 41866
subst 41863 41857 41848 41867 41861
subst 41850 41857 41851 41862 41868
subst 41850 41851 40886 41856 41869
* 17 339
* 127 2483
= 41872 339
refl 41871
law 41874
subst 41873 339 1895 40925 41875
* 33393 1
* 127 1087
= 41877 41878
spec 41864 127 41865
spec 41879 1 41880
subst 41847 41871 41848 41876 41881
subst 41847 41848 40886 41870 41882
= 41832 64
refl 2017
law 41885
subst 41884 434 2705 34985 41886
subst 41833 41845 40886 41883 41887
subst 41833 40886 41834 41844 41888
subst 41833 41834 163 41839 41889
mp 2018 41831 41890
intro 41891
mp 41830 5378 41892
intro 41893
gen 41894
mp 1844 5378 41895
intro 41896
dne 41897
intro 41898
gen 41899
gen 41900
gen 41901
mp 2673 41825 41902
intro 41903
= 25 17
imp 41905 89
all 41906
imp 41907 89
imp 35325 89
all 41909
imp 41910 89
imp 454 2403
all 41912
imp 41913 89
imp 369 41914
imp 41915 89
imp 41916 89
imp 583 41917
imp 41918 89
imp 41919 89
all 41920
imp 41921 89
imp 41911 41922
= 25 142
imp 41924 89
all 41925
imp 41926 89
imp 41927 2663
all 41928
spec 2666 5 5378
spec 41929 5 41930
spec 41923 1 41931
spec 107 5 5378
mp 41908 41932 41933
gen 41934
gen 41935
mp 2669 41904 41936
intro 41937
= 25 384
imp 41939 89
all 41940
imp 41941 89
imp 41942 2663
all 41943
all 41944
imp 2666 41945
all 41946
= 25 0
imp 41948 89
all 41949
imp 41950 89
imp 41951 2663
all 41952
all 41953
ind 2666
imp 502 2343
all 41956
imp 41957 89
imp 92 41958
imp 41959 89
imp 41960 89
imp 369 41961
imp 41962 89
spec 2661 1 5378
= 70 17
imp 41965 89
all 41966
imp 41967 89
imp 502 502
imp 369 41969
all 41970
imp 41971 89
imp 41968 41972
imp 41973 89
imp 41974 89
imp 1845 41975
imp 41976 89
spec 2341 5 5378
mp 41951 41978 5378
subst 1118 5 0 41979 17429
spec 2351 1 5378
subst 41977 0 5 41980 41981
mp 41963 41964 41982
intro 41983
intro 41984
gen 41985
gen 41986
mp 41954 41955 41987
imp 1023 4088
= 2368 17
imp 41990 89
all 41991
imp 41992 89
imp 41993 89
imp 509 41994
imp 41995 89
imp 579 41996
imp 41997 89
imp 41989 41998
imp 41999 89
imp 42000 89
all 42001
spec 2401 1 5378
spec 2400 5 42003
imp 2654 89
all 42005
imp 42006 89
imp 2535 89
all 42008
= 25 450
imp 42010 89
all 42011
imp 42012 89
imp 42013 2663
= 25 598
imp 42015 89
all 42016
imp 42017 89
imp 42018 2663
all 42019
spec 42020 1 5378
spec 42014 17 42021
= 7 647
imp 42023 89
all 42024
imp 42025 89
spec 353 1 5378
spec 352 127 42027
= 128 647
imp 42029 89
all 42030
imp 42031 89
spec 36068 384 36077
mp 41997 5378 5378
intro 42034
intro 42035
mp 41999 5378 42036
intro 42037
dne 42038
mp 579 42039 27840
mp 509 5378 5378
intro 42041
intro 42042
mp 41995 42040 42043
intro 42044
dne 42045
mp 509 42033 42046
mp 42032 42047 5378
mp 42026 42028 42048
mp 449 42022 42049
imp 2685 2519
all 42051
imp 42052 89
imp 583 42053
imp 42054 89
imp 42055 89
imp 454 42056
imp 42057 89
imp 42058 89
all 42059
imp 42060 89
spec 42059 1 5378
= 17 127
imp 1410 42063
+ 2063 127
= 42065 142
imp 42066 89
all 42067
imp 42068 89
imp 42069 89
imp 2576 42070
imp 42071 89
imp 31298 42072
imp 42073 89
imp 42064 42074
imp 42075 89
imp 2685 369
imp 583 42077
all 42078
imp 42079 89
imp 454 42080
imp 42081 89
imp 42082 89
imp 502 42083
imp 42084 89
imp 42085 42058
imp 42076 42086
= 5 142
imp 2795 42088
+ 2263 17
= 42090 450
imp 42091 89
all 42092
imp 42093 89
imp 42094 89
imp 769 42095
imp 42096 89
imp 28059 42097
imp 42098 89
imp 42089 42099
imp 42100 89
imp 3066 369
imp 502 42102
all 42103
imp 42104 89
imp 2685 42105
imp 42106 89
imp 42107 89
imp 369 42108
imp 42109 89
imp 3066 42077
all 42111
imp 42112 89
imp 454 42113
imp 42114 89
imp 42115 89
imp 2685 42116
imp 42117 89
imp 42110 42118
imp 42101 42119
all 42120
imp 5005 2629
= 29303 127
imp 42123 89
all 42124
imp 42125 89
imp 42126 89
imp 1028 42127
imp 42128 89
imp 26522 42129
imp 42130 89
imp 42122 42131
imp 42132 89
imp 2787 369
imp 502 42134
all 42135
imp 42136 89
imp 3066 42137
imp 42138 89
imp 42139 89
imp 369 42140
imp 42141 89
imp 2787 2412
all 42143
imp 42144 89
imp 502 42145
imp 42146 89
imp 42147 89
imp 3066 42148
imp 42149 89
imp 42142 42150
imp 42133 42151
all 42152
all 42153
spec 2659 127 5378
spec 42154 17 42155
spec 42121 5 42156
spec 42087 1 42157
mp 2646 42158 5378
mp 2535 42159 5378
mp 2654 42062 42160
intro 42161
mp 42061 5378 42162
intro 42163
gen 42164
mp 42009 42050 42165
intro 42166
dne 42167
mp 42007 5378 42168
intro 42169
gen 42170
mp 42002 42004 42171
intro 42172
dne 42173
mp 2663 5378 42174
intro 42175
subst 41977 0 5 26041 41981
mp 41963 41964 42177
intro 42178
mp 2663 5378 42179
intro 42180
mp 1268 42176 42181
intro 42182
dne 42183
intro 42184
gen 42185
gen 42186
intro 42187
gen 42188
mp 41947 41988 42189
mp 2667 41938 42190
intro 42191
imp 454 42077
all 42193
imp 42194 89
imp 454 42195
imp 42196 89
imp 42197 89
imp 583 42198
imp 42199 89
imp 42200 42058
imp 2685 2403
all 42202
imp 42203 89
imp 369 42204
imp 42205 89
imp 42206 89
imp 454 42207
imp 42208 89
imp 502 42077
all 42210
imp 42211 89
imp 454 42212
imp 42213 89
imp 42214 89
imp 369 42215
imp 42216 89
imp 42209 42217
all 42218
spec 2423 17 5378
spec 42219 127 42220
spec 42201 1 42221
+ 142 2063
= 2461 42223
imp 42224 89
all 42225
imp 42226 89
imp 42227 89
all 42228
imp 42229 89
+ 142 4258
+ 450 2263
= 42231 42232
imp 42233 89
all 42234
imp 42235 89
imp 42236 89
all 42237
imp 42238 89
imp 42085 42200
imp 42239 42240
+ 450 27921
+ 127 2841
= 42242 42243
imp 42244 89
all 42245
imp 42246 89
imp 42247 89
all 42248
imp 42249 89
imp 454 42102
all 42251
imp 42252 89
imp 2685 42253
imp 42254 89
imp 42255 89
imp 583 42256
imp 42257 89
imp 42258 42110
imp 42250 42259
all 42260
+ 142 26578
+ 127 26923
= 42262 42263
imp 42264 89
all 42265
imp 42266 89
imp 42267 89
all 42268
imp 42269 89
imp 583 42134
all 42271
imp 42272 89
imp 3066 42273
imp 42274 89
imp 42275 89
imp 502 42276
imp 42277 89
imp 42278 42142
imp 42270 42279
all 42280
all 42281
spec 2540 127 5378
spec 42282 5 42283
spec 42261 17 42284
spec 42241 1 42285
imp 1410 1238
+ 2063 5
= 42288 142
imp 42289 89
all 42290
imp 42291 89
imp 42292 89
imp 2586 42293
imp 42294 89
imp 31298 42295
imp 42296 89
imp 42287 42297
imp 42298 89
+ 17 4258
= 42300 42232
imp 42301 89
all 42302
imp 42303 89
imp 42304 89
all 42305
imp 42306 89
imp 42299 42307
imp 1021 3244
= 2386 450
imp 42310 89
all 42311
imp 42312 89
imp 42313 89
imp 465 42314
imp 42315 89
imp 326 42316
imp 42317 89
imp 42309 42318
imp 42319 89
+ 598 339
= 2439 42321
imp 42322 89
all 42323
imp 42324 89
imp 42325 89
all 42326
imp 42327 89
imp 42320 42328
all 42329
spec 2627 17 5378
spec 42330 127 42331
spec 42308 5 42332
mp 2646 42333 5378
mp 42230 42286 42334
mp 2535 42335 5378
mp 2527 42222 42336
intro 42337
intro 42338
gen 42339
gen 42340
gen 42341
gen 42342
mp 2660 42192 42343
intro 42344
imp 4229 89
all 42346
= 2353 450
imp 42348 89
imp 509 42349
imp 42350 89
imp 42351 89
all 42352
imp 42353 89
imp 326 42354
imp 42355 89
imp 2563 42356
imp 42357 89
imp 42358 89
all 42359
imp 42360 89
spec 2571 17 5378
spec 42361 5 42362
+ 450 1087
= 2484 42364
imp 42365 89
all 42366
imp 42367 89
imp 42368 89
all 42369
imp 42370 89
spec 42369 1 5378
+ 5 70
+ 127 29687
= 42373 42374
spec 2619 0 5378
= 2439 1
+ 163 17
= 42378 1
* 127 0
+ 142 42380
= 1 42381
= 42381 1
add0 127
law 42384
= 42381 143
refl 42374
law 42387
subst 42386 29687 0 29689 42388
subst 42383 32831 127 42385 42389
subst 42382 42374 127 42390 42388
= 5 127
imp 1023 42392
+ 339 17
= 42394 142
imp 42395 89
all 42396
imp 42397 89
imp 42398 89
imp 826 42399
imp 42400 89
imp 579 42401
imp 42402 89
imp 42393 42403
imp 42404 89
imp 27851 89
imp 1130 3244
+ 1087 5
= 42408 450
imp 42409 89
all 42410
imp 42411 89
imp 42412 89
imp 2545 42413
imp 42414 89
imp 445 42415
imp 42416 89
imp 42407 42417
imp 42418 89
imp 42419 4219
imp 42406 42420
+ 41697 1
= 42422 598
imp 42423 89
imp 27890 42424
imp 42425 89
imp 42426 89
all 42427
imp 42428 89
imp 31298 42429
imp 42430 89
imp 2281 42431
imp 42432 89
imp 1410 3381
= 42288 598
imp 42435 89
all 42436
imp 42437 89
imp 42438 89
imp 2586 42439
imp 42440 89
imp 31298 42441
imp 42442 89
imp 42434 42443
imp 42444 89
imp 42445 2588
imp 42433 42446
all 42447
= 2546 605
imp 42449 89
imp 2545 42450
imp 42451 89
imp 42452 89
all 42453
imp 42454 89
imp 579 42455
imp 42456 89
imp 1024 42457
imp 42458 89
imp 1023 3067
= 2368 605
imp 42461 89
all 42462
imp 42463 89
imp 42464 89
imp 509 42465
imp 42466 89
imp 579 42467
imp 42468 89
imp 42460 42469
imp 42470 89
= 2353 598
imp 42471 42472
imp 42459 42473
all 42474
all 42475
spec 2615 127 5378
spec 42476 17 42477
spec 42448 1 42478
spec 42421 5 42479
mp 4229 42480 5378
mp 42405 42481 5378
subst 42379 127 42374 42391 42482
+ 2136 5
= 1 42378
= 42378 42
refl 2386
law 42487
subst 42486 70 2136 41491 42488
subst 42485 2386 42484 42489 42488
+ 5 2136
spec 30723 2136 30724
= 2439 25
refl 42373
law 42494
subst 42493 70 2136 41491 42495
subst 42377 42491 42484 42492 42496
subst 42377 42484 2386 42490 42497
subst 42377 2386 42374 42483 42498
mp 42375 42376 42499
intro 42500
mp 2621 42372 42501
intro 42502
mp 42371 5378 42503
intro 42504
gen 42505
mp 42347 42363 42506
intro 42507
dne 42508
intro 42509
gen 42510
gen 42511
gen 42512
mp 2628 42345 42513
intro 42514
+ 2577 1
= 42516 450
imp 42517 89
imp 2586 42518
imp 42519 89
imp 42520 89
all 42521
imp 42522 89
imp 445 42523
imp 42524 89
imp 2121 42525
imp 42526 89
imp 42419 2550
imp 42527 42528
imp 445 42529
imp 42445 2591
imp 42433 42531
imp 31298 42532
all 42533
imp 42472 89
imp 509 42535
imp 42536 89
imp 42471 42537
imp 42459 42538
imp 579 42539
all 42540
all 42541
spec 2609 127 5378
spec 42542 17 42543
spec 42534 5 42544
spec 42530 1 42545
mp 579 42546 27840
mp 2557 42547 5378
mp 2379 42548 5378
mp 2354 5378 5378
intro 42550
intro 42551
mp 2356 42549 42552
intro 42553
dne 42554
mp 2354 5378 42555
intro 42556
= 531 1
mp 2367 5378 5378
intro 42559
intro 42560
mp 2378 5378 42561
intro 42562
dne 42563
mp 1023 42564 5378
spec 3 1 5378
= 531 13
= 434 1
spec 49 5 5378
= 434 2136
subst 42570 17 0 5378 36111
subst 42568 26079 0 42569 42571
refl 2353
law 42573
subst 42567 69 0 42572 42574
subst 42558 2 1 42566 42575
subst 42558 1 127 42565 42576
mp 2354 5378 42577
intro 42578
mp 1086 42557 42579
intro 42580
dne 42581
intro 42582
intro 42583
gen 42584
gen 42585
gen 42586
gen 42587
mp 2616 42515 42588
intro 42589
mp 579 27823 5378
= 531 142
imp 42592 89
imp 2634 42593
imp 42594 89
= 2635 450
imp 42596 89
all 42597
imp 42598 89
imp 42599 89
imp 2634 42600
imp 42601 89
imp 2576 42597
imp 42603 89
= 31401 598
imp 42605 89
imp 27890 42606
imp 42607 89
imp 2629 89
imp 19149 42609
+ 2451 1
= 42611 598
imp 42612 89
imp 27890 42613
imp 42614 89
imp 36352 2593
imp 42616 89
imp 42615 42617
imp 27886 42618
spec 27915 1 27965
spec 42619 17 42620
mp 27877 42621 5378
mp 42604 42622 5378
mp 2629 5378 5378
intro 42624
intro 42625
mp 42610 42623 42626
intro 42627
dne 42628
subst 42608 5 17 42629 5378
intro 42630
mp 2576 5378 5378
mp 42596 42632 5378
intro 42633
mp 42604 42631 42634
mp 2582 5378 42635
intro 42636
gen 42637
mp 42598 5378 42638
intro 42639
dne 42640
intro 42641
mp 42599 5378 5378
intro 42643
intro 42644
mp 42601 5378 42645
intro 42646
dne 42647
mp 42599 42642 42648
intro 42649
mp 2634 5378 5378
intro 42651
intro 42652
mp 42601 5378 42653
intro 42654
dne 42655
mp 2634 42650 42656
intro 42657
imp 1130 42088
imp 445 42602
imp 42660 89
imp 42659 42661
mp 42660 5378 5378
intro 42663
intro 42664
mp 42662 5378 42665
intro 42666
dne 42667
mp 445 42668 5378
mp 42602 42658 42669
intro 42670
mp 2547 42671 28006
intro 42672
mp 2545 42673 28014
intro 42674
mp 2550 42675 5378
mp 42595 5378 42676
intro 42677
gen 42678
mp 2552 42591 42679
intro 42680
dne 42681
intro 42682
intro 42683
intro 42684
gen 42685
gen 42686
gen 42687
gen 42688
mp 2610 42590 42689
intro 42690
imp 31918 330
imp 39303 42692
spec 29330 183 29331
spec 42693 142 42694
imp 112 321
spec 190 0 5378
spec 42696 17 42697
mp 27828 42698 27833
mp 39299 42695 42699
intro 42632
intro 42701
mp 2581 5378 42702
intro 42703
dne 42704
mp 2576 42700 42705
mp 31298 31299 42706
= 142 17
imp 2319 89
imp 42708 42709
imp 42710 89
= 648 6
imp 42712 89
all 42713
imp 42714 89
* 208 142
+ 42716 127
= 42717 598
imp 42718 89
imp 42715 42719
imp 42720 89
* 208 17
+ 42722 5
= 42723 598
imp 42724 89
imp 188 42725
imp 42726 89
= 128 450
imp 42728 89
all 42729
imp 42730 89
= 1620 127
imp 42732 89
all 42733
imp 42734 89
= 8 598
imp 42736 89
all 42737
imp 42738 89
imp 42739 19662
imp 27206 42740
spec 229 142 5378
spec 42741 17 42742
= 751 183
imp 42744 89
all 42745
imp 42746 89
* 6 127
+ 42748 17
= 42749 605
+ 58 142
= 42751 605
imp 42752 449
imp 42750 42753
imp 42747 42754
= 648 384
imp 42756 89
all 42757
imp 42758 89
+ 282 127
= 42760 776
+ 1364 450
= 42762 776
imp 42763 219
imp 42761 42764
imp 42759 42765
all 42766
= 1428 647
imp 42768 89
all 42769
imp 42770 89
* 384 5
+ 42772 142
= 42773 809
= 673 809
imp 42775 219
imp 42774 42776
imp 42771 42777
all 42778
all 42779
= 655 1418
= 658 1418
imp 42782 219
imp 42781 42783
imp 653 42784
all 42785
all 42786
all 42787
= 655 1527
= 658 1527
imp 42790 219
imp 42789 42791
imp 653 42792
all 42793
all 42794
all 42795
all 42796
spec 667 598 5378
spec 42797 1 42798
spec 42788 5 42799
spec 42780 127 42800
spec 42767 17 42801
spec 42755 142 42802
mp 188 42803 5378
mp 42724 42804 5378
mp 42718 42805 5378
mp 42735 42743 42806
= 1428 183
imp 42808 89
all 42809
imp 42810 89
* 6 450
+ 42812 142
= 42813 605
+ 58 17
= 42815 605
imp 42816 42739
imp 42814 42817
imp 42811 42818
= 5058 384
imp 42820 89
all 42821
imp 42822 89
+ 282 450
= 42824 776
+ 1364 127
= 42826 776
imp 42827 219
imp 42825 42828
imp 42823 42829
all 42830
= 1405 647
imp 42832 89
all 42833
imp 42834 89
+ 42772 598
= 42836 809
imp 42837 42776
imp 42835 42838
all 42839
all 42840
spec 42788 127 42799
spec 42841 5 42842
spec 42831 142 42843
spec 42819 17 42844
mp 42715 42845 5378
mp 42718 42846 5378
mp 42724 42847 5378
mp 42731 42807 42848
mp 42708 5378 42849
+ 42716 5
= 42717 42851
= 26810 42
imp 42853 42708
= 6148 13
imp 42855 27909
all 42856
spec 46 127 5378
spec 42857 5 42858
spec 42854 42716 42859
= 42813 1
= 42749 42815
subst 3381 142 17 42849 15794
refl 42723
law 42864
subst 42862 17 142 42863 42865
= 1 42749
subst 42867 42723 598 5378 42865
subst 19212 42723 42851 42866 42868
subst 42861 598 42851 42869 5378
mp 42852 42860 42870
mp 2319 42850 42871
intro 42872
intro 42873
mp 42724 5378 5378
intro 42875
intro 42876
mp 42726 5378 42877
intro 42878
dne 42879
mp 42724 42874 42880
intro 42881
mp 188 5378 5378
intro 42883
intro 42884
mp 42726 5378 42885
intro 42886
dne 42887
mp 188 42882 42888
intro 42889
+ 1895 17
= 42891 605
imp 42892 89
imp 36072 42893
imp 42894 89
subst 42895 450 208 5378 5378
mp 42727 42890 42896
intro 42897
mp 42718 5378 5378
intro 42899
intro 42900
mp 42720 5378 42901
intro 42902
dne 42903
mp 42718 42898 42904
intro 42905
mp 42715 5378 5378
intro 42907
intro 42908
mp 42720 5378 42909
intro 42910
dne 42911
mp 42715 42906 42912
intro 42913
+ 34757 142
= 42915 605
imp 42916 89
imp 27196 42917
imp 42918 89
subst 42919 450 208 5378 5378
mp 42721 42914 42920
mp 42711 5378 42921
intro 42922
gen 42923
mp 31294 42707 42924
intro 42925
dne 42926
intro 42927
intro 42928
gen 42929
gen 42930
gen 42931
gen 42932
gen 42933
gen 42934
mp 2603 42691 42935
intro 42936
= 2353 142
imp 42938 89
imp 509 42939
imp 42940 89
imp 42941 89
all 42942
imp 42943 89
imp 42944 89
all 42945
imp 42946 89
imp 330 42947
spec 2365 5 5378
spec 42948 1 42949
mp 330 42950 36172
imp 42347 89
imp 1130 206
imp 2591 89
all 42954
imp 42955 89
imp 445 42956
imp 42957 89
imp 42953 42958
imp 42959 89
imp 42960 89
all 42961
imp 42962 89
spec 42961 5 5378
imp 2550 42527
imp 2591 42433
all 42966
imp 42537 42459
all 42968
all 42969
spec 2561 127 5378
spec 42970 17 42971
spec 42967 5 42972
spec 42965 1 42973
mp 2357 42974 5378
mp 2557 42964 42975
intro 42976
mp 42963 5378 42977
intro 42978
gen 42979
mp 2359 5378 42980
intro 42981
dne 42982
mp 42952 5378 42983
intro 42984
gen 42985
mp 2362 42951 42986
intro 42987
dne 42988
mp 2570 5378 42989
intro 42990
imp 206 2185
* 5 0
+ 42993 1
= 42994 17
imp 42995 89
imp 465 42996
imp 42997 89
imp 42998 89
all 42999
imp 43000 89
imp 330 43001
imp 43002 89
imp 42992 43003
imp 43004 89
spec 2568 0 5378
mp 42992 5378 36431
dne 36120
intro 43008
mp 43002 43007 43009
intro 43010
mp 43005 43006 43011
intro 43012
mp 2570 5378 43013
intro 43014
mp 207 42991 43015
intro 43016
dne 43017
gen 43018
gen 43019
mp 2572 42937 43020
intro 43021
= 317 183
imp 43023 89
all 43024
imp 43025 89
imp 201 330
imp 43026 43027
spec 29330 208 29331
spec 43028 17 43029
spec 42696 1 42697
mp 112 43031 36167
mp 321 43030 43032
mp 2356 5378 42043
intro 43034
dne 43035
mp 509 43033 43036
mp 579 15748 43037
mp 15747 43038 15783
intro 43039
dne 43040
intro 43041
mp 1024 5378 43042
spec 2551 1 5378
mp 2357 43044 5378
intro 43045
intro 43046
mp 2554 43043 43047
intro 43048
intro 43049
gen 43050
gen 43051
gen 43052
gen 43053
mp 2562 43022 43054
intro 43055
+ 127 69
+ 0 70
= 43057 43058
imp 43059 89
all 43060
imp 43061 89
imp 43062 89
all 43063
imp 43064 89
spec 2449 1 5378
spec 2448 5 43066
+ 142 69
= 43068 43058
imp 43069 89
all 43070
imp 43071 89
imp 43072 89
all 43073
imp 43074 89
+ 142 70
= 43057 43076
imp 43077 89
all 43078
imp 43079 89
imp 43080 89
all 43081
imp 43082 89
+ 142 163
+ 450 339
= 43084 43085
imp 43086 89
all 43087
imp 43088 89
imp 43089 89
all 43090
imp 43091 89
+ 450 163
+ 17 339
= 43093 43094
imp 43095 89
all 43096
imp 43097 89
imp 43098 89
all 43099
imp 43100 89
= 43084 43094
imp 43102 89
all 43103
imp 43104 89
imp 43105 89
all 43106
imp 43107 89
imp 43101 43108
imp 43092 43109
+ 450 2483
= 43111 2494
imp 43112 89
all 43113
imp 43114 89
imp 43115 89
all 43116
imp 43117 89
= 43111 2485
imp 43119 89
all 43120
imp 43121 89
imp 43122 89
all 43123
imp 43124 89
imp 2492 43125
imp 43118 43126
all 43127
spec 2481 1 5378
spec 2480 5 43129
spec 43128 17 43130
spec 43110 0 43131
+ 127 70
= 43068 43133
imp 43134 89
all 43135
imp 43136 89
imp 43137 89
all 43138
imp 43139 89
= 2439 43085
imp 43141 89
all 43142
imp 43143 89
imp 43144 89
all 43145
imp 43146 89
imp 43101 43147
spec 2504 1 5378
spec 2503 17 43149
spec 43148 5 43150
= 70 450
imp 43152 89
all 43153
imp 43154 89
+ 450 4258
+ 17 2263
= 43156 43157
imp 43158 89
all 43159
imp 43160 89
imp 43161 89
all 43162
imp 43163 89
imp 43164 43101
imp 43155 43165
= 339 598
imp 43167 89
all 43168
imp 43169 89
+ 127 27921
+ 17 2841
= 43171 43172
imp 43173 89
all 43174
imp 43175 89
imp 43176 89
all 43177
imp 43178 89
imp 43179 2492
imp 43170 43180
all 43181
spec 2514 1 5378
spec 2513 127 43183
spec 43182 17 43184
spec 43166 5 43185
mp 2524 5378 5378
intro 43187
intro 43188
mp 2526 5378 43189
intro 43190
dne 43191
mp 583 5378 5378
intro 43193
intro 43194
mp 2523 43192 43195
intro 43196
dne 43197
mp 583 43186 43198
mp 2460 43199 5378
mp 43140 43151 43200
mp 43083 43132 43201
spec 2517 1 5378
spec 2516 17 43203
mp 502 5378 5378
intro 43205
intro 43206
mp 2526 5378 43207
intro 43208
dne 43209
mp 502 43204 43210
mp 43075 43202 43211
mp 43065 43067 43212
mp 369 5378 43213
mp 583 5378 43198
imp 2685 502
imp 454 43216
all 43217
imp 43218 89
imp 43155 43219
imp 43220 89
imp 43221 89
imp 41503 43222
mp 43221 5378 5378
intro 43224
intro 43225
mp 43223 5378 43226
intro 43227
dne 43228
mp 43218 5378 5378
intro 43230
intro 43231
mp 43220 43229 43232
intro 43233
dne 43234
spec 43217 1 43235
+ 450 69
= 43237 43058
imp 43238 89
all 43239
imp 43240 89
imp 43241 89
all 43242
imp 43243 89
spec 2448 127 43066
= 43237 43076
imp 43246 89
all 43247
imp 43248 89
imp 43249 89
all 43250
imp 43251 89
+ 598 163
= 43253 43085
imp 43254 89
all 43255
imp 43256 89
imp 43257 89
all 43258
imp 43259 89
= 43253 43094
imp 43261 89
all 43262
imp 43263 89
imp 43264 89
all 43265
imp 43266 89
imp 43101 43267
imp 43260 43268
+ 605 2483
= 43270 2494
imp 43271 89
all 43272
imp 43273 89
imp 43274 89
all 43275
imp 43276 89
= 43270 2485
imp 43278 89
all 43279
imp 43280 89
imp 43281 89
all 43282
imp 43283 89
imp 2492 43284
imp 43277 43285
all 43286
spec 2480 127 43129
spec 43287 17 43288
spec 43269 0 43289
+ 450 70
= 43068 43291
imp 43292 89
all 43293
imp 43294 89
imp 43295 89
all 43296
imp 43297 89
spec 43148 127 43150
= 70 598
imp 43300 89
all 43301
imp 43302 89
= 42242 43172
imp 43304 89
all 43305
imp 43306 89
imp 43307 89
all 43308
imp 43309 89
imp 43310 43101
imp 43303 43311
= 339 605
imp 43313 89
all 43314
imp 43315 89
+ 127 26578
+ 17 26923
= 43317 43318
imp 43319 89
all 43320
imp 43321 89
imp 43322 89
all 43323
imp 43324 89
imp 43325 2492
imp 43316 43326
all 43327
spec 2513 142 43183
spec 43328 17 43329
spec 43312 127 43330
mp 454 43331 5378
+ 142 2263
= 43156 43333
imp 43334 89
all 43335
imp 43336 89
imp 43337 89
all 43338
imp 43339 89
+ 598 27921
= 43341 43172
imp 43342 89
all 43343
imp 43344 89
imp 43345 89
all 43346
imp 43347 89
+ 17 27921
+ 598 2841
= 43349 43350
imp 43351 89
all 43352
imp 43353 89
imp 43354 89
all 43355
imp 43356 89
imp 43348 43357
+ 17 26578
= 43359 42263
imp 43360 89
all 43361
imp 43362 89
imp 43363 89
all 43364
imp 43365 89
imp 43325 43366
all 43367
spec 2504 142 5378
spec 43368 127 43369
spec 43358 17 43370
mp 43340 43371 5378
mp 42239 43332 43372
mp 43298 43299 43373
mp 43252 43290 43374
mp 502 43204 5378
mp 43075 43375 43376
mp 43244 43245 43377
mp 583 43236 43378
mp 454 43379 5378
intro 43380
intro 43381
gen 43382
mp 2529 43215 43383
intro 43384
mp 2532 43214 43385
intro 43386
intro 43387
intro 43388
gen 43389
gen 43390
gen 43391
gen 43392
mp 2541 43056 43393
intro 43394
+ 0 1087
= 2484 43396
imp 43397 89
all 43398
imp 43399 89
imp 43400 89
all 43401
imp 43402 89
+ 17 42380
= 43404 2440
imp 43405 89
all 43406
imp 43407 89
spec 43401 0 5378
+ 5 29687
= 43410 43058
spec 43406 1 5378
= 43404 1
+ 0 163
= 1 43414
= 43414 1
+ 0 2136
spec 3 2136 5378
= 43414 2
refl 43058
law 43420
subst 43419 70 2136 41491 43421
subst 43416 43417 2136 43418 43422
subst 43415 43058 2136 43423 43421
subst 36175 2136 43058 43424 41491
subst 2592 70 43058 43425 36188
add0 5
law 43427
= 43404 25
refl 43410
law 43430
subst 43429 29687 0 29689 43431
subst 43413 29637 5 43428 43432
subst 43413 5 43058 43426 43433
mp 43411 43412 43434
intro 43435
mp 43408 43409 43436
intro 43437
mp 43403 5378 43438
intro 43439
gen 43440
mp 1844 5378 43441
intro 43442
dne 43443
intro 43444
gen 43445
gen 43446
mp 2518 43395 43447
intro 43448
+ 127 2263
= 42231 43450
imp 43451 89
all 43452
imp 43453 89
imp 43454 89
all 43455
imp 43456 89
+ 142 2841
= 42242 43458
imp 43459 89
all 43460
imp 43461 89
imp 43462 89
all 43463
imp 43464 89
+ 598 26578
+ 450 26923
= 43466 43467
imp 43468 89
all 43469
imp 43470 89
imp 43471 89
all 43472
imp 43473 89
* 605 434
+ 450 43475
= 43476 43458
imp 43477 89
all 43478
imp 43479 89
spec 43472 69 5378
* 598 69
+ 142 43482
* 598 70
+ 127 43484
= 43483 43485
spec 43478 70 5378
= 43476 1
* 41704 5
+ 142 43489
* 605 127
* 43491 17
+ 450 43492
= 43493 1
+ 450 41704
= 43495 1
= 42231 1
+ 127 41705
* 43491 5
+ 142 43499
= 43500 1
* 1 32660
+ 43502 127
* 605 163
+ 142 43504
= 1 43505
= 43505 1
+ 127 43502
spec 26891 43502 26892
= 43505 143
= 43504 1
* 598 2136
* 605 34476
= 43513 1
* 1 41704
* 5 43491
= 43516 59
spec 26795 17 26796
refl 43515
law 43519
subst 43517 41704 32660 43518 43520
* 33754 17
* 953 1
* 5 2841
= 43523 43524
spec 85 598 34483
spec 43525 17 43526
* 2263 17
* 27921 127
= 43529 1895
spec 26795 1 26796
refl 43528
law 43532
subst 43530 2263 33754 43531 43533
= 1 43529
* 27921 1
* 605 59
= 43536 43537
* 26578 1
* 776 59
= 43539 43540
all 43541
spec 86 598 5378
spec 43542 1 43543
spec 43538 17 43544
subst 43535 43528 43512 43545 43533
subst 43514 43528 43522 43534 43546
subst 43514 43522 43515 43527 43547
subst 43514 43515 43502 43521 43548
= 43504 2841
refl 43484
law 43551
subst 43550 70 2136 41491 43552
subst 43511 43512 43502 43549 43553
refl 43485
law 43555
subst 43510 43484 43502 43554 43556
subst 43507 43508 43503 43509 43557
subst 43506 43485 43503 43558 43556
= 43500 143
= 43499 1
* 32660 1
* 5091 5
= 43563 1
* 17 33754
* 127 953
= 43566 1
* 2136 598
spec 41854 598 41855
* 70 598
* 163 605
= 43571 26794
refl 43570
law 43573
subst 43572 70 2136 41491 43574
= 1 43571
spec 34498 598 41866
subst 43576 43570 43565 43577 43574
subst 43567 43570 43568 43575 43578
subst 43567 43568 43502 43569 43579
* 17 2263
* 127 27921
= 43582 339
refl 43581
law 43584
subst 43583 2263 33754 43531 43585
* 5091 1
* 127 2841
= 43587 43588
spec 41864 598 41865
spec 43589 1 43590
subst 43564 43581 43565 43586 43591
subst 43564 43565 43502 43580 43592
= 43499 64
refl 41705
law 43595
subst 43594 41704 32660 43518 43596
subst 43561 43562 43502 43593 43597
refl 43498
law 43599
subst 43560 41705 43502 43598 43600
subst 43501 43508 43503 43509 43601
subst 43501 43503 43485 43559 43602
+ 142 64
= 42231 43604
= 1 43491
refl 41704
law 43607
subst 43606 41704 450 5378 43608
refl 2453
law 43610
subst 43605 450 41704 43609 43611
subst 43497 43498 43485 43603 43612
subst 43496 2453 43485 43613 5378
+ 450 2136
= 43493 43615
refl 43490
law 43617
subst 43616 41704 450 5378 43618
subst 43494 2452 43485 43614 43619
* 5 32660
+ 43621 142
= 1 43493
+ 142 43621
spec 27382 43621 27383
= 43493 1620
= 43492 1
* 32660 5
* 5091 17
= 43629 1
* 17 1851
* 17 605
* 127 43632
= 43633 1
* 34466 598
= 41845 41871
spec 34499 17 34500
spec 43636 598 43637
* 69 598
* 434 605
= 43640 26794
refl 43639
law 43642
subst 43641 69 34466 41381 43643
= 1 43640
= 2017 41834
spec 41864 5 41865
spec 43646 598 43647
subst 43645 43639 43631 43648 43643
subst 43634 43639 43635 43644 43649
subst 43634 43635 43621 43638 43650
* 17 4258
* 127 26543
= 43653 339
spec 26795 5 26796
refl 43652
law 43656
subst 43654 4258 1851 43655 43657
spec 43589 5 43590
subst 43630 43652 43631 43658 43659
subst 43630 43631 43621 43651 43660
= 43492 2136
refl 43489
law 43663
subst 43662 41704 32660 43518 43664
subst 43627 43628 43621 43661 43665
subst 43626 43489 43621 43666 43618
subst 43494 43624 43622 43625 43667
subst 43623 43490 43622 43668 43618
= 43476 1620
= 43475 1
* 598 34466
* 605 2705
= 43673 1
* 5 41704
* 17 43491
= 43676 70
refl 43675
law 43678
subst 43677 41704 32660 43518 43679
* 1851 17
* 43632 1
* 17 2841
= 43682 43683
spec 34499 598 34500
spec 43684 17 43685
* 4258 17
* 26543 127
= 43688 1895
refl 43687
law 43690
subst 43689 4258 1851 43655 43691
= 1 43688
* 26543 1
* 605 70
= 43694 43695
spec 43542 5 43543
spec 43696 17 43697
subst 43693 43687 43672 43698 43691
subst 43674 43687 43681 43692 43699
subst 43674 43681 43675 43686 43700
subst 43674 43675 43621 43680 43701
= 43475 2841
refl 43482
law 43704
subst 43703 69 34466 41381 43705
subst 43671 43672 43621 43702 43706
refl 43483
law 43708
subst 43670 43482 43621 43707 43709
subst 43488 43624 43622 43625 43710
subst 43488 43622 43490 43669 43711
subst 43488 43490 43485 43620 43712
mp 43486 43487 43713
intro 43714
mp 43480 43481 43715
intro 43716
mp 43474 5378 43717
intro 43718
gen 43719
mp 2456 5378 43720
intro 43721
dne 43722
mp 43465 5378 43723
intro 43724
gen 43725
mp 2459 5378 43726
intro 43727
dne 43728
mp 43457 5378 43729
intro 43730
gen 43731
mp 2508 5378 43732
intro 43733
dne 43734
intro 43735
intro 43736
gen 43737
gen 43738
gen 43739
gen 43740
mp 2515 43449 43741
intro 43742
spec 42237 1 5378
= 2485 2484
spec 42225 5 5378
+ 142 41697
= 1 43747
refl 2484
law 43749
subst 43748 2484 2485 5378 43750
mp 43745 43746 43751
intro 43752
mp 42227 43744 43753
intro 43754
mp 42239 5378 43755
intro 43756
gen 43757
mp 2488 5378 43758
intro 43759
dne 43760
mp 42230 5378 43761
intro 43762
gen 43763
mp 2491 5378 43764
intro 43765
dne 43766
intro 43767
gen 43768
gen 43769
gen 43770
mp 2505 43743 43771
intro 43772
= 43156 43450
imp 43774 89
all 43775
imp 43776 89
imp 43777 89
all 43778
imp 43779 89
= 43341 43458
imp 43781 89
all 43782
imp 43783 89
imp 43784 89
all 43785
imp 43786 89
+ 605 26578
= 43788 43467
imp 43789 89
all 43790
imp 43791 89
imp 43792 89
all 43793
imp 43794 89
+ 776 26202
+ 598 27410
= 43796 43797
imp 43798 89
all 43799
imp 43800 89
imp 43801 89
all 43802
imp 43803 89
* 776 148
+ 605 43805
= 43806 43467
imp 43807 89
all 43808
imp 43809 89
spec 43802 150 5378
* 605 150
+ 598 43812
* 605 25
+ 142 43814
= 43813 43815
spec 43808 25 5378
= 43806 1
+ 598 43491
+ 43819 27921
+ 605 24763
* 776 17
+ 43821 43822
= 43823 1
+ 450 26543
+ 43825 27921
+ 598 26561
+ 43827 43822
= 43828 1
+ 42242 26543
+ 598 43822
+ 43831 26561
= 43832 1
+ 43458 26543
+ 450 26578
+ 43835 26561
= 43836 1
+ 43632 142
+ 26794 43838
* 776 150
+ 450 43840
= 1 43841
= 43841 1
+ 26794 43632
+ 142 43844
* 127 776
+ 1132 43846
+ 450 43847
= 43848 1
+ 142 43632
+ 26794 43850
+ 450 43846
+ 1132 43852
+ 1132 1
= 43853 43854
spec 27382 43632 27383
refl 43851
law 43857
subst 43855 43850 43838 43856 43858
+ 450 43854
+ 1132 1620
= 43860 43861
spec 27243 26794 27244
spec 43862 43632 43863
subst 43849 43851 43839 43859 43864
= 43841 1620
= 43840 1
* 605 42
* 776 28091
= 43869 1
+ 2841 26543
+ 26578 26561
= 43872 1
+ 26794 26543
+ 1132 26561
= 43875 43854
spec 27299 17 27300
refl 43874
law 43878
subst 43876 26543 43632 43877 43879
+ 1 26561
= 43872 43881
spec 27299 1 27300
refl 43871
law 43884
subst 43882 2841 26794 43883 43885
subst 43873 43874 43844 43880 43886
spec 27413 1 27414
spec 26925 17 43888
subst 43870 43871 43844 43887 43889
= 43840 26923
spec 32824 1 32825
refl 43814
law 43893
subst 43891 25 42 43892 43894
subst 43867 43868 43844 43890 43895
refl 43815
law 43897
subst 43866 43814 43844 43896 43898
subst 43843 43845 43839 43865 43899
subst 43842 43815 43839 43900 43898
+ 26794 142
+ 43902 43632
+ 1132 450
+ 43904 43846
= 43905 1
+ 43904 1
= 43907 43861
* 17 809
+ 43909 5
+ 43910 1
+ 43909 8
= 43911 43912
all 43913
spec 23 26794 5378
spec 43914 142 43915
spec 43908 43632 43916
subst 43906 43851 43839 43859 43917
+ 43902 26543
+ 43904 26561
= 43920 43907
refl 43919
law 43922
subst 43921 26543 43632 43877 43923
= 43836 43881
= 43835 1
+ 142 26794
spec 27382 26794 27383
= 43835 1620
refl 43458
law 43930
subst 43929 2841 26794 43883 43931
subst 43926 43927 43902 43928 43932
refl 43834
law 43934
subst 43925 43458 43902 43933 43935
subst 43837 43919 43903 43924 43936
subst 43837 43903 43839 43918 43937
subst 43837 43839 43815 43901 43938
= 43832 43881
refl 43830
law 43941
subst 43940 42242 43458 5378 43942
subst 43833 43834 43815 43939 43943
+ 43632 450
+ 953 43945
= 1 43832
+ 953 450
+ 43948 43632
* 17 776
+ 43950 598
+ 43951 43846
= 43952 1
+ 450 43632
+ 953 43954
+ 598 43846
+ 43950 43956
+ 43950 1
= 43957 43958
spec 26932 43632 26933
refl 43955
law 43961
subst 43959 43954 43945 43960 43962
+ 43951 1
+ 43950 1412
= 43964 43965
* 127 809
+ 43967 5
+ 43968 1
+ 43967 8
= 43969 43970
all 43971
spec 23 953 5378
spec 43972 450 43973
spec 43966 43632 43974
subst 43953 43955 43946 43963 43975
+ 43948 26543
+ 43951 26561
= 43978 43964
refl 43977
law 43980
subst 43979 26543 43632 43877 43981
= 43831 1
+ 450 953
spec 26932 953 26933
= 43831 1412
spec 27299 5 27300
refl 42242
law 43988
subst 43986 27921 953 43987 43989
subst 43983 43984 43948 43985 43990
subst 43940 42242 43948 43991 43942
subst 43833 43977 43949 43982 43992
subst 43833 43949 43946 43976 43993
subst 43947 43830 43946 43994 43942
+ 43945 953
+ 43846 598
+ 43997 43950
= 43998 1
+ 43632 43948
+ 43846 43958
+ 43846 1
+ 43950 44002
= 44001 44003
* 142 809
+ 44005 8
+ 44005 1
+ 5 44007
= 44006 44008
all 44009
spec 34 43632 5378
spec 44010 953 44011
spec 44004 450 44012
+ 43632 43984
+ 598 43950
+ 43846 44015
= 44016 44002
refl 44014
law 44018
subst 44017 43984 43948 43985 44019
+ 43997 1
+ 43846 1412
= 44021 44022
+ 44005 5
+ 44024 1
= 44025 44006
all 44026
spec 23 43632 5378
spec 44027 450 44028
spec 44023 953 44029
subst 43999 44014 44000 44020 44030
subst 43999 44000 43946 44013 44031
+ 43945 27921
+ 43997 43822
= 44034 44021
refl 44033
law 44036
subst 44035 27921 953 43987 44037
+ 1 43822
= 43828 44039
= 43827 1
= 43827 1412
refl 43825
law 44043
subst 44042 26543 43632 43877 44044
subst 44041 43954 43945 43960 44045
refl 43826
law 44047
subst 44040 43825 43945 44046 44048
subst 43829 44033 43996 44038 44049
subst 43829 43996 43946 44032 44050
subst 43829 43946 43830 43995 44051
subst 43829 43830 43815 43944 44052
= 43823 44039
refl 43820
law 44055
subst 44054 43819 43825 5378 44056
subst 43824 43826 43815 44053 44057
+ 5091 598
+ 953 44059
= 1 43823
+ 44059 953
+ 24597 605
+ 44063 43950
= 44064 1
+ 953 598
+ 5091 44066
+ 24597 43958
+ 43950 32881
= 44068 44069
+ 24633 8
+ 24633 1
+ 5 44072
= 44071 44073
all 44074
spec 34 5091 5378
spec 44075 953 44076
spec 44070 598 44077
+ 598 953
+ 5091 44079
+ 605 43950
+ 24597 44081
= 44082 32881
spec 16278 953 16279
refl 44080
law 44085
subst 44083 44079 44066 44084 44086
+ 44063 1
+ 24597 2797
= 44088 44089
+ 24633 5
+ 44091 1
= 44092 44071
all 44093
spec 23 5091 5378
spec 44094 598 44095
spec 44090 953 44096
subst 44065 44080 44067 44087 44097
subst 44065 44067 44060 44078 44098
+ 44059 27921
+ 44063 43822
= 44101 44088
refl 44100
law 44103
subst 44102 27921 953 43987 44104
= 43821 1
+ 598 5091
spec 16278 5091 16279
= 43821 2797
spec 27299 127 27300
refl 43819
law 44111
subst 44109 43491 5091 44110 44112
subst 44106 44107 44059 44108 44113
subst 44054 43819 44059 44114 44056
subst 43824 44100 44062 44105 44115
subst 43824 44062 44060 44099 44116
subst 44061 43820 44060 44117 44056
+ 953 5091
+ 598 44119
+ 43950 24597
+ 605 44121
= 44122 1
+ 953 44107
+ 605 24597
+ 43950 44125
= 44126 43958
refl 44124
law 44128
subst 44127 44107 44059 44108 44129
+ 605 43958
+ 43950 2797
= 44131 44132
spec 16232 953 16233
spec 44133 5091 44134
subst 44123 44124 44060 44130 44135
= 43806 2797
= 43805 1
* 605 28091
* 776 28267
= 44140 1
+ 27921 43491
+ 43822 24763
= 44143 1
+ 953 43491
+ 43950 24763
= 44146 43958
refl 44145
law 44148
subst 44147 43491 5091 44110 44149
+ 1 24763
= 44143 44151
refl 44142
law 44153
subst 44152 27921 953 43987 44154
subst 44144 44145 44119 44150 44155
* 776 25
+ 43822 26923
= 44157 44158
spec 27413 5 27414
spec 44159 127 44160
subst 44141 44142 44119 44156 44161
= 43805 26923
spec 26891 5 26892
refl 43812
law 44165
subst 44163 150 28091 44164 44166
subst 44138 44139 44119 44162 44167
refl 43813
law 44169
subst 44137 43812 44119 44168 44170
subst 43818 44120 44060 44136 44171
subst 43818 44060 43820 44118 44172
subst 43818 43820 43815 44058 44173
mp 43816 43817 44174
intro 44175
mp 43810 43811 44176
intro 44177
mp 43804 5378 44178
intro 44179
gen 44180
mp 43461 5378 44181
intro 44182
dne 44183
mp 43795 5378 44184
intro 44185
gen 44186
mp 43464 5378 44187
intro 44188
dne 44189
mp 43787 5378 44190
intro 44191
gen 44192
mp 2456 5378 44193
intro 44194
dne 44195
mp 43780 5378 44196
intro 44197
gen 44198
mp 2459 5378 44199
intro 44200
dne 44201
intro 44202
intro 44203
gen 44204
gen 44205
gen 44206
gen 44207
mp 2482 43773 44208
intro 44209
+ 127 161
= 1087 44211
imp 44212 89
all 44213
imp 44214 89
= 1087 161
imp 44216 89
all 44217
imp 44218 89
= 2063 27694
imp 44220 89
all 44221
imp 44222 89
= 2063 142
imp 44224 89
all 44225
imp 44226 89
imp 44223 44227
imp 2067 44228
= 2263 18
imp 44230 89
all 44231
imp 44232 89
imp 44233 38386
imp 2306 44234
all 44235
spec 2437 127 5378
spec 44236 17 44237
spec 44229 163 44238
= 163 163
spec 44217 5 5378
refl 163
law 44242
mp 44240 44241 44243
intro 44244
mp 44219 44239 44245
= 339 2439
spec 44213 1 5378
= 2483 1
= 1 44211
refl 2439
law 44251
subst 44250 2439 2440 5378 44252
+ 0 2483
= 1 44254
= 44254 1
+ 0 1895
spec 3 1895 5378
= 44254 2
refl 2440
law 44260
subst 44259 339 1895 40925 44261
subst 44256 44257 1895 44258 44262
subst 44255 2440 1895 44263 44261
subst 44249 1895 2440 44264 40925
subst 44249 2440 2439 44253 44265
mp 44247 44248 44266
intro 44267
mp 44215 44246 44268
mp 2509 5378 44269
intro 44270
gen 44271
mp 2443 5378 44272
intro 44273
dne 44274
mp 343 5378 44275
intro 44276
gen 44277
mp 2446 5378 44278
intro 44279
dne 44280
intro 44281
gen 44282
gen 44283
mp 2450 44210 44284
intro 44285
= 339 30658
imp 44287 89
all 44288
imp 44289 89
= 1087 17
imp 44291 89
all 44292
imp 44293 89
= 1087 18
imp 44295 89
all 44296
imp 44297 89
imp 44298 1091
imp 44294 44299
spec 36104 1 36105
spec 44300 5 44301
mp 1177 44302 5378
subst 1091 8 13 30725 5378
mp 44290 44303 44304
intro 44305
intro 44306
gen 44307
gen 44308
gen 44309
mp 2438 44286 44310
intro 44311
= 1087 2895
imp 44313 89
all 44314
= 2063 127
imp 44316 89
all 44317
imp 44318 89
= 3330 142
imp 44320 89
all 44321
imp 44322 89
spec 102 142 5378
subst 2306 0 17 15783 44324
intro 44325
= 128 0
imp 44327 89
all 44328
imp 44329 89
spec 2341 17 5378
+ 0 142
= 37766 44332
imp 44333 89
all 44334
imp 44335 89
+ 0 5
= 32912 44337
imp 44338 89
all 44339
imp 44340 89
= 143 0
imp 44342 89
all 44343
imp 44344 89
imp 44341 44345
= 26775 18
imp 44347 89
all 44348
imp 44349 89
imp 44350 36152
all 44351
spec 181 17 5378
spec 44352 0 44353
spec 44346 127 44354
= 3330 44332
imp 44356 89
all 44357
imp 44358 89
= 37766 3329
imp 44360 89
all 44361
imp 44362 89
= 32116 4283
imp 44364 89
all 44365
imp 44366 89
+ 4283 1
= 44368 5
imp 44369 89
all 44370
imp 44371 89
= 32116 5
imp 44373 89
all 44374
imp 44375 89
imp 44372 44376
imp 44367 44377
+ 0 127
= 37710 17
imp 44380 89
all 44381
imp 44382 89
= 37710 5
imp 44384 89
all 44385
imp 44386 89
imp 123 44387
imp 44383 44388
all 44389
spec 140 26823 5378
spec 44390 2895 44391
spec 44378 44379 44392
= 26823 2895
= 26826 1
imp 44395 44376
spec 125 26823 5378
spec 44396 2895 44397
refl 2895
law 44399
subst 39724 2895 26823 26893 44400
mp 44394 44398 44401
mp 44363 44393 44402
= 143 44332
imp 44404 89
all 44405
imp 44406 89
= 44368 450
imp 44408 89
all 44409
imp 44410 89
imp 27143 44372
imp 44411 44412
= 4343 17
imp 44414 89
all 44415
imp 44416 89
= 4343 5
imp 44418 89
all 44419
imp 44420 89
imp 123 44421
imp 44417 44422
all 44423
spec 140 2895 5378
spec 44424 127 44425
spec 44413 44379 44426
mp 44323 44427 5378
= 127 44379
imp 19782 27143
spec 125 127 5378
spec 44430 44379 44431
= 1 44332
spec 3 127 5378
refl 44379
law 44435
subst 44433 44379 127 44434 44436
mp 44429 44432 44437
mp 44407 44428 44438
mp 44359 44403 44439
mp 44336 44355 44440
mp 44330 44331 44441
mp 1023 44326 44442
intro 44443
= 42611 142
imp 44445 89
all 44446
imp 44447 89
= 3330 2451
imp 44449 89
all 44450
imp 44451 89
= 44368 41704
imp 44453 89
all 44454
imp 44455 89
+ 41704 1
= 44457 5
imp 44458 89
all 44459
imp 44460 89
imp 44461 44372
imp 44456 44462
spec 44424 1087 44425
spec 44463 127 44464
= 2895 1087
= 3329 1
imp 44467 44372
spec 125 2895 5378
spec 44468 1087 44469
= 1 2451
refl 1087
law 44472
subst 44471 1087 2895 5378 44473
mp 44466 44470 44474
mp 44452 44465 44475
= 42422 142
imp 44477 89
all 44478
imp 44479 89
= 42611 41697
imp 44481 89
all 44482
imp 44483 89
= 44457 40747
imp 44485 89
all 44486
imp 44487 89
+ 40747 1
= 44489 5
imp 44490 89
all 44491
imp 44492 89
imp 44493 44461
imp 44488 44494
+ 43491 1
= 44496 17
imp 44497 89
all 44498
imp 44499 89
= 44496 5
imp 44501 89
all 44502
imp 44503 89
imp 123 44504
imp 44500 44505
all 44506
spec 140 1087 5378
spec 44507 2483 44508
spec 44495 127 44509
= 1620 450
imp 44511 89
all 44512
imp 44513 89
= 1412 598
imp 44515 89
all 44516
imp 44517 89
= 44457 4258
imp 44519 89
all 44520
imp 44521 89
imp 123 44522
imp 44518 44523
= 2797 605
imp 44525 89
all 44526
imp 44527 89
= 26544 27921
imp 44529 89
all 44530
imp 44531 89
imp 123 44532
imp 44528 44533
all 44534
= 4337 127
imp 44536 89
all 44537
imp 44538 89
+ 43822 1
= 44540 163
imp 44541 89
all 44542
imp 44543 89
imp 123 44544
imp 44539 44545
all 44546
all 44547
spec 172 142 5378
spec 44548 142 44549
spec 44535 1 44550
spec 44524 5 44551
spec 107 142 5378
mp 44514 44552 44553
imp 373 365
spec 221 5 5378
spec 44555 1 44556
mp 215 44557 5378
mp 219 44554 44558
mp 44484 44510 44559
= 2483 127
= 41697 1
imp 44562 44493
spec 125 2483 5378
spec 44563 127 44564
mp 44561 44565 5378
mp 44480 44560 44566
mp 44448 44476 44567
mp 44323 44444 44568
mp 44319 5378 44569
intro 44570
= 2263 142
imp 44572 89
all 44573
imp 44574 89
spec 44573 1 5378
= 42223 3329
+ 1 4258
= 44578 26810
= 4258 142
imp 44579 44580
+ 1 26543
= 44582 13
= 26543 5
imp 44583 44584
all 44585
spec 46 2063 5378
spec 44586 127 44587
spec 44581 142 44588
= 43156 1
+ 41697 2063
+ 40747 4258
= 44592 1
* 450 25
* 598 150
= 44595 1
= 44595 2263
refl 44594
law 44598
subst 44597 25 5 5378 44599
subst 44596 2451 3329 5378 44600
= 1 44595
* 598 128
+ 40747 2263
= 44603 44604
* 605 8
+ 27921 2841
= 44606 44607
all 44608
spec 74 450 5378
spec 44609 17 44610
spec 44605 1 44611
subst 44602 44594 44591 44612 44599
subst 44593 44594 3329 44601 44613
= 43156 44578
= 1 40747
refl 41697
law 44617
subst 44616 41697 142 5378 44618
refl 42223
law 44620
subst 44615 142 41697 44619 44621
subst 44590 44591 3329 44614 44622
mp 44577 44589 44623
mp 44316 44576 44624
intro 44625
mp 44575 5378 44626
intro 44627
gen 44628
mp 122 5378 44629
intro 44630
dne 44631
mp 44319 5378 44632
intro 44633
mp 215 44571 44634
intro 44635
dne 44636
mp 44319 5378 44637
intro 44638
gen 44639
mp 44315 5378 44640
intro 44641
dne 44642
mp 44294 5378 44643
intro 44644
gen 44645
mp 342 5378 44646
intro 44647
dne 44648
intro 44649
intro 44650
gen 44651
gen 44652
gen 44653
mp 2433 44312 44654
intro 44655
mp 2408 5378 5378
intro 44657
intro 44658
mp 2410 5378 44659
intro 44660
dne 44661
mp 369 5378 5378
intro 44663
intro 44664
mp 2407 44662 44665
intro 44666
dne 44667
mp 369 5378 44668
mp 2410 5378 43207
intro 44670
dne 44671
mp 502 5378 44672
imp 583 502
imp 454 44674
all 44675
imp 44676 89
imp 36215 44677
imp 44678 89
imp 44679 89
imp 41503 44680
mp 44679 5378 5378
intro 44682
intro 44683
mp 44681 5378 44684
intro 44685
dne 44686
mp 44676 5378 5378
intro 44688
intro 44689
mp 44678 44687 44690
intro 44691
dne 44692
spec 44675 1 44693
mp 583 44694 5378
mp 502 44695 5378
intro 44696
intro 44697
gen 44698
mp 2414 44673 44699
intro 44700
mp 2417 44669 44701
intro 44702
intro 44703
gen 44704
gen 44705
gen 44706
mp 2424 44656 44707
intro 44708
imp 2379 89
all 44710
imp 44711 89
imp 42419 89
all 44713
imp 44714 89
spec 44713 1 5378
imp 2550 42419
imp 2591 42445
all 44718
imp 42537 42471
all 44720
all 44721
spec 2383 127 5378
spec 44722 17 44723
spec 44719 5 44724
spec 44717 1 44725
mp 2357 44726 5378
mp 2379 44716 44727
intro 44728
mp 44715 5378 44729
intro 44730
gen 44731
mp 2359 5378 44732
intro 44733
dne 44734
mp 44712 5378 44735
intro 44736
gen 44737
mp 2362 42951 44738
intro 44739
dne 44740
mp 2400 5378 44741
intro 44742
= 5 5
imp 206 44744
+ 59 17
= 44746 17
imp 44747 89
all 44748
imp 44749 89
imp 44750 89
imp 201 44751
imp 44752 89
imp 330 44753
imp 44754 89
imp 44745 44755
imp 44756 89
spec 2398 5 5378
intro 17429
mp 44745 5378 44759
mp 44754 44760 43009
intro 44761
mp 44757 44758 44762
intro 44763
mp 2400 5378 44764
intro 44765
mp 207 44743 44766
intro 44767
dne 44768
gen 44769
gen 44770
mp 2402 44709 44771
intro 44772
mp 2367 5378 43042
mp 509 5378 43036
spec 2370 5 5378
mp 2356 5378 42552
intro 44777
dne 44778
mp 2354 44776 44779
intro 44780
mp 2372 44775 44781
intro 44782
intro 44783
mp 2376 44774 44784
intro 44785
intro 44786
gen 44787
gen 44788
gen 44789
gen 44790
mp 2384 44773 44791
intro 44792
spec 423 1 5378
mp 330 44794 5378
imp 4225 89
all 44796
imp 44797 89
imp 42354 89
all 44799
imp 44800 89
subst 1118 5 208 5378 17429
= 7 183
imp 44803 89
all 44804
imp 44805 89
+ 1364 5
= 44807 142
imp 44808 89
all 44809
imp 44810 89
imp 44811 89
imp 44806 44812
imp 44813 89
imp 44814 89
all 44815
spec 401 1 5378
spec 400 17 44817
+ 42772 1
= 44819 450
imp 44820 89
imp 42026 44821
imp 44822 89
imp 44823 89
all 44824
imp 44825 89
imp 44826 89
all 44827
imp 44828 89
= 7 649
imp 44830 89
all 44831
imp 44832 89
+ 654 1
= 44834 598
imp 44835 89
imp 44833 44836
imp 44837 89
imp 44838 89
all 44839
imp 44840 89
imp 44841 89
all 44842
imp 44843 89
spec 44842 1 5378
imp 672 44809
imp 44846 89
spec 44824 5 5378
mp 672 5378 5378
mp 44808 44849 5378
intro 44850
mp 44847 44848 44851
intro 44852
mp 44826 44845 44853
intro 44854
mp 44844 5378 44855
intro 44856
gen 44857
mp 44810 5378 44858
intro 44859
dne 44860
intro 44861
mp 44811 5378 5378
intro 44863
intro 44864
mp 44813 5378 44865
intro 44866
dne 44867
mp 44811 44862 44868
intro 44869
mp 44806 5378 5378
intro 44871
intro 44872
mp 44813 5378 44873
intro 44874
dne 44875
mp 44806 44870 44876
intro 44877
mp 44814 44878 5378
mp 44829 5378 44879
intro 44880
gen 44881
mp 44816 44818 44882
intro 44883
dne 44884
subst 44801 208 5 44802 44885
mp 44798 5378 44886
intro 44887
gen 44888
mp 211 44795 44889
intro 44890
dne 44891
intro 44892
gen 44893
gen 44894
mp 2366 44793 44895
intro 44896
mp 102 5378 41809
spec 92 1 5378
mp 92 5378 44899
gen 36463
mp 2345 44900 44901
intro 44902
mp 2348 44898 44903
intro 44904
gen 44905
mp 2352 44897 44906
intro 44907
spec 229 1 5378
spec 228 0 44909
mp 2340 44910 5378
mp 112 44911 36167
intro 44912
gen 44913
mp 2342 44908 44914
intro 44915
imp 2873 2835
imp 44917 89
imp 44918 89
all 44919
imp 44920 89
imp 44921 2849
imp 44922 89
imp 44923 89
imp 2997 44924
imp 44925 89
imp 44926 89
imp 2858 44927
imp 44928 89
imp 4011 2999
imp 44930 89
imp 44931 89
all 44932
imp 44933 89
imp 44934 3007
imp 44935 89
imp 44936 89
imp 34514 44937
imp 44938 89
imp 44939 89
imp 3997 44940
imp 44941 89
= 17 142
imp 44942 44943
imp 44929 44944
imp 33286 36352
imp 39936 44946
all 44947
all 44948
spec 38493 5 38517
spec 44949 1 44950
spec 36383 127 44951
spec 44945 17 44952
mp 2318 44953 5378
mp 2279 44954 5378
mp 42392 5378 44955
intro 44956
gen 44957
mp 2329 5378 44958
intro 44959
dne 44960
intro 44961
gen 44962
intro 44963
gen 44964
gen 44965
gen 44966
gen 44967
mp 2337 44916 44968
intro 44969
imp 2218 89
= 8 450
imp 44972 89
all 44973
imp 44974 89
imp 44975 19782
imp 27143 44976
spec 229 127 5378
spec 44977 5 44978
imp 2250 2685
all 44980
imp 44981 2101
imp 2101 44981
imp 44983 89
imp 44982 44984
imp 2295 2296
all 44986
imp 2873 2998
all 44988
imp 4011 3066
all 44990
imp 44991 42735
imp 42735 44991
imp 44993 89
imp 44992 44994
imp 44995 89
imp 2883 44996
imp 44989 44997
imp 2796 44998
imp 2783 44999
imp 29840 15130
all 45001
imp 34548 2787
all 45003
imp 45004 27202
imp 27202 45004
imp 45006 89
imp 45005 45007
imp 45008 89
imp 29792 45009
imp 45002 45010
imp 15137 45011
imp 28132 45012
all 45013
imp 30272 1075
all 45015
imp 30841 583
all 45017
= 2797 17
imp 45019 89
all 45020
imp 45021 89
imp 45018 45022
imp 45022 45018
imp 45024 89
imp 45023 45025
imp 45026 89
imp 28192 45027
imp 45016 45028
imp 1086 45029
imp 28187 45030
all 45031
all 45032
imp 30399 1075
all 45034
imp 28356 583
all 45036
imp 45037 2101
imp 2101 45037
imp 45039 89
imp 45038 45040
imp 45041 89
imp 28371 45042
imp 45035 45043
imp 1086 45044
imp 28365 45045
all 45046
all 45047
all 45048
spec 2114 450 5378
spec 45049 127 45050
spec 45033 142 45051
spec 45014 5 45052
spec 45000 1 45053
= 2797 5
imp 45055 89
all 45056
imp 45057 89
imp 45058 89
imp 45059 4268
spec 645 450 5378
spec 45060 51 45061
mp 44971 45062 5378
mp 2261 45054 45063
mp 2262 45064 5378
imp 3015 44989
imp 33227 45002
all 45067
imp 30272 1076
imp 45069 89
imp 45070 89
all 45071
imp 45072 89
imp 1086 28192
imp 28187 45074
imp 45075 89
imp 45073 45076
imp 45077 89
imp 45078 89
imp 1024 45079
imp 45080 89
imp 45081 89
imp 30258 45082
imp 45083 89
imp 45084 45016
all 45085
all 45086
spec 2171 450 5378
spec 45087 142 45088
spec 45068 5 45089
spec 45066 1 45090
mp 2318 45091 5378
mp 44987 45065 45092
imp 3015 3006
imp 33227 33218
all 45095
imp 45084 45075
all 45097
all 45098
spec 2176 450 5378
spec 45099 142 45100
spec 45096 5 45101
spec 45094 1 45102
mp 2318 45103 5378
mp 2261 45104 45063
mp 2262 45105 5378
mp 2307 45093 45106
mp 44982 5378 5378
intro 45108
intro 45109
mp 44985 45107 45110
intro 45111
dne 45112
imp 44942 44991
imp 29840 2787
all 45115
imp 33227 45116
all 45117
imp 30272 583
all 45119
imp 45084 45120
all 45121
all 45122
spec 2183 450 5378
spec 45123 142 45124
spec 45118 127 45125
spec 45114 17 45126
mp 2279 45127 5378
mp 44981 45113 45128
mp 2101 44979 45129
imp 2295 2685
all 45131
imp 45132 41927
imp 41927 45132
imp 45134 89
imp 45133 45135
imp 2250 2251
all 45137
imp 4011 2998
all 45139
imp 2873 3066
all 45141
imp 45142 42731
imp 42731 45142
imp 45144 89
imp 45143 45145
imp 45146 89
imp 2883 45147
imp 45140 45148
imp 2796 45149
imp 2783 45150
imp 33448 2787
all 45152
imp 45153 2101
imp 2101 45153
imp 45155 89
imp 45154 45156
imp 45157 89
imp 29792 45158
imp 45002 45159
imp 15137 45160
imp 28132 45161
all 45162
imp 28283 583
all 45164
imp 45165 36152
imp 36152 45165
imp 45167 89
imp 45166 45168
imp 45169 89
imp 28192 45170
imp 45016 45171
imp 1086 45172
imp 28187 45173
all 45174
all 45175
spec 45049 5 45050
spec 45176 142 45177
spec 45163 127 45178
spec 45151 17 45179
mp 2261 45180 45063
mp 2262 45181 5378
imp 44942 45140
spec 45068 127 45089
spec 45183 17 45184
mp 2279 45185 5378
mp 45138 45182 45186
imp 44942 3006
spec 45096 127 45101
spec 45188 17 45189
mp 2279 45190 5378
mp 2261 45191 45063
mp 2262 45192 5378
mp 2268 45187 45193
mp 45133 5378 5378
intro 45195
intro 45196
mp 45136 45194 45197
intro 45198
dne 45199
imp 3015 45142
spec 45118 5 45125
spec 45201 1 45202
mp 2318 45203 5378
mp 45132 45200 45204
mp 41927 45130 45205
mp 2319 5378 45206
intro 45207
imp 2295 2188
imp 45209 89
imp 45210 89
all 45211
imp 45212 89
imp 2194 2307
imp 2261 45214
imp 45215 89
imp 45213 45216
imp 45217 89
imp 45218 89
imp 2186 45219
imp 45220 89
imp 45221 89
imp 2280 45222
imp 45223 89
imp 2185 1023
imp 2873 2188
imp 45226 89
imp 45227 89
all 45228
imp 45229 89
imp 2194 2883
imp 2783 45231
imp 45232 89
imp 45230 45233
imp 45234 89
imp 45235 89
imp 45225 45236
imp 45237 89
imp 45238 89
imp 2858 45239
imp 45240 89
imp 45241 1023
imp 29840 2188
imp 45243 89
imp 45244 89
all 45245
imp 45246 89
imp 2194 29792
imp 28132 45248
imp 45249 89
imp 45247 45250
imp 45251 89
imp 45252 89
imp 2186 45253
imp 45254 89
imp 45255 89
imp 29824 45256
imp 45257 89
imp 45258 1021
all 45259
spec 2208 450 5378
spec 45260 5 45261
spec 45242 1 45262
imp 206 1023
= 2136 5
imp 45265 89
imp 2873 45266
imp 45267 89
imp 45268 89
all 45269
imp 45270 89
imp 207 2846
imp 2783 45272
imp 45273 89
imp 45271 45274
imp 45275 89
imp 45276 89
imp 45264 45277
imp 45278 89
imp 45279 89
imp 2858 45280
imp 45281 89
subst 45282 142 0 5378 5378
mp 45224 45263 45283
subst 1118 5 0 45284 17429
imp 2185 1130
imp 41803 89
imp 2250 45287
imp 45288 89
imp 45289 89
all 45290
imp 45291 89
imp 2194 2268
imp 2261 45293
imp 45294 89
imp 45292 45295
imp 45296 89
imp 45297 89
imp 45286 45298
imp 45299 89
imp 45300 89
imp 2219 45301
imp 45302 89
imp 2185 1410
imp 4011 2188
imp 45305 89
imp 45306 89
all 45307
imp 45308 89
imp 45309 45233
imp 45310 89
imp 45311 89
imp 45304 45312
imp 45313 89
imp 45314 89
imp 3997 45315
imp 45316 89
imp 45317 1410
spec 45260 127 45261
spec 45318 17 45319
imp 206 1410
= 3743 5
imp 45322 89
imp 4011 45323
imp 45324 89
imp 45325 89
all 45326
imp 45327 89
imp 207 34205
imp 2783 45329
imp 45330 89
imp 45328 45331
imp 45332 89
imp 45333 89
imp 45321 45334
imp 45335 89
imp 45336 89
imp 3997 45337
imp 45338 89
subst 45339 142 0 5378 5378
mp 45303 45320 45340
subst 19782 0 5 45285 45341
mp 2319 5378 45342
intro 45343
mp 2262 45208 45344
intro 45345
dne 45346
mp 2319 5378 45347
intro 45348
imp 3015 2858
imp 33227 29824
all 45351
imp 45084 30258
all 45353
all 45354
spec 2213 450 5378
spec 45355 142 45356
spec 45352 5 45357
spec 45350 1 45358
mp 2318 45359 5378
mp 2218 45360 5378
subst 1118 5 0 45361 17429
imp 44942 3997
spec 45352 127 45357
spec 45363 17 45364
mp 2279 45365 5378
mp 2218 45366 5378
subst 19782 0 5 45362 45367
mp 2319 5378 45368
intro 45369
mp 44971 45349 45370
intro 45371
dne 45372
intro 45373
intro 45374
gen 45375
gen 45376
gen 45377
gen 45378
gen 45379
gen 45380
mp 2327 44970 45381
intro 45382
mp 1020 5378 5378
intro 45384
mp 1094 5378 5378
intro 45386
intro 45387
mp 1096 5378 45388
intro 45389
dne 45390
mp 1094 45385 45391
intro 45392
mp 1081 5378 5378
intro 45394
intro 45395
mp 1096 5378 45396
intro 45397
dne 45398
mp 1081 45393 45399
intro 45400
mp 1097 5378 5378
intro 45402
intro 45403
mp 1099 5378 45404
intro 45405
dne 45406
mp 1097 45401 45407
intro 45408
mp 1099 5378 28036
intro 45410
dne 45411
mp 1024 45409 45412
intro 45413
mp 1100 5378 5378
intro 45415
intro 45416
mp 1102 5378 45417
intro 45418
dne 45419
mp 1100 45414 45420
intro 45421
mp 1022 5378 5378
intro 45423
intro 45424
mp 1102 5378 45425
intro 45426
dne 45427
mp 1022 45422 45428
intro 45429
mp 1103 45430 5378
intro 45431
intro 45432
gen 45433
gen 45434
gen 45435
gen 45436
mp 2214 45383 45437
intro 45438
mp 2185 5378 27836
intro 45440
mp 2196 5378 5378
intro 45442
intro 45443
mp 2198 5378 45444
intro 45445
dne 45446
mp 2196 45441 45447
intro 45448
mp 2193 5378 5378
intro 45450
intro 45451
mp 2198 5378 45452
intro 45453
dne 45454
mp 2193 45449 45455
intro 45456
mp 2199 5378 5378
intro 45458
intro 45459
mp 2201 5378 45460
intro 45461
dne 45462
mp 2199 45457 45463
intro 45464
mp 2186 5378 5378
intro 45466
intro 45467
mp 2201 5378 45468
intro 45469
dne 45470
mp 2186 45465 45471
intro 45472
mp 2202 5378 5378
intro 45474
intro 45475
mp 2204 5378 45476
intro 45477
dne 45478
mp 2202 45473 45479
intro 45480
mp 1129 5378 5378
intro 45482
intro 45483
mp 2204 5378 45484
intro 45485
dne 45486
mp 1129 45481 45487
intro 45488
mp 2205 45489 5378
intro 45490
gen 45491
gen 45492
gen 45493
mp 2209 45439 45494
intro 45495
spec 581 5 5378
imp 2135 2137
imp 2279 45498
imp 4011 2835
imp 45500 89
imp 45501 89
all 45502
imp 45503 89
imp 45504 2849
imp 45505 89
imp 45506 89
imp 34514 45507
imp 45508 89
imp 45509 89
imp 3997 45510
imp 45511 89
imp 2250 2296
imp 45512 45513
all 45514
imp 3033 2998
imp 33753 45516
all 45517
all 45518
imp 28178 2138
imp 45520 89
imp 45521 89
all 45522
imp 45523 89
= 27410 17
imp 45525 89
all 45526
imp 45527 89
imp 45528 89
imp 1173 45529
imp 28187 45530
imp 45531 89
imp 45524 45532
imp 45533 89
imp 45534 89
imp 2121 45535
imp 45536 89
imp 45537 89
imp 28148 45538
imp 45539 89
imp 29840 1075
imp 45540 45541
all 45542
all 45543
all 45544
spec 2165 142 5378
spec 45545 127 45546
spec 45519 17 45547
spec 45515 5 45548
spec 45499 1 45549
mp 2159 45550 5378
mp 1074 45551 5378
mp 1075 45497 45552
intro 45553
intro 45554
gen 45555
intro 45556
gen 45557
gen 45558
gen 45559
gen 45560
mp 2184 45496 45561
intro 45562
mp 1085 5378 5378
mp 1086 45564 5378
intro 45565
mp 1094 45566 45391
intro 45567
mp 1081 45568 45399
intro 45569
mp 1097 45570 45407
intro 45571
mp 1024 45572 45412
intro 45573
mp 1100 45574 45420
intro 45575
mp 1022 45576 45428
intro 45577
mp 1103 45578 5378
intro 45579
intro 45580
intro 45581
gen 45582
gen 45583
gen 45584
gen 45585
mp 2177 45563 45586
intro 45587
intro 45552
gen 45589
intro 45590
gen 45591
gen 45592
gen 45593
gen 45594
mp 2172 45588 45595
intro 45596
= 34466 142
imp 2124 1997
imp 45599 89
imp 45600 89
imp 262 45601
imp 45602 89
imp 45603 89
all 45604
imp 45605 89
imp 45606 89
all 45607
imp 45608 89
imp 2239 1776
imp 45610 89
imp 45611 89
imp 262 45612
imp 45613 89
imp 45614 89
all 45615
imp 45616 89
imp 45617 89
all 45618
imp 45619 89
imp 2250 119
imp 45620 45621
imp 4000 1586
imp 45623 89
imp 45624 89
imp 262 45625
imp 45626 89
imp 45627 89
all 45628
imp 45629 89
imp 45630 89
all 45631
imp 45632 89
imp 4011 119
imp 45633 45634
all 45635
imp 29829 1387
imp 45637 89
imp 45638 89
imp 262 45639
imp 45640 89
imp 45641 89
all 45642
imp 45643 89
imp 45644 89
all 45645
imp 45646 89
imp 29840 119
imp 45647 45648
all 45649
all 45650
spec 1922 450 5378
spec 45651 127 45652
spec 45636 1 45653
spec 45622 5 45654
mp 2135 45655 5378
mp 45609 45656 5378
subst 2251 1 5 45657 5378
intro 45658
mp 2137 5378 5378
intro 45660
intro 45661
mp 2139 5378 45662
intro 45663
dne 45664
mp 2137 45659 45665
intro 45666
mp 2135 5378 5378
intro 45668
intro 45669
mp 2139 5378 45670
intro 45671
dne 45672
mp 2135 45667 45673
intro 45674
mp 2140 45675 5378
mp 45598 5378 45676
intro 45677
gen 45678
mp 2142 5378 45679
intro 45680
dne 45681
intro 45682
mp 2150 5378 5378
intro 45684
intro 45685
mp 2152 5378 45686
intro 45687
dne 45688
mp 2150 45683 45689
intro 45690
mp 2143 5378 5378
intro 45692
intro 45693
mp 2152 5378 45694
intro 45695
dne 45696
mp 2143 45691 45697
intro 45698
mp 2153 5378 5378
intro 45700
intro 45701
mp 2155 5378 45702
intro 45703
dne 45704
mp 2153 45699 45705
intro 45706
mp 2121 5378 5378
intro 45708
intro 45709
mp 2155 5378 45710
intro 45711
dne 45712
mp 2121 45707 45713
intro 45714
mp 2156 5378 5378
intro 45716
intro 45717
mp 2158 5378 45718
intro 45719
dne 45720
mp 2156 45715 45721
intro 45722
mp 2120 5378 5378
intro 45724
intro 45725
mp 2158 5378 45726
intro 45727
dne 45728
mp 2120 45723 45729
intro 45730
mp 2159 45731 5378
intro 45732
intro 45733
gen 45734
gen 45735
gen 45736
gen 45737
gen 45738
mp 2166 45597 45739
intro 45740
imp 2060 89
all 45742
imp 769 2236
all 45744
all 45745
imp 45746 847
imp 45747 89
imp 45748 89
imp 262 45749
imp 45750 89
imp 45751 89
all 45752
imp 45753 89
imp 45754 89
all 45755
imp 45756 89
imp 45757 89
all 45758
imp 45759 89
spec 1840 142 5378
spec 45760 5 45761
imp 3403 89
all 45763
imp 769 2819
all 45765
all 45766
imp 45767 847
imp 45768 89
imp 45769 89
imp 262 45770
imp 45771 89
imp 45772 89
all 45773
imp 45774 89
imp 45775 89
all 45776
imp 45777 89
imp 45778 89
all 45779
imp 45780 89
spec 1840 450 5378
spec 45781 142 45782
= 43682 450
imp 45784 89
all 45785
imp 45786 89
= 43682 2705
imp 45788 89
all 45789
imp 45790 89
* 43846 1
= 45792 163
imp 45793 89
all 45794
imp 45795 89
imp 45796 29791
imp 1086 45797
* 161 1
= 45799 2483
imp 45800 89
all 45801
imp 45802 89
imp 45803 1845
imp 1173 45804
all 45805
spec 2025 5 5378
spec 45806 598 45807
spec 45798 17 45808
subst 41802 34466 142 5378 41807
subst 19662 34466 0 41805 45810
mp 1410 5378 45811
intro 45812
mp 1268 45809 45813
= 45792 5
imp 45815 89
all 45816
imp 45817 89
subst 45818 142 34466 45810 5378
mp 45791 45814 45819
mp 36339 5378 45820
intro 45821
= 43682 5
imp 45823 89
all 45824
imp 45825 89
= 45792 17
imp 45827 89
all 45828
imp 45829 89
imp 1845 45818
imp 45830 45831
* 44005 1
= 45833 17
imp 45834 89
all 45835
imp 45836 89
= 45833 5
imp 45838 89
all 45839
imp 45840 89
imp 1845 45841
imp 45837 45842
all 45843
spec 1849 1851 5378
spec 45844 1 45845
spec 45832 142 45846
imp 29539 2236
all 45848
all 45849
s 44005
+ 45851 1
= 45852 29545
imp 45853 89
all 45854
imp 45855 89
+ 29550 44005
= 17 45857
imp 45858 89
all 45859
imp 45860 89
imp 45861 89
imp 45856 45862
imp 45863 89
imp 45864 89
imp 45850 45865
imp 45866 89
imp 45867 89
imp 262 45868
imp 45869 89
imp 45870 89
all 45871
imp 45872 89
imp 45873 89
all 45874
imp 45875 89
= 184 1535
imp 45877 89
all 45878
imp 45879 89
imp 45880 2819
all 45881
all 45882
* 450 1418
s 45884
+ 45885 1
s 1404
* 45887 5
s 45888
= 45886 45889
imp 45890 89
all 45891
imp 45892 89
* 1 45889
+ 45894 45884
= 17 45895
imp 45896 89
all 45897
imp 45898 89
imp 45899 89
imp 45893 45900
imp 45901 89
imp 45902 89
imp 45883 45903
imp 45904 89
imp 45905 89
imp 262 45906
imp 45907 89
imp 45908 89
all 45909
imp 45910 89
imp 45911 89
all 45912
imp 45913 89
imp 36510 45818
imp 45914 45915
imp 35262 45916
= 5058 776
imp 45918 89
all 45919
imp 45920 89
imp 3439 29768
all 45922
all 45923
= 648 3445
imp 45925 89
all 45926
imp 45927 89
+ 3450 142
= 17 45929
imp 45930 89
all 45931
imp 45932 89
imp 45933 89
imp 45928 45934
imp 45935 89
imp 45936 89
imp 45924 45937
imp 45938 89
imp 45939 89
imp 262 45940
imp 45941 89
imp 45942 89
all 45943
imp 45944 89
imp 45945 89
all 45946
imp 45947 89
imp 6628 29768
all 45949
all 45950
imp 45951 6663
imp 45952 89
imp 45953 89
imp 262 45954
imp 45955 89
imp 45956 89
all 45957
imp 45958 89
imp 45959 89
all 45960
imp 45961 89
imp 45962 1845
imp 45948 45963
imp 45921 45964
all 45965
imp 30139 28164
all 45967
all 45968
= 648 30145
imp 45970 89
all 45971
imp 45972 89
+ 30150 142
= 17 45974
imp 45975 89
all 45976
imp 45977 89
imp 45978 89
imp 45973 45979
imp 45980 89
imp 45981 89
imp 45969 45982
imp 45983 89
imp 45984 89
imp 262 45985
imp 45986 89
imp 45987 89
all 45988
imp 45989 89
imp 45990 89
all 45991
imp 45992 89
imp 30272 1845
imp 45993 45994
imp 27717 45995
all 45996
all 45997
imp 28401 1997
imp 45999 89
imp 46000 89
imp 262 46001
imp 46002 89
imp 46003 89
all 46004
imp 46005 89
imp 46006 89
all 46007
imp 46008 89
imp 30399 1845
imp 46009 46010
imp 147 46011
all 46012
all 46013
all 46014
spec 2015 598 5378
spec 46015 384 46016
spec 45998 450 46017
spec 45966 1851 46018
spec 45917 1 46019
= 1412 142
imp 46021 89
all 46022
imp 46023 89
imp 46024 89
spec 45060 127 45061
mp 46025 46026 5378
mp 24642 46020 46027
imp 4140 1997
imp 46029 89
imp 46030 89
imp 262 46031
imp 46032 89
imp 46033 89
all 46034
imp 46035 89
imp 46036 89
all 46037
imp 46038 89
* 127 1418
s 46040
+ 46041 1
= 46042 45889
imp 46043 89
all 46044
imp 46045 89
+ 45894 46040
= 17 46047
imp 46048 89
all 46049
imp 46050 89
imp 46051 89
imp 46046 46052
imp 46053 89
imp 46054 89
imp 45883 46055
imp 46056 89
imp 46057 89
imp 262 46058
imp 46059 89
imp 46060 89
all 46061
imp 46062 89
imp 46063 89
all 46064
imp 46065 89
imp 2833 46066
imp 863 29768
all 46068
all 46069
* 127 1527
s 46071
+ 46072 1
= 46073 872
imp 46074 89
all 46075
imp 46076 89
+ 877 46071
= 17 46078
imp 46079 89
all 46080
imp 46081 89
imp 46082 89
imp 46077 46083
imp 46084 89
imp 46085 89
imp 46070 46086
imp 46087 89
imp 46088 89
imp 262 46089
imp 46090 89
imp 46091 89
all 46092
imp 46093 89
imp 46094 89
all 46095
imp 46096 89
imp 33817 46097
all 46098
spec 1015 598 5378
spec 46099 127 46100
spec 46067 5 46101
mp 46039 46102 5378
mp 45876 46028 46103
mp 3403 46104 5378
mp 45826 45847 46105
imp 36510 2685
spec 46107 1 5378
mp 3403 46108 5378
mp 454 46106 46109
mp 45787 45822 46110
intro 46111
imp 2833 2251
spec 46113 5 5378
mp 46039 46114 5378
mp 45598 46112 46115
mp 89 5378 46116
intro 46117
gen 46118
mp 45764 45783 46119
intro 46120
dne 46121
mp 89 5378 46122
intro 46123
gen 46124
mp 45743 45762 46125
intro 46126
dne 46127
intro 46128
dne 46129
intro 46130
mp 2102 5378 46131
imp 4151 89
all 46133
spec 45781 17 45782
imp 1845 1091
imp 44294 46136
all 46137
spec 1849 5 5378
spec 46138 1 46139
spec 1847 142 46140
imp 3392 1586
imp 46142 89
imp 46143 89
imp 262 46144
imp 46145 89
imp 46146 89
all 46147
imp 46148 89
imp 46149 89
all 46150
imp 46151 89
= 2797 450
imp 46153 89
all 46154
imp 46155 89
imp 36499 1551
imp 46157 89
imp 46158 89
imp 262 46159
imp 46160 89
imp 46161 89
all 46162
imp 46163 89
imp 46164 89
all 46165
imp 46166 89
imp 2833 1177
imp 46167 46168
imp 46156 46169
= 4337 598
imp 46171 89
all 46172
imp 46173 89
imp 45951 38120
imp 46175 89
imp 46176 89
imp 262 46177
imp 46178 89
imp 46179 89
all 46180
imp 46181 89
imp 46182 89
all 46183
imp 46184 89
imp 36629 1845
imp 46185 46186
imp 46174 46187
all 46188
= 24774 127
imp 46190 89
all 46191
imp 46192 89
imp 1668 28164
all 46194
all 46195
imp 46196 1688
imp 46197 89
imp 46198 89
imp 262 46199
imp 46200 89
imp 46201 89
all 46202
imp 46203 89
imp 46204 89
all 46205
imp 46206 89
imp 46207 45994
imp 46193 46208
all 46209
all 46210
spec 46015 450 46016
spec 46211 127 46212
spec 46189 5 46213
spec 46170 1 46214
mp 46024 46215 5378
mp 46152 46216 5378
mp 4151 46217 5378
mp 1845 46141 46218
spec 452 17 5378
spec 46113 1 5378
mp 4151 46221 5378
mp 2137 46220 46222
intro 46223
mp 454 46219 46224
mp 43155 5378 46225
intro 46226
gen 46227
mp 46134 46135 46228
intro 46229
dne 46230
intro 46231
gen 46232
intro 46233
mp 2103 46132 46234
intro 46235
intro 46236
intro 46237
intro 46238
intro 46239
gen 46240
gen 46241
gen 46242
gen 46243
gen 46244
mp 2115 45741 46245
intro 46246
spec 341 1 5378
= 142 208
imp 46249 89
all 46250
spec 213 127 5378
mp 1173 46252 5378
= 163 17
* 163 208
= 46255 235
* 161 208
* 127 208
= 46257 46258
= 161 127
imp 46259 46260
* 1946 208
= 46262 236
= 1946 5
imp 46263 46264
all 46265
spec 244 163 5378
spec 46266 17 46267
spec 46261 1 46268
= 45799 339
* 161 450
= 46271 1
* 2898 17
= 46273 1
= 2063 34757
spec 66 142 5378
spec 46275 17 46276
subst 46274 161 2700 46277 5378
= 1 46273
* 41632 17
= 46280 1
* 142 2695
= 46282 1
* 34476 142
spec 40949 142 40950
= 46271 34757
spec 34983 5 34984
refl 41858
law 46288
subst 46286 163 34476 46287 46289
= 1 46271
* 142 70
= 45799 46292
spec 40936 5 40937
spec 46293 142 46294
subst 46291 41858 41849 46295 46289
subst 46283 41858 46284 46290 46296
subst 46283 46284 40888 46285 46297
* 142 41697
= 46299 1087
spec 46275 5 46276
refl 41872
law 46302
subst 46300 2483 34470 46301 46303
* 41632 1
* 142 2063
= 46305 46306
spec 40936 142 40937
spec 46307 5 46308
subst 46281 41872 41849 46304 46309
subst 46281 41849 40888 46298 46310
= 46273 2136
spec 46275 127 46276
refl 41832
law 46314
subst 46312 2577 33393 46313 46315
subst 46274 41846 40888 46311 46316
subst 46279 41832 40888 46317 46315
subst 46272 46284 40888 46285 46290
subst 46272 40888 41832 46318 46319
subst 46272 41832 2700 46278 46320
subst 46270 142 208 5378 46321
mp 46256 46269 46322
mp 46254 5378 46323
intro 46324
gen 46325
mp 46251 46253 46326
intro 46327
dne 46328
mp 1842 46248 46329
intro 46330
mp 343 5378 46331
intro 46332
gen 46333
mp 2020 5378 46334
intro 46335
dne 46336
intro 46337
intro 46338
gen 46339
gen 46340
gen 46341
mp 2026 46247 46342
intro 46343
spec 45781 1 45782
= 1428 1762
imp 46346 89
all 46347
imp 46348 89
+ 1767 450
= 17 46350
imp 46351 89
all 46352
imp 46353 89
imp 46354 89
imp 46349 46355
imp 46356 89
imp 46357 89
imp 2239 46358
imp 46359 89
imp 46360 89
imp 262 46361
imp 46362 89
imp 46363 89
all 46364
imp 46365 89
imp 46366 89
all 46367
imp 46368 89
= 40749 1762
imp 46370 89
all 46371
imp 46372 89
+ 1767 40747
= 17 46374
imp 46375 89
all 46376
imp 46377 89
imp 46378 89
imp 46373 46379
imp 46380 89
imp 46381 89
imp 2239 46382
imp 46383 89
imp 46384 89
imp 262 46385
imp 46386 89
imp 46387 89
all 46388
imp 46389 89
imp 46390 89
all 46391
imp 46392 89
s 4326
+ 46394 1
= 46395 1572
imp 46396 89
all 46397
imp 46398 89
+ 1577 4326
= 17 46400
imp 46401 89
all 46402
imp 46403 89
imp 46404 89
imp 46399 46405
imp 46406 89
imp 46407 89
imp 4000 46408
imp 46409 89
imp 46410 89
imp 262 46411
imp 46412 89
imp 46413 89
all 46414
imp 46415 89
imp 46416 89
all 46417
imp 46418 89
imp 4011 44249
imp 46419 46420
imp 34537 36960
imp 46422 89
imp 46423 89
imp 262 46424
imp 46425 89
imp 46426 89
all 46427
imp 46428 89
imp 46429 89
all 46430
imp 46431 89
imp 34548 119
imp 46432 46433
all 46434
imp 30261 1387
imp 46436 89
imp 46437 89
imp 262 46438
imp 46439 89
imp 46440 89
all 46441
imp 46442 89
imp 46443 89
all 46444
imp 46445 89
imp 30272 119
imp 46446 46447
all 46448
all 46449
spec 1922 598 5378
spec 46450 142 46451
spec 46435 339 46452
spec 46421 17 46453
imp 597 2819
all 46455
all 46456
s 42772
= 46395 46458
imp 46459 89
all 46460
imp 46461 89
* 1 46458
+ 46463 4326
= 17 46464
imp 46465 89
all 46466
imp 46467 89
imp 46468 89
imp 46462 46469
imp 46470 89
imp 46471 89
imp 46457 46472
imp 46473 89
imp 46474 89
imp 262 46475
imp 46476 89
imp 46477 89
all 46478
imp 46479 89
imp 46480 89
all 46481
imp 46482 89
= 184 3335
imp 46484 89
all 46485
imp 46486 89
imp 46487 2819
all 46488
all 46489
s 43491
+ 46491 1
* 5173 5
s 46493
= 46492 46494
imp 46495 89
all 46496
imp 46497 89
* 1 46494
+ 46499 43491
= 17 46500
imp 46501 89
all 46502
imp 46503 89
imp 46504 89
imp 46498 46505
imp 46506 89
imp 46507 89
imp 46490 46508
imp 46509 89
imp 46510 89
imp 262 46511
imp 46512 89
imp 46513 89
all 46514
imp 46515 89
imp 46516 89
all 46517
imp 46518 89
imp 3033 46519
imp 34402 29768
all 46521
all 46522
s 26561
+ 46524 1
= 46525 34409
imp 46526 89
all 46527
imp 46528 89
+ 34414 26561
= 17 46530
imp 46531 89
all 46532
imp 46533 89
imp 46534 89
imp 46529 46535
imp 46536 89
imp 46537 89
imp 46523 46538
imp 46539 89
imp 46540 89
imp 262 46541
imp 46542 89
imp 46543 89
all 46544
imp 46545 89
imp 46546 89
all 46547
imp 46548 89
imp 33817 46549
all 46550
= 5058 1572
imp 46552 89
all 46553
imp 46554 89
+ 1577 598
= 17 46556
imp 46557 89
all 46558
imp 46559 89
imp 46560 89
imp 46555 46561
imp 46562 89
imp 46563 89
imp 3392 46564
imp 46565 89
imp 46566 89
imp 262 46567
imp 46568 89
imp 46569 89
all 46570
imp 46571 89
imp 46572 89
all 46573
imp 46574 89
imp 40790 28164
all 46576
all 46577
imp 46578 40810
imp 46579 89
imp 46580 89
imp 262 46581
imp 46582 89
imp 46583 89
all 46584
imp 46585 89
imp 46586 89
all 46587
imp 46588 89
imp 33897 46589
all 46590
all 46591
imp 36510 46592
spec 34457 450 34458
spec 46593 127 46594
mp 46575 46595 5378
spec 46551 5 46596
spec 46520 1 46597
mp 45757 46598 5378
subst 46483 561 142 5378 46599
mp 46393 46454 46600
mp 46369 46601 5378
= 339 339
= 1087 2483
imp 46604 89
spec 46605 1 5378
mp 46603 46606 41759
intro 46607
subst 2067 339 17 46602 46608
mp 2509 5378 46609
intro 46610
gen 46611
mp 45759 46345 46612
intro 46613
dne 46614
mp 343 5378 46615
intro 46616
gen 46617
mp 146 5378 46618
intro 46619
dne 46620
intro 46621
intro 46622
intro 46623
gen 46624
gen 46625
gen 46626
gen 46627
gen 46628
mp 2016 46344 46629
intro 46630
+ 776 859
= 184 46632
imp 46633 89
all 46634
imp 46635 89
imp 46636 1044
all 46637
all 46638
+ 598 647
s 46640
* 46641 5
s 46642
= 1948 46643
imp 46644 89
all 46645
imp 46646 89
* 1 46643
+ 46648 1946
= 17 46649
imp 46650 89
all 46651
imp 46652 89
imp 46653 89
imp 46647 46654
imp 46655 89
imp 46656 89
imp 46639 46657
imp 46658 89
imp 46659 89
imp 262 46660
imp 46661 89
imp 46662 89
all 46663
imp 46664 89
imp 46665 89
all 46666
imp 46667 89
imp 34756 46668
all 46669
imp 1979 46670
all 46671
imp 36436 1312
imp 46673 89
imp 46674 89
imp 262 46675
imp 46676 89
imp 46677 89
all 46678
imp 46679 89
imp 46680 89
all 46681
imp 46682 89
= 184 32803
imp 46684 89
all 46685
imp 46686 89
imp 46687 1147
all 46688
all 46689
* 30703 5
s 46691
= 34333 46692
imp 46693 89
all 46694
imp 46695 89
* 1 46692
+ 46697 2577
= 17 46698
imp 46699 89
all 46700
imp 46701 89
imp 46702 89
imp 46696 46703
imp 46704 89
imp 46705 89
imp 46690 46706
imp 46707 89
imp 46708 89
imp 262 46709
imp 46710 89
imp 46711 89
all 46712
imp 46713 89
imp 46714 89
all 46715
imp 46716 89
imp 46683 46717
all 46718
ind 1979
+ 776 0
= 184 46721
imp 46722 89
all 46723
imp 46724 89
imp 46725 1044
all 46726
all 46727
* 30705 5
s 46729
= 751 46730
imp 46731 89
all 46732
imp 46733 89
* 1 46730
+ 46735 127
= 17 46736
imp 46737 89
all 46738
imp 46739 89
imp 46740 89
imp 46734 46741
imp 46742 89
imp 46743 89
imp 46728 46744
imp 46745 89
imp 46746 89
imp 262 46747
imp 46748 89
imp 46749 89
all 46750
imp 46751 89
imp 46752 89
all 46753
imp 46754 89
= 1 69
imp 36278 1116
spec 1882 127 5378
spec 46757 1 46758
mp 46683 46759 5378
subst 4088 1 51 46760 16211
spec 53 5 5378
subst 41965 51 1 46761 46762
refl 59
law 46764
subst 46756 59 5 46763 46765
imp 597 1044
all 46767
all 46768
= 1428 46458
imp 46770 89
all 46771
imp 46772 89
+ 46463 450
= 17 46774
imp 46775 89
all 46776
imp 46777 89
imp 46778 89
imp 46773 46779
imp 46780 89
imp 46781 89
imp 46769 46782
imp 46783 89
imp 46784 89
imp 262 46785
imp 46786 89
imp 46787 89
all 46788
imp 46789 89
imp 46790 89
all 46791
imp 46792 89
= 1 32831
refl 32829
law 46795
subst 46794 32829 17 32835 46796
subst 46793 17 32829 46797 5378
subst 46755 5 59 46766 46798
intro 46799
gen 46800
mp 46719 46720 46801
imp 34703 2046
all 46803
all 46804
imp 46805 34723
imp 46806 89
imp 46807 89
imp 262 46808
imp 46809 89
imp 46810 89
all 46811
imp 46812 89
imp 46813 89
all 46814
imp 46815 89
= 5 33754
imp 46817 89
imp 4151 46818
imp 46819 89
imp 46820 89
all 46821
imp 46822 89
imp 46816 46823
imp 863 2236
all 46825
all 46826
imp 46827 1338
imp 46828 89
imp 46829 89
imp 262 46830
imp 46831 89
imp 46832 89
all 46833
imp 46834 89
imp 46835 89
all 46836
imp 46837 89
= 5 26794
imp 46839 89
imp 3033 46840
imp 46841 89
imp 46842 89
all 46843
imp 46844 89
imp 46838 46845
all 46846
spec 1905 142 5378
spec 46847 5 46848
spec 46824 1 46849
mp 34756 46850 5378
+ 809 1404
= 184 46852
imp 46853 89
all 46854
imp 46855 89
imp 46856 2046
all 46857
all 46858
s 4261
+ 46860 1
+ 605 649
s 46862
* 46863 5
s 46864
= 46861 46865
imp 46866 89
all 46867
imp 46868 89
* 1 46865
+ 46870 4261
= 17 46871
imp 46872 89
all 46873
imp 46874 89
imp 46875 89
imp 46869 46876
imp 46877 89
imp 46878 89
imp 46859 46879
imp 46880 89
imp 46881 89
imp 262 46882
imp 46883 89
imp 46884 89
all 46885
imp 46886 89
imp 46887 89
all 46888
imp 46889 89
+ 1418 1570
= 184 46891
imp 46892 89
all 46893
imp 46894 89
imp 46895 2236
all 46896
all 46897
s 46632
* 46899 5
s 46900
= 751 46901
imp 46902 89
all 46903
imp 46904 89
* 1 46901
+ 46906 127
= 17 46907
imp 46908 89
all 46909
imp 46910 89
imp 46911 89
imp 46905 46912
imp 46913 89
imp 46914 89
imp 46898 46915
imp 46916 89
imp 46917 89
imp 262 46918
imp 46919 89
imp 46920 89
all 46921
imp 46922 89
imp 46923 89
all 46924
imp 46925 89
* 339 450
* 2483 598
= 46928 1
* 127 34757
* 142 1851
= 46931 1087
subst 1118 5 34757 5378 17429
refl 46930
law 46934
subst 46932 34757 5 46933 46935
* 1 986
= 1 46931
= 46931 1
* 1895 450
spec 40919 450 40920
= 46928 33754
refl 46927
law 46943
subst 46942 339 1895 40925 46944
= 1 46928
spec 40932 450 40938
subst 46946 46927 46930 46947 46944
subst 46939 46927 46940 46945 46948
subst 46939 46940 46937 46941 46949
subst 46938 46930 46937 46950 46935
subst 46929 46940 46937 46941 46945
subst 46929 46937 46930 46951 46952
subst 46929 46930 163 46936 46953
imp 597 2236
all 46955
all 46956
* 4326 809
s 46958
+ 46959 1
= 46960 46458
imp 46961 89
all 46962
imp 46963 89
+ 46463 46958
= 17 46965
imp 46966 89
all 46967
imp 46968 89
imp 46969 89
imp 46964 46970
imp 46971 89
imp 46972 89
imp 46957 46973
imp 46974 89
imp 46975 89
imp 262 46976
imp 46977 89
imp 46978 89
all 46979
imp 46980 89
imp 46981 89
all 46982
imp 46983 89
+ 142 183
= 27641 1
+ 51 28267
+ 450 384
= 1 46988
= 46988 1
+ 142 32668
+ 450 32128
= 46992 1
+ 51 148
+ 51 1525
= 46995 317
refl 46994
law 46997
subst 46996 148 28267 36491 46998
spec 32140 17 32141
subst 46993 46994 46987 46999 47000
= 46988 1620
refl 46985
law 47003
subst 47002 183 32668 32845 47004
subst 46990 46991 46987 47001 47005
subst 46989 46985 46987 47006 47004
+ 28267 51
+ 127 450
+ 47009 51
= 47010 1
+ 17 32102
spec 32861 142 32867
+ 17 32093
+ 127 30698
= 47015 128
refl 47014
law 47017
subst 47016 32093 32102 32112 47018
+ 47009 1
+ 127 1620
= 47020 47021
spec 32914 142 32915
spec 47022 51 47023
subst 47011 47014 47012 47019 47024
subst 47011 47012 46987 47013 47025
s 28267
= 1 47010
+ 28267 0
s 47029
+ 47009 0
s 47031
= 47032 208
add0 28267
law 47034
refl 47030
law 47036
subst 47033 47029 28267 47035 47037
addS 28267 0
law 47039
subst 47011 47030 47027 47038 47040
refl 47008
law 47042
subst 47028 47008 47027 47041 47043
= 27641 208
refl 4246
law 47046
subst 47045 148 28267 36491 47047
subst 46986 47027 47008 47044 47048
subst 46986 47008 46987 47026 47049
subst 46986 46987 46985 47007 47050
imp 3750 2046
all 47052
all 47053
= 40749 3757
imp 47055 89
all 47056
imp 47057 89
+ 3762 40747
= 17 47059
imp 47060 89
all 47061
imp 47062 89
imp 47063 89
imp 47058 47064
imp 47065 89
imp 47066 89
imp 47054 47067
imp 47068 89
imp 47069 89
imp 262 47070
imp 47071 89
imp 47072 89
all 47073
imp 47074 89
imp 47075 89
all 47076
imp 47077 89
imp 34161 2236
all 47079
all 47080
imp 47081 34181
imp 47082 89
imp 47083 89
imp 262 47084
imp 47085 89
imp 47086 89
all 47087
imp 47088 89
imp 47089 89
all 47090
imp 47091 89
s 34157
= 184 47093
imp 47094 89
all 47095
imp 47096 89
imp 47097 2236
all 47098
all 47099
s 43967
+ 47101 1
s 34165
* 47103 5
s 47104
= 47102 47105
imp 47106 89
all 47107
imp 47108 89
* 1 47105
+ 47110 43967
= 17 47111
imp 47112 89
all 47113
imp 47114 89
imp 47115 89
imp 47109 47116
imp 47117 89
imp 47118 89
imp 47100 47119
imp 47120 89
imp 47121 89
imp 262 47122
imp 47123 89
imp 47124 89
all 47125
imp 47126 89
imp 47127 89
all 47128
imp 47129 89
imp 47092 47130
imp 863 2819
all 47132
all 47133
= 46042 872
imp 47135 89
all 47136
imp 47137 89
+ 877 46040
= 17 47139
imp 47140 89
all 47141
imp 47142 89
imp 47143 89
imp 47138 47144
imp 47145 89
imp 47146 89
imp 47134 47147
imp 47148 89
imp 47149 89
imp 262 47150
imp 47151 89
imp 47152 89
all 47153
imp 47154 89
imp 47155 89
all 47156
imp 47157 89
imp 45778 47158
all 47159
spec 1015 450 5378
spec 47160 148 47161
spec 47131 339 47162
= 46492 34167
imp 47164 89
all 47165
imp 47166 89
+ 34172 43491
= 17 47168
imp 47169 89
all 47170
imp 47171 89
imp 47172 89
imp 47167 47173
imp 47174 89
imp 47175 89
imp 47081 47176
imp 47177 89
imp 47178 89
imp 262 47179
imp 47180 89
imp 47181 89
all 47182
imp 47183 89
imp 47184 89
all 47185
imp 47186 89
imp 4151 47187
spec 47188 1 5378
mp 2060 47189 5378
mp 47078 47163 47190
subst 46984 4246 46985 47051 47191
subst 46926 46927 163 46954 47192
intro 47193
mp 34758 5378 5378
intro 47195
intro 47196
mp 34760 5378 47197
intro 47198
dne 47199
mp 34758 47194 47200
intro 47201
mp 2060 5378 5378
intro 47203
intro 47204
mp 34760 5378 47205
intro 47206
dne 47207
mp 2060 47202 47208
intro 47209
mp 34761 47210 5378
mp 46890 5378 47211
intro 47212
gen 47213
mp 34763 46851 47214
intro 47215
dne 47216
intro 47217
gen 47218
intro 47219
gen 47220
mp 46672 46802 47221
intro 47222
gen 47223
gen 47224
gen 47225
mp 1984 46631 47226
intro 47227
= 648 34709
imp 47229 89
all 47230
imp 47231 89
+ 34714 142
= 17 47233
imp 47234 89
all 47235
imp 47236 89
imp 47237 89
imp 47232 47238
imp 47239 89
imp 47240 89
imp 34706 47241
imp 47242 89
imp 47243 89
imp 262 47244
imp 47245 89
imp 47246 89
all 47247
imp 47248 89
imp 47249 89
all 47250
imp 47251 89
imp 34734 119
imp 47252 47253
all 47254
all 47255
imp 1921 47256
all 47257
imp 34678 25847
imp 47259 89
imp 47260 89
imp 262 47261
imp 47262 89
imp 47263 89
all 47264
imp 47265 89
imp 47266 89
all 47267
imp 47268 89
imp 34689 119
imp 47269 47270
all 47271
all 47272
ind 1921
imp 46683 1116
spec 1882 17 5378
spec 47275 1 47276
mp 34689 47277 5378
subst 4088 1 51 47278 16211
spec 47275 5 47276
mp 47269 47280 5378
subst 2592 51 1 47279 47281
intro 47282
intro 47283
gen 47284
gen 47285
mp 47273 47274 47286
= 17 3743
imp 47288 89
imp 1260 47289
imp 47290 89
imp 47291 89
all 47292
imp 29539 1044
all 47294
all 47295
imp 47296 29559
imp 47297 89
imp 47298 89
imp 262 47299
imp 47300 89
imp 47301 89
all 47302
imp 47303 89
imp 47304 89
all 47305
imp 47306 89
imp 2095 34759
imp 47308 89
imp 47309 89
all 47310
imp 47311 89
imp 47307 47312
imp 863 2046
all 47314
all 47315
imp 47316 1338
imp 47317 89
imp 47318 89
imp 262 47319
imp 47320 89
imp 47321 89
all 47322
imp 47323 89
imp 47324 89
all 47325
imp 47326 89
imp 2295 46818
imp 47328 89
imp 47329 89
all 47330
imp 47331 89
imp 47327 47332
all 47333
spec 1905 127 5378
spec 47334 17 47335
spec 47313 5 47336
mp 47252 47337 5378
= 17 34757
imp 47339 89
imp 2095 47340
imp 47341 89
imp 47342 89
all 47343
= 648 29545
imp 47345 89
all 47346
imp 47347 89
+ 29550 142
= 17 47349
imp 47350 89
all 47351
imp 47352 89
imp 47353 89
imp 47348 47354
imp 47355 89
imp 47356 89
imp 47296 47357
imp 47358 89
imp 47359 89
imp 262 47360
imp 47361 89
imp 47362 89
all 47363
imp 47364 89
imp 47365 89
all 47366
imp 47367 89
imp 45880 2046
all 47369
all 47370
= 751 45889
imp 47372 89
all 47373
imp 47374 89
+ 45894 127
= 17 47376
imp 47377 89
all 47378
imp 47379 89
imp 47380 89
imp 47375 47381
imp 47382 89
imp 47383 89
imp 47371 47384
imp 47385 89
imp 47386 89
imp 262 47387
imp 47388 89
imp 47389 89
all 47390
imp 47391 89
imp 47392 89
all 47393
imp 47394 89
imp 3403 46818
imp 47396 89
imp 47397 89
all 47398
imp 47399 89
imp 47395 47400
spec 46847 127 46848
spec 47401 5 47402
mp 47368 47403 5378
= 32660 1
mp 47339 5378 5378
intro 47406
intro 47407
mp 47341 5378 47408
intro 47409
dne 47410
subst 1238 17 34757 47411 15782
= 32660 33754
imp 2071 1776
imp 47414 89
imp 47415 89
imp 262 47416
imp 47417 89
imp 47418 89
all 47419
imp 47420 89
imp 47421 89
all 47422
imp 47423 89
imp 3392 1742
imp 47425 89
imp 47426 89
imp 262 47427
imp 47428 89
imp 47429 89
all 47430
imp 47431 89
imp 47432 89
all 47433
imp 47434 89
imp 3403 2592
imp 47435 47436
imp 36499 36960
imp 47438 89
imp 47439 89
imp 262 47440
imp 47441 89
imp 47442 89
all 47443
imp 47444 89
imp 47445 89
all 47446
imp 47447 89
imp 36510 119
imp 47448 47449
all 47450
spec 47451 5 5378
spec 47437 1 47452
= 127 905
imp 47454 89
imp 47424 47455
mp 47424 5378 5378
intro 47457
intro 47458
mp 47456 5378 47459
intro 47460
dne 47461
mp 47424 47453 47462
mp 2095 5378 5378
intro 47464
intro 47465
mp 47341 5378 47466
intro 47467
dne 47468
mp 2095 47463 47469
subst 47413 5 1 47470 34293
subst 47405 34757 17 47412 47471
mp 47454 5378 5378
intro 47473
intro 47474
mp 47456 5378 47475
intro 47476
dne 47477
subst 19782 905 17 47472 47478
mp 27871 5378 47479
intro 47480
gen 47481
mp 47344 47404 47482
intro 47483
dne 47484
mp 37 5378 47485
intro 47486
gen 47487
mp 47293 47338 47488
intro 47489
dne 47490
intro 47491
intro 47492
gen 47493
gen 47494
intro 47495
gen 47496
mp 47258 47287 47497
gen 47498
mp 1923 47228 47499
intro 47500
imp 47293 89
= 127 34757
imp 47503 89
imp 2095 47504
imp 47505 89
imp 47506 89
all 47507
imp 47508 89
* 649 17
s 47510
= 7 47511
imp 47512 89
all 47513
imp 47514 89
* 1 47511
+ 47516 5
= 127 47517
imp 47518 89
all 47519
imp 47520 89
imp 47521 89
imp 47515 47522
imp 47523 89
imp 47524 89
all 47525
= 450 274
imp 47527 89
all 47528
imp 47529 89
imp 47530 89
imp 272 47531
imp 47532 89
imp 47533 89
all 47534
imp 47535 89
all 47536
spec 421 5 5378
spec 47537 1 47538
spec 419 127 47539
= 142 33754
imp 47541 89
imp 3403 47542
imp 47543 89
imp 47544 89
all 47545
imp 47546 89
spec 47545 1 5378
= 142 255
imp 47549 89
all 47550
imp 47551 89
imp 47552 89
imp 253 47553
imp 47554 89
= 598 274
imp 47556 89
all 47557
imp 47558 89
imp 47559 89
imp 272 47560
imp 47561 89
= 598 1036
imp 47563 89
all 47564
imp 47565 89
imp 47566 89
imp 1035 47567
imp 47568 89
imp 47562 47569
imp 1207 47570
all 47571
all 47572
= 184 1212
imp 47574 89
all 47575
imp 47576 89
+ 1217 17
= 142 47578
imp 47579 89
all 47580
imp 47581 89
imp 47582 89
imp 47577 47583
imp 47584 89
imp 47585 89
imp 47573 47586
imp 47587 89
imp 47588 89
imp 47555 47589
imp 47590 89
imp 47591 89
all 47592
imp 47593 89
spec 2093 17 5378
s 36448
= 247 47596
imp 47597 89
all 47598
imp 47599 89
* 1 47596
+ 47601 51
= 127 47602
imp 47603 89
all 47604
imp 47605 89
imp 47606 89
imp 47600 47607
imp 47608 89
* 285 142
s 47610
= 1134 47611
imp 47612 89
all 47613
imp 47614 89
* 1 47611
+ 47616 1132
= 450 47617
imp 47618 89
all 47619
imp 47620 89
imp 47621 89
imp 47615 47622
imp 47623 89
imp 833 47624
imp 1028 47625
all 47626
all 47627
imp 47628 47525
imp 47629 89
imp 47630 89
imp 47609 47631
imp 47632 89
spec 47592 5 5378
mp 47609 5378 5378
= 751 1570
imp 47636 89
all 47637
imp 47638 89
= 7 470
imp 47640 89
all 47641
imp 47642 89
* 1 470
+ 47644 5
= 598 47645
imp 47646 89
all 47647
imp 47648 89
imp 47649 89
imp 47643 47650
imp 47651 89
s 384
* 47653 450
s 47654
= 1031 47655
imp 47656 89
all 47657
imp 47658 89
* 1 47655
+ 47660 1029
= 598 47661
imp 47662 89
all 47663
imp 47664 89
imp 47665 89
imp 47659 47666
imp 47667 89
imp 47652 47668
imp 47639 47669
* 285 598
s 47671
= 2033 47672
imp 47673 89
all 47674
imp 47675 89
* 1 47672
+ 47677 2031
= 605 47678
imp 47679 89
all 47680
imp 47681 89
imp 47682 89
imp 47676 47683
imp 47684 89
imp 614 47685
imp 45880 47686
all 47687
spec 47688 5 5378
spec 47670 1 47689
= 2797 1404
imp 47691 89
all 47692
imp 47693 89
imp 34225 36072
imp 4319 47695
= 648 17
imp 47697 89
all 47698
imp 47699 89
imp 123 31918
imp 47700 47701
all 47702
spec 140 6 5378
spec 47703 598 47704
spec 47696 859 47705
mp 1028 47706 5378
spec 117 598 5378
mp 47694 47707 47708
mp 34703 47690 47709
mp 833 47710 5378
intro 47711
intro 47712
gen 47713
gen 47714
mp 47628 5378 47715
mp 47524 47716 5378
intro 47717
mp 47630 47635 47718
intro 47719
mp 47633 47634 47720
intro 47721
mp 47594 47595 47722
intro 47723
mp 2095 5378 47724
* 34707 17
s 47726
= 1853 47727
imp 47728 89
all 47729
imp 47730 89
* 1 47727
+ 47732 1851
= 127 47733
imp 47734 89
all 47735
imp 47736 89
imp 47737 89
imp 47731 47738
imp 47739 89
= 648 47727
imp 47741 89
all 47742
imp 47743 89
+ 47732 142
= 127 47745
imp 47746 89
all 47747
imp 47748 89
imp 47749 89
imp 47744 47750
imp 47751 89
* 29543 127
s 47753
= 1428 47754
imp 47755 89
all 47756
imp 47757 89
* 1 47754
+ 47759 450
= 142 47760
imp 47761 89
all 47762
imp 47763 89
imp 47764 89
imp 47758 47765
imp 47766 89
= 7 47754
imp 47768 89
all 47769
imp 47770 89
+ 47759 5
= 142 47772
imp 47773 89
all 47774
imp 47775 89
imp 47776 89
imp 47771 47777
imp 47778 89
imp 47779 19782
imp 47767 47780
* 45887 142
s 47782
= 184 47783
imp 47784 89
all 47785
imp 47786 89
* 1 47783
+ 47788 17
= 450 47789
imp 47790 89
all 47791
imp 47792 89
imp 47793 89
imp 47787 47794
imp 47795 89
= 7 47783
imp 47797 89
all 47798
imp 47799 89
+ 47788 5
= 450 47801
imp 47802 89
all 47803
imp 47804 89
imp 47805 89
imp 47800 47806
imp 47807 89
imp 47808 119
imp 47796 47809
all 47810
= 184 470
imp 47812 89
all 47813
imp 47814 89
+ 47644 17
= 598 47816
imp 47817 89
all 47818
imp 47819 89
imp 47820 89
imp 47815 47821
imp 47822 89
imp 47652 119
imp 47823 47824
all 47825
all 47826
= 605 548
imp 47828 89
all 47829
imp 47830 89
imp 47831 89
imp 546 47832
imp 47833 89
= 605 703
imp 47835 89
all 47836
imp 47837 89
imp 47838 89
imp 702 47839
imp 47840 89
imp 47841 119
imp 47834 47842
all 47843
all 47844
all 47845
spec 716 17 5378
spec 47846 5 47847
spec 47827 647 47848
spec 47811 127 47849
spec 47781 34757 47850
mp 47752 47851 5378
* 859 127
s 47853
= 7 47854
imp 47855 89
all 47856
imp 47857 89
* 1 47854
+ 47859 5
= 142 47860
imp 47861 89
all 47862
imp 47863 89
imp 47864 89
imp 47858 47865
imp 47866 89
= 955 47754
imp 47868 89
all 47869
imp 47870 89
+ 47759 953
= 142 47872
imp 47873 89
all 47874
imp 47875 89
imp 47876 89
imp 47871 47877
imp 47878 89
imp 47867 47879
imp 35270 47880
imp 34703 47625
all 47882
spec 47883 142 5378
spec 47881 1 47884
mp 35266 47885 35291
mp 47524 47886 5378
mp 47740 47852 47887
mp 47503 47725 47888
intro 47889
mp 47506 47548 47890
intro 47891
mp 47547 5378 47892
intro 47893
gen 47894
mp 47526 47540 47895
intro 47896
dne 47897
intro 47898
mp 1337 5378 5378
intro 47900
intro 47901
mp 1884 5378 47902
intro 47903
dne 47904
mp 1337 47899 47905
intro 47906
mp 985 5378 5378
intro 47908
intro 47909
mp 1884 5378 47910
intro 47911
dne 47912
mp 985 47907 47913
intro 47914
mp 1885 5378 5378
intro 47916
intro 47917
mp 1887 5378 47918
intro 47919
dne 47920
mp 1885 47915 47921
intro 47922
mp 262 5378 5378
intro 47924
intro 47925
mp 1887 5378 47926
intro 47927
dne 47928
mp 262 47923 47929
intro 47930
mp 1888 47931 5378
mp 47509 5378 47932
intro 47933
gen 47934
mp 1890 5378 47935
intro 47936
dne 47937
mp 47502 5378 47938
intro 47939
gen 47940
mp 1893 5378 47941
intro 47942
dne 47943
intro 47944
gen 47945
gen 47946
gen 47947
mp 1906 47501 47948
intro 47949
= 5 51
= 17 51
= 648 47596
imp 47953 89
all 47954
imp 47955 89
+ 47601 142
= 127 47957
imp 47958 89
all 47959
imp 47960 89
imp 47961 89
imp 47956 47962
imp 47963 89
= 7 47596
imp 47965 89
all 47966
imp 47967 89
+ 47601 5
= 127 47969
imp 47970 89
all 47971
imp 47972 89
imp 47973 89
imp 47968 47974
imp 47975 89
imp 47976 19149
imp 47964 47977
= 184 4830
imp 47979 89
all 47980
imp 47981 89
+ 4835 17
= 142 47983
imp 47984 89
all 47985
imp 47986 89
imp 47987 89
imp 47982 47988
imp 47989 89
= 7 4830
imp 47991 89
all 47992
imp 47993 89
+ 4835 5
= 142 47995
imp 47996 89
all 47997
imp 47998 89
imp 47999 89
imp 47994 48000
imp 48001 89
imp 48002 119
imp 47990 48003
all 48004
= 598 548
imp 48006 89
all 48007
imp 48008 89
imp 48009 89
imp 546 48010
imp 48011 89
= 598 703
imp 48013 89
all 48014
imp 48015 89
imp 48016 89
imp 702 48017
imp 48018 89
imp 48019 119
imp 48012 48020
all 48021
all 48022
all 48023
spec 716 5 5378
spec 48024 1 48025
spec 714 0 48026
spec 48005 17 48027
spec 47978 51 48028
mp 1311 48029 5378
mp 262 48030 5378
intro 48031
mp 1311 5378 5378
intro 48033
intro 48034
mp 1870 5378 48035
intro 48036
dne 48037
mp 1311 48032 48038
intro 48039
mp 1869 5378 5378
intro 48041
intro 48042
mp 1870 5378 48043
intro 48044
dne 48045
mp 1869 48040 48046
intro 48047
mp 1871 5378 5378
intro 48049
intro 48050
mp 1873 5378 48051
intro 48052
dne 48053
mp 1871 48048 48054
intro 48055
mp 1873 5378 47926
intro 48057
dne 48058
mp 262 48056 48059
intro 48060
mp 1874 48061 5378
mp 47952 5378 48062
intro 48063
gen 48064
mp 1876 5378 48065
intro 48066
dne 48067
mp 47951 5378 48068
intro 48069
gen 48070
mp 1879 5378 48071
intro 48072
dne 48073
intro 48074
gen 48075
gen 48076
mp 1883 47950 48077
intro 48078
= 40931 17
spec 44317 59 5378
* 450 69
= 48082 1
* 41697 5
= 48084 1
= 48084 64
refl 40930
law 48087
subst 48086 2483 127 5378 48088
subst 48085 339 17 5378 48089
= 1 48084
* 450 70
= 41698 48092
* 4258 1
* 598 59
= 48094 48095
all 48096
spec 86 142 5378
spec 48097 5 48098
spec 48093 1 48099
subst 48091 40930 40931 48100 48088
subst 48083 40930 17 48090 48101
mp 48080 48081 48102
intro 48103
mp 44319 5378 48104
intro 48105
gen 48106
mp 342 5378 48107
intro 48108
dne 48109
mp 44294 5378 48110
intro 48111
gen 48112
mp 342 5378 48113
intro 48114
dne 48115
intro 48116
intro 48117
gen 48118
gen 48119
gen 48120
mp 1850 48079 48121
intro 48122
imp 1894 89
all 48124
imp 48125 89
imp 1839 48126
all 48127
imp 1880 89
all 48129
imp 48130 89
ind 1839
spec 48129 51 5378
mp 934 48133 33424
intro 48134
mp 48131 48132 48135
imp 34734 89
all 48137
imp 48138 89
spec 48137 2136 5378
s 5098
+ 48141 1
= 48142 34709
imp 48143 89
all 48144
imp 48145 89
+ 34714 5098
= 17 48147
imp 48148 89
all 48149
imp 48150 89
imp 48151 89
imp 48146 48152
imp 48153 89
imp 48154 89
imp 34706 48155
imp 48156 89
imp 48157 89
imp 262 48158
imp 48159 89
imp 48160 89
all 48161
imp 48162 89
imp 48163 89
all 48164
imp 48165 89
imp 1161 48166
s 5091
+ 48168 1
= 48169 872
imp 48170 89
all 48171
imp 48172 89
+ 877 5091
= 17 48174
imp 48175 89
all 48176
imp 48177 89
imp 48178 89
imp 48173 48179
imp 48180 89
imp 48181 89
imp 34745 48182
imp 48183 89
imp 48184 89
imp 262 48185
imp 48186 89
imp 48187 89
all 48188
imp 48189 89
imp 48190 89
all 48191
imp 48192 89
imp 1937 48193
all 48194
spec 1015 17 5378
spec 48195 5 48196
spec 48167 1 48197
mp 982 48198 5378
mp 1012 48140 48199
intro 48200
mp 48139 5378 48201
intro 48202
gen 48203
mp 1838 5378 48204
intro 48205
dne 48206
intro 48207
gen 48208
mp 48128 48136 48209
gen 48210
mp 1841 48123 48211
intro 48212
* 2577 17
= 48214 1
* 69 127
* 434 142
= 48217 1
* 34466 127
= 26900 4283
+ 2909 1
= 48221 598
imp 48222 89
all 48223
imp 48224 89
imp 48225 1410
= 1412 2908
imp 48227 89
all 48228
imp 48229 89
= 1417 1788
= 184 4826
imp 48232 89
all 48233
imp 48234 89
imp 48235 301
all 48236
all 48237
s 10966
* 48239 5
s 48240
= 1428 48241
imp 48242 89
all 48243
imp 48244 89
* 1 48241
+ 48246 450
= 17 48247
imp 48248 89
all 48249
imp 48250 89
imp 48251 89
imp 48245 48252
imp 48253 89
imp 48254 89
imp 48238 48255
imp 48256 89
imp 48257 89
imp 262 48258
imp 48259 89
imp 48260 89
all 48261
imp 48262 89
imp 48263 89
all 48264
imp 48265 89
imp 48266 1503
imp 48267 89
imp 48268 89
imp 48231 48269
imp 48270 89
imp 48271 89
all 48272
imp 48273 89
imp 48274 89
all 48275
imp 48276 89
imp 48277 89
all 48278
imp 48279 89
imp 48280 89
all 48281
imp 48282 89
imp 48230 48283
imp 48284 89
imp 48226 48285
imp 48286 89
= 16263 1612
imp 40021 301
all 48289
all 48290
= 648 40027
imp 48292 89
all 48293
imp 48294 89
+ 40032 142
= 17 48296
imp 48297 89
all 48298
imp 48299 89
imp 48300 89
imp 48295 48301
imp 48302 89
imp 48303 89
imp 48291 48304
imp 48305 89
imp 48306 89
imp 262 48307
imp 48308 89
imp 48309 89
all 48310
imp 48311 89
imp 48312 89
all 48313
imp 48314 89
* 70 142
= 48316 5
imp 17172 48317
imp 1753 48318
imp 48315 48319
imp 48288 48320
imp 48287 48321
+ 1797 1
= 48323 605
imp 48324 89
all 48325
imp 48326 89
imp 48327 2795
= 2797 1796
imp 48329 89
all 48330
imp 48331 89
= 38590 3320
+ 4420 1420
= 184 48334
imp 48335 89
all 48336
imp 48337 89
imp 48338 301
all 48339
all 48340
s 1628
* 48342 5
s 48343
= 1428 48344
imp 48345 89
all 48346
imp 48347 89
* 1 48344
+ 48349 450
= 17 48350
imp 48351 89
all 48352
imp 48353 89
imp 48354 89
imp 48348 48355
imp 48356 89
imp 48357 89
imp 48341 48358
imp 48359 89
imp 48360 89
imp 262 48361
imp 48362 89
imp 48363 89
all 48364
imp 48365 89
imp 48366 89
all 48367
imp 48368 89
imp 48369 38651
imp 48370 89
imp 48371 89
imp 48333 48372
imp 48373 89
imp 48374 89
all 48375
imp 48376 89
imp 48377 89
all 48378
imp 48379 89
imp 48380 89
all 48381
imp 48382 89
imp 48383 89
all 48384
imp 48385 89
imp 48332 48386
imp 48387 89
imp 48328 48388
imp 48389 89
= 16265 2908
= 184 1636
imp 48392 89
all 48393
imp 48394 89
imp 48395 301
all 48396
all 48397
s 1788
* 48399 5
s 48400
= 1428 48401
imp 48402 89
all 48403
imp 48404 89
* 1 48401
+ 48406 450
= 17 48407
imp 48408 89
all 48409
imp 48410 89
imp 48411 89
imp 48405 48412
imp 48413 89
imp 48414 89
imp 48398 48415
imp 48416 89
imp 48417 89
imp 262 48418
imp 48419 89
imp 48420 89
all 48421
imp 48422 89
imp 48423 89
all 48424
imp 48425 89
* 59 450
= 48427 17
imp 17119 48428
imp 36971 48429
imp 48426 48430
imp 48391 48431
imp 48390 48432
all 48433
+ 40025 1
= 48435 776
imp 48436 89
all 48437
imp 48438 89
imp 48439 5005
= 4337 1626
imp 48441 89
all 48442
imp 48443 89
= 22156 1636
= 184 19878
imp 48446 89
all 48447
imp 48448 89
imp 48449 301
all 48450
all 48451
* 4827 5
s 48453
= 1428 48454
imp 48455 89
all 48456
imp 48457 89
* 1 48454
+ 48459 450
= 17 48460
imp 48461 89
all 48462
imp 48463 89
imp 48464 89
imp 48458 48465
imp 48466 89
imp 48467 89
imp 48452 48468
imp 48469 89
imp 48470 89
imp 262 48471
imp 48472 89
imp 48473 89
all 48474
imp 48475 89
imp 48476 89
all 48477
imp 48478 89
imp 48479 38774
imp 48480 89
imp 48481 89
imp 48445 48482
imp 48483 89
imp 48484 89
all 48485
imp 48486 89
imp 48487 89
all 48488
imp 48489 89
imp 48490 89
all 48491
imp 48492 89
imp 48493 89
all 48494
imp 48495 89
imp 48444 48496
imp 48497 89
imp 48440 48498
imp 48499 89
+ 605 776
= 48501 1796
= 184 10966
imp 48503 89
all 48504
imp 48505 89
imp 48506 301
all 48507
all 48508
s 3320
* 48510 5
s 48511
= 1428 48512
imp 48513 89
all 48514
imp 48515 89
* 1 48512
+ 48517 450
= 17 48518
imp 48519 89
all 48520
imp 48521 89
imp 48522 89
imp 48516 48523
imp 48524 89
imp 48525 89
imp 48509 48526
imp 48527 89
imp 48528 89
imp 262 48529
imp 48530 89
imp 48531 89
all 48532
imp 48533 89
imp 48534 89
all 48535
imp 48536 89
= 38821 17
imp 21779 48538
imp 38131 48539
imp 48537 48540
imp 48502 48541
imp 48500 48542
all 48543
all 48544
+ 48399 1
= 48546 809
imp 48547 89
all 48548
imp 48549 89
imp 48550 4980
= 24774 1788
imp 48552 89
all 48553
imp 48554 89
= 17617 10966
= 184 4700
imp 48557 89
all 48558
imp 48559 89
imp 48560 301
all 48561
all 48562
s 48334
* 48564 5
s 48565
= 1428 48566
imp 48567 89
all 48568
imp 48569 89
* 1 48566
+ 48571 450
= 17 48572
imp 48573 89
all 48574
imp 48575 89
imp 48576 89
imp 48570 48577
imp 48578 89
imp 48579 89
imp 48563 48580
imp 48581 89
imp 48582 89
imp 262 48583
imp 48584 89
imp 48585 89
all 48586
imp 48587 89
imp 48588 89
all 48589
imp 48590 89
imp 48591 38895
imp 48592 89
imp 48593 89
imp 48556 48594
imp 48595 89
imp 48596 89
all 48597
imp 48598 89
imp 48599 89
all 48600
imp 48601 89
imp 48602 89
all 48603
imp 48604 89
imp 48605 89
all 48606
imp 48607 89
imp 48555 48608
imp 48609 89
imp 48551 48610
imp 48611 89
imp 1237 1701
imp 1699 48613
imp 1664 48614
imp 1627 48615
imp 48612 48616
all 48617
all 48618
all 48619
+ 48510 1
= 48621 1418
imp 48622 89
all 48623
imp 48624 89
imp 48625 1410
= 24822 3320
imp 48627 89
all 48628
imp 48629 89
= 38959 1628
+ 4591 4445
= 184 48632
imp 48633 89
all 48634
imp 48635 89
imp 48636 301
all 48637
all 48638
s 19878
* 48640 5
s 48641
= 1428 48642
imp 48643 89
all 48644
imp 48645 89
* 1 48642
+ 48647 450
= 17 48648
imp 48649 89
all 48650
imp 48651 89
imp 48652 89
imp 48646 48653
imp 48654 89
imp 48655 89
imp 48639 48656
imp 48657 89
imp 48658 89
imp 262 48659
imp 48660 89
imp 48661 89
all 48662
imp 48663 89
imp 48664 89
all 48665
imp 48666 89
imp 39008 1500
imp 48668 89
imp 48669 89
imp 48667 48670
imp 48671 89
imp 48672 89
imp 48631 48673
imp 48674 89
imp 48675 89
all 48676
imp 48677 89
imp 48678 89
all 48679
imp 48680 89
imp 48681 89
all 48682
imp 48683 89
imp 48684 89
all 48685
imp 48686 89
imp 48630 48687
imp 48688 89
imp 48626 48689
imp 48690 89
imp 1494 1600
imp 48266 48692
imp 48231 48693
imp 48691 48694
all 48695
all 48696
all 48697
all 48698
+ 1637 1
= 48700 598
imp 48701 89
all 48702
imp 48703 89
imp 48704 1410
= 1412 1636
imp 48706 89
all 48707
imp 48708 89
= 1417 4826
= 1428 4703
imp 48711 89
all 48712
imp 48713 89
+ 4708 450
= 17 48715
imp 48716 89
all 48717
imp 48718 89
imp 48719 89
imp 48714 48720
imp 48721 89
imp 48722 89
imp 4699 48723
imp 48724 89
imp 48725 89
imp 262 48726
imp 48727 89
imp 48728 89
all 48729
imp 48730 89
imp 48731 89
all 48732
imp 48733 89
imp 48734 1503
imp 48735 89
imp 48736 89
imp 48710 48737
imp 48738 89
imp 48739 89
all 48740
imp 48741 89
imp 48742 89
all 48743
imp 48744 89
imp 48745 89
all 48746
imp 48747 89
imp 48748 89
all 48749
imp 48750 89
imp 48709 48751
imp 48752 89
imp 48705 48753
imp 48754 89
= 1525 3320
imp 48369 1601
imp 48756 48757
imp 48755 48758
all 48759
all 48760
all 48761
all 48762
all 48763
spec 1610 4283 5378
spec 48764 142 48765
spec 48699 127 48766
spec 48620 450 48767
spec 48545 1 48768
spec 48434 5 48769
spec 48322 17 48770
mp 1729 48771 5378
= 1 1612
refl 4283
law 48774
subst 48773 4283 26900 26934 48775
mp 48220 48772 48776
mp 1824 48777 5378
mp 1787 48778 5378
mp 1753 48779 5378
* 2705 142
= 1 48781
spec 43636 127 43637
refl 48219
law 48784
subst 48782 48219 40883 48783 48785
= 48217 3743
refl 48216
law 48788
subst 48787 69 34466 41381 48789
subst 48218 48219 40883 48783 48790
subst 48218 40883 48219 48786 48791
subst 48218 48219 1 48780 48792
= 1 48217
subst 48794 48216 40883 48791 48789
* 2705 5
* 33393 17
= 48797 1
* 17 34476
* 127 2700
= 48800 1
spec 43646 127 43647
subst 48794 48216 48799 48802 48789
subst 48801 48216 48219 48790 48803
subst 48801 48219 40883 48783 48804
* 17 163
* 127 161
= 48807 339
refl 48806
law 48809
subst 48808 163 34476 46287 48810
spec 41879 5 41880
subst 48798 48806 48799 48811 48812
subst 48798 48799 40883 48805 48813
= 48214 2136
refl 1825
law 48816
subst 48815 434 2705 34985 48817
subst 48215 48796 40883 48814 48818
subst 48215 40883 48216 48795 48819
subst 48215 48216 1 48793 48820
intro 48821
intro 48822
intro 48823
intro 48824
gen 48825
gen 48826
gen 48827
gen 48828
gen 48829
gen 48830
mp 1836 48213 48831
intro 48832
mp 1521 5378 5378
intro 48834
intro 48835
mp 1523 5378 48836
intro 48837
dne 48838
spec 1414 127 5378
mp 1526 48840 5378
intro 48841
mp 1416 48839 48842
= 38579 127
* 434 598
= 48845 142
* 2577 605
= 48847 450
* 2898 776
= 48849 598
* 2938 809
= 48851 1
= 20831 1432
imp 48853 89
all 48854
imp 48855 89
+ 1437 809
= 17 48857
imp 48858 89
all 48859
imp 48860 89
imp 48861 89
imp 48856 48862
imp 48863 89
imp 48864 89
imp 1427 48865
imp 48866 89
imp 48867 89
imp 262 48868
imp 48869 89
imp 48870 89
all 48871
imp 48872 89
imp 48873 89
all 48874
imp 48875 89
= 21079 4740
imp 48877 89
all 48878
imp 48879 89
+ 4745 1418
= 17 48881
imp 48882 89
all 48883
imp 48884 89
imp 48885 89
imp 48880 48886
imp 48887 89
imp 48888 89
imp 38594 48889
imp 48890 89
imp 48891 89
imp 262 48892
imp 48893 89
imp 48894 89
all 48895
imp 48896 89
imp 48897 89
all 48898
imp 48899 89
imp 38594 4754
imp 48901 89
imp 48902 89
imp 262 48903
imp 48904 89
imp 48905 89
all 48906
imp 48907 89
imp 48908 89
all 48909
imp 48910 89
imp 48911 19212
imp 48900 48912
imp 38717 4652
imp 48914 89
imp 48915 89
imp 262 48916
imp 48917 89
imp 48918 89
all 48919
imp 48920 89
imp 48921 89
all 48922
imp 48923 89
imp 48924 119
imp 38886 48925
all 48926
spec 1402 1418 5378
spec 48927 598 48928
spec 48913 17 48929
mp 48876 48930 5378
mp 1457 48931 5378
refl 598
law 48933
subst 2788 598 17 48932 48934
* 34757 809
= 48936 127
= 5124 1469
imp 48938 89
all 48939
imp 48940 89
+ 1474 776
= 17 48942
imp 48943 89
all 48944
imp 48945 89
imp 48946 89
imp 48941 48947
imp 48948 89
imp 48949 89
imp 1465 48950
imp 48951 89
imp 48952 89
imp 262 48953
imp 48954 89
imp 48955 89
all 48956
imp 48957 89
imp 48958 89
all 48959
imp 48960 89
imp 24364 19437
imp 48876 48962
imp 48911 119
imp 38765 48964
all 48965
spec 1402 809 5378
spec 48966 450 48967
spec 48963 5 48968
mp 48961 48969 5378
mp 1494 48970 5378
refl 450
law 48972
subst 3067 450 5 48971 48973
* 70 809
= 48975 127
= 1405 6649
imp 48977 89
all 48978
imp 48979 89
+ 6654 605
= 17 48981
imp 48982 89
all 48983
imp 48984 89
imp 48985 89
imp 48980 48986
imp 48987 89
imp 48988 89
imp 17108 48989
imp 48990 89
imp 48991 89
imp 262 48992
imp 48993 89
imp 48994 89
all 48995
imp 48996 89
imp 48997 89
all 48998
imp 48999 89
= 5124 1674
imp 49001 89
all 49002
imp 49003 89
+ 1679 776
= 17 49005
imp 49006 89
all 49007
imp 49008 89
imp 49009 89
imp 49004 49010
imp 49011 89
imp 49012 89
imp 1671 49013
imp 49014 89
imp 49015 89
imp 262 49016
imp 49017 89
imp 49018 89
all 49019
imp 49020 89
imp 49021 89
all 49022
imp 49023 89
imp 21779 19662
imp 49024 49025
imp 24339 119
imp 1494 49027
all 49028
spec 1402 605 5378
spec 49029 142 49030
spec 49026 1 49031
mp 49000 49032 5378
imp 597 301
all 49034
all 49035
= 648 46458
imp 49037 89
all 49038
imp 49039 89
+ 46463 142
= 17 49041
imp 49042 89
all 49043
imp 49044 89
imp 49045 89
imp 49040 49046
imp 49047 89
imp 49048 89
imp 49036 49049
imp 49050 89
imp 49051 89
imp 262 49052
imp 49053 89
imp 49054 89
all 49055
imp 49056 89
imp 49057 89
all 49058
imp 49059 89
= 1417 3746
= 26810 24345
= 142 776
imp 49062 49063
spec 42857 605 42858
spec 49064 809 49065
= 34406 1
= 1 34157
refl 3746
law 49069
subst 49068 3746 1418 5378 49070
subst 49067 1418 3746 49071 5378
mp 49061 49066 49072
subst 49060 127 605 49073 5378
mp 17119 49033 49074
subst 3381 142 1 49075 15794
subst 48976 1 142 49076 5378
subst 48937 5 450 48974 49077
subst 48852 17 598 48935 49078
intro 49079
mp 1496 5378 5378
intro 49081
intro 49082
mp 1498 5378 49083
intro 49084
dne 49085
mp 1496 49080 49086
intro 49087
mp 1237 5378 5378
intro 49089
intro 49090
mp 1498 5378 49091
intro 49092
dne 49093
mp 1237 49088 49094
intro 49095
mp 1499 5378 5378
intro 49097
intro 49098
mp 1501 5378 49099
intro 49100
dne 49101
mp 1499 49096 49102
intro 49103
mp 1494 5378 5378
intro 49105
intro 49106
mp 1501 5378 49107
intro 49108
dne 49109
mp 1494 49104 49110
intro 49111
mp 1502 5378 5378
intro 49113
intro 49114
mp 1504 5378 49115
intro 49116
dne 49117
mp 1502 49112 49118
intro 49119
mp 1457 5378 5378
intro 49121
intro 49122
mp 1504 5378 49123
intro 49124
dne 49125
mp 1457 49120 49126
intro 49127
mp 1505 5378 5378
intro 49129
intro 49130
mp 1507 5378 49131
intro 49132
dne 49133
mp 1505 49128 49134
intro 49135
mp 1419 5378 5378
intro 49137
intro 49138
mp 1507 5378 49139
intro 49140
dne 49141
mp 1419 49136 49142
intro 49143
mp 1508 49144 5378
mp 48850 5378 49145
intro 49146
gen 49147
mp 1510 5378 49148
intro 49149
dne 49150
mp 48848 5378 49151
intro 49152
gen 49153
mp 1513 5378 49154
intro 49155
dne 49156
mp 48846 5378 49157
intro 49158
gen 49159
mp 1516 5378 49160
intro 49161
dne 49162
mp 48844 5378 49163
intro 49164
gen 49165
mp 1519 48843 49166
intro 49167
dne 49168
intro 49169
intro 49170
intro 49171
intro 49172
intro 49173
gen 49174
gen 49175
gen 49176
gen 49177
gen 49178
gen 49179
gen 49180
mp 1611 48833 49181
intro 49182
imp 39272 47241
imp 49184 89
imp 49185 89
imp 262 49186
imp 49187 89
imp 49188 89
all 49189
imp 49190 89
imp 49191 89
all 49192
imp 49193 89
imp 39283 119
imp 49194 49195
all 49196
all 49197
imp 1402 49198
all 49199
all 25861
ind 1402
spec 1324 5 5378
mp 25858 49203 5378
subst 2592 51 1 39264 49204
intro 49205
intro 49206
gen 49207
gen 49208
mp 49201 49202 49209
= 17 389
imp 49211 89
imp 1237 49212
imp 49213 89
imp 49214 89
all 49215
= 5 657
imp 49217 89
imp 3243 49218
imp 49219 89
imp 49220 89
all 49221
imp 49222 89
imp 29570 49223
spec 1373 17 5378
spec 49224 5 49225
mp 49194 49226 5378
= 17 657
imp 49228 89
imp 3243 49229
imp 49230 89
imp 49231 89
all 49232
imp 29542 47357
imp 49234 89
imp 49235 89
imp 262 49236
imp 49237 89
imp 49238 89
all 49239
imp 49240 89
imp 49241 89
all 49242
imp 49243 89
imp 45880 301
all 49245
all 49246
imp 49247 47384
imp 49248 89
imp 49249 89
imp 262 49250
imp 49251 89
imp 49252 89
all 49253
imp 49254 89
imp 49255 89
all 49256
imp 49257 89
* 649 1
= 5 49259
imp 49260 89
imp 3380 49261
imp 49262 89
imp 49263 89
all 49264
imp 49265 89
imp 49258 49266
spec 1373 127 5378
spec 49267 5 49268
mp 49244 49269 5378
= 47510 1
mp 49228 5378 5378
intro 49272
intro 49273
mp 49230 5378 49274
intro 49275
dne 49276
subst 1238 17 657 49277 15782
= 47510 49259
imp 3380 2592
imp 1753 49280
imp 17172 119
imp 36971 49282
all 49283
spec 49284 5 5378
spec 49281 1 49285
= 127 654
imp 49287 89
imp 1787 49288
mp 1787 5378 5378
intro 49290
intro 49291
mp 49289 5378 49292
intro 49293
dne 49294
mp 1787 49286 49295
mp 49230 5378 38175
intro 49297
dne 49298
mp 3243 49296 49299
refl 654
law 49301
subst 49279 5 1 49300 49302
subst 49271 657 17 49278 49303
mp 49287 5378 5378
intro 49305
intro 49306
mp 49289 5378 49307
intro 49308
dne 49309
subst 19782 654 17 49304 49310
mp 27871 5378 49311
intro 49312
gen 49313
mp 49233 49270 49314
intro 49315
dne 49316
mp 37 5378 49317
intro 49318
gen 49319
mp 49216 49227 49320
intro 49321
dne 49322
intro 49323
intro 49324
gen 49325
gen 49326
intro 49327
gen 49328
mp 49200 49210 49329
mp 1403 49183 49330
intro 49331
imp 49216 89
= 127 657
imp 49334 89
imp 3243 49335
imp 49336 89
imp 49337 89
all 49338
imp 49339 89
= 142 49259
imp 49341 89
imp 3380 49342
imp 49343 89
imp 49344 89
all 49345
imp 49346 89
spec 49345 1 5378
= 598 293
imp 49349 89
all 49350
imp 49351 89
imp 49352 89
imp 291 49353
imp 49354 89
imp 47562 49355
imp 1207 49356
all 49357
all 49358
imp 49359 47586
imp 49360 89
imp 49361 89
imp 47555 49362
imp 49363 89
imp 49364 89
all 49365
imp 49366 89
spec 3241 17 5378
= 284 47611
imp 49369 89
all 49370
imp 49371 89
+ 47616 282
= 450 49373
imp 49374 89
all 49375
imp 49376 89
imp 49377 89
imp 49372 49378
imp 49379 89
imp 833 49380
imp 1028 49381
all 49382
all 49383
imp 49384 47525
imp 49385 89
imp 49386 89
imp 47609 49387
imp 49388 89
spec 49365 5 5378
+ 46458 1
= 49391 47655
imp 49392 89
all 49393
imp 49394 89
+ 47660 42772
= 598 49396
imp 49397 89
all 49398
imp 49399 89
imp 49400 89
imp 49395 49401
imp 49402 89
imp 47652 49403
imp 47639 49404
= 284 47672
imp 49406 89
all 49407
imp 49408 89
+ 47677 282
= 605 49410
imp 49411 89
all 49412
imp 49413 89
imp 49414 89
imp 49409 49415
imp 49416 89
imp 614 49417
imp 45880 49418
all 49419
spec 49420 5 5378
spec 49405 1 49421
mp 34703 49422 47709
mp 833 49423 5378
intro 49424
intro 49425
gen 49426
gen 49427
mp 49384 5378 49428
mp 47524 49429 5378
intro 49430
mp 49386 47635 49431
intro 49432
mp 49389 49390 49433
intro 49434
mp 49367 49368 49435
intro 49436
mp 3243 5378 49437
+ 1049 1
= 49439 47727
imp 49440 89
all 49441
imp 49442 89
+ 47732 1048
= 127 49444
imp 49445 89
all 49446
imp 49447 89
imp 49448 89
imp 49443 49449
imp 49450 89
spec 47781 657 47850
mp 47752 49452 5378
+ 1212 1
= 49454 47754
imp 49455 89
all 49456
imp 49457 89
+ 47759 1211
= 142 49459
imp 49460 89
all 49461
imp 49462 89
imp 49463 89
imp 49458 49464
imp 49465 89
imp 47867 49466
imp 35270 49467
imp 34703 49381
all 49469
spec 49470 142 5378
spec 49468 1 49471
mp 35266 49472 35291
mp 47524 49473 5378
mp 49451 49453 49474
mp 49334 49438 49475
intro 49476
mp 49337 49348 49477
intro 49478
mp 49347 5378 49479
intro 49480
gen 49481
mp 47526 47540 49482
intro 49483
dne 49484
intro 49485
mp 1339 5378 47902
intro 49487
dne 49488
mp 1337 49486 49489
intro 49490
mp 866 5378 5378
intro 49492
intro 49493
mp 1339 5378 49494
intro 49495
dne 49496
mp 866 49491 49497
intro 49498
mp 1340 5378 5378
intro 49500
intro 49501
mp 1342 5378 49502
intro 49503
dne 49504
mp 1340 49499 49505
intro 49506
mp 1342 5378 47926
intro 49508
dne 49509
mp 262 49507 49510
intro 49511
mp 1343 49512 5378
mp 49340 5378 49513
intro 49514
gen 49515
mp 1345 5378 49516
intro 49517
dne 49518
mp 49333 5378 49519
intro 49520
gen 49521
mp 1348 5378 49522
intro 49523
dne 49524
intro 49525
gen 49526
gen 49527
mp 1374 49332 49528
intro 49529
mp 1313 5378 48035
intro 49531
dne 49532
mp 1311 48032 49533
intro 49534
mp 304 5378 5378
intro 49536
intro 49537
mp 1313 5378 49538
intro 49539
dne 49540
mp 304 49535 49541
intro 49542
mp 1314 5378 5378
intro 49544
intro 49545
mp 1316 5378 49546
intro 49547
dne 49548
mp 1314 49543 49549
intro 49550
mp 1316 5378 47926
intro 49552
dne 49553
mp 262 49551 49554
intro 49555
mp 1317 49556 5378
mp 47952 5378 49557
intro 49558
gen 49559
mp 1319 5378 49560
intro 49561
dne 49562
mp 47951 5378 49563
intro 49564
gen 49565
mp 1322 5378 49566
intro 49567
dne 49568
intro 49569
gen 49570
mp 1325 49530 49571
intro 49572
imp 1363 89
all 49574
spec 903 5 5378
imp 3310 89
all 49577
imp 49578 89
imp 1244 1106
imp 49580 3224
imp 49581 89
imp 49582 89
all 49583
spec 1202 1 5378
spec 1201 5 49585
imp 3380 4173
imp 49587 89
imp 49588 89
all 49589
imp 49590 89
imp 49591 89
all 49592
imp 49593 89
spec 49592 1 5378
imp 1210 1997
imp 49596 89
imp 49597 89
imp 262 49598
imp 49599 89
imp 49600 89
all 49601
imp 49602 89
imp 49603 89
all 49604
imp 49605 89
imp 49606 49583
imp 49607 89
spec 3308 5 5378
mp 49606 5378 5378
mp 49582 49610 5378
intro 49611
mp 49608 49609 49612
intro 49613
mp 3310 49595 49614
intro 49615
mp 49594 5378 49616
intro 49617
gen 49618
mp 49584 49586 49619
intro 49620
dne 49621
mp 49579 5378 49622
intro 49623
gen 49624
mp 49575 49576 49625
intro 49626
dne 49627
gen 49628
gen 49629
mp 1299 49573 49630
intro 49631
imp 4094 89
imp 4375 2185
imp 34689 1076
imp 49635 89
imp 49636 89
all 49637
imp 49638 89
imp 1086 3536
imp 1115 49640
imp 49641 89
imp 49639 49642
imp 49643 89
imp 49644 89
imp 36264 49645
imp 49646 89
imp 49647 89
imp 49634 49648
imp 49649 89
imp 49650 89
all 49651
imp 49652 89
imp 4094 49653
imp 49633 2185
imp 49655 89
imp 49654 49656
imp 49657 89
spec 1199 0 5378
mp 4094 5378 5378
intro 49660
dne 49661
intro 49662
mp 49654 5378 49663
mp 49655 49664 36431
intro 49665
mp 49658 49659 49666
intro 49667
mp 1201 5378 49668
intro 49669
imp 1192 89
all 49671
spec 1110 1 5378
spec 1109 5 49673
imp 3226 89
all 49675
imp 49676 89
spec 49675 1 5378
mp 1193 5378 36462
mp 1124 5378 5378
intro 49680
dne 49681
intro 49682
mp 1195 49679 49683
intro 49684
mp 1198 49678 49685
intro 49686
mp 49677 5378 49687
intro 49688
gen 49689
mp 49672 49674 49690
intro 49691
dne 49692
mp 1201 5378 49693
intro 49694
mp 49633 49670 49695
intro 49696
dne 49697
gen 49698
gen 49699
mp 1203 49632 49700
intro 49701
imp 36235 89
all 49703
imp 49704 89
spec 1110 5 5378
spec 49705 1 49706
imp 3177 89
all 49708
imp 49709 89
imp 2330 89
all 49711
imp 49712 89
spec 49711 5 5378
spec 3158 1 5378
mp 1103 49715 5378
intro 49716
mp 3160 49714 49717
intro 49718
mp 49713 5378 49719
intro 49720
gen 49721
mp 1105 5378 49722
intro 49723
dne 49724
mp 49710 5378 49725
intro 49726
gen 49727
mp 1108 49707 49728
intro 49729
dne 49730
gen 49731
gen 49732
mp 1111 49702 49733
intro 49734
imp 465 49705
all 49736
all 49737
= 7 6
imp 49739 89
all 49740
imp 49741 89
imp 44806 49705
imp 2295 1076
imp 49744 89
imp 49745 89
all 49746
imp 49747 89
imp 1086 2307
imp 2261 49749
imp 49750 89
imp 49748 49751
imp 49752 89
imp 49753 89
imp 1024 49754
imp 49755 89
imp 49756 89
imp 2280 49757
imp 49758 89
imp 49759 89
all 49760
imp 49761 89
imp 49762 89
all 49763
imp 49764 89
imp 465 49765
all 49766
spec 49767 208 5378
spec 49743 1 49768
spec 107 208 5378
mp 49742 49769 49770
gen 49771
intro 49772
all 49743
imp 49737 49774
all 49775
= 7 0
imp 49777 89
all 49778
imp 49779 89
imp 49780 1109
all 49781
ind 49737
imp 112 201
imp 266 49784
spec 36075 0 36076
spec 49785 1 49786
mp 49780 49787 5378
mp 112 49788 36167
mp 195 36066 49789
intro 49790
dne 49791
intro 49792
gen 49793
mp 49782 49783 49794
imp 1128 89
imp 1021 2185
imp 36278 1262
imp 49798 89
imp 49799 89
all 49800
imp 49801 89
imp 49802 1271
imp 49803 89
imp 49804 89
imp 49797 49805
imp 49806 89
imp 49807 89
imp 36263 49808
imp 49809 89
imp 49810 89
all 49811
imp 49812 89
spec 49703 0 5378
imp 1128 2185
= 64 5
imp 49816 89
imp 46683 49817
imp 49818 89
imp 49819 89
all 49820
imp 49821 89
imp 207 1178
imp 1172 49823
imp 49824 89
imp 49822 49825
imp 49826 89
imp 49827 89
imp 42992 49828
imp 49829 89
imp 49830 89
imp 49815 49831
imp 49832 89
spec 49811 1 5378
mp 49815 5378 36431
imp 34678 305
imp 49836 89
imp 49837 89
imp 262 49838
imp 49839 89
imp 49840 89
all 49841
imp 49842 89
imp 49843 89
all 49844
imp 49845 89
imp 56 89
imp 49846 49847
imp 49848 89
spec 49820 51 5378
spec 934 17 5378
mp 49846 5378 49851
mp 56 49852 33392
intro 49853
mp 49849 49850 49854
intro 49855
mp 49822 5378 49856
mp 49824 49857 36463
intro 49858
mp 49827 43007 49859
intro 49860
mp 49830 49835 49861
intro 49862
mp 49833 49834 49863
intro 49864
mp 49813 49814 49865
intro 49866
mp 49705 5378 49867
intro 49868
imp 2295 1163
imp 49870 89
imp 49871 89
all 49872
imp 49873 89
imp 1173 2307
imp 2261 49875
imp 49876 89
imp 49874 49877
imp 49878 89
imp 49879 89
imp 1131 49880
imp 49881 89
imp 49882 89
imp 2280 49883
imp 49884 89
imp 49885 89
all 49886
imp 49887 89
imp 49888 89
all 49889
imp 49890 89
imp 38055 89
all 49892
imp 49893 89
imp 509 49894
spec 49895 1 5378
+ 249 1
= 49897 17
imp 49898 89
all 49899
imp 49900 89
= 7 249
imp 49902 89
all 49903
imp 49904 89
= 184 47596
imp 49906 89
all 49907
imp 49908 89
+ 47596 1
= 49910 5
imp 49911 89
all 49912
imp 49913 89
imp 49914 201
imp 49909 49915
s 55
spec 36075 49917 36076
spec 49916 5 49918
= 208 49917
= 6 1
imp 49921 201
spec 125 208 5378
spec 49922 49917 49923
= 1 249
= 249 1
spec 15 1 5378
spec 14 51 49927
+ 5 51
= 1 49929
= 49929 1
s 17436
s 29637
= 49933 208
refl 49932
law 49935
subst 49934 17436 1 29640 49936
addS 1 0
law 49938
subst 49931 49932 208 49937 49939
refl 3950
law 49941
subst 49930 3950 208 49940 49942
= 249 208
refl 49917
law 49945
subst 49944 55 1 33392 49946
subst 49926 208 3950 49943 49947
subst 49926 3950 317 49928 49948
subst 49925 49917 317 49949 49946
subst 49921 3950 317 49928 49943
subst 49921 317 49917 49950 49951
mp 49920 49924 49952
mp 49905 49919 49953
= 2587 17
imp 49955 89
all 49956
imp 49957 89
= 49897 2483
imp 49959 89
all 49960
imp 49961 89
= 49910 41697
imp 49963 89
all 49964
imp 49965 89
= 42422 5
imp 49967 89
all 49968
imp 49969 89
imp 49970 49914
imp 49966 49971
+ 4830 1
= 49973 17
imp 49974 89
all 49975
imp 49976 89
= 49973 5
imp 49978 89
all 49979
imp 49980 89
imp 123 49981
imp 49977 49982
all 49983
spec 140 49917 5378
spec 49984 339 49985
spec 49972 5 49986
= 49910 2451
imp 49988 89
all 49989
imp 49990 89
imp 123 49991
imp 326 49992
imp 2030 49993
= 49910 4258
imp 49995 89
all 49996
imp 49997 89
imp 123 49998
imp 326 49999
imp 2261 50000
all 50001
= 49910 163
imp 50003 89
all 50004
imp 50005 89
imp 123 50006
imp 326 50007
imp 1172 50008
all 50009
all 50010
spec 951 51 5378
spec 50011 127 50012
spec 50002 1 50013
spec 49994 1 50014
imp 1020 89
imp 27143 89
imp 50017 2586
spec 645 127 5378
spec 50018 51 50019
mp 50016 50020 5378
mp 1085 50015 50021
= 1087 0
mul0 127
law 50024
subst 50023 0 1 26060 50025
subst 2592 339 0 50026 41760
mp 1021 5378 50027
intro 50028
mp 206 50029 36169
intro 50030
mp 15438 36168 50031
mp 330 50022 50032
spec 107 1 5378
mp 107 50033 50034
mp 49962 49987 50035
imp 44249 49970
spec 125 339 5378
spec 50037 5 50038
mp 1174 50039 5378
mp 49958 50036 50040
mp 49901 49954 50041
mp 465 49896 50042
imp 3049 89
all 50044
imp 50045 89
imp 39440 89
all 50047
imp 50048 89
imp 39503 89
all 50050
imp 50051 89
= 384 0
imp 29751 50053
imp 2795 50053
imp 45880 29768
all 50056
all 50057
imp 50058 47384
imp 50059 89
imp 50060 89
imp 262 50061
imp 50062 89
imp 50063 89
all 50064
imp 50065 89
imp 50066 89
all 50067
imp 50068 89
imp 50069 2999
imp 50070 89
imp 50071 89
all 50072
imp 50073 89
imp 50074 39429
imp 50075 89
imp 50076 89
imp 50055 50077
imp 50078 89
imp 50079 89
imp 50054 50080
imp 50081 89
imp 50082 89
all 50083
imp 50084 89
spec 50050 183 5378
= 183 0
imp 2801 50087
imp 1410 50087
imp 29539 2819
all 50090
all 50091
imp 50092 29559
imp 50093 89
imp 50094 89
imp 262 50095
imp 50096 89
imp 50097 89
all 50098
imp 50099 89
imp 50100 89
all 50101
imp 50102 89
imp 50103 38377
imp 50104 89
imp 50105 89
all 50106
imp 50107 89
imp 2262 2846
imp 2783 50109
imp 50110 89
imp 50108 50111
imp 50112 89
imp 50113 89
imp 50089 50114
imp 50115 89
imp 50116 89
imp 50088 50117
imp 50118 89
spec 50083 5 5378
mp 2801 5378 5378
intro 50121
dne 50122
intro 50123
mp 50088 5378 50124
mp 1410 5378 5378
intro 50126
dne 50127
intro 50128
mp 50089 5378 50129
imp 34703 2236
all 50131
all 50132
= 47102 34709
imp 50134 89
all 50135
imp 50136 89
+ 34714 43967
= 17 50138
imp 50139 89
all 50140
imp 50141 89
imp 50142 89
imp 50137 50143
imp 50144 89
imp 50145 89
imp 50133 50146
imp 50147 89
imp 50148 89
imp 262 50149
imp 50150 89
imp 50151 89
all 50152
imp 50153 89
imp 50154 89
all 50155
imp 50156 89
* 33754 5
= 50158 142
imp 50159 89
imp 50157 50160
imp 50161 89
spec 50106 33754 5378
= 46042 29545
imp 50164 89
all 50165
imp 50166 89
+ 29550 46040
= 17 50168
imp 50169 89
all 50170
imp 50171 89
imp 50172 89
imp 50167 50173
imp 50174 89
imp 50175 89
imp 50092 50176
imp 50177 89
imp 50178 89
imp 262 50179
imp 50180 89
imp 50181 89
all 50182
imp 50183 89
imp 50184 89
all 50185
imp 50186 89
imp 2873 50187
spec 46099 17 46100
spec 50188 1 50189
mp 2295 50190 5378
mp 50157 5378 50191
* 953 17
= 50193 1
* 598 64
* 605 34466
= 50196 1
= 50196 2841
refl 50195
law 50199
subst 50198 64 127 5378 50200
subst 50197 40747 142 5378 50201
* 1 1851
= 1 50196
* 1 4258
* 5 26543
= 50206 59
refl 50205
law 50208
subst 50207 4258 1851 43655 50209
spec 43525 5 43526
* 2263 5
* 27921 17
= 50213 2136
refl 50212
law 50215
subst 50214 2263 33754 43531 50216
= 1 50213
spec 43538 5 43544
subst 50218 50212 50195 50219 50216
subst 50197 50212 50158 50217 50220
subst 50197 50158 50205 50211 50221
subst 50197 50205 50203 50210 50222
subst 50204 50195 50203 50223 50200
subst 50194 50205 50203 50210 50211
subst 50194 50203 50195 50224 50225
subst 50194 50195 142 50202 50226
mp 50159 50192 50227
intro 50228
mp 50162 50163 50229
intro 50230
mp 50108 5378 50231
= 2841 0
mul0 598
law 50234
subst 50233 0 127 16200 50235
= 1 4326
refl 40747
law 50238
subst 50237 40747 142 5378 50239
subst 19662 40747 0 50236 50240
mp 1410 5378 50241
intro 50242
mp 1173 29336 50243
intro 50244
intro 50245
mp 50110 50232 50246
intro 50247
mp 50113 50130 50248
intro 50249
mp 50116 50125 50250
intro 50251
mp 50119 50120 50252
intro 50253
mp 50085 50086 50254
intro 50255
intro 50256
mp 1075 5378 5378
intro 50258
intro 50259
mp 49744 5378 50260
intro 50261
dne 50262
mp 1075 50257 50263
intro 50264
mp 2295 5378 5378
intro 50266
intro 50267
mp 49744 5378 50268
intro 50269
dne 50270
mp 2295 50265 50271
intro 50272
mp 49745 50273 5378
mp 50052 5378 50274
intro 50275
gen 50276
mp 49747 5378 50277
intro 50278
dne 50279
intro 50280
mp 49750 5378 5378
intro 50282
intro 50283
mp 49752 5378 50284
intro 50285
dne 50286
mp 49750 50281 50287
intro 50288
mp 49748 5378 5378
intro 50290
intro 50291
mp 49752 5378 50292
intro 50293
dne 50294
mp 49748 50289 50295
intro 50296
mp 49753 5378 5378
intro 50298
intro 50299
mp 49755 5378 50300
intro 50301
dne 50302
mp 49753 50297 50303
intro 50304
mp 49755 5378 28036
intro 50306
dne 50307
mp 1024 50305 50308
intro 50309
mp 49756 5378 5378
intro 50311
intro 50312
mp 49758 5378 50313
intro 50314
dne 50315
mp 49756 50310 50316
intro 50317
mp 2280 5378 5378
intro 50319
intro 50320
mp 49758 5378 50321
intro 50322
dne 50323
mp 2280 50318 50324
intro 50325
mp 49759 50326 5378
mp 50049 5378 50327
intro 50328
gen 50329
mp 49761 5378 50330
intro 50331
dne 50332
mp 50046 5378 50333
intro 50334
gen 50335
mp 49764 50043 50336
intro 50337
dne 50338
mp 49891 5378 50339
intro 50340
gen 50341
mp 1176 5378 50342
intro 50343
dne 50344
mp 49705 5378 50345
intro 50346
mp 1178 49869 50347
intro 50348
dne 50349
mp 49705 5378 50350
intro 50351
mp 206 5378 5378
intro 50353
dne 50354
intro 50355
intro 50356
mp 49824 49857 50357
intro 50358
mp 49827 43007 50359
intro 50360
mp 49830 49835 50361
intro 50362
mp 49833 49834 50363
intro 50364
mp 49813 49814 50365
intro 50366
mp 49705 5378 50367
intro 50368
mp 207 50352 50369
intro 50370
dne 50371
mp 49705 5378 50372
intro 50373
imp 721 4087
imp 1085 50375
spec 34230 17 34231
spec 50376 51 50377
mp 1172 50378 5378
mp 1128 50379 5378
mp 34220 34221 50380
intro 50381
dne 50382
intro 50383
intro 50384
mp 49824 49857 50385
intro 50386
mp 49827 43007 50387
intro 50388
mp 49830 49835 50389
intro 50390
mp 49833 49834 50391
intro 50392
mp 49813 49814 50393
intro 50394
mp 49705 5378 50395
intro 50396
mp 49796 50374 50397
intro 50398
dne 50399
intro 50400
imp 2545 49894
spec 50402 1 5378
imp 136 201
imp 826 50404
spec 36075 5 36076
spec 50405 17 50406
mp 465 50407 5378
= 751 6
imp 50409 89
all 50410
imp 50411 89
imp 50412 136
spec 353 5 5378
spec 50413 17 50414
mp 672 50415 5378
mp 461 50408 50416
mp 509 50403 50417
intro 50418
gen 50419
mp 49767 50401 50420
intro 50421
gen 50422
intro 50423
gen 50424
mp 49776 49795 50425
mp 49738 49773 50426
gen 50427
mp 1111 49735 50428
intro 50429
s 3838
+ 50431 1
= 50432 34709
imp 50433 89
all 50434
imp 50435 89
+ 34714 3838
= 17 50437
imp 50438 89
all 50439
imp 50440 89
imp 50441 89
imp 50436 50442
imp 50443 89
imp 50444 89
imp 34706 50445
imp 50446 89
imp 50447 89
imp 262 50448
imp 50449 89
imp 50450 89
all 50451
imp 50452 89
imp 50453 89
all 50454
imp 50455 89
s 24649
+ 50457 1
= 50458 29545
imp 50459 89
all 50460
imp 50461 89
+ 29550 24649
= 17 50463
imp 50464 89
all 50465
imp 50466 89
imp 50467 89
imp 50462 50468
imp 50469 89
imp 50470 89
imp 47296 50471
imp 50472 89
imp 50473 89
imp 262 50474
imp 50475 89
imp 50476 89
all 50477
imp 50478 89
imp 50479 89
all 50480
imp 50481 89
= 7 467
imp 50483 89
all 50484
imp 50485 89
* 1 467
+ 50487 5
= 598 50488
imp 50489 89
all 50490
imp 50491 89
imp 50492 89
imp 50486 50493
imp 50494 89
imp 50495 281
imp 29539 50496
all 50497
all 50498
imp 50499 89
imp 50470 50500
imp 50501 89
imp 50502 89
all 50503
imp 50504 89
imp 50505 89
all 50506
imp 614 281
imp 45880 50508
all 50509
all 50510
imp 50511 89
imp 47383 50512
imp 50513 89
imp 50514 89
all 50515
imp 50516 89
imp 50517 89
all 50518
imp 50519 89
= 809 778
imp 50521 89
all 50522
imp 50523 89
imp 50524 89
imp 775 50525
imp 50526 89
imp 50527 281
imp 769 50528
all 50529
all 50530
imp 50531 89
imp 765 50532
imp 50533 89
imp 50534 89
all 50535
imp 50536 89
imp 50537 89
all 50538
imp 50539 89
all 50540
all 50541
spec 801 5 5378
spec 50542 1 50543
spec 799 384 50544
spec 50520 2700 50545
s 24689
+ 50547 1
= 50548 45889
imp 50549 89
all 50550
imp 50551 89
+ 45894 24689
= 17 50553
imp 50554 89
all 50555
imp 50556 89
imp 50557 89
imp 50552 50558
imp 50559 89
imp 50560 89
imp 47371 50561
imp 50562 89
imp 50563 89
imp 262 50564
imp 50565 89
imp 50566 89
all 50567
imp 50568 89
imp 50569 89
all 50570
imp 50571 89
imp 3439 2236
all 50573
all 50574
s 24727
+ 50576 1
= 50577 3445
imp 50578 89
all 50579
imp 50580 89
+ 3450 24727
= 17 50582
imp 50583 89
all 50584
imp 50585 89
imp 50586 89
imp 50581 50587
imp 50588 89
imp 50589 89
imp 50575 50590
imp 50591 89
imp 50592 89
imp 262 50593
imp 50594 89
imp 50595 89
all 50596
imp 50597 89
imp 50598 89
all 50599
imp 50600 89
= 127 255
imp 50602 89
all 50603
imp 50604 89
imp 50605 89
imp 253 50606
imp 50607 89
= 450 2038
imp 50609 89
all 50610
imp 50611 89
imp 50612 89
imp 2037 50613
imp 50614 89
imp 47533 50615
imp 45880 50616
all 50617
all 50618
= 127 50553
imp 50620 89
all 50621
imp 50622 89
imp 50623 89
imp 50552 50624
imp 50625 89
imp 50626 89
imp 50619 50627
imp 50628 89
imp 50629 89
imp 50608 50630
imp 50631 89
imp 50632 89
all 50633
imp 50634 89
spec 50599 5 5378
spec 50633 1 5378
= 247 4830
imp 50638 89
all 50639
imp 50640 89
+ 4835 51
= 142 50642
imp 50643 89
all 50644
imp 50645 89
imp 50646 89
imp 50641 50647
imp 50648 89
= 317 859
imp 50650 89
all 50651
imp 50652 89
* 51 142
s 50654
= 7 50655
imp 50656 89
all 50657
imp 50658 89
* 1 50655
+ 50660 5
= 450 50661
imp 50662 89
all 50663
imp 50664 89
imp 50665 89
imp 50659 50666
imp 50667 89
imp 50668 47976
imp 32061 50669
spec 50498 0 5378
spec 50670 51 50671
spec 321 450 5378
mp 50653 50672 50673
mp 50649 50674 5378
mp 262 5378 50675
= 5 605
imp 50677 89
* 285 450
s 50679
= 1031 50680
imp 50681 89
all 50682
imp 50683 89
* 1 50680
+ 50685 1029
= 598 50686
imp 50687 89
all 50688
imp 50689 89
imp 50690 89
imp 50684 50691
imp 50692 89
+ 285 1
= 50694 1570
imp 50695 89
all 50696
imp 50697 89
+ 47653 1
= 50699 1535
imp 50700 89
all 50701
imp 50702 89
* 47653 598
s 50704
= 7 50705
imp 50706 89
all 50707
imp 50708 89
* 1 50705
+ 50710 5
= 605 50711
imp 50712 89
all 50713
imp 50714 89
imp 50715 89
imp 50709 50716
imp 50717 89
* 47653 142
s 50719
= 7 50720
imp 50721 89
all 50722
imp 50723 89
* 1 50720
+ 50725 5
= 450 50726
imp 50727 89
all 50728
imp 50729 89
imp 50730 89
imp 50724 50731
imp 50732 89
imp 50718 50733
imp 50703 50734
imp 785 50495
imp 3439 50736
all 50737
spec 50738 6 5378
spec 50735 27298 50739
= 50699 6
imp 50741 89
all 50742
imp 50743 89
imp 36072 50744
spec 190 6 5378
spec 50745 605 50746
mp 1207 50747 5378
mp 50698 50740 50748
* 384 598
s 50750
= 7 50751
imp 50752 89
all 50753
imp 50754 89
* 1 50751
+ 50756 5
= 605 50757
imp 50758 89
all 50759
imp 50760 89
imp 50761 89
imp 50755 50762
imp 50763 89
= 2033 50705
imp 50765 89
all 50766
imp 50767 89
+ 50710 2031
= 605 50769
imp 50770 89
all 50771
imp 50772 89
imp 50773 89
imp 50768 50774
imp 50775 89
imp 50764 50776
imp 24756 50777
* 285 605
s 50779
= 2223 50780
imp 50781 89
all 50782
imp 50783 89
* 1 50780
+ 50785 2221
= 776 50786
imp 50787 89
all 50788
imp 50789 89
imp 50790 89
imp 50784 50791
imp 50792 89
imp 785 50793
imp 1566 50794
all 50795
spec 50796 5 5378
spec 50778 1 50797
mp 1207 50798 5378
all 50738
imp 30139 819
all 50801
all 50802
= 751 1535
imp 50804 89
all 50805
imp 50806 89
imp 710 50764
imp 50807 50808
imp 50803 50809
* 183 809
s 50811
= 7 50812
imp 50813 89
all 50814
imp 50815 89
* 1 50812
+ 50817 5
= 1418 50818
imp 50819 89
all 50820
imp 50821 89
imp 50822 89
imp 50816 50823
imp 50824 89
imp 50825 785
imp 30221 50826
all 50827
all 50828
imp 50495 785
imp 3439 50830
imp 50829 50831
all 50832
* 183 1418
s 50834
= 7 50835
imp 50836 89
all 50837
imp 50838 89
* 1 50835
+ 50840 5
= 1527 50841
imp 50842 89
all 50843
imp 50844 89
imp 50845 89
imp 50839 50846
imp 50847 89
imp 50848 818
imp 597 50849
all 50850
all 50851
imp 614 818
imp 826 50853
imp 50852 50854
all 50855
all 50856
* 183 1527
s 50858
= 7 50859
imp 50860 89
all 50861
imp 50862 89
* 1 50859
+ 50864 5
= 1466 50865
imp 50866 89
all 50867
imp 50868 89
imp 50869 89
imp 50863 50870
imp 50871 89
= 1418 607
imp 50873 89
all 50874
imp 50875 89
imp 50876 89
imp 604 50877
imp 50878 89
imp 50872 50879
imp 597 50880
all 50881
all 50882
= 776 729
imp 50884 89
all 50885
imp 50886 89
imp 50887 89
imp 727 50888
imp 50889 89
imp 50890 50825
imp 826 50891
imp 50883 50892
all 50893
all 50894
all 50895
* 183 1466
s 50897
= 7 50898
imp 50899 89
all 50900
imp 50901 89
* 1 50898
+ 50903 5
= 1429 50904
imp 50905 89
all 50906
imp 50907 89
imp 50908 89
imp 50902 50909
imp 50910 89
imp 50911 614
imp 597 50912
all 50913
all 50914
imp 833 50848
imp 826 50916
imp 50915 50917
all 50918
all 50919
all 50920
all 50921
= 1458 811
imp 50923 89
all 50924
imp 50925 89
imp 50926 89
imp 808 50927
imp 50928 89
imp 50929 614
imp 597 50930
all 50931
all 50932
= 1466 607
imp 50934 89
all 50935
imp 50936 89
imp 50937 89
imp 604 50938
imp 50939 89
imp 833 50940
imp 826 50941
imp 50933 50942
all 50943
all 50944
all 50945
all 50946
all 50947
spec 842 450 5378
spec 50948 142 50949
spec 50922 127 50950
spec 50896 17 50951
spec 50857 1404 50952
spec 50833 5 50953
spec 50810 1 50954
mp 50800 50955 5378
mp 29539 50956 5378
mp 281 50957 5378
mp 50495 50799 50958
mp 50693 50749 50959
intro 50960
= 25 776
imp 50962 89
all 50963
imp 50964 89
imp 2593 36072
imp 136 50966
spec 225 5 5378
spec 50967 605 50968
spec 50413 605 50414
mp 29539 50970 5378
mp 50965 50969 50971
mp 50678 50972 5378
mp 1207 50961 50973
mp 1043 5378 50974
intro 50975
* 17 1418
s 50977
+ 50978 1
* 34807 142
s 50980
= 50979 50981
imp 50982 89
all 50983
imp 50984 89
* 1 50981
+ 50986 50977
= 450 50987
imp 50988 89
all 50989
imp 50990 89
imp 50991 89
imp 50985 50992
imp 50993 89
subst 1118 5 605 5378 17429
* 30143 142
s 50996
= 2033 50997
imp 50998 89
all 50999
imp 51000 89
* 1 50997
+ 51002 2031
= 450 51003
imp 51004 89
all 51005
imp 51006 89
imp 51007 89
imp 51001 51008
imp 51009 89
s 36558
= 7 51011
imp 51012 89
all 51013
imp 51014 89
* 1 51011
+ 51016 5
= 142 51017
imp 51018 89
all 51019
imp 51020 89
imp 51021 89
imp 51015 51022
imp 51023 89
= 1405 51011
imp 51025 89
all 51026
imp 51027 89
+ 51016 605
= 142 51029
imp 51030 89
all 51031
imp 51032 89
imp 51033 89
imp 51028 51034
imp 51035 89
= 5124 37002
imp 51037 89
all 51038
imp 51039 89
* 1 37002
+ 51041 776
= 450 51042
imp 51043 89
all 51044
imp 51045 89
imp 51046 89
imp 51040 51047
imp 51048 89
= 7 37002
imp 51050 89
all 51051
imp 51052 89
+ 51041 5
= 450 51054
imp 51055 89
all 51056
imp 51057 89
imp 51058 89
imp 51053 51059
imp 51060 89
imp 51061 19212
imp 51049 51062
s 36682
= 184 51064
imp 51065 89
all 51066
imp 51067 89
* 1 51064
+ 51069 17
= 598 51070
imp 51071 89
all 51072
imp 51073 89
imp 51074 89
imp 51068 51075
imp 51076 89
= 7 51064
imp 51078 89
all 51079
imp 51080 89
+ 51069 5
= 598 51082
imp 51083 89
all 51084
imp 51085 89
imp 51086 89
imp 51081 51087
imp 51088 89
imp 51089 119
imp 51077 51090
all 51091
= 184 50751
imp 51093 89
all 51094
imp 51095 89
+ 50756 17
= 605 51097
imp 51098 89
all 51099
imp 51100 89
imp 51101 89
imp 51096 51102
imp 51103 89
imp 50764 119
imp 51104 51105
all 51106
all 51107
= 776 548
imp 51109 89
all 51110
imp 51111 89
imp 51112 89
imp 546 51113
imp 51114 89
= 776 703
imp 51116 89
all 51117
imp 51118 89
imp 51119 89
imp 702 51120
imp 51121 89
imp 51122 119
imp 51115 51123
all 51124
all 51125
all 51126
spec 716 127 5378
spec 51127 17 51128
spec 51108 605 51129
spec 51092 598 51130
spec 51063 1 51131
* 1570 450
s 51133
= 1405 51134
imp 51135 89
all 51136
imp 51137 89
* 1 51134
+ 51139 605
= 598 51140
imp 51141 89
all 51142
imp 51143 89
imp 51144 89
imp 51138 51145
imp 51146 89
= 5124 1570
imp 51148 89
all 51149
imp 51150 89
= 20831 1535
imp 51152 89
all 51153
imp 51154 89
* 1535 598
s 51156
= 7 51157
imp 51158 89
all 51159
imp 51160 89
* 1 51157
+ 51162 5
= 605 51163
imp 51164 89
all 51165
imp 51166 89
imp 51167 89
imp 51161 51168
imp 51169 89
imp 51170 51061
imp 51155 51171
spec 50738 605 5378
spec 51172 598 51173
spec 107 1404 5378
mp 51151 51174 51175
mp 51147 51176 5378
mp 51036 51132 51177
= 184 511
imp 51179 89
all 51180
imp 51181 89
* 1 511
+ 51183 17
= 450 51184
imp 51185 89
all 51186
imp 51187 89
imp 51188 89
imp 51182 51189
imp 51190 89
subst 51191 5 605 5378 5378
mp 51024 51178 51192
subst 51010 598 1 51193 5378
subst 50994 605 5 50995 51194
mp 1043 5378 51195
intro 51196
mp 50678 50976 51197
intro 51198
dne 51199
intro 51200
intro 51201
gen 51202
gen 51203
mp 47296 5378 51204
mp 50470 51205 5378
intro 51206
mp 50473 50676 51207
intro 51208
mp 50476 50637 51209
intro 51210
mp 50635 50636 51211
intro 51212
intro 51213
mp 50499 5378 5378
intro 51215
intro 51216
mp 50501 5378 51217
intro 51218
dne 51219
mp 50499 51214 51220
intro 51221
mp 50470 5378 5378
intro 51223
intro 51224
mp 50501 5378 51225
intro 51226
dne 51227
mp 50470 51222 51228
intro 51229
mp 50502 51230 5378
mp 50601 5378 51231
intro 51232
gen 51233
mp 50504 5378 51234
intro 51235
dne 51236
mp 50572 5378 51237
intro 51238
gen 51239
mp 50507 50546 51240
intro 51241
dne 51242
intro 51243
mp 765 5378 5378
intro 51245
intro 51246
mp 972 5378 51247
intro 51248
dne 51249
mp 765 51244 51250
intro 51251
mp 971 5378 5378
intro 51253
intro 51254
mp 972 5378 51255
intro 51256
dne 51257
mp 971 51252 51258
intro 51259
mp 973 5378 5378
intro 51261
intro 51262
mp 975 5378 51263
intro 51264
dne 51265
mp 973 51260 51266
intro 51267
mp 975 5378 47926
intro 51269
dne 51270
mp 262 51268 51271
intro 51272
mp 976 51273 5378
mp 50482 5378 51274
intro 51275
gen 51276
mp 978 5378 51277
intro 51278
dne 51279
mp 50456 5378 51280
intro 51281
gen 51282
mp 981 5378 51283
intro 51284
dne 51285
intro 51286
gen 51287
gen 51288
gen 51289
mp 1016 50430 51290
intro 51291
* 647 17
+ 51293 1
= 51294 163
imp 51295 89
all 51296
imp 51297 89
= 941 51293
imp 51299 89
all 51300
imp 51301 89
* 649 127
= 1948 51303
imp 51304 89
all 51305
imp 51306 89
+ 51303 1
= 51308 5
imp 51309 89
all 51310
imp 51311 89
= 1948 5
imp 51313 89
all 51314
imp 51315 89
imp 51312 51316
imp 51307 51317
= 46861 17
imp 51319 89
all 51320
imp 51321 89
= 46861 5
imp 51323 89
all 51324
imp 51325 89
imp 123 51326
imp 51322 51327
all 51328
s 163
spec 140 51330 5378
spec 51329 42772 51331
spec 51318 70 51332
+ 161 51
+ 51334 1
= 51335 51293
imp 51336 89
all 51337
imp 51338 89
= 941 51334
imp 51340 89
all 51341
imp 51342 89
+ 1946 51
= 1948 51344
imp 51345 89
all 51346
imp 51347 89
+ 51344 1
= 51349 5
imp 51350 89
all 51351
imp 51352 89
imp 51353 51316
imp 51348 51354
+ 163 51
spec 51329 51356 51331
spec 51355 42772 51357
= 51330 51356
= 940 1
imp 51360 51316
spec 125 51330 5378
spec 51361 51356 51362
+ 51 34476
= 1 51334
= 51334 1
+ 34476 51
+ 2700 1
+ 1 2700
= 51368 51369
spec 15 34476 5378
spec 51370 51 51371
= 51334 3950
refl 51356
law 51374
subst 51373 163 34476 46287 51375
subst 51366 51367 51364 51372 51376
subst 51365 51356 51364 51377 51375
s 34476
+ 2700 51
= 1 51380
= 51380 1
+ 34476 0
s 51383
+ 2700 0
s 51385
= 51386 208
add0 34476
law 51388
refl 51384
law 51390
subst 51387 51383 34476 51389 51391
addS 34476 0
law 51393
subst 51382 51384 51379 51392 51394
refl 51367
law 51396
subst 51381 51367 51379 51395 51397
= 940 208
refl 51330
law 51400
subst 51399 163 34476 46287 51401
subst 51360 51379 51367 51398 51402
subst 51360 51367 51364 51372 51403
subst 51360 51364 51356 51378 51404
mp 51359 51363 51405
mp 51343 51358 51406
+ 161 17
+ 51408 1
= 51409 51293
imp 51410 89
all 51411
imp 51412 89
= 51335 51408
imp 51414 89
all 51415
imp 51416 89
+ 1946 127
= 51349 51418
imp 51419 89
all 51420
imp 51421 89
+ 51418 1
= 51423 5
imp 51424 89
all 51425
imp 51426 89
imp 51427 51353
imp 51422 51428
+ 4261 51
+ 51430 1
= 51431 17
imp 51432 89
all 51433
imp 51434 89
= 51431 5
imp 51436 89
all 51437
imp 51438 89
imp 123 51439
imp 51435 51440
all 51441
+ 163 5
spec 140 51356 5378
spec 51442 51443 51444
spec 51429 42772 51445
= 162 161
imp 51447 89
all 51448
imp 51449 89
= 27891 1946
imp 51451 89
all 51452
imp 51453 89
+ 1946 5
= 51349 51455
imp 51456 89
all 51457
imp 51458 89
imp 330 51459
imp 51454 51460
+ 4261 1
= 51462 4261
imp 51463 89
all 51464
imp 51465 89
+ 4262 1
= 51467 29358
imp 51468 89
all 51469
imp 51470 89
imp 123 51471
imp 51466 51472
all 51473
= 29362 127
imp 51475 89
all 51476
imp 51477 89
+ 4321 1
= 51479 150
imp 51480 89
all 51481
imp 51482 89
imp 123 51483
imp 51478 51484
all 51485
all 51486
spec 159 163 5378
spec 51487 163 51488
spec 51474 51 51489
spec 51461 5 51490
spec 107 163 5378
mp 51450 51491 51492
mp 326 51493 5378
mp 51417 51446 51494
= 51443 42772
= 51408 1
imp 51497 51427
spec 125 51443 5378
spec 51498 42772 51499
+ 5 34476
= 1 51293
= 51293 1
* 32128 5
* 32102 17
= 51505 1
+ 248 163
+ 36448 161
= 51508 1
+ 5 163
+ 17 161
= 51511 25
refl 51510
law 51513
subst 51512 163 34476 46287 51514
+ 1 161
= 51508 51516
spec 56 5 5378
refl 51507
law 51519
subst 51517 248 5 51518 51520
subst 51509 51510 51501 51515 51521
* 32102 1
+ 55 1087
= 51523 51524
spec 32791 127 32792
spec 51525 5 51526
subst 51506 51507 51501 51522 51527
= 51293 2136
= 647 1
= 1 32093
= 32093 1
= 35970 208
refl 32832
law 51534
subst 51533 32831 127 42385 51535
addS 127 0
law 51537
subst 51532 32832 384 51536 51538
refl 31931
law 51540
subst 51531 31931 384 51539 51541
subst 51530 31931 32128 32145 51542
refl 42772
law 51544
subst 51529 384 32128 51543 51545
subst 51503 51504 51501 51528 51546
subst 51502 42772 51501 51547 51545
+ 34476 5
spec 51370 5 51371
= 51408 42
refl 51443
law 51552
subst 51551 163 34476 46287 51553
subst 51497 51549 51501 51550 51554
subst 51497 51501 42772 51548 51555
mp 51496 51500 51556
mp 51413 51495 51557
mp 51339 51407 51558
mp 51302 51333 51559
= 51308 2483
imp 51561 89
all 51562
imp 51563 89
imp 136 51564
imp 27693 51565
* 859 17
+ 51567 1
= 51568 2451
imp 51569 89
all 51570
imp 51571 89
imp 123 51572
imp 27704 51573
all 51574
+ 36555 1
= 51576 163
imp 51577 89
all 51578
imp 51579 89
imp 123 51580
imp 27717 51581
all 51582
all 51583
spec 172 384 5378
spec 51584 17 51585
spec 51575 5 51586
spec 51566 1 51587
mp 939 51588 5378
mp 123 51589 5378
mp 51298 51560 51590
intro 51591
intro 51592
intro 51593
gen 51594
gen 51595
gen 51596
gen 51597
mp 952 51292 51598
intro 51599
= 51 255
imp 51601 89
all 51602
imp 51603 89
imp 51604 89
imp 253 51605
imp 51606 89
= 51 274
imp 51608 89
all 51609
imp 51610 89
imp 51611 89
imp 272 51612
imp 51613 89
s 34470
+ 51615 1
= 51616 287
imp 51617 89
all 51618
imp 51619 89
+ 292 34470
= 51 51621
imp 51622 89
all 51623
imp 51624 89
imp 51625 89
imp 51620 51626
imp 51627 89
imp 51614 51628
imp 266 51629
all 51630
all 51631
imp 51607 89
imp 51632 51633
imp 51634 89
imp 51635 89
imp 51607 51636
imp 51637 89
imp 51638 89
all 51639
imp 51640 89
spec 932 51 5378
s 32751
= 247 51643
imp 51644 89
all 51645
imp 51646 89
* 1 51643
+ 51648 51
= 51 51649
imp 51650 89
all 51651
imp 51652 89
imp 51653 89
imp 51647 51654
imp 51655 89
* 183 51
s 51657
= 7 51658
imp 51659 89
all 51660
imp 51661 89
* 1 51658
+ 51663 5
= 51 51664
imp 51665 89
all 51666
imp 51667 89
imp 51668 89
imp 51662 51669
imp 51670 89
+ 51379 1
* 285 51
s 51673
= 51672 51674
imp 51675 89
all 51676
imp 51677 89
* 1 51674
+ 51679 34476
= 51 51680
imp 51681 89
all 51682
imp 51683 89
imp 51684 89
imp 51678 51685
imp 51686 89
imp 51671 51687
imp 266 51688
all 51689
all 51690
imp 51656 89
imp 51691 51692
imp 51693 89
imp 51694 89
imp 51656 51695
imp 51696 89
spec 51639 51 5378
+ 246 0
= 51699 51643
spec 51645 0 5378
= 51699 1
+ 51 51
= 1 51643
= 51643 1
= 1 51703
= 51703 1
+ 51 0
s 51708
= 51709 208
add0 51
law 51711
refl 51709
law 51713
subst 51710 51708 51 51712 51714
addS 51 0
law 51716
subst 51707 51709 246 51715 51717
refl 51703
law 51719
subst 51706 51703 246 51718 51720
= 51643 208
refl 51643
law 51723
subst 51722 32751 51 32765 51724
subst 51705 246 51703 51721 51725
subst 51704 51643 51703 51726 51724
+ 51703 0
add0 51703
law 51729
= 51699 17436
refl 51699
law 51732
subst 51731 246 51703 51721 51733
subst 51702 51728 51703 51730 51734
subst 51702 51703 51643 51727 51735
mp 51700 51701 51736
intro 51737
mp 51647 5378 51738
* 0 51643
+ 51740 51
= 51 51741
spec 51651 0 5378
= 1 51741
= 51741 1
+ 0 51
spec 3 51 5378
= 51741 3950
= 51740 1
* 0 51703
spec 49 51703 5378
= 51740 48
refl 51740
law 51753
subst 51752 51643 51703 51726 51754
subst 51749 51750 0 51751 51755
refl 51741
law 51757
subst 51748 51740 0 51756 51758
subst 51745 51746 51 51747 51759
subst 51744 51741 51 51760 51758
mp 51742 51743 51761
intro 51762
mp 51653 51739 51763
intro 51764
mp 51656 5378 51765
= 184 17
imp 51767 89
all 51768
imp 51769 89
spec 196 5 5378
= 2 17
imp 51772 89
all 51773
imp 51774 89
= 751 0
imp 51776 89
all 51777
imp 51778 89
imp 112 36072
imp 51779 51780
spec 47703 0 47704
spec 51781 5 51782
mp 266 51783 5378
spec 112 5 5378
mp 51775 51784 51785
mp 51770 51771 51786
intro 51787
dne 51788
intro 51789
intro 51790
gen 51791
gen 51792
mp 51691 5378 51793
mp 51656 51794 51765
intro 51795
mp 51694 51766 51796
intro 51797
mp 51697 51698 51798
intro 51799
mp 51641 51642 51800
intro 51801
gen 51802
mp 935 51600 51803
intro 51804
imp 1349 89
all 51806
imp 51807 89
imp 903 51808
all 51809
imp 1323 89
all 51811
imp 51812 89
ind 903
spec 51811 51 5378
mp 316 51815 5378
intro 51816
mp 51813 51814 51817
imp 39283 89
all 51819
imp 51820 89
spec 51819 58 5378
s 51303
+ 51823 1
= 51824 34709
imp 51825 89
all 51826
imp 51827 89
+ 34714 51303
= 17 51829
imp 51830 89
all 51831
imp 51832 89
imp 51833 89
imp 51828 51834
imp 51835 89
imp 51836 89
imp 39272 51837
imp 51838 89
imp 51839 89
imp 262 51840
imp 51841 89
imp 51842 89
all 51843
imp 51844 89
imp 51845 89
all 51846
imp 51847 89
imp 1363 51848
spec 899 5 5378
spec 51849 1 51850
mp 858 51851 5378
mp 897 51822 51852
intro 51853
mp 51821 5378 51854
intro 51855
gen 51856
mp 902 5378 51857
intro 51858
dne 51859
intro 51860
gen 51861
mp 51810 51818 51862
mp 904 51805 51863
intro 51864
* 649 142
s 51866
+ 51867 1
= 51868 34709
imp 51869 89
all 51870
imp 51871 89
+ 34714 51866
= 17 51873
imp 51874 89
all 51875
imp 51876 89
imp 51877 89
imp 51872 51878
imp 51879 89
imp 51880 89
imp 39272 51881
imp 51882 89
imp 51883 89
imp 262 51884
imp 51885 89
imp 51886 89
all 51887
imp 51888 89
imp 51889 89
all 51890
imp 51891 89
* 859 450
s 51893
+ 51894 1
= 51895 29545
imp 51896 89
all 51897
imp 51898 89
+ 29550 51893
= 17 51900
imp 51901 89
all 51902
imp 51903 89
imp 51904 89
imp 51899 51905
imp 51906 89
imp 51907 89
imp 29542 51908
imp 51909 89
imp 51910 89
imp 262 51911
imp 51912 89
imp 51913 89
all 51914
imp 51915 89
imp 51916 89
all 51917
imp 51918 89
imp 51907 50500
imp 51920 89
imp 51921 89
all 51922
imp 51923 89
imp 51924 89
all 51925
* 384 17
spec 50520 51927 50545
* 1404 598
s 51929
+ 51930 1
= 51931 45889
imp 51932 89
all 51933
imp 51934 89
+ 45894 51929
= 17 51936
imp 51937 89
all 51938
imp 51939 89
imp 51940 89
imp 51935 51941
imp 51942 89
imp 51943 89
imp 49247 51944
imp 51945 89
imp 51946 89
imp 262 51947
imp 51948 89
imp 51949 89
all 51950
imp 51951 89
imp 51952 89
all 51953
imp 51954 89
* 1570 605
s 51956
+ 51957 1
= 51958 3445
imp 51959 89
all 51960
imp 51961 89
+ 3450 51956
= 17 51963
imp 51964 89
all 51965
imp 51966 89
imp 51967 89
imp 51962 51968
imp 51969 89
imp 51970 89
imp 3442 51971
imp 51972 89
imp 51973 89
imp 262 51974
imp 51975 89
imp 51976 89
all 51977
imp 51978 89
imp 51979 89
all 51980
imp 51981 89
= 450 293
imp 51983 89
all 51984
imp 51985 89
imp 51986 89
imp 291 51987
imp 51988 89
imp 47533 51989
imp 45880 51990
all 51991
all 51992
= 127 51936
imp 51994 89
all 51995
imp 51996 89
imp 51997 89
imp 51935 51998
imp 51999 89
imp 52000 89
imp 51993 52001
imp 52002 89
imp 52003 89
imp 50608 52004
imp 52005 89
imp 52006 89
all 52007
imp 52008 89
spec 51980 5 5378
spec 52007 1 5378
= 284 50680
imp 52012 89
all 52013
imp 52014 89
+ 50685 282
= 598 52016
imp 52017 89
all 52018
imp 52019 89
imp 52020 89
imp 52015 52021
imp 52022 89
spec 50735 58 50739
mp 50698 52024 50748
= 49391 50705
imp 52026 89
all 52027
imp 52028 89
+ 50710 42772
= 605 52030
imp 52031 89
all 52032
imp 52033 89
imp 52034 89
imp 52029 52035
imp 52036 89
imp 50764 52037
imp 24756 52038
= 284 50780
imp 52040 89
all 52041
imp 52042 89
+ 50785 282
= 776 52044
imp 52045 89
all 52046
imp 52047 89
imp 52048 89
imp 52043 52049
imp 52050 89
imp 785 52051
imp 1566 52052
all 52053
spec 52054 5 5378
spec 52039 1 52055
mp 1207 52056 5378
mp 50495 52057 50958
mp 52023 52025 52058
intro 52059
mp 1207 52060 50973
mp 300 5378 52061
intro 52062
* 6 17
s 52064
+ 52065 1
= 52066 50981
imp 52067 89
all 52068
imp 52069 89
+ 50986 52064
= 450 52071
imp 52072 89
all 52073
imp 52074 89
imp 52075 89
imp 52070 52076
imp 52077 89
+ 1537 1
= 52079 50997
imp 52080 89
all 52081
imp 52082 89
+ 51002 1536
= 450 52084
imp 52085 89
all 52086
imp 52087 89
imp 52088 89
imp 52083 52089
imp 52090 89
subst 52091 598 1 51193 5378
subst 52078 605 5 50995 52092
mp 300 5378 52093
intro 52094
mp 50678 52063 52095
intro 52096
dne 52097
intro 52098
intro 52099
gen 52100
gen 52101
mp 29542 5378 52102
mp 51907 52103 5378
intro 52104
mp 51910 50676 52105
intro 52106
mp 51913 52011 52107
intro 52108
mp 52009 52010 52109
intro 52110
intro 52111
mp 51920 5378 51217
intro 52113
dne 52114
mp 50499 52112 52115
intro 52116
mp 51907 5378 5378
intro 52118
intro 52119
mp 51920 5378 52120
intro 52121
dne 52122
mp 51907 52117 52123
intro 52124
mp 51921 52125 5378
mp 51982 5378 52126
intro 52127
gen 52128
mp 51923 5378 52129
intro 52130
dne 52131
mp 51955 5378 52132
intro 52133
gen 52134
mp 51926 51928 52135
intro 52136
dne 52137
intro 52138
mp 848 5378 51247
intro 52140
dne 52141
mp 765 52139 52142
intro 52143
mp 846 5378 5378
intro 52145
intro 52146
mp 848 5378 52147
intro 52148
dne 52149
mp 846 52144 52150
intro 52151
mp 849 5378 5378
intro 52153
intro 52154
mp 851 5378 52155
intro 52156
dne 52157
mp 849 52152 52158
intro 52159
mp 851 5378 47926
intro 52161
dne 52162
mp 262 52160 52163
intro 52164
mp 852 52165 5378
mp 51919 5378 52166
intro 52167
gen 52168
mp 854 5378 52169
intro 52170
dne 52171
mp 51892 5378 52172
intro 52173
gen 52174
mp 857 5378 52175
intro 52176
dne 52177
intro 52178
gen 52179
gen 52180
mp 900 51865 52181
intro 52182
s 32656
= 7 52184
imp 52185 89
all 52186
imp 52187 89
* 1 52184
+ 52189 5
= 776 52190
imp 52191 89
all 52192
imp 52193 89
imp 52194 89
imp 52188 52195
imp 52196 89
imp 52197 89
all 52198
imp 818 89
all 52200
imp 52201 89
= 1418 274
imp 52203 89
all 52204
imp 52205 89
imp 52206 89
imp 272 52207
imp 52208 89
imp 52209 89
all 52210
imp 52211 89
all 52212
spec 421 598 5378
spec 52213 450 52214
spec 52202 5 52215
= 184 52184
imp 52217 89
all 52218
imp 52219 89
+ 52189 17
= 776 52221
imp 52222 89
all 52223
imp 52224 89
imp 52225 89
imp 52220 52226
imp 52227 89
* 647 776
s 52229
= 7 52230
imp 52231 89
all 52232
imp 52233 89
* 1 52230
+ 52235 5
= 809 52236
imp 52237 89
all 52238
imp 52239 89
imp 52240 89
imp 52234 52241
imp 52242 89
* 647 598
s 52244
= 184 52245
imp 52246 89
all 52247
imp 52248 89
* 1 52245
+ 52250 17
= 605 52251
imp 52252 89
all 52253
imp 52254 89
imp 52255 89
imp 52249 52256
imp 52257 89
= 7 52245
imp 52259 89
all 52260
imp 52261 89
+ 52250 5
= 605 52263
imp 52264 89
all 52265
imp 52266 89
imp 52267 89
imp 52262 52268
imp 52269 89
imp 52270 119
imp 52258 52271
* 649 605
s 52273
= 184 52274
imp 52275 89
all 52276
imp 52277 89
* 1 52274
+ 52279 17
= 776 52280
imp 52281 89
all 52282
imp 52283 89
imp 52284 89
imp 52278 52285
imp 52286 89
= 7 52274
imp 52288 89
all 52289
imp 52290 89
+ 52279 5
= 776 52292
imp 52293 89
all 52294
imp 52295 89
imp 52296 89
imp 52291 52297
imp 52298 89
imp 52299 119
imp 52287 52300
all 52301
* 384 776
s 52303
= 184 52304
imp 52305 89
all 52306
imp 52307 89
* 1 52304
+ 52309 17
= 809 52310
imp 52311 89
all 52312
imp 52313 89
imp 52314 89
imp 52308 52315
imp 52316 89
= 7 52304
imp 52318 89
all 52319
imp 52320 89
+ 52309 5
= 809 52322
imp 52323 89
all 52324
imp 52325 89
imp 52326 89
imp 52321 52327
imp 52328 89
imp 52329 119
imp 52317 52330
all 52331
all 52332
= 1418 548
imp 52334 89
all 52335
imp 52336 89
imp 52337 89
imp 546 52338
imp 52339 89
= 1418 703
imp 52341 89
all 52342
imp 52343 89
imp 52344 89
imp 702 52345
imp 52346 89
imp 52347 119
imp 52340 52348
all 52349
all 52350
all 52351
spec 716 450 5378
spec 52352 142 52353
spec 52333 17 52354
spec 52302 1 52355
spec 52272 5 52356
imp 52243 52270
imp 24596 52358
imp 769 50826
all 52360
spec 52361 17 5378
spec 52359 1 52362
mp 5090 52363 5378
mp 52197 52364 5378
mp 47652 52357 52365
mp 47823 52366 5378
subst 52243 1 5 52367 5378
mp 52228 5378 52368
intro 52369
gen 52370
mp 52199 52216 52371
intro 52372
dne 52373
intro 52374
intro 52375
intro 52376
gen 52377
gen 52378
gen 52379
gen 52380
gen 52381
gen 52382
gen 52383
mp 843 52183 52384
intro 52385
imp 449 369
imp 330 52387
all 52388
+ 3327 1
= 52390 5
imp 52391 89
all 52392
imp 52393 89
imp 52394 89
imp 52389 52395
imp 52396 89
imp 52397 89
imp 330 52398
imp 52399 89
imp 52400 89
all 52401
+ 3325 1
= 52403 5
imp 52404 89
all 52405
imp 52406 89
imp 52407 89
imp 372 52408
imp 52409 89
imp 52410 89
imp 330 52411
imp 52412 89
imp 52413 89
all 52414
imp 52415 89
spec 382 128 5378
spec 52416 5 52417
imp 818 281
imp 1028 52419
all 52420
all 52421
imp 52422 89
imp 1386 52423
imp 52424 89
imp 52425 89
all 52426
imp 52427 89
imp 52428 89
all 52429
imp 52430 89
imp 785 736
imp 769 52432
all 52433
all 52434
imp 52435 89
all 52436
imp 44975 369
imp 330 52438
all 52439
imp 818 736
imp 1028 52441
all 52442
all 52443
imp 52444 89
all 52445
imp 52446 89
imp 27206 52447
imp 52440 52448
imp 330 52449
imp 50825 736
imp 597 52451
all 52452
all 52453
imp 52454 89
all 52455
imp 52456 89
imp 45058 52457
imp 372 52458
imp 330 52459
all 52460
= 1527 607
imp 52462 89
all 52463
imp 52464 89
imp 52465 89
imp 604 52466
imp 52467 89
imp 52468 736
imp 597 52469
all 52470
all 52471
imp 52472 89
all 52473
imp 52474 89
imp 34225 52475
imp 372 52476
imp 330 52477
all 52478
all 52479
spec 749 142 5378
spec 52480 127 52481
spec 52461 17 52482
spec 52450 1 52483
mp 330 52484 5378
mp 52389 52485 5378
= 1620 3327
imp 52487 89
all 52488
imp 52489 89
= 1412 3325
imp 52491 89
all 52492
imp 52493 89
imp 52407 27206
imp 52494 52495
imp 123 45058
imp 45022 52497
all 52498
spec 140 142 5378
spec 52499 27694 52500
spec 52496 1 52501
= 27694 27694
spec 52488 5 5378
refl 27694
law 52505
mp 52503 52504 52506
intro 52507
mp 52490 52502 52508
mp 52394 52509 5378
mp 27143 52486 52510
imp 50825 281
imp 1207 52512
all 52513
all 52514
imp 52515 89
imp 3823 52516
imp 52517 89
imp 52518 89
all 52519
imp 52520 89
imp 52521 89
all 52522
imp 52523 89
= 648 51823
imp 52525 89
all 52526
imp 52527 89
* 1 51823
+ 52529 142
= 5 52530
imp 52531 89
all 52532
imp 52533 89
imp 52534 89
imp 52528 52535
imp 52536 89
= 142 50488
imp 52538 89
all 52539
imp 52540 89
imp 52541 89
imp 50486 52542
imp 52543 89
= 127 50488
imp 52545 89
all 52546
imp 52547 89
imp 52548 89
imp 50486 52549
imp 52550 89
imp 52544 52551
imp 1028 52552
all 52553
all 52554
imp 52555 89
imp 52537 52556
imp 52557 89
imp 52558 89
all 52559
imp 44975 502
imp 330 52561
all 52562
imp 42739 583
imp 330 52564
all 52565
* 859 142
s 52567
= 184 52568
imp 52569 89
all 52570
imp 52571 89
* 1 52568
+ 52573 17
= 5 52574
imp 52575 89
all 52576
imp 52577 89
imp 52578 89
imp 52572 52579
imp 52580 89
= 450 607
imp 52582 89
all 52583
imp 52584 89
imp 52585 89
imp 604 52586
imp 52587 89
imp 52588 621
imp 1207 52589
all 52590
all 52591
imp 52592 89
imp 52581 52593
imp 52594 89
imp 52595 89
all 52596
imp 52597 89
imp 365 52598
imp 52566 52599
imp 579 52600
imp 365 454
imp 330 52602
all 52603
= 5 47816
imp 52605 89
all 52606
imp 52607 89
imp 52608 89
imp 47815 52609
imp 52610 89
= 598 778
imp 52612 89
all 52613
imp 52614 89
imp 52615 89
imp 775 52616
imp 52617 89
= 127 778
imp 52619 89
all 52620
imp 52621 89
imp 52622 89
imp 775 52623
imp 52624 89
imp 52618 52625
imp 597 52626
all 52627
all 52628
imp 52629 89
imp 52611 52630
imp 52631 89
imp 52632 89
all 52633
imp 52634 89
imp 449 52635
imp 52604 52636
imp 445 52637
all 52638
spec 637 1 5378
spec 636 5 52640
spec 52639 127 52641
spec 52601 17 52642
mp 326 52643 5378
mp 52563 52644 5378
= 52403 17
imp 52646 89
all 52647
imp 52648 89
= 128 3325
imp 52650 89
all 52651
imp 52652 89
= 143 3323
imp 52654 89
all 52655
imp 52656 89
+ 3323 1
= 52658 5
imp 52659 89
all 52660
imp 52661 89
imp 52662 721
imp 52657 52663
spec 36155 3327 36156
spec 52664 5 52665
= 33495 3327
spec 52651 450 5378
spec 32824 450 32825
mp 52667 52668 52669
intro 52670
mp 52653 52666 52671
mp 52649 52672 5378
mp 132 52645 52673
imp 50848 281
imp 1757 52675
all 52676
all 52677
imp 52678 89
imp 33717 52679
imp 52680 89
imp 52681 89
all 52682
imp 52683 89
imp 52684 89
all 52685
imp 52686 89
spec 52685 1 5378
imp 818 52551
imp 1028 52689
all 52690
all 52691
imp 52692 89
imp 52537 52693
imp 52694 89
spec 52519 17 5378
mp 52537 5378 5378
= 450 50757
imp 52698 89
all 52699
imp 52700 89
imp 52701 89
imp 50755 52702
imp 52703 89
= 142 50757
imp 52705 89
all 52706
imp 52707 89
imp 52708 89
imp 50755 52709
imp 52710 89
imp 52704 52711
imp 4319 52712
= 450 778
imp 52714 89
all 52715
imp 52716 89
imp 52717 89
imp 775 52718
imp 52719 89
imp 52618 52720
imp 1757 52721
all 52722
spec 52723 5 5378
spec 52713 1 52724
mp 1028 52725 5378
* 384 809
s 52727
= 7 52728
imp 52729 89
all 52730
imp 52731 89
* 1 52728
+ 52733 5
= 1418 52734
imp 52735 89
all 52736
imp 52737 89
imp 52738 89
imp 52732 52739
imp 52740 89
imp 52741 52704
imp 4319 52742
imp 50848 52618
imp 1757 52744
all 52745
spec 52746 5 5378
spec 52743 1 52747
mp 1028 52748 5378
mp 818 52749 5378
mp 52544 52726 52750
intro 52751
intro 52752
gen 52753
gen 52754
mp 52692 52697 52755
intro 52756
mp 52695 52696 52757
intro 52758
mp 52521 52688 52759
intro 52760
intro 52761
mp 52555 5378 5378
intro 52763
intro 52764
mp 52557 5378 52765
intro 52766
dne 52767
mp 52555 52762 52768
intro 52769
intro 52697
intro 52771
mp 52557 5378 52772
intro 52773
dne 52774
mp 52537 52770 52775
intro 52776
mp 52558 52777 5378
mp 52687 5378 52778
intro 52779
gen 52780
mp 52560 52674 52781
intro 52782
dne 52783
mp 52524 5378 52784
intro 52785
gen 52786
mp 52437 52511 52787
intro 52788
dne 52789
intro 52790
mp 52394 5378 5378
intro 52792
intro 52793
mp 52396 5378 52794
intro 52795
dne 52796
mp 52394 52791 52797
intro 52798
mp 52389 5378 5378
intro 52800
intro 52801
mp 52396 5378 52802
intro 52803
dne 52804
mp 52389 52799 52805
intro 52806
mp 52397 5378 5378
intro 52808
intro 52809
mp 52399 5378 52810
intro 52811
dne 52812
mp 52397 52807 52813
intro 52814
mp 330 5378 5378
intro 52816
intro 52817
mp 52399 5378 52818
intro 52819
dne 52820
mp 330 52815 52821
intro 52822
mp 52400 52823 5378
mp 52431 5378 52824
intro 52825
gen 52826
mp 52402 52418 52827
intro 52828
dne 52829
gen 52830
gen 52831
gen 52832
gen 52833
mp 802 52386 52834
intro 52835
imp 785 52551
imp 2634 52837
all 52838
all 52839
imp 52840 89
all 52841
imp 52842 89
imp 365 52843
all 52844
spec 52844 5 5378
mp 41908 52846 41933
intro 52847
= 184 647
imp 52849 89
all 52850
imp 52851 89
imp 52852 52837
all 52853
all 52854
imp 52855 89
all 52856
imp 52857 89
imp 509 52858
imp 52844 52859
all 52860
imp 266 737
all 52862
all 52863
imp 52864 89
all 52865
imp 52866 89
imp 51775 52867
ind 52844
= 0 274
imp 52870 89
all 52871
imp 52872 89
imp 52873 89
imp 272 52874
imp 52875 89
imp 50495 52876
imp 266 52877
all 52878
all 52879
spec 52865 0 5378
mp 52880 52881 51793
intro 52882
intro 52883
mp 52868 52869 52884
mp 365 5378 5378
= 184 649
imp 52887 89
all 52888
imp 52889 89
imp 818 621
imp 52890 52891
all 52892
all 52893
imp 52894 89
all 52895
imp 52896 89
imp 50764 89
all 52898
imp 785 89
all 52900
imp 52901 89
= 809 274
imp 52903 89
all 52904
imp 52905 89
imp 52906 89
imp 272 52907
imp 52908 89
imp 52909 89
all 52910
imp 52911 89
all 52912
spec 421 450 5378
spec 52913 142 52914
spec 52902 5 52915
imp 50825 52625
imp 863 52917
all 52918
all 52919
imp 52920 89
all 52921
imp 52922 89
* 647 450
s 52924
= 184 52925
imp 52926 89
all 52927
imp 52928 89
* 1 52925
+ 52930 17
= 5 52931
imp 52932 89
all 52933
imp 52934 89
imp 52935 89
imp 52929 52936
imp 52937 89
imp 52720 52625
imp 769 52939
all 52940
all 52941
imp 52942 89
imp 52938 52943
imp 52944 89
imp 52945 89
all 52946
imp 44975 2685
imp 330 52948
all 52949
= 184 4964
imp 52951 89
all 52952
imp 52953 89
+ 4969 17
= 5 52955
imp 52956 89
all 52957
imp 52958 89
imp 52959 89
imp 52954 52960
imp 52961 89
= 598 811
imp 52963 89
all 52964
imp 52965 89
imp 52966 89
imp 808 52967
imp 52968 89
= 127 811
imp 52970 89
all 52971
imp 52972 89
imp 52973 89
imp 808 52974
imp 52975 89
imp 52969 52976
imp 1028 52977
all 52978
all 52979
imp 52980 89
imp 52962 52981
imp 52982 89
imp 52983 89
all 52984
imp 52985 89
imp 44975 52986
imp 52950 52987
imp 31298 52988
imp 365 3066
imp 330 52990
all 52991
= 5 52221
imp 52993 89
all 52994
imp 52995 89
imp 52996 89
imp 52220 52997
imp 52998 89
= 605 50818
imp 53000 89
all 53001
imp 53002 89
imp 53003 89
imp 50816 53004
imp 53005 89
= 127 50818
imp 53007 89
all 53008
imp 53009 89
imp 53010 89
imp 50816 53011
imp 53012 89
imp 53006 53013
imp 597 53014
all 53015
all 53016
imp 53017 89
imp 52999 53018
imp 53019 89
imp 53020 89
all 53021
imp 53022 89
imp 42739 53023
imp 52992 53024
imp 28059 53025
all 53026
= 776 607
imp 53028 89
all 53029
imp 53030 89
imp 53031 89
imp 604 53032
imp 53033 89
imp 53034 621
imp 597 53035
all 53036
all 53037
imp 53038 89
imp 593 53039
imp 53040 89
imp 53041 89
all 53042
imp 53043 89
imp 365 53044
imp 586 53045
imp 579 53046
all 53047
all 53048
spec 637 5 5378
spec 53049 127 53050
spec 53027 17 53051
spec 52989 1 53052
mp 445 53053 5378
= 8 605
imp 53055 89
all 53056
imp 53057 89
imp 53058 2685
imp 330 53059
spec 53060 1 5378
mp 330 53061 5378
= 143 598
imp 53063 89
all 53064
imp 53065 89
imp 27143 123
imp 42013 53067
spec 140 1 5378
spec 139 127 53069
spec 53068 450 53070
mp 449 53071 5378
mp 53066 53072 5378
mp 42739 53062 53073
intro 53074
intro 53075
gen 53076
mp 457 53054 53077
= 2797 142
imp 53079 89
all 53080
imp 53081 89
imp 34225 123
imp 50965 53083
spec 139 598 53069
spec 53084 127 53085
* 647 605
s 53087
= 7 53088
imp 53089 89
all 53090
imp 53091 89
* 1 53088
+ 53093 5
= 776 53094
imp 53095 89
all 53096
imp 53097 89
imp 53098 89
imp 53092 53099
imp 53100 89
= 8 776
imp 53102 89
all 53103
imp 53104 89
imp 53101 53105
= 8 809
imp 53107 89
all 53108
imp 53109 89
imp 818 53110
all 53111
= 8 1418
imp 53113 89
all 53114
imp 53115 89
imp 52209 53116
all 53117
all 53118
spec 642 598 5378
spec 53119 450 53120
spec 53112 17 53121
spec 53106 1 53122
mp 50764 53123 5378
mp 53058 53086 53124
mp 53082 53125 5378
mp 449 53078 53126
imp 50848 52976
imp 34703 53128
all 53129
all 53130
imp 53131 89
all 53132
imp 53133 89
spec 53132 1 5378
imp 29310 89
= 598 52322
imp 53137 89
all 53138
imp 53139 89
imp 53140 89
imp 52321 53141
imp 53142 89
= 142 52322
imp 53144 89
all 53145
imp 53146 89
imp 53147 89
imp 52321 53148
imp 53149 89
imp 53143 53150
imp 4276 53151
= 450 50818
imp 53153 89
all 53154
imp 53155 89
imp 53156 89
imp 50816 53157
imp 53158 89
imp 53006 53159
imp 1207 53160
all 53161
spec 53162 5 5378
spec 53152 1 53163
mp 769 53164 5378
* 384 1418
s 53166
= 7 53167
imp 53168 89
all 53169
imp 53170 89
* 1 53167
+ 53172 5
= 1527 53173
imp 53174 89
all 53175
imp 53176 89
imp 53177 89
imp 53171 53178
imp 53179 89
imp 53180 53143
imp 4276 53181
imp 50872 53006
imp 1207 53183
all 53184
spec 53185 5 5378
spec 53182 1 53186
mp 769 53187 5378
mp 50825 53188 5378
mp 52720 53165 53189
intro 53190
spec 50967 450 50968
spec 50413 450 50414
mp 863 53193 5378
mp 42018 53192 53194
mp 53136 53195 5378
mp 769 53191 53196
mp 52625 5378 53197
intro 53198
* 6 776
s 53200
= 184 53201
imp 53202 89
all 53203
imp 53204 89
* 1 53201
+ 53206 17
= 142 53207
imp 53208 89
all 53209
imp 53210 89
imp 53211 89
imp 53205 53212
imp 53213 89
subst 1118 5 450 5378 17429
* 859 809
s 53216
= 7 53217
imp 53218 89
all 53219
imp 53220 89
* 1 53217
+ 53222 5
= 1418 53223
imp 53224 89
all 53225
imp 53226 89
imp 53227 89
imp 53221 53228
imp 53229 89
* 1404 776
s 53231
= 7 53232
imp 53233 89
all 53234
imp 53235 89
* 1 53232
+ 53237 5
= 142 53238
imp 53239 89
all 53240
imp 53241 89
imp 53242 89
imp 53236 53243
imp 53244 89
= 648 53217
imp 53246 89
all 53247
imp 53248 89
+ 53222 142
= 1418 53250
imp 53251 89
all 53252
imp 53253 89
imp 53254 89
imp 53249 53255
imp 53256 89
* 1404 1418
s 53258
= 1428 53259
imp 53260 89
all 53261
imp 53262 89
* 1 53259
+ 53264 450
= 1527 53265
imp 53266 89
all 53267
imp 53268 89
imp 53269 89
imp 53263 53270
imp 53271 89
= 7 53259
imp 53273 89
all 53274
imp 53275 89
+ 53264 5
= 1527 53277
imp 53278 89
all 53279
imp 53280 89
imp 53281 89
imp 53276 53282
imp 53283 89
imp 53284 19782
imp 53272 53285
= 184 17077
imp 53287 89
all 53288
imp 53289 89
+ 17082 17
= 1466 53291
imp 53292 89
all 53293
imp 53294 89
imp 53295 89
imp 53290 53296
imp 53297 89
= 7 17077
imp 53299 89
all 53300
imp 53301 89
+ 17082 5
= 1466 53303
imp 53304 89
all 53305
imp 53306 89
imp 53307 89
imp 53302 53308
imp 53309 89
imp 53310 119
imp 53298 53311
all 53312
* 384 1466
s 53314
= 184 53315
imp 53316 89
all 53317
imp 53318 89
* 1 53315
+ 53320 17
= 1429 53321
imp 53322 89
all 53323
imp 53324 89
imp 53325 89
imp 53319 53326
imp 53327 89
= 7 53315
imp 53329 89
all 53330
imp 53331 89
+ 53320 5
= 1429 53333
imp 53334 89
all 53335
imp 53336 89
imp 53337 89
imp 53332 53338
imp 53339 89
imp 53340 119
imp 53328 53341
all 53342
all 53343
= 1458 548
imp 53345 89
all 53346
imp 53347 89
imp 53348 89
imp 546 53349
imp 53350 89
= 1458 703
imp 53352 89
all 53353
imp 53354 89
imp 53355 89
imp 702 53356
imp 53357 89
imp 53358 119
imp 53351 53359
all 53360
all 53361
all 53362
spec 716 809 5378
spec 53363 776 53364
spec 53344 450 53365
spec 53313 127 53366
spec 53286 1 53367
mp 53257 53368 5378
mp 53230 53369 5378
subst 53245 127 1 53370 5378
intro 53371
* 6 1418
s 53373
= 184 53374
imp 53375 89
all 53376
imp 53377 89
* 1 53374
+ 53379 17
= 1527 53380
imp 53381 89
all 53382
imp 53383 89
imp 53384 89
imp 53378 53385
imp 53386 89
subst 3067 450 5 53215 48973
subst 53387 5 450 53388 5378
mp 53230 53372 53389
subst 53214 450 5 53215 53390
mp 52625 5378 53391
intro 53392
mp 53136 53199 53393
intro 53394
dne 53395
intro 53396
intro 53397
gen 53398
gen 53399
mp 52920 53135 53400
intro 53401
intro 53402
mp 52942 5378 5378
intro 53404
intro 53405
mp 52944 5378 53406
intro 53407
dne 53408
mp 52942 53403 53409
intro 53410
mp 52938 5378 5378
intro 53412
intro 53413
mp 52944 5378 53414
intro 53415
dne 53416
mp 52938 53411 53417
intro 53418
mp 52945 53419 5378
mp 53134 5378 53420
intro 53421
gen 53422
mp 52947 53127 53423
intro 53424
dne 53425
mp 52923 5378 53426
intro 53427
gen 53428
mp 52899 52916 53429
intro 53430
dne 53431
mp 52897 5378 53432
intro 53433
gen 53434
mp 52842 52886 53435
intro 53436
dne 53437
intro 53438
= 25 183
imp 53440 89
all 53441
imp 53442 89
imp 201 123
imp 53443 53444
spec 139 208 53069
spec 53445 17 53446
spec 117 1 5378
mp 117 53447 53448
mp 509 53449 5378
mp 365 53439 53450
intro 53451
intro 53452
gen 53453
mp 52861 52885 53454
mp 52845 52848 53455
intro 53456
intro 53457
intro 53458
gen 53459
gen 53460
gen 53461
gen 53462
mp 750 52836 53463
intro 53464
+ 556 5
= 53466 450
imp 53467 89
all 53468
imp 53469 89
imp 53470 89
imp 702 53471
imp 53472 89
+ 556 17
= 53474 450
imp 53475 89
all 53476
imp 53477 89
imp 53478 89
imp 546 53479
imp 53480 89
= 751 52925
imp 53482 89
all 53483
imp 53484 89
* 52925 1
+ 53486 127
= 53487 598
imp 53488 89
all 53489
imp 53490 89
imp 53491 89
imp 53485 53492
imp 53493 89
= 7 52925
imp 53495 89
all 53496
imp 53497 89
+ 53486 5
= 53499 598
imp 53500 89
all 53501
imp 53502 89
imp 53503 89
imp 53498 53504
imp 53505 89
imp 53506 2592
imp 53494 53507
* 4964 1
+ 53509 17
= 53510 605
imp 53511 89
all 53512
imp 53513 89
imp 53514 89
imp 52954 53515
imp 53516 89
+ 53509 5
= 53518 605
imp 53519 89
all 53520
imp 53521 89
imp 53522 89
imp 4968 53523
imp 53524 89
imp 53525 119
imp 53517 53526
all 53527
= 673 776
imp 53529 89
all 53530
imp 53531 89
imp 53532 89
imp 672 53533
imp 53534 89
= 390 776
imp 53536 89
all 53537
imp 53538 89
imp 53539 89
imp 388 53540
imp 53541 89
imp 53542 119
imp 53535 53543
all 53544
all 53545
spec 692 142 5378
spec 53546 267 53547
spec 53528 5 53548
spec 53508 1 53549
+ 52930 5
= 598 53551
imp 53552 89
all 53553
imp 53554 89
imp 53555 89
imp 53498 53556
imp 53557 89
imp 53558 53506
* 600 1
+ 53560 5
= 53561 605
imp 53562 89
all 53563
imp 53564 89
imp 53565 89
imp 604 53566
imp 53567 89
imp 614 53568
all 53569
= 776 274
imp 53571 89
all 53572
imp 53573 89
imp 53574 89
imp 272 53575
imp 53576 89
= 404 776
imp 53578 89
all 53579
imp 53580 89
imp 53581 89
imp 272 53582
imp 53583 89
imp 53577 53584
all 53585
all 53586
spec 697 142 5378
spec 53587 127 53588
spec 53570 17 53589
spec 53559 5 53590
mp 555 53591 5378
mp 53481 53550 53592
spec 53559 1 53590
mp 710 53594 5378
mp 53473 53593 53595
intro 53596
intro 53597
gen 53598
gen 53599
gen 53600
gen 53601
gen 53602
mp 717 53465 53603
intro 53604
mp 272 5378 5378
intro 53606
intro 53607
mp 280 5378 53608
intro 53609
dne 53610
mp 272 5378 53611
mp 278 5378 5378
intro 53613
intro 53614
mp 280 5378 53615
intro 53616
dne 53617
spec 53476 1 5378
* 514 5
+ 53620 17
= 53621 1
subst 3381 142 274 5378 15794
= 53621 42
= 556 547
spec 66 268 5378
spec 53625 1 53626
refl 404
law 53628
subst 53624 403 273 53627 53629
subst 53622 274 142 53623 53630
mp 405 53619 53631
intro 53632
mp 53478 5378 53633
intro 53634
gen 53635
mp 277 53618 53636
intro 53637
dne 53638
mp 408 53612 53639
intro 53640
intro 53641
gen 53642
gen 53643
gen 53644
gen 53645
mp 698 53605 53646
intro 53647
imp 659 89
all 53649
+ 654 17
= 655 53651
= 26810 3878
imp 53653 27896
spec 42857 17 42858
spec 53654 654 53655
+ 47510 142
= 53657 1
+ 49259 127
+ 47510 127
= 53659 53660
= 751 649
imp 53662 89
all 53663
imp 53664 89
= 648 859
imp 53666 89
all 53667
imp 53668 89
+ 1048 127
= 53670 598
+ 49259 142
= 53672 598
imp 53673 219
imp 53671 53674
imp 53669 53675
= 1428 1404
imp 53677 89
all 53678
imp 53679 89
+ 1211 142
= 53681 605
* 859 1
+ 53683 450
= 53684 605
imp 53685 219
imp 53682 53686
imp 53680 53687
all 53688
= 5058 1570
imp 53690 89
all 53691
imp 53692 89
+ 1761 450
= 53694 776
* 1404 1
+ 53696 17
= 53697 776
imp 53698 219
imp 53695 53699
imp 53693 53700
all 53701
all 53702
= 648 1535
imp 53704 89
all 53705
imp 53706 89
+ 1571 127
= 53708 809
* 1570 1
+ 53710 17
= 53711 809
imp 53712 219
imp 53709 53713
imp 53707 53714
all 53715
all 53716
all 53717
all 42788
spec 667 450 5378
spec 53719 142 53720
spec 53718 17 53721
spec 53703 127 53722
spec 53689 1 53723
spec 53676 5 53724
mp 53665 53725 5378
mp 659 53726 5378
mp 656 53727 5378
mp 123 26026 53728
= 1428 859
imp 53730 89
all 53731
imp 53732 89
= 53657 598
= 53659 598
imp 53735 365
imp 53734 53736
imp 53733 53737
= 5058 1404
imp 53739 89
all 53740
imp 53741 89
+ 1211 450
= 53743 605
+ 53683 142
= 53745 605
imp 53746 219
imp 53744 53747
imp 53742 53748
all 53749
= 1405 1570
imp 53751 89
all 53752
imp 53753 89
+ 1761 598
= 53755 776
imp 53756 53699
imp 53754 53757
all 53758
all 53759
spec 53718 127 53721
spec 53760 17 53761
spec 53750 5 53762
spec 53738 1 53763
mp 653 53764 5378
mp 656 53765 5378
mp 659 53766 5378
mp 219 53729 53767
subst 1118 5 1 53768 17429
subst 4088 1 5 53769 16211
refl 53651
law 53771
subst 53661 5 1 53770 53772
= 1 53670
refl 658
law 53775
subst 53774 658 450 5378 53776
subst 19437 658 53651 53773 53777
subst 53658 450 53651 53778 5378
mp 53652 53656 53779
mp 27871 5378 53780
intro 53781
gen 53782
mp 53650 5378 53783
intro 53784
dne 53785
mp 37 5378 53786
intro 53787
gen 53788
mp 676 5378 53789
intro 53790
dne 53791
intro 53792
mp 684 5378 5378
intro 53794
intro 53795
mp 686 5378 53796
intro 53797
dne 53798
mp 684 53793 53799
intro 53800
mp 388 5378 5378
intro 53802
intro 53803
mp 686 5378 53804
intro 53805
dne 53806
mp 388 53801 53807
intro 53808
mp 687 53809 5378
intro 53810
mp 677 5378 5378
intro 53812
intro 53813
mp 679 5378 53814
intro 53815
dne 53816
mp 677 53811 53817
intro 53818
intro 44849
intro 53820
mp 679 5378 53821
intro 53822
dne 53823
mp 672 53819 53824
intro 53825
mp 680 53826 5378
intro 53827
intro 53828
gen 53829
gen 53830
gen 53831
gen 53832
mp 693 53648 53833
intro 53834
s 53657
+ 53836 1
= 53837 53657
imp 53838 89
all 53839
imp 53840 89
spec 196 655 5378
+ 53670 1
= 53843 53657
imp 53844 89
all 53845
imp 53846 89
= 53837 53670
imp 53848 89
all 53849
imp 53850 89
+ 47853 450
s 53852
+ 53853 1
+ 51567 142
= 53854 53855
imp 53856 89
all 53857
imp 53858 89
+ 53855 1
= 53860 5
imp 53861 89
all 53862
imp 53863 89
= 53854 5
imp 53865 89
all 53866
imp 53867 89
imp 53864 53868
imp 53859 53869
* 1404 142
+ 53871 598
s 53872
+ 53873 1
= 53874 17
imp 53875 89
all 53876
imp 53877 89
= 53874 5
imp 53879 89
all 53880
imp 53881 89
imp 123 53882
imp 53878 53883
all 53884
s 655
spec 140 53886 5378
spec 53885 658 53887
spec 53870 655 53888
+ 47510 649
+ 53890 1
= 53891 53670
imp 53892 89
all 53893
imp 53894 89
= 53837 53890
imp 53896 89
all 53897
imp 53898 89
+ 47853 859
= 53854 53900
imp 53901 89
all 53902
imp 53903 89
+ 53900 1
= 53905 5
imp 53906 89
all 53907
imp 53908 89
imp 53909 53868
imp 53904 53910
+ 654 647
spec 53885 53912 53887
spec 53911 658 53913
+ 47510 647
+ 53915 1
= 53916 53890
imp 53917 89
all 53918
imp 53919 89
= 53837 53915
imp 53921 89
all 53922
imp 53923 89
+ 47853 649
= 53854 53925
imp 53926 89
all 53927
imp 53928 89
+ 53925 1
= 53930 5
imp 53931 89
all 53932
imp 53933 89
imp 53934 53868
imp 53929 53935
+ 654 384
spec 53885 53937 53887
spec 53936 53912 53938
= 53886 53937
= 53836 1
imp 53941 53868
spec 125 53886 5378
spec 53942 53937 53943
= 1 53915
addS 654 127
law 53946
refl 53937
law 53948
subst 53945 53937 53886 53947 53949
mp 53940 53944 53950
mp 53924 53939 53951
+ 47510 1
= 53953 47510
imp 53954 89
all 53955
imp 53956 89
+ 47853 1
= 53958 47853
imp 53959 89
all 53960
imp 53961 89
+ 47853 5
= 53930 53963
imp 53964 89
all 53965
imp 53966 89
imp 27196 53967
imp 53962 53968
+ 53871 1
= 53970 53871
imp 53971 89
all 53972
imp 53973 89
+ 53871 17
+ 53975 1
+ 53871 5
= 53976 53977
imp 53978 89
all 53979
imp 53980 89
imp 123 53981
imp 53974 53982
all 53983
+ 51133 1
= 53985 127
imp 53986 89
all 53987
imp 53988 89
+ 51133 17
+ 53990 1
= 53991 150
imp 53992 89
all 53993
imp 53994 89
imp 123 53995
imp 53989 53996
all 53997
all 53998
spec 159 654 5378
spec 53999 654 54000
spec 53984 384 54001
spec 53969 647 54002
spec 107 654 5378
mp 53957 54003 54004
mp 653 54005 5378
mp 53920 53952 54006
mp 53899 53914 54007
+ 1048 1
= 54009 53670
imp 54010 89
all 54011
imp 54012 89
= 53891 1048
imp 54014 89
all 54015
imp 54016 89
= 53905 51567
imp 54018 89
all 54019
imp 54020 89
= 51568 5
imp 54022 89
all 54023
imp 54024 89
imp 54025 53909
imp 54021 54026
+ 53871 1404
+ 54028 1
= 54029 17
imp 54030 89
all 54031
imp 54032 89
= 54029 5
imp 54034 89
all 54035
imp 54036 89
imp 123 54037
imp 54033 54038
all 54039
spec 140 53912 5378
spec 54040 657 54041
spec 54027 658 54042
* 649 183
+ 54044 1
= 54045 1048
imp 54046 89
all 54047
imp 54048 89
= 53891 54044
imp 54050 89
all 54051
imp 54052 89
* 859 384
= 53905 54054
imp 54055 89
all 54056
imp 54057 89
+ 54054 1
= 54059 5
imp 54060 89
all 54061
imp 54062 89
imp 54063 53909
imp 54058 54064
* 647 6
spec 54040 54066 54041
spec 54065 657 54067
= 53912 54066
= 53890 1
imp 54070 53909
spec 125 53912 5378
spec 54071 54066 54072
= 1 54044
mulS 647 5
law 54075
refl 54066
law 54077
subst 54074 54066 53912 54076 54078
mp 54069 54073 54079
mp 54053 54068 54080
= 54059 1211
imp 54082 89
all 54083
imp 54084 89
imp 36072 54085
imp 35270 54086
= 1405 1404
imp 54088 89
all 54089
imp 54090 89
= 51576 1761
imp 54092 89
all 54093
imp 54094 89
imp 123 54095
imp 54091 54096
all 54097
* 1570 17
+ 54099 1
= 54100 163
imp 54101 89
all 54102
imp 54103 89
imp 123 54104
imp 27168 54105
all 54106
all 54107
spec 172 647 5378
spec 54108 647 54109
spec 54098 6 54110
spec 54087 1 54111
mp 35266 54112 35291
mp 201 54113 5378
mp 54049 54081 54114
mp 54017 54043 54115
= 658 658
spec 54011 17 5378
mp 54117 54118 53776
intro 54119
mp 54013 54116 54120
mp 53895 54008 54121
mp 53851 53889 54122
= 658 655
= 53670 1
imp 54125 53864
spec 125 658 5378
spec 54126 655 54127
= 1 53657
refl 655
law 54130
subst 54129 655 450 5378 54131
subst 54125 450 655 54132 5378
mp 54124 54128 54133
mp 53847 54123 54134
mp 53841 53842 54135
intro 54136
imp 219 89
spec 645 1 5378
spec 644 5 54139
mp 54138 54140 5378
mp 201 54137 54141
intro 54142
dne 54143
intro 54144
intro 54145
intro 54146
gen 54147
gen 54148
gen 54149
gen 54150
gen 54151
gen 54152
mp 668 53835 54153
intro 54154
imp 4088 89
spec 225 1 5378
spec 224 5 54157
mp 219 54158 44558
imp 2592 136
spec 125 5 5378
spec 54160 1 54161
subst 4088 1 5 5378 16211
mp 119 54162 54163
mp 123 5378 54164
intro 54165
mp 54156 54159 54166
intro 54167
gen 54168
gen 54169
mp 646 54155 54170
intro 54171
+ 5 273
= 54173 142
spec 42011 273 5378
* 5 514
+ 17 54176
= 54177 1
spec 30723 273 30724
subst 54178 274 142 53623 54179
mp 54174 54175 54180
intro 54181
mp 42013 5378 54182
intro 54183
gen 54184
mp 277 53618 54185
intro 54186
dne 54187
intro 54188
gen 54189
gen 54190
gen 54191
gen 54192
mp 643 54172 54193
intro 54194
s 42812
* 54196 1
* 52925 17
s 54198
= 54197 54199
imp 54200 89
all 54201
imp 54202 89
imp 2545 54203
all 54204
imp 54205 89
all 54206
imp 219 454
imp 330 54208
all 54209
* 6 598
s 54211
* 54212 1
* 50751 17
s 54214
= 54213 54215
imp 54216 89
all 54217
imp 54218 89
imp 509 54219
all 54220
imp 54221 89
all 54222
imp 54223 89
imp 54210 54224
imp 445 54225
spec 528 17 5378
spec 54226 5 54227
mp 579 54228 5378
mp 586 54229 5378
+ 52930 127
= 5 54231
imp 54232 89
all 54233
imp 54234 89
imp 54235 89
imp 53485 54236
imp 54237 89
imp 785 52625
imp 769 54239
all 54240
all 54241
imp 54242 89
imp 54238 54243
imp 54244 89
imp 54245 89
all 54246
imp 54247 89
s 53620
* 513 450
+ 54250 17
* 54249 54251
+ 450 54252
= 54253 548
imp 54254 89
all 54255
imp 54256 89
imp 54257 89
imp 546 54258
imp 54259 89
* 4964 127
s 54261
* 4963 605
+ 54263 142
* 54262 54264
+ 605 54265
= 54266 607
imp 54267 89
all 54268
imp 54269 89
imp 54270 89
imp 604 54271
imp 54272 89
imp 614 54273
imp 597 54274
all 54275
all 54276
imp 54277 89
imp 54260 54278
imp 54279 89
s 403
* 267 142
+ 54282 5
* 54281 54283
+ 142 54284
spec 54246 54285 5378
= 25 513
imp 54287 89
all 54288
imp 54289 89
imp 136 50412
spec 190 5 5378
spec 54291 267 54292
= 143 513
imp 54294 89
all 54295
imp 54296 89
imp 27143 136
imp 42731 54298
imp 123 721
imp 2101 54300
all 54301
spec 140 5 5378
spec 54302 127 54303
spec 54299 267 54304
mp 41927 54305 5378
+ 50654 1
= 54307 513
imp 54308 89
all 54309
imp 54310 89
= 143 50654
imp 54312 89
all 54313
imp 54314 89
= 1620 4811
imp 54316 89
all 54317
imp 54318 89
+ 4811 1
= 54320 5
imp 54321 89
all 54322
imp 54323 89
imp 54324 27143
imp 54319 54325
spec 27209 4829 27210
spec 54326 267 54327
= 127 4829
spec 44430 4829 44431
= 1 50654
spec 56 127 5378
refl 4829
law 54333
subst 54331 4829 127 54332 54334
mp 54329 54330 54335
mp 54315 54328 54336
= 143 142
imp 54338 89
all 54339
imp 54340 89
= 54320 654
imp 54342 89
all 54343
imp 54344 89
imp 27143 54345
imp 39303 54346
+ 36448 1
= 54348 1048
imp 54349 89
all 54350
imp 54351 89
imp 123 54352
imp 35352 54353
all 54354
= 54348 163
imp 54356 89
all 54357
imp 54358 89
imp 123 54359
imp 579 54360
all 54361
all 54362
spec 172 51 5378
spec 54363 183 54364
spec 54355 127 54365
spec 54347 127 54366
mp 39299 54367 39312
spec 107 127 5378
mp 54341 54368 54369
mp 54311 54337 54370
mp 54297 54306 54371
mp 54290 54293 54372
mp 546 5378 54373
* 1 54283
+ 54375 142
* 54376 268
+ 54377 5
= 54285 54378
spec 54255 54376 5378
s 556
* 54381 54251
+ 450 54382
* 1 54251
+ 54384 450
* 54385 514
+ 54386 17
= 54383 54387
s 53486
* 52924 598
+ 54390 5
* 54389 54391
+ 598 54392
* 1 54391
+ 54394 598
* 54395 52925
+ 54396 5
= 54393 54397
all 54398
s 53509
* 4963 17
+ 54401 5
* 54400 54402
+ 17 54403
* 1 54402
+ 54405 17
* 54406 4964
+ 54407 5
= 54404 54408
all 54409
all 54410
spec 541 267 5378
spec 54411 142 54412
spec 54399 5 54413
spec 54388 1 54414
mp 54379 54380 54415
intro 54416
mp 54257 54374 54417
intro 54418
mp 54260 5378 54419
= 53560 54265
imp 54421 89
all 54422
imp 54423 89
* 52184 1
= 54425 5
imp 54426 89
all 54427
imp 54428 89
= 16250 52221
imp 54430 89
all 54431
imp 54432 89
imp 54433 89
imp 52220 54434
imp 54435 89
imp 54429 54436
imp 52228 54437
+ 54390 127
* 54199 54439
= 184 52230
imp 54441 89
all 54442
imp 54443 89
+ 52235 17
= 809 54445
imp 54446 89
all 54447
imp 54448 89
imp 54449 89
imp 54444 54450
imp 54451 89
* 52230 1
= 54453 5
imp 54454 89
all 54455
imp 54456 89
= 27105 54445
imp 54458 89
all 54459
imp 54460 89
imp 54461 89
imp 54444 54462
imp 54463 89
imp 54457 54464
imp 54452 54465
all 54466
= 184 52728
imp 54468 89
all 54469
imp 54470 89
+ 52733 17
= 1418 54472
imp 54473 89
all 54474
imp 54475 89
imp 54476 89
imp 54471 54477
imp 54478 89
* 52728 1
= 54480 5
imp 54481 89
all 54482
imp 54483 89
= 27157 54472
imp 54485 89
all 54486
imp 54487 89
imp 54488 89
imp 54471 54489
imp 54490 89
imp 54484 54491
imp 54479 54492
all 54493
all 54494
= 1527 548
imp 54496 89
all 54497
imp 54498 89
imp 54499 89
imp 546 54500
imp 54501 89
+ 1527 5
= 54503 548
imp 54504 89
all 54505
imp 54506 89
imp 54507 89
imp 546 54508
imp 54509 89
imp 560 54510
imp 54502 54511
all 54512
all 54513
all 54514
spec 574 598 5378
spec 54515 450 54516
spec 54495 5 54517
spec 54467 1 54518
spec 54438 54440 54519
mp 614 54520 5378
= 53560 54262
imp 54522 89
all 54523
imp 54524 89
* 859 605
s 54526
* 54527 142
s 54528
= 54425 54529
imp 54530 89
all 54531
imp 54532 89
* 54529 5
= 54425 54534
imp 54535 89
all 54536
imp 54537 89
imp 54533 54538
= 54453 17
imp 54540 89
all 54541
imp 54542 89
= 54453 69
imp 54544 89
all 54545
imp 54546 89
imp 54543 54547
all 54548
spec 350 54196 5378
spec 54549 54199 54550
spec 54539 54439 54551
* 6 605
s 54553
* 54554 1
= 54555 54529
imp 54556 89
all 54557
imp 54558 89
imp 27890 54559
spec 54560 5 5378
mp 597 54561 5378
mp 54525 54552 54562
mp 54424 54521 54563
intro 54564
intro 54565
gen 54566
gen 54567
mp 54277 54420 54568
intro 54569
mp 54280 54286 54570
intro 54571
mp 54248 5378 54572
intro 54573
gen 54574
mp 54207 54230 54575
intro 54576
dne 54577
intro 54578
intro 54579
intro 54580
gen 54581
gen 54582
gen 54583
gen 54584
mp 638 54195 54585
intro 54586
mp 546 5378 5378
intro 54588
intro 54589
mp 554 5378 54590
intro 54591
dne 54592
mp 546 5378 54593
mp 552 5378 5378
intro 54595
intro 54596
mp 554 5378 54597
intro 54598
dne 54599
= 32950 54231
imp 54601 89
all 54602
imp 54603 89
= 53486 17
imp 54605 89
all 54606
+ 4969 142
= 26257 54608
imp 54609 89
all 54610
imp 54611 89
* 8 52925
+ 54613 127
= 32950 54614
spec 54610 8 5378
* 18 4964
+ 54617 142
= 3878 54618
* 5 52925
+ 54620 127
subst 2788 598 54621 5378 48934
* 17 4964
+ 54623 142
+ 54624 1
= 54625 54618
* 4964 5
= 1 54627
refl 53486
law 54629
subst 54628 53486 17 5378 54630
subst 1238 17 53486 54631 15782
+ 54624 54627
= 54633 1
* 1 41632
* 5 41632
+ 905 127
+ 54636 54637
+ 5 54638
+ 34757 54639
+ 54635 54640
+ 1 54641
= 1 54618
= 54618 1
+ 54636 905
+ 5 54645
+ 34757 54646
+ 54635 54647
+ 1 54648
+ 54649 127
* 5 26711
* 17 26711
+ 54652 32660
+ 17 54653
+ 1851 54654
+ 54651 54655
+ 5 54656
+ 54657 142
= 54658 1
+ 54648 127
+ 1 54660
+ 54656 142
+ 5 54662
= 54663 8
= 54662 1
+ 54647 127
+ 54635 54666
+ 54655 142
+ 54651 54668
+ 54651 1
= 54669 54670
= 54668 1
+ 54646 127
+ 34757 54673
+ 54654 142
+ 1851 54675
+ 1851 1
= 54676 54677
= 54675 1
+ 54645 127
+ 5 54680
+ 54653 142
+ 17 54682
= 54683 25
+ 54653 1
+ 32660 1
+ 54652 54686
= 54685 54687
* 127 26720
+ 54689 5
+ 54690 1
+ 54689 8
= 54691 54692
all 54693
spec 23 54636 5378
spec 54694 905 54695
spec 54688 127 54696
refl 54681
law 54698
subst 54684 54680 54638 54697 54699
+ 54654 1
+ 17 54685
= 54701 54702
spec 30752 54645 30753
spec 54703 127 54704
subst 54679 54681 54639 54700 54705
refl 54674
law 54707
subst 54678 54673 54639 54706 54708
+ 54655 1
+ 1851 54701
= 54710 54711
+ 43632 5
+ 54713 1
+ 43632 8
= 54714 54715
all 54716
spec 23 34757 5378
spec 54717 54646 54718
spec 54712 127 54719
subst 54672 54674 54640 54709 54720
refl 54667
law 54722
subst 54671 54666 54640 54721 54723
+ 54656 1
+ 54651 54710
= 54725 54726
* 17 26720
+ 54728 5
+ 54729 1
+ 54728 8
= 54730 54731
all 54732
spec 23 54635 5378
spec 54733 54647 54734
spec 54727 127 54735
subst 54665 54667 54641 54724 54736
refl 54661
law 54738
subst 54664 54660 54641 54737 54739
+ 54657 1
+ 5 54725
= 54741 54742
spec 22 54648 30689
spec 54743 127 54744
subst 54659 54661 54642 54740 54745
= 54618 26810
= 54617 1
+ 41632 450
+ 51 54749
* 13 54750
+ 26711 598
+ 51 54752
* 30658 54753
= 54754 1
+ 54635 34757
+ 1 54756
+ 54757 54646
+ 54651 1851
+ 5 54759
+ 54760 54654
= 54761 1
+ 54756 54646
+ 1 54763
+ 54759 54654
+ 5 54765
= 54766 8
+ 54759 1
+ 54651 54677
= 54768 54769
spec 54733 34757 54734
spec 54770 54646 54771
refl 54764
law 54773
subst 54767 54763 54648 54772 54774
+ 54760 1
+ 5 54768
= 54776 54777
spec 22 54756 30689
spec 54778 54646 54779
subst 54762 54764 54649 54775 54780
* 1 54750
* 5 54750
+ 54782 54783
* 5 54753
* 17 54753
+ 54785 54786
= 54787 1
+ 54757 54783
+ 54760 54786
= 54790 54776
= 54786 1
* 5 51
* 5 54749
+ 54793 54794
* 17 54752
+ 32724 54796
= 54797 1
+ 5 54794
+ 17 54796
= 54800 25
+ 26711 1
* 17 54802
+ 54652 70
= 54803 54804
* 127 8
+ 163 339
= 54806 54807
all 54808
spec 74 5 5378
spec 54809 41632 54810
spec 54805 450 54811
refl 54799
law 54813
subst 54801 54794 54645 54812 54814
+ 1 54796
= 54797 54816
refl 54795
law 54818
subst 54817 54793 5 46762 54819
subst 54798 54799 54646 54815 54820
* 17 317
+ 32724 70
= 54822 54823
spec 54809 51 54810
spec 54824 54749 54825
subst 54792 54795 54646 54821 54826
refl 54789
law 54828
subst 54791 54783 54646 54827 54829
+ 1 54786
= 54787 54831
= 54785 1
* 1 54749
+ 52 54834
* 5 54752
+ 54793 54836
= 54837 1
+ 1 54834
+ 5 54836
= 54840 8
* 5 54802
+ 54651 59
= 54842 54843
spec 74 1 5378
spec 73 41632 54845
spec 54844 450 54846
refl 54839
law 54848
subst 54841 54834 54756 54847 54849
+ 1 54836
= 54837 54851
spec 53 1 5378
refl 54835
law 54854
subst 54852 52 1 54853 54855
subst 54838 54839 54757 54850 54856
* 5 317
+ 54793 59
= 54858 54859
spec 73 51 54845
spec 54860 54749 54861
subst 54833 54835 54757 54857 54862
refl 54784
law 54864
subst 54832 54782 54757 54863 54865
subst 54788 54789 54758 54830 54866
* 30658 1
+ 59 70
= 54868 54869
spec 80 1 5378
spec 79 5 54871
spec 54870 54750 54872
subst 54755 54784 54758 54867 54873
subst 54755 54758 54649 54781 54874
* 13 52925
* 30658 4964
= 54877 54868
= 4964 1
+ 54749 51
+ 54752 51
= 54881 1
+ 41632 30656
+ 26711 317
+ 51 54802
= 54884 54885
+ 26720 8
+ 5 26748
= 54887 54888
all 54889
spec 34 41632 5378
spec 54890 51 54891
spec 54886 450 54892
+ 41632 30698
+ 26711 27580
= 54895 54802
refl 54894
law 54897
subst 54896 30698 30656 30699 54898
+ 54752 1
+ 26711 1412
= 54900 54901
+ 26720 5
+ 54903 1
= 54904 54887
all 54905
spec 23 41632 5378
spec 54906 450 54907
spec 54902 51 54908
subst 54882 54894 54883 54899 54909
subst 54882 54883 54750 54893 54910
s 54749
= 1 54881
+ 54749 0
s 54914
+ 54752 0
s 54916
= 54917 208
add0 54749
law 54919
refl 54915
law 54921
subst 54918 54914 54749 54920 54922
addS 54749 0
law 54924
subst 54882 54915 54912 54923 54925
refl 54880
law 54927
subst 54913 54880 54912 54926 54928
= 4964 208
= 4963 1
* 32102 450
* 30656 598
= 54933 1
+ 450 41632
spec 26932 41632 26933
+ 4811 41632
+ 32752 26711
+ 1 26711
= 54938 54939
spec 56 450 5378
refl 54937
law 54942
subst 54940 4811 450 54941 54943
* 30656 1
+ 55 2063
= 54945 54946
spec 32791 142 32792
spec 54947 450 54948
subst 54934 54937 54935 54944 54949
subst 54934 54935 54749 54936 54950
= 4963 33754
refl 52924
law 54953
subst 54952 647 32102 35983 54954
subst 54931 54932 54749 54951 54955
refl 52925
law 54957
subst 54930 52924 54749 54956 54958
subst 54879 54912 54880 54929 54959
subst 54879 54880 54750 54911 54960
refl 54876
law 54962
subst 54878 52925 54750 54961 54963
= 54617 4969
refl 54613
law 54966
subst 54965 8 13 30725 54967
subst 54748 54876 54751 54964 54968
subst 54748 54751 54649 54875 54969
refl 54614
law 54971
subst 54747 54613 54649 54970 54972
subst 54644 54650 54642 54746 54973
subst 54643 54614 54642 54974 54972
+ 54639 54757
+ 32660 142
+ 54652 54977
+ 17 54978
+ 54979 54760
= 54980 1
+ 34757 54638
+ 54635 54982
+ 1 54983
+ 5 54984
+ 1851 54978
+ 54651 54986
+ 5 54987
+ 17 54988
= 54989 1
+ 5 54983
+ 1 54991
+ 17 54987
+ 5 54993
= 54994 8
= 54993 1
+ 5 54982
+ 54635 54997
+ 17 54986
+ 54651 54999
= 55000 54670
+ 17 54677
+ 1851 25
= 55002 55003
spec 30680 34757 30681
spec 55004 54638 55005
refl 54998
law 55007
subst 55001 54997 54640 55006 55008
+ 17 54670
+ 54651 25
= 55010 55011
spec 30680 54635 30681
spec 55012 54982 55013
subst 54996 54998 54641 55009 55014
refl 54992
law 55016
subst 54995 54991 54641 55015 55017
spec 32 54983 30772
subst 54990 54992 54642 55018 55019
+ 54638 54757
+ 5 55021
+ 54978 54760
+ 17 55023
= 55024 25
= 55023 1
+ 34757 54637
+ 54635 55027
+ 1 55028
+ 54636 55029
+ 1851 54977
+ 54651 55031
+ 5 55032
+ 54652 55033
= 55034 1
+ 54636 55028
+ 1 55036
+ 54652 55032
+ 5 55038
= 55039 8
= 55038 1
+ 54636 55027
+ 54635 55042
+ 54652 55031
+ 54651 55044
= 55045 54670
+ 54652 54677
+ 54652 1
+ 1851 55048
= 55047 55049
+ 54689 1
+ 5 55051
= 54692 55052
all 55053
spec 34 54636 5378
spec 55054 34757 55055
spec 55050 54637 55056
refl 55043
law 55058
subst 55046 55042 54982 55057 55059
+ 54652 54670
+ 54651 55048
= 55061 55062
spec 55054 54635 55055
spec 55063 55027 55064
subst 55041 55043 54983 55060 55065
refl 55037
law 55067
subst 55040 55036 54983 55066 55068
+ 54652 8
+ 5 55048
= 55070 55071
spec 55054 1 55055
spec 55072 55028 55073
subst 55035 55037 54984 55069 55074
+ 54637 54757
+ 54636 55076
+ 54977 54760
+ 54652 55078
= 55079 55048
= 55078 1
+ 34757 127
+ 54635 55082
+ 1 55083
+ 905 55084
+ 1851 142
+ 54651 55086
+ 5 55087
+ 32660 55088
= 55089 1
+ 905 55083
+ 1 55091
+ 32660 55087
+ 5 55093
= 55094 8
= 55093 1
+ 905 55082
+ 54635 55097
+ 32660 55086
+ 54651 55099
= 55100 54670
+ 32660 54677
+ 1851 54686
= 55102 55103
+ 5091 8
+ 5 32877
= 55105 55106
all 55107
spec 34 905 5378
spec 55108 34757 55109
spec 55104 127 55110
refl 55098
law 55112
subst 55101 55097 55027 55111 55113
+ 32660 54670
+ 54651 54686
= 55115 55116
spec 55108 54635 55109
spec 55117 55082 55118
subst 55096 55098 55028 55114 55119
refl 55092
law 55121
subst 55095 55091 55028 55120 55122
+ 32660 8
+ 5 54686
= 55124 55125
spec 55108 1 55109
spec 55126 55083 55127
subst 55090 55092 55029 55123 55128
+ 127 54757
+ 905 55130
+ 142 54760
+ 32660 55132
= 55133 54686
= 55132 1
+ 127 54756
+ 1 55136
+ 142 54759
+ 5 55138
= 55139 8
= 55138 1
+ 127 34757
+ 54635 55142
+ 142 1851
+ 54651 55144
= 55145 54670
spec 26891 34757 26892
refl 55143
law 55148
subst 55146 55142 55082 55147 55149
+ 142 54670
+ 54651 143
= 55151 55152
spec 26733 54635 26734
spec 55153 34757 55154
subst 55141 55143 55083 55150 55155
refl 55137
law 55157
subst 55140 55136 55083 55156 55158
spec 32864 54756 37770
subst 55135 55137 55084 55159 55160
refl 55131
law 55162
subst 55134 55130 55084 55161 55163
+ 54977 1
+ 32660 143
= 55165 55166
+ 5091 5
+ 55168 1
= 55169 55105
all 55170
spec 23 905 5378
spec 55171 127 55172
spec 55167 54757 55173
subst 55081 55131 55085 55164 55174
subst 55081 55085 55029 55129 55175
refl 55077
law 55177
subst 55080 55076 55029 55176 55178
+ 54978 1
+ 54652 55165
= 55180 55181
spec 54694 54637 54695
spec 55182 54757 55183
subst 55026 55077 55030 55179 55184
subst 55026 55030 54984 55075 55185
refl 55022
law 55187
subst 55025 55021 54984 55186 55188
+ 54979 1
+ 17 55180
= 55190 55191
spec 30752 54638 30753
spec 55192 54757 55193
subst 54981 55022 54985 55189 55194
subst 54981 54985 54642 55020 55195
+ 54639 53486
+ 54979 54627
= 55198 55190
= 54627 1
* 54750 1
* 54753 5
= 55202 1
* 54749 1
+ 55 55204
* 54752 5
+ 248 55206
= 55207 1
+ 1 55204
+ 5 55206
= 55210 8
= 55206 1
+ 46305 2063
* 26711 5
+ 55214 4258
= 55215 1
+ 54635 2063
+ 54651 4258
= 55218 54670
= 2263 33754
spec 66 450 5378
spec 55220 1 55221
refl 55217
law 55223
subst 55219 2063 34757 55222 55224
= 55215 44578
= 55214 1
* 142 34757
* 450 1851
= 55229 1
* 3743 450
* 905 1
* 5 2063
= 55232 55233
spec 85 142 34483
spec 55234 450 55235
* 1087 450
* 2451 598
= 55238 33754
spec 46275 1 46276
refl 55237
law 55241
subst 55239 1087 3743 55240 55242
= 1 55238
spec 48097 1 48098
spec 40935 450 55245
subst 55244 55237 55228 55246 55242
subst 55230 55237 55231 55243 55247
subst 55230 55231 54635 55236 55248
* 450 4258
= 55250 2063
refl 46306
law 55252
subst 55251 2063 34757 55222 55253
* 26711 1
* 450 2263
= 55255 55256
spec 48097 450 48098
spec 55257 1 55258
subst 55227 46306 55228 55254 55259
subst 55227 55228 54635 55249 55260
refl 55213
law 55262
subst 55226 46305 54635 55261 55263
subst 55216 55217 54756 55225 55264
* 54752 1
+ 55255 2263
= 55266 55267
* 54903 1
* 26720 1
+ 55270 59
= 55269 55271
all 55272
spec 80 41632 5378
spec 55273 450 55274
spec 55268 1 55275
subst 55212 55213 54756 55265 55276
refl 55209
law 55278
subst 55211 55204 54756 55277 55279
+ 1 55206
= 55207 55281
refl 55205
law 55283
subst 55282 55 1 33392 55284
subst 55208 55209 54757 55280 55285
* 54753 1
+ 55 55266
= 55287 55288
spec 32791 54749 32792
spec 55289 1 55290
subst 55203 55205 54757 55286 55291
= 54627 64
subst 55293 52925 54750 54961 54630
subst 55200 55201 54757 55292 55294
refl 55197
law 55296
subst 55199 53486 54757 55295 55297
+ 1 54627
= 54633 55299
= 54624 1
= 54624 26810
= 54623 1
= 54623 70
refl 54620
law 55305
subst 55304 52925 54750 54961 55306
subst 55303 54783 54646 54827 55307
refl 54621
law 55309
subst 55302 54620 54646 55308 55310
subst 55301 54673 54639 54706 55311
+ 54621 53486
refl 55313
law 55314
subst 55300 54621 54639 55312 55315
subst 54634 55197 54976 55298 55316
subst 54634 54976 54642 55196 55317
subst 54634 54642 54614 54975 55318
subst 54626 53486 17 54632 55319
subst 54619 54621 598 54622 55320
mp 54615 54616 55321
intro 55322
mp 54612 5378 55323
intro 55324
gen 55325
mp 54607 5378 55326
intro 55327
dne 55328
mp 54604 5378 55329
intro 55330
gen 55331
mp 551 54600 55332
intro 55333
dne 55334
mp 565 54594 55335
intro 55336
intro 55337
intro 55338
gen 55339
gen 55340
gen 55341
gen 55342
gen 55343
mp 575 54587 55344
intro 55345
* 752 2578
+ 127 55347
= 55348 1
* 127 127
* 17 55350
* 1 55351
+ 17 2705
+ 5 55353
+ 55352 55354
+ 40886 55355
+ 34477 55356
+ 64 55357
* 5 2578
+ 55359 127
* 55360 647
+ 55361 17
= 1 55362
= 55362 1
+ 55352 55353
+ 40886 55365
+ 34477 55366
+ 64 55367
+ 55368 5
* 5 2700
* 142 142
* 127 55371
* 5 55372
+ 127 33393
+ 55373 55374
+ 40888 55375
+ 55370 55376
+ 34466 55377
+ 55378 17
= 55379 1
+ 55367 5
+ 64 55381
+ 55377 17
+ 34466 55383
+ 34466 1
= 55384 55385
= 55383 1
+ 55366 5
+ 34477 55388
+ 55376 17
+ 55370 55390
+ 55370 1
= 55391 55392
= 55390 1
+ 55365 5
+ 40886 55395
+ 55375 17
+ 40888 55397
+ 40888 1
= 55398 55399
= 55397 1
+ 55353 5
+ 55352 55402
+ 55374 17
+ 55373 55404
+ 55373 1
= 55405 55406
= 55404 1
+ 5 2705
+ 17 55409
+ 127 25
+ 17 128
= 55411 55412
spec 32865 5 32866
spec 55413 2705 55414
+ 2705 5
+ 17 55416
+ 33393 17
+ 127 55418
= 55419 128
+ 33393 1
+ 1 33393
= 55421 55422
spec 15 2705 5378
spec 55423 5 55424
refl 55417
law 55426
subst 55420 55416 55409 55425 55427
+ 55374 1
+ 127 55421
= 55429 55430
spec 32914 2705 32915
spec 55431 5 55432
subst 55408 55417 55410 55428 55433
subst 55408 55410 55354 55415 55434
refl 55403
law 55436
subst 55407 55402 55354 55435 55437
+ 55375 1
+ 55373 55429
= 55439 55440
* 450 450
* 142 55442
* 17 55443
+ 55444 5
+ 55445 1
+ 55444 8
= 55446 55447
all 55448
spec 23 55352 5378
spec 55449 55353 55450
spec 55441 5 55451
subst 55401 55403 55355 55438 55452
refl 55396
law 55454
subst 55400 55395 55355 55453 55455
+ 55376 1
+ 40888 55439
= 55457 55458
* 17 41632
+ 55460 5
+ 55461 1
+ 55460 8
= 55462 55463
all 55464
spec 23 40886 5378
spec 55465 55365 55466
spec 55459 5 55467
subst 55394 55396 55356 55456 55468
refl 55389
law 55470
subst 55393 55388 55356 55469 55471
+ 55377 1
+ 55370 55457
= 55473 55474
* 17 986
+ 55476 5
+ 55477 1
+ 55476 8
= 55478 55479
all 55480
spec 23 34477 5378
spec 55481 55366 55482
spec 55475 5 55483
subst 55387 55389 55357 55472 55484
refl 55382
law 55486
subst 55386 55381 55357 55485 55487
+ 55378 1
+ 34466 55473
= 55489 55490
+ 55416 1
+ 2705 8
= 55492 55493
all 55494
spec 23 64 5378
spec 55495 55367 55496
spec 55491 5 55497
subst 55380 55382 55358 55488 55498
= 55362 42
= 55361 1
+ 40886 17
+ 64 55502
* 55503 32128
+ 40888 127
+ 34466 55505
* 55506 32102
= 55507 1
+ 64 34477
+ 55509 55366
+ 34466 55370
+ 55511 1
+ 34466 55392
= 55512 55513
spec 55495 34477 55496
spec 55514 55366 55515
* 64 32128
* 55502 32128
+ 55517 55518
* 34466 32102
* 55505 32102
+ 55520 55521
= 55522 1
+ 55509 55518
+ 55511 55521
= 55525 55512
= 55521 1
+ 40886 55352
+ 55528 55353
+ 40888 55373
+ 55530 1
+ 40888 55406
= 55531 55532
spec 55465 55352 55466
spec 55533 55353 55534
* 40886 32128
* 17 32128
+ 55536 55537
* 40888 32102
* 127 32102
+ 55539 55540
= 55541 1
+ 55528 55537
+ 55530 55540
= 55544 55531
= 55540 1
+ 32724 2705
+ 32726 33393
= 55548 55422
refl 55547
law 55550
subst 55549 32724 17 32730 55551
spec 32736 127 32742
subst 55546 55547 55353 55552 55553
refl 55543
law 55555
subst 55545 55537 55353 55554 55556
+ 1 55540
= 55541 55558
= 55539 1
* 40886 51
* 40886 127
+ 55561 55562
* 40888 51
* 40888 142
+ 55564 55565
= 55566 1
+ 40886 55562
+ 40888 55565
= 55569 55399
= 55565 1
* 2705 127
* 1 55572
* 33393 142
* 5 55574
= 55575 59
spec 41879 127 41880
refl 55573
law 55578
subst 55576 55572 55351 55577 55579
* 40888 1
* 5 41877
= 55581 55582
spec 85 2705 34483
spec 55583 127 55584
subst 55571 55573 55352 55580 55585
refl 55568
law 55587
subst 55570 55562 55352 55586 55588
+ 1 55565
= 55566 55590
spec 53 40886 5378
refl 55563
law 55593
subst 55591 55561 40886 55592 55594
subst 55567 55568 55528 55589 55595
* 40888 317
+ 55564 55581
= 55597 55598
* 55460 8
* 55460 5
* 55460 1
+ 55601 55602
= 55600 55603
all 55604
spec 74 40886 5378
spec 55605 51 55606
spec 55599 127 55607
subst 55560 55563 55528 55596 55608
refl 55538
law 55610
subst 55559 55536 55528 55609 55611
subst 55542 55543 55529 55557 55612
* 55505 1
+ 55581 339
= 55614 55615
* 55461 1
+ 55602 59
= 55617 55618
all 55619
spec 80 40886 5378
spec 55620 17 55621
spec 55616 32128 55622
subst 55527 55538 55529 55613 55623
subst 55527 55529 55366 55535 55624
refl 55524
law 55626
subst 55526 55518 55366 55625 55627
+ 1 55521
= 55522 55629
= 55520 1
* 64 51
+ 55632 34326
* 34466 51
+ 55634 34467
= 55635 1
+ 64 34326
+ 34466 34467
= 55638 55385
refl 55637
law 55640
subst 55639 34326 34477 34485 55641
+ 1 34467
= 55635 55643
spec 53 64 5378
refl 55633
law 55646
subst 55644 55632 64 55645 55647
subst 55636 55637 55509 55642 55648
* 34466 317
+ 55634 34480
= 55650 55651
* 2705 8
+ 48796 41845
= 55653 55654
all 55655
spec 74 64 5378
spec 55656 51 55657
spec 55652 127 55658
subst 55631 55633 55509 55649 55659
refl 55519
law 55661
subst 55630 55517 55509 55660 55662
subst 55523 55524 55510 55628 55663
* 55506 1
+ 34480 55614
= 55665 55666
* 55416 1
+ 41845 59
= 55668 55669
all 55670
spec 80 64 5378
spec 55671 55502 55672
spec 55667 32128 55673
subst 55508 55519 55510 55664 55674
subst 55508 55510 55368 55516 55675
* 55503 384
* 55506 647
= 55678 55665
refl 55677
law 55680
subst 55679 384 32128 51543 55681
* 1 647
= 55361 55683
= 55360 1
+ 64 40886
+ 55686 17
+ 34466 40888
+ 55688 1
+ 34466 55399
= 55689 55690
spec 55495 40886 55496
spec 55691 17 55692
= 55360 3878
= 55359 1
* 1 55409
* 5 25
+ 34466 59
= 55697 55698
spec 73 5 54845
spec 55699 2705 55700
= 55359 59
= 2578 1
= 2578 42
refl 531
law 55705
subst 55704 434 2705 34985 55706
subst 55703 55416 55409 55425 55707
refl 534
law 55709
subst 55702 531 55409 55708 55710
subst 55695 55696 55686 55701 55711
refl 535
law 55713
subst 55694 534 55686 55712 55714
subst 55685 55687 55503 55693 55715
refl 536
law 55717
subst 55684 535 55503 55716 55718
subst 55501 55677 55504 55682 55719
subst 55501 55504 55368 55676 55720
refl 537
law 55722
subst 55500 536 55368 55721 55723
subst 55364 55369 55358 55499 55724
subst 55363 537 55358 55725 55723
+ 55352 55409
+ 40886 55727
+ 34477 55728
+ 64 55729
+ 17 55730
+ 17 33393
+ 55373 55732
+ 40888 55733
+ 55370 55734
+ 34466 55735
+ 127 55736
= 55737 1
+ 17 55729
+ 64 55739
+ 127 55735
+ 34466 55741
= 55742 55385
= 55741 1
+ 17 55728
+ 34477 55745
+ 127 55734
+ 55370 55747
= 55748 55392
= 55747 1
+ 17 55727
+ 40886 55751
+ 127 55733
+ 40888 55753
= 55754 55399
= 55753 1
+ 55352 55410
+ 127 55732
+ 55373 55758
= 55759 55406
refl 55757
law 55761
subst 55760 55410 55354 55415 55762
+ 127 55406
+ 55373 128
= 55764 55765
spec 32865 55352 32866
spec 55766 55409 55767
subst 55756 55757 55355 55763 55768
refl 55752
law 55770
subst 55755 55751 55355 55769 55771
+ 127 55399
+ 40888 128
= 55773 55774
spec 32865 40886 32866
spec 55775 55727 55776
subst 55750 55752 55356 55772 55777
refl 55746
law 55779
subst 55749 55745 55356 55778 55780
+ 127 55392
+ 55370 128
= 55782 55783
spec 32865 34477 32866
spec 55784 55728 55785
subst 55744 55746 55357 55781 55786
refl 55740
law 55788
subst 55743 55739 55357 55787 55789
+ 127 55385
+ 34466 128
= 55791 55792
spec 32865 64 32866
spec 55793 55729 55794
subst 55738 55740 55358 55790 55795
= 55348 128
= 55347 1
+ 1 1895
+ 51 55799
* 55800 55409
+ 5 34470
+ 51 55802
* 55803 55732
= 55804 1
+ 34477 55528
+ 64 55806
+ 55409 55807
+ 55370 55530
+ 34466 55809
+ 55732 55810
= 55811 1
+ 55352 2705
+ 40886 55813
+ 34477 55814
+ 64 55815
+ 5 55816
+ 55373 33393
+ 40888 55818
+ 55370 55819
+ 34466 55820
+ 17 55821
= 55822 1
+ 5 55815
+ 64 55824
+ 17 55820
+ 34466 55826
= 55827 55385
= 55826 1
+ 5 55814
+ 34477 55830
+ 17 55819
+ 55370 55832
= 55833 55392
= 55832 1
+ 5 55813
+ 40886 55836
+ 17 55818
+ 40888 55838
= 55839 55399
+ 17 55406
+ 55373 25
= 55841 55842
spec 30680 55352 30681
spec 55843 2705 55844
refl 55837
law 55846
subst 55840 55836 55727 55845 55847
+ 17 55399
+ 40888 25
= 55849 55850
spec 30680 40886 30681
spec 55851 55813 55852
subst 55835 55837 55728 55848 55853
refl 55831
law 55855
subst 55834 55830 55728 55854 55856
+ 17 55392
+ 55370 25
= 55858 55859
spec 30680 34477 30681
spec 55860 55814 55861
subst 55829 55831 55729 55857 55862
refl 55825
law 55864
subst 55828 55824 55729 55863 55865
+ 17 55385
+ 34466 25
= 55867 55868
spec 30680 64 30681
spec 55869 55815 55870
subst 55823 55825 55730 55866 55871
+ 2705 55807
+ 5 55873
+ 33393 55810
+ 17 55875
= 55876 25
= 55875 1
+ 2705 55806
+ 64 55879
+ 33393 55809
+ 34466 55881
= 55882 55385
= 55881 1
+ 2705 55528
+ 34477 55885
+ 33393 55530
+ 55370 55887
= 55888 55392
= 55887 1
+ 2705 55352
+ 40886 55891
+ 33393 55373
+ 40888 55893
= 55894 55399
spec 55423 55352 55424
refl 55892
law 55897
subst 55895 55891 55813 55896 55898
+ 33393 55399
+ 40888 55421
= 55900 55901
+ 41632 8
+ 41632 1
+ 5 55904
= 55903 55905
all 55906
spec 34 2705 5378
spec 55907 40886 55908
spec 55902 55352 55909
subst 55890 55892 55814 55899 55910
refl 55886
law 55912
subst 55889 55885 55814 55911 55913
+ 33393 55392
+ 55370 55421
= 55915 55916
spec 55907 34477 55908
spec 55917 55528 55918
subst 55884 55886 55815 55914 55919
refl 55880
law 55921
subst 55883 55879 55815 55920 55922
+ 33393 55385
+ 34466 55421
= 55924 55925
spec 55907 64 55908
spec 55926 55806 55927
subst 55878 55880 55816 55923 55928
refl 55874
law 55930
subst 55877 55873 55816 55929 55931
+ 55732 1
+ 17 55421
= 55933 55934
spec 30752 2705 30753
spec 55935 55807 55936
subst 55812 55874 55817 55932 55937
subst 55812 55817 55730 55872 55938
* 51 55409
* 55799 55409
+ 55940 55941
* 51 55732
* 55802 55732
+ 55943 55944
= 55945 1
+ 55409 55941
+ 55732 55944
= 55948 55933
= 55944 1
+ 34477 55352
+ 55686 55951
+ 55370 55373
+ 55688 55953
= 55954 1
+ 40886 55951
+ 64 55956
+ 40888 55953
+ 34466 55958
= 55959 55385
+ 40888 55392
+ 55370 55399
= 55961 55962
+ 55460 1
+ 5 55964
= 55463 55965
all 55966
spec 34 40886 5378
spec 55967 34477 55968
spec 55963 55352 55969
refl 55957
law 55971
subst 55960 55956 55806 55970 55972
spec 55691 55951 55692
subst 55955 55957 55807 55973 55974
* 1895 55409
+ 55696 55976
* 5 55732
* 34470 55732
+ 55978 55979
= 55980 1
+ 55686 55976
+ 55688 55979
= 55983 55689
= 55979 1
* 1895 5
* 1895 2705
+ 55986 55987
* 34470 17
* 34470 33393
+ 55989 55990
= 55991 1
+ 34477 55987
+ 55370 55990
= 55994 55392
= 55990 1
* 127 2705
* 1 55997
* 142 33393
* 5 55999
= 56000 59
= 55999 1
* 434 127
* 2577 142
= 56004 3743
refl 56003
law 56006
subst 56005 434 2705 34985 56007
= 1 56004
* 142 339
= 41826 56010
spec 40936 17 40937
spec 56011 127 56012
subst 56009 56003 55997 56013 56007
subst 56002 56003 55572 56008 56014
subst 56002 55572 55351 55577 56015
refl 55998
law 56017
subst 56001 55997 55351 56016 56018
spec 40919 2705 40920
subst 55996 55998 55352 56019 56020
refl 55993
law 56022
subst 55995 55987 55352 56021 56023
+ 1 55990
= 55991 56025
= 55989 1
* 5 161
= 56028 59
refl 39950
law 56030
subst 56029 163 34476 46287 56031
spec 40919 5 40920
subst 56027 39950 34477 56032 56033
refl 55988
law 56035
subst 56026 55986 34477 56034 56036
subst 55992 55993 55951 56024 56037
* 34470 25
+ 55989 40917
= 56039 56040
* 2695 8
* 2695 5
* 2695 1
+ 56043 56044
= 56042 56045
all 56046
spec 74 1895 5378
spec 56047 5 56048
spec 56041 2705 56049
subst 55985 55988 55951 56038 56050
refl 55982
law 56052
subst 55984 55976 55951 56051 56053
+ 1 55979
= 55980 56055
refl 55977
law 56057
subst 56056 55696 55686 55701 56058
subst 55981 55982 55952 56054 56059
* 55802 1
+ 59 40917
= 56061 56062
spec 79 1895 54871
spec 56063 55409 56064
subst 55950 55977 55952 56060 56065
subst 55950 55952 55807 55975 56066
refl 55947
law 56068
subst 55949 55941 55807 56067 56069
+ 1 55944
= 55945 56071
= 55943 1
* 51 2705
+ 248 56074
* 51 33393
+ 36448 56076
= 56077 1
+ 5 56074
+ 17 56076
= 56080 25
spec 56 2705 5378
refl 56079
law 56083
subst 56081 56074 2705 56082 56084
+ 1 56076
= 56077 56086
refl 56075
law 56088
subst 56087 248 5 51518 56089
subst 56078 56079 55409 56085 56090
* 51 25
+ 36448 55
= 56092 56093
spec 32776 5 32777
spec 56094 2705 56095
subst 56073 56075 55409 56091 56096
refl 55942
law 56098
subst 56072 55940 55409 56097 56099
subst 55946 55947 55808 56070 56100
* 55803 1
+ 55 56061
= 56102 56103
spec 32791 55799 32792
spec 56104 55409 56105
subst 55805 55942 55808 56101 56106
subst 55805 55808 55730 55939 56107
* 55800 531
* 55803 2578
= 56110 56102
refl 56109
law 56112
subst 56111 531 55409 55708 56113
* 1 2578
= 55347 56115
= 752 1
+ 55799 51
+ 55802 51
= 56119 1
+ 51 1895
+ 1 56121
spec 30665 1895 30667
+ 1895 51
+ 1 56124
+ 34470 51
+ 5 56126
= 56127 8
+ 34470 1
+ 1 34470
= 56129 56130
spec 15 1895 5378
spec 56131 51 56132
refl 56125
law 56134
subst 56128 56124 56121 56133 56135
+ 55802 1
+ 5 56129
= 56137 56138
spec 22 1895 30689
spec 56139 51 56140
subst 56120 56125 56122 56136 56141
subst 56120 56122 55800 56123 56142
s 55799
= 1 56119
+ 55799 0
s 56146
+ 55802 0
s 56148
= 56149 208
add0 55799
law 56151
refl 56147
law 56153
subst 56150 56146 55799 56152 56154
addS 55799 0
law 56156
subst 56120 56147 56144 56155 56157
refl 56118
law 56159
subst 56145 56118 56144 56158 56160
= 752 208
= 654 1
* 32102 5
= 56164 1
+ 248 2483
= 56166 1
+ 1 339
+ 5 2483
= 56169 8
refl 56168
law 56171
subst 56170 339 1895 40925 56172
+ 1 2483
= 56166 56174
refl 32786
law 56176
subst 56175 55 1 33392 56177
subst 56167 56168 55799 56173 56178
spec 51525 1 51526
subst 56165 32786 55799 56179 56180
= 654 64
refl 389
law 56183
subst 56182 384 32128 51543 56184
subst 56163 32785 55799 56181 56185
refl 530
law 56187
subst 56162 389 55799 56186 56188
subst 56117 56144 56118 56161 56189
subst 56117 56118 55800 56143 56190
refl 532
law 56192
subst 56116 530 55800 56191 56193
subst 55798 56109 55801 56114 56194
subst 55798 55801 55730 56108 56195
refl 533
law 56197
subst 55797 532 55730 56196 56198
subst 55349 55731 55358 55796 56199
subst 55349 55358 537 55726 56200
gen 56201
gen 56202
gen 56203
gen 56204
mp 542 55346 56205
intro 56206
imp 509 54203
all 56208
imp 56209 89
all 56210
imp 56211 89
imp 219 56212
all 56213
spec 56213 1 5378
mp 107 56215 50034
intro 56216
imp 388 54203
all 56218
imp 56219 89
all 56220
imp 56221 89
imp 465 56222
imp 56213 56223
all 56224
imp 49780 520
all 56226
imp 56227 89
all 56228
imp 56229 89
imp 112 56230
ind 56213
s 42748
* 56233 1
* 268 0
s 56235
= 56234 56236
imp 56237 89
all 56238
imp 56239 89
imp 49780 56240
all 56241
spec 56228 0 5378
mp 56242 56243 49794
intro 56244
intro 56245
mp 56231 56232 56246
spec 53445 5 53446
mp 117 56248 53448
mp 465 56249 5378
mp 219 5378 56250
* 4964 17
s 56252
= 54213 56253
imp 56254 89
all 56255
imp 56256 89
imp 42026 56257
all 56258
imp 56259 89
all 56260
imp 56261 89
* 470 5
= 56263 54389
imp 56264 89
all 56265
imp 56266 89
imp 56267 89
all 56268
* 600 5
= 56270 54400
imp 56271 89
all 56272
imp 56273 89
imp 56274 89
all 56275
imp 56276 89
imp 2545 56277
imp 54341 56278
imp 52950 56279
imp 31298 56280
imp 42739 3066
imp 330 56282
all 56283
* 771 5
s 54425
= 56285 56286
imp 56287 89
all 56288
imp 56289 89
imp 56290 89
all 56291
imp 56292 89
imp 465 56293
imp 42013 56294
imp 56284 56295
imp 28059 56296
all 56297
imp 449 2787
imp 330 56299
all 56300
* 804 5
* 52304 1
s 56303
= 56302 56304
imp 56305 89
all 56306
imp 56307 89
imp 56308 89
all 56309
imp 56310 89
imp 465 56311
imp 461 56312
imp 56301 56313
imp 26522 56314
all 56315
all 56316
spec 486 127 5378
spec 56317 17 56318
spec 56298 17 56319
spec 56281 5 56320
mp 445 56321 5378
mp 457 56322 5378
spec 107 17 5378
mp 41911 56323 56324
mp 826 56325 5378
* 54527 17
s 56327
= 54555 56328
imp 56329 89
all 56330
imp 56331 89
imp 44833 56332
all 56333
imp 56334 89
all 56335
imp 56336 89
= 7 859
imp 56338 89
all 56339
imp 56340 89
* 53201 1
* 53232 17
s 56343
= 56342 56344
imp 56345 89
all 56346
imp 56347 89
imp 56341 56348
all 56349
imp 56350 89
all 56351
imp 56352 89
* 142 56328
+ 56354 17
* 54527 56355
s 56356
= 54555 56357
imp 56358 89
all 56359
imp 56360 89
imp 44833 56361
all 56362
* 17 54389
+ 56364 1
spec 56351 56365 5378
* 804 1
= 56367 5
imp 56368 89
all 56369
imp 56370 89
s 54627
* 54262 56372
* 127 56372
+ 56374 5
* 4964 56375
s 56376
= 1 56357
* 54527 1
s 56379
* 142 56380
+ 56381 1
* 54527 56382
s 56383
* 54529 56380
= 56384 56385
* 53232 1
s 56387
* 5 56388
+ 56389 1
* 53232 56390
s 56391
* 53232 5
s 56393
* 56394 56388
= 56392 56395
all 56396
spec 497 4964 5378
spec 56397 127 56398
spec 56386 5 56399
refl 56377
law 56401
subst 56378 56377 56373 56400 56402
imp 3244 89
* 54529 56328
= 54555 56405
imp 56406 89
all 56407
imp 56408 89
* 53232 450
s 56410
= 56367 56411
imp 56412 89
all 56413
imp 56414 89
* 56411 5
= 56367 56416
imp 56417 89
all 56418
imp 56419 89
imp 56415 56420
= 54480 17
imp 56422 89
all 56423
imp 56424 89
= 54480 69
imp 56426 89
all 56427
imp 56428 89
imp 56425 56429
all 56430
* 208 598
s 56432
spec 350 56433 5378
spec 56431 54262 56434
spec 56421 56372 56435
= 56342 56411
imp 56437 89
all 56438
imp 56439 89
imp 27890 56440
spec 56441 1 5378
spec 224 142 54157
spec 352 142 42027
mp 44833 56444 5378
mp 44975 56443 56445
mp 56404 56446 5378
mp 2586 56442 56447
mp 54559 56436 56448
mp 56409 5378 56449
intro 56450
* 53232 127
s 56452
* 56411 56453
= 56342 56454
imp 56455 89
all 56456
imp 56457 89
subst 4088 1 142 5378 16211
* 859 776
s 56460
* 56461 1
= 56462 5
imp 56463 89
all 56464
imp 56465 89
* 56372 54262
= 1 56405
* 54529 1
* 1 54529
= 56469 56470
spec 66 54262 5378
spec 56471 56372 56472
refl 56373
law 56474
subst 56468 56373 56467 56473 56475
* 52274 1
= 56477 56328
imp 56478 89
all 56479
imp 56480 89
= 56462 56453
imp 56482 89
all 56483
imp 56484 89
* 56453 5
= 56462 56486
imp 56487 89
all 56488
imp 56489 89
imp 56485 56490
* 1404 809
s 56492
* 56493 1
= 56494 17
imp 56495 89
all 56496
imp 56497 89
= 56494 69
imp 56499 89
all 56500
imp 56501 89
imp 56498 56502
all 56503
spec 350 52245 5378
spec 56504 56372 56505
spec 56491 54262 56506
* 52245 17
= 56508 56372
spec 56479 17 5378
mp 56509 56510 5378
intro 56511
mp 56481 56507 56512
subst 56466 56467 56373 56476 56513
subst 56458 142 1 56459 56514
mp 56409 5378 56515
intro 56516
mp 56404 56451 56517
intro 56518
dne 56519
subst 56371 56373 56377 56403 56520
intro 56521
gen 56522
mp 56363 56366 56523
intro 56524
mp 56353 5378 56525
intro 56526
gen 56527
mp 56266 5378 56528
intro 56529
dne 56530
mp 56337 5378 56531
intro 56532
gen 56533
mp 56269 56326 56534
intro 56535
dne 56536
mp 56262 5378 56537
intro 56538
gen 56539
mp 56211 56251 56540
intro 56541
dne 56542
intro 56543
intro 56544
gen 56545
mp 56225 56247 56546
mp 56214 56217 56547
intro 56548
intro 56549
gen 56550
gen 56551
mp 529 56207 56552
intro 56553
* 17 51330
+ 56555 5
* 127 56556
s 56557
= 56558 1
* 17 17
* 5 56560
* 1 56561
+ 2136 34466
+ 56562 56563
+ 51 56564
s 434
* 56566 51330
= 1 56567
= 56567 1
+ 51 34466
+ 51 2136
* 56570 56571
+ 51 2705
* 56573 51364
= 56574 1
+ 56562 34466
+ 56571 56576
* 5 55351
+ 56578 2705
+ 51364 56579
= 56580 1
+ 2136 56576
+ 51 56582
+ 34476 56579
+ 51 56584
= 56585 317
+ 56578 1
+ 34476 56587
+ 34476 1
+ 56578 56589
= 56588 56590
+ 2700 8
+ 5 51368
= 56592 56593
all 56594
spec 34 2136 5378
spec 56595 56562 56596
spec 56591 34466 56597
refl 56583
law 56599
subst 56586 56582 56564 56598 56600
+ 51364 1
+ 51 56589
= 56602 56603
spec 32708 2136 32709
spec 56604 56576 56605
subst 56581 56583 56565 56601 56606
* 51 56571
* 34466 56571
+ 56608 56609
* 51 51364
* 2705 51364
+ 56611 56612
= 56613 1
+ 56571 56609
+ 51364 56612
= 56616 56602
= 56612 1
+ 34466 56562
+ 2705 1
+ 1 2705
= 56620 56621
spec 15 34466 5378
spec 56622 56562 56623
* 34466 2136
+ 55634 56625
* 2705 51
* 2705 34476
+ 56627 56628
= 56629 1
+ 34466 56625
+ 2705 56628
= 56632 56620
= 56628 1
* 1 56560
* 5 56635
* 5 55350
* 17 56637
= 56638 1
* 64 56560
spec 34482 56560 34484
* 59 56560
* 69 55350
* 1 55350
= 56643 56644
refl 56642
law 56646
subst 56645 59 64 34491 56647
= 1 56643
spec 84 56560 34501
subst 56649 56642 56636 56650 56647
subst 56639 56642 56640 56648 56651
subst 56639 56640 56562 56641 56652
* 17 2136
* 5 56654
* 127 34476
* 17 56656
= 56657 70
= 56656 1
* 2136 17
spec 41854 17 41855
* 70 17
* 163 127
= 56663 1895
refl 56662
law 56665
subst 56664 70 2136 41491 56666
= 1 56663
spec 34498 17 41866
subst 56668 56662 56654 56669 56666
subst 56659 56662 56660 56667 56670
subst 56659 56660 56635 56661 56671
refl 56655
law 56673
subst 56658 56654 56635 56672 56674
spec 43636 2136 43637
subst 56634 56655 56636 56675 56676
subst 56634 56636 56562 56653 56677
refl 56631
law 56679
subst 56633 56625 56562 56678 56680
+ 1 56628
= 56629 56682
spec 53 34466 5378
refl 56626
law 56685
subst 56683 55634 34466 56684 56686
subst 56630 56631 56619 56681 56687
* 2705 317
+ 56627 41845
= 56689 56690
* 33393 8
+ 41846 41877
= 56692 56693
all 56694
spec 74 34466 5378
spec 56695 51 56696
spec 56691 2136 56697
subst 56618 56626 56619 56688 56698
subst 56618 56619 56576 56624 56699
refl 56615
law 56701
subst 56617 56609 56576 56700 56702
+ 1 56612
= 56613 56704
= 56611 1
* 51 2136
+ 32751 56707
* 51 34476
+ 32751 56709
= 56710 1
+ 51 56707
+ 51 56709
= 56713 317
spec 56 2136 5378
refl 56712
law 56716
subst 56714 56707 2136 56715 56717
+ 1 56709
= 56710 56719
refl 56708
law 56721
subst 56720 32751 51 32765 56722
subst 56711 56712 56571 56718 56723
spec 32772 2136 32778
subst 56706 56708 56571 56724 56725
refl 56610
law 56727
subst 56705 56608 56571 56726 56728
subst 56614 56615 56577 56703 56729
* 56573 1
+ 55 41845
= 56731 56732
spec 32791 34466 32792
spec 56733 56571 56734
subst 56575 56610 56577 56730 56735
subst 56575 56577 56565 56607 56736
* 56570 488
* 56573 51330
= 56739 56731
= 51330 1
+ 2136 51
+ 1 34476
= 56589 56743
spec 15 2136 5378
spec 56744 51 56745
s 2136
= 1 51367
= 51367 1
+ 2136 0
s 56750
= 51384 208
add0 2136
law 56753
refl 56751
law 56755
subst 56752 56750 2136 56754 56756
addS 2136 0
law 56758
subst 56749 56751 56747 56757 56759
refl 56742
law 56761
subst 56748 56742 56747 56760 56762
= 51330 208
refl 488
law 56765
subst 56764 70 2136 41491 56766
subst 56741 56747 56742 56763 56767
subst 56741 56742 56571 56746 56768
refl 56738
law 56770
subst 56740 488 56571 56769 56771
* 1 51330
= 56567 56773
= 56566 1
+ 34466 51
spec 56622 51 56623
s 34466
+ 2705 51
= 1 56779
= 56779 1
+ 34466 0
s 56782
s 34989
= 56784 208
add0 34466
law 56786
refl 56783
law 56788
subst 56785 56782 34466 56787 56789
addS 34466 0
law 56791
subst 56781 56783 56778 56790 56792
refl 56776
law 56794
subst 56780 56776 56778 56793 56795
= 56566 208
refl 493
law 56798
subst 56797 69 34466 41381 56799
subst 56775 56778 56776 56796 56800
subst 56775 56776 56570 56777 56801
refl 494
law 56803
subst 56774 493 56570 56802 56804
subst 56569 56738 56572 56772 56805
subst 56569 56572 56565 56737 56806
subst 56568 494 56565 56807 56804
+ 56564 51
+ 34476 2705
+ 56578 56810
+ 56811 51
= 56812 1
+ 51 56563
+ 56562 56814
+ 56578 317
+ 51 56587
= 56816 56817
* 17 55372
+ 56819 8
+ 56819 1
+ 5 56821
= 56820 56822
all 56823
spec 34 56562 5378
spec 56824 51 56825
spec 56818 56563 56826
+ 56563 51
+ 56562 56828
+ 56810 51
+ 56578 56830
= 56831 56587
= 56830 1
+ 2136 56570
+ 34476 317
= 56835 56603
spec 56595 51 56596
spec 56836 34466 56837
+ 2136 56776
+ 34476 56779
= 56840 56589
refl 56839
law 56842
subst 56841 56776 56570 56777 56843
+ 56810 1
+ 34476 56620
= 56845 56846
+ 2700 5
+ 56848 1
= 56849 56592
all 56850
spec 23 2136 5378
spec 56851 34466 56852
spec 56847 51 56853
subst 56833 56839 56834 56844 56854
subst 56833 56834 56814 56838 56855
refl 56829
law 56857
subst 56832 56828 56814 56856 56858
+ 56811 1
+ 56578 56845
= 56860 56861
+ 56819 5
+ 56863 1
= 56864 56820
all 56865
spec 23 56562 5378
spec 56866 56563 56867
spec 56862 51 56868
subst 56813 56829 56815 56859 56869
subst 56813 56815 56565 56827 56870
s 56564
= 1 56812
+ 56564 0
s 56874
+ 56811 0
s 56876
= 56877 208
add0 56564
law 56879
refl 56875
law 56881
subst 56878 56874 56564 56880 56882
addS 56564 0
law 56884
subst 56813 56875 56872 56883 56885
refl 56809
law 56887
subst 56873 56809 56872 56886 56888
= 56558 208
= 56557 1
* 1 34466
+ 56892 5
+ 1 56893
* 17 56894
+ 40883 17
+ 5 56896
* 127 56897
= 56898 1
* 17 56893
+ 70 56900
* 127 56896
+ 163 56902
= 56903 1
+ 2136 56900
+ 34476 56902
= 56906 56589
= 56902 1
* 17 56892
+ 56909 69
* 127 40883
+ 56911 434
= 56912 1
+ 56562 69
+ 56578 434
= 56915 56587
refl 56914
law 56917
subst 56916 69 34466 41381 56918
+ 1 434
= 56912 56920
= 56911 1
* 17 34466
* 1 56923
* 5 55997
= 56925 59
= 55997 1
* 34466 17
spec 43636 17 43637
* 69 17
= 56003 1895
refl 56930
law 56932
subst 56931 69 34466 41381 56933
= 1 56003
spec 43646 17 43647
subst 56935 56930 56923 56936 56933
subst 56927 56930 56928 56934 56937
subst 56927 56928 56561 56929 56938
refl 56924
law 56940
subst 56926 56923 56561 56939 56941
* 2136 34466
spec 41854 34466 41855
* 70 34466
* 163 2705
= 56946 40886
refl 56945
law 56948
subst 56947 70 2136 41491 56949
= 1 56946
spec 34498 34466 41866
subst 56951 56945 56909 56952 56949
subst 56922 56945 56943 56950 56953
subst 56922 56943 56924 56944 56954
subst 56922 56924 56562 56942 56955
refl 56910
law 56957
subst 56921 56909 56562 56956 56958
subst 56913 56914 56576 56919 56959
+ 40883 1
* 127 56961
+ 56911 339
= 56962 56963
spec 32740 56892 32741
spec 56964 5 56965
subst 56908 56910 56576 56960 56966
refl 56905
law 56968
subst 56907 56900 56576 56967 56969
+ 1 56902
= 56903 56971
refl 56901
law 56973
subst 56972 70 2136 41491 56974
subst 56904 56905 56582 56970 56975
spec 32740 1 32741
spec 54808 56893 56977
subst 56899 56901 56582 56976 56978
subst 56899 56582 56564 56598 56979
= 56557 339
= 56556 1
+ 56893 1
+ 56896 5
= 56984 1
+ 56892 13
+ 40883 8
+ 5 56961
= 56987 56988
* 17 33393
+ 56990 8
+ 56990 1
+ 5 56992
= 56991 56993
all 56994
spec 34 56892 5378
spec 56995 1 56996
spec 56989 5 56997
+ 56892 8
+ 40883 18
= 57000 56961
refl 56999
law 57002
subst 57001 8 13 30725 57003
+ 56896 1
+ 40883 25
= 57005 57006
+ 56990 5
+ 57008 1
= 57009 56991
all 57010
spec 23 56892 5378
spec 57011 5 57012
spec 57007 1 57013
subst 56985 56999 56986 57004 57014
subst 56985 56986 56894 56998 57015
= 56556 13
= 56555 1
* 5 56571
* 17 51364
= 57020 1
+ 5 56892
spec 30723 56892 30724
* 5 2136
+ 54793 57024
+ 32724 48799
= 57026 1
+ 5 57024
+ 17 48799
= 57029 25
= 48799 1
* 64 17
spec 34482 17 34484
* 59 17
= 48216 1895
refl 57034
law 57036
subst 57035 59 64 34491 57037
= 1 48216
spec 84 17 34501
subst 57039 57034 57024 57040 57037
subst 57031 57034 57032 57038 57041
subst 57031 57032 56892 57033 57042
refl 57028
law 57044
subst 57030 57024 56892 57043 57045
+ 1 48799
= 57026 57047
refl 57025
law 57049
subst 57048 54793 5 46762 57050
subst 57027 57028 57022 57046 57051
spec 54824 2136 54825
subst 57021 57025 57022 57052 57053
subst 57021 57022 56893 57023 57054
= 56555 70
refl 489
law 57057
subst 57056 488 56571 56769 57058
subst 57018 57019 56893 57055 57059
refl 490
law 57061
subst 57017 489 56893 57060 57062
subst 56982 56983 56894 57016 57063
refl 491
law 57065
subst 56981 490 56894 57064 57066
subst 56891 56895 56564 56980 57067
refl 492
law 57069
subst 56890 491 56564 57068 57070
subst 56559 56872 56809 56889 57071
subst 56559 56809 56565 56871 57072
subst 56559 56565 494 56808 57073
gen 57074
gen 57075
gen 57076
mp 498 56554 57077
intro 57078
* 50751 5
* 52245 1
s 57081
= 57080 57082
imp 57083 89
all 57084
imp 57085 89
imp 57086 89
all 57087
imp 57088 89
= 58 450
imp 57090 89
all 57091
spec 52949 208 5378
spec 321 1 5378
mp 321 57093 57094
= 128 142
imp 57096 89
all 57097
imp 57098 89
spec 36068 127 36077
+ 208 5
= 57101 17
spec 507 5 5378
+ 6 17
= 57104 1
+ 51 13
+ 183 5
= 1 57107
= 57107 1
+ 32668 5
= 57110 1
+ 51 18
= 57112 317
refl 30664
law 57114
subst 57113 8 13 30725 57115
+ 32668 1
= 57117 30675
spec 32708 5 32709
spec 57118 1 57119
subst 57111 30664 57106 57116 57120
= 57107 13
= 183 1
spec 30723 51 30724
= 1 32823
= 32823 1
= 32830 208
refl 49933
law 57128
subst 57127 29637 5 43428 57129
addS 5 0
law 57131
subst 57126 49933 6 57130 57132
refl 49929
law 57134
subst 57125 49929 6 57133 57135
subst 57123 49929 32705 57124 57136
refl 7
law 57138
subst 57122 6 32705 57137 57139
subst 57109 32706 57106 57121 57140
subst 57108 7 57106 57141 57139
+ 317 5
spec 32708 1 32709
spec 32707 5 57144
= 57104 42
refl 57101
law 57147
subst 57146 208 317 49951 57148
subst 57105 57143 57106 57145 57149
subst 57105 57106 7 57142 57150
subst 57105 7 17 5378 57151
mp 57102 57103 57152
intro 57153
mp 509 57100 57154
mp 57099 57155 5378
mp 2545 57095 57156
* 53088 5
s 56477
= 57158 57159
imp 57160 89
all 57161
imp 57162 89
imp 57163 89
all 57164
imp 57165 89
* 50751 1
* 50750 50750
* 50750 57168
s 57169
= 57167 57170
imp 57171 89
all 57172
= 317 50750
imp 57174 89
all 57175
imp 57176 89
spec 432 466 5378
spec 39309 450 39310
mp 39299 57179 39312
mp 28059 57180 5378
mp 57177 57178 57181
* 4949 5
s 56462
= 57183 57184
imp 57185 89
all 57186
imp 57187 89
imp 57188 89
all 57189
imp 57190 89
* 647 53087
* 51293 57192
+ 57193 5
* 53088 57194
= 57195 57159
imp 57196 89
all 57197
imp 57198 89
* 384 50750
* 42772 57200
+ 57201 1
spec 57189 57202 5378
* 50751 57202
* 52245 57201
s 57205
= 57204 57206
spec 57197 57201 5378
= 57195 1
* 50751 57201
+ 57210 57167
* 53088 57193
+ 57212 57158
= 57213 1
+ 57210 57170
* 53087 53087
* 53087 57216
s 57217
+ 57212 57218
= 57219 1
* 599 57201
s 57221
+ 57210 57222
* 32656 57193
s 57224
+ 57212 57225
= 57226 1
+ 50751 599
* 57228 57201
s 57229
+ 53088 32656
* 57231 57193
s 57232
* 1 57193
s 57234
= 57233 57235
= 1 52274
= 52274 1
+ 384 183
* 57239 598
s 57240
+ 647 384
* 57242 605
s 57243
= 57244 1
+ 50750 599
s 57246
= 1 57231
+ 53088 1
+ 53087 1
s 57250
= 57249 57251
spec 11 50750 5378
spec 57252 599 57253
refl 57228
law 57255
subst 57248 57228 57247 57254 57256
= 57244 208
* 57242 1
+ 657 389
= 57259 57260
* 27755 1
+ 49259 59
= 57262 57263
all 57264
spec 80 384 5378
spec 57265 183 57266
spec 57261 598 57267
refl 57241
law 57269
subst 57258 57240 57246 57268 57270
subst 57245 57247 57228 57257 57271
s 26794
= 52274 57273
+ 384 17
s 57275
= 1 57242
addS 384 17
law 57278
refl 57239
law 57280
subst 57277 57239 57276 57279 57281
= 649 208
+ 647 127
= 1 57284
refl 57275
law 57286
subst 57285 57275 142 5378 57287
refl 647
law 57289
subst 57283 142 57275 57288 57290
subst 35966 57276 57239 57282 57291
refl 52245
law 57293
subst 57274 647 57239 57292 57294
subst 57238 57241 57228 57272 57295
subst 57237 52245 57228 57296 57294
refl 57230
law 57298
subst 57236 57228 52245 57297 57299
+ 57210 57221
s 57301
+ 57212 57224
s 57303
= 57304 208
= 1 57232
* 57231 1
* 53088 1
* 32656 1
+ 57308 57309
= 57307 57310
+ 4949 5
* 57312 1
* 4949 1
+ 57314 59
= 57313 57315
all 57316
spec 80 50751 5378
spec 57317 599 57318
spec 57311 57201 57319
refl 57229
law 57321
subst 57306 57229 57301 57320 57322
refl 57302
law 57324
subst 57305 57301 57229 57323 57325
addS 57210 57221
law 57327
subst 57227 57302 57230 57326 57328
subst 57227 57230 57206 57300 57329
+ 57212 208
= 57219 57331
= 1 57224
= 57224 1
* 183 42772
* 598 57200
* 57335 57336
* 605 57192
* 1 57338
= 57339 57217
* 384 51293
= 1 57341
= 57341 1
* 384 282
* 647 51927
= 57345 657
refl 57344
law 57347
subst 57346 282 598 5378 57348
+ 40883 34476
+ 34466 57350
+ 5 57351
= 1 57345
= 57345 1
+ 5 34466
* 32128 57355
* 32102 55353
= 57357 1
+ 57355 57350
+ 55353 1
+ 17 56620
= 57360 57361
spec 30752 34466 30753
spec 57362 57350 57363
* 51 57355
* 127 57355
+ 57365 57366
* 51 55353
* 142 55353
+ 57368 57369
= 57370 1
+ 57355 57366
+ 55353 57369
= 57373 57360
= 57369 1
+ 34476 40883
spec 51370 40883 51371
* 127 34466
+ 163 57378
* 142 2705
+ 161 57380
= 57381 1
+ 34476 57378
+ 2700 57380
= 57384 51368
= 57380 1
* 5 434
* 17 2577
= 57388 70
refl 57387
law 57390
subst 57389 434 2705 34985 57391
* 34476 17
spec 40949 17 40950
* 163 17
* 161 127
= 57396 1895
refl 57395
law 57398
subst 57397 163 34476 46287 57399
= 1 57396
spec 46293 17 46294
subst 57401 57395 57378 57402 57399
subst 57386 57395 57393 57400 57403
subst 57386 57393 57387 57394 57404
subst 57386 57387 40883 57392 57405
refl 57383
law 57407
subst 57385 57378 40883 57406 57408
+ 1 57380
= 57381 57410
refl 57379
law 57412
subst 57411 163 34476 46287 57413
subst 57382 57383 57376 57409 57414
* 142 25
+ 161 1087
= 57416 57417
* 450 8
+ 2451 2063
= 57419 57420
all 57421
spec 74 127 5378
spec 57422 5 57423
spec 57418 34466 57424
subst 57375 57379 57376 57415 57425
subst 57375 57376 57350 57377 57426
refl 57372
law 57428
subst 57374 57366 57350 57427 57429
+ 1 57369
= 57370 57431
= 57368 1
* 51 34466
+ 248 57434
+ 36448 56074
= 57436 1
+ 5 57434
+ 17 56074
= 57439 25
spec 56 34466 5378
refl 57438
law 57442
subst 57440 57434 34466 57441 57443
+ 1 56074
= 57436 57445
refl 57435
law 57447
subst 57446 248 5 51518 57448
subst 57437 57438 57355 57444 57449
spec 56094 34466 56095
subst 57433 57435 57355 57450 57451
refl 57367
law 57453
subst 57432 57365 57355 57452 57454
subst 57371 57372 57359 57430 57455
spec 51525 57355 51526
subst 57358 57367 57359 57456 57457
subst 57358 57359 57352 57364 57458
* 32128 282
* 32102 51927
= 57461 51523
= 51927 1
* 32668 5
* 32128 17
= 57465 1
+ 248 69
+ 36448 434
= 57468 1
+ 5 69
+ 17 434
= 57471 25
refl 57470
law 57473
subst 57472 69 34466 41381 57474
= 57468 56920
refl 57467
law 57477
subst 57476 248 5 51518 57478
subst 57469 57470 57355 57475 57479
spec 32787 5 32793
subst 57466 57467 57355 57480 57481
= 51927 2136
refl 282
law 57484
subst 57483 183 32668 32845 57485
subst 57463 57464 57355 57482 57486
refl 57460
law 57488
subst 57462 282 57355 57487 57489
* 1 51927
= 57345 57491
subst 57492 384 32128 51543 57348
subst 57354 57460 57356 57490 57493
subst 57354 57356 57352 57459 57494
subst 57353 57344 57352 57495 57348
* 32668 51501
+ 17 2700
* 32128 57498
= 57499 1
+ 34466 40883
+ 51501 57501
+ 2705 56990
+ 57498 57503
= 57504 1
+ 34476 57501
+ 5 57506
+ 2700 57503
+ 17 57508
= 57509 25
= 57508 1
+ 34466 57376
+ 2700 56990
+ 2705 57513
= 57514 56620
refl 57512
law 57516
subst 57515 57376 57350 57377 57517
+ 2700 56620
+ 2705 51368
= 57519 57520
+ 986 8
+ 5 5105
= 57522 57523
all 57524
spec 34 34476 5378
spec 57525 34466 57526
spec 57521 40883 57527
subst 57511 57512 57351 57518 57528
refl 57507
law 57530
subst 57510 57506 57351 57529 57531
+ 57498 1
+ 17 51368
= 57533 57534
spec 30752 34476 30753
spec 57535 57501 57536
subst 57505 57507 57352 57532 57537
* 51 51501
* 17 51501
+ 57539 57540
* 51 57498
* 127 57498
+ 57542 57543
= 57544 1
+ 51501 57540
+ 57498 57543
= 57547 57533
= 57543 1
+ 69 48799
+ 434 48800
= 57551 1
+ 34466 48799
+ 2705 48800
= 57554 56620
refl 57553
law 57556
subst 57555 48799 40883 48805 57557
+ 1 48800
= 57551 57559
refl 57550
law 57561
subst 57560 69 34466 41381 57562
subst 57552 57553 57501 57558 57563
* 127 25
+ 434 339
= 57565 57566
spec 32740 5 32741
spec 57567 34476 57568
subst 57549 57550 57501 57564 57569
refl 57546
law 57571
subst 57548 57540 57501 57570 57572
+ 1 57543
= 57544 57574
= 57542 1
+ 248 56709
* 51 2700
+ 36448 57578
= 57579 1
+ 5 56709
+ 17 57578
= 57582 25
spec 56 34476 5378
refl 57581
law 57585
subst 57583 56709 34476 57584 57586
+ 1 57578
= 57579 57588
refl 57577
law 57590
subst 57589 248 5 51518 57591
subst 57580 57581 51501 57587 57592
spec 56094 34476 56095
subst 57576 57577 51501 57593 57594
refl 57541
law 57596
subst 57575 57539 51501 57595 57597
subst 57545 57546 57502 57573 57598
spec 32787 51501 32793
subst 57500 57541 57502 57599 57600
subst 57500 57502 57352 57538 57601
* 32668 42772
* 32128 51293
= 57604 32785
refl 57603
law 57606
subst 57605 42772 51501 51547 57607
* 1 51293
= 57341 57609
refl 57335
law 57611
subst 57610 183 32668 32845 57612
subst 57343 57603 57497 57608 57613
subst 57343 57497 57352 57602 57614
subst 57343 57352 57344 57496 57615
subst 57343 57344 50750 57349 57616
subst 57342 57335 50750 57617 57612
* 53087 1
= 57619 57217
= 1 57338
= 57338 1
* 598 384
* 57623 50750
* 605 647
* 57625 53087
* 1 53087
= 57626 57627
spec 26795 384 26796
refl 57624
law 57630
subst 57628 57623 50750 57629 57631
= 1 57626
* 57625 1
* 605 657
= 57634 57635
spec 43542 384 43543
spec 57636 50750 57637
subst 57633 57624 57336 57638 57631
subst 57622 57624 57168 57632 57639
refl 57336
law 57641
subst 57621 57336 57168 57640 57642
refl 57169
law 57644
subst 57620 57168 57336 57643 57645
subst 57340 50750 57335 57618 57646
* 51293 1
* 32656 57648
* 57341 2841
= 57649 57650
* 52229 59
* 654 26923
= 57652 57653
all 57654
* 47510 59
* 1048 70
= 57656 57657
all 57658
all 57659
spec 440 183 5378
spec 57660 598 57661
spec 57655 42772 57662
spec 57651 57200 57663
subst 57334 57337 57169 57647 57664
refl 57221
law 57666
subst 57333 57221 57169 57665 57667
refl 57215
law 57669
subst 57332 57169 57221 57668 57670
subst 57220 57223 57206 57330 57671
+ 57212 1
= 57213 57673
refl 57211
law 57675
subst 57674 57167 57170 5378 57676
subst 57214 57215 57206 57672 57677
+ 57193 1
* 53088 57679
+ 57212 57308
= 57680 57681
* 4949 8
+ 57183 57314
= 57683 57684
all 57685
spec 74 50751 5378
spec 57686 57201 57687
spec 57682 1 57688
subst 57209 57211 57206 57678 57689
mp 57207 57208 57690
intro 57691
mp 57199 57203 57692
intro 57693
mp 57191 5378 57694
intro 57695
gen 57696
mp 57173 57182 57697
intro 57698
dne 57699
mp 57166 5378 57700
intro 57701
gen 57702
mp 57092 57157 57703
intro 57704
dne 57705
mp 57089 5378 57706
intro 57707
gen 57708
mp 464 5378 57709
intro 57710
dne 57711
intro 57712
intro 57713
intro 57714
intro 57715
gen 57716
gen 57717
gen 57718
gen 57719
mp 487 57079 57720
intro 57721
* 2577 69
= 57723 1
* 127 83
* 127 69
* 142 57726
= 57727 1
* 127 34481
* 161 163
= 1 57730
spec 46293 70 46294
refl 436
law 57733
subst 57731 436 57729 57732 57734
= 57727 1087
= 57726 1
= 1 48806
= 48806 1
= 48806 70
refl 34481
law 57741
subst 57740 70 2136 41491 57742
subst 57739 57024 56892 57043 57743
subst 57738 34481 56892 57744 57742
* 17 64
= 57378 1
= 57387 59
refl 2937
law 57749
subst 57748 69 34466 41381 57750
* 2136 5
spec 41854 5 41855
* 70 5
= 57395 2136
refl 57754
law 57756
subst 57755 70 2136 41491 57757
= 1 57395
spec 34498 5 41866
subst 57759 57754 57746 57760 57757
subst 57747 57754 57752 57758 57761
subst 57747 57752 2937 57753 57762
subst 57747 2937 56892 57751 57763
= 57726 339
refl 83
law 57766
subst 57765 59 64 34491 57767
subst 57737 57746 56892 57764 57768
subst 57737 56892 34481 57745 57769
refl 57725
law 57771
subst 57736 83 34481 57770 57772
subst 57728 57729 436 57735 57773
spec 56011 59 56012
subst 57724 57725 436 57774 57775
gen 57776
gen 57777
gen 57778
gen 57779
mp 441 57722 57780
intro 57781
* 17 56560
s 57783
= 1364 57784
imp 57785 89
all 57786
imp 57787 89
s 59
* 6 57789
= 57790 427
spec 57786 57789 5378
s 64
* 208 57793
* 1 1
* 1 57795
s 57796
= 57794 57797
* 6 5
s 57799
* 34807 57800
= 57801 1
+ 57795 57796
+ 57795 57803
+ 57795 57804
+ 1 57805
+ 1 57806
+ 1 57807
+ 51 57808
+ 51 57809
* 208 208
* 208 57811
s 57812
* 6 6
* 6 57814
s 57815
= 1 57816
= 57816 1
+ 57809 51
+ 425 426
+ 425 57820
+ 425 57821
+ 5 57822
+ 5 57823
+ 5 57824
+ 51 57825
+ 57826 51
= 57827 1
+ 57808 51
+ 51 57829
+ 57825 51
+ 51 57831
= 57832 317
= 57831 1
+ 51 57807
+ 1 57835
spec 30665 57807 30667
+ 57807 51
+ 1 57838
+ 57824 51
+ 5 57840
= 57841 8
= 57840 1
+ 51 57806
+ 1 57844
spec 30665 57806 30667
+ 57806 51
+ 1 57847
+ 57823 51
+ 5 57849
= 57850 8
= 57849 1
+ 51 57805
+ 1 57853
spec 30665 57805 30667
+ 57805 51
+ 1 57856
+ 57822 51
+ 5 57858
= 57859 8
= 57858 1
+ 51 57804
+ 57795 57862
+ 425 317
+ 425 1
+ 51 57865
= 57864 57866
+ 56560 8
+ 56560 1
+ 5 57869
= 57868 57870
all 57871
spec 34 57795 5378
spec 57872 51 57873
spec 57867 57804 57874
+ 57804 51
+ 57795 57876
+ 57821 51
+ 425 57878
= 57879 57865
= 57878 1
+ 51 57803
+ 57795 57882
spec 57867 57803 57874
+ 57803 51
+ 57795 57885
+ 57820 51
+ 425 57887
= 57888 57865
= 57887 1
+ 51 57796
+ 57795 57891
spec 57867 57796 57874
+ 57796 51
+ 57795 57894
+ 426 51
+ 425 57896
= 57897 57865
+ 426 1
+ 1 426
= 57899 57900
spec 15 57796 5378
spec 57901 51 57902
refl 57895
law 57904
subst 57898 57894 57891 57903 57905
+ 57820 1
+ 425 57899
= 57907 57908
+ 56560 5
+ 57910 1
= 57911 57868
all 57912
spec 23 57795 5378
spec 57913 57796 57914
spec 57909 51 57915
subst 57890 57895 57892 57906 57916
subst 57890 57892 57882 57893 57917
refl 57886
law 57919
subst 57889 57885 57882 57918 57920
+ 57821 1
+ 425 57907
= 57922 57923
spec 57913 57803 57914
spec 57924 51 57925
subst 57881 57886 57883 57921 57926
subst 57881 57883 57862 57884 57927
refl 57877
law 57929
subst 57880 57876 57862 57928 57930
+ 57822 1
+ 425 57922
= 57932 57933
spec 57913 57804 57914
spec 57934 51 57935
subst 57861 57877 57863 57931 57936
subst 57861 57863 57853 57875 57937
refl 57857
law 57939
subst 57860 57856 57853 57938 57940
+ 57823 1
+ 5 57932
= 57942 57943
spec 22 57805 30689
spec 57944 51 57945
subst 57852 57857 57854 57941 57946
subst 57852 57854 57844 57855 57947
refl 57848
law 57949
subst 57851 57847 57844 57948 57950
+ 57824 1
+ 5 57942
= 57952 57953
spec 22 57806 30689
spec 57954 51 57955
subst 57843 57848 57845 57951 57956
subst 57843 57845 57835 57846 57957
refl 57839
law 57959
subst 57842 57838 57835 57958 57960
+ 57825 1
+ 5 57952
= 57962 57963
spec 22 57807 30689
spec 57964 51 57965
subst 57834 57839 57836 57961 57966
subst 57834 57836 57809 57837 57967
refl 57830
law 57969
subst 57833 57829 57809 57968 57970
+ 57826 1
+ 51 57962
= 57972 57973
spec 32708 57808 32709
spec 57974 51 57975
subst 57828 57830 57810 57971 57976
s 57809
= 1 57827
+ 57809 0
s 57980
+ 57826 0
s 57982
= 57983 208
add0 57809
law 57985
refl 57981
law 57987
subst 57984 57980 57809 57986 57988
addS 57809 0
law 57990
subst 57828 57981 57978 57989 57991
refl 57819
law 57993
subst 57979 57819 57978 57992 57994
= 57816 208
= 57815 1
+ 1 57795
+ 1 57998
+ 51 57999
* 317 58000
+ 5 425
+ 5 58002
+ 51 58003
* 32705 58004
= 58005 1
+ 1 57804
+ 58000 58007
+ 5 57821
+ 58004 58009
= 58010 1
+ 57999 58007
+ 51 58012
+ 58003 58009
+ 51 58014
= 58015 317
= 58014 1
+ 57998 58007
+ 1 58018
+ 58002 58009
+ 5 58020
= 58021 8
= 58020 1
+ 57795 58007
+ 1 58024
+ 425 58009
+ 5 58026
= 58027 8
+ 425 8
+ 5 57865
= 58029 58030
spec 57872 1 57873
spec 58031 57804 58032
refl 58025
law 58034
subst 58028 58024 57806 58033 58035
+ 58002 1
= 58037 58030
spec 22 57795 30689
spec 58038 58007 58039
subst 58023 58025 57807 58036 58040
refl 58019
law 58042
subst 58022 58018 57807 58041 58043
+ 58003 1
+ 5 58037
= 58045 58046
spec 22 57998 30689
spec 58047 58007 58048
subst 58017 58019 57808 58044 58049
refl 58013
law 58051
subst 58016 58012 57808 58050 58052
+ 58004 1
+ 51 58045
= 58054 58055
spec 32708 57999 32709
spec 58056 58007 58057
subst 58011 58013 57809 58053 58058
* 51 58000
* 1 58000
+ 58060 58061
* 51 58004
* 5 58004
+ 58063 58064
= 58065 1
+ 58000 58061
+ 58004 58064
= 58068 58054
= 58064 1
* 1 57999
+ 52 58071
* 5 58003
+ 54793 58073
= 58074 1
+ 1 58071
+ 5 58073
= 58077 8
= 58073 1
* 1 57998
+ 57795 58080
* 5 58002
+ 425 58082
= 58083 57865
* 5 8
+ 425 59
= 58085 58086
spec 73 1 54845
spec 58087 57795 58088
refl 58081
law 58090
subst 58084 58080 57803 58089 58091
spec 58087 57998 58088
subst 58079 58081 57804 58092 58093
refl 58076
law 58095
subst 58078 58071 57804 58094 58096
+ 1 58073
= 58074 58098
refl 58072
law 58100
subst 58099 52 1 54853 58101
subst 58075 58076 58007 58097 58102
spec 54860 57999 54861
subst 58070 58072 58007 58103 58104
refl 58067
law 58106
subst 58069 58061 58007 58105 58107
+ 1 58064
= 58065 58109
= 58063 1
* 51 57999
+ 32751 58112
* 51 58003
+ 32751 58114
= 58115 1
+ 51 58112
+ 51 58114
= 58118 317
= 58114 1
* 51 57998
+ 55 58121
* 51 58002
+ 248 58123
= 58124 1
+ 1 58121
+ 5 58123
= 58127 8
= 58123 1
* 51 57795
+ 55 58130
* 51 425
+ 248 58132
= 58133 1
+ 1 58130
+ 5 58132
= 58136 8
spec 56 57795 5378
refl 58135
law 58139
subst 58137 58130 57795 58138 58140
+ 1 58132
= 58133 58142
refl 58131
law 58144
subst 58143 55 1 33392 58145
subst 58134 58135 57998 58141 58146
spec 32776 1 32777
spec 32775 57795 58148
subst 58129 58131 57998 58147 58149
refl 58126
law 58151
subst 58128 58121 57998 58150 58152
+ 1 58123
= 58124 58154
refl 58122
law 58156
subst 58155 55 1 33392 58157
subst 58125 58126 57999 58153 58158
spec 32775 57998 58148
subst 58120 58122 57999 58159 58160
refl 58117
law 58162
subst 58119 58112 57999 58161 58163
+ 1 58114
= 58115 58165
refl 58113
law 58167
subst 58166 32751 51 32765 58168
subst 58116 58117 58000 58164 58169
spec 32772 57999 32778
subst 58111 58113 58000 58170 58171
refl 58062
law 58173
subst 58110 58060 58000 58172 58174
subst 58066 58067 58008 58108 58175
spec 32791 1 32792
spec 32790 58000 58177
subst 58006 58062 58008 58176 58178
subst 58006 58008 57809 58059 58179
* 317 57811
* 32705 57814
= 58182 32788
= 57814 1
* 317 317
* 32705 32705
= 58186 1
+ 317 57998
spec 32707 57998 57144
* 1 317
+ 32770 58190
* 51 32705
* 5 32705
+ 58192 58193
= 58194 1
+ 317 58190
+ 32705 58193
= 58197 32706
= 58193 1
+ 52 57795
+ 54793 425
+ 1 425
= 58201 58202
refl 58200
law 58204
subst 58203 52 1 54853 58205
spec 54860 1 54861
subst 58199 58200 57998 58206 58207
refl 58196
law 58209
subst 58198 58190 57998 58208 58210
+ 1 58193
= 58194 58212
= 58192 1
+ 32751 248
= 58215 1
+ 51 55
+ 51 248
= 58218 317
refl 58217
law 58220
subst 58219 55 1 33392 58221
+ 1 248
= 58215 58223
refl 32771
law 58225
subst 58224 32751 51 32765 58226
subst 58216 58217 317 58222 58227
spec 32772 1 32778
subst 58214 32771 317 58228 58229
refl 58191
law 58231
subst 58213 32770 317 58230 58232
subst 58195 58196 58188 58211 58233
spec 32790 317 58177
subst 58187 58191 58188 58234 58235
subst 58187 58188 58000 58189 58236
* 317 208
* 32705 6
= 58239 32788
refl 58238
law 58241
subst 58240 208 317 49951 58242
* 1 6
= 57814 58244
refl 57811
law 58246
subst 58245 208 317 49951 58247
subst 58184 58238 58185 58243 58248
subst 58184 58185 58000 58237 58249
refl 58181
law 58251
subst 58183 57811 58000 58250 58252
* 1 57814
= 57815 58254
refl 57812
law 58256
subst 58255 208 317 49951 58257
subst 57997 58181 58001 58253 58258
subst 57997 58001 57809 58180 58259
refl 57813
law 58261
subst 57996 57812 57809 58260 58262
subst 57818 57978 57819 57995 58263
subst 57818 57819 57810 57977 58264
subst 57817 57813 57810 58265 58262
+ 51 317
+ 51 57998
* 58267 58268
+ 51 32705
+ 51 58002
* 58270 58271
= 58272 1
+ 1 58007
+ 51 58274
+ 58268 58275
+ 5 58009
+ 51 58277
+ 58271 58278
= 58279 1
+ 57998 58275
+ 51 58281
+ 58002 58278
+ 51 58283
= 58284 317
= 58283 1
+ 57795 58275
+ 1 58287
+ 425 58278
+ 5 58289
= 58290 8
= 58289 1
+ 57795 58274
+ 51 58293
+ 425 58277
+ 51 58295
= 58296 317
= 58295 1
spec 58031 58007 58032
subst 58298 58025 57807 58036 58299
refl 58294
law 58301
subst 58297 58293 57807 58300 58302
spec 57867 58274 57874
subst 58292 58294 57835 58303 58304
refl 58288
law 58306
subst 58291 58287 57835 58305 58307
spec 58038 58275 58039
subst 58286 58288 57836 58308 58309
subst 58286 57836 57809 57837 58310
refl 58282
law 58312
subst 58285 58281 57809 58311 58313
+ 58271 1
+ 51 58037
= 58315 58316
spec 32708 57998 32709
spec 58317 58275 58318
subst 58280 58282 57810 58314 58319
* 51 58268
* 317 58268
+ 58321 58322
* 51 58271
* 32705 58271
+ 58324 58325
= 58326 1
+ 58268 58322
+ 58271 58325
= 58329 58315
= 58325 1
+ 1 57803
+ 58268 58332
+ 5 57820
+ 58271 58334
= 58335 1
+ 57998 58332
+ 51 58337
+ 58002 58334
+ 51 58339
= 58340 317
= 58339 1
+ 57795 58332
+ 1 58343
+ 425 58334
+ 5 58345
= 58346 8
spec 58031 57803 58032
refl 58344
law 58349
subst 58347 58343 58007 58348 58350
spec 58038 58332 58039
subst 58342 58344 58274 58351 58352
refl 58338
law 58354
subst 58341 58337 58274 58353 58355
spec 58317 58332 58318
subst 58336 58338 58275 58356 58357
* 1 58268
+ 58321 58359
* 5 58271
+ 58324 58361
= 58362 1
+ 58268 58359
+ 58271 58361
= 58365 58315
= 58361 1
+ 52 58080
+ 54793 58082
= 58369 1
+ 1 58080
+ 5 58082
= 58372 8
refl 58371
law 58374
subst 58373 58080 57803 58089 58375
+ 1 58082
= 58369 58377
refl 58368
law 58379
subst 58378 52 1 54853 58380
subst 58370 58371 58332 58376 58381
spec 54860 57998 54861
subst 58367 58368 58332 58382 58383
refl 58364
law 58385
subst 58366 58359 58332 58384 58386
+ 1 58361
= 58362 58388
= 58324 1
+ 32751 58121
+ 32751 58123
= 58392 1
+ 51 58121
+ 51 58123
= 58395 317
refl 58394
law 58397
subst 58396 58121 57998 58150 58398
= 58392 58154
refl 58391
law 58401
subst 58400 32751 51 32765 58402
subst 58393 58394 58268 58399 58403
spec 32772 57998 32778
subst 58390 58391 58268 58404 58405
refl 58360
law 58407
subst 58389 58321 58268 58406 58408
subst 58363 58364 58333 58387 58409
spec 32790 58268 58177
subst 58331 58360 58333 58410 58411
subst 58331 58333 58275 58358 58412
refl 58328
law 58414
subst 58330 58322 58275 58413 58415
+ 1 58325
= 58326 58417
refl 58323
law 58419
subst 58418 58321 58268 58406 58420
subst 58327 58328 58276 58416 58421
* 58270 1
+ 55 32788
= 58423 58424
spec 32791 317 32792
spec 58425 58268 58426
subst 58273 58323 58276 58422 58427
subst 58273 58276 57810 58320 58428
* 208 1
s 58430
* 58267 58431
* 58270 57800
= 58433 58423
= 57800 1
+ 57998 51
+ 58002 51
= 58437 1
+ 51 57795
+ 1 58439
spec 30665 57795 30667
+ 57795 51
+ 1 58442
+ 425 51
+ 5 58444
= 58445 8
= 57865 58202
spec 15 57795 5378
spec 58447 51 58448
refl 58443
law 58450
subst 58446 58442 58439 58449 58451
spec 58038 51 58039
subst 58438 58443 58440 58452 58453
subst 58438 58440 58268 58441 58454
s 57998
= 1 58437
+ 57998 0
s 58458
+ 58002 0
s 58460
= 58461 208
add0 57998
law 58463
refl 58459
law 58465
subst 58462 58458 57998 58464 58466
addS 57998 0
law 58468
subst 58438 58459 58456 58467 58469
refl 58436
law 58471
subst 58457 58436 58456 58470 58472
= 57800 208
= 57799 1
* 317 1
* 32705 5
= 58477 1
+ 55 57795
+ 248 425
= 58480 58202
refl 58479
law 58482
subst 58481 55 1 33392 58483
spec 32790 1 58177
subst 58478 58479 57998 58484 58485
= 57799 64
refl 58430
law 58488
subst 58487 208 317 49951 58489
subst 58475 58476 57998 58486 58490
refl 58431
law 58492
subst 58474 58430 57998 58491 58493
subst 58435 58456 58436 58473 58494
subst 58435 58436 58268 58455 58495
refl 58432
law 58497
subst 58434 58431 58268 58496 58498
* 1 57800
= 57801 58500
s 208
= 34807 1
+ 317 51
+ 32705 51
= 58505 1
+ 51 3950
+ 51 49929
= 58508 317
refl 58507
law 58510
subst 58509 3950 317 49928 58511
spec 32707 51 57144
subst 58506 58507 58267 58512 58513
s 317
= 1 58505
+ 317 0
s 58517
+ 32705 0
s 58519
= 58520 208
add0 317
law 58522
refl 58518
law 58524
subst 58521 58517 317 58523 58525
addS 317 0
law 58527
subst 58506 58518 58515 58526 58528
refl 58504
law 58530
subst 58516 58504 58515 58529 58531
= 34807 208
refl 58502
law 58534
subst 58533 208 317 49951 58535
subst 58503 58515 58504 58532 58536
subst 58503 58504 58267 58514 58537
* 58502 58431
refl 58539
law 58540
subst 58501 58502 58267 58538 58541
subst 57802 58432 58269 58499 58542
subst 57802 58269 57810 58429 58543
subst 57802 57810 57813 58266 58544
subst 57798 208 5 44802 58545
mp 57791 57792 58546
intro 58547
mp 57788 5378 58548
intro 58549
gen 58550
mp 211 44795 58551
intro 58552
dne 58553
intro 58554
gen 58555
mp 433 57782 58556
intro 58557
spec 213 1 5378
mp 207 58559 36120
intro 58560
gen 58561
mp 424 58558 58562
intro 58563
imp 411 89
all 58565
= 53466 17
imp 58567 89
all 58568
imp 58569 89
imp 58570 89
imp 702 58571
imp 58572 89
imp 58573 89
all 58574
imp 58575 89
* 208 5
spec 401 58577 5378
spec 58576 17 58578
imp 710 89
all 58580
imp 58581 89
spec 58580 1 5378
imp 53473 710
* 467 1
+ 58585 5
= 58586 598
imp 58587 89
all 58588
imp 58589 89
imp 58590 89
imp 50486 58591
imp 58592 89
imp 58593 50495
all 58594
= 404 605
imp 58596 89
all 58597
imp 58598 89
imp 58599 89
imp 272 58600
imp 58601 89
= 605 274
imp 58603 89
all 58604
imp 58605 89
imp 58606 89
imp 272 58607
imp 58608 89
imp 58602 58609
all 58610
all 58611
spec 415 127 5378
spec 58612 17 58613
spec 58595 5 58614
spec 58584 1 58615
mp 411 58616 5378
mp 281 58583 58617
intro 58618
mp 58582 5378 58619
intro 58620
gen 58621
mp 58566 58579 58622
intro 58623
dne 58624
gen 58625
gen 58626
gen 58627
mp 422 58564 58628
intro 58629
mp 410 5378 53608
intro 58631
dne 58632
mp 272 5378 58633
mp 408 5378 5378
intro 58635
intro 58636
mp 410 5378 58637
intro 58638
dne 58639
spec 550 1 5378
= 1 53621
subst 58642 404 142 5378 53629
subst 19662 404 274 53630 58643
mp 275 58641 58644
intro 58645
mp 552 5378 58646
intro 58647
gen 58648
mp 407 58640 58649
intro 58650
dne 58651
mp 278 58634 58652
intro 58653
intro 58654
gen 58655
gen 58656
gen 58657
gen 58658
mp 416 58630 58659
intro 58660
= 390 183
imp 58662 89
all 58663
imp 58664 89
imp 58665 89
imp 388 58666
imp 58667 89
imp 58668 89
all 58669
imp 58670 89
imp 400 58671
all 58672
= 44807 0
imp 58674 89
all 58675
imp 58676 89
imp 58677 89
imp 44806 58678
imp 58679 89
imp 58680 89
all 58681
imp 58682 89
ind 400
+ 58 0
= 58685 0
imp 58686 89
all 58687
imp 58688 89
imp 58689 89
imp 321 58690
imp 58691 89
spec 58681 0 5378
mp 321 5378 57094
* 208 0
+ 58695 0
= 58696 0
spec 58687 0 5378
* 6 0
+ 58699 0
= 58700 1
mul0 208
law 58702
add0 58695
law 58704
subst 58701 58695 0 58703 58705
mp 58697 58698 58706
intro 58707
mp 58689 58694 58708
intro 58709
mp 58692 58693 58710
intro 58711
mp 58683 58684 58712
+ 657 5
= 58714 384
imp 58715 89
all 58716
imp 58717 89
imp 58718 89
imp 42026 58719
imp 58720 89
imp 58721 89
all 58722
imp 58723 89
mp 394 5378 5378
intro 58725
intro 58726
mp 396 5378 58727
intro 58728
dne 58729
+ 49259 5
= 58731 647
imp 58732 89
all 58733
imp 58734 89
imp 58735 89
imp 44833 58736
imp 58737 89
imp 58738 89
all 58739
imp 58740 89
= 6 384
imp 58742 89
= 50694 647
imp 58744 89
all 58745
imp 58746 89
+ 657 183
= 58748 384
imp 58749 89
all 58750
imp 58751 89
imp 58752 89
imp 58747 58753
imp 58754 89
spec 58739 6 5378
imp 57123 89
= 50699 5
imp 58758 89
all 58759
imp 58760 89
imp 58757 58761
imp 36072 58762
spec 225 6 5378
spec 58763 384 58764
mp 52852 58765 5378
mp 58743 58766 5378
mp 58747 5378 58767
+ 389 6
= 58769 183
spec 58750 1 5378
+ 654 183
= 58772 1
s 390
s 53651
= 58775 208
refl 58774
law 58777
subst 58776 390 17 5378 58778
addS 389 5
law 58780
subst 58773 58774 183 58779 58781
mp 58770 58771 58782
intro 58783
mp 58752 58768 58784
intro 58785
mp 58755 58756 58786
intro 58787
mp 58741 5378 58788
intro 58789
+ 657 0
= 58791 384
imp 58792 89
all 58793
imp 58794 89
imp 58795 89
imp 39303 58796
imp 58797 89
spec 58739 0 5378
spec 321 127 5378
mp 39303 5378 58800
* 384 208
+ 58802 0
= 58803 183
spec 58793 208 5378
+ 54066 0
= 58806 1
+ 389 384
= 53912 1
+ 64 1
+ 64 183
= 58810 58811
= 1 647
= 1 183
refl 6
law 58815
subst 58814 6 384 5378 58816
refl 384
law 58818
subst 58813 384 6 58817 58819
+ 58 6
refl 58821
law 58822
subst 58812 6 384 58820 58823
subst 58809 58769 183 58782 58824
mulS 384 1
law 58826
add0 58802
law 58828
subst 58807 58802 58808 58827 58829
subst 58807 58808 183 58825 58830
mp 58804 58805 58831
intro 58832
mp 58795 58801 58833
intro 58834
mp 58798 58799 58835
intro 58836
mp 58741 5378 58837
intro 58838
mp 58743 58790 58839
intro 58840
dne 58841
mp 58741 5378 58842
intro 58843
gen 58844
mp 393 58730 58845
intro 58846
dne 58847
intro 58848
mp 396 5378 53804
intro 58850
dne 58851
mp 388 58849 58852
mp 58724 5378 58853
intro 58854
gen 58855
mp 399 5378 58856
intro 58857
dne 58858
intro 58859
gen 58860
mp 58673 58713 58861
gen 58862
mp 402 58661 58863
intro 58864
= 8 384
imp 58866 89
all 58867
imp 58868 89
imp 58869 369
imp 330 58870
all 58871
imp 58872 373
imp 58873 89
imp 58874 89
imp 330 58875
imp 58876 89
imp 58877 89
all 58878
imp 58879 89
imp 381 58880
all 58881
imp 2340 369
imp 330 58883
all 58884
imp 58885 215
imp 58886 89
imp 58887 89
imp 330 58888
imp 58889 89
imp 58890 89
all 58891
imp 58892 89
ind 381
= 59 183
imp 58895 89
all 58896
imp 58897 89
imp 2340 58898
imp 330 58899
all 58900
imp 117 89
imp 58901 58902
imp 58903 89
imp 58904 89
imp 321 58905
imp 58906 89
spec 58891 208 5378
= 317 0
imp 58909 89
all 58910
imp 58911 89
spec 196 0 5378
spec 29330 1 29331
spec 29329 0 58914
mp 330 58915 5378
mp 2340 58916 5378
mp 58912 58913 58917
intro 58918
dne 58919
intro 58920
intro 58921
gen 58922
mp 58901 5378 58923
mp 117 58924 53448
intro 58925
mp 58904 58694 58926
intro 58927
mp 58907 58908 58928
intro 58929
mp 58893 58894 58930
= 8 647
imp 58932 89
all 58933
imp 58934 89
imp 58935 369
imp 330 58936
all 58937
imp 721 89
imp 58938 58939
imp 58940 89
imp 58941 89
imp 330 58942
imp 58943 89
imp 58944 89
all 58945
imp 58946 89
* 5 183
= 317 58948
imp 58949 89
all 58950
imp 58951 89
* 17 384
= 59 58953
imp 58954 89
all 58955
imp 58956 89
imp 58869 58957
imp 330 58958
all 58959
= 128 58948
imp 58961 89
all 58962
imp 58963 89
imp 58964 89
imp 58960 58965
imp 58966 89
imp 58967 89
imp 58952 58968
imp 58969 89
spec 58945 58244 5378
spec 336 6 34778
mp 330 58972 5378
spec 321 5 5378
mp 43026 58973 58974
mp 58952 5378 58975
imp 58814 89
spec 41392 183 41394
imp 449 502
imp 330 58979
spec 58980 1 5378
mp 330 58981 5378
spec 352 17 42027
spec 224 183 54157
mp 58869 58984 5378
mp 58977 58985 5378
mp 388 58983 58986
mp 365 58982 58987
mp 369 58978 58988
mp 58957 5378 58989
intro 58990
= 64 58948
spec 58955 5 5378
= 2136 58953
subst 4088 1 183 5378 16211
* 1 384
= 389 58996
spec 66 183 5378
spec 58997 5 58998
subst 58994 183 1 58995 58999
mp 58992 58993 59000
intro 59001
mp 58957 5378 59002
intro 59003
mp 58977 58991 59004
intro 59005
dne 59006
intro 59007
intro 59008
gen 59009
mp 58960 5378 59010
= 8 58948
imp 59012 89
all 59013
imp 59014 89
spec 36155 1 36156
spec 54301 58244 59016
mp 136 59017 5378
spec 360 1 5378
spec 359 6 59019
mp 43026 59020 58974
mp 59015 59018 59021
mp 58964 59011 59022
intro 59023
mp 58967 58976 59024
intro 59025
mp 58970 58971 59026
intro 59027
intro 59028
mp 136 5378 5378
intro 59030
intro 59031
mp 374 5378 59032
intro 59033
dne 59034
mp 136 59029 59035
intro 59036
mp 372 5378 5378
intro 59038
intro 59039
mp 374 5378 59040
intro 59041
dne 59042
mp 372 59037 59043
intro 59044
mp 375 5378 5378
intro 59046
intro 59047
mp 377 5378 59048
intro 59049
dne 59050
mp 375 59045 59051
intro 59052
mp 377 5378 52818
intro 59054
dne 59055
mp 330 59053 59056
intro 59057
mp 378 59058 5378
mp 58947 5378 59059
intro 59060
gen 59061
mp 380 5378 59062
intro 59063
dne 59064
intro 59065
gen 59066
mp 58882 58931 59067
gen 59068
mp 383 58865 59069
intro 59070
+ 32724 1
= 59072 69
imp 59073 89
all 59074
imp 59075 89
= 25 32724
imp 59077 89
all 59078
imp 59079 89
= 128 32726
imp 59081 89
all 59082
imp 59083 89
+ 32726 1
= 59085 5
imp 59086 89
all 59087
imp 59088 89
imp 59089 136
imp 59084 59090
spec 54302 54793 54303
spec 59091 59 59092
= 5 54793
spec 54160 54793 54161
= 1 32724
refl 54793
law 59097
subst 59096 54793 5 46762 59098
mp 59094 59095 59099
mp 59080 59093 59100
= 59085 163
imp 59102 89
all 59103
imp 59104 89
imp 330 59105
imp 41911 59106
= 162 2483
imp 59108 89
all 59109
imp 59110 89
imp 123 59111
imp 54341 59112
all 59113
= 42422 163
imp 59115 89
all 59116
imp 59117 89
imp 123 59118
imp 42735 59119
all 59120
all 59121
spec 172 5 5378
spec 59122 5 59123
spec 59114 51 59124
spec 59107 1 59125
mp 41908 59126 41933
mp 330 59127 5378
mp 59076 59101 59128
intro 59129
gen 59130
gen 59131
mp 361 59071 59132
intro 59133
+ 32823 1
= 59135 49929
imp 59136 89
all 59137
imp 59138 89
= 32912 18
imp 59140 89
all 59141
imp 59142 89
imp 59143 2101
all 59144
spec 181 5 5378
spec 59145 1 59146
spec 179 51 59147
= 184 49929
imp 59149 89
all 59150
imp 59151 89
= 59135 183
imp 59153 89
all 59154
imp 59155 89
+ 31931 1
= 59157 384
imp 59158 89
all 59159
imp 59160 89
= 59157 5
imp 59162 89
all 59163
imp 59164 89
imp 36072 59165
imp 59161 59166
+ 32093 1
= 59168 17
imp 59169 89
all 59170
imp 59171 89
= 59168 5
imp 59173 89
all 59174
imp 59175 89
imp 123 59176
imp 59172 59177
all 59178
spec 140 49929 5378
spec 59179 6 59180
spec 59167 3950 59181
= 49929 6
imp 57126 59165
spec 125 49929 5378
spec 59184 6 59185
subst 58814 6 32705 57137 58816
subst 57126 32705 6 59187 57124
mp 59183 59186 59188
mp 59156 59182 59189
= 7 49929
imp 59191 89
all 59192
imp 59193 89
imp 201 36072
imp 42747 59195
spec 47703 208 47704
spec 59196 3950 59197
mp 188 59198 5378
= 208 3950
spec 49922 3950 49923
subst 49930 3950 317 49928 49942
subst 49921 317 3950 59202 49951
mp 59200 59201 59203
mp 59194 59199 59204
mp 59152 59190 59205
mp 59139 59148 59206
intro 59207
gen 59208
gen 59209
mp 354 59134 59210
intro 59211
= 1087 434
imp 59213 89
all 59214
imp 59215 89
* 127 64
= 59217 69
spec 59214 64 5378
* 142 34466
= 59220 1
* 339 5
* 2483 17
= 59223 2136
refl 59222
law 59225
subst 59224 339 17 5378 59226
= 1 59223
spec 40932 5 40938
subst 59228 59222 59217 59229 59226
subst 59221 59222 69 59227 59230
mp 59218 59219 59231
intro 59232
mp 59216 5378 59233
intro 59234
gen 59235
mp 342 5378 59236
intro 59237
dne 59238
intro 59239
gen 59240
gen 59241
gen 59242
mp 351 59212 59243
intro 59244
+ 32751 1
= 59246 69
imp 59247 89
all 59248
imp 59249 89
= 317 32751
imp 59251 89
all 59252
imp 59253 89
= 59246 5
imp 59255 89
all 59256
imp 59257 89
imp 59258 330
imp 59254 59259
spec 29330 32751 29331
spec 59260 59 59261
= 51 32751
= 51 1
imp 59264 330
spec 125 51 5378
spec 59265 32751 59266
= 1 32751
refl 32751
law 59269
subst 59268 32751 51 32765 59270
mp 59263 59267 59271
mp 59254 59262 59272
= 59246 163
imp 59274 89
all 59275
imp 59276 89
imp 330 59277
imp 579 59278
= 54348 2483
imp 59280 89
all 59281
imp 59282 89
imp 123 59283
imp 445 59284
all 59285
spec 54363 5 54364
spec 59286 51 59287
spec 59279 1 59288
mp 326 59289 5378
mp 330 59290 5378
mp 59250 59273 59291
intro 59292
intro 59293
gen 59294
gen 59295
mp 338 59245 59296
intro 59297
gen 43032
mp 322 59298 59299
intro 59300
= 51 293
imp 59302 89
all 59303
imp 59304 89
imp 59305 89
imp 291 59306
imp 59307 89
imp 51614 59308
imp 266 59309
all 59310
all 59311
imp 59312 51633
imp 59313 89
imp 59314 89
imp 51607 59315
imp 59316 89
imp 59317 89
all 59318
imp 59319 89
spec 314 51 5378
= 284 51674
imp 59322 89
all 59323
imp 59324 89
+ 51679 282
= 51 59326
imp 59327 89
all 59328
imp 59329 89
imp 59330 89
imp 59325 59331
imp 59332 89
imp 51671 59333
imp 266 59334
all 59335
all 59336
imp 59337 51692
imp 59338 89
imp 59339 89
imp 51656 59340
imp 59341 89
spec 59318 51 5378
mp 59337 5378 51793
mp 51656 59344 51765
intro 59345
mp 59339 51766 59346
intro 59347
mp 59342 59343 59348
intro 59349
mp 59320 59321 59350
intro 59351
mp 316 59301 59352
intro 59353
imp 132 89
= 236 235
= 235 46258
imp 59357 42063
imp 57099 59358
= 46258 236
imp 59360 2319
imp 2101 59361
all 59362
spec 241 5 5378
spec 59363 17 59364
spec 59359 1 59365
imp 58939 449
spec 221 17 5378
spec 59367 5 59368
mp 59355 59369 5378
mp 461 59366 59370
* 127 6
= 1 59372
refl 235
law 59374
subst 59373 235 236 5378 59375
mp 59356 59371 59376
subst 1118 5 17 59377 17429
mp 37 5378 59378
intro 59379
= 46258 235
imp 59381 27871
imp 147 59382
* 142 208
= 59384 236
imp 59385 36352
imp 36152 59386
all 59387
spec 241 17 5378
spec 59388 5 59389
spec 59383 1 59390
mp 132 59391 5378
mp 237 59392 5378
mp 37 5378 59393
intro 59394
mp 59355 59380 59395
intro 59396
dne 59397
intro 59398
gen 59399
gen 59400
gen 59401
mp 245 59354 59402
intro 59403
= 58244 0
= 142 143
= 1 35969
refl 32831
law 59408
subst 59407 32831 127 42385 59409
subst 59406 0 1 26060 59410
subst 19782 128 17 5378 59411
intro 59412
= 58810 0
= 55385 0
imp 59415 206
spec 233 64 5378
spec 59416 1 59417
+ 34466 5
= 59419 1
= 1 58948
mulS 1 5
law 59422
refl 58244
law 59424
subst 59421 58244 58810 59423 59425
subst 59420 58244 0 5378 59426
mp 59414 59418 59427
mp 206 59413 59428
intro 59429
+ 59372 58244
+ 59372 0
= 59431 59432
+ 1 58948
= 59434 17436
= 58948 0
imp 59435 59436
+ 1 58953
= 59438 13
= 58953 5
imp 59439 59440
all 59441
spec 46 58244 5378
spec 59442 0 59443
spec 59437 59372 59444
* 142 183
+ 59446 58948
= 59447 1
* 128 6
* 27694 183
= 59450 1
* 17 6
* 127 183
= 59453 1
+ 59446 0
= 1 59455
add0 59372
law 59457
refl 59432
law 59459
subst 59456 59432 59372 59458 59460
= 1 59446
refl 59372
law 59463
subst 59462 59372 59452 5378 59464
subst 59454 59372 59432 59461 59465
* 1 183
= 59450 59467
refl 59449
law 59469
subst 59468 128 17 5378 59470
subst 59451 59452 59432 59466 59471
+ 34476 127
+ 64 59473
+ 1 59474
= 1 59450
* 3878 32705
* 33430 32668
= 59478 1
+ 1 64
+ 59480 59473
+ 57355 1
+ 5 55385
= 59482 59483
spec 22 64 30689
spec 59484 59473 59485
* 1 32705
* 127 32705
+ 59487 59488
* 5 32668
* 142 32668
+ 59490 59491
= 59492 1
+ 59480 59488
+ 57355 59491
= 59495 59482
= 59491 1
+ 127 34476
spec 26891 34476 26892
+ 32726 163
+ 41437 161
= 59501 1
+ 127 163
+ 142 161
= 59504 143
refl 59503
law 59506
subst 59505 163 34476 46287 59507
= 59501 51516
spec 53 127 5378
refl 59500
law 59511
subst 59509 32726 127 59510 59512
subst 59502 59503 59498 59508 59513
* 142 317
+ 41437 1087
= 59515 59516
spec 57422 51 57423
spec 59517 5 59518
subst 59497 59500 59498 59514 59519
subst 59497 59498 59473 59499 59520
refl 59494
law 59522
subst 59496 59488 59473 59521 59523
+ 1 59491
= 59492 59525
= 59490 1
+ 52 64
+ 54793 34466
+ 1 34466
= 59529 59530
refl 59528
law 59532
subst 59531 52 1 54853 59533
spec 54860 5 54861
subst 59527 59528 59480 59534 59535
refl 59489
law 59537
subst 59526 59487 59480 59536 59538
subst 59493 59494 59481 59524 59539
* 33430 1
+ 59 1087
= 59541 59542
spec 79 127 54871
spec 59543 32705 59544
subst 59479 59489 59481 59540 59545
subst 59479 59481 59475 59486 59546
* 3878 6
* 33430 183
= 59549 59541
refl 59548
law 59551
subst 59550 6 32705 57137 59552
spec 26891 1 26892
subst 59468 128 3878 59554 59470
subst 59451 59548 59477 59553 59555
subst 59451 59477 59475 59547 59556
subst 59476 59449 59475 59557 59470
+ 59473 59480
+ 2700 142
+ 59560 57355
= 59561 1
+ 64 127
+ 1 59563
+ 34476 59564
+ 34466 142
+ 5 59566
+ 2700 59567
= 59568 1
+ 34476 59563
+ 1 59570
+ 2700 59566
+ 5 59572
= 59573 8
+ 2700 55385
+ 34466 51368
= 59575 59576
spec 57525 64 57526
spec 59577 127 59578
refl 59571
law 59580
subst 59574 59570 59474 59579 59581
spec 57525 1 57526
spec 56594 59563 59583
subst 59569 59571 59475 59582 59584
+ 127 59480
+ 34476 59586
+ 142 57355
+ 2700 59588
= 59589 51368
= 59588 1
+ 127 64
+ 1 59592
+ 142 34466
+ 5 59594
= 59595 8
spec 26891 64 26892
refl 59593
law 59598
subst 59596 59592 59563 59597 59599
spec 32864 64 37770
subst 59591 59593 59564 59600 59601
refl 59587
law 59603
subst 59590 59586 59564 59602 59604
+ 59560 1
+ 2700 143
= 59606 59607
+ 986 5
+ 59609 1
= 59610 57522
all 59611
spec 23 34476 5378
spec 59612 127 59613
spec 59608 59480 59614
subst 59562 59587 59565 59605 59615
subst 59562 59565 59475 59585 59616
+ 59473 58244
+ 59560 58948
= 59619 59606
= 58948 1
= 58948 59
subst 59622 6 32705 57137 59425
subst 59621 59487 59480 59536 59623
refl 59618
law 59625
subst 59620 58244 59480 59624 59626
= 59447 59434
= 59446 1
= 59446 1087
subst 59630 6 32705 57137 59464
subst 59629 59488 59473 59521 59631
refl 59431
law 59633
subst 59628 59372 59473 59632 59634
subst 59448 59618 59559 59627 59635
subst 59448 59559 59475 59617 59636
subst 59448 59475 59449 59558 59637
subst 59448 59449 59432 59472 59638
mp 59433 59445 59639
mp 59405 59430 59640
mp 27871 5378 59641
intro 59642
gen 59643
mp 131 5378 59644
intro 59645
dne 59646
intro 59647
intro 59648
gen 59649
gen 59650
gen 59651
mp 242 59404 59652
intro 59653
+ 5 208
= 59655 0
= 208 0
imp 59656 59657
imp 232 59658
all 59659
= 17436 0
imp 59661 2185
ind 232
mp 59662 59663 36431
= 9 0
nz 8
law 59666
= 27103 1
+ 17 6
= 1 59669
addS 5 1
law 59671
refl 59655
law 59673
subst 59670 59655 9 59672 59674
subst 59668 59655 0 5378 59675
mp 59665 59667 59676
intro 59677
dne 59678
intro 59679
intro 59680
gen 59681
mp 59660 59664 59682
gen 59683
mp 234 59654 59684
intro 59685
spec 47703 1 47704
spec 36074 5 59687
spec 50967 1 50968
mp 123 59689 5378
mp 202 59690 5378
mp 201 59688 59691
mp 219 59692 5378
mp 51770 51771 59693
intro 59694
dne 59695
intro 59696
intro 59697
gen 59698
gen 59699
mp 230 59686 59700
intro 59701
mp 207 58559 5378
spec 937 1 5378
= 27748 1
= 1 148
refl 150
law 59707
subst 59706 150 17 5378 59708
subst 1238 17 150 59709 15782
= 27748 143
+ 51 3878
+ 127 208
+ 142 6
= 1 59714
= 59714 1
+ 142 32705
= 59717 1
+ 51 27694
= 59719 317
refl 32860
law 59721
subst 59720 128 3878 59554 59722
spec 32106 1 32107
subst 59718 32860 59712 59723 59724
= 59714 143
refl 59713
law 59727
subst 59726 208 317 49951 59728
subst 59716 32859 59712 59725 59729
subst 59715 59713 59712 59730 59728
+ 32128 1
+ 32102 5
= 59733 1
+ 32102 1
= 59735 32105
spec 32708 127 32709
spec 59736 1 59737
subst 59734 32860 59712 59723 59738
= 27748 13
refl 751
law 59741
subst 59740 384 32128 51543 59742
subst 59705 59732 59712 59739 59743
subst 59705 59712 59713 59731 59744
subst 59711 208 5 44802 59745
subst 59705 150 17 59710 59746
mp 3104 59704 59747
intro 59748
mp 939 5378 59749
intro 59750
gen 59751
mp 211 59703 59752
intro 59753
dne 59754
mp 3107 5378 59755
intro 59756
= 127 128
subst 59758 0 1 26060 46797
subst 19149 25 5 5378 59759
mp 37 5378 59760
intro 59761
dne 59762
mp 3107 5378 59763
intro 59764
mp 207 59757 59765
intro 59766
dne 59767
mp 3107 5378 59768
intro 59769
gen 59770
mp 122 5378 59771
intro 59772
dne 59773
intro 59774
intro 59775
gen 59776
gen 59777
mp 226 59702 59778
intro 59779
imp 201 89
= 8 183
imp 59782 89
all 59783
imp 59784 89
imp 59781 59785
all 59786
imp 221 59787
all 59788
imp 112 89
imp 59790 2340
all 59791
ind 221
mp 112 5378 36167
intro 59794
dne 59795
intro 59796
gen 59797
mp 59792 59793 59798
spec 190 1 5378
spec 189 17 59800
spec 59367 1 5378
imp 721 42715
spec 190 17 5378
spec 59803 1 59804
mp 136 59805 5378
subst 31918 208 5 44802 59806
mp 3107 5378 59807
intro 59808
mp 373 59802 59809
mp 365 59801 59810
subst 58935 208 5 44802 59811
mp 41942 5378 59812
intro 59813
gen 59814
mp 211 59703 59815
intro 59816
dne 59817
mp 59785 5378 59818
intro 59819
spec 112 6 5378
subst 58869 0 1 26060 59821
mp 59785 5378 59822
intro 59823
mp 207 59820 59824
intro 59825
dne 59826
intro 59827
gen 59828
intro 59829
gen 59830
mp 59789 59799 59831
mp 222 59780 59832
intro 59833
imp 59657 89
= 6 208
imp 59836 89
all 59837
imp 59838 89
imp 59835 59839
imp 213 59840
all 59841
= 0 208
imp 59843 89
all 59844
imp 59845 89
imp 2194 59846
ind 213
dne 45441
intro 59849
mp 59847 59848 59850
= 208 208
spec 59837 1 5378
refl 208
law 59854
mp 59852 59853 59855
intro 59856
intro 59857
intro 59858
gen 59859
mp 59842 59851 59860
mp 214 59834 59861
intro 59862
mp 201 59688 5378
spec 124 5 25952
subst 1118 5 1 5378 17429
mp 4088 59865 59866
mp 219 59864 59867
mp 51770 51771 59868
intro 59869
intro 59870
gen 59871
gen 59872
mp 205 59863 59873
intro 59874
nz 1
law 59876
= 59655 29637
+ 1 6
= 59879 17436
= 6 0
imp 59880 59881
= 29576 13
= 183 5
imp 59883 59884
all 59885
spec 46 208 5378
spec 59886 0 59887
spec 59882 5 59888
= 59669 1
= 1 32829
refl 29637
law 59892
subst 59891 29637 5 43428 59893
subst 57109 5 29637 59894 5378
+ 17 32705
= 59896 1
spec 30676 1 30682
subst 59897 30664 57106 57116 59898
= 59669 25
subst 59900 208 317 49951 59674
subst 59890 30663 57106 59899 59901
subst 59890 57106 7 57142 59902
subst 59890 7 29637 59895 59903
mp 59878 59889 59904
mp 59657 59877 59905
mp 89 5378 59906
intro 59907
gen 59908
mp 194 5378 59909
intro 59910
dne 59911
intro 59912
gen 59913
mp 197 59875 59914
intro 59915
spec 42745 1 5378
= 27671 208
= 1 150
refl 25
law 59920
subst 59919 25 5 5378 59921
subst 1118 5 25 59922 17429
+ 51 42
= 1 4236
= 4236 1
+ 42 51
+ 28091 51
= 59928 1
+ 1 32668
spec 30665 17 30667
+ 1 32823
+ 5 31931
= 59933 8
refl 59932
law 59935
subst 59934 32823 32668 32826 59936
+ 28091 1
= 59938 30678
spec 22 17 30689
spec 59939 51 59940
subst 59929 59932 59930 59937 59941
subst 59929 59930 59924 59931 59942
s 42
= 1 59928
+ 42 0
s 59946
+ 28091 0
s 59948
= 59949 208
add0 42
law 59951
refl 59947
law 59953
subst 59950 59946 42 59952 59954
addS 42 0
law 59956
subst 59929 59947 59944 59955 59957
refl 59927
law 59959
subst 59945 59927 59944 59958 59960
= 4236 208
refl 27795
law 59963
subst 59962 25 42 43892 59964
subst 59926 59944 59927 59961 59965
subst 59926 59927 59924 59943 59966
subst 59925 27795 59924 59967 59964
+ 32128 5
= 59969 1
+ 51 150
= 59971 317
refl 30675
law 59973
subst 59972 25 42 43892 59974
= 59732 32860
spec 32708 17 32709
spec 59976 1 59977
subst 59970 30675 59924 59975 59978
= 27671 13
refl 184
law 59981
subst 59980 183 32668 32845 59982
subst 27800 57117 59924 59979 59983
subst 27800 59924 27795 59968 59984
subst 59918 25 5 59923 59985
mp 185 59917 59986
intro 59987
mp 42747 5378 59988
intro 59989
gen 59990
mp 122 5378 59991
intro 59992
dne 59993
intro 59994
gen 59995
gen 59996
mp 191 59916 59997
intro 59998
spec 145 1 5378
+ 128 5
= 60001 18
= 32912 128
= 27694 127
imp 60003 60004
= 52390 8
= 3327 5
imp 60006 60007
all 60008
spec 40 128 5378
spec 60009 17 60010
spec 60005 5 60011
+ 27694 17
= 60013 1
+ 1 28091
+ 148 5
= 1 60016
= 60016 1
+ 28267 5
= 60019 1
+ 5 3878
spec 32 127 30772
+ 17 27694
= 60023 25
refl 30678
law 60025
subst 60024 128 3878 59554 60026
+ 28267 1
= 60028 37528
spec 30752 127 30753
spec 60029 1 60030
subst 60020 30678 60021 60027 60031
subst 60020 60021 60015 60022 60032
= 60016 13
refl 174
law 60035
subst 60034 150 28091 44164 60036
subst 60018 59938 60015 60033 60037
subst 60017 174 60015 60038 60036
+ 3878 5
+ 33430 17
= 60041 1
+ 1 150
+ 5 148
= 60044 8
refl 60043
law 60046
subst 60045 150 28091 44164 60047
+ 33430 1
= 60049 32863
spec 22 127 30689
spec 60050 5 60051
subst 60042 60043 60015 60048 60052
= 60013 42
refl 60001
law 60055
subst 60054 128 3878 59554 60056
subst 60014 60040 60015 60053 60057
subst 60014 60015 174 60039 60058
subst 60014 174 18 5378 60059
mp 60002 60012 60060
mp 129 60000 60061
intro 60062
mp 147 5378 60063
intro 60064
gen 60065
mp 177 5378 60066
intro 60067
dne 60068
intro 60069
gen 60070
gen 60071
gen 60072
mp 182 59999 60073
intro 60074
= 27891 161
imp 60076 89
all 60077
imp 60078 89
= 51462 1946
imp 60080 89
all 60081
imp 60082 89
+ 34476 1087
+ 1946 60084
= 60085 161
spec 60081 60084 5378
+ 2700 64
+ 4261 60088
= 60089 1895
= 1 32950
refl 561
law 60092
subst 60091 561 142 5378 60093
subst 3381 142 561 60094 15794
* 32950 5
+ 2700 60096
+ 4261 60097
* 32950 1
= 60098 60099
= 1 27694
refl 128
law 60102
subst 60101 128 17 5378 60103
subst 1238 17 128 60104 15782
= 60098 1
+ 34476 986
+ 34757 60107
+ 64 60108
* 561 128
* 32950 27694
= 1 60111
= 60111 1
* 29908 3878
* 30131 33430
= 60115 1
+ 64 34476
+ 34757 986
+ 60117 60118
+ 34466 2700
+ 1851 3838
+ 60120 60121
= 60122 1
+ 34476 60118
+ 64 60124
+ 2700 60121
+ 34466 60126
= 60127 55385
+ 2700 54677
+ 1851 51368
= 60129 60130
spec 57525 34757 57526
spec 60131 986 60132
refl 60125
law 60134
subst 60128 60124 60108 60133 60135
+ 60120 1
= 60137 59576
spec 55495 34476 55496
spec 60138 60118 60139
subst 60123 60125 60109 60136 60140
* 5 3878
* 450 3878
+ 60142 60143
* 17 33430
* 598 33430
+ 60145 60146
= 60147 1
+ 60117 60143
+ 60120 60146
= 60150 60137
= 60146 1
+ 2063 1946
+ 4258 4261
= 60154 1
+ 34757 1946
+ 1851 4261
= 60157 54677
spec 55220 127 55221
refl 60156
law 60160
subst 60158 1946 986 60159 60161
+ 1 4261
= 60154 60163
refl 60153
law 60165
subst 60164 2063 34757 55222 60166
subst 60155 60156 60118 60162 60167
* 598 8
+ 4258 2263
= 60169 60170
spec 44609 1 44610
spec 60171 127 60172
subst 60152 60153 60118 60168 60173
refl 60149
law 60175
subst 60151 60143 60118 60174 60176
+ 1 60146
= 60147 60178
= 60145 1
+ 59 34476
+ 69 2700
= 60182 51369
refl 60181
law 60184
subst 60183 59 64 34491 60185
spec 54809 1 54810
spec 72 127 60187
subst 60180 60181 60117 60186 60188
refl 60144
law 60190
subst 60179 60142 60117 60189 60191
subst 60148 60149 60119 60177 60192
* 30131 1
+ 70 2263
= 60194 60195
* 150 1
+ 339 59
= 60197 60198
all 60199
spec 80 5 5378
spec 60200 450 60201
spec 60196 3878 60202
subst 60116 60144 60119 60193 60203
subst 60116 60119 60109 60141 60204
* 29908 128
* 30131 27694
= 60207 60194
refl 60206
law 60209
subst 60208 128 3878 59554 60210
* 1 27694
= 60111 60212
spec 26932 5 26933
refl 60110
law 60215
subst 60213 561 29908 60214 60216
subst 60113 60206 60114 60211 60217
subst 60113 60114 60109 60205 60218
subst 60112 60110 60109 60219 60216
+ 34757 34476
+ 64 60221
+ 986 60222
+ 1851 2700
+ 34466 60224
+ 3838 60225
= 60226 1
+ 986 60221
+ 64 60228
+ 3838 60224
+ 34466 60230
= 60231 55385
= 60230 1
+ 986 34476
+ 34757 60234
+ 3838 2700
+ 1851 60236
= 60237 54677
+ 3838 1
+ 1 3838
= 60239 60240
spec 15 986 5378
spec 60241 34476 60242
refl 60235
law 60244
subst 60238 60234 60107 60243 60245
+ 3838 54677
+ 1851 60239
= 60247 60248
+ 24649 8
+ 5 26788
= 60250 60251
all 60252
spec 34 986 5378
spec 60253 34757 60254
spec 60249 34476 60255
subst 60233 60235 60108 60246 60256
refl 60229
law 60258
subst 60232 60228 60108 60257 60259
+ 3838 55385
+ 34466 60239
= 60261 60262
spec 60253 64 60254
spec 60263 60221 60264
subst 60227 60229 60109 60260 60265
* 561 1
+ 34476 60267
+ 986 60268
+ 3838 60097
= 60270 60239
= 60097 1
+ 64 34757
+ 34476 60273
+ 34466 1851
+ 2700 60275
= 60276 1
+ 34476 34757
+ 64 60278
+ 2700 1851
+ 34466 60280
= 60281 55385
spec 51370 34757 51371
refl 60279
law 60284
subst 60282 60278 60221 60283 60285
spec 59577 34757 59578
subst 60277 60279 60222 60286 60287
= 60097 51368
= 60096 1
* 29908 1
* 30131 5
= 60292 1
+ 59 2063
+ 69 4258
= 60295 1
+ 64 2063
+ 34466 4258
= 60298 55385
refl 60297
law 60300
subst 60299 2063 34757 55222 60301
= 60295 44578
refl 60294
law 60304
subst 60303 59 64 34491 60305
subst 60296 60297 60273 60302 60306
spec 60196 1 60202
subst 60293 60294 60273 60307 60308
= 60096 64
refl 60267
law 60311
subst 60310 561 29908 60214 60312
subst 60290 60291 60273 60309 60313
refl 60268
law 60315
subst 60289 60267 60273 60314 60316
subst 60272 60274 60222 60288 60317
refl 60269
law 60319
subst 60271 60268 60222 60318 60320
+ 1 60097
= 60098 60322
+ 1946 60268
refl 60324
law 60325
subst 60323 1946 986 60159 60326
subst 60106 60269 60223 60321 60327
subst 60106 60223 60109 60266 60328
subst 60106 60109 60110 60220 60329
subst 60100 128 17 60105 60330
subst 60090 561 142 60095 60331
mp 60086 60087 60332
intro 60333
mp 60083 5378 60334
intro 60335
gen 60336
mp 131 5378 60337
intro 60338
dne 60339
mp 60079 5378 60340
intro 60341
gen 60342
mp 146 5378 60343
intro 60344
dne 60345
intro 60346
intro 60347
gen 60348
gen 60349
gen 60350
gen 60351
mp 173 60075 60352
intro 60353
+ 1525 1
= 60355 148
imp 60356 89
all 60357
imp 60358 89
+ 1949 1
= 60360 1525
imp 60361 89
all 60362
imp 60363 89
+ 1525 8
= 60365 148
spec 60362 8 5378
+ 1949 18
= 60368 3878
+ 32950 1
= 60368 60370
= 60368 1
+ 5 47009
+ 1 60373
+ 561 128
+ 32950 27694
= 1 60376
= 60376 1
+ 29908 3878
+ 30131 33430
= 60380 1
+ 1 47009
+ 5 60382
spec 32 47009 30772
+ 450 3878
+ 5 60385
+ 598 33430
+ 17 60387
= 60388 25
= 60387 1
+ 1 1525
+ 5 1949
= 60392 8
spec 26932 127 26933
refl 60391
law 60395
subst 60393 1525 47009 60394 60396
spec 27242 127 37761
subst 60390 60391 60382 60397 60398
refl 60386
law 60400
subst 60389 60385 60382 60399 60401
spec 30750 3878 30754
subst 60381 60386 60383 60402 60403
subst 60381 60383 60374 60384 60404
+ 29908 128
+ 30131 27694
= 60407 30748
refl 60406
law 60409
subst 60408 128 3878 59554 60410
+ 1 27694
= 60376 60412
refl 60375
law 60414
subst 60413 561 29908 60214 60415
subst 60378 60406 60379 60411 60416
subst 60378 60379 60374 60405 60417
subst 60377 60375 60374 60418 60415
+ 47009 13
+ 142 598
+ 60421 30658
= 60422 1
+ 127 30650
+ 142 30733
= 60425 1
+ 127 29908
+ 1 60427
+ 142 30131
+ 5 60429
= 60430 8
spec 37529 450 37530
refl 60428
law 60433
subst 60431 60427 60373 60432 60434
spec 32864 29908 37770
subst 60426 60428 60374 60435 60436
+ 450 13
+ 127 60438
+ 598 30658
+ 142 60440
= 60441 143
= 60440 1
+ 1 561
+ 5 32950
= 60445 8
refl 60444
law 60447
subst 60446 561 29908 60214 60448
spec 27242 5 37761
subst 60443 60444 30650 60449 60450
refl 60439
law 60452
subst 60442 60438 30650 60451 60453
+ 60421 1
= 60455 37753
spec 26777 450 26778
spec 60456 13 60457
subst 60423 60439 60424 60454 60458
subst 60423 60424 60374 60437 60459
+ 47009 8
+ 60421 18
= 60462 60455
refl 60461
law 60464
subst 60463 8 13 30725 60465
= 60368 38011
refl 60365
law 60468
subst 60467 1525 47009 60394 60469
subst 60372 60461 60420 60466 60470
subst 60372 60420 60374 60460 60471
subst 60372 60374 60375 60419 60472
subst 60371 128 17 60105 60473
subst 60369 561 142 60095 60474
mp 60366 60367 60475
intro 60476
mp 60364 5378 60477
intro 60478
gen 60479
mp 131 5378 60480
intro 60481
dne 60482
mp 60359 5378 60483
intro 60484
gen 60485
mp 146 5378 60486
intro 60487
dne 60488
intro 60489
intro 60490
gen 60491
gen 60492
gen 60493
gen 60494
mp 160 60354 60495
intro 60496
= 32862 17
spec 42733 8 5378
+ 450 18
= 60500 1
= 60500 13
= 1 3327
subst 60503 27694 127 5378 52506
subst 3244 127 27694 60504 16199
+ 1 33430
+ 3327 5
= 1 60507
= 60507 1
+ 33495 5
= 60510 1
+ 5 26810
spec 32 142 30772
+ 17 561
= 60514 25
refl 32863
law 60516
subst 60515 143 26810 37774 60517
+ 33495 1
= 60519 37541
spec 30752 142 30753
spec 60520 1 60521
subst 60511 32863 60512 60518 60522
subst 60511 60512 60506 60513 60523
= 60507 13
spec 27382 5 27383
refl 32912
law 60527
subst 60525 27694 33430 60526 60528
subst 60509 60049 60506 60524 60529
subst 60508 32912 60506 60530 60528
+ 142 13
+ 450 30658
= 60533 1
+ 5 3327
= 60535 8
refl 60412
law 60537
subst 60536 27694 33430 60526 60538
spec 27243 1 27244
spec 26732 5 60540
subst 60534 60412 60506 60539 60541
= 60500 1620
refl 32862
law 60544
subst 60543 8 13 30725 60545
subst 60501 60532 60506 60542 60546
subst 60501 60506 32912 60531 60547
subst 60502 27694 127 60505 60548
subst 60501 128 17 60105 60549
mp 60498 60499 60550
intro 60551
mp 42735 5378 60552
intro 60553
gen 60554
mp 131 5378 60555
intro 60556
dne 60557
mp 2101 5378 60558
intro 60559
gen 60560
mp 131 5378 60561
intro 60562
dne 60563
intro 60564
intro 60565
gen 60566
gen 60567
gen 60568
mp 141 60497 60569
intro 60570
= 29637 1
spec 121 0 5378
= 32829 1
subst 60574 5 1 5378 43428
mp 60572 60573 60575
intro 60576
intro 60577
gen 60578
gen 60579
mp 126 60571 60580
intro 60581
= 3950 208
spec 115 51 5378
= 1 6
subst 60585 208 317 49951 59855
subst 49931 317 208 60586 49928
mp 60583 60584 60587
intro 60588
gen 60589
mp 118 60582 60590
intro 60591
spec 110 1 5378
mp 3 60593 42566
intro 60594
gen 60595
mp 113 60592 60596
intro 60597
= 17436 1
spec 105 0 5378
mp 60599 60600 29640
intro 60601
gen 60602
mp 108 60598 60603
intro 60604
= 38571 0
spec 100 0 5378
mul0 1
law 60608
mp 60606 60607 60609
intro 60610
gen 60611
mp 103 60605 60612
intro 60613
spec 95 1 5378
mp 56 60615 33392
intro 60616
gen 60617
mp 98 60614 60618
intro 60619
spec 90 51 5378
mp 53 60621 54853
intro 60622
gen 60623
mp 93 60620 60624
intro 60625
* 69 208
* 17 236
= 60627 60628
imp 84 60629
all 60630
* 5 38571
= 38573 60632
ind 84
= 29687 70
= 1 42993
refl 38571
law 60637
subst 60636 38571 0 60609 60638
refl 42993
law 60640
subst 60635 0 38571 60639 60641
= 1 29687
mul0 5
law 60644
subst 60643 42993 0 60645 60641
subst 15437 42993 60632 60642 60646
mul0 59
law 60648
subst 38567 0 60632 60647 60649
mp 60633 60634 60650
* 434 6
= 60652 1
+ 82 69
+ 1825 434
= 60655 1
+ 83 69
+ 57726 434
= 60658 1
+ 59 5
* 17 60660
+ 69 17
* 127 60662
= 60663 339
= 1 59452
mulS 5 1
law 60666
refl 236
law 60668
subst 60665 236 60660 60667 60669
refl 60661
law 60671
subst 60664 60660 236 60670 60672
= 1 60663
* 127 2353
+ 57726 339
= 60675 60676
spec 32740 59 32741
spec 60677 5 60678
subst 60674 60661 60657 60679 60672
subst 60659 60661 60628 60673 60680
= 60655 56920
refl 60654
law 60683
subst 60682 82 83 5378 60684
subst 60656 60657 60628 60681 60685
mulS 69 1
law 60687
subst 60653 60654 60628 60686 60688
intro 60689
gen 60690
mp 60631 60651 60691
gen 60692
gen 60693
mp 87 60626 60694
intro 60695
* 2895 5
= 60697 1
* 1 18
* 5 2895
= 60700 1
+ 2136 64
+ 34476 34466
= 60703 1
+ 70 64
+ 163 34466
= 60706 4188
spec 66 1 5378
spec 65 5 60708
refl 60705
law 60710
subst 60707 64 59 60709 60711
= 60703 59530
spec 65 17 60708
refl 60702
law 60715
subst 60713 2136 70 60714 60716
subst 60704 60705 77 60712 60717
* 5 128
+ 34476 59
= 60719 60720
spec 73 17 54845
spec 60721 5 60722
subst 60701 60702 77 60718 60723
* 2895 1
* 1 2895
= 60725 60726
spec 66 18 5378
spec 60727 1 60728
subst 60698 60699 77 60724 60729
gen 60730
gen 60731
gen 60732
mp 81 60696 60733
intro 60734
* 17 59655
+ 69 235
= 60736 60737
imp 72 60738
all 60739
* 5 17436
+ 59 42993
= 60741 60742
ind 72
* 17 29637
= 60745 1
= 69 1
+ 59 0
+ 69 0
= 60749 2353
refl 60748
law 60751
subst 60750 0 42993 60646 60752
= 1 60749
add0 59
law 60755
subst 60754 60748 59 60756 60752
subst 60747 60748 60742 60753 60757
= 60745 70
refl 60741
law 60760
subst 60759 17436 1 29640 60761
subst 60746 59 60742 60758 60762
mp 60743 60744 60763
* 127 59669
= 60765 1
* 17 9
* 127 27103
= 60768 1
+ 68 17
* 127 18
+ 60771 127
= 60772 1
+ 71 17
+ 434 163
+ 60775 127
= 60776 1
+ 70 17
+ 69 60778
+ 163 127
+ 434 60780
= 60781 2546
mulS 17 1
law 60783
subst 59373 235 60778 60784 59375
refl 60779
law 60786
subst 60782 60778 235 60785 60787
+ 60775 1
+ 434 4188
= 60789 60790
+ 27873 1
+ 2577 8
= 60792 60793
all 60794
spec 23 69 5378
spec 60795 70 60796
spec 60791 17 60797
subst 60777 60779 60737 60788 60798
= 60772 3878
refl 60770
law 60801
subst 60800 68 71 5378 60802
subst 60773 60774 60737 60799 60803
mulS 17 8
law 60805
subst 60769 60770 60737 60804 60806
= 60765 339
refl 60736
law 60809
subst 60808 59655 9 59672 60810
subst 60766 60767 60737 60807 60811
intro 60812
gen 60813
mp 60740 60764 60814
gen 60815
gen 60816
mp 75 60735 60817
intro 60818
= 236 58577
imp 65 60820
all 60821
= 38571 48
ind 65
= 42993 1
subst 26080 48 0 26078 26082
subst 60825 0 48 60826 60609
mp 60823 60824 60827
= 59452 1
= 60662 1
+ 64 5
= 1 52064
spec 62 1 5378
spec 61 5 60833
refl 58577
law 60835
subst 60832 58577 60831 60834 60836
= 60662 42
refl 60660
law 60839
subst 60838 59 64 5378 60840
subst 60830 60831 58577 60837 60841
subst 60829 60660 58577 60842 60667
intro 60843
gen 60844
mp 60822 60828 60845
gen 60846
mp 67 60819 60847
intro 60848
* 6 208
+ 236 208
= 60850 60851
imp 61 60852
all 60853
+ 38571 0
= 58695 60855
ind 61
= 58699 1
+ 42993 0
= 1 60859
add0 38571
law 60861
refl 60855
law 60863
subst 60860 60855 38571 60862 60864
subst 15437 38571 60855 60865 60639
subst 60858 0 60855 60866 58703
mp 60856 60857 60867
* 183 6
= 60869 1
+ 282 183
= 60871 1
+ 60 6
+ 69 5
+ 60874 183
= 60875 1
+ 60 5
s 60877
+ 60874 17
s 60879
= 60880 1
+ 60660 1
s 60882
+ 60662 5
s 60884
= 60885 1
+ 60660 208
+ 60662 6
= 60888 59879
refl 60887
law 60890
subst 60889 60660 236 60670 60891
= 1 60888
addS 60660 1
law 60894
subst 60893 60887 60883 60895 60891
subst 60886 60887 60851 60892 60896
= 60880 208
+ 60874 1
+ 2353 5
= 60899 60900
+ 531 1
+ 2546 5
= 60902 60903
all 60904
spec 29 59 5378
spec 60905 1 60906
spec 60901 5 60907
refl 60878
law 60909
subst 60898 60877 60882 60908 60910
subst 60881 60883 60851 60897 60911
addS 60 5
law 60913
subst 60876 60878 60851 60912 60914
= 60871 29576
subst 60916 58 60 5378 58823
subst 60872 60873 60851 60915 60917
mulS 6 1
law 60919
subst 60870 58821 60851 60918 60920
intro 60921
gen 60922
mp 60854 60868 60923
gen 60924
mp 63 60849 60925
intro 60926
* 51 208
= 60928 208
imp 56 60929
all 60930
* 51 0
= 60932 0
ind 56
mul0 51
law 60935
mp 60933 60934 60936
* 51 6
= 60938 1
+ 55 51
+ 248 51
= 60941 1
+ 55 0
s 60943
+ 248 0
s 60945
= 60946 1
subst 49944 55 1 5378 49946
= 60946 208
add0 55
law 60950
refl 60944
law 60952
subst 60949 60943 55 60951 60953
subst 60947 49917 208 60948 60954
addS 55 0
law 60956
subst 60942 60944 208 60955 60957
mulS 51 1
law 60959
subst 60939 60940 208 60958 60960
intro 60961
gen 60962
mp 60931 60937 60963
mp 57 60927 60964
intro 60965
= 54793 1
+ 38571 1
+ 42993 5
= 60969 1
= 60969 13
refl 60968
law 60972
subst 60971 38571 0 60609 60973
subst 60970 2 1 42566 60974
mulS 1 0
law 60976
subst 60967 60968 1 60975 60977
gen 60978
mp 54 60966 60979
intro 60980
* 0 208
= 60982 0
imp 49 60983
all 60984
* 0 0
= 60986 0
ind 49
mul0 0
law 60989
mp 60987 60988 60990
* 0 6
= 60992 1
+ 48 0
+ 26079 0
= 60995 1
add0 48
law 60997
subst 60996 48 0 5378 60998
mulS 0 1
law 61000
subst 60993 60994 0 60999 61001
intro 61002
gen 61003
mp 60985 60991 61004
mp 50 60981 61005
intro 61006
= 128 25
imp 61008 27871
= 143 8
imp 61010 36352
all 61011
spec 40 17 5378
spec 61012 5 61013
spec 61009 1 61014
= 150 1
= 28091 1
spec 14 5 49927
subst 61017 13 8 61018 5378
subst 61016 42 8 61019 43892
mp 36 61015 61020
intro 61021
gen 61022
gen 61023
gen 61024
mp 47 61007 61025
intro 61026
+ 17 208
= 61028 59655
imp 61029 37
imp 38 61030
all 61031
= 29637 17436
imp 61033 119
ind 38
subst 60574 17436 1 29640 5378
subst 2592 29637 1 61036 59894
intro 61037
mp 61034 61035 61038
= 27795 9
inj 25 8
law 61041
+ 127 6
= 61043 1
subst 61044 59655 9 59672 5378
= 1 61043
addS 17 1
law 61047
refl 61028
law 61049
subst 61046 61028 27795 61048 61050
subst 59926 61028 9 61045 61051
mp 61040 61042 61052
mp 36 5378 61053
intro 61054
intro 61055
gen 61056
mp 61032 61039 61057
gen 61058
gen 61059
mp 41 61027 61060
intro 61061
+ 127 18
= 61063 1
+ 2895 5
= 61065 1
+ 26823 1
= 61067 55412
spec 30752 17 30753
spec 61068 1 61069
= 61065 13
spec 32824 5 32825
refl 19
law 61073
subst 61071 18 30658 61072 61074
subst 61066 30687 31 61070 61075
= 1 61065
+ 2895 1
= 61078 55411
spec 32914 5 32915
spec 61079 1 61080
subst 61077 19 20 61081 61074
subst 61064 19 31 61076 61082
gen 61083
gen 61084
gen 61085
mp 35 61062 61086
intro 61087
+ 17 13
+ 150 17
= 1 61090
spec 32914 1 32915
spec 30751 5 61092
refl 26
law 61094
subst 61091 26 61089 61093 61095
= 61063 128
refl 20
law 61098
subst 61097 8 13 30725 61099
subst 61064 61089 26 61096 61100
subst 61066 20 26 61101 61081
gen 61102
gen 61103
gen 61104
mp 30 61088 61105
intro 61106
+ 18 208
+ 17 59655
= 61108 61109
imp 21 61110
all 61111
+ 8 0
+ 5 17436
= 61113 61114
ind 21
+ 18 0
= 61117 1
= 18 25
subst 61119 1 17436 29643 39374
add0 8
law 61121
subst 61118 8 61114 61120 61122
mp 61115 61116 61123
+ 2895 6
= 61125 1
s 19
s 61065
= 61128 1
s 20
s 61063
= 61131 1
+ 17 9
+ 127 27103
= 61134 128
refl 61133
law 61136
subst 61135 9 59655 59675 61137
= 1 61134
addS 17 8
law 61140
subst 61139 61133 61130 61141 61137
subst 61132 61133 61109 61138 61142
= 61128 208
refl 61127
law 61145
subst 61144 19 20 5378 61146
subst 61129 61130 61109 61143 61147
addS 18 1
law 61149
subst 61126 61127 61109 61148 61150
intro 61151
gen 61152
mp 61112 61124 61153
gen 61154
gen 61155
mp 24 61107 61156
intro 61157
= 59655 57101
imp 14 61159
all 61160
= 17436 2
ind 14
= 1 44337
refl 2
law 61165
subst 61164 2 1 42566 61166
subst 60572 1 2 61167 29640
mp 61162 61163 61168
s 13
= 1 57104
spec 11 1 5378
spec 10 5 61172
subst 61171 57101 61170 61173 57148
= 27103 208
refl 9
law 61176
subst 61175 8 13 5378 61177
subst 59668 61170 57101 61174 61178
subst 59890 9 57101 61179 59672
intro 61180
gen 61181
mp 61161 61169 61182
gen 61183
mp 16 61158 61184
intro 61185
+ 6 208
s 59655
= 61187 61188
imp 10 61189
all 61190
+ 208 0
= 61192 49932
ind 10
+ 6 0
= 61195 1
subst 59836 1 17436 29643 59855
add0 208
law 61198
subst 61196 208 49932 61197 61199
mp 61193 61194 61200
+ 183 6
= 61202 1
s 7
s 57107
= 61205 1
s 9
s 27103
= 61208 208
refl 61207
law 61210
subst 61209 9 59655 59675 61211
= 61205 208
refl 61204
law 61214
subst 61213 7 9 5378 61215
subst 61206 61207 61188 61212 61216
addS 6 1
law 61218
subst 61203 61204 61188 61217 61219
intro 61220
gen 61221
mp 61191 61201 61222
gen 61223
mp 12 61186 61224
intro 61225
+ 0 208
= 61227 208
imp 3 61228
all 61229
+ 0 0
= 61231 0
ind 3
mp 61232 61233 39370
+ 0 6
= 61235 1
s 2
s 44337
= 61238 208
refl 61237
law 61240
subst 61239 2 1 5378 61241
addS 0 1
law 61243
subst 61236 61237 208 61242 61244
intro 61245
gen 61246
mp 61230 61234 61247
mp 4 61226 61248"
run_cmd KummerFullMeta.Checked.install ``target ``certificate `KummerFullReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ KummerFullKernel.Derives .pa [] target :=
  (KummerFullKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : KummerFullKernel.Env) : KummerFullKernel.Holds ρ target :=
  KummerFullKernel.accept_sound verified ρ
theorem paConsistent : ¬ KummerFullKernel.Derives .pa [] .bot := KummerFullKernel.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = n0) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 * n16) = n0) → False)) → False) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0)))) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ (n1 + n2)) + n15) = n2) → False)) → False) → (n5 = 0)) → ((((∀ n15 : Nat, (((n2 + n15) = (n1 + n2)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n2 + n15) = (n1 + n2)) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (n1 + n2)) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (n1 + n2)) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ (n1 + n2)) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n2) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n2) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n2) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n5) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = n0) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 * n16) = n0) → False)) → False) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0)))) → False)) → False) → ((∀ n15 : Nat, ((((((∀ n16 : Nat, (((n0 + n16) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n5 = 0) → (n6 = 0)) → (((((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n6) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * n0)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n6) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n6) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n16 * n15) = n5) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = n0) → False)) → False) → (((n5 = 0) → False) → (((∀ n16 : Nat, (((n0 * n16) = n15) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = n0) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 * n16) = n0) → False)) → False) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n1) + n15) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n15 : Nat, ((n7 = ((n15 * (Nat.succ ((Nat.succ 0) * n8))) + n1)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n2) + n15) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n15 : Nat, ((n9 = ((n15 * (Nat.succ ((Nat.succ 0) * n10))) + n2)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n1 + n2)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (n1 + n2))) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n15 : Nat, ((n7 = ((n15 * (Nat.succ ((Nat.succ n3) * n8))) + 0)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n15 : Nat, ((n9 = ((n15 * (Nat.succ ((Nat.succ n3) * n10))) + 0)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + 0)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n4) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n4)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n15) + n20) = n3) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n15) * n8))) → False)) → False) → (((∀ n20 : Nat, ((n7 = ((n20 * (Nat.succ ((Nat.succ n15) * n8))) + n16)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n15) * n10))) → False)) → False) → (((∀ n20 : Nat, ((n9 = ((n20 * (Nat.succ ((Nat.succ n15) * n10))) + n17)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ n15) * n12))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ n15) * n14))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((((((n0 = 0) → (n20 = 0)) → ((((∀ n28 : Nat, ((((Nat.succ 0) + n28) = n0) → False)) → False) → ((∀ n28 : Nat, (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = n0) → False)) → False) → ((((n0 * n20) + n28) = n16) → False)) → False) → False)) → False)) → False)) → False) → (((((((n0 = 0) → (n21 = 0)) → ((((∀ n28 : Nat, ((((Nat.succ 0) + n28) = n0) → False)) → False) → ((∀ n28 : Nat, (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = n0) → False)) → False) → ((((n0 * n21) + n28) = n17) → False)) → False) → False)) → False)) → False)) → False) → (((((((n0 = 0) → (n22 = 0)) → ((((∀ n28 : Nat, ((((Nat.succ 0) + n28) = n0) → False)) → False) → ((∀ n28 : Nat, (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = n0) → False)) → False) → ((((n0 * n22) + n28) = n18) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = (Nat.succ n15)) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ (n31 * n0)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + (n31 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n24) + n30) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n29))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = n24) → False)) → False) → ((((n24 * n20) + n25) = n1) → False)) → False) → (((((((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n24) → False)) → False) → ((((n24 * n21) + n26) = n2) → False)) → False) → (((((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = n24) → False)) → False) → ((((n24 * n22) + n27) = (n1 + n2)) → False)) → False) → ((((((∀ n28 : Nat, ((((Nat.succ (n25 + n26)) + n28) = n24) → False)) → False) → (n23 = 0)) → ((((((∀ n28 : Nat, (((n24 + n28) = (n25 + n26)) → False)) → False) → (n23 = (Nat.succ 0))) → (((((((∀ n28 : Nat, ((((Nat.succ n20) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n8))) → False)) → False) → (((∀ n28 : Nat, ((n7 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n8))) + n20)) → False)) → False) → False)) → False) → (((((((∀ n28 : Nat, ((((Nat.succ n21) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n10))) → False)) → False) → (((∀ n28 : Nat, ((n9 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n10))) + n21)) → False)) → False) → False)) → False) → (((((((∀ n28 : Nat, ((((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n28 : Nat, ((n11 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + n22)) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ (n19 + n23)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n28 : Nat, ((n13 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n19 + n23))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (n6 = n4)))))))))))))))))))))))))))) :=
  KummerFullKernel.export_negative verified KummerFullKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = n0)) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, ((n15 * n16) = n0)) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0))))) → ((((∃ n15 : Nat, (((Nat.succ (n1 + n2)) + n15) = n2)) → (n5 = 0)) ∧ ((∃ n15 : Nat, ((n2 + n15) = (n1 + n2))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n2 + n15) = (n1 + n2)) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = (n1 + n2))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (n1 + n2)) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ (n1 + n2)) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n2)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n2) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n2) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n5) = n16))))))))))) → (((((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = n0)) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, ((n15 * n16) = n0)) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0))))) → (∃ n15 : Nat, (((∃ n16 : Nat, ((n0 + n16) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n5 = 0) → (n6 = 0)) ∧ ((∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n6)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * n0)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n0))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n6) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n6) * n18))) + n16)))))))) ∧ ((n16 * n15) = n5))) ∧ ((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = n0)) → (((n5 = 0) → False) → ((∃ n16 : Nat, ((n0 * n16) = n15)) → False)))))))) ∧ ((((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = n0)) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, ((n15 * n16) = n0)) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0))))) → False) → (n6 = 0))) → (((∃ n15 : Nat, (((Nat.succ n1) + n15) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n15 : Nat, (n7 = ((n15 * (Nat.succ ((Nat.succ 0) * n8))) + n1)))) → (((∃ n15 : Nat, (((Nat.succ n2) + n15) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n15 : Nat, (n9 = ((n15 * (Nat.succ ((Nat.succ 0) * n10))) + n2)))) → (((∃ n15 : Nat, (((Nat.succ (n1 + n2)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (n1 + n2))))) → (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) → (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n15 : Nat, (n7 = ((n15 * (Nat.succ ((Nat.succ n3) * n8))) + 0)))) → (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n15 : Nat, (n9 = ((n15 * (Nat.succ ((Nat.succ n3) * n10))) + 0)))) → (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + 0)))) → (((∃ n15 : Nat, (((Nat.succ n4) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n4)))) → ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n15) + n20) = n3)) → (((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n15) * n8)))) ∧ (∃ n20 : Nat, (n7 = ((n20 * (Nat.succ ((Nat.succ n15) * n8))) + n16)))) → (((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n15) * n10)))) ∧ (∃ n20 : Nat, (n9 = ((n20 * (Nat.succ ((Nat.succ n15) * n10))) + n17)))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ n15) * n12))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ n15) * n14))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((((n0 = 0) → (n20 = 0)) ∧ ((∃ n28 : Nat, (((Nat.succ 0) + n28) = n0)) → (∃ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n28) + n29) = n0)) ∧ (((n0 * n20) + n28) = n16))))) ∧ ((((n0 = 0) → (n21 = 0)) ∧ ((∃ n28 : Nat, (((Nat.succ 0) + n28) = n0)) → (∃ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n28) + n29) = n0)) ∧ (((n0 * n21) + n28) = n17))))) ∧ ((((n0 = 0) → (n22 = 0)) ∧ ((∃ n28 : Nat, (((Nat.succ 0) + n28) = n0)) → (∃ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n28) + n29) = n0)) ∧ (((n0 * n22) + n28) = n18))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = (Nat.succ n15))) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ (n31 * n0)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + (n31 * n0))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n24) + n30) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n29))) + n24)))))))) ∧ (((∃ n28 : Nat, (((Nat.succ n25) + n28) = n24)) ∧ (((n24 * n20) + n25) = n1)) ∧ (((∃ n28 : Nat, (((Nat.succ n26) + n28) = n24)) ∧ (((n24 * n21) + n26) = n2)) ∧ (((∃ n28 : Nat, (((Nat.succ n27) + n28) = n24)) ∧ (((n24 * n22) + n27) = (n1 + n2))) ∧ (((∃ n28 : Nat, (((Nat.succ (n25 + n26)) + n28) = n24)) → (n23 = 0)) ∧ (((∃ n28 : Nat, ((n24 + n28) = (n25 + n26))) → (n23 = (Nat.succ 0))) ∧ (((∃ n28 : Nat, (((Nat.succ n20) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n8)))) ∧ (∃ n28 : Nat, (n7 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n8))) + n20)))) ∧ (((∃ n28 : Nat, (((Nat.succ n21) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n10)))) ∧ (∃ n28 : Nat, (n9 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n10))) + n21)))) ∧ (((∃ n28 : Nat, (((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n28 : Nat, (n11 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + n22)))) ∧ ((∃ n28 : Nat, (((Nat.succ (n19 + n23)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n28 : Nat, (n13 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n19 + n23))))))))))))))))))))))))))))))))))) → (n6 = n4)))))))))))))))))))))))))))) :=
  KummerFullKernel.export_correct verified KummerFullKernel.emptyEnv em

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
end KummerFullReplay
