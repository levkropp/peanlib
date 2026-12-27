-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact OrderClassReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace OrderClassReplayKernel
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

end OrderClassReplayKernel



namespace OrderClassReplayKernel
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

end OrderClassReplayKernel



namespace OrderClassReplayKernel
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

end OrderClassReplayKernel



namespace OrderClassReplayKernel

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

end OrderClassReplayKernel



namespace OrderClassReplayKernel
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

end OrderClassReplayKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace OrderClassReplayKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``OrderClassReplayKernel.Term.var
  | "z" => some ``OrderClassReplayKernel.Term.zero
  | "s" => some ``OrderClassReplayKernel.Term.succ
  | "+" => some ``OrderClassReplayKernel.Term.add
  | "*" => some ``OrderClassReplayKernel.Term.mul
  | "bot" => some ``OrderClassReplayKernel.Form.bot
  | "=" => some ``OrderClassReplayKernel.Form.eq
  | "in" => some ``OrderClassReplayKernel.Form.mem
  | "imp" => some ``OrderClassReplayKernel.Form.imp
  | "all" => some ``OrderClassReplayKernel.Form.allN
  | "allS" => some ``OrderClassReplayKernel.Form.allS
  | "refl" => some ``OrderClassReplayKernel.Law.refl
  | "inj" => some ``OrderClassReplayKernel.Law.injective
  | "nz" => some ``OrderClassReplayKernel.Law.nonzero
  | "add0" => some ``OrderClassReplayKernel.Law.addZero
  | "addS" => some ``OrderClassReplayKernel.Law.addSucc
  | "mul0" => some ``OrderClassReplayKernel.Law.mulZero
  | "mulS" => some ``OrderClassReplayKernel.Law.mulSucc
  | "?" => some ``OrderClassReplayKernel.Proof.hole
  | "hyp" => some ``OrderClassReplayKernel.Proof.hyp
  | "law" => some ``OrderClassReplayKernel.Proof.law
  | "intro" => some ``OrderClassReplayKernel.Proof.intro
  | "mp" => some ``OrderClassReplayKernel.Proof.app
  | "dne" => some ``OrderClassReplayKernel.Proof.dne
  | "gen" => some ``OrderClassReplayKernel.Proof.genN
  | "genS" => some ``OrderClassReplayKernel.Proof.genS
  | "spec" => some ``OrderClassReplayKernel.Proof.specN
  | "specS" => some ``OrderClassReplayKernel.Proof.specS
  | "subst" => some ``OrderClassReplayKernel.Proof.subst
  | "ind" => some ``OrderClassReplayKernel.Proof.ind
  | "comp" => some ``OrderClassReplayKernel.Proof.comp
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

end OrderClassReplayKernel.Export



namespace OrderClassReplayMeta.Direct
open OrderClassReplayKernel Lean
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
  | term (t : OrderClassReplayKernel.Term)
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

def termM : OrderClassReplayKernel.Term → M Expr
  | .var n => do aM ``OrderClassReplayKernel.Term.var #[← natM n]
  | .zero => cM ``OrderClassReplayKernel.Term.zero
  | .succ x => do aM ``OrderClassReplayKernel.Term.succ #[← termM x]
  | .add x y => do aM ``OrderClassReplayKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``OrderClassReplayKernel.Term.mul #[← termM x,← termM y]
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

end OrderClassReplayMeta.Direct

open OrderClassReplayKernel Lean
namespace OrderClassReplayMeta.Checked
open OrderClassReplayMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (OrderClassReplayKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : OrderClassReplayKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : OrderClassReplayKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end OrderClassReplayMeta.Checked

namespace OrderClassReplayMeta.Checked
open OrderClassReplayKernel Lean Direct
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
end OrderClassReplayMeta.Checked



namespace OrderClassReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : OrderClassReplayKernel.Form :=
  peanis_table% "z
= 0 0
bot
imp 1 2
v n1
= 4 0
imp 3 5
s 0
* 7 0
* 8 0
v n0
+ 9 10
v n4
* 12 4
* 13 4
= 11 14
imp 15 2
all 16
imp 17 2
imp 3 18
imp 5 2
v n2
* 12 21
* 22 21
+ 23 10
v n3
+ 25 22
* 7 26
* 27 26
= 24 28
imp 29 2
all 30
imp 31 2
imp 20 32
imp 33 2
imp 19 34
imp 35 2
imp 36 2
imp 6 37
imp 38 2
all 39
all 40
all 41
all 42
* 25 21
= 44 0
* 4 10
= 46 0
= 21 0
imp 48 2
= 10 0
imp 49 50
v n5
* 52 25
* 53 25
+ 54 10
v n6
* 56 21
* 57 21
= 55 58
imp 59 2
all 60
imp 61 2
imp 49 62
imp 50 2
* 56 4
* 65 4
+ 66 10
* 52 12
* 68 12
= 67 69
imp 70 2
all 71
imp 72 2
imp 64 73
imp 74 2
imp 63 75
imp 76 2
imp 77 2
imp 51 78
imp 79 2
imp 80 2
= 25 0
imp 82 2
imp 83 5
+ 69 10
= 85 66
imp 86 2
all 87
imp 88 2
imp 83 89
+ 58 10
= 91 54
imp 92 2
all 93
imp 94 2
imp 20 95
imp 96 2
imp 90 97
imp 98 2
imp 99 2
imp 84 100
imp 101 2
imp 81 102
imp 47 103
imp 45 104
all 105
all 106
all 107
all 108
all 109
all 110
v n12
v n7
+ 112 113
+ 114 10
v n11
v n8
+ 116 117
= 115 118
imp 119 2
all 120
imp 121 2
v n10
+ 123 52
+ 124 10
v n9
+ 126 56
= 125 127
imp 128 2
all 129
imp 130 2
+ 113 123
+ 132 21
+ 56 116
+ 134 25
= 133 135
+ 52 117
+ 137 10
+ 12 126
+ 139 4
= 138 140
* 7 25
* 142 25
+ 143 10
v n13
* 145 21
* 146 21
= 144 147
imp 148 2
all 149
imp 150 2
imp 49 151
* 145 4
* 153 4
+ 154 10
* 7 12
* 156 12
= 155 157
imp 158 2
all 159
imp 160 2
imp 64 161
imp 162 2
imp 152 163
imp 164 2
imp 165 2
imp 51 166
imp 167 2
imp 141 168
imp 136 169
imp 47 170
imp 45 171
imp 131 172
imp 122 173
all 174
all 175
all 176
all 177
all 178
all 179
all 180
all 181
all 182
all 183
all 184
all 185
all 186
imp 187 2
imp 111 188
imp 189 2
imp 190 2
imp 43 191
imp 192 2"
noncomputable def certificate : OrderClassReplayKernel.Proof :=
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
s 17
+ 151 1
= 152 6
imp 153 86
all 154
imp 155 86
imp 100 156
all 157
all 158
= 7 5
imp 160 86
all 161
imp 162 86
imp 163 86
all 164
= 152 5
imp 166 86
all 167
imp 168 86
imp 96 86
imp 169 170
all 171
all 172
= 1 0
imp 174 86
s 1
= 5 176
imp 177 86
all 178
imp 179 86
imp 175 180
all 181
imp 100 86
= 8 17
imp 184 86
all 185
imp 186 86
imp 183 187
all 188
all 189
imp 170 169
imp 100 191
all 192
all 193
* 140 5
+ 195 1
+ 17 140
* 51 197
* 198 197
= 196 199
imp 200 86
all 201
imp 202 86
all 203
all 204
all 205
= 0 0
imp 207 86
= 5 0
imp 208 209
* 51 0
* 211 0
+ 212 1
* 119 5
* 214 5
= 213 215
imp 216 86
all 217
imp 218 86
imp 208 219
imp 209 86
* 138 17
+ 222 1
+ 104 138
* 51 224
* 225 224
= 223 226
imp 227 86
all 228
imp 229 86
imp 221 230
imp 231 86
imp 220 232
imp 233 86
imp 234 86
imp 210 235
imp 236 86
all 237
all 238
all 239
all 240
+ 51 1
= 242 17
imp 243 86
all 244
imp 245 86
= 242 5
imp 247 86
all 248
imp 249 86
= 242 66
imp 251 86
all 252
imp 253 86
imp 250 254
imp 246 255
all 256
all 257
= 56 0
imp 221 174
imp 259 260
all 261
all 262
imp 208 207
* 104 0
* 265 0
+ 266 1
= 267 215
imp 268 86
all 269
imp 270 86
imp 208 271
* 119 0
* 273 0
+ 274 1
* 104 17
* 276 17
= 275 277
imp 278 86
all 279
imp 280 86
imp 208 281
imp 282 86
imp 272 283
imp 284 86
imp 285 86
imp 264 286
imp 287 86
all 288
all 289
all 290
all 291
imp 221 207
+ 277 1
= 294 215
imp 295 86
all 296
imp 297 86
imp 221 298
= 275 266
imp 300 86
all 301
imp 302 86
imp 208 303
imp 304 86
imp 299 305
imp 306 86
imp 307 86
imp 293 308
imp 309 86
imp 310 298
imp 298 310
imp 312 86
imp 311 313
imp 314 86
all 315
all 316
all 317
all 318
= 17 0
imp 320 86
imp 321 174
v n5
* 323 104
* 324 104
+ 325 1
v n6
* 327 17
* 328 17
= 326 329
imp 330 86
all 331
imp 332 86
imp 321 333
* 327 5
* 335 5
+ 336 1
* 323 119
* 338 119
= 337 339
imp 340 86
all 341
imp 342 86
imp 175 343
imp 344 86
imp 334 345
imp 346 86
imp 347 86
imp 322 348
imp 349 86
imp 175 320
imp 334 86
imp 344 352
imp 353 86
imp 354 86
imp 351 355
imp 356 86
imp 350 357
imp 357 350
imp 359 86
imp 358 360
imp 361 86
all 362
all 363
all 364
all 365
all 366
all 367
imp 208 174
= 267 274
imp 370 86
all 371
imp 372 86
imp 208 373
+ 215 1
= 375 277
imp 376 86
all 377
imp 378 86
imp 175 379
imp 380 86
imp 374 381
imp 382 86
imp 383 86
imp 369 384
imp 385 86
imp 386 379
imp 379 386
imp 388 86
imp 387 389
imp 390 86
all 391
all 392
all 393
all 394
imp 310 86
imp 396 386
all 397
all 398
all 399
all 400
= 276 0
imp 350 86
= 104 0
imp 404 86
imp 405 209
+ 339 1
= 407 336
imp 408 86
all 409
imp 410 86
imp 405 411
+ 329 1
= 413 325
imp 414 86
all 415
imp 416 86
imp 221 417
imp 418 86
imp 412 419
imp 420 86
imp 421 86
imp 406 422
imp 423 86
imp 403 424
imp 259 425
imp 402 426
all 427
all 428
all 429
all 430
all 431
all 432
s 119
+ 434 1
= 435 104
imp 436 86
all 437
imp 438 86
s 125
+ 440 1
= 441 127
imp 442 86
all 443
imp 444 86
imp 100 445
imp 439 446
all 447
all 448
all 449
all 450
+ 327 104
+ 452 1
+ 323 119
= 453 454
imp 455 86
all 456
imp 457 86
+ 104 119
+ 459 1
+ 17 323
+ 461 5
= 460 462
imp 463 174
imp 259 464
imp 458 465
all 466
all 467
all 468
all 469
all 470
all 471
v n12
v n7
+ 473 474
+ 475 1
v n11
v n8
+ 477 478
= 476 479
imp 480 86
all 481
imp 482 86
v n10
+ 484 323
+ 485 1
v n9
+ 487 327
= 486 488
imp 489 86
all 490
imp 491 86
+ 474 484
+ 493 17
+ 327 477
+ 495 104
= 494 496
+ 323 478
+ 498 1
+ 119 487
+ 500 5
= 499 501
* 51 104
* 503 104
+ 504 1
v n13
* 506 17
* 507 17
= 505 508
imp 509 86
all 510
imp 511 86
imp 321 512
* 506 5
* 514 5
+ 515 1
* 51 119
* 517 119
= 516 518
imp 519 86
all 520
imp 521 86
imp 175 522
imp 523 86
imp 513 524
imp 525 86
imp 526 86
imp 322 527
imp 528 86
imp 502 529
imp 497 530
imp 259 531
imp 402 532
imp 492 533
imp 483 534
all 535
all 536
all 537
all 538
all 539
all 540
all 541
all 542
all 543
all 544
all 545
all 546
all 547
imp 548 86
imp 433 549
imp 550 86
hyp
mp 241 552 552
mp 433 552 552
mp 548 554 552
intro 555
mp 551 553 556
intro 557
intro 558
imp 175 209
* 51 5
* 561 5
+ 562 1
v n14
* 564 104
* 565 104
= 563 566
imp 567 86
all 568
imp 569 86
imp 175 570
* 564 17
* 572 17
+ 573 1
* 51 323
* 575 323
= 574 576
imp 577 86
all 578
imp 579 86
imp 221 580
imp 581 86
imp 571 582
imp 583 86
imp 584 86
imp 560 585
imp 586 86
= 1 104
+ 506 478
+ 589 1
+ 473 487
= 590 591
imp 592 86
all 593
imp 594 86
* 119 1
= 596 0
+ 478 477
+ 598 1
+ 474 473
+ 600 119
= 599 601
imp 602 174
imp 597 603
imp 595 604
+ 564 487
+ 606 1
+ 506 484
= 607 608
imp 609 86
all 610
imp 611 86
+ 487 473
+ 613 1
+ 478 506
+ 615 5
= 614 616
imp 617 174
imp 259 618
imp 612 619
all 620
v n15
+ 622 104
+ 623 1
+ 564 477
= 624 625
imp 626 86
all 627
imp 628 86
+ 484 506
+ 630 1
+ 17 564
+ 632 5
= 631 633
imp 634 174
imp 259 635
imp 629 636
all 637
all 638
v n16
+ 640 104
+ 641 1
+ 622 119
= 642 643
imp 644 86
all 645
imp 646 86
+ 104 564
+ 648 1
+ 17 622
+ 650 5
= 649 651
imp 652 174
imp 259 653
imp 647 654
all 655
all 656
all 657
v n17
+ 659 104
+ 660 1
= 661 454
imp 662 86
all 663
imp 664 86
+ 17 640
+ 666 5
= 460 667
imp 668 174
imp 259 669
imp 665 670
all 671
all 672
all 673
all 674
spec 471 477 552
spec 675 484 676
spec 658 474 677
spec 639 327 678
spec 621 104 679
spec 605 17 680
mp 483 681 552
mp 402 682 552
mp 497 683 552
refl 17
law 685
subst 588 17 0 684 686
= 213 566
imp 688 86
all 689
imp 690 86
imp 208 691
* 564 5
* 693 5
+ 694 1
= 695 576
imp 696 86
all 697
imp 698 86
imp 175 699
imp 700 86
imp 692 701
imp 702 86
imp 703 86
imp 369 704
imp 705 86
= 1 5
+ 477 327
+ 708 1
+ 484 474
= 709 710
imp 711 86
all 712
imp 713 86
= 67 0
+ 327 487
+ 716 1
+ 323 484
+ 718 17
= 717 719
imp 720 174
imp 715 721
imp 714 722
+ 493 1
+ 495 5
= 724 725
imp 726 174
imp 259 727
imp 483 728
all 729
+ 506 104
+ 731 1
= 732 591
imp 733 86
all 734
imp 735 86
+ 17 473
+ 737 5
= 599 738
imp 739 174
imp 259 740
imp 736 741
all 742
all 743
+ 564 104
+ 745 1
+ 506 119
= 746 747
imp 748 86
all 749
imp 750 86
+ 104 473
+ 752 1
+ 17 506
+ 754 5
= 753 755
imp 756 174
imp 259 757
imp 751 758
all 759
all 760
all 761
= 624 454
imp 763 86
all 764
imp 765 86
= 460 633
imp 767 174
imp 259 768
imp 766 769
all 770
all 771
all 772
all 773
spec 471 487 552
spec 774 478 775
spec 762 323 776
spec 744 119 777
spec 730 5 778
spec 723 1 779
mp 492 780 552
mp 259 781 552
mp 502 782 552
refl 1
law 784
subst 707 1 0 783 785
= 213 694
imp 787 86
all 788
imp 789 86
imp 208 790
* 564 0
* 792 0
+ 793 1
= 794 576
imp 795 86
all 796
imp 797 86
imp 208 798
imp 799 86
imp 791 800
imp 801 86
imp 802 86
imp 264 803
imp 804 86
* 622 5
* 806 5
= 213 807
imp 808 86
all 809
imp 810 86
imp 208 811
* 622 0
* 813 0
+ 814 1
* 51 17
* 816 17
= 815 817
imp 818 86
all 819
imp 820 86
imp 208 821
imp 822 86
imp 812 823
imp 824 86
imp 825 86
imp 264 826
imp 827 86
all 828
* 640 5
* 830 5
= 267 831
imp 832 86
all 833
imp 834 86
imp 208 835
* 640 0
* 837 0
+ 838 1
= 839 277
imp 840 86
all 841
imp 842 86
imp 208 843
imp 844 86
imp 836 845
imp 846 86
imp 847 86
imp 264 848
imp 849 86
all 850
all 851
spec 291 473 552
spec 852 51 853
spec 829 104 854
spec 805 5 855
subst 706 0 1 786 856
subst 587 0 17 687 857
intro 858
intro 859
intro 860
intro 861
intro 862
intro 863
gen 864
gen 865
gen 866
gen 867
gen 868
gen 869
gen 870
gen 871
gen 872
gen 873
gen 874
gen 875
gen 876
mp 548 559 877
intro 878
+ 119 323
s 880
+ 881 1
= 882 880
imp 883 86
all 884
imp 885 86
spec 164 459 552
+ 104 327
+ 888 1
= 889 880
imp 890 86
all 891
imp 892 86
= 882 888
imp 894 86
all 895
imp 896 86
+ 323 327
s 898
+ 899 1
+ 119 474
= 900 901
imp 902 86
all 903
imp 904 86
+ 901 1
= 906 5
imp 907 86
all 908
imp 909 86
= 900 5
imp 911 86
all 912
imp 913 86
imp 910 914
imp 905 915
+ 327 474
s 917
+ 918 1
= 919 17
imp 920 86
all 921
imp 922 86
= 919 5
imp 924 86
all 925
imp 926 86
imp 100 927
imp 923 928
all 929
s 459
spec 117 931 552
spec 930 461 932
spec 916 459 933
+ 880 5
= 935 1
= 889 888
= 1 17
refl 5
law 939
subst 938 5 0 552 940
add0 461
law 942
subst 937 0 5 941 943
subst 936 462 461 944 552
+ 0 880
s 946
+ 947 1
= 948 935
imp 949 86
all 950
imp 951 86
= 882 947
imp 953 86
all 954
imp 955 86
+ 0 898
s 957
= 900 958
imp 959 86
all 960
imp 961 86
+ 958 1
= 963 5
imp 964 86
all 965
imp 966 86
imp 967 914
imp 962 968
+ 0 459
s 970
spec 930 971 932
spec 969 460 972
= 931 971
= 881 1
imp 975 914
spec 102 931 552
spec 976 971 977
+ 51 459
= 1 947
= 947 1
+ 459 51
+ 880 51
= 983 1
+ 51 119
+ 104 985
+ 119 242
+ 51 120
= 987 988
+ 323 8
+ 323 1
+ 5 991
= 990 992
all 993
spec 34 104 552
spec 994 51 995
spec 989 119 996
+ 119 51
+ 104 998
+ 323 51
+ 119 1000
= 1001 120
+ 1 323
= 991 1003
spec 15 119 552
spec 1004 51 1005
refl 999
law 1007
subst 1002 998 985 1006 1008
+ 880 1
+ 119 991
= 1010 1011
+ 323 5
+ 1013 1
= 1014 990
all 1015
spec 23 104 552
spec 1016 119 1017
spec 1012 51 1018
subst 984 999 986 1009 1019
subst 984 986 979 997 1020
= 1 983
+ 459 0
s 1023
+ 880 0
s 1025
= 1026 176
add0 459
law 1028
refl 1024
law 1030
subst 1027 1023 459 1029 1031
addS 459 0
law 1033
subst 984 1024 931 1032 1034
refl 982
law 1036
subst 1022 982 931 1035 1037
= 947 176
spec 3 459 552
refl 971
law 1041
subst 1039 970 459 1040 1042
subst 981 931 982 1038 1043
subst 981 982 979 1021 1044
subst 980 971 979 1045 1042
subst 975 982 979 1021 1038
subst 975 979 971 1046 1047
mp 974 978 1048
mp 956 973 1049
+ 5 880
+ 1051 1
= 1052 935
imp 1053 86
all 1054
imp 1055 86
= 948 1051
imp 1057 86
all 1058
imp 1059 86
+ 17 898
= 963 1061
imp 1062 86
all 1063
imp 1064 86
+ 1061 1
= 1066 5
imp 1067 86
all 1068
imp 1069 86
imp 1070 967
imp 1065 1071
+ 0 917
s 1073
+ 1074 1
= 1075 17
imp 1076 86
all 1077
imp 1078 86
= 1075 5
imp 1080 86
all 1081
imp 1082 86
imp 100 1083
imp 1079 1084
all 1085
+ 1 459
spec 117 971 552
spec 1086 1087 1088
spec 1072 460 1089
= 1010 880
imp 1091 86
all 1092
imp 1093 86
+ 898 1
= 1095 5
imp 1096 86
all 1097
imp 1098 86
= 963 18
imp 1100 86
all 1101
imp 1102 86
imp 1099 1103
imp 246 1104
= 242 104
imp 1106 86
all 1107
imp 1108 86
+ 0 17
s 1110
+ 1111 1
= 1112 127
imp 1113 86
all 1114
imp 1115 86
imp 100 1116
imp 1109 1117
all 1118
all 1119
spec 450 0 552
spec 1120 1 1121
spec 1119 459 1122
spec 1105 459 1123
= 0 1
imp 1125 86
imp 1126 250
imp 94 1127
spec 193 0 552
spec 1128 1 1129
spec 94 1 552
mp 94 1130 1131
refl 0
law 1133
subst 174 0 1 552 1134
mp 174 552 1135
intro 1136
mp 1126 1132 1137
mp 250 1124 1138
spec 89 459 552
mp 1094 1139 1140
mp 1060 1090 1141
= 1087 460
= 1051 1
imp 1144 1070
spec 102 1087 552
spec 1145 460 1146
= 1 935
+ 1 119
+ 104 1149
+ 119 8
+ 5 120
= 1151 1152
spec 994 1 995
spec 1153 119 1154
+ 104 120
+ 119 1013
= 1157 120
spec 1004 1 1005
refl 1156
law 1160
subst 1158 120 1149 1159 1161
spec 1012 1 1018
subst 936 1156 1150 1162 1163
subst 936 1150 1087 1155 1164
refl 460
law 1166
subst 1148 460 1087 1165 1167
mp 1143 1147 1168
mp 1056 1142 1169
mp 952 1050 1170
subst 914 460 461 945 1171
mp 897 934 1172
= 453 880
imp 1174 86
all 1175
imp 1176 86
= 889 452
imp 1178 86
all 1179
imp 1180 86
+ 474 119
= 906 1182
imp 1183 86
all 1184
imp 1185 86
+ 1182 1
= 1187 5
imp 1188 86
all 1189
imp 1190 86
imp 1191 910
imp 1186 1192
= 499 17
imp 1194 86
all 1195
imp 1196 86
= 499 5
imp 1198 86
all 1199
imp 1200 86
imp 100 1201
imp 1197 1202
all 1203
+ 323 17
spec 117 461 552
spec 1204 1205 1206
spec 1193 459 1207
= 461 1205
= 888 1
imp 1210 910
spec 102 461 552
spec 1211 1205 1212
= 1 452
+ 327 1
+ 1 327
= 1215 1216
spec 15 323 552
spec 1217 17 1218
refl 1205
law 1220
subst 1214 1205 461 1219 1221
mp 1209 1213 1222
mp 1181 1208 1223
+ 454 1
= 1225 880
imp 1226 86
all 1227
imp 1228 86
+ 327 323
= 1187 1230
imp 1231 86
all 1232
imp 1233 86
+ 1230 1
= 1235 5
imp 1236 86
all 1237
imp 1238 86
imp 1239 1191
imp 1234 1240
+ 478 323
+ 1242 1
= 1243 17
imp 1244 86
all 1245
imp 1246 86
= 1243 5
imp 1248 86
all 1249
imp 1250 86
imp 100 1251
imp 1247 1252
all 1253
+ 119 104
spec 117 1205 552
spec 1254 1255 1256
spec 1241 459 1257
mp 458 1258 552
= 1255 459
= 454 1
imp 1261 1239
spec 102 1255 552
spec 1262 459 1263
spec 1004 104 1005
mp 1260 1264 1265
mp 1229 1259 1266
mp 1177 1224 1267
mp 893 1173 1268
mp 886 887 1269
intro 1270
dne 1271
intro 1272
= 0 56
imp 250 1126
spec 172 0 552
spec 1275 56 1276
= 242 140
imp 1278 86
all 1279
imp 1280 86
imp 250 1281
imp 1109 1282
spec 257 5 552
spec 1283 1 1284
= 0 5
imp 1286 86
= 2 17
imp 1288 86
all 1289
imp 1290 86
spec 1128 5 1129
spec 94 5 552
mp 1291 1292 1293
subst 174 0 5 552 1134
mp 209 552 1295
intro 1296
mp 1287 1294 1297
mp 246 1285 1298
mp 250 1299 1138
mp 254 1277 1300
= 1 66
refl 56
law 1303
subst 1302 56 0 552 1304
mp 1274 1301 1305
intro 1306
dne 1307
mp 209 1273 1308
intro 1309
dne 1310
intro 1311
intro 1312
intro 1313
gen 1314
gen 1315
gen 1316
gen 1317
gen 1318
gen 1319
mp 472 879 1320
intro 1321
+ 434 17
+ 1323 1
= 1324 127
imp 1325 86
all 1326
imp 1327 86
= 441 1323
imp 1329 86
all 1330
imp 1331 86
+ 323 104
s 1333
+ 1334 1
s 323
+ 1336 104
= 1335 1337
imp 1338 86
all 1339
imp 1340 86
+ 1337 1
= 1342 5
imp 1343 86
all 1344
imp 1345 86
= 1335 5
imp 1347 86
all 1348
imp 1349 86
imp 1346 1350
imp 1341 1351
+ 327 119
s 1353
+ 1354 1
= 1355 17
imp 1356 86
all 1357
imp 1358 86
= 1355 5
imp 1360 86
all 1361
imp 1362 86
imp 100 1363
imp 1359 1364
all 1365
s 104
+ 1367 5
s 127
spec 117 1369 552
spec 1366 1368 1370
spec 1352 25 1371
= 1369 1368
= 440 1
imp 1374 1350
spec 102 1369 552
spec 1375 1368 1376
= 1 1323
s 120
= 435 1379
spec 11 104 552
spec 1380 5 1381
refl 1368
law 1383
subst 1378 1368 1369 1382 1384
mp 1373 1377 1385
mp 1332 1372 1386
+ 1336 1
= 1388 119
imp 1389 86
all 1390
imp 1391 86
+ 119 5
= 1342 1393
imp 1394 86
all 1395
imp 1396 86
imp 113 1397
imp 1392 1398
s 327
+ 1400 1
= 1401 323
imp 1402 86
all 1403
imp 1404 86
+ 1400 17
+ 1406 1
= 1407 1013
imp 1408 86
all 1409
imp 1410 86
imp 100 1411
imp 1405 1412
all 1413
s 474
+ 1415 1
= 1416 104
imp 1417 86
all 1418
imp 1419 86
+ 1415 17
+ 1421 1
= 1422 127
imp 1423 86
all 1424
imp 1425 86
imp 100 1426
imp 1420 1427
all 1428
all 1429
spec 136 1367 552
spec 1430 17 1431
spec 1414 5 1432
spec 1399 1 1433
mp 439 1434 552
mp 100 1435 552
mp 1328 1387 1436
intro 1437
intro 1438
gen 1439
gen 1440
gen 1441
gen 1442
mp 451 1322 1443
intro 1444
imp 405 320
* 323 0
* 1447 0
+ 1448 1
= 1449 329
imp 1450 86
all 1451
imp 1452 86
imp 208 1453
* 327 0
* 1455 0
+ 1456 1
= 1457 339
imp 1458 86
all 1459
imp 1460 86
imp 208 1461
imp 1462 86
imp 1454 1463
imp 1464 86
imp 1465 86
imp 264 1466
imp 1467 86
imp 1468 86
= 119 0
imp 1470 86
imp 1471 320
* 327 323
* 1473 323
+ 1474 1
* 474 17
* 1476 17
= 1475 1477
imp 1478 86
all 1479
imp 1480 86
imp 1471 1481
* 474 104
* 1483 104
+ 1484 1
= 1485 336
imp 1486 86
all 1487
imp 1488 86
imp 321 1489
imp 1490 86
imp 1482 1491
imp 1492 86
imp 1493 86
imp 1472 1494
imp 1495 86
subst 588 17 0 552 686
* 474 5
* 1498 5
= 1475 1499
imp 1500 86
all 1501
imp 1502 86
imp 1471 1503
= 1485 1456
imp 1505 86
all 1506
imp 1507 86
imp 321 1508
imp 1509 86
imp 1504 1510
imp 1511 86
imp 1512 86
imp 1472 1513
imp 1514 86
subst 707 1 0 552 785
= 1457 1499
imp 1517 86
all 1518
imp 1519 86
imp 208 1520
* 474 0
* 1522 0
+ 1523 1
= 1524 1474
imp 1525 86
all 1526
imp 1527 86
imp 208 1528
imp 1529 86
imp 1521 1530
imp 1531 86
imp 1532 86
imp 264 1533
imp 1534 86
* 478 5
* 1536 5
= 1524 1537
imp 1538 86
all 1539
imp 1540 86
imp 208 1541
* 478 0
* 1543 0
+ 1544 1
= 1545 1477
imp 1546 86
all 1547
imp 1548 86
imp 208 1549
imp 1550 86
imp 1542 1551
imp 1552 86
imp 1553 86
imp 264 1554
imp 1555 86
all 1556
* 487 5
* 1558 5
= 267 1559
imp 1560 86
all 1561
imp 1562 86
imp 208 1563
* 487 0
* 1565 0
+ 1566 1
= 1567 277
imp 1568 86
all 1569
imp 1570 86
imp 208 1571
imp 1572 86
imp 1564 1573
imp 1574 86
imp 1575 86
imp 264 1576
imp 1577 86
all 1578
all 1579
spec 291 323 552
spec 1580 119 1581
spec 1557 104 1582
spec 1535 5 1583
mp 1468 552 1584
intro 1585
dne 1586
subst 1515 0 1 1516 1587
subst 1496 0 17 1497 1588
intro 1589
= 1457 1484
imp 1591 86
all 1592
imp 1593 86
imp 208 1594
+ 1499 1
= 1596 1474
imp 1597 86
all 1598
imp 1599 86
imp 175 1600
imp 1601 86
imp 1595 1602
imp 1603 86
imp 1604 86
imp 369 1605
imp 1606 86
imp 1607 86
= 337 1484
imp 1609 86
all 1610
imp 1611 86
imp 175 1612
+ 1477 1
= 1614 1474
imp 1615 86
all 1616
imp 1617 86
imp 221 1618
imp 1619 86
imp 1613 1620
imp 1621 86
imp 1622 86
imp 560 1623
imp 1624 86
imp 1625 86
subst 1626 17 0 552 552
subst 1608 1 0 552 1627
mp 1469 1590 1628
intro 1629
mp 221 552 552
mp 174 1630 1631
mp 424 552 1632
intro 1633
= 1449 1456
imp 1635 86
all 1636
imp 1637 86
imp 208 1638
imp 1639 345
imp 1640 86
imp 1641 86
imp 369 1642
imp 1643 86
imp 1644 86
imp 1471 174
= 1596 1456
imp 1647 86
all 1648
imp 1649 86
imp 175 1650
imp 1651 86
imp 1482 1652
imp 1653 86
imp 1654 86
imp 1646 1655
imp 1656 86
imp 405 207
= 1457 1448
imp 1659 86
all 1660
imp 1661 86
imp 208 1662
imp 1663 86
imp 412 1664
imp 1665 86
imp 1666 86
imp 1658 1667
imp 1668 86
imp 1669 411
imp 411 1669
imp 1671 86
imp 1670 1672
imp 1471 207
= 1524 1456
imp 1675 86
all 1676
imp 1677 86
imp 208 1678
imp 1679 86
imp 1504 1680
imp 1681 86
imp 1682 86
imp 1674 1683
imp 1684 86
imp 1685 1503
imp 1503 1685
imp 1687 86
imp 1686 1688
imp 1689 86
= 1614 1537
imp 1691 86
all 1692
imp 1693 86
imp 221 1694
= 1545 1523
imp 1696 86
all 1697
imp 1698 86
imp 208 1699
imp 1700 86
imp 1695 1701
imp 1702 86
imp 1703 86
imp 293 1704
imp 1705 86
imp 1706 1694
imp 1694 1706
imp 1708 86
imp 1707 1709
imp 1710 86
all 1711
= 294 1559
imp 1713 86
all 1714
imp 1715 86
imp 221 1716
= 1567 266
imp 1718 86
all 1719
imp 1720 86
imp 208 1721
imp 1722 86
imp 1717 1723
imp 1724 86
imp 1725 86
imp 293 1726
imp 1727 86
imp 1728 1716
imp 1716 1728
imp 1730 86
imp 1729 1731
imp 1732 86
all 1733
all 1734
spec 318 323 552
spec 1735 119 1736
spec 1712 104 1737
spec 1690 1 1738
mp 1671 552 552
intro 1740
intro 1741
mp 1673 1739 1742
intro 1743
dne 1744
imp 343 86
= 1614 5
imp 1747 86
all 1748
imp 1749 86
imp 1750 86
= 8 1477
imp 1752 86
all 1753
imp 1754 86
imp 1751 1755
* 119 104
* 1757 104
* 323 1
* 1759 1
spec 189 1760 552
spec 1756 1758 1761
imp 1644 343
imp 343 1644
imp 1764 86
imp 1763 1765
= 1457 1523
imp 1767 86
all 1768
imp 1769 86
imp 208 1770
imp 1771 1602
imp 1772 86
imp 1773 86
imp 369 1774
imp 1775 86
imp 1776 1600
imp 1600 1776
imp 1778 86
imp 1777 1779
imp 1780 86
= 1524 1544
imp 1782 86
all 1783
imp 1784 86
imp 208 1785
+ 1537 1
= 1787 1477
imp 1788 86
all 1789
imp 1790 86
imp 175 1791
imp 1792 86
imp 1786 1793
imp 1794 86
imp 1795 86
imp 369 1796
imp 1797 86
imp 1798 1791
imp 1791 1798
imp 1800 86
imp 1799 1801
imp 1802 86
all 1803
= 267 1566
imp 1805 86
all 1806
imp 1807 86
imp 208 1808
+ 1559 1
= 1810 277
imp 1811 86
all 1812
imp 1813 86
imp 175 1814
imp 1815 86
imp 1809 1816
imp 1817 86
imp 1818 86
imp 369 1819
imp 1820 86
imp 1821 1814
imp 1814 1821
imp 1823 86
imp 1822 1824
imp 1825 86
all 1826
all 1827
spec 394 323 552
spec 1828 119 1829
spec 1804 104 1830
spec 1781 1 1831
mp 1764 552 552
intro 1833
intro 1834
mp 1766 1832 1835
intro 1836
dne 1837
mp 343 1838 552
mp 1644 552 1839
intro 1840
mp 1746 1762 1841
mp 411 1745 1842
subst 1657 0 5 941 1843
subst 1496 0 17 1497 1844
intro 1845
imp 1521 1620
imp 1847 86
imp 1848 86
imp 210 1849
imp 1850 86
imp 1851 86
subst 1852 5 0 552 1627
mp 1645 1846 1853
mp 424 552 1854
intro 1855
mp 221 1634 1856
intro 1857
dne 1858
intro 1859
imp 715 322
spec 262 5 552
spec 1861 1 1862
mp 259 1863 552
mp 260 1860 1864
intro 1865
mp 405 552 552
mp 320 1866 1867
mp 424 552 1868
intro 1869
imp 321 207
imp 334 1664
imp 1872 86
imp 1873 86
imp 1871 1874
imp 1875 86
imp 1876 86
= 337 1477
imp 1878 86
all 1879
imp 1880 86
imp 175 1881
* 327 119
* 1883 119
= 1485 1884
imp 1885 86
all 1886
imp 1887 86
imp 321 1888
imp 1889 86
imp 1882 1890
imp 1891 86
imp 1892 86
imp 351 1893
imp 1894 86
= 1 119
refl 104
law 1897
subst 1896 104 0 552 1898
imp 208 320
imp 1521 1890
imp 1901 86
imp 1902 86
imp 1900 1903
imp 1904 86
+ 1884 1
= 1906 1499
imp 1907 86
all 1908
imp 1909 86
imp 405 1910
imp 1911 1680
imp 1912 86
imp 1913 86
imp 1658 1914
imp 1915 86
imp 1916 86
= 1596 1884
imp 1918 86
all 1919
imp 1920 86
imp 175 1921
imp 1922 86
imp 1771 1923
imp 1924 86
imp 1925 86
imp 369 1926
imp 1927 86
imp 1917 1928
imp 1706 86
imp 1930 1798
all 1931
imp 1728 86
imp 1933 1821
all 1934
all 1935
spec 400 323 552
spec 1936 119 1937
spec 1932 17 1938
spec 1929 5 1939
mp 1877 1940 552
subst 1905 0 1 1516 1941
subst 1895 0 104 1899 1942
intro 1943
imp 405 174
= 1906 1484
imp 1946 86
all 1947
imp 1948 86
imp 405 1949
imp 1950 1652
imp 1951 86
imp 1952 86
imp 1945 1953
imp 1954 86
imp 1955 86
= 1614 336
imp 1957 86
all 1958
imp 1959 86
imp 221 1960
imp 1961 86
imp 1950 1962
imp 1963 86
imp 1964 86
imp 406 1965
imp 1966 86
imp 1967 86
subst 1968 104 0 552 552
subst 1956 1 0 552 1969
mp 1877 1944 1970
intro 1971
mp 174 1972 1631
mp 424 552 1973
intro 1974
= 326 1456
imp 1976 86
all 1977
imp 1978 86
imp 321 1979
= 337 1448
imp 1981 86
all 1982
imp 1983 86
imp 175 1984
imp 1985 86
imp 1980 1986
imp 1987 86
imp 1988 86
imp 322 1989
imp 1990 86
imp 1991 86
= 1457 1477
imp 1993 86
all 1994
imp 1995 86
imp 208 1996
imp 1997 1923
imp 1998 86
imp 1999 86
imp 369 2000
imp 2001 86
= 1524 1884
imp 2003 86
all 2004
imp 2005 86
imp 208 2006
imp 2007 86
imp 1521 2008
imp 2009 86
imp 2010 86
imp 264 2011
imp 2012 86
spec 1557 17 1582
spec 2013 1 2014
subst 2002 0 5 941 2015
subst 1895 0 104 1899 2016
intro 2017
= 1614 1456
imp 2019 86
all 2020
imp 2021 86
imp 221 2022
imp 2023 86
imp 1911 2024
imp 2025 86
imp 2026 86
imp 406 2027
imp 2028 86
imp 2029 86
subst 2030 5 0 552 1969
mp 1992 2018 2031
mp 424 552 2032
intro 2033
mp 221 1975 2034
intro 2035
dne 2036
intro 2037
mp 260 2038 1864
mp 424 552 2039
intro 2040
mp 405 1870 2041
intro 2042
dne 2043
intro 2044
imp 597 1646
spec 262 104 552
spec 2046 17 2047
mp 402 2048 552
mp 1446 2045 2049
intro 2050
intro 2051
intro 2052
gen 2053
gen 2054
gen 2055
gen 2056
gen 2057
gen 2058
mp 433 1445 2059
intro 2060
= 275 1448
imp 2062 86
all 2063
imp 2064 86
imp 208 2065
* 323 5
* 2067 5
+ 2068 1
= 2069 1758
imp 2070 86
all 2071
imp 2072 86
imp 175 2073
imp 2074 86
imp 2066 2075
imp 2076 86
imp 2077 86
imp 369 2078
imp 2079 86
imp 2080 2073
imp 2073 2080
imp 2082 86
imp 2081 2083
imp 2084 86
* 323 17
* 2086 17
= 337 2087
imp 2088 86
all 2089
imp 2090 86
imp 175 2091
imp 2092 86
imp 1639 2093
imp 2094 86
imp 2095 86
imp 369 2096
imp 2097 86
imp 2098 2091
imp 2091 2098
imp 2100 86
imp 2099 2101
imp 2102 86
all 2103
= 267 1523
imp 2105 86
all 2106
imp 2107 86
imp 208 2108
= 1596 277
imp 2110 86
all 2111
imp 2112 86
imp 175 2113
imp 2114 86
imp 2109 2115
imp 2116 86
imp 2117 86
imp 369 2118
imp 2119 86
imp 2120 2113
imp 2113 2120
imp 2122 86
imp 2121 2123
imp 2124 86
all 2125
all 2126
spec 394 104 552
spec 2127 17 2128
spec 2104 5 2129
spec 2085 1 2130
mp 388 552 552
intro 2132
intro 2133
mp 390 2131 2134
intro 2135
dne 2136
imp 298 86
+ 1758 1
= 2139 5
imp 2140 86
all 2141
imp 2142 86
imp 2143 86
= 8 1758
imp 2145 86
all 2146
imp 2147 86
imp 2144 2148
* 104 1
* 2150 1
* 66 5
spec 189 2152 552
spec 2149 2151 2153
= 2139 2068
imp 2155 86
all 2156
imp 2157 86
imp 321 2158
= 1449 274
imp 2160 86
all 2161
imp 2162 86
imp 208 2163
imp 2164 86
imp 2159 2165
imp 2166 86
imp 2167 86
imp 1871 2168
imp 2169 86
imp 2170 2158
imp 2158 2170
imp 2172 86
imp 2171 2173
imp 2174 86
+ 2087 1
= 2176 336
imp 2177 86
all 2178
imp 2179 86
imp 221 2180
imp 2181 1664
imp 2182 86
imp 2183 86
imp 293 2184
imp 2185 86
imp 2186 2180
imp 2180 2186
imp 2188 86
imp 2187 2189
imp 2190 86
all 2191
= 294 1499
imp 2193 86
all 2194
imp 2195 86
imp 221 2196
= 1524 266
imp 2198 86
all 2199
imp 2200 86
imp 208 2201
imp 2202 86
imp 2197 2203
imp 2204 86
imp 2205 86
imp 293 2206
imp 2207 86
imp 2208 2196
imp 2196 2208
imp 2210 86
imp 2209 2211
imp 2212 86
all 2213
all 2214
spec 318 104 552
spec 2215 17 2216
spec 2192 5 2217
spec 2175 1 2218
mp 312 552 552
intro 2220
intro 2221
mp 314 2219 2222
intro 2223
dne 2224
mp 298 2225 552
mp 310 552 2226
intro 2227
mp 2138 2154 2228
mp 379 2137 2229
intro 2230
gen 2231
gen 2232
gen 2233
gen 2234
mp 401 2061 2235
intro 2236
imp 175 207
imp 374 86
imp 380 2239
imp 2240 86
imp 2241 86
imp 2238 2242
imp 2243 86
imp 2244 379
imp 379 2244
imp 2246 86
imp 2245 2247
= 2176 215
imp 2249 86
all 2250
imp 2251 86
imp 221 2252
imp 2066 86
imp 2253 2254
imp 2255 86
imp 2256 86
imp 293 2257
imp 2258 86
imp 2259 2252
imp 2252 2259
imp 2261 86
imp 2260 2262
imp 2263 86
= 413 2068
imp 2265 86
all 2266
imp 2267 86
imp 221 2268
imp 1639 86
imp 2269 2270
imp 2271 86
imp 2272 86
imp 293 2273
imp 2274 86
imp 2275 2268
imp 2268 2275
imp 2277 86
imp 2276 2278
imp 2279 86
all 2280
= 294 336
imp 2282 86
all 2283
imp 2284 86
imp 221 2285
= 1457 266
imp 2287 86
all 2288
imp 2289 86
imp 208 2290
imp 2291 86
imp 2286 2292
imp 2293 86
imp 2294 86
imp 293 2295
imp 2296 86
imp 2297 2285
imp 2285 2297
imp 2299 86
imp 2298 2300
imp 2301 86
all 2302
all 2303
spec 318 17 552
spec 2304 104 2305
spec 2281 1 2306
spec 2264 5 2307
mp 2245 552 552
intro 2309
intro 2310
mp 2248 2308 2311
intro 2312
dne 2313
imp 386 2244
imp 2244 386
imp 2316 86
imp 2315 2317
imp 2074 2254
imp 2319 86
imp 2320 86
imp 2238 2321
imp 2322 86
imp 2080 2323
imp 2323 2080
imp 2325 86
imp 2324 2326
imp 2327 86
imp 1454 345
imp 2329 86
imp 2330 86
imp 369 2331
imp 2332 86
imp 1454 86
imp 344 2334
imp 2335 86
imp 2336 86
imp 2238 2337
imp 2338 86
imp 2333 2339
imp 2339 2333
imp 2341 86
imp 2340 2342
imp 2343 86
all 2344
* 327 104
* 2346 104
+ 2347 1
= 2348 1477
imp 2349 86
all 2350
imp 2351 86
imp 321 2352
imp 2353 1602
imp 2354 86
imp 2355 86
imp 322 2356
imp 2357 86
imp 2353 86
imp 1601 2359
imp 2360 86
imp 2361 86
imp 351 2362
imp 2363 86
imp 2358 2364
imp 2364 2358
imp 2366 86
imp 2365 2367
imp 2368 86
all 2369
all 2370
* 478 17
* 2372 17
= 1485 2373
imp 2374 86
all 2375
imp 2376 86
imp 321 2377
* 474 119
* 2379 119
= 1787 2380
imp 2381 86
all 2382
imp 2383 86
imp 175 2384
imp 2385 86
imp 2378 2386
imp 2387 86
imp 2388 86
imp 322 2389
imp 2390 86
imp 2378 86
imp 2385 2392
imp 2393 86
imp 2394 86
imp 351 2395
imp 2396 86
imp 2391 2397
imp 2397 2391
imp 2399 86
imp 2398 2400
imp 2401 86
all 2402
all 2403
all 2404
* 487 17
* 2406 17
= 326 2407
imp 2408 86
all 2409
imp 2410 86
imp 321 2411
= 1810 339
imp 2413 86
all 2414
imp 2415 86
imp 175 2416
imp 2417 86
imp 2412 2418
imp 2419 86
imp 2420 86
imp 322 2421
imp 2422 86
imp 2412 86
imp 2417 2424
imp 2425 86
imp 2426 86
imp 351 2427
imp 2428 86
imp 2423 2429
imp 2429 2423
imp 2431 86
imp 2430 2432
imp 2433 86
all 2434
all 2435
all 2436
all 2437
spec 367 104 552
spec 2438 17 2439
spec 2405 5 2440
spec 2371 0 2441
spec 2345 0 2442
spec 2328 1 2443
mp 2315 552 552
intro 2445
intro 2446
mp 2318 2444 2447
intro 2448
dne 2449
mp 386 2450 552
mp 2244 2314 2451
intro 2452
mp 387 552 2453
mp 2316 552 552
intro 2455
intro 2456
mp 2318 2444 2457
intro 2458
dne 2459
mp 2246 552 552
intro 2461
intro 2462
mp 2248 2308 2463
intro 2464
dne 2465
mp 379 2466 552
mp 2244 2460 2467
intro 2468
mp 388 2454 2469
intro 2470
gen 2471
gen 2472
gen 2473
gen 2474
mp 395 2237 2475
intro 2476
mp 321 552 552
mp 174 552 2478
intro 2479
dne 2480
intro 2481
mp 351 552 2482
mp 344 552 552
mp 334 2484 552
intro 2485
mp 354 2483 2486
intro 2487
intro 2488
intro 2484
intro 2490
mp 346 552 2491
intro 2492
dne 2493
mp 344 2489 2494
intro 2495
mp 334 552 552
intro 2497
intro 2498
mp 346 552 2499
intro 2500
dne 2501
mp 334 2496 2502
intro 2503
mp 347 552 552
intro 2505
intro 2506
mp 349 552 2507
intro 2508
dne 2509
mp 347 2504 2510
intro 2511
mp 322 552 552
intro 2513
intro 2514
mp 349 552 2515
intro 2516
dne 2517
mp 322 2512 2518
intro 2519
mp 350 2520 552
intro 2521
mp 358 552 2522
mp 175 552 552
mp 320 552 2524
intro 2525
dne 2526
intro 2527
mp 322 552 2528
mp 344 2497 552
intro 2530
mp 347 2529 2531
intro 2532
intro 2533
mp 353 552 2499
intro 2535
dne 2536
mp 334 2534 2537
intro 2538
mp 353 552 2491
intro 2540
dne 2541
mp 344 2539 2542
intro 2543
mp 354 552 552
intro 2545
intro 2546
mp 356 552 2547
intro 2548
dne 2549
mp 354 2544 2550
intro 2551
mp 351 552 552
intro 2553
intro 2554
mp 356 552 2555
intro 2556
dne 2557
mp 351 2552 2558
intro 2559
mp 357 2560 552
intro 2561
mp 359 2523 2562
intro 2563
gen 2564
gen 2565
gen 2566
gen 2567
gen 2568
gen 2569
mp 368 2477 2570
intro 2571
mp 298 552 1631
intro 2573
= 375 2087
imp 2575 86
all 2576
imp 2577 86
= 8 2087
imp 2579 86
all 2580
imp 2581 86
* 17 0
* 2583 0
= 1 266
= 266 1
* 0 0
mul0 0
law 2588
* 1 0
= 266 2590
mul0 17
law 2592
refl 2584
law 2594
subst 2591 2583 0 2593 2595
subst 2586 2587 0 2589 2596
subst 2585 2584 0 2597 2595
spec 94 2151 552
subst 2582 0 2584 2598 2599
subst 2578 0 5 941 2600
mp 298 552 2601
intro 2602
mp 221 2574 2603
intro 2604
dne 2605
intro 2606
mp 304 552 552
intro 2608
intro 2609
mp 306 552 2610
intro 2611
dne 2612
mp 304 2607 2613
intro 2614
mp 299 552 552
intro 2616
intro 2617
mp 306 552 2618
intro 2619
dne 2620
mp 299 2615 2621
intro 2622
mp 307 552 552
intro 2624
intro 2625
mp 309 552 2626
intro 2627
dne 2628
mp 307 2623 2629
intro 2630
mp 293 552 552
intro 2632
intro 2633
mp 309 552 2634
intro 2635
dne 2636
mp 293 2631 2637
intro 2638
mp 310 2639 552
intro 2640
mp 311 552 2641
intro 1134
mp 293 552 2643
intro 552
mp 299 552 2645
mp 207 552 1134
intro 2647
dne 2648
intro 2649
mp 304 2646 2650
intro 2651
mp 307 2644 2652
intro 2653
intro 2654
mp 312 2642 2655
intro 2656
gen 2657
gen 2658
gen 2659
gen 2660
mp 319 2572 2661
intro 2662
mp 264 552 2650
mp 272 552 2650
mp 282 2665 2650
intro 2666
mp 285 2664 2667
intro 2668
gen 2669
gen 2670
gen 2671
gen 2672
mp 292 2663 2673
intro 2674
mp 174 552 1308
intro 2676
mp 209 552 552
intro 2678
dne 2679
mp 174 552 2680
intro 2681
mp 221 2677 2682
intro 2683
dne 2684
intro 2685
intro 2686
gen 2687
gen 2688
mp 263 2675 2689
intro 2690
* 51 51
+ 2692 1
= 2693 66
imp 2694 86
all 2695
imp 2696 86
= 242 2692
imp 2698 86
all 2699
imp 2700 86
= 2693 5
imp 2702 86
all 2703
imp 2704 86
imp 2705 250
imp 2701 2706
imp 100 250
imp 246 2708
all 2709
spec 117 51 552
spec 2710 2692 2711
spec 2707 56 2712
= 51 2692
= 51 1
imp 2715 250
spec 102 51 552
spec 2716 2692 2717
= 1 2692
spec 53 51 552
refl 2692
law 2721
subst 2719 2692 51 2720 2722
mp 2714 2718 2723
mp 2701 2713 2724
= 2693 140
imp 2726 86
all 2727
imp 2728 86
imp 250 2729
imp 1109 2730
= 242 119
imp 2732 86
all 2733
imp 2734 86
+ 816 1
= 2736 214
imp 2737 86
all 2738
imp 2739 86
imp 100 2740
imp 2735 2741
all 2742
= 2736 140
imp 2744 86
all 2745
imp 2746 86
imp 100 2747
imp 1109 2748
all 2749
all 2750
spec 149 51 552
spec 2751 5 2752
spec 2743 51 2753
spec 2731 1 2754
mp 246 2755 552
mp 250 2756 552
mp 2697 2725 2757
intro 2758
intro 2759
gen 2760
gen 2761
mp 258 2691 2762
intro 2763
mp 210 552 2650
mp 220 552 2650
+ 119 2067
* 51 2767
* 2768 2767
= 2069 2769
imp 2770 86
all 2771
imp 2772 86
+ 17 335
* 51 2774
* 2775 2774
= 337 2776
imp 2777 86
all 2778
imp 2779 86
all 2780
spec 205 104 552
spec 2781 17 2782
spec 2773 5 2783
intro 2784
mp 231 2766 2785
intro 2786
mp 234 2765 2787
intro 2788
gen 2789
gen 2790
gen 2791
gen 2792
mp 241 2764 2793
intro 2794
* 140 140
+ 2796 1
= 2797 199
imp 2798 86
all 2799
imp 2800 86
= 196 2796
imp 2802 86
all 2803
imp 2804 86
* 138 138
= 223 2806
imp 2807 86
all 2808
imp 2809 86
+ 2806 1
= 2811 5
imp 2812 86
all 2813
imp 2814 86
= 223 5
imp 2816 86
all 2817
imp 2818 86
imp 2815 2819
imp 2810 2820
+ 5 67
* 51 2822
* 2823 2822
= 326 17
imp 2825 86
all 2826
imp 2827 86
= 326 5
imp 2829 86
all 2830
imp 2831 86
imp 100 2832
imp 2828 2833
all 2834
* 67 67
* 67 1
spec 117 2837 552
spec 2835 2836 2838
spec 2821 2824 2839
= 8 140
imp 2841 86
all 2842
imp 2843 86
+ 140 1
= 2845 140
imp 2846 86
all 2847
imp 2848 86
= 139 138
imp 2850 86
all 2851
imp 2852 86
* 138 5
= 223 2854
imp 2855 86
all 2856
imp 2857 86
imp 100 2858
imp 2853 2859
+ 324 1
= 2861 324
imp 2862 86
all 2863
imp 2864 86
* 324 17
+ 2866 1
* 324 5
= 2867 2868
imp 2869 86
all 2870
imp 2871 86
imp 100 2872
imp 2865 2873
all 2874
+ 1883 1
= 2876 104
imp 2877 86
all 2878
imp 2879 86
* 1883 17
+ 2881 1
= 2882 140
imp 2883 86
all 2884
imp 2885 86
imp 100 2886
imp 2880 2887
all 2888
all 2889
spec 149 67 552
spec 2890 67 2891
spec 2875 1 2892
spec 2860 67 2893
spec 89 67 552
mp 2849 2894 2895
+ 561 1
= 2897 140
imp 2898 86
all 2899
imp 2900 86
= 8 561
imp 2902 86
all 2903
imp 2904 86
= 25 816
imp 2906 86
all 2907
imp 2908 86
= 2736 5
imp 2910 86
all 2911
imp 2912 86
imp 2913 100
imp 2909 2914
spec 117 1 552
spec 116 52 2916
spec 2915 67 2917
= 1 52
spec 102 1 552
spec 101 52 2920
= 1 561
spec 53 1 552
refl 52
law 2924
subst 2922 52 1 2923 2925
mp 2919 2921 2926
mp 2905 2918 2927
= 2736 138
imp 2929 86
all 2930
imp 2931 86
= 139 5
imp 2933 86
all 2934
imp 2935 86
imp 2936 2913
imp 2932 2937
+ 503 1
= 2939 17
imp 2940 86
all 2941
imp 2942 86
= 2939 5
imp 2944 86
all 2945
imp 2946 86
imp 100 2947
imp 2943 2948
all 2949
spec 117 52 552
spec 2950 67 2951
spec 2938 67 2952
= 242 323
imp 2954 86
all 2955
imp 2956 86
= 2736 2067
imp 2958 86
all 2959
imp 2960 86
imp 100 2961
imp 2957 2962
all 2963
spec 2751 17 2752
spec 2964 1 2965
spec 2742 1 2966
= 0 17
imp 2968 86
= 2 104
imp 2970 86
all 2971
imp 2972 86
spec 1128 17 1129
spec 94 17 552
mp 2973 2974 2975
subst 174 0 17 552 1134
mp 320 552 2977
intro 2978
mp 2969 2976 2979
mp 1109 2967 2980
spec 89 1 552
mp 89 2981 2982
mp 2901 2953 2983
= 67 67
= 140 1
imp 2986 2936
spec 102 67 552
spec 2987 67 2988
refl 67
law 2990
mp 2985 2989 2991
mp 2849 2984 2992
mp 2901 2928 2993
mp 2844 2896 2994
mp 2805 2840 2995
= 2797 2796
imp 2997 86
all 2998
imp 2999 86
= 2811 2806
imp 3001 86
all 3002
imp 3003 86
imp 2815 2815
imp 3004 3005
* 324 324
+ 3007 1
= 3008 17
imp 3009 86
all 3010
imp 3011 86
= 3008 5
imp 3013 86
all 3014
imp 3015 86
imp 100 3016
imp 3012 3017
all 3018
spec 117 2836 552
spec 3019 2836 3020
spec 3006 2824 3021
= 2836 2836
= 2796 1
imp 3024 2815
spec 102 2836 552
spec 3025 2836 3026
refl 2836
law 3028
mp 3023 3027 3029
mp 3000 3022 3030
* 197 197
+ 3032 1
= 3033 199
imp 3034 86
all 3035
imp 3036 86
= 2797 3032
imp 3038 86
all 3039
imp 3040 86
* 224 224
= 2811 3042
imp 3043 86
all 3044
imp 3045 86
+ 3042 1
= 3047 5
imp 3048 86
all 3049
imp 3050 86
imp 3051 2815
imp 3046 3052
* 2822 2822
spec 3019 3054 3020
spec 3053 2824 3055
= 2845 197
imp 3057 86
all 3058
imp 3059 86
= 139 224
imp 3061 86
all 3062
imp 3063 86
* 224 5
= 2811 3065
imp 3066 86
all 3067
imp 3068 86
imp 2936 3069
imp 3064 3070
+ 119 324
= 2861 3072
imp 3073 86
all 3074
imp 3075 86
* 3072 5
= 2867 3077
imp 3078 86
all 3079
imp 3080 86
imp 100 3081
imp 3076 3082
all 3083
spec 2890 2822 2891
spec 3084 67 3085
spec 3071 2822 3086
+ 0 140
+ 3088 1
= 3089 197
imp 3090 86
all 3091
imp 3092 86
= 2845 3088
imp 3094 86
all 3095
imp 3096 86
+ 0 138
= 139 3098
imp 3099 86
all 3100
imp 3101 86
+ 3098 1
= 3103 5
imp 3104 86
all 3105
imp 3106 86
imp 3107 2936
imp 3102 3108
= 2861 17
imp 3110 86
all 3111
imp 3112 86
= 2861 5
imp 3114 86
all 3115
imp 3116 86
imp 100 3117
imp 3113 3118
all 3119
+ 0 67
spec 117 67 552
spec 3120 3121 3122
spec 3109 2822 3123
= 67 3121
spec 2987 3121 2988
* 1 17
= 1 3088
= 3088 1
+ 0 3127
spec 3 3127 552
= 3088 2
* 1 104
= 2150 3133
spec 63 17 552
spec 3134 1 3135
refl 3121
law 3137
subst 3132 67 3127 3136 3138
subst 3129 3130 3127 3131 3139
subst 3128 3121 3127 3140 3138
subst 2986 3127 3121 3141 3136
mp 3125 3126 3142
mp 3097 3124 3143
+ 197 1
= 3145 197
imp 3146 86
all 3147
imp 3148 86
= 3103 224
imp 3150 86
all 3151
imp 3152 86
+ 224 1
= 3154 5
imp 3155 86
all 3156
imp 3157 86
imp 3158 3107
imp 3153 3159
+ 0 324
+ 3161 1
= 3162 17
imp 3163 86
all 3164
imp 3165 86
= 3162 5
imp 3167 86
all 3168
imp 3169 86
imp 100 3170
imp 3166 3171
all 3172
spec 117 3121 552
spec 3173 2822 3174
spec 3160 2822 3175
= 3103 127
imp 3177 86
all 3178
imp 3179 86
imp 2936 3180
imp 2973 3181
= 2 119
imp 3183 86
all 3184
imp 3185 86
+ 1110 1
= 3187 1393
imp 3188 86
all 3189
imp 3190 86
imp 100 3191
imp 3186 3192
all 3193
= 3187 127
imp 3195 86
all 3196
imp 3197 86
imp 100 3198
imp 2973 3199
all 3200
all 3201
spec 136 0 552
spec 3202 5 3203
spec 3194 67 3204
spec 3182 67 3205
mp 1291 3206 1293
mp 2849 3207 2895
mp 3093 3176 3208
= 2822 2822
= 197 1
imp 3211 3158
spec 102 2822 552
spec 3212 2822 3213
refl 2822
law 3215
mp 3210 3214 3216
mp 3149 3209 3217
mp 3093 3144 3218
mp 3060 3087 3219
mp 3060 3220 3219
mp 3041 3056 3221
= 3054 2824
= 3032 1
imp 3224 3051
spec 102 3054 552
spec 3225 2824 3226
* 17 17
* 1 3228
* 1 3229
* 5 17
* 1 3231
* 5 5
+ 3232 3233
+ 3232 3234
+ 3230 3235
= 1 199
= 199 1
+ 3127 5
* 3239 3239
* 5 104
+ 3241 17
* 3242 3242
= 3243 1
+ 3230 3232
+ 3245 3234
* 104 104
* 5 3247
* 5 3248
* 17 104
* 5 3250
+ 3249 3251
+ 3252 1
+ 3251 1
+ 3249 3254
= 3253 3255
* 119 119
* 17 3257
* 17 3258
+ 3259 5
+ 3260 1
+ 3259 8
= 3261 3262
all 3263
spec 23 3230 552
spec 3264 3232 3265
spec 3256 3234 3266
* 3127 3239
* 5 3239
+ 3268 3269
* 3241 3242
* 17 3242
+ 3271 3272
= 3273 1
+ 3245 3269
+ 3252 3272
= 3276 3253
= 3272 1
* 5 3127
+ 3279 3233
* 17 3241
+ 3281 3228
+ 1 3228
= 3282 3283
= 3281 1
* 61 17
* 3231 1
* 5 67
= 3287 3288
spec 83 1 552
spec 82 5 3290
spec 3289 17 3291
* 56 17
* 66 104
= 3294 3133
= 67 3127
spec 63 5 552
spec 3296 1 3297
refl 3293
law 3299
subst 3295 56 61 3298 3300
= 1 3294
* 140 1
* 104 56
= 3303 3304
all 3305
spec 83 5 552
spec 3306 1 3307
spec 81 17 3308
subst 3302 3293 3279 3309 3300
subst 3285 3293 3286 3301 3310
subst 3285 3286 3232 3292 3311
refl 3280
law 3313
subst 3284 3279 3232 3312 3314
+ 3241 1
* 17 3316
+ 3281 67
= 3317 3318
* 104 8
+ 140 2150
= 3320 3321
all 3322
spec 71 5 552
spec 3323 3127 3324
spec 3319 5 3325
subst 3278 3280 3234 3315 3326
refl 3275
law 3328
subst 3277 3269 3234 3327 3329
+ 1 3272
= 3273 3331
= 3271 1
* 3127 3127
* 3127 5
+ 3334 3335
* 3241 3241
* 3241 17
+ 3337 3338
= 3339 1
+ 3230 3335
+ 3249 3338
+ 3249 1
= 3342 3343
= 3338 1
* 1 66
* 5 276
= 3347 56
spec 3134 5 3135
refl 3346
law 3350
subst 3348 66 3231 3349 3351
* 3241 1
* 5 2150
= 3353 3354
spec 82 17 3290
spec 3355 5 3356
subst 3345 3346 3232 3352 3357
refl 3341
law 3359
subst 3344 3335 3232 3358 3360
+ 1 3338
= 3339 3362
= 3337 1
* 17 3127
* 1 3365
* 104 3241
* 5 3367
= 3368 56
= 3367 1
* 3127 17
spec 3355 17 3356
* 67 17
* 140 104
= 3374 3133
refl 3373
law 3376
subst 3375 67 3127 3136 3377
= 1 3374
* 214 1
* 119 56
= 3380 3381
all 3382
spec 83 17 552
spec 3383 1 3384
spec 3305 17 3385
subst 3379 3373 3365 3386 3377
subst 3370 3373 3371 3378 3387
subst 3370 3371 3229 3372 3388
refl 3366
law 3390
subst 3369 3365 3229 3389 3391
spec 3355 3127 3356
subst 3364 3366 3230 3392 3393
refl 3336
law 3395
subst 3363 3334 3230 3394 3396
subst 3340 3341 3245 3361 3397
* 3241 3316
+ 3337 3353
= 3399 3400
* 17 119
* 3402 8
* 3402 5
* 3402 1
+ 3404 3405
= 3403 3406
all 3407
spec 71 3127 552
spec 3408 3127 3409
spec 3401 5 3410
subst 3333 3336 3245 3398 3411
refl 3270
law 3413
subst 3332 3268 3245 3412 3414
subst 3274 3275 3246 3330 3415
* 3242 1
+ 3353 67
= 3417 3418
+ 3402 5
* 3420 1
+ 3405 56
= 3421 3422
all 3423
spec 77 3127 552
spec 3424 5 3425
spec 3419 3239 3426
subst 3244 3270 3246 3416 3427
subst 3244 3246 3236 3267 3428
* 3239 2822
* 3242 197
= 3431 3417
+ 5 3127
= 25 42
spec 15 5 552
spec 3434 3127 3435
= 197 25
subst 3437 67 3127 3136 3216
subst 3211 3433 3239 3436 3438
refl 3430
law 3440
subst 3432 2822 3239 3439 3441
* 1 197
= 199 3443
= 198 1
* 51 3239
* 51 3242
= 3447 1
* 51 3127
+ 3449 561
* 51 3241
+ 3451 816
= 3452 1
+ 3127 561
+ 3241 816
= 3455 3316
spec 53 5 552
refl 3454
law 3458
subst 3456 561 5 3457 3459
+ 1 816
= 3452 3461
spec 53 3127 552
refl 3450
law 3464
subst 3462 3449 3127 3463 3465
subst 3453 3454 3239 3460 3466
* 51 3316
+ 3451 52
= 3468 3469
* 51 8
+ 561 52
= 3471 3472
all 3473
spec 71 51 552
spec 3474 3127 3475
spec 3470 5 3476
subst 3448 3450 3239 3467 3477
= 198 52
refl 2823
law 3480
subst 3479 2822 3239 3439 3481
subst 3445 3446 3239 3478 3482
refl 2824
law 3484
subst 3444 2823 3239 3483 3485
subst 3238 3430 3240 3442 3486
subst 3238 3240 3236 3429 3487
subst 3237 2824 3236 3488 3485
= 3032 3443
refl 3054
law 3491
subst 3490 2822 3239 3439 3492
subst 3224 3430 3240 3442 3493
subst 3224 3240 3236 3429 3494
subst 3224 3236 2824 3489 3495
mp 3223 3227 3496
mp 3037 3222 3497
mp 2801 3031 3498
mp 2801 2996 3499
mp 203 552 3500
intro 3501
* 3231 17
+ 3503 1
+ 104 3231
* 51 3505
* 3506 3505
= 3504 3507
imp 3508 86
all 3509
imp 3510 86
* 0 5
+ 17 3512
* 51 3513
* 3514 3513
= 2 3515
imp 3516 86
all 3517
imp 3518 86
* 3512 5
+ 3520 1
= 3521 0
imp 3522 86
all 3523
imp 3524 86
* 0 17
* 3526 17
+ 3527 1
= 3528 0
imp 3529 86
all 3530
imp 3531 86
= 3528 5
imp 3533 86
all 3534
imp 3535 86
imp 94 3536
imp 3532 3537
+ 5 48
* 51 3539
* 3540 3539
* 0 104
* 3542 104
+ 3543 1
= 3544 17
imp 3545 86
all 3546
imp 3547 86
= 3544 5
imp 3549 86
all 3550
imp 3551 86
imp 100 3552
imp 3548 3553
all 3554
* 48 1
spec 117 3556 552
spec 3555 0 3557
spec 3538 3541 3558
= 3556 0
= 3520 1
imp 3561 3536
spec 102 3556 552
spec 3562 0 3563
spec 49 1 552
= 3520 61
refl 3556
law 3567
subst 3566 48 0 3565 3568
subst 3561 48 0 3565 3569
mp 3560 3564 3570
mp 3525 3559 3571
+ 3515 1
= 3573 3515
imp 3574 86
all 3575
imp 3576 86
+ 104 3526
* 51 3578
* 3579 3578
= 2 3580
imp 3581 86
all 3582
imp 3583 86
+ 3580 1
= 3585 5
imp 3586 86
all 3587
imp 3588 86
imp 3589 94
imp 3584 3590
imp 100 94
imp 1291 3592
all 3593
spec 117 0 552
spec 3594 3541 3595
spec 3591 3541 3596
spec 94 3541 552
mp 3519 3597 3598
= 3541 3541
= 3515 1
imp 3601 3589
spec 102 3541 552
spec 3602 3541 3603
refl 3541
law 3605
mp 3600 3604 3606
mp 3577 3599 3607
mp 3519 3572 3608
subst 3511 0 17 1497 3609
mp 203 552 3610
intro 3611
mp 321 3502 3612
intro 3613
dne 3614
gen 3615
gen 3616
gen 3617
mp 206 2795 3618
intro 3619
+ 1367 1
= 3621 17
imp 3622 86
all 3623
imp 3624 86
spec 181 1 552
mp 175 3626 552
spec 437 1 552
+ 434 5
= 3629 1
= 1 125
refl 127
law 3632
subst 3631 127 17 552 3633
subst 588 17 127 3634 686
= 3629 120
subst 938 5 176 552 940
+ 1 104
+ 51 3638
+ 104 176
+ 119 6
= 1 3641
= 3641 1
+ 104 242
+ 51 5
+ 119 3645
= 3646 1
+ 51 105
+ 51 1393
= 3649 242
= 120 1149
spec 15 104 552
spec 3651 1 3652
refl 3648
law 3654
subst 3650 105 3638 3653 3655
spec 989 1 996
subst 3647 3648 3639 3656 3657
= 3641 120
= 6 1
+ 1 51
spec 15 1 552
spec 14 51 3662
+ 5 51
= 1 3664
= 3664 1
+ 1 0
s 3667
+ 5 0
s 3669
= 3670 176
add0 1
law 3672
refl 3668
law 3674
subst 3671 3667 1 3673 3675
addS 1 0
law 3677
subst 3666 3668 176 3676 3678
refl 3661
law 3680
subst 3665 3661 176 3679 3681
subst 3660 3661 242 3663 3682
refl 3640
law 3684
subst 3659 176 242 3683 3685
subst 3643 3644 3639 3658 3686
subst 3642 3640 3639 3687 3685
+ 51 104
+ 3689 1
+ 985 5
= 3691 1
+ 985 1
= 3693 988
+ 3645 1
+ 51 8
= 3695 3696
all 3697
spec 23 51 552
spec 3698 104 3699
spec 3694 1 3700
subst 3692 3648 3639 3656 3701
= 3629 13
= 434 1
+ 104 51
spec 3651 51 3652
= 1 998
= 998 1
+ 104 0
s 3709
+ 119 0
s 3711
= 3712 176
add0 104
law 3714
refl 3710
law 3716
subst 3713 3709 104 3715 3717
addS 104 0
law 3719
subst 3708 3710 1367 3718 3720
refl 3705
law 3722
subst 3707 3705 1367 3721 3723
subst 3704 3705 3689 3706 3724
refl 3621
law 3726
subst 3703 1367 3689 3725 3727
subst 3630 3690 3639 3702 3728
subst 3630 3639 3640 3688 3729
subst 3636 176 5 3637 3730
subst 3630 127 17 3635 3731
mp 3622 3628 3732
intro 3733
mp 439 552 3734
intro 3735
gen 3736
mp 179 3627 3737
intro 3738
dne 3739
mp 3625 552 3740
intro 3741
= 104 1
= 104 105
= 1 3709
+ 17 0
add0 17
law 3747
refl 3746
law 3749
subst 3745 3746 17 3748 3750
subst 3744 0 1 1516 3751
subst 3743 25 5 552 3752
mp 37 552 3753
intro 3754
dne 3755
mp 3625 552 3756
intro 3757
mp 175 3742 3758
intro 3759
dne 3760
mp 3625 552 3761
intro 3762
gen 3763
mp 99 552 3764
intro 3765
dne 3766
intro 3767
intro 3768
gen 3769
gen 3770
mp 194 3620 3771
intro 3772
imp 169 86
= 8 151
imp 3775 86
all 3776
imp 3777 86
imp 3774 3778
all 3779
imp 189 3780
all 3781
imp 94 86
= 8 0
imp 3784 86
all 3785
imp 3786 86
imp 3783 3787
all 3788
ind 189
mp 94 552 1131
intro 3791
dne 3792
intro 3793
gen 3794
mp 3789 3790 3795
= 25 1367
imp 3797 86
all 3798
imp 3799 86
= 8 434
imp 3801 86
all 3802
imp 3803 86
= 8 104
imp 3805 86
all 3806
imp 3807 86
spec 158 1 552
spec 157 17 3809
imp 113 86
= 120 5
imp 3812 86
all 3813
imp 3814 86
imp 3815 86
= 8 119
imp 3817 86
all 3818
imp 3819 86
imp 3816 3820
spec 3821 1 552
= 435 5
imp 3823 86
all 3824
imp 3825 86
= 435 6
imp 3827 86
all 3828
imp 3829 86
imp 3815 3830
spec 158 17 552
spec 3831 1 3832
mp 113 3833 552
subst 3826 176 5 3637 3834
mp 3625 552 3835
intro 3836
mp 3811 3822 3837
mp 3808 3810 3838
subst 3804 176 5 3637 3839
mp 3800 552 3840
intro 3841
gen 3842
mp 179 3627 3843
intro 3844
dne 3845
mp 3778 552 3846
intro 3847
= 8 1367
imp 3849 86
all 3850
imp 3851 86
spec 94 6 552
subst 3852 0 1 1516 3853
mp 3778 552 3854
intro 3855
mp 175 3848 3856
intro 3857
dne 3858
intro 3859
gen 3860
intro 3861
gen 3862
mp 3782 3796 3863
mp 190 3773 3864
intro 3865
= 176 0
imp 3867 86
= 6 176
imp 3869 86
all 3870
imp 3871 86
imp 3868 3872
imp 181 3873
all 3874
= 0 176
imp 3876 86
all 3877
imp 3878 86
imp 208 3879
ind 181
mp 3880 3881 2650
= 176 176
spec 3870 1 552
refl 176
law 3885
mp 3883 3884 3886
intro 3887
intro 3888
intro 3889
gen 3890
mp 3875 3882 3891
mp 182 3866 3892
intro 3893
= 152 17
imp 3895 86
all 3896
imp 3897 86
spec 164 5 552
= 3621 5
imp 3900 86
all 3901
imp 3902 86
imp 100 3903
imp 3625 3904
= 435 17
imp 3906 86
all 3907
imp 3908 86
imp 100 3826
imp 3909 3910
all 3911
spec 117 6 552
spec 3912 1 3913
spec 3905 5 3914
mp 169 3915 552
spec 101 5 2920
subst 938 5 1 552 940
mp 707 3917 3918
mp 187 3916 3919
mp 3898 3899 3920
intro 3921
intro 3922
gen 3923
gen 3924
mp 173 3894 3925
intro 3926
nz 1
law 3928
+ 5 176
= 3930 3669
+ 1 6
= 3932 3667
= 6 0
imp 3933 3934
+ 1 151
= 3936 13
= 151 5
imp 3937 3938
all 3939
spec 46 176 552
spec 3940 0 3941
spec 3935 5 3942
+ 17 6
= 3944 1
+ 151 5
= 3946 1
= 1 3746
add0 5
law 3949
refl 3669
law 3951
subst 3948 3669 5 3950 3952
subst 3947 5 3669 3953 552
+ 51 13
= 1 3946
+ 51 17
+ 3957 5
= 3958 1
+ 51 18
= 3960 242
spec 3434 1 3435
refl 3696
law 3963
subst 3961 8 13 3962 3964
+ 3957 1
+ 51 25
= 3966 3967
spec 3698 5 3699
spec 3968 1 3969
subst 3959 3696 3955 3965 3970
= 3946 13
= 151 1
spec 3434 51 3435
+ 17 51
= 1 3975
= 3975 1
s 3746
= 3978 176
refl 3670
law 3980
subst 3979 3669 5 3950 3981
addS 5 0
law 3983
subst 3977 3670 6 3982 3984
refl 3664
law 3986
subst 3976 3664 6 3985 3987
subst 3973 3664 3645 3974 3988
refl 7
law 3990
subst 3972 6 3645 3989 3991
subst 3947 3695 3955 3971 3992
subst 3956 7 3955 3993 3991
+ 5 242
+ 17 3645
= 3996 1
+ 17 242
= 3998 3967
+ 104 8
+ 5 105
= 4000 4001
all 4002
spec 34 5 552
spec 4003 51 4004
spec 3999 1 4005
subst 3997 3696 3955 3965 4006
= 3944 25
refl 3930
law 4009
subst 4008 176 242 3683 4010
subst 3945 3995 3955 4007 4011
subst 3945 3955 7 3994 4012
subst 3945 7 3669 3954 4013
mp 3931 3943 4014
mp 3867 3929 4015
mp 86 552 4016
intro 4017
gen 4018
mp 162 552 4019
intro 4020
dne 4021
intro 4022
gen 4023
mp 165 3927 4024
intro 4025
= 3621 151
imp 4027 86
all 4028
imp 4029 86
spec 4028 1 552
= 1368 176
= 1 127
refl 25
law 4034
subst 4033 25 5 552 4035
subst 938 5 25 4036 940
= 1368 1
+ 51 42
s 25
= 1 1369
= 1369 1
+ 42 51
+ 5 104
+ 4044 51
= 4045 1
+ 1 3957
= 3995 3696
spec 34 1 552
spec 33 51 4049
spec 4048 17 4050
+ 1 3975
+ 5 3705
= 4053 8
= 105 3638
spec 15 17 552
spec 4055 51 4056
refl 4052
law 4058
subst 4054 3975 3957 4057 4059
+ 4044 1
= 4061 4001
spec 23 1 552
spec 22 17 4063
spec 4062 51 4064
subst 4046 4052 4047 4060 4065
subst 4046 4047 4039 4051 4066
s 42
= 1 4045
+ 42 0
s 4070
+ 4044 0
s 4072
= 4073 176
add0 42
law 4075
refl 4071
law 4077
subst 4074 4070 42 4076 4078
addS 42 0
law 4080
subst 4046 4071 4068 4079 4081
refl 4043
law 4083
subst 4069 4043 4068 4082 4084
= 1369 176
spec 4055 1 4056
refl 4040
law 4088
subst 4086 25 42 4087 4089
subst 4042 4068 4043 4085 4090
subst 4042 4043 4039 4067 4091
subst 4041 4040 4039 4092 4089
+ 3689 5
= 4094 1
+ 51 127
= 4096 242
refl 3967
law 4098
subst 4097 25 42 4087 4099
= 3690 3648
spec 3698 17 3699
spec 4101 1 4102
subst 4095 3967 4039 4100 4103
= 1368 13
= 1367 1
= 1 3705
= 3705 1
= 3710 176
refl 3978
law 4110
subst 4109 3746 17 3748 4111
addS 17 0
law 4113
subst 4108 3978 151 4112 4114
refl 3975
law 4116
subst 4107 3975 151 4115 4117
subst 4106 3975 3957 4057 4118
refl 152
law 4120
subst 4105 151 3957 4119 4121
subst 4038 3966 4039 4104 4122
subst 4038 4039 4040 4093 4123
subst 4032 25 5 4037 4124
mp 153 4031 4125
intro 4126
mp 4030 552 4127
intro 4128
gen 4129
mp 99 552 4130
intro 4131
dne 4132
intro 4133
gen 4134
gen 4135
mp 159 4026 4136
intro 4137
= 2861 138
imp 4139 86
all 4140
imp 4141 86
= 2876 324
imp 4143 86
all 4144
imp 4145 86
+ 3241 596
+ 324 4147
= 4148 138
spec 4144 4147 552
+ 3402 61
+ 1883 4151
= 4152 3133
= 1 323
+ 327 17
= 1 4155
refl 1013
law 4157
subst 4156 1013 119 552 4158
refl 119
law 4160
subst 4154 119 1013 4159 4161
* 4155 5
+ 3402 4163
+ 1883 4164
* 4155 1
= 4165 4166
= 1 1393
refl 105
law 4169
subst 4168 105 17 552 4170
subst 588 17 105 4171 686
= 4165 1
* 1 323
* 104 323
+ 3241 4175
+ 4174 4176
+ 61 4177
* 1013 105
* 4155 1393
= 1 4180
= 4180 1
+ 5 323
* 4183 3638
+ 17 327
+ 5 119
* 4185 4186
= 4187 1
+ 61 3241
+ 4174 4175
+ 4189 4190
+ 3231 3402
* 5 327
* 119 327
+ 4193 4194
+ 4192 4195
= 4196 1
+ 3241 4190
+ 61 4198
+ 3402 4195
+ 3231 4200
+ 3231 1
= 4201 4202
+ 4193 1
+ 3402 4204
+ 3402 1
+ 4193 4206
= 4205 4207
+ 4175 8
+ 4175 1
+ 5 4210
= 4209 4211
all 4212
spec 34 3241 552
spec 4213 4174 4214
spec 4208 4175 4215
refl 4199
law 4217
subst 4203 4198 4177 4216 4218
+ 4192 1
+ 3231 4206
= 4220 4221
+ 3250 5
+ 4223 1
+ 3250 8
= 4224 4225
all 4226
spec 23 61 552
spec 4227 3241 4228
spec 4222 4190 4229
subst 4197 4199 4178 4219 4230
* 5 3638
* 323 3638
+ 4232 4233
* 17 4186
* 327 4186
+ 4235 4236
= 4237 1
+ 4189 4233
+ 4192 4236
= 4240 4220
= 4236 1
+ 1759 324
+ 335 1883
= 4244 1
+ 4174 324
+ 4193 1883
= 4247 4204
* 327 1
* 1 327
= 4249 4250
spec 63 323 552
spec 4251 104 4252
refl 4246
law 4254
subst 4248 324 4175 4253 4255
+ 1 1883
= 4244 4257
spec 4251 1 4252
refl 4243
law 4260
subst 4258 1759 4174 4259 4261
subst 4245 4246 4190 4256 4262
* 327 8
+ 335 4249
= 4264 4265
* 474 8
* 474 1
+ 1498 4268
= 4267 4269
all 4270
spec 71 323 552
spec 4271 1 4272
spec 4266 104 4273
subst 4242 4243 4190 4263 4274
refl 4239
law 4276
subst 4241 4233 4190 4275 4277
+ 1 4236
= 4237 4279
= 4235 1
+ 56 3241
+ 66 3402
+ 1 3402
= 4283 4284
refl 4282
law 4286
subst 4285 56 61 3298 4287
spec 3323 1 3324
spec 69 104 4289
subst 4281 4282 4189 4288 4290
refl 4234
law 4292
subst 4280 4232 4189 4291 4293
subst 4238 4239 4191 4278 4294
* 4185 1
+ 67 4249
= 4296 4297
* 127 1
+ 2150 56
= 4299 4300
all 4301
spec 77 5 552
spec 4302 323 4303
spec 4298 3638 4304
subst 4188 4234 4191 4295 4305
subst 4188 4191 4178 4231 4306
* 4183 105
* 4185 1393
= 4309 4296
refl 4308
law 4311
subst 4310 105 3638 3653 4312
* 1 1393
= 4180 4314
spec 1217 5 1218
refl 4179
law 4317
subst 4315 1013 4183 4316 4318
subst 4182 4308 4184 4313 4319
subst 4182 4184 4178 4307 4320
subst 4181 4179 4178 4321 4318
+ 4174 3241
+ 61 4323
+ 4175 4324
+ 4193 3402
+ 3231 4326
+ 4194 4327
= 4328 1
+ 4175 4323
+ 61 4330
+ 4194 4326
+ 3231 4332
= 4333 4202
= 4332 1
+ 4175 3241
+ 4174 4336
+ 4194 3402
+ 4193 4338
= 4339 4204
+ 4194 1
+ 1 4194
= 4341 4342
spec 15 4175 552
spec 4343 3241 4344
refl 4337
law 4346
subst 4340 4336 4176 4345 4347
+ 4194 4204
+ 4193 4341
= 4349 4350
* 323 474
+ 4352 8
+ 4352 1
+ 5 4354
= 4353 4355
all 4356
spec 34 4175 552
spec 4357 4174 4358
spec 4351 3241 4359
subst 4335 4337 4177 4348 4360
refl 4331
law 4362
subst 4334 4330 4177 4361 4363
+ 4194 4202
+ 3231 4341
= 4365 4366
spec 4357 61 4358
spec 4367 4323 4368
subst 4329 4331 4178 4364 4369
* 1013 1
+ 3241 4371
+ 4175 4372
+ 4194 4164
= 4374 4341
= 4164 1
+ 61 4174
+ 3241 4377
+ 3231 4193
+ 3402 4379
= 4380 1
+ 3241 4174
+ 61 4382
+ 3402 4193
+ 3231 4384
= 4385 4202
= 4206 4284
spec 15 3241 552
spec 4387 4174 4388
refl 4383
law 4390
subst 4386 4382 4323 4389 4391
+ 3402 4202
= 4393 4221
spec 4213 61 4214
spec 4394 4174 4395
subst 4381 4383 4324 4392 4396
= 4164 4206
= 4163 1
* 4183 1
* 4185 5
= 4401 1
+ 56 1759
+ 66 335
= 4404 1
+ 61 1759
+ 3231 335
= 4407 4202
refl 4406
law 4409
subst 4408 1759 4174 4259 4410
+ 1 335
= 4404 4412
refl 4403
law 4414
subst 4413 56 61 3298 4415
subst 4405 4406 4377 4411 4416
spec 4298 1 4304
subst 4402 4403 4377 4417 4418
= 4163 61
refl 4371
law 4421
subst 4420 1013 4183 4316 4422
subst 4399 4400 4377 4419 4423
refl 4372
law 4425
subst 4398 4371 4377 4424 4426
subst 4376 4378 4324 4397 4427
refl 4373
law 4429
subst 4375 4372 4324 4428 4430
+ 1 4164
= 4165 4432
+ 324 4372
refl 4434
law 4435
subst 4433 324 4175 4253 4436
subst 4173 4373 4325 4431 4437
subst 4173 4325 4178 4370 4438
subst 4173 4178 4179 4322 4439
subst 4167 105 17 4172 4440
subst 4153 1013 119 4162 4441
mp 4149 4150 4442
intro 4443
mp 4146 552 4444
intro 4445
gen 4446
mp 108 552 4447
intro 4448
dne 4449
mp 4142 552 4450
intro 4451
gen 4452
mp 123 552 4453
intro 4454
dne 4455
intro 4456
intro 4457
gen 4458
gen 4459
gen 4460
gen 4461
mp 150 4138 4462
intro 4463
+ 1333 1
= 4465 125
imp 4466 86
all 4467
imp 4468 86
+ 1353 1
= 4470 1333
imp 4471 86
all 4472
imp 4473 86
+ 1333 8
= 4475 125
spec 4472 8 552
+ 1353 18
= 4478 3638
+ 4155 1
= 4478 4480
= 4478 1
+ 104 323
+ 5 4483
+ 1 4484
+ 1013 105
+ 4155 1393
= 1 4487
= 4487 1
+ 4183 3638
+ 4185 4186
= 4491 1
+ 1 4483
+ 5 4493
spec 4003 1 4004
spec 32 4483 4495
+ 323 3638
+ 5 4497
+ 327 4186
+ 17 4499
= 4500 25
= 4499 1
+ 1 1333
+ 5 1353
= 4504 8
spec 1217 104 1218
refl 4503
law 4507
subst 4505 1333 4483 4506 4508
+ 327 8
+ 5 1215
= 4510 4511
+ 474 8
+ 474 1
+ 5 4514
= 4513 4515
all 4516
spec 34 323 552
spec 4517 1 4518
spec 4512 104 4519
subst 4502 4503 4493 4509 4520
refl 4498
law 4522
subst 4501 4497 4493 4521 4523
+ 4185 1
+ 17 1215
= 4525 4526
+ 127 1
= 4528 4000
all 4529
spec 23 5 552
spec 4530 323 4531
spec 4527 3638 4532
subst 4492 4498 4494 4524 4533
subst 4492 4494 4485 4496 4534
+ 4183 105
+ 4185 1393
= 4537 4525
refl 4536
law 4539
subst 4538 105 3638 3653 4540
+ 1 1393
= 4487 4542
refl 4486
law 4544
subst 4543 1013 4183 4316 4545
subst 4489 4536 4490 4541 4546
subst 4489 4490 4485 4535 4547
subst 4488 4486 4485 4548 4545
+ 4483 13
+ 119 327
+ 5 17
+ 4551 4552
= 4553 1
+ 1 4183
+ 104 4555
+ 5 4185
+ 119 4557
= 4558 1
+ 104 4183
+ 1 4560
+ 119 4185
+ 5 4562
= 4563 8
+ 119 25
+ 17 120
= 4565 4566
spec 994 5 995
spec 4567 323 4568
refl 4561
law 4570
subst 4564 4560 4484 4569 4571
spec 1153 4183 1154
subst 4559 4561 4485 4572 4573
+ 323 13
+ 104 4575
+ 327 4552
+ 119 4577
= 4578 120
= 4577 1
+ 1 1013
+ 5 4155
= 4582 8
refl 4581
law 4584
subst 4583 1013 4183 4316 4585
spec 4512 5 4519
subst 4580 4581 4555 4586 4587
refl 4576
law 4589
subst 4579 4575 4555 4588 4590
+ 4551 1
+ 119 1215
= 4592 4593
spec 1016 323 1017
spec 4594 13 4595
subst 4554 4576 4556 4591 4596
subst 4554 4556 4485 4574 4597
+ 4483 8
+ 4551 18
= 4600 4592
refl 4599
law 4602
subst 4601 8 13 3962 4603
+ 1 18
= 4478 4605
refl 4475
law 4607
subst 4606 1333 4483 4506 4608
subst 4482 4599 4550 4604 4609
subst 4482 4550 4485 4598 4610
subst 4482 4485 4486 4549 4611
subst 4481 105 17 4172 4612
subst 4479 1013 119 4162 4613
mp 4476 4477 4614
intro 4615
mp 4474 552 4616
intro 4617
gen 4618
mp 108 552 4619
intro 4620
dne 4621
mp 4469 552 4622
intro 4623
gen 4624
mp 123 552 4625
intro 4626
dne 4627
intro 4628
intro 4629
gen 4630
gen 4631
gen 4632
gen 4633
mp 137 4464 4634
intro 4635
= 120 17
imp 4637 86
all 4638
imp 4639 86
= 991 104
imp 4641 86
all 4642
imp 4643 86
= 1151 17
spec 4642 8 552
+ 323 18
= 4647 1
= 4647 13
= 1 1205
refl 1393
law 4651
subst 4650 1393 104 552 4652
subst 1896 104 1393 4653 1898
+ 1 4186
+ 1393 1
+ 1205 5
= 1 4657
= 4657 1
+ 4186 1
= 462 1
+ 5 1149
spec 32 119 4495
+ 17 1013
= 4664 25
refl 1152
law 4666
subst 4665 120 1149 1159 4667
+ 461 1
+ 17 991
= 4669 4670
spec 4530 119 4531
spec 4671 1 4672
subst 4661 1152 4662 4668 4673
subst 4661 4662 4655 4663 4674
= 4657 13
spec 1004 5 1005
refl 4656
law 4678
subst 4676 1393 4186 4677 4679
subst 4659 4660 4655 4675 4680
subst 4658 4656 4655 4681 4679
+ 119 13
+ 323 4552
= 4684 1
+ 5 1205
= 4686 8
refl 4542
law 4688
subst 4687 1393 4186 4677 4689
all 4512
spec 34 119 552
spec 4691 1 4692
spec 993 5 4693
subst 4685 4542 4655 4690 4694
= 4647 991
refl 1151
law 4697
subst 4696 8 13 3962 4698
subst 4648 4683 4655 4695 4699
subst 4648 4655 4656 4682 4700
subst 4649 1393 104 4654 4701
subst 4648 105 17 4172 4702
mp 4645 4646 4703
intro 4704
mp 4644 552 4705
intro 4706
gen 4707
mp 108 552 4708
intro 4709
dne 4710
mp 4640 552 4711
intro 4712
gen 4713
mp 108 552 4714
intro 4715
dne 4716
intro 4717
intro 4718
gen 4719
gen 4720
gen 4721
mp 118 4636 4722
intro 4723
= 3669 1
spec 98 0 552
= 3746 1
subst 4727 5 1 552 3950
mp 4725 4726 4728
intro 4729
intro 4730
gen 4731
gen 4732
mp 103 4724 4733
intro 4734
spec 92 1 552
spec 3 1 552
mp 3 4736 4737
intro 4738
gen 4739
mp 95 4735 4740
intro 4741
= 3667 1
spec 87 0 552
mp 4743 4744 3673
intro 4745
gen 4746
mp 90 4742 4747
intro 4748
* 66 176
* 5 176
* 17 4751
= 4750 4752
imp 81 4753
all 4754
* 56 0
* 5 2590
= 4756 4757
ind 81
* 66 0
= 4760 1
* 5 0
= 2583 67
= 1 4762
mul0 1
law 4765
refl 2590
law 4767
subst 4764 2590 0 4766 4768
refl 4762
law 4770
subst 4763 0 2590 4769 4771
= 1 2583
mul0 5
law 4774
subst 4773 4762 0 4775 4771
subst 1125 4762 4757 4772 4776
mul0 56
law 4778
subst 4761 0 4757 4777 4779
mp 4758 4759 4780
* 276 6
= 4782 1
+ 79 66
* 276 5
+ 4785 276
= 4786 1
+ 80 66
* 104 66
+ 4789 276
= 4790 1
+ 56 5
* 17 4792
+ 66 17
* 104 4794
= 4795 2150
* 17 6
= 1 4797
mulS 5 1
law 4799
refl 4751
law 4801
subst 4798 4751 4792 4800 4802
refl 4793
law 4804
subst 4796 4792 4751 4803 4805
= 1 4795
+ 66 1
* 104 4808
+ 4789 2150
= 4809 4810
* 119 8
+ 214 596
= 4812 4813
all 4814
spec 71 17 552
spec 4815 56 4816
spec 4811 5 4817
subst 4807 4793 4788 4818 4805
subst 4791 4793 4752 4806 4819
+ 1 276
= 4786 4821
refl 4784
law 4823
subst 4822 79 80 552 4824
subst 4787 4788 4752 4820 4825
mulS 66 1
law 4827
subst 4783 4784 4752 4826 4828
intro 4829
gen 4830
mp 4755 4781 4831
gen 4832
gen 4833
mp 84 4749 4834
intro 4835
+ 104 17
* 4837 5
= 4838 1
* 1 18
* 5 4837
= 4841 1
+ 3127 61
+ 3241 3231
= 4844 1
+ 67 61
+ 140 3231
= 4847 2845
spec 63 1 552
spec 62 5 4849
refl 4846
law 4851
subst 4848 61 56 4850 4852
+ 1 3231
= 4844 4854
spec 62 17 4849
refl 4843
law 4857
subst 4855 3127 67 4856 4858
subst 4845 4846 74 4853 4859
* 5 105
+ 3241 56
= 4861 4862
spec 71 1 552
spec 70 17 4864
spec 4863 5 4865
subst 4842 4843 74 4860 4866
* 4837 1
* 1 4837
= 4868 4869
spec 63 18 552
spec 4870 1 4871
subst 4839 4840 74 4867 4872
gen 4873
gen 4874
gen 4875
mp 78 4836 4876
intro 4877
* 17 3930
* 17 176
+ 66 4880
= 4879 4881
imp 69 4882
all 4883
* 5 3667
+ 56 4762
= 4885 4886
ind 69
* 17 3669
= 4889 1
= 66 1
+ 56 0
+ 66 0
= 4893 4808
refl 4892
law 4895
subst 4894 0 4762 4776 4896
= 1 4893
add0 56
law 4899
subst 4898 4892 56 4900 4896
subst 4891 4892 4886 4897 4901
= 4889 67
refl 4885
law 4904
subst 4903 3667 1 3673 4905
subst 4890 56 4886 4902 4906
mp 4887 4888 4907
* 104 3944
= 4909 1
* 17 9
s 18
* 104 4912
= 4913 1
+ 65 17
* 104 18
+ 4916 104
= 4917 1
+ 68 17
+ 276 140
+ 4920 104
= 4921 1
+ 67 17
+ 66 4923
+ 140 104
+ 276 4925
+ 276 1
= 4926 4927
* 104 6
= 1 4929
mulS 17 1
law 4931
refl 4880
law 4933
subst 4930 4880 4923 4932 4934
refl 4924
law 4936
subst 4928 4923 4880 4935 4937
+ 4920 1
+ 276 2845
= 4939 4940
+ 1757 5
+ 4942 1
+ 1757 8
= 4943 4944
all 4945
spec 23 66 552
spec 4946 67 4947
spec 4941 17 4948
subst 4922 4924 4881 4938 4949
= 4917 3638
refl 4915
law 4952
subst 4951 65 68 552 4953
subst 4918 4919 4881 4950 4954
mulS 17 8
law 4956
subst 4914 4915 4881 4955 4957
= 4909 2150
addS 5 1
law 4960
refl 4879
law 4962
subst 4959 3930 9 4961 4963
subst 4910 4911 4881 4958 4964
intro 4965
gen 4966
mp 4884 4908 4967
gen 4968
gen 4969
mp 72 4878 4970
intro 4971
* 176 5
= 4751 4973
imp 62 4974
all 4975
= 2590 48
ind 62
= 4762 1
= 1 3512
refl 48
law 4981
subst 4980 48 0 3565 4982
subst 4979 0 48 4983 4766
mp 4977 4978 4984
= 4797 1
= 4794 1
+ 61 5
* 6 17
= 1 4989
spec 59 1 552
spec 58 5 4991
refl 4973
law 4993
subst 4990 4973 4988 4992 4994
= 4794 42
refl 4792
law 4997
subst 4996 56 61 552 4998
subst 4987 4988 4973 4995 4999
subst 4986 4792 4973 5000 4800
intro 5001
gen 5002
mp 4976 4985 5003
gen 5004
mp 64 4972 5005
intro 5006
* 6 176
+ 4751 176
= 5008 5009
imp 58 5010
all 5011
* 176 0
+ 2590 0
= 5013 5014
ind 58
* 6 0
= 5017 1
+ 4762 0
= 1 5019
add0 2590
law 5021
refl 5014
law 5023
subst 5020 5014 2590 5022 5024
subst 1125 2590 5014 5025 4769
mul0 176
law 5027
subst 5018 0 5014 5026 5028
mp 5015 5016 5029
* 151 6
= 5031 1
+ 55 6
* 151 5
+ 5034 151
= 5035 1
+ 57 6
+ 66 5
+ 5038 151
= 5039 1
+ 57 5
s 5041
+ 5038 17
s 5043
= 5044 1
+ 4792 1
s 5046
+ 4794 5
s 5048
= 5049 1
+ 4792 176
+ 4794 6
= 5052 3932
refl 5051
law 5054
subst 5053 4792 4751 4803 5055
= 1 5052
addS 4792 1
law 5058
subst 5057 5051 5047 5059 5055
subst 5050 5051 5009 5056 5060
= 5044 176
+ 5038 1
+ 4808 5
= 5063 5064
+ 276 5
+ 5066 1
+ 4927 5
= 5067 5068
all 5069
spec 29 56 552
spec 5070 1 5071
spec 5065 5 5072
refl 5042
law 5074
subst 5062 5041 5046 5073 5075
subst 5045 5047 5009 5061 5076
addS 57 5
law 5078
subst 5040 5042 5009 5077 5079
= 5035 3936
refl 5033
law 5082
subst 5081 55 57 552 5083
subst 5036 5037 5009 5080 5084
mulS 6 1
law 5086
subst 5032 5033 5009 5085 5087
intro 5088
gen 5089
mp 5012 5030 5090
gen 5091
mp 60 5007 5092
intro 5093
* 51 176
= 5095 176
imp 53 5096
all 5097
= 211 0
ind 53
mul0 51
law 5101
mp 5099 5100 5102
* 51 6
= 5104 1
+ 52 51
+ 561 51
= 5107 1
+ 52 0
s 5109
+ 561 0
s 5111
= 5112 1
s 52
s 561
= 5115 176
refl 5114
law 5117
subst 5116 52 1 552 5118
= 5112 176
add0 52
law 5121
refl 5110
law 5123
subst 5120 5109 52 5122 5124
subst 5113 5114 176 5119 5125
addS 52 0
law 5127
subst 5108 5110 176 5126 5128
mulS 51 1
law 5130
subst 5105 5106 176 5129 5131
intro 5132
gen 5133
mp 5098 5103 5134
mp 54 5094 5135
intro 5136
* 0 176
= 5138 0
imp 49 5139
all 5140
= 2587 0
ind 49
mp 5142 5143 2589
* 0 6
= 5145 1
+ 48 0
+ 3512 0
= 5148 1
add0 48
law 5150
subst 5149 48 0 552 5151
mulS 0 1
law 5153
subst 5146 5147 0 5152 5154
intro 5155
gen 5156
mp 5141 5144 5157
mp 50 5137 5158
intro 5159
= 105 25
= 104 17
imp 5161 5162
= 120 8
= 119 5
imp 5164 5165
all 5166
spec 40 17 552
spec 5167 5 5168
spec 5163 1 5169
= 127 1
= 4044 1
spec 14 5 3662
subst 5172 13 8 5173 552
subst 5171 42 8 5174 4087
mp 36 5170 5175
intro 5176
gen 5177
gen 5178
gen 5179
mp 47 5160 5180
intro 5181
+ 17 176
= 5183 3930
imp 5184 37
imp 38 5185
all 5186
= 3669 3667
imp 5188 96
ind 38
= 17 1
subst 4727 3667 1 3673 552
subst 5191 3669 1 5192 3953
intro 5193
mp 5189 5190 5194
= 4040 9
inj 25 8
law 5197
+ 104 6
= 5199 1
subst 5200 3930 9 4961 552
= 1 5199
addS 17 1
law 5203
refl 5183
law 5205
subst 5202 5183 4040 5204 5206
subst 4042 5183 9 5201 5207
mp 5196 5198 5208
mp 36 552 5209
intro 5210
intro 5211
gen 5212
mp 5187 5195 5213
gen 5214
gen 5215
mp 41 5182 5216
intro 5217
+ 104 18
= 5219 1
+ 4837 5
= 5221 1
+ 4552 1
+ 17 104
+ 5224 1
+ 17 105
= 5225 5226
spec 4530 17 4531
spec 5227 1 5228
= 5221 13
spec 4055 5 4056
refl 19
law 5232
subst 5230 18 4552 5231 5233
subst 5222 5223 31 5229 5234
= 1 5221
+ 4837 1
+ 104 25
= 5237 5238
= 4656 1151
all 5240
spec 23 17 552
spec 5241 5 5242
spec 5239 1 5243
subst 5236 19 20 5244 5233
subst 5220 19 31 5235 5245
gen 5246
gen 5247
gen 5248
mp 35 5218 5249
intro 5250
+ 17 13
+ 127 17
= 1 5253
spec 5241 1 5242
spec 4529 5 5255
refl 26
law 5257
subst 5254 26 5252 5256 5258
= 5219 105
refl 20
law 5261
subst 5260 8 13 3962 5262
subst 5220 5252 26 5259 5263
subst 5222 20 26 5264 5244
gen 5265
gen 5266
gen 5267
mp 30 5251 5268
intro 5269
+ 18 176
+ 17 3930
= 5271 5272
imp 21 5273
all 5274
+ 8 0
+ 5 3667
= 5276 5277
ind 21
+ 18 0
= 5280 1
= 18 25
= 1 3669
refl 3667
law 5284
subst 5283 3667 1 3673 5285
refl 8
law 5287
subst 5282 1 3667 5286 5288
add0 8
law 5290
subst 5281 8 5277 5289 5291
mp 5278 5279 5292
+ 4837 6
= 5294 1
s 19
s 5221
= 5297 1
s 20
s 5219
= 5300 1
+ 17 9
+ 104 4912
= 5303 105
= 1 3944
subst 5305 3930 9 4961 4010
refl 5302
law 5307
subst 5304 9 3930 5306 5308
= 1 5303
addS 17 8
law 5311
subst 5310 5302 5299 5312 5308
subst 5301 5302 5272 5309 5313
= 5297 176
refl 5296
law 5316
subst 5315 19 20 552 5317
subst 5298 5299 5272 5314 5318
addS 18 1
law 5320
subst 5295 5296 5272 5319 5321
intro 5322
gen 5323
mp 5275 5293 5324
gen 5325
gen 5326
mp 24 5270 5327
intro 5328
+ 176 5
= 3930 5330
imp 14 5331
all 5332
= 3667 2
ind 14
+ 0 5
= 1 5336
refl 2
law 5338
subst 5337 2 1 4737 5339
subst 4725 1 2 5340 3673
mp 5334 5335 5341
= 4912 1
s 13
+ 6 17
= 1 5345
spec 11 1 552
spec 10 5 5347
refl 5330
law 5349
subst 5346 5330 5344 5348 5350
= 4912 176
refl 9
law 5353
subst 5352 8 13 552 5354
subst 5343 5344 5330 5351 5355
subst 3945 9 5330 5356 4961
intro 5357
gen 5358
mp 5333 5342 5359
gen 5360
mp 16 5329 5361
intro 5362
+ 6 176
s 3930
= 5364 5365
imp 10 5366
all 5367
+ 176 0
= 5369 3668
ind 10
+ 6 0
= 5372 1
subst 3869 1 3667 5286 3886
add0 176
law 5375
subst 5373 176 3668 5374 5376
mp 5370 5371 5377
+ 151 6
= 5379 1
s 7
s 3946
= 5382 1
s 9
s 4912
= 5385 176
refl 5384
law 5387
subst 5386 9 3930 5306 5388
= 5382 176
refl 5381
law 5391
subst 5390 7 9 552 5392
subst 5383 5384 5365 5389 5393
addS 6 1
law 5395
subst 5380 5381 5365 5394 5396
intro 5397
gen 5398
mp 5368 5378 5399
gen 5400
mp 12 5363 5401
intro 5402
+ 0 176
= 5404 176
imp 3 5405
all 5406
+ 0 0
= 5408 0
ind 3
add0 0
law 5411
mp 5409 5410 5412
+ 0 6
= 5414 1
s 2
s 5336
= 5417 176
refl 5416
law 5419
subst 5418 2 1 552 5420
addS 0 1
law 5422
subst 5415 5416 176 5421 5423
intro 5424
gen 5425
mp 5407 5413 5426
mp 4 5403 5427"
run_cmd OrderClassReplayMeta.Checked.install ``target ``certificate `OrderClassReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ OrderClassReplayKernel.Derives .pa [] target :=
  (OrderClassReplayKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : OrderClassReplayKernel.Env) : OrderClassReplayKernel.Holds ρ target :=
  OrderClassReplayKernel.accept_sound verified ρ
theorem paConsistent : ¬ OrderClassReplayKernel.Derives .pa [] .bot := OrderClassReplayKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((0 = 0) → False) → (n2 = 0)) → ((((((0 = 0) → False) → ((∀ n4 : Nat, ((((((Nat.succ 0) * 0) * 0) + n4) = ((n0 * n3) * n3)) → False)) → False)) → ((((n2 = 0) → False) → ((∀ n4 : Nat, (((((n0 * n2) * n2) + n4) = (((Nat.succ 0) * (n1 + (n0 * n2))) * (n1 + (n0 * n2)))) → False)) → False)) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((((n3 = 0) → False) → (n5 = 0)) → ((((((n3 = 0) → False) → ((∀ n6 : Nat, (((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4)) → False)) → False)) → ((((n5 = 0) → False) → ((∀ n6 : Nat, (((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)) → False)) → False)) → False)) → False) → False)) → False) → False) → (((((n2 = 0) → False) → (n4 = 0)) → ((((((n2 = 0) → False) → ((∀ n6 : Nat, (((((n1 * n2) * n2) + n6) = ((n0 * n5) * n5)) → False)) → False)) → ((((n4 = 0) → False) → ((∀ n6 : Nat, (((((n0 * n4) * n4) + n6) = ((n1 * n3) * n3)) → False)) → False)) → False)) → False) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((n1 + n6) + n13) = (n2 + n5)) → False)) → False) → (((∀ n13 : Nat, ((((n3 + n8) + n13) = (n4 + n7)) → False)) → False) → (((n9 * n10) = 0) → (((n11 * n12) = 0) → ((((n5 + n2) + n10) = ((n6 + n1) + n9)) → ((((n7 + n4) + n12) = ((n8 + n3) + n11)) → (((((n10 = 0) → False) → (n12 = 0)) → ((((((n10 = 0) → False) → ((∀ n13 : Nat, ((((((Nat.succ 0) * n10) * n10) + n13) = ((n0 * n11) * n11)) → False)) → False)) → ((((n12 = 0) → False) → ((∀ n13 : Nat, (((((n0 * n12) * n12) + n13) = (((Nat.succ 0) * n9) * n9)) → False)) → False)) → False)) → False) → False)) → False)))))))))))))))))))) → False)) → False) → False)) → False) :=
  OrderClassReplayKernel.export_negative verified OrderClassReplayKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((0 = 0) → False) → (n2 = 0)) ∧ ((((0 = 0) → False) → (∃ n4 : Nat, (((((Nat.succ 0) * 0) * 0) + n4) = ((n0 * n3) * n3)))) ∧ (((n2 = 0) → False) → (∃ n4 : Nat, ((((n0 * n2) * n2) + n4) = (((Nat.succ 0) * (n1 + (n0 * n2))) * (n1 + (n0 * n2)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n3 = 0) → False) → (n5 = 0)) ∧ ((((n3 = 0) → False) → (∃ n6 : Nat, ((((n1 * n3) * n3) + n6) = ((n0 * n4) * n4)))) ∧ (((n5 = 0) → False) → (∃ n6 : Nat, ((((n0 * n5) * n5) + n6) = ((n1 * n2) * n2)))))) → False) → ((((n2 = 0) → False) → (n4 = 0)) ∧ ((((n2 = 0) → False) → (∃ n6 : Nat, ((((n1 * n2) * n2) + n6) = ((n0 * n5) * n5)))) ∧ (((n4 = 0) → False) → (∃ n6 : Nat, ((((n0 * n4) * n4) + n6) = ((n1 * n3) * n3))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((n1 + n6) + n13) = (n2 + n5))) → ((∃ n13 : Nat, (((n3 + n8) + n13) = (n4 + n7))) → (((n9 * n10) = 0) → (((n11 * n12) = 0) → ((((n5 + n2) + n10) = ((n6 + n1) + n9)) → ((((n7 + n4) + n12) = ((n8 + n3) + n11)) → ((((n10 = 0) → False) → (n12 = 0)) ∧ ((((n10 = 0) → False) → (∃ n13 : Nat, (((((Nat.succ 0) * n10) * n10) + n13) = ((n0 * n11) * n11)))) ∧ (((n12 = 0) → False) → (∃ n13 : Nat, ((((n0 * n12) * n12) + n13) = (((Nat.succ 0) * n9) * n9))))))))))))))))))))))))))) :=
  OrderClassReplayKernel.export_correct verified OrderClassReplayKernel.emptyEnv em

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
end OrderClassReplay
