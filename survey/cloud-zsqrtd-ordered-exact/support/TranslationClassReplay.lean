-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact TranslationClassReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace TranslationClassReplayKernel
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

end TranslationClassReplayKernel



namespace TranslationClassReplayKernel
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

end TranslationClassReplayKernel



namespace TranslationClassReplayKernel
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

end TranslationClassReplayKernel



namespace TranslationClassReplayKernel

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

end TranslationClassReplayKernel



namespace TranslationClassReplayKernel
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

end TranslationClassReplayKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace TranslationClassReplayKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``TranslationClassReplayKernel.Term.var
  | "z" => some ``TranslationClassReplayKernel.Term.zero
  | "s" => some ``TranslationClassReplayKernel.Term.succ
  | "+" => some ``TranslationClassReplayKernel.Term.add
  | "*" => some ``TranslationClassReplayKernel.Term.mul
  | "bot" => some ``TranslationClassReplayKernel.Form.bot
  | "=" => some ``TranslationClassReplayKernel.Form.eq
  | "in" => some ``TranslationClassReplayKernel.Form.mem
  | "imp" => some ``TranslationClassReplayKernel.Form.imp
  | "all" => some ``TranslationClassReplayKernel.Form.allN
  | "allS" => some ``TranslationClassReplayKernel.Form.allS
  | "refl" => some ``TranslationClassReplayKernel.Law.refl
  | "inj" => some ``TranslationClassReplayKernel.Law.injective
  | "nz" => some ``TranslationClassReplayKernel.Law.nonzero
  | "add0" => some ``TranslationClassReplayKernel.Law.addZero
  | "addS" => some ``TranslationClassReplayKernel.Law.addSucc
  | "mul0" => some ``TranslationClassReplayKernel.Law.mulZero
  | "mulS" => some ``TranslationClassReplayKernel.Law.mulSucc
  | "?" => some ``TranslationClassReplayKernel.Proof.hole
  | "hyp" => some ``TranslationClassReplayKernel.Proof.hyp
  | "law" => some ``TranslationClassReplayKernel.Proof.law
  | "intro" => some ``TranslationClassReplayKernel.Proof.intro
  | "mp" => some ``TranslationClassReplayKernel.Proof.app
  | "dne" => some ``TranslationClassReplayKernel.Proof.dne
  | "gen" => some ``TranslationClassReplayKernel.Proof.genN
  | "genS" => some ``TranslationClassReplayKernel.Proof.genS
  | "spec" => some ``TranslationClassReplayKernel.Proof.specN
  | "specS" => some ``TranslationClassReplayKernel.Proof.specS
  | "subst" => some ``TranslationClassReplayKernel.Proof.subst
  | "ind" => some ``TranslationClassReplayKernel.Proof.ind
  | "comp" => some ``TranslationClassReplayKernel.Proof.comp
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

end TranslationClassReplayKernel.Export



namespace TranslationClassReplayMeta.Direct
open TranslationClassReplayKernel Lean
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
  | term (t : TranslationClassReplayKernel.Term)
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

def termM : TranslationClassReplayKernel.Term → M Expr
  | .var n => do aM ``TranslationClassReplayKernel.Term.var #[← natM n]
  | .zero => cM ``TranslationClassReplayKernel.Term.zero
  | .succ x => do aM ``TranslationClassReplayKernel.Term.succ #[← termM x]
  | .add x y => do aM ``TranslationClassReplayKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``TranslationClassReplayKernel.Term.mul #[← termM x,← termM y]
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

end TranslationClassReplayMeta.Direct

open TranslationClassReplayKernel Lean
namespace TranslationClassReplayMeta.Checked
open TranslationClassReplayMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (TranslationClassReplayKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : TranslationClassReplayKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : TranslationClassReplayKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end TranslationClassReplayMeta.Checked

namespace TranslationClassReplayMeta.Checked
open TranslationClassReplayKernel Lean Direct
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
end TranslationClassReplayMeta.Checked



namespace TranslationClassReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : TranslationClassReplayKernel.Form :=
  peanis_table% "v n7
v n6
* 0 1
z
= 2 3
v n3
v n2
* 5 6
= 7 3
v n17
v n18
+ 9 10
+ 11 1
v n16
v n19
+ 13 14
+ 15 0
= 12 16
v n15
+ 9 18
v n14
+ 10 20
+ 19 21
+ 22 6
+ 13 20
+ 14 18
+ 24 25
+ 26 5
= 23 27
v n5
v n4
* 29 30
= 31 3
v n1
v n0
* 33 34
= 35 3
v n11
v n12
+ 37 38
+ 39 30
v n10
v n13
+ 41 42
+ 43 29
= 40 44
v n9
+ 37 46
v n8
+ 38 48
+ 47 49
+ 50 34
+ 41 48
+ 42 46
+ 52 53
+ 54 33
= 51 55
= 1 3
bot
imp 57 58
= 30 3
imp 59 60
s 3
* 62 0
* 63 0
+ 64 34
v n21
* 66 1
* 67 1
= 65 68
imp 69 58
all 70
imp 71 58
imp 59 72
imp 60 58
* 66 29
* 75 29
+ 76 34
* 62 48
* 78 48
= 77 79
imp 80 58
all 81
imp 82 58
imp 74 83
imp 84 58
imp 73 85
imp 86 58
imp 87 58
imp 61 88
imp 89 58
= 6 3
imp 91 58
= 34 3
imp 92 93
* 62 5
* 95 5
+ 96 34
* 66 6
* 98 6
= 97 99
imp 100 58
all 101
imp 102 58
imp 92 103
imp 93 58
* 66 33
* 106 33
+ 107 34
* 62 30
* 109 30
= 108 110
imp 111 58
all 112
imp 113 58
imp 105 114
imp 115 58
imp 104 116
imp 117 58
imp 118 58
imp 94 119
imp 120 58
imp 90 121
imp 121 90
imp 123 58
imp 122 124
imp 125 58
imp 56 126
imp 45 127
imp 36 128
imp 32 129
imp 28 130
imp 17 131
imp 8 132
imp 4 133
all 134
all 135
all 136
all 137
all 138
all 139
all 140
all 141
all 142
all 143
all 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
all 152
all 153
all 154
+ 0 3
+ 156 6
+ 1 3
+ 158 5
= 157 159
+ 29 3
+ 161 34
+ 30 3
+ 163 33
= 162 164
* 46 1
* 166 1
= 65 167
imp 168 58
all 169
imp 170 58
imp 59 171
* 46 29
* 173 29
+ 174 34
= 175 79
imp 176 58
all 177
imp 178 58
imp 74 179
imp 180 58
imp 172 181
imp 182 58
imp 183 58
imp 61 184
imp 185 58
* 46 6
* 187 6
= 97 188
imp 189 58
all 190
imp 191 58
imp 92 192
* 46 33
* 194 33
+ 195 34
= 196 110
imp 197 58
all 198
imp 199 58
imp 105 200
imp 201 58
imp 193 202
imp 203 58
imp 204 58
imp 94 205
imp 206 58
imp 186 207
imp 207 186
imp 209 58
imp 208 210
imp 211 58
imp 165 212
imp 160 213
imp 36 214
imp 8 215
imp 32 216
imp 4 217
all 218
all 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
imp 227 58
imp 155 228
imp 229 58"
noncomputable def certificate : TranslationClassReplayKernel.Proof :=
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
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
v n4
+ 108 1
= 109 93
imp 110 80
all 111
imp 112 80
+ 108 17
+ 114 1
+ 93 5
= 115 116
imp 117 80
all 118
imp 119 80
imp 89 120
imp 113 121
all 122
all 123
all 124
all 125
* 108 17
+ 127 1
* 93 5
= 128 129
imp 130 80
all 131
imp 132 80
imp 89 133
imp 113 134
all 135
all 136
all 137
all 138
= 7 5
imp 140 80
all 141
imp 142 80
imp 143 80
all 144
s 17
+ 146 1
= 147 5
imp 148 80
all 149
imp 150 80
imp 85 80
imp 151 152
all 153
all 154
= 1 0
imp 156 80
s 1
= 5 158
imp 159 80
all 160
imp 161 80
imp 157 162
all 163
imp 152 151
imp 89 165
all 166
all 167
+ 51 1
= 169 17
imp 170 80
all 171
imp 172 80
= 169 5
imp 174 80
all 175
imp 176 80
= 169 66
imp 178 80
all 179
imp 180 80
imp 177 181
imp 173 182
all 183
all 184
* 93 17
= 186 0
= 56 0
= 94 18
= 93 5
= 17 1
imp 191 80
imp 190 192
imp 193 80
imp 189 194
imp 188 195
imp 187 196
all 197
all 198
all 199
all 200
v n5
+ 202 17
+ 108 93
= 203 204
+ 202 1
+ 108 5
= 206 207
imp 189 208
imp 205 209
all 210
all 211
all 212
all 213
all 214
all 215
+ 5 17
+ 1 93
= 217 218
imp 189 219
all 220
all 221
all 222
all 223
+ 93 108
+ 202 5
+ 25 226
+ 225 227
+ 17 202
+ 116 109
+ 229 230
= 228 231
all 232
all 233
all 234
all 235
all 236
all 237
v n7
v n8
+ 239 240
+ 241 17
v n6
v n9
+ 243 244
+ 245 93
= 242 246
+ 239 202
+ 240 108
+ 248 249
+ 250 1
+ 243 108
+ 244 202
+ 252 253
+ 254 5
= 251 255
imp 256 194
imp 247 257
imp 188 258
imp 187 259
all 260
all 261
all 262
all 263
all 264
all 265
all 266
all 267
all 268
all 269
* 239 243
= 271 0
v n17
v n18
+ 273 274
+ 275 243
v n16
v n19
+ 277 278
+ 279 239
= 276 280
v n15
+ 273 282
v n14
+ 274 284
+ 283 285
+ 286 17
+ 277 284
+ 278 282
+ 288 289
+ 290 93
= 287 291
* 202 108
= 293 0
v n11
v n12
+ 295 296
+ 297 108
v n10
v n13
+ 299 300
+ 301 202
= 298 302
+ 295 244
+ 296 240
+ 304 305
+ 306 1
+ 299 240
+ 300 244
+ 308 309
+ 310 5
= 307 311
= 243 0
imp 313 80
= 108 0
imp 314 315
* 51 239
* 317 239
+ 318 1
v n21
* 320 243
* 321 243
= 319 322
imp 323 80
all 324
imp 325 80
imp 314 326
imp 315 80
* 320 202
* 329 202
+ 330 1
* 51 240
* 332 240
= 331 333
imp 334 80
all 335
imp 336 80
imp 328 337
imp 338 80
imp 327 339
imp 340 80
imp 341 80
imp 316 342
imp 343 80
= 17 0
imp 345 80
imp 346 156
* 51 93
* 348 93
+ 349 1
* 320 17
* 351 17
= 350 352
imp 353 80
all 354
imp 355 80
imp 346 356
* 320 5
* 358 5
+ 359 1
* 51 108
* 361 108
= 360 362
imp 363 80
all 364
imp 365 80
imp 157 366
imp 367 80
imp 357 368
imp 369 80
imp 370 80
imp 347 371
imp 372 80
imp 344 373
imp 373 344
imp 375 80
imp 374 376
imp 377 80
imp 312 378
imp 303 379
imp 188 380
imp 294 381
imp 292 382
imp 281 383
imp 187 384
imp 272 385
all 386
all 387
all 388
all 389
all 390
all 391
all 392
all 393
all 394
all 395
all 396
all 397
all 398
all 399
all 400
all 401
all 402
all 403
all 404
all 405
all 406
+ 93 0
+ 408 1
+ 17 0
+ 410 5
= 409 411
imp 412 194
imp 188 413
imp 187 414
all 415
all 416
all 417
all 418
+ 239 0
+ 420 17
+ 243 0
+ 422 93
= 421 423
+ 202 0
+ 425 1
+ 108 0
+ 427 5
= 426 428
* 244 243
* 430 243
= 319 431
imp 432 80
all 433
imp 434 80
imp 314 435
* 244 202
* 437 202
+ 438 1
= 439 333
imp 440 80
all 441
imp 442 80
imp 328 443
imp 444 80
imp 436 445
imp 446 80
imp 447 80
imp 316 448
imp 449 80
* 244 17
* 451 17
= 350 452
imp 453 80
all 454
imp 455 80
imp 346 456
* 244 5
* 458 5
+ 459 1
= 460 362
imp 461 80
all 462
imp 463 80
imp 157 464
imp 465 80
imp 457 466
imp 467 80
imp 468 80
imp 347 469
imp 470 80
imp 450 471
imp 471 450
imp 473 80
imp 472 474
imp 475 80
imp 429 476
imp 424 477
imp 188 478
imp 187 479
imp 294 480
imp 272 481
all 482
all 483
all 484
all 485
all 486
all 487
all 488
all 489
all 490
hyp
mp 407 492 492
mp 491 493 492
intro 494
intro 495
= 239 93
= 243 17
imp 498 80
imp 497 499
imp 500 80
= 202 5
= 108 1
imp 503 80
imp 502 504
imp 505 80
= 93 0
imp 507 80
= 5 0
imp 508 509
+ 362 1
* 299 93
* 512 93
= 511 513
imp 514 80
all 515
imp 516 80
imp 508 517
imp 509 80
* 299 17
* 520 17
+ 521 1
* 51 5
* 523 5
= 522 524
imp 525 80
all 526
imp 527 80
imp 519 528
imp 529 80
imp 518 530
imp 531 80
imp 532 80
imp 510 533
imp 534 80
imp 157 509
+ 524 1
= 537 513
imp 538 80
all 539
imp 540 80
imp 157 541
* 51 244
* 543 244
= 522 544
imp 545 80
all 546
imp 547 80
imp 519 548
imp 549 80
imp 542 550
imp 551 80
imp 552 80
imp 536 553
imp 554 80
= 239 0
imp 556 80
imp 557 509
+ 333 1
* 299 5
* 560 5
= 559 561
imp 562 80
all 563
imp 564 80
imp 557 565
imp 566 550
imp 567 80
imp 568 80
imp 558 569
imp 570 80
imp 557 156
* 299 239
* 573 239
= 559 574
imp 575 80
all 576
imp 577 80
imp 557 578
+ 561 1
= 580 544
imp 581 80
all 582
imp 583 80
imp 157 584
imp 585 80
imp 579 586
imp 587 80
imp 588 80
imp 572 589
imp 590 80
subst 591 108 1 492 492
subst 571 202 5 492 592
subst 555 243 17 492 593
subst 535 239 93 492 594
intro 595
mp 472 492 596
= 202 0
imp 557 598
imp 598 80
* 299 243
* 601 243
+ 602 1
= 603 524
imp 604 80
all 605
imp 606 80
imp 600 607
imp 608 80
imp 579 609
imp 610 80
imp 611 80
imp 599 612
imp 613 80
= 1 240
refl 239
law 616
subst 615 239 93 492 617
imp 157 598
= 537 574
imp 620 80
all 621
imp 622 80
imp 157 623
* 51 202
* 625 202
= 603 626
imp 627 80
all 628
imp 629 80
imp 600 630
imp 631 80
imp 624 632
imp 633 80
imp 634 80
imp 619 635
imp 636 80
= 1 239
refl 243
law 639
subst 638 243 17 492 640
imp 508 598
= 511 561
imp 643 80
all 644
imp 645 80
imp 508 646
imp 647 632
imp 648 80
imp 649 80
imp 642 650
imp 651 80
= 1 243
refl 202
law 654
subst 653 202 5 492 655
imp 508 156
= 580 626
imp 658 80
all 659
imp 660 80
imp 157 661
imp 662 80
imp 518 663
imp 664 80
imp 665 80
imp 657 666
imp 667 80
= 1 202
refl 108
law 670
subst 669 108 1 492 671
subst 668 1 108 672 492
subst 652 5 202 656 673
subst 637 17 243 641 674
subst 614 93 239 618 675
intro 676
mp 473 597 677
intro 678
intro 679
mp 503 492 492
intro 681
intro 682
mp 505 492 683
intro 684
dne 685
mp 503 680 686
intro 687
mp 502 492 492
intro 689
intro 690
mp 505 492 691
intro 692
dne 693
mp 502 688 694
intro 695
* 243 202
= 697 0
= 67 0
+ 422 1
+ 425 17
= 700 701
= 202 1
imp 703 80
imp 498 704
imp 705 80
imp 702 706
imp 699 707
imp 698 708
+ 420 1
+ 422 5
= 710 711
= 239 5
= 243 1
imp 714 80
imp 713 715
imp 716 80
imp 712 717
imp 188 718
imp 272 719
all 720
* 240 17
= 722 0
+ 240 0
+ 724 1
= 725 411
= 240 5
imp 727 192
imp 728 80
imp 726 729
imp 188 730
imp 723 731
all 732
all 733
spec 418 202 492
spec 734 108 735
spec 721 5 736
spec 709 1 737
mp 294 738 492
mp 188 739 492
mp 429 740 492
mp 506 696 741
intro 742
mp 498 492 492
intro 744
intro 745
mp 500 492 746
intro 747
dne 748
mp 498 743 749
intro 750
mp 497 492 492
intro 752
intro 753
mp 500 492 754
intro 755
dne 756
mp 497 751 757
intro 758
* 240 239
= 760 0
* 108 1
= 762 0
+ 420 108
= 725 764
= 240 108
= 239 1
imp 767 80
imp 766 768
imp 769 80
imp 765 770
imp 763 771
imp 761 772
* 244 240
= 774 0
+ 244 0
+ 776 1
+ 724 5
= 777 778
= 244 5
= 240 1
imp 781 80
imp 780 782
imp 783 80
imp 779 784
imp 188 785
imp 775 786
all 787
= 520 0
+ 299 0
+ 790 1
= 791 411
= 299 5
imp 793 192
imp 794 80
imp 792 795
imp 188 796
imp 789 797
all 798
all 799
spec 418 239 492
spec 800 243 801
spec 788 93 802
spec 773 17 803
mp 272 804 492
mp 187 805 492
mp 424 806 492
mp 501 759 807
intro 808
intro 809
intro 810
intro 811
intro 812
intro 813
gen 814
gen 815
gen 816
gen 817
gen 818
gen 819
gen 820
gen 821
gen 822
mp 491 496 823
intro 824
* 108 93
= 826 0
+ 93 17
= 109 828
= 108 17
= 93 1
imp 831 80
imp 830 832
imp 833 80
imp 829 834
imp 699 835
imp 827 836
imp 208 506
imp 188 838
imp 294 839
all 840
* 243 17
= 842 0
+ 243 1
= 844 18
= 243 5
imp 846 192
imp 847 80
imp 845 848
imp 188 849
imp 843 850
all 851
all 852
spec 200 93 492
spec 853 17 854
spec 841 5 855
spec 837 1 856
mp 187 857 492
mp 188 858 492
= 207 1
= 428 1
+ 408 17
= 862 1
= 1 828
= 94 218
spec 15 17 492
spec 865 5 866
refl 18
law 868
subst 864 18 217 867 869
= 862 42
add0 17
law 872
refl 411
law 874
subst 871 410 17 873 875
subst 863 18 217 867 876
subst 863 217 18 870 877
subst 861 411 18 878 492
= 1 428
+ 1 108
= 109 881
spec 15 93 492
spec 882 1 883
= 428 13
add0 93
law 886
refl 409
law 888
subst 885 408 93 887 889
subst 861 94 218 884 890
subst 880 409 218 891 889
subst 860 218 409 892 884
subst 860 409 18 879 893
mp 189 859 894
intro 895
intro 896
intro 897
gen 898
gen 899
gen 900
gen 901
mp 419 825 902
intro 903
v n22
* 905 93
* 906 93
= 511 907
imp 908 80
all 909
imp 910 80
imp 508 911
* 905 17
* 913 17
+ 914 1
= 915 524
imp 916 80
all 917
imp 918 80
imp 519 919
imp 920 80
imp 912 921
imp 922 80
imp 923 80
imp 510 924
imp 925 80
= 537 907
imp 927 80
all 928
imp 929 80
imp 157 930
= 915 544
imp 932 80
all 933
imp 934 80
imp 519 935
imp 936 80
imp 931 937
imp 938 80
imp 939 80
imp 536 940
imp 941 80
* 905 5
* 943 5
= 559 944
imp 945 80
all 946
imp 947 80
imp 557 948
imp 949 937
imp 950 80
imp 951 80
imp 558 952
imp 953 80
* 905 239
* 955 239
= 559 956
imp 957 80
all 958
imp 959 80
imp 557 960
+ 944 1
= 962 544
imp 963 80
all 964
imp 965 80
imp 157 966
imp 967 80
imp 961 968
imp 969 80
imp 970 80
imp 572 971
imp 972 80
subst 973 108 1 492 492
subst 954 202 5 492 974
subst 942 243 17 492 975
subst 926 239 93 492 976
intro 977
mp 374 492 978
* 905 243
* 980 243
+ 981 1
= 982 524
imp 983 80
all 984
imp 985 80
imp 600 986
imp 987 80
imp 961 988
imp 989 80
imp 990 80
imp 599 991
imp 992 80
= 537 956
imp 994 80
all 995
imp 996 80
imp 157 997
= 982 626
imp 999 80
all 1000
imp 1001 80
imp 600 1002
imp 1003 80
imp 998 1004
imp 1005 80
imp 1006 80
imp 619 1007
imp 1008 80
= 511 944
imp 1010 80
all 1011
imp 1012 80
imp 508 1013
imp 1014 1004
imp 1015 80
imp 1016 80
imp 642 1017
imp 1018 80
= 962 626
imp 1020 80
all 1021
imp 1022 80
imp 157 1023
imp 1024 80
imp 912 1025
imp 1026 80
imp 1027 80
imp 657 1028
imp 1029 80
subst 1030 1 108 672 492
subst 1019 5 202 656 1031
subst 1009 17 243 641 1032
subst 993 93 239 618 1033
intro 1034
mp 375 979 1035
intro 1036
intro 1037
mp 503 1038 686
intro 1039
mp 502 1040 694
intro 1041
+ 296 300
+ 1043 202
+ 295 284
+ 1045 243
= 1044 1046
+ 296 299
+ 1048 309
+ 1049 1
+ 284 299
+ 304 1051
+ 1052 17
= 1050 1053
imp 1054 706
imp 1047 1055
imp 699 1056
imp 698 1057
+ 300 284
+ 1059 243
+ 296 282
+ 1061 239
= 1060 1062
+ 300 295
+ 1064 1051
+ 1065 1
+ 282 295
+ 1048 1067
+ 1068 5
= 1066 1069
imp 1070 717
imp 1063 1071
imp 188 1072
imp 272 1073
all 1074
+ 284 282
+ 1076 17
+ 300 277
+ 1078 240
= 1077 1079
+ 284 296
+ 1081 1067
+ 1082 1
+ 277 296
+ 1064 1084
+ 1085 5
= 1083 1086
imp 1087 729
imp 1080 1088
imp 188 1089
imp 723 1090
all 1091
all 1092
+ 282 277
+ 1094 17
+ 284 273
+ 1096 93
= 1095 1097
+ 282 300
+ 1099 1084
+ 1100 1
+ 273 300
+ 1081 1102
+ 1103 5
= 1101 1104
imp 1105 194
imp 1098 1106
imp 188 1107
imp 187 1108
all 1109
all 1110
all 1111
+ 277 273
+ 1113 17
+ 282 274
+ 1115 93
= 1114 1116
+ 273 108
+ 288 1118
+ 1119 1
+ 282 108
+ 1121 285
+ 1122 5
= 1120 1123
imp 1124 194
imp 1117 1125
imp 188 1126
imp 187 1127
all 1128
all 1129
all 1130
all 1131
+ 275 17
+ 279 93
= 1133 1134
+ 273 202
+ 274 108
+ 1136 1137
+ 1138 1
+ 277 108
+ 278 202
+ 1140 1141
+ 1142 5
= 1139 1143
imp 1144 194
imp 1135 1145
imp 188 1146
imp 187 1147
all 1148
all 1149
all 1150
all 1151
all 1152
+ 274 278
+ 1154 17
v n20
+ 243 1156
+ 1157 93
= 1155 1158
+ 274 202
+ 278 108
+ 1160 1161
+ 1162 1
+ 1156 202
+ 252 1164
+ 1165 5
= 1163 1166
imp 1167 194
imp 1159 1168
imp 188 1169
imp 187 1170
all 1171
all 1172
all 1173
all 1174
all 1175
all 1176
+ 239 1156
+ 1178 17
+ 243 320
+ 1180 93
= 1179 1181
+ 1156 108
+ 248 1183
+ 1184 1
+ 320 202
+ 252 1186
+ 1187 5
= 1185 1188
imp 1189 194
imp 1182 1190
imp 188 1191
imp 187 1192
all 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199
+ 243 905
+ 1201 93
= 242 1202
+ 905 202
+ 252 1204
+ 1205 5
= 251 1206
imp 1207 194
imp 1203 1208
imp 188 1209
imp 187 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
all 1218
spec 269 300 492
spec 1219 296 1220
spec 1200 295 1221
spec 1177 299 1222
spec 1153 244 1223
spec 1132 240 1224
spec 1112 202 1225
spec 1093 108 1226
spec 1075 5 1227
spec 1058 1 1228
mp 294 1229 492
mp 188 1230 492
mp 303 1231 492
mp 312 1232 492
mp 506 1042 1233
intro 1234
mp 498 1235 749
intro 1236
mp 497 1237 757
intro 1238
+ 1154 239
+ 273 1156
+ 1241 240
= 1240 1242
+ 274 277
+ 1244 289
+ 1245 1
+ 1156 277
+ 283 1247
+ 1248 108
= 1246 1249
imp 1250 770
imp 1243 1251
imp 763 1252
imp 761 1253
+ 278 1156
+ 1255 240
+ 274 320
+ 1257 244
= 1256 1258
+ 278 273
+ 1260 1247
+ 1261 1
+ 320 273
+ 1244 1263
+ 1264 5
= 1262 1265
imp 1266 784
imp 1259 1267
imp 188 1268
imp 775 1269
all 1270
+ 1156 320
+ 1272 17
+ 278 905
+ 1274 299
= 1273 1275
+ 1156 274
+ 1277 1263
+ 1278 1
+ 905 274
+ 1260 1280
+ 1281 5
= 1279 1282
imp 1283 795
imp 1276 1284
imp 188 1285
imp 789 1286
all 1287
all 1288
+ 320 905
+ 1290 17
v n23
+ 1156 1292
+ 1293 93
= 1291 1294
+ 320 278
+ 1296 1280
+ 1297 1
+ 1292 278
+ 1277 1299
+ 1300 5
= 1298 1301
imp 1302 194
imp 1295 1303
imp 188 1304
imp 187 1305
all 1306
all 1307
all 1308
+ 905 1292
+ 1310 17
v n24
+ 320 1312
+ 1313 93
= 1311 1314
+ 905 1156
+ 1292 108
+ 1316 1317
+ 1318 1
+ 320 108
+ 1312 1156
+ 1320 1321
+ 1322 5
= 1319 1323
imp 1324 194
imp 1315 1325
imp 188 1326
imp 187 1327
all 1328
all 1329
all 1330
all 1331
+ 1292 1312
+ 1333 17
v n25
+ 905 1335
+ 1336 93
= 1334 1337
+ 1292 202
+ 1312 108
+ 1339 1340
+ 1341 1
+ 905 108
+ 1335 202
+ 1343 1344
+ 1345 5
= 1342 1346
imp 1347 194
imp 1338 1348
imp 188 1349
imp 187 1350
all 1351
all 1352
all 1353
all 1354
all 1355
+ 1312 1335
+ 1357 17
v n26
+ 243 1359
+ 1360 93
= 1358 1361
+ 1312 202
+ 1335 108
+ 1363 1364
+ 1365 1
+ 1359 202
+ 252 1367
+ 1368 5
= 1366 1369
imp 1370 194
imp 1362 1371
imp 188 1372
imp 187 1373
all 1374
all 1375
all 1376
all 1377
all 1378
all 1379
+ 239 1359
+ 1381 17
v n27
+ 243 1383
+ 1384 93
= 1382 1385
+ 1359 108
+ 248 1387
+ 1388 1
+ 1383 202
+ 252 1390
+ 1391 5
= 1389 1392
imp 1393 194
imp 1386 1394
imp 188 1395
imp 187 1396
all 1397
all 1398
all 1399
all 1400
all 1401
all 1402
all 1403
v n28
+ 243 1405
+ 1406 93
= 242 1407
+ 1405 202
+ 252 1409
+ 1410 5
= 251 1411
imp 1412 194
imp 1408 1413
imp 188 1414
imp 187 1415
all 1416
all 1417
all 1418
all 1419
all 1420
all 1421
all 1422
all 1423
spec 269 278 492
spec 1424 274 1425
spec 1404 273 1426
spec 1380 277 1427
spec 1356 282 1428
spec 1332 284 1429
spec 1309 239 1430
spec 1289 243 1431
spec 1271 93 1432
spec 1254 17 1433
mp 272 1434 492
mp 187 1435 492
mp 281 1436 492
mp 292 1437 492
mp 501 1239 1438
intro 1439
intro 1440
intro 1441
intro 1442
intro 1443
intro 1444
intro 1445
intro 1446
gen 1447
gen 1448
gen 1449
gen 1450
gen 1451
gen 1452
gen 1453
gen 1454
gen 1455
gen 1456
gen 1457
gen 1458
gen 1459
gen 1460
gen 1461
gen 1462
gen 1463
gen 1464
gen 1465
gen 1466
gen 1467
mp 407 904 1468
intro 1469
+ 93 254
+ 17 250
= 1471 1472
+ 299 243
+ 248 1474
+ 108 1475
+ 240 243
+ 1477 253
+ 93 1478
= 1476 1479
+ 1478 1
+ 1475 17
= 1481 1482
imp 1483 829
imp 1480 1484
+ 295 239
+ 1477 1486
+ 202 1487
+ 244 239
+ 1489 1474
+ 108 1490
= 1488 1491
+ 1490 1
+ 1487 5
= 1493 1494
imp 1495 208
imp 1492 1496
all 1497
+ 243 17
+ 308 1486
+ 202 1500
= 1499 1501
+ 1500 1
= 1503 18
= 844 226
imp 1504 1505
imp 1502 1506
all 1507
all 1508
+ 239 17
+ 243 93
= 1510 1511
+ 239 1
+ 243 5
= 1513 1514
imp 189 1515
imp 1512 1516
all 1517
all 1518
all 1519
+ 240 17
= 1521 204
+ 240 1
= 1523 207
imp 189 1524
imp 1522 1525
all 1526
all 1527
all 1528
all 1529
spec 215 93 492
spec 1530 17 1531
spec 1520 250 1532
spec 1509 254 1533
spec 1498 5 1534
spec 1485 1 1535
+ 241 254
+ 245 250
= 1537 1538
+ 93 245
+ 17 241
= 1540 1541
+ 239 299
+ 108 1543
+ 240 244
+ 93 1545
= 1544 1546
+ 1545 1
+ 1543 1478
= 1548 1549
= 109 1479
imp 1550 1551
imp 1547 1552
+ 240 295
+ 202 1554
+ 244 299
+ 108 1556
= 1555 1557
+ 1556 1
+ 1554 5
= 1559 1560
imp 1561 208
imp 1558 1562
all 1563
+ 299 295
+ 202 1565
= 1499 1566
+ 1565 1
= 1568 18
imp 1569 1505
imp 1567 1570
all 1571
all 1572
spec 1520 241 1532
spec 1573 245 1574
spec 1564 250 1575
spec 1553 254 1576
+ 1543 108
= 1548 1578
+ 1 1545
= 1544 1580
imp 1579 1581
+ 5 1554
+ 1 1556
= 1583 1584
imp 1561 1585
all 1586
+ 1 1565
= 217 1588
imp 1569 1589
all 1590
all 1591
spec 223 241 492
spec 1592 245 1593
spec 1587 93 1594
spec 1582 17 1595
mp 247 1596 492
mp 1542 1577 1597
+ 1513 1474
+ 1545 1599
+ 244 1
+ 1477 1601
+ 1543 1602
= 1600 1603
+ 295 5
+ 1523 1605
+ 1556 1606
+ 244 5
+ 299 1
+ 1608 1609
+ 1554 1610
= 1607 1611
all 1612
+ 296 5
+ 25 1614
+ 1565 1615
+ 17 296
+ 299 5
+ 295 1
+ 1618 1619
+ 1617 1620
= 1616 1621
all 1622
all 1623
+ 93 296
+ 300 5
+ 25 1626
+ 1625 1627
+ 17 300
+ 296 1
+ 116 1630
+ 1629 1631
= 1628 1632
all 1633
all 1634
all 1635
+ 284 5
+ 25 1637
+ 225 1638
+ 17 284
+ 1640 230
= 1639 1641
all 1642
all 1643
all 1644
all 1645
spec 237 244 492
spec 1646 240 1647
spec 1636 239 1648
spec 1624 243 1649
spec 1613 202 1650
spec 1604 108 1651
mp 1539 1598 1652
mp 1473 1536 1653
mp 256 1654 492
mp 189 859 1655
intro 1656
intro 1657
intro 1658
intro 1659
gen 1660
gen 1661
gen 1662
gen 1663
gen 1664
gen 1665
gen 1666
gen 1667
gen 1668
gen 1669
mp 270 1470 1670
intro 1671
+ 108 202
+ 116 1499
+ 1673 1674
= 1675 1
+ 93 1673
+ 17 1677
+ 5 1678
+ 1 1679
+ 93 243
+ 114 226
+ 1681 1682
= 1 1683
= 1683 1
+ 5 225
+ 1 1686
+ 229 1687
+ 17 1673
+ 5 1689
+ 1681 1690
= 1691 1
+ 5 1677
+ 1 1693
+ 17 1694
+ 202 243
+ 108 1696
+ 17 1697
+ 5 1698
+ 93 1699
= 1700 1
+ 17 1693
+ 1 1702
+ 93 1698
+ 5 1704
= 1705 8
+ 93 25
+ 17 94
= 1707 1708
+ 108 8
+ 5 109
= 1710 1711
all 1712
spec 34 17 492
spec 1713 5 1714
spec 1709 1677 1715
refl 1703
law 1717
subst 1706 1702 1679 1716 1718
+ 93 8
+ 5 94
= 1720 1721
spec 1713 1 1714
spec 1722 1693 1723
subst 1701 1703 1680 1719 1724
+ 202 1687
+ 17 1726
+ 243 1690
+ 93 1728
= 1729 94
= 1728 1
+ 202 1686
+ 1 1732
+ 243 1689
+ 5 1734
= 1735 8
= 1734 1
+ 202 225
+ 5 1738
+ 243 1673
+ 17 1740
= 1741 25
= 1740 1
+ 202 108
+ 93 1744
+ 243 202
+ 108 1746
= 1747 109
+ 1 243
= 844 1749
spec 15 202 492
spec 1750 108 1751
refl 1745
law 1753
subst 1748 1744 1673 1752 1754
+ 243 109
+ 108 844
= 1756 1757
+ 239 8
+ 5 1513
= 1759 1760
all 1761
spec 34 202 492
spec 1762 93 1763
spec 1758 108 1764
subst 1743 1745 1677 1755 1765
refl 1739
law 1767
subst 1742 1738 1677 1766 1768
+ 243 25
+ 17 844
= 1770 1771
spec 1762 5 1763
spec 1772 225 1773
subst 1737 1739 1693 1769 1774
refl 1733
law 1776
subst 1736 1732 1693 1775 1777
+ 243 8
+ 5 844
= 1779 1780
spec 1762 1 1763
spec 1781 1686 1782
subst 1731 1733 1694 1778 1783
refl 1727
law 1785
subst 1730 1726 1694 1784 1786
+ 1681 1
+ 93 844
= 1788 1789
+ 207 1
= 1791 1710
all 1792
spec 23 17 492
spec 1793 202 1794
spec 1790 1687 1795
subst 1692 1727 1695 1787 1796
subst 1692 1695 1680 1725 1797
= 1683 1788
= 1682 1
+ 5 93
+ 1801 881
+ 17 108
+ 5 202
+ 1803 1804
= 1805 1
+ 1 225
+ 5 1807
all 1722
spec 34 5 492
spec 1809 1 1810
spec 32 225 1811
+ 93 881
+ 5 1813
+ 108 1804
+ 17 1815
= 1816 25
+ 202 8
+ 5 206
= 1818 1819
all 1820
spec 34 93 492
spec 1821 1 1822
spec 1712 108 1823
refl 1814
law 1825
subst 1817 1813 1807 1824 1826
+ 1803 1
+ 17 109
= 1828 1829
+ 116 1
= 1831 1720
all 1832
spec 23 5 492
spec 1833 93 1834
spec 1830 881 1835
subst 1806 1814 1808 1827 1836
subst 1806 1808 1687 1812 1837
+ 1801 109
+ 1803 226
= 1840 1828
+ 1 202
= 206 1842
spec 15 108 492
spec 1843 1 1844
refl 1839
law 1846
subst 1841 109 881 1845 1847
+ 1 226
= 1682 1849
spec 882 5 883
refl 230
law 1852
subst 1850 116 1801 1851 1853
subst 1800 1839 1802 1848 1854
subst 1800 1802 1687 1838 1855
refl 231
law 1857
subst 1799 230 1687 1856 1858
subst 1685 1688 1680 1798 1859
subst 1684 231 1680 1860 1858
+ 5 229
+ 1 1862
+ 225 1863
+ 17 1681
+ 5 1865
+ 1673 1866
= 1867 1
+ 1 1690
+ 93 1869
+ 93 1696
+ 17 1871
+ 5 1872
+ 108 1873
= 1874 1
+ 93 1690
+ 1 1876
+ 108 1872
+ 5 1878
= 1879 8
= 1878 1
+ 93 1689
+ 5 1882
+ 108 1871
+ 17 1884
= 1885 25
+ 108 94
+ 93 109
= 1887 1888
spec 1821 17 1822
spec 1889 1673 1890
refl 1883
law 1892
subst 1886 1882 1678 1891 1893
+ 108 25
= 1895 1829
spec 1821 5 1822
spec 1896 1689 1897
subst 1881 1883 1679 1894 1898
refl 1877
law 1900
subst 1880 1876 1679 1899 1901
spec 1712 1690 1823
subst 1875 1877 1680 1902 1903
+ 108 1863
+ 93 1905
+ 202 1866
+ 108 1907
= 1908 109
= 1907 1
+ 108 1862
+ 1 1911
+ 202 1865
+ 5 1913
= 1914 8
= 1913 1
+ 108 229
+ 5 1917
+ 202 1681
+ 17 1919
= 1920 25
+ 202 94
+ 93 206
= 1922 1923
all 1781
spec 34 108 492
spec 1925 17 1926
spec 1924 202 1927
refl 1918
law 1929
subst 1921 1917 1689 1928 1930
+ 202 25
+ 17 206
= 1932 1933
spec 1925 5 1926
spec 1934 229 1935
subst 1916 1918 1690 1931 1936
refl 1912
law 1938
subst 1915 1911 1690 1937 1939
spec 1925 1 1926
spec 1820 1862 1941
subst 1910 1912 1869 1940 1942
refl 1906
law 1944
subst 1909 1905 1869 1943 1945
+ 1673 1
+ 108 206
= 1947 1948
+ 226 1
= 1950 1818
all 1951
spec 23 93 492
spec 1952 108 1953
spec 1949 1863 1954
subst 1868 1906 1870 1946 1955
subst 1868 1870 1680 1904 1956
= 1675 1947
= 1674 1
+ 42 1804
+ 17 243
+ 1801 1961
= 1962 1
+ 17 1804
+ 1 1964
+ 93 1961
+ 5 1966
= 1967 8
spec 1709 202 1715
refl 1965
law 1970
subst 1968 1964 1862 1969 1971
+ 1801 1
= 1973 1721
spec 23 1 492
spec 22 17 1975
spec 1974 1804 1976
subst 1963 1965 1863 1972 1977
+ 42 226
+ 1801 1499
= 1980 1973
spec 1750 5 1751
refl 1979
law 1983
subst 1981 226 1804 1982 1984
+ 1 1499
= 1674 1986
spec 865 1 866
refl 227
law 1989
subst 1987 25 42 1988 1990
subst 1959 1979 1960 1985 1991
subst 1959 1960 1863 1978 1992
refl 228
law 1994
subst 1958 227 1863 1993 1995
subst 1676 1864 1680 1957 1996
subst 1676 1680 231 1861 1997
gen 1998
gen 1999
gen 2000
gen 2001
gen 2002
gen 2003
mp 238 1672 2004
intro 2005
+ 17 93
= 2007 1
= 828 1
= 1 207
refl 94
law 2011
subst 2010 94 18 492 2012
subst 2009 94 218 884 2013
subst 2008 18 218 2014 870
intro 2015
gen 2016
gen 2017
gen 2018
gen 2019
mp 224 2006 2020
intro 2021
+ 206 17
+ 207 17
= 2023 2024
+ 1514 1
+ 203 1
= 2026 2027
= 1514 203
imp 2028 2029
+ 1510 1
= 2031 8
= 1510 5
imp 2032 2033
all 2034
spec 40 206 492
spec 2035 207 2036
spec 2030 17 2037
+ 1514 93
= 2039 1
+ 1511 5
= 2041 1
+ 204 1
+ 1744 5
= 2044 1
+ 202 207
= 2046 1
+ 108 18
+ 202 828
= 2049 1
+ 5 1803
+ 203 93
= 1 2052
= 2052 1
+ 5 108
+ 2055 17
+ 229 93
= 2057 1
+ 5 114
+ 202 93
+ 17 2060
= 2061 25
spec 1843 17 1844
refl 2059
law 2064
subst 2062 114 1803 2063 2065
+ 229 1
= 2067 1933
spec 1833 108 1834
spec 2068 17 2069
subst 2058 2059 2051 2066 2070
= 2052 218
spec 1843 5 1844
refl 2024
law 2074
subst 2072 207 2055 2073 2075
subst 2054 2056 2051 2071 2076
subst 2053 2024 2051 2077 2075
+ 108 217
+ 202 2007
= 2080 1
spec 1934 17 1935
subst 2081 2059 2051 2066 2082
= 2049 206
refl 2048
law 2085
subst 2084 18 217 867 2086
subst 2050 2079 2051 2083 2087
subst 2050 2051 2024 2078 2088
= 2046 206
refl 1887
law 2091
subst 2090 94 18 492 2092
subst 2047 2048 2024 2089 2093
= 1 2046
+ 108 218
+ 202 2055
= 2097 1
+ 1 204
+ 5 1744
= 2100 8
spec 1843 93 1844
refl 2099
law 2103
subst 2101 204 225 2102 2104
spec 1820 93 1941
subst 2098 2099 1807 2105 2106
subst 2090 94 218 884 2092
subst 2047 2096 1807 2107 2108
subst 2095 1887 1807 2109 2092
+ 225 1
+ 1673 5
= 2112 1
+ 108 226
= 2114 109
refl 1888
law 2116
subst 2115 109 881 1845 2117
spec 1949 1 1954
subst 2113 1888 1813 2118 2119
subst 2113 1813 1807 1824 2120
= 2044 13
refl 2043
law 2123
subst 2122 204 225 2102 2124
subst 2045 2111 1807 2121 2125
subst 2045 1807 1887 2110 2126
subst 2045 1887 2024 2094 2127
= 2041 13
refl 2027
law 2130
subst 2129 203 204 492 2131
subst 2042 2043 2024 2128 2132
+ 1 229
= 1 2041
+ 1681 5
= 2136 1
+ 17 1842
spec 1722 202 1723
+ 93 1514
= 2140 94
spec 1750 1 1751
refl 1933
law 2143
subst 2141 206 1842 2142 2144
spec 1790 1 1795
subst 2137 1933 2138 2145 2146
subst 2137 2138 2134 2139 2147
spec 1750 17 1751
subst 2129 203 229 2149 2131
subst 2042 2067 2134 2148 2150
subst 2135 2027 2134 2151 2131
+ 1842 17
+ 5 243
+ 2154 93
= 2155 1
+ 1 203
+ 5 1511
= 2158 8
refl 2157
law 2160
subst 2159 203 229 2149 2161
+ 2154 1
= 2163 1780
spec 22 202 1975
spec 2164 17 2165
subst 2156 2157 2134 2162 2166
= 2039 218
refl 2023
law 2169
subst 2168 206 1842 2142 2170
subst 2040 2153 2134 2167 2171
subst 2040 2134 2027 2152 2172
subst 2040 2027 2024 2133 2173
mp 2025 2038 2174
intro 2175
intro 2176
gen 2177
gen 2178
gen 2179
gen 2180
gen 2181
gen 2182
mp 216 2022 2183
intro 2184
= 1 17
refl 5
law 2187
subst 2186 5 0 492 2188
subst 503 0 5 2189 492
mp 190 492 2190
= 13 5
= 1 108
refl 93
law 2194
subst 2193 93 0 492 2195
spec 3 1 492
subst 2192 0 93 2196 2197
subst 2009 94 1 2198 2013
= 93 94
= 1 408
refl 410
law 2202
subst 2201 410 17 873 2203
subst 2200 0 5 2189 2204
subst 831 18 1 2199 2205
mp 191 2191 2206
intro 2207
intro 2208
= 0 56
= 0 1
imp 2211 80
imp 177 2212
spec 154 0 492
spec 2213 56 2214
= 169 93
imp 2216 80
all 2217
imp 2218 80
= 169 129
imp 2220 80
all 2221
imp 2222 80
imp 177 2223
imp 2219 2224
spec 184 5 492
spec 2225 1 2226
= 0 5
imp 2228 80
= 2 17
imp 2230 80
all 2231
imp 2232 80
imp 2212 177
imp 83 2234
spec 167 0 492
spec 2235 5 2236
spec 83 5 492
mp 2233 2237 2238
refl 0
law 2240
subst 156 0 5 492 2241
mp 509 492 2242
intro 2243
mp 2229 2239 2244
mp 173 2227 2245
spec 2235 1 2236
spec 83 1 492
mp 83 2247 2248
subst 156 0 1 492 2241
mp 156 492 2250
intro 2251
mp 2212 2249 2252
mp 177 2246 2253
mp 181 2215 2254
= 1 66
refl 56
law 2257
subst 2256 56 0 492 2258
mp 2210 2255 2259
intro 2260
dne 2261
mp 509 2209 2262
mp 194 492 2263
intro 2264
= 169 0
imp 2266 80
all 2267
imp 2268 80
spec 144 0 492
+ 828 1
= 2271 0
imp 2272 80
all 2273
imp 2274 80
= 169 828
imp 2276 80
all 2277
imp 2278 80
= 169 204
imp 2280 80
all 2281
imp 2282 80
= 2043 5
imp 2284 80
all 2285
imp 2286 80
imp 2287 177
imp 2283 2288
imp 89 177
imp 173 2290
all 2291
spec 106 51 492
spec 2292 18 2293
spec 2289 0 2294
+ 51 0
+ 2296 1
= 2297 828
imp 2298 80
all 2299
imp 2300 80
= 169 2296
imp 2302 80
all 2303
imp 2304 80
= 2297 5
imp 2306 80
all 2307
imp 2308 80
imp 2309 177
imp 2305 2310
spec 2292 2296 2293
spec 2311 18 2312
= 51 2296
= 51 1
imp 2315 177
spec 91 51 492
spec 2316 2296 2317
= 1 2296
add0 51
law 2320
refl 2296
law 2322
subst 2319 2296 51 2321 2323
mp 2314 2318 2324
mp 2305 2313 2325
= 2271 828
imp 2327 80
all 2328
imp 2329 80
= 2297 204
imp 2331 80
all 2332
imp 2333 80
imp 2287 2309
imp 2334 2335
= 2297 17
imp 2337 80
all 2338
imp 2339 80
imp 89 2309
imp 2340 2341
all 2342
spec 106 2296 492
spec 2343 18 2344
spec 2336 18 2345
= 169 108
imp 2347 80
all 2348
imp 2349 80
= 2297 207
imp 2351 80
all 2352
imp 2353 80
imp 83 2354
imp 2350 2355
= 169 202
imp 2357 80
all 2358
imp 2359 80
+ 51 17
+ 2361 1
= 2362 226
imp 2363 80
all 2364
imp 2365 80
imp 89 2366
imp 2360 2367
all 2368
= 2362 116
imp 2370 80
all 2371
imp 2372 80
imp 89 2373
imp 2219 2374
all 2375
all 2376
spec 125 51 492
spec 2377 17 2378
spec 2369 0 2379
spec 2356 5 2380
= 0 17
imp 2382 80
= 2 93
imp 2384 80
all 2385
imp 2386 80
spec 2235 17 2236
spec 83 17 492
mp 2387 2388 2389
subst 156 0 17 492 2241
mp 345 492 2391
intro 2392
mp 2383 2390 2393
mp 2219 2381 2394
mp 2233 2395 2238
mp 2301 2346 2396
= 18 18
imp 2009 2287
spec 91 18 492
spec 2399 18 2400
mp 2398 2401 869
mp 2330 2397 2402
mp 2301 2326 2403
mp 2279 2295 2404
= 18 0
spec 2399 0 2400
= 13 0
= 2 0
= 1 5
refl 1
law 2411
subst 2410 1 0 492 2412
add0 0
law 2414
subst 2409 0 1 2413 2415
subst 2408 0 93 2196 2416
subst 2009 94 0 2417 2013
mp 2406 2407 2418
mp 2275 2405 2419
mp 2269 2270 2420
intro 2421
dne 2422
mp 194 492 2423
intro 2424
mp 157 2265 2425
intro 2426
dne 2427
intro 2428
= 0 186
= 169 826
imp 2431 80
all 2432
imp 2433 80
spec 2213 186 2214
* 202 5
= 169 2436
imp 2437 80
all 2438
imp 2439 80
imp 177 2440
imp 2360 2441
spec 184 93 492
spec 2442 17 2443
= 0 93
imp 2445 80
= 2 108
imp 2447 80
all 2448
imp 2449 80
spec 2235 93 2236
spec 83 93 492
mp 2450 2451 2452
subst 156 0 93 492 2241
mp 507 492 2454
intro 2455
mp 2446 2453 2456
mp 2350 2444 2457
mp 2219 2458 2394
mp 2434 2435 2459
= 1 826
refl 186
law 2462
subst 2461 186 0 492 2463
mp 2430 2460 2464
intro 2465
dne 2466
mp 507 2429 2467
mp 194 492 2468
intro 2469
= 1791 0
imp 2471 80
all 2472
imp 2473 80
= 169 207
imp 2475 80
all 2476
imp 2477 80
= 169 203
imp 2479 80
all 2480
imp 2481 80
= 2027 5
imp 2483 80
all 2484
imp 2485 80
imp 2486 177
imp 2482 2487
spec 2292 94 2293
spec 2488 0 2489
+ 0 51
+ 2491 1
= 2492 207
imp 2493 80
all 2494
imp 2495 80
= 169 2491
imp 2497 80
all 2498
imp 2499 80
= 2492 5
imp 2501 80
all 2502
imp 2503 80
imp 2504 177
imp 2500 2505
spec 2292 2491 2293
spec 2506 94 2507
= 51 2491
spec 2316 2491 2317
= 1 2491
spec 3 51 492
refl 2491
law 2513
subst 2511 2491 51 2512 2514
mp 2509 2510 2515
mp 2500 2508 2516
= 1791 207
imp 2518 80
all 2519
imp 2520 80
= 2492 203
imp 2522 80
all 2523
imp 2524 80
imp 2486 2504
imp 2525 2526
= 2492 17
imp 2528 80
all 2529
imp 2530 80
imp 89 2504
imp 2531 2532
all 2533
spec 106 2491 492
spec 2534 94 2535
spec 2527 94 2536
= 2 202
imp 2538 80
all 2539
imp 2540 80
= 2492 226
imp 2542 80
all 2543
imp 2544 80
imp 177 2545
imp 2541 2546
= 2 243
imp 2548 80
all 2549
imp 2550 80
+ 0 17
+ 2552 1
= 2553 1514
imp 2554 80
all 2555
imp 2556 80
imp 89 2557
imp 2551 2558
all 2559
= 2553 116
imp 2561 80
all 2562
imp 2563 80
imp 89 2564
imp 2387 2565
all 2566
all 2567
spec 125 0 492
spec 2568 93 2569
spec 2560 51 2570
spec 2547 1 2571
mp 2450 2572 2452
mp 177 2573 2253
mp 2496 2537 2574
= 94 94
imp 860 2486
spec 91 94 492
spec 2577 94 2578
mp 2576 2579 2012
mp 2521 2575 2580
mp 2496 2517 2581
mp 2478 2490 2582
= 94 0
spec 2577 0 2578
= 42 0
= 1 93
refl 17
law 2588
subst 2587 17 0 492 2589
subst 2409 0 5 2189 2415
subst 2586 0 17 2590 2591
subst 860 18 0 2592 492
mp 2584 2585 2593
mp 2474 2583 2594
mp 2269 2270 2595
intro 2596
dne 2597
intro 2598
mp 509 2599 2262
mp 194 492 2600
intro 2601
= 42 17
spec 3 5 492
subst 2603 0 17 2590 2604
subst 860 18 5 2605 492
= 108 109
= 1 427
refl 408
law 2609
subst 2608 408 93 887 2610
subst 2607 0 1 2413 2611
subst 503 94 5 2606 2612
mp 190 492 2613
subst 831 0 1 2413 492
mp 191 2614 2615
intro 2616
mp 194 492 2617
intro 2618
mp 157 2602 2619
intro 2620
dne 2621
mp 194 492 2622
intro 2623
mp 346 2470 2624
intro 2625
dne 2626
intro 2627
intro 2628
intro 2629
gen 2630
gen 2631
gen 2632
gen 2633
mp 201 2185 2634
intro 2635
* 51 51
+ 2637 1
= 2638 66
imp 2639 80
all 2640
imp 2641 80
= 169 2637
imp 2643 80
all 2644
imp 2645 80
= 2638 5
imp 2647 80
all 2648
imp 2649 80
imp 2650 177
imp 2646 2651
spec 2292 2637 2293
spec 2652 56 2653
= 51 2637
spec 2316 2637 2317
= 1 2637
spec 53 51 492
refl 2637
law 2659
subst 2657 2637 51 2658 2660
mp 2655 2656 2661
mp 2646 2654 2662
= 2638 129
imp 2664 80
all 2665
imp 2666 80
imp 177 2667
imp 2219 2668
* 51 17
+ 2670 1
* 108 5
= 2671 2672
imp 2673 80
all 2674
imp 2675 80
imp 89 2676
imp 2350 2677
all 2678
= 2671 129
imp 2680 80
all 2681
imp 2682 80
imp 89 2683
imp 2219 2684
all 2685
all 2686
spec 138 51 492
spec 2687 5 2688
spec 2679 51 2689
spec 2669 1 2690
mp 173 2691 492
mp 177 2692 492
mp 2642 2663 2693
intro 2694
intro 2695
gen 2696
gen 2697
mp 185 2636 2698
intro 2699
s 93
+ 2701 1
= 2702 17
imp 2703 80
all 2704
imp 2705 80
spec 163 1 492
mp 157 2707 492
s 108
+ 2709 1
= 2710 93
imp 2711 80
all 2712
imp 2713 80
spec 2712 1 492
+ 2709 5
= 2716 1
= 1 114
refl 116
law 2719
subst 2718 116 17 492 2720
subst 2587 17 116 2721 2589
= 2716 109
subst 2186 5 158 492 2188
+ 51 218
+ 93 158
+ 108 6
= 1 2727
= 2727 1
+ 93 169
+ 51 5
+ 108 2731
= 2732 1
+ 51 94
+ 51 207
= 2735 169
refl 2734
law 2737
subst 2736 94 218 884 2738
+ 108 169
+ 51 109
= 2740 2741
spec 1821 51 1822
spec 2742 1 2743
subst 2733 2734 2725 2739 2744
= 2727 109
= 6 1
+ 1 51
spec 15 1 492
spec 14 51 2749
+ 5 51
= 1 2751
= 2751 1
+ 1 0
s 2754
+ 5 0
s 2756
= 2757 158
add0 1
law 2759
refl 2755
law 2761
subst 2758 2754 1 2760 2762
addS 1 0
law 2764
subst 2753 2755 158 2763 2765
refl 2748
law 2767
subst 2752 2748 158 2766 2768
subst 2747 2748 169 2750 2769
refl 2726
law 2771
subst 2746 158 169 2770 2772
subst 2729 2730 2725 2745 2773
subst 2728 2726 2725 2774 2772
+ 51 93
+ 2776 1
+ 51 108
+ 2778 5
= 2779 1
+ 2778 1
= 2781 2741
+ 2731 1
+ 51 8
= 2783 2784
all 2785
spec 23 51 492
spec 2786 93 2787
spec 2782 1 2788
subst 2780 2734 2725 2739 2789
= 2716 13
= 2709 1
+ 93 51
spec 882 51 883
+ 108 51
= 1 2795
= 2795 1
s 408
s 427
= 2799 158
refl 2798
law 2801
subst 2800 408 93 887 2802
addS 93 0
law 2804
subst 2797 2798 2701 2803 2805
refl 2793
law 2807
subst 2796 2793 2701 2806 2808
subst 2792 2793 2776 2794 2809
refl 2702
law 2811
subst 2791 2701 2776 2810 2812
subst 2717 2777 2725 2790 2813
subst 2717 2725 2726 2775 2814
subst 2723 158 5 2724 2815
subst 2717 116 17 2722 2816
mp 2703 2715 2817
intro 2818
mp 2714 492 2819
intro 2820
gen 2821
mp 161 2708 2822
intro 2823
dne 2824
mp 2706 492 2825
intro 2826
subst 2200 0 1 2413 2204
subst 831 25 5 492 2828
mp 37 492 2829
intro 2830
dne 2831
mp 2706 492 2832
intro 2833
mp 157 2827 2834
intro 2835
dne 2836
mp 2706 492 2837
intro 2838
gen 2839
mp 88 492 2840
intro 2841
dne 2842
intro 2843
intro 2844
gen 2845
gen 2846
mp 168 2700 2847
intro 2848
= 158 0
imp 2850 80
= 6 158
imp 2852 80
all 2853
imp 2854 80
imp 2851 2855
imp 163 2856
all 2857
= 0 0
imp 2859 80
= 0 158
imp 2861 80
all 2862
imp 2863 80
imp 2860 2864
ind 163
mp 2859 492 2241
intro 2867
dne 2868
intro 2869
mp 2865 2866 2870
= 158 158
spec 2853 1 492
refl 158
law 2874
mp 2872 2873 2875
intro 2876
intro 2877
intro 2878
gen 2879
mp 2858 2871 2880
mp 164 2849 2881
intro 2882
= 147 17
imp 2884 80
all 2885
imp 2886 80
spec 144 5 492
= 8 17
imp 2889 80
all 2890
imp 2891 80
= 2702 5
imp 2893 80
all 2894
imp 2895 80
imp 89 2896
imp 2706 2897
= 2710 17
imp 2899 80
all 2900
imp 2901 80
= 2710 5
imp 2903 80
all 2904
imp 2905 80
imp 89 2906
imp 2902 2907
all 2908
spec 106 6 492
spec 2909 1 2910
spec 2898 5 2911
mp 151 2912 492
spec 91 1 492
spec 90 5 2914
subst 2186 5 1 492 2188
mp 2410 2915 2916
mp 2892 2913 2917
mp 2887 2888 2918
intro 2919
intro 2920
gen 2921
gen 2922
mp 155 2883 2923
intro 2924
nz 1
law 2926
+ 5 158
= 2928 2756
+ 1 6
= 2930 2754
= 6 0
imp 2931 2932
+ 1 146
= 2934 13
= 146 5
imp 2935 2936
all 2937
spec 46 158 492
spec 2938 0 2939
spec 2933 5 2940
+ 17 6
= 2942 1
+ 146 5
= 2944 1
= 1 410
add0 5
law 2947
refl 2756
law 2949
subst 2946 2756 5 2948 2950
subst 2945 5 2756 2951 492
+ 51 13
= 1 2944
+ 2361 5
= 2955 1
+ 51 18
= 2957 169
= 25 42
spec 15 5 492
spec 2959 1 2960
refl 2784
law 2962
subst 2958 8 13 2961 2963
+ 51 25
= 2362 2965
spec 2786 5 2787
spec 2966 1 2967
subst 2956 2784 2953 2964 2968
= 2944 13
= 146 1
spec 2959 51 2960
+ 17 51
= 1 2973
= 2973 1
s 410
= 2976 158
refl 2757
law 2978
subst 2977 2756 5 2948 2979
addS 5 0
law 2981
subst 2975 2757 6 2980 2982
refl 2751
law 2984
subst 2974 2751 6 2983 2985
subst 2971 2751 2731 2972 2986
refl 7
law 2988
subst 2970 6 2731 2987 2989
subst 2945 2783 2953 2969 2990
subst 2954 7 2953 2991 2989
+ 5 169
+ 17 2731
= 2994 1
+ 17 169
= 2996 2965
spec 1809 51 1810
spec 2997 1 2998
subst 2995 2784 2953 2964 2999
= 2942 25
refl 2928
law 3002
subst 3001 158 169 2770 3003
subst 2943 2993 2953 3000 3004
subst 2943 2953 7 2992 3005
subst 2943 7 2756 2952 3006
mp 2929 2941 3007
mp 2850 2927 3008
mp 80 492 3009
intro 3010
gen 3011
mp 142 492 3012
intro 3013
dne 3014
intro 3015
gen 3016
mp 145 2925 3017
intro 3018
* 202 93
+ 3020 1
= 3021 127
imp 3022 80
all 3023
imp 3024 80
* 243 108
+ 3026 1
= 3027 3020
imp 3028 80
all 3029
imp 3030 80
* 5 93
+ 3032 762
+ 3020 3033
= 3034 127
spec 3029 3033 492
* 17 108
+ 3037 61
+ 3026 3038
* 1 93
= 3039 3040
= 1 1499
refl 226
law 3043
subst 3042 226 108 492 3044
subst 669 108 226 3045 671
* 1499 5
+ 3037 3047
+ 3026 3048
* 1499 1
= 3049 3050
subst 2010 94 17 492 2012
subst 2587 17 94 3052 2589
= 3049 1
* 1 202
* 93 202
+ 3032 3056
+ 3055 3057
+ 61 3058
* 226 94
* 1499 207
= 1 3061
= 3061 1
* 1804 218
* 1961 2055
= 3065 1
+ 61 3032
+ 3055 3056
+ 3067 3068
* 5 17
+ 3070 3037
* 5 243
* 108 243
+ 3072 3073
+ 3071 3074
= 3075 1
+ 3032 3068
+ 61 3077
+ 3037 3074
+ 3070 3079
+ 3070 1
= 3080 3081
+ 3072 1
+ 3037 3083
+ 3037 1
+ 3072 3085
= 3084 3086
+ 3056 8
+ 3056 1
+ 5 3089
= 3088 3090
all 3091
spec 34 3032 492
spec 3092 3055 3093
spec 3087 3056 3094
refl 3078
law 3096
subst 3082 3077 3058 3095 3097
+ 3071 1
+ 3070 3085
= 3099 3100
* 17 93
+ 3102 5
+ 3103 1
+ 3102 8
= 3104 3105
all 3106
spec 23 61 492
spec 3107 3032 3108
spec 3101 3068 3109
subst 3076 3078 3059 3098 3110
* 5 218
* 202 218
+ 3112 3113
* 17 2055
* 243 2055
+ 3115 3116
= 3117 1
+ 3067 3113
+ 3071 3116
= 3120 3099
= 3116 1
* 202 1
+ 3123 3020
* 243 5
+ 3125 3026
= 3126 1
+ 3055 3020
+ 3072 3026
= 3129 3083
* 243 1
* 1 243
= 3131 3132
spec 63 202 492
spec 3133 93 3134
refl 3128
law 3136
subst 3130 3020 3056 3135 3137
+ 1 3026
= 3126 3139
spec 3133 1 3134
refl 3124
law 3142
subst 3140 3123 3055 3141 3143
subst 3127 3128 3068 3138 3144
* 243 8
+ 3125 3131
= 3146 3147
* 239 8
* 239 5
* 239 1
+ 3150 3151
= 3149 3152
all 3153
spec 71 202 492
spec 3154 1 3155
spec 3148 93 3156
subst 3122 3124 3068 3145 3157
refl 3119
law 3159
subst 3121 3113 3068 3158 3160
+ 1 3116
= 3117 3162
= 3115 1
+ 56 3032
+ 66 3037
+ 1 3037
= 3166 3167
* 1 17
= 67 3169
spec 63 5 492
spec 3170 1 3171
refl 3165
law 3173
subst 3168 56 61 3172 3174
* 93 8
* 93 1
+ 129 3177
= 3176 3178
all 3179
spec 71 5 492
spec 3180 1 3181
spec 69 93 3182
subst 3164 3165 3067 3175 3183
refl 3114
law 3185
subst 3163 3112 3067 3184 3186
subst 3118 3119 3069 3161 3187
* 1961 1
+ 67 3131
= 3189 3190
* 116 1
+ 3177 56
= 3192 3193
all 3194
spec 77 5 492
spec 3195 202 3196
spec 3191 218 3197
subst 3066 3114 3069 3188 3198
subst 3066 3069 3059 3111 3199
* 1804 94
* 1961 207
= 3202 3189
refl 3201
law 3204
subst 3203 94 218 884 3205
* 1 207
= 3061 3207
refl 3060
law 3209
subst 3208 226 1804 1982 3210
subst 3063 3201 3064 3206 3211
subst 3063 3064 3059 3200 3212
subst 3062 3060 3059 3213 3210
+ 3055 3032
+ 61 3215
+ 3056 3216
+ 3072 3037
+ 3070 3218
+ 3073 3219
= 3220 1
+ 3056 3215
+ 61 3222
+ 3073 3218
+ 3070 3224
= 3225 3081
= 3224 1
+ 3056 3032
+ 3055 3228
+ 3073 3037
+ 3072 3230
= 3231 3083
+ 3073 1
+ 1 3073
= 3233 3234
spec 15 3056 492
spec 3235 3032 3236
refl 3229
law 3238
subst 3232 3228 3057 3237 3239
+ 3073 3083
+ 3072 3233
= 3241 3242
* 202 239
+ 3244 8
+ 3244 1
+ 5 3246
= 3245 3247
all 3248
spec 34 3056 492
spec 3249 3055 3250
spec 3243 3032 3251
subst 3227 3229 3058 3240 3252
refl 3223
law 3254
subst 3226 3222 3058 3253 3255
+ 3073 3081
+ 3070 3233
= 3257 3258
spec 3249 61 3250
spec 3259 3215 3260
subst 3221 3223 3059 3256 3261
* 226 1
+ 3032 3263
+ 3056 3264
+ 3073 3048
= 3266 3233
= 3048 1
+ 61 3055
+ 3032 3269
+ 3070 3072
+ 3037 3271
= 3272 1
+ 3032 3055
+ 61 3274
+ 3037 3072
+ 3070 3276
= 3277 3081
= 3085 3167
spec 15 3032 492
spec 3279 3055 3280
refl 3275
law 3282
subst 3278 3274 3215 3281 3283
+ 3037 3081
= 3285 3100
spec 3092 61 3093
spec 3286 3055 3287
subst 3273 3275 3216 3284 3288
= 3048 3085
= 3047 1
* 1804 1
* 1961 5
= 3293 1
+ 56 3123
+ 66 3125
= 3296 1
+ 61 3123
+ 3070 3125
= 3299 3081
refl 3298
law 3301
subst 3300 3123 3055 3141 3302
+ 1 3125
= 3296 3304
refl 3295
law 3306
subst 3305 56 61 3172 3307
subst 3297 3298 3269 3303 3308
spec 3191 1 3197
subst 3294 3295 3269 3309 3310
= 3047 61
refl 3263
law 3313
subst 3312 226 1804 1982 3314
subst 3291 3292 3269 3311 3315
refl 3264
law 3317
subst 3290 3263 3269 3316 3318
subst 3268 3270 3216 3289 3319
refl 3265
law 3321
subst 3267 3264 3216 3320 3322
+ 1 3048
= 3049 3324
+ 3020 3264
refl 3326
law 3327
subst 3325 3020 3056 3135 3328
subst 3054 3265 3217 3323 3329
subst 3054 3217 3059 3262 3330
subst 3054 3059 3060 3214 3331
subst 3051 94 17 3053 3332
subst 3041 226 108 3046 3333
mp 3035 3036 3334
intro 3335
mp 3031 492 3336
intro 3337
gen 3338
mp 97 492 3339
intro 3340
dne 3341
mp 3025 492 3342
intro 3343
gen 3344
mp 112 492 3345
intro 3346
dne 3347
intro 3348
intro 3349
gen 3350
gen 3351
gen 3352
gen 3353
mp 139 3019 3354
intro 3355
+ 2060 1
= 3357 114
imp 3358 80
all 3359
imp 3360 80
+ 252 1
= 3362 2060
imp 3363 80
all 3364
imp 3365 80
+ 2060 8
= 3367 114
spec 3364 8 492
+ 252 18
= 3370 218
+ 1499 1
= 3370 3372
= 3370 1
+ 93 202
+ 5 3375
+ 1 3376
+ 226 94
+ 1499 207
= 1 3379
= 3379 1
+ 1804 218
+ 1961 2055
= 3383 1
+ 1 3375
+ 5 3385
spec 32 3375 1811
+ 202 218
+ 5 3388
+ 243 2055
+ 17 3390
= 3391 25
= 3390 1
+ 1 2060
+ 5 252
= 3395 8
spec 1750 93 1751
refl 3394
law 3398
subst 3396 2060 3375 3397 3399
spec 1781 93 1782
subst 3393 3394 3385 3400 3401
refl 3389
law 3403
subst 3392 3388 3385 3402 3404
+ 1961 1
= 3406 1771
spec 1833 202 1834
spec 3407 218 3408
subst 3384 3389 3386 3405 3409
subst 3384 3386 3377 3387 3410
+ 1804 94
+ 1961 207
= 3413 3406
refl 3412
law 3415
subst 3414 94 218 884 3416
+ 1 207
= 3379 3418
refl 3378
law 3420
subst 3419 226 1804 1982 3421
subst 3381 3412 3382 3417 3422
subst 3381 3382 3377 3411 3423
subst 3380 3378 3377 3424 3421
+ 3375 13
+ 108 243
+ 3427 217
= 3428 1
+ 1 1804
+ 93 3430
+ 5 1961
+ 108 3432
= 3433 1
+ 93 1804
+ 1 3435
+ 108 1961
+ 5 3437
= 3438 8
spec 1896 202 1897
refl 3436
law 3441
subst 3439 3435 3376 3440 3442
spec 1712 1804 1823
subst 3434 3436 3377 3443 3444
+ 202 13
+ 93 3446
+ 243 217
+ 108 3448
= 3449 109
= 3448 1
+ 5 1499
= 3452 8
refl 1849
law 3454
subst 3453 226 1804 1982 3455
spec 1781 5 1782
subst 3451 1849 3430 3456 3457
refl 3447
law 3459
subst 3450 3446 3430 3458 3460
+ 3427 1
= 3462 1757
spec 1952 202 1953
spec 3463 13 3464
subst 3429 3447 3431 3461 3465
subst 3429 3431 3377 3445 3466
+ 3375 8
+ 3427 18
= 3469 3462
refl 3468
law 3471
subst 3470 8 13 2961 3472
+ 1 18
= 3370 3474
refl 3367
law 3476
subst 3475 2060 3375 3397 3477
subst 3374 3468 3426 3473 3478
subst 3374 3426 3377 3467 3479
subst 3374 3377 3378 3425 3480
subst 3373 94 17 3053 3481
subst 3371 226 108 3046 3482
mp 3368 3369 3483
intro 3484
mp 3366 492 3485
intro 3486
gen 3487
mp 97 492 3488
intro 3489
dne 3490
mp 3361 492 3491
intro 3492
gen 3493
mp 112 492 3494
intro 3495
dne 3496
intro 3497
intro 3498
gen 3499
gen 3500
gen 3501
gen 3502
mp 126 3356 3503
intro 3504
= 109 17
imp 3506 80
all 3507
imp 3508 80
= 206 93
imp 3510 80
all 3511
imp 3512 80
= 1710 17
spec 3511 8 492
+ 202 18
= 3516 1
= 3516 13
= 1 203
refl 207
law 3520
subst 3519 207 93 492 3521
subst 2193 93 207 3522 2195
+ 1 2055
+ 203 5
= 1 3525
= 3525 1
+ 2055 1
+ 229 5
= 3529 1
+ 5 881
spec 32 108 1811
+ 17 226
= 3533 25
refl 1711
law 3535
subst 3534 109 881 1845 3536
spec 2068 1 2069
subst 3530 1711 3531 3537 3538
subst 3530 3531 3524 3532 3539
= 3525 13
refl 1791
law 3542
subst 3541 207 2055 2073 3543
subst 3527 3528 3524 3540 3544
subst 3526 1791 3524 3545 3543
+ 108 13
+ 202 217
= 3548 1
+ 5 203
= 3550 8
refl 3418
law 3552
subst 3551 207 2055 2073 3553
spec 1820 5 1941
subst 3549 3418 3524 3554 3555
= 3516 206
refl 1710
law 3558
subst 3557 8 13 2961 3559
subst 3517 3547 3524 3556 3560
subst 3517 3524 1791 3546 3561
subst 3518 207 93 3523 3562
subst 3517 94 17 3053 3563
mp 3514 3515 3564
intro 3565
mp 3513 492 3566
intro 3567
gen 3568
mp 97 492 3569
intro 3570
dne 3571
mp 3509 492 3572
intro 3573
gen 3574
mp 97 492 3575
intro 3576
dne 3577
intro 3578
intro 3579
gen 3580
gen 3581
gen 3582
mp 107 3505 3583
intro 3584
= 2756 1
spec 87 0 492
= 410 1
subst 3588 5 1 492 2948
mp 3586 3587 3589
intro 3590
intro 3591
gen 3592
gen 3593
mp 92 3585 3594
intro 3595
spec 81 1 492
mp 3 3597 2197
intro 3598
gen 3599
mp 84 3596 3600
intro 3601
* 828 5
= 3603 1
* 1 18
* 5 828
= 3606 1
+ 3169 61
+ 3032 3070
= 3609 1
+ 67 61
+ 129 3070
+ 129 1
= 3612 3613
spec 63 1 492
spec 62 5 3615
refl 3611
law 3617
subst 3614 61 56 3616 3618
+ 1 3070
= 3609 3620
spec 62 17 3615
refl 3608
law 3623
subst 3621 3169 67 3622 3624
subst 3610 3611 74 3619 3625
* 5 94
+ 3032 56
= 3627 3628
spec 71 1 492
spec 70 17 3630
spec 3629 5 3631
subst 3607 3608 74 3626 3632
* 828 1
* 1 828
= 3634 3635
spec 63 18 492
spec 3636 1 3637
subst 3604 3605 74 3633 3638
gen 3639
gen 3640
gen 3641
mp 78 3602 3642
intro 3643
* 17 2928
* 17 158
+ 66 3646
= 3645 3647
imp 69 3648
all 3649
* 5 2754
* 5 0
+ 56 3652
= 3651 3653
ind 69
* 17 2756
= 3656 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3660 3661
* 17 0
= 1 3663
mul0 5
law 3665
refl 3652
law 3667
subst 3664 3652 0 3666 3668
refl 3659
law 3670
subst 3662 0 3652 3669 3671
= 1 3660
add0 56
law 3674
subst 3673 3659 56 3675 3671
subst 3658 3659 3653 3672 3676
= 3656 67
refl 3651
law 3679
subst 3678 2754 1 2760 3680
subst 3657 56 3653 3677 3681
mp 3654 3655 3682
* 93 2942
= 3684 1
* 17 9
s 18
* 93 3687
= 3688 1
+ 65 17
* 93 18
+ 3691 93
= 3692 1
+ 68 17
+ 186 129
+ 3695 93
= 3696 1
+ 67 17
+ 66 3698
+ 129 93
+ 186 3700
+ 186 1
= 3701 3702
* 93 6
= 1 3704
mulS 17 1
law 3706
refl 3646
law 3708
subst 3705 3646 3698 3707 3709
refl 3699
law 3711
subst 3703 3698 3646 3710 3712
+ 3695 1
+ 186 3613
= 3714 3715
+ 826 5
+ 3717 1
+ 826 8
= 3718 3719
all 3720
spec 23 66 492
spec 3721 67 3722
spec 3716 17 3723
subst 3697 3699 3647 3713 3724
= 3692 218
refl 3690
law 3727
subst 3726 65 68 492 3728
subst 3693 3694 3647 3725 3729
mulS 17 8
law 3731
subst 3689 3690 3647 3730 3732
= 3684 3177
addS 5 1
law 3735
refl 3645
law 3737
subst 3734 2928 9 3736 3738
subst 3685 3686 3647 3733 3739
intro 3740
gen 3741
mp 3650 3683 3742
gen 3743
gen 3744
mp 72 3644 3745
intro 3746
* 5 158
* 158 5
= 3748 3749
imp 62 3750
all 3751
* 1 0
= 3753 48
ind 62
= 3652 1
* 0 5
= 1 3757
spec 49 1 492
refl 48
law 3760
subst 3758 48 0 3759 3761
mul0 1
law 3763
subst 3756 0 48 3762 3764
mp 3754 3755 3765
* 17 6
= 3767 1
+ 56 5
+ 66 17
= 3770 1
+ 61 5
* 6 17
= 1 3773
spec 59 1 492
spec 58 5 3775
refl 3749
law 3777
subst 3774 3749 3772 3776 3778
= 3770 42
refl 3769
law 3781
subst 3780 56 61 492 3782
subst 3771 3772 3749 3779 3783
mulS 5 1
law 3785
subst 3768 3769 3749 3784 3786
intro 3787
gen 3788
mp 3752 3766 3789
gen 3790
mp 64 3747 3791
intro 3792
* 6 158
+ 3748 158
= 3794 3795
imp 58 3796
all 3797
* 158 0
+ 3753 0
= 3799 3800
ind 58
* 6 0
= 3803 1
+ 3652 0
= 1 3805
add0 3753
law 3807
refl 3800
law 3809
subst 3806 3800 3753 3808 3810
= 1 3652
refl 3753
law 3813
subst 3812 3753 0 3764 3814
subst 2211 3753 3800 3811 3815
mul0 158
law 3817
subst 3804 0 3800 3816 3818
mp 3801 3802 3819
* 146 6
= 3821 1
+ 55 6
* 146 5
+ 3824 146
= 3825 1
+ 57 6
+ 66 5
+ 3828 146
= 3829 1
+ 57 5
s 3831
+ 3828 17
s 3833
= 3834 1
+ 3769 1
s 3836
+ 3770 5
s 3838
= 3839 1
+ 3769 158
+ 3770 6
= 3842 2930
= 1 3767
refl 3748
law 3845
subst 3844 3748 3769 3786 3846
refl 3841
law 3848
subst 3843 3769 3748 3847 3849
= 1 3842
addS 3769 1
law 3852
subst 3851 3841 3837 3853 3849
subst 3840 3841 3795 3850 3854
= 3834 158
+ 3828 1
+ 3661 5
= 3857 3858
+ 186 5
+ 3860 1
+ 3702 5
= 3861 3862
all 3863
spec 29 56 492
spec 3864 1 3865
spec 3859 5 3866
refl 3832
law 3868
subst 3856 3831 3836 3867 3869
subst 3835 3837 3795 3855 3870
addS 57 5
law 3872
subst 3830 3832 3795 3871 3873
= 3825 2934
refl 3823
law 3876
subst 3875 55 57 492 3877
subst 3826 3827 3795 3874 3878
mulS 6 1
law 3880
subst 3822 3823 3795 3879 3881
intro 3882
gen 3883
mp 3798 3820 3884
gen 3885
mp 60 3793 3886
intro 3887
* 51 158
= 3889 158
imp 53 3890
all 3891
* 51 0
= 3893 0
ind 53
mul0 51
law 3896
mp 3894 3895 3897
* 51 6
= 3899 1
+ 52 51
+ 523 51
= 3902 1
+ 52 0
s 3904
+ 523 0
s 3906
= 3907 1
s 52
s 523
= 3910 158
refl 3909
law 3912
subst 3911 52 1 492 3913
= 3907 158
add0 52
law 3916
refl 3905
law 3918
subst 3915 3904 52 3917 3919
subst 3908 3909 158 3914 3920
addS 52 0
law 3922
subst 3903 3905 158 3921 3923
mulS 51 1
law 3925
subst 3900 3901 158 3924 3926
intro 3927
gen 3928
mp 3892 3898 3929
mp 54 3888 3930
intro 3931
* 0 158
= 3933 0
imp 49 3934
all 3935
* 0 0
= 3937 0
ind 49
mul0 0
law 3940
mp 3938 3939 3941
* 0 6
= 3943 1
+ 48 0
+ 3757 0
= 3946 1
add0 48
law 3948
subst 3947 48 0 492 3949
mulS 0 1
law 3951
subst 3944 3945 0 3950 3952
intro 3953
gen 3954
mp 3936 3942 3955
mp 50 3932 3956
intro 3957
= 94 25
= 93 17
imp 3959 3960
= 109 8
= 108 5
imp 3962 3963
all 3964
spec 40 17 492
spec 3965 5 3966
spec 3961 1 3967
= 116 1
= 1801 1
spec 14 5 2749
subst 3970 13 8 3971 492
subst 3969 42 8 3972 1988
mp 36 3968 3973
intro 3974
gen 3975
gen 3976
gen 3977
mp 47 3958 3978
intro 3979
+ 17 158
= 3981 2928
imp 3982 37
imp 38 3983
all 3984
= 2756 2754
imp 3986 85
ind 38
subst 3588 2754 1 2760 492
subst 191 2756 1 3989 2951
intro 3990
mp 3987 3988 3991
s 25
= 3993 9
inj 25 8
law 3995
s 116
= 3997 1
+ 93 6
= 3999 1
subst 4000 2928 9 3736 492
= 1 3999
addS 17 1
law 4003
refl 3981
law 4005
subst 4002 3981 3993 4004 4006
subst 3998 3981 9 4001 4007
mp 3994 3996 4008
mp 36 492 4009
intro 4010
intro 4011
gen 4012
mp 3985 3992 4013
gen 4014
gen 4015
mp 41 3980 4016
intro 4017
+ 93 18
= 4019 1
+ 828 5
= 4021 1
+ 217 1
+ 2007 1
= 4024 1708
spec 1833 17 1834
spec 4025 1 4026
= 4021 13
refl 19
law 4029
subst 4028 18 217 867 4030
subst 4022 4023 31 4027 4031
= 1 4021
= 2271 1707
spec 1793 5 1794
spec 4034 1 4035
subst 4033 19 20 4036 4030
subst 4020 19 31 4032 4037
gen 4038
gen 4039
gen 4040
mp 35 4018 4041
intro 4042
+ 17 13
+ 116 17
= 1 4045
spec 1793 1 1794
spec 1832 5 4047
refl 26
law 4049
subst 4046 26 4044 4048 4050
= 4019 94
refl 20
law 4053
subst 4052 8 13 2961 4054
subst 4020 4044 26 4051 4055
subst 4022 20 26 4056 4036
gen 4057
gen 4058
gen 4059
mp 30 4043 4060
intro 4061
+ 18 158
+ 17 2928
= 4063 4064
imp 21 4065
all 4066
+ 8 0
+ 5 2754
= 4068 4069
ind 21
+ 18 0
= 4072 1
= 18 25
= 1 2756
refl 2754
law 4076
subst 4075 2754 1 2760 4077
refl 8
law 4079
subst 4074 1 2754 4078 4080
add0 8
law 4082
subst 4073 8 4069 4081 4083
mp 4070 4071 4084
+ 828 6
= 4086 1
s 19
s 4021
= 4089 1
s 20
s 4019
= 4092 1
+ 17 9
+ 93 3687
= 4095 94
= 1 2942
subst 4097 2928 9 3736 3003
refl 4094
law 4099
subst 4096 9 2928 4098 4100
= 1 4095
addS 17 8
law 4103
subst 4102 4094 4091 4104 4100
subst 4093 4094 4064 4101 4105
= 4089 158
refl 4088
law 4108
subst 4107 19 20 492 4109
subst 4090 4091 4064 4106 4110
addS 18 1
law 4112
subst 4087 4088 4064 4111 4113
intro 4114
gen 4115
mp 4067 4085 4116
gen 4117
gen 4118
mp 24 4062 4119
intro 4120
+ 158 5
= 2928 4122
imp 14 4123
all 4124
= 2754 2
ind 14
+ 0 5
= 1 4128
refl 2
law 4130
subst 4129 2 1 2197 4131
subst 3586 1 2 4132 2760
mp 4126 4127 4133
= 3687 1
s 13
+ 6 17
= 1 4137
spec 11 1 492
spec 10 5 4139
refl 4122
law 4141
subst 4138 4122 4136 4140 4142
= 3687 158
refl 9
law 4145
subst 4144 8 13 492 4146
subst 4135 4136 4122 4143 4147
subst 2943 9 4122 4148 3736
intro 4149
gen 4150
mp 4125 4134 4151
gen 4152
mp 16 4121 4153
intro 4154
+ 6 158
s 2928
= 4156 4157
imp 10 4158
all 4159
+ 158 0
= 4161 2755
ind 10
+ 6 0
= 4164 1
subst 2852 1 2754 4078 2875
add0 158
law 4167
subst 4165 158 2755 4166 4168
mp 4162 4163 4169
+ 146 6
= 4171 1
s 7
s 2944
= 4174 1
s 9
s 3687
= 4177 158
refl 4176
law 4179
subst 4178 9 2928 4098 4180
= 4174 158
refl 4173
law 4183
subst 4182 7 9 492 4184
subst 4175 4176 4157 4181 4185
addS 6 1
law 4187
subst 4172 4173 4157 4186 4188
intro 4189
gen 4190
mp 4160 4170 4191
gen 4192
mp 12 4155 4193
intro 4194
+ 0 158
= 4196 158
imp 3 4197
all 4198
+ 0 0
= 4200 0
ind 3
mp 4201 4202 2415
+ 0 6
= 4204 1
s 2
s 4128
= 4207 158
refl 4206
law 4209
subst 4208 2 1 492 4210
addS 0 1
law 4212
subst 4205 4206 158 4211 4213
intro 4214
gen 4215
mp 4199 4203 4216
mp 4 4195 4217"
run_cmd TranslationClassReplayMeta.Checked.install ``target ``certificate `TranslationClassReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ TranslationClassReplayKernel.Derives .pa [] target :=
  (TranslationClassReplayKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : TranslationClassReplayKernel.Env) : TranslationClassReplayKernel.Holds ρ target :=
  TranslationClassReplayKernel.accept_sound verified ρ
theorem paConsistent : ¬ TranslationClassReplayKernel.Derives .pa [] .bot := TranslationClassReplayKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((n13 * n14) = 0) → (((n17 * n18) = 0) → ((((n3 + n2) + n14) = ((n4 + n1) + n13)) → (((((n3 + n5) + (n2 + n6)) + n18) = (((n4 + n6) + (n1 + n5)) + n17)) → (((n15 * n16) = 0) → (((n19 * n20) = 0) → ((((n9 + n8) + n16) = ((n10 + n7) + n15)) → (((((n9 + n11) + (n8 + n12)) + n20) = (((n10 + n12) + (n7 + n11)) + n19)) → ((((((((n14 = 0) → False) → (n16 = 0)) → ((((((n14 = 0) → False) → ((∀ n21 : Nat, ((((((Nat.succ 0) * n14) * n14) + n21) = ((n0 * n15) * n15)) → False)) → False)) → ((((n16 = 0) → False) → ((∀ n21 : Nat, (((((n0 * n16) * n16) + n21) = (((Nat.succ 0) * n13) * n13)) → False)) → False)) → False)) → False) → False)) → False) → (((((n18 = 0) → False) → (n20 = 0)) → ((((((n18 = 0) → False) → ((∀ n21 : Nat, ((((((Nat.succ 0) * n18) * n18) + n21) = ((n0 * n19) * n19)) → False)) → False)) → ((((n20 = 0) → False) → ((∀ n21 : Nat, (((((n0 * n20) * n20) + n21) = (((Nat.succ 0) * n17) * n17)) → False)) → False)) → False)) → False) → False)) → False)) → (((((((n18 = 0) → False) → (n20 = 0)) → ((((((n18 = 0) → False) → ((∀ n21 : Nat, ((((((Nat.succ 0) * n18) * n18) + n21) = ((n0 * n19) * n19)) → False)) → False)) → ((((n20 = 0) → False) → ((∀ n21 : Nat, (((((n0 * n20) * n20) + n21) = (((Nat.succ 0) * n17) * n17)) → False)) → False)) → False)) → False) → False)) → False) → (((((n14 = 0) → False) → (n16 = 0)) → ((((((n14 = 0) → False) → ((∀ n21 : Nat, ((((((Nat.succ 0) * n14) * n14) + n21) = ((n0 * n15) * n15)) → False)) → False)) → ((((n16 = 0) → False) → ((∀ n21 : Nat, (((((n0 * n16) * n16) + n21) = (((Nat.succ 0) * n13) * n13)) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False)))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → ((((n1 + 0) + n6) = ((n2 + 0) + n5)) → ((((n3 + 0) + n8) = ((n4 + 0) + n7)) → ((((((((n2 = 0) → False) → (n4 = 0)) → ((((((n2 = 0) → False) → ((∀ n9 : Nat, ((((((Nat.succ 0) * n2) * n2) + n9) = ((n0 * n3) * n3)) → False)) → False)) → ((((n4 = 0) → False) → ((∀ n9 : Nat, (((((n0 * n4) * n4) + n9) = (((Nat.succ 0) * n1) * n1)) → False)) → False)) → False)) → False) → False)) → False) → (((((n6 = 0) → False) → (n8 = 0)) → ((((((n6 = 0) → False) → ((∀ n9 : Nat, ((((((Nat.succ 0) * n6) * n6) + n9) = ((n0 * n7) * n7)) → False)) → False)) → ((((n8 = 0) → False) → ((∀ n9 : Nat, (((((n0 * n8) * n8) + n9) = (((Nat.succ 0) * n5) * n5)) → False)) → False)) → False)) → False) → False)) → False)) → (((((((n6 = 0) → False) → (n8 = 0)) → ((((((n6 = 0) → False) → ((∀ n9 : Nat, ((((((Nat.succ 0) * n6) * n6) + n9) = ((n0 * n7) * n7)) → False)) → False)) → ((((n8 = 0) → False) → ((∀ n9 : Nat, (((((n0 * n8) * n8) + n9) = (((Nat.succ 0) * n5) * n5)) → False)) → False)) → False)) → False) → False)) → False) → (((((n2 = 0) → False) → (n4 = 0)) → ((((((n2 = 0) → False) → ((∀ n9 : Nat, ((((((Nat.succ 0) * n2) * n2) + n9) = ((n0 * n3) * n3)) → False)) → False)) → ((((n4 = 0) → False) → ((∀ n9 : Nat, (((((n0 * n4) * n4) + n9) = (((Nat.succ 0) * n1) * n1)) → False)) → False)) → False)) → False) → False)) → False)) → False)) → False)))))))))))))))) → False)) → False) :=
  TranslationClassReplayKernel.export_negative verified TranslationClassReplayKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((n13 * n14) = 0) → (((n17 * n18) = 0) → ((((n3 + n2) + n14) = ((n4 + n1) + n13)) → (((((n3 + n5) + (n2 + n6)) + n18) = (((n4 + n6) + (n1 + n5)) + n17)) → (((n15 * n16) = 0) → (((n19 * n20) = 0) → ((((n9 + n8) + n16) = ((n10 + n7) + n15)) → (((((n9 + n11) + (n8 + n12)) + n20) = (((n10 + n12) + (n7 + n11)) + n19)) → ((((((n14 = 0) → False) → (n16 = 0)) ∧ ((((n14 = 0) → False) → (∃ n21 : Nat, (((((Nat.succ 0) * n14) * n14) + n21) = ((n0 * n15) * n15)))) ∧ (((n16 = 0) → False) → (∃ n21 : Nat, ((((n0 * n16) * n16) + n21) = (((Nat.succ 0) * n13) * n13)))))) → ((((n18 = 0) → False) → (n20 = 0)) ∧ ((((n18 = 0) → False) → (∃ n21 : Nat, (((((Nat.succ 0) * n18) * n18) + n21) = ((n0 * n19) * n19)))) ∧ (((n20 = 0) → False) → (∃ n21 : Nat, ((((n0 * n20) * n20) + n21) = (((Nat.succ 0) * n17) * n17))))))) ∧ (((((n18 = 0) → False) → (n20 = 0)) ∧ ((((n18 = 0) → False) → (∃ n21 : Nat, (((((Nat.succ 0) * n18) * n18) + n21) = ((n0 * n19) * n19)))) ∧ (((n20 = 0) → False) → (∃ n21 : Nat, ((((n0 * n20) * n20) + n21) = (((Nat.succ 0) * n17) * n17)))))) → ((((n14 = 0) → False) → (n16 = 0)) ∧ ((((n14 = 0) → False) → (∃ n21 : Nat, (((((Nat.succ 0) * n14) * n14) + n21) = ((n0 * n15) * n15)))) ∧ (((n16 = 0) → False) → (∃ n21 : Nat, ((((n0 * n16) * n16) + n21) = (((Nat.succ 0) * n13) * n13))))))))))))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → ((((n1 + 0) + n6) = ((n2 + 0) + n5)) → ((((n3 + 0) + n8) = ((n4 + 0) + n7)) → ((((((n2 = 0) → False) → (n4 = 0)) ∧ ((((n2 = 0) → False) → (∃ n9 : Nat, (((((Nat.succ 0) * n2) * n2) + n9) = ((n0 * n3) * n3)))) ∧ (((n4 = 0) → False) → (∃ n9 : Nat, ((((n0 * n4) * n4) + n9) = (((Nat.succ 0) * n1) * n1)))))) → ((((n6 = 0) → False) → (n8 = 0)) ∧ ((((n6 = 0) → False) → (∃ n9 : Nat, (((((Nat.succ 0) * n6) * n6) + n9) = ((n0 * n7) * n7)))) ∧ (((n8 = 0) → False) → (∃ n9 : Nat, ((((n0 * n8) * n8) + n9) = (((Nat.succ 0) * n5) * n5))))))) ∧ (((((n6 = 0) → False) → (n8 = 0)) ∧ ((((n6 = 0) → False) → (∃ n9 : Nat, (((((Nat.succ 0) * n6) * n6) + n9) = ((n0 * n7) * n7)))) ∧ (((n8 = 0) → False) → (∃ n9 : Nat, ((((n0 * n8) * n8) + n9) = (((Nat.succ 0) * n5) * n5)))))) → ((((n2 = 0) → False) → (n4 = 0)) ∧ ((((n2 = 0) → False) → (∃ n9 : Nat, (((((Nat.succ 0) * n2) * n2) + n9) = ((n0 * n3) * n3)))) ∧ (((n4 = 0) → False) → (∃ n9 : Nat, ((((n0 * n4) * n4) + n9) = (((Nat.succ 0) * n1) * n1)))))))))))))))))))))))) :=
  TranslationClassReplayKernel.export_correct verified TranslationClassReplayKernel.emptyEnv em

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
end TranslationClassReplay
