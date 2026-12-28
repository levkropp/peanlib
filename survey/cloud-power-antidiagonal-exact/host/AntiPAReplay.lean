-- Self-contained AntiPA certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace AntiPA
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

end AntiPA



namespace AntiPA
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

end AntiPA



namespace AntiPA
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

end AntiPA



namespace AntiPA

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

end AntiPA



namespace AntiPA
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

end AntiPA



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace AntiPA.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``AntiPA.Term.var
  | "z" => some ``AntiPA.Term.zero
  | "s" => some ``AntiPA.Term.succ
  | "+" => some ``AntiPA.Term.add
  | "*" => some ``AntiPA.Term.mul
  | "bot" => some ``AntiPA.Form.bot
  | "=" => some ``AntiPA.Form.eq
  | "in" => some ``AntiPA.Form.mem
  | "imp" => some ``AntiPA.Form.imp
  | "all" => some ``AntiPA.Form.allN
  | "allS" => some ``AntiPA.Form.allS
  | "refl" => some ``AntiPA.Law.refl
  | "inj" => some ``AntiPA.Law.injective
  | "nz" => some ``AntiPA.Law.nonzero
  | "add0" => some ``AntiPA.Law.addZero
  | "addS" => some ``AntiPA.Law.addSucc
  | "mul0" => some ``AntiPA.Law.mulZero
  | "mulS" => some ``AntiPA.Law.mulSucc
  | "?" => some ``AntiPA.Proof.hole
  | "hyp" => some ``AntiPA.Proof.hyp
  | "law" => some ``AntiPA.Proof.law
  | "intro" => some ``AntiPA.Proof.intro
  | "mp" => some ``AntiPA.Proof.app
  | "dne" => some ``AntiPA.Proof.dne
  | "gen" => some ``AntiPA.Proof.genN
  | "genS" => some ``AntiPA.Proof.genS
  | "spec" => some ``AntiPA.Proof.specN
  | "specS" => some ``AntiPA.Proof.specS
  | "subst" => some ``AntiPA.Proof.subst
  | "ind" => some ``AntiPA.Proof.ind
  | "comp" => some ``AntiPA.Proof.comp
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

end AntiPA.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace AntiPA.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end AntiPA.ReplayBlock


namespace AntiPAReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : AntiPA.Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n3
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
+ 0 2
= 11 4
imp 12 7
all 13
imp 14 7
v n1
+ 16 2
= 17 0
imp 15 18
+ 4 2
= 20 0
imp 21 7
all 22
imp 23 7
z
= 2 25
imp 24 26
imp 27 7
imp 19 28
imp 29 7
imp 30 7
imp 10 31
imp 32 7
imp 33 18
imp 18 33
imp 35 7
imp 34 36
imp 37 7
all 38
all 39
all 40"
noncomputable def certificate : AntiPA.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
+ 119 0
= 130 21
imp 131 83
all 132
imp 133 83
imp 134 101
all 135
all 136
all 137
s 20
+ 139 0
= 140 9
imp 141 83
all 142
imp 143 83
imp 92 144
all 145
all 146
= 10 8
imp 148 83
all 149
imp 150 83
imp 151 83
all 152
= 0 1
imp 154 83
s 0
= 8 156
imp 157 83
all 158
imp 159 83
imp 155 160
all 161
imp 92 83
= 11 20
imp 164 83
all 165
imp 166 83
imp 163 167
all 168
all 169
imp 88 83
= 140 8
imp 172 83
all 173
imp 174 83
imp 171 175
imp 92 176
all 177
all 178
imp 167 88
imp 92 180
all 181
all 182
= 28 96
imp 184 83
all 185
imp 186 83
imp 187 164
imp 101 154
imp 189 83
imp 188 190
imp 191 83
imp 192 188
all 193
all 194
all 195
imp 144 92
all 197
all 198
= 10 20
imp 200 83
all 201
imp 202 83
imp 163 203
all 204
all 205
imp 175 83
imp 207 167
all 208
all 209
= 96 8
= 20 0
+ 96 20
= 213 11
imp 212 214
imp 211 215
all 216
all 217
all 218
all 219
+ 54 0
= 156 221
all 222
* 1 20
+ 224 0
= 8 225
imp 88 226
all 227
all 228
all 229
v n6
v n5
+ 231 232
= 233 20
+ 111 96
= 235 8
* 231 0
+ 237 111
* 232 0
+ 239 96
+ 238 240
+ 70 8
= 241 242
imp 236 243
imp 234 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
imp 164 189
all 253
all 254
all 255
s 96
= 140 257
imp 258 83
all 259
imp 260 83
imp 192 83
imp 261 262
imp 263 83
imp 164 264
imp 264 164
hyp
= 97 111
imp 268 83
all 269
imp 270 83
imp 271 184
imp 116 154
imp 273 83
imp 272 274
imp 275 83
imp 276 272
= 28 232
imp 278 83
all 279
imp 280 83
= 11 111
imp 281 282
+ 232 0
= 284 20
imp 285 83
all 286
imp 287 83
imp 288 154
imp 289 83
imp 283 290
imp 291 83
imp 292 283
all 293
spec 195 20 267
spec 294 8 295
spec 277 0 296
mp 192 297 267
+ 257 0
= 299 9
imp 300 83
all 301
imp 302 83
imp 303 105
spec 198 8 267
spec 304 20 305
mp 261 306 267
mp 187 298 307
intro 308
mp 192 267 267
intro 310
intro 311
mp 263 267 312
intro 313
dne 314
mp 192 309 315
intro 316
mp 261 267 267
intro 318
intro 319
mp 263 267 320
intro 321
dne 322
mp 261 317 323
intro 324
mp 264 325 267
intro 326
mp 266 267 327
imp 105 303
spec 146 8 267
spec 329 20 330
spec 185 0 267
mp 164 332 267
intro 333
mp 187 331 334
mp 261 267 335
intro 267
mp 188 267 337
imp 184 273
imp 282 289
all 340
spec 255 20 267
spec 341 8 342
spec 339 0 343
mp 164 344 267
mp 101 345 267
intro 346
mp 189 338 347
intro 348
mp 192 336 349
intro 350
intro 351
mp 265 328 352
intro 353
gen 354
gen 355
gen 356
intro 357
= 11 1
imp 359 83
all 360
imp 361 83
spec 182 0 267
spec 181 1 363
= 221 8
imp 365 83
all 366
imp 367 83
imp 368 83
imp 369 362
spec 209 1 267
spec 370 0 371
+ 213 8
s 373
+ 374 0
= 375 373
imp 376 83
all 377
imp 378 83
spec 152 22 267
+ 21 96
+ 381 54
+ 382 0
= 383 373
imp 384 83
all 385
imp 386 83
= 375 382
imp 388 83
all 389
imp 390 83
+ 235 20
s 392
+ 393 0
+ 213 111
+ 395 54
= 394 396
imp 397 83
all 398
imp 399 83
+ 396 0
= 401 8
imp 402 83
all 403
imp 404 83
= 394 8
imp 406 83
all 407
imp 408 83
imp 405 409
imp 400 410
+ 232 111
+ 412 96
s 413
+ 414 0
= 415 20
imp 416 83
all 417
imp 418 83
= 415 8
imp 420 83
all 421
imp 422 83
imp 92 423
imp 419 424
all 425
+ 11 20
+ 427 54
s 22
spec 109 429 267
spec 426 428 430
spec 411 22 431
+ 429 1
= 433 428
spec 389 1 267
+ 374 1
= 436 0
* 54 8
* 54 20
+ 439 54
+ 438 440
+ 55 441
= 0 382
= 382 0
+ 439 1
+ 438 445
+ 55 446
* 1 8
+ 224 54
+ 448 449
+ 51 450
+ 447 451
+ 446 450
= 453 441
+ 54 1
= 455 54
* 54 96
+ 457 1
+ 439 458
* 1 96
+ 460 54
+ 224 461
+ 459 462
+ 457 54
+ 439 464
= 463 465
+ 55 459
+ 51 462
+ 467 468
+ 55 465
= 469 470
imp 466 471
imp 456 472
* 54 111
+ 474 1
+ 457 475
* 1 111
+ 477 54
+ 460 478
+ 476 479
= 480 8
+ 55 476
+ 51 479
+ 482 483
+ 55 8
= 484 485
imp 481 486
imp 456 487
all 488
= 455 20
* 54 232
+ 491 1
+ 474 492
* 1 232
+ 494 54
+ 477 495
+ 493 496
= 497 8
+ 55 493
+ 51 496
+ 499 500
= 501 242
imp 498 502
imp 490 503
all 504
all 505
* 54 231
+ 507 1
+ 491 508
+ 509 96
= 510 8
+ 55 509
+ 51 96
+ 512 513
= 514 242
imp 511 515
imp 490 516
all 517
all 518
all 519
+ 55 111
+ 521 513
= 522 242
imp 236 523
imp 490 524
all 525
all 526
all 527
all 528
+ 54 232
= 530 20
+ 521 240
= 532 242
imp 236 533
imp 531 534
all 535
all 536
all 537
all 538
all 539
spec 251 54 267
spec 540 1 541
spec 529 446 542
spec 520 450 543
spec 506 54 544
spec 489 441 545
spec 473 0 546
spec 3 54 267
mp 456 547 548
+ 445 449
= 550 440
+ 458 461
= 552 464
+ 55 458
+ 51 461
+ 554 555
+ 55 464
= 556 557
imp 553 558
imp 456 559
+ 475 478
= 561 8
+ 55 475
+ 51 478
+ 563 564
= 565 485
imp 562 566
imp 456 567
all 568
+ 492 495
= 570 8
+ 55 492
+ 51 495
+ 572 573
= 574 242
imp 571 575
imp 490 576
all 577
all 578
+ 508 96
= 580 8
+ 55 508
+ 582 513
= 583 242
imp 581 584
imp 490 585
all 586
all 587
all 588
spec 529 445 542
spec 589 449 590
spec 579 54 591
spec 569 440 592
spec 560 8 593
mp 456 594 548
+ 1 54
= 596 54
+ 55 1
+ 51 54
+ 598 599
+ 55 54
= 600 601
imp 597 602
imp 456 603
= 596 8
= 600 485
imp 605 606
imp 456 607
all 608
= 600 242
imp 605 610
imp 490 611
all 612
all 613
+ 1 96
= 615 8
+ 598 513
= 617 242
imp 616 618
imp 490 619
all 620
all 621
all 622
spec 529 1 542
spec 623 54 624
spec 614 54 625
spec 609 54 626
spec 604 20 627
mp 456 628 548
spec 6 54 267
mp 597 629 630
mp 551 595 631
mp 454 549 632
= 54 451
= 427 447
+ 438 459
= 381 636
= 54 0
+ 636 0
= 382 639
imp 638 640
imp 637 641
= 395 8
= 396 11
imp 638 644
imp 643 645
all 646
+ 235 232
= 648 8
+ 648 20
= 650 11
imp 212 651
imp 649 652
all 653
all 654
spec 219 427 267
spec 655 54 656
spec 647 447 657
spec 642 451 658
= 381 0
+ 224 1
+ 438 661
+ 55 662
+ 448 445
+ 51 664
+ 663 665
+ 662 664
= 667 446
+ 460 1
+ 439 669
+ 224 458
+ 670 671
= 672 459
+ 55 670
+ 51 671
+ 674 675
= 676 467
imp 673 677
imp 456 678
+ 477 1
+ 457 680
+ 460 475
+ 681 682
= 683 8
+ 55 681
+ 51 682
+ 685 686
= 687 485
imp 684 688
imp 456 689
all 690
+ 494 1
+ 474 692
+ 477 492
+ 693 694
= 695 8
+ 55 693
+ 51 694
+ 697 698
= 699 242
imp 696 700
imp 490 701
all 702
all 703
* 1 231
+ 705 1
+ 491 706
+ 707 96
= 708 8
+ 55 707
+ 710 513
= 711 242
imp 709 712
imp 490 713
all 714
all 715
all 716
spec 529 662 542
spec 717 664 718
spec 704 54 719
spec 691 446 720
spec 679 0 721
mp 456 722 548
+ 661 445
= 724 445
+ 669 458
= 726 458
+ 55 669
+ 51 458
+ 728 729
= 730 554
imp 727 731
imp 456 732
+ 680 475
= 734 8
+ 55 680
+ 51 475
+ 736 737
= 738 485
imp 735 739
imp 456 740
all 741
+ 692 492
= 743 8
+ 55 692
+ 51 492
+ 745 746
= 747 242
imp 744 748
imp 490 749
all 750
all 751
+ 706 96
= 753 8
+ 55 706
+ 755 513
= 756 242
imp 754 757
imp 490 758
all 759
all 760
all 761
spec 529 661 542
spec 762 445 763
spec 752 54 764
spec 742 445 765
spec 733 8 766
mp 456 767 548
+ 1 1
= 769 1
+ 51 1
+ 771 598
= 772 598
imp 770 773
imp 597 774
= 769 8
= 772 485
imp 776 777
imp 597 778
all 779
= 596 20
= 772 242
imp 776 782
imp 781 783
all 784
all 785
+ 55 96
+ 771 787
= 788 242
imp 616 789
imp 781 790
all 791
all 792
all 793
+ 51 111
+ 795 787
= 796 242
imp 236 797
imp 781 798
all 799
all 800
all 801
all 802
+ 1 232
= 804 20
+ 795 240
= 806 242
imp 236 807
imp 805 808
all 809
all 810
all 811
all 812
all 813
spec 251 1 267
spec 814 54 815
spec 803 1 816
spec 794 1 817
spec 786 54 818
spec 780 1 819
spec 775 20 820
mp 597 821 630
spec 3 1 267
mp 770 822 823
mp 725 768 824
mp 668 723 825
= 20 665
= 11 663
+ 438 670
= 21 829
= 96 0
+ 829 0
= 381 832
imp 831 833
imp 830 834
= 213 8
= 111 0
= 395 11
imp 837 838
imp 836 839
all 840
= 392 11
imp 212 842
imp 236 843
all 844
all 845
spec 219 11 267
spec 846 20 847
spec 841 663 848
spec 835 665 849
= 21 0
+ 51 662
+ 448 661
+ 55 853
+ 852 854
+ 662 853
= 856 662
+ 224 669
+ 670 858
= 859 670
+ 51 670
+ 55 858
+ 861 862
= 863 674
imp 860 864
imp 597 865
+ 460 680
+ 681 867
= 868 8
+ 51 681
+ 55 867
+ 870 871
= 872 485
imp 869 873
imp 597 874
all 875
+ 477 692
+ 693 877
= 878 8
+ 51 693
+ 55 877
+ 880 881
= 882 242
imp 879 883
imp 781 884
all 885
all 886
+ 51 707
+ 888 787
= 889 242
imp 709 890
imp 781 891
all 892
all 893
all 894
spec 803 662 816
spec 895 853 896
spec 887 54 897
spec 876 662 898
spec 866 0 899
mp 597 900 630
+ 661 661
= 902 661
+ 669 669
= 904 669
+ 51 669
+ 728 906
= 907 728
imp 905 908
imp 456 909
+ 680 680
= 911 8
+ 51 680
+ 736 913
= 914 485
imp 912 915
imp 456 916
all 917
+ 692 692
= 919 8
+ 51 692
+ 745 921
= 922 242
imp 920 923
imp 490 924
all 925
all 926
spec 762 661 763
spec 927 54 928
spec 918 661 929
spec 910 8 930
mp 456 931 548
+ 771 771
= 933 771
imp 770 934
imp 770 935
+ 51 8
= 933 937
imp 776 938
imp 770 939
all 940
= 769 20
= 933 242
imp 776 943
imp 942 944
all 945
all 946
+ 771 513
= 948 242
imp 616 949
imp 942 950
all 951
all 952
all 953
+ 795 513
= 955 242
imp 236 956
imp 942 957
all 958
all 959
all 960
all 961
spec 814 1 815
spec 962 1 963
spec 954 1 964
spec 947 1 965
spec 941 1 966
spec 936 20 967
mp 770 968 823
mp 770 969 823
mp 903 932 970
mp 857 901 971
= 0 854
= 8 852
+ 448 670
= 20 975
+ 975 0
= 21 977
imp 88 978
imp 976 979
= 111 8
= 117 11
imp 212 982
imp 981 983
all 984
all 985
spec 219 8 267
spec 986 0 987
spec 217 852 988
spec 980 854 989
= 0 975
= 975 0
+ 1 8
spec 6 8 267
+ 1 662
+ 1 670
= 996 5
= 670 0
+ 8 1
add0 8
law 1000
+ 8 661
+ 20 669
= 1003 28
= 669 0
add0 1
law 1006
= 669 2
spec 52 20 267
refl 661
law 1010
subst 1008 224 1 1009 1011
subst 1005 769 1 1007 1012
refl 1002
law 1014
subst 1004 661 1 1013 1015
+ 0 669
= 670 1017
spec 56 8 267
refl 662
law 1020
subst 1018 438 8 1019 1021
subst 998 1002 999 1016 1022
subst 998 999 8 1001 1023
refl 995
law 1025
subst 997 662 8 1024 1026
+ 0 670
= 975 1028
spec 52 0 267
refl 852
law 1031
subst 1029 51 1 1030 1032
subst 992 995 993 1027 1033
subst 992 993 8 994 1034
subst 991 852 8 1035 1032
mp 974 990 1036
+ 438 858
= 0 1038
= 1038 0
add0 0
law 1041
+ 0 853
+ 8 858
= 1044 11
= 858 0
+ 1 661
+ 1 669
= 1048 5
refl 1047
law 1050
subst 1049 661 1 1013 1051
= 858 1017
spec 52 8 267
refl 853
law 1055
subst 1053 448 1 1054 1056
subst 1046 1047 769 1052 1057
subst 1046 769 1 1007 1058
refl 1043
law 1060
subst 1045 853 1 1059 1061
+ 0 858
= 1038 1063
spec 56 0 267
refl 854
law 1066
subst 1064 55 0 1065 1067
subst 1040 1043 2 1062 1068
subst 1040 2 0 1042 1069
subst 1039 854 0 1070 1067
mp 973 1037 1071
subst 851 855 663 972 1072
mp 828 850 1073
+ 448 671
= 0 1075
= 1075 0
+ 1 20
spec 6 20 267
+ 1 664
+ 1 671
= 1081 5
= 671 0
+ 1 445
+ 1 458
= 1085 5
= 458 0
+ 20 1
add0 20
law 1089
= 458 2
spec 56 20 267
refl 445
law 1093
subst 1091 439 20 1092 1094
subst 1087 1088 20 1090 1095
refl 1084
law 1097
subst 1086 445 20 1096 1098
+ 0 458
= 671 1100
refl 664
law 1102
subst 1101 448 1 1054 1103
subst 1083 1084 1078 1099 1104
subst 1083 1078 20 1079 1105
refl 1080
law 1107
subst 1082 664 20 1106 1108
+ 0 671
= 1075 1110
refl 665
law 1112
subst 1111 51 1 1030 1113
subst 1077 1080 1078 1109 1114
subst 1077 1078 20 1079 1115
subst 1076 665 20 1116 1113
mp 827 1074 1117
subst 660 666 447 826 1118
mp 635 659 1119
= 455 0
+ 51 853
+ 451 1122
+ 450 853
= 1124 450
+ 462 858
= 1126 462
+ 51 858
+ 468 1128
= 1129 468
imp 1127 1130
imp 770 1131
+ 479 867
= 1133 8
+ 51 867
+ 483 1135
= 1136 937
imp 1134 1137
imp 770 1138
all 1139
+ 496 877
= 1141 8
+ 51 877
+ 500 1143
= 1144 242
imp 1142 1145
imp 942 1146
all 1147
all 1148
+ 705 54
+ 494 1150
+ 1151 96
= 1152 8
+ 51 1151
+ 1154 513
= 1155 242
imp 1153 1156
imp 942 1157
all 1158
all 1159
all 1160
spec 962 450 963
spec 1161 853 1162
spec 1149 1 1163
spec 1140 450 1164
spec 1132 0 1165
mp 770 1166 823
+ 449 661
= 1168 449
+ 461 669
= 1170 461
+ 555 906
= 1172 555
imp 1171 1173
imp 770 1174
+ 478 680
= 1176 8
+ 564 913
= 1178 937
imp 1177 1179
imp 770 1180
all 1181
+ 495 692
= 1183 8
+ 573 921
= 1185 242
imp 1184 1186
imp 942 1187
all 1188
all 1189
+ 1150 96
= 1191 8
+ 51 1150
+ 1193 513
= 1194 242
imp 1192 1195
imp 942 1196
all 1197
all 1198
all 1199
spec 962 449 963
spec 1200 661 1201
spec 1190 1 1202
spec 1182 449 1203
spec 1175 8 1204
mp 770 1205 823
+ 599 771
= 1207 599
imp 456 1208
imp 770 1209
= 455 8
= 1207 937
imp 1211 1212
imp 770 1213
all 1214
= 1207 242
imp 1211 1216
imp 942 1217
all 1218
all 1219
+ 54 96
= 1221 8
+ 599 513
= 1223 242
imp 1222 1224
imp 942 1225
all 1226
all 1227
all 1228
spec 962 54 963
spec 1229 1 1230
spec 1220 1 1231
spec 1215 54 1232
spec 1210 20 1233
mp 770 1234 823
mp 456 1235 548
mp 1169 1206 1236
mp 1125 1167 1237
= 1 1122
+ 448 462
= 54 1240
= 1 0
+ 1240 0
= 455 1243
imp 1242 1244
imp 1241 1245
= 54 8
= 455 11
imp 1242 1248
imp 1247 1249
all 1250
+ 54 20
= 1252 11
imp 212 1253
imp 1247 1254
all 1255
all 1256
spec 219 54 267
spec 1257 1 1258
spec 1251 451 1259
spec 1246 1122 1260
= 54 450
+ 448 0
= 54 1263
imp 638 1264
spec 229 0 267
spec 228 54 1266
spec 1265 450 1267
= 54 449
= 54 225
imp 638 1270
+ 460 0
= 8 1272
imp 88 1273
all 1274
spec 229 8 267
spec 1275 54 1276
spec 1271 449 1277
= 54 54
= 54 1272
imp 638 1280
+ 477 0
= 8 1282
imp 88 1283
all 1284
spec 229 20 267
spec 1285 54 1286
spec 1281 54 1287
refl 54
law 1289
mp 1279 1288 1290
mp 1269 1278 1291
mp 1262 1268 1292
mp 634 1261 1293
= 1 853
= 1 1263
imp 1242 1296
spec 228 1 1266
spec 1297 853 1298
= 1 661
= 1 225
imp 1242 1301
spec 1275 1 1276
spec 1302 661 1303
= 1 1
= 1 1272
imp 1242 1306
spec 1285 1 1286
spec 1307 1 1308
refl 1
law 1310
mp 1305 1309 1311
mp 1300 1304 1312
mp 1295 1299 1313
mp 1239 1294 1314
subst 1121 1123 451 1238 1315
spec 222 1 267
subst 638 455 451 1316 1317
mp 634 1120 1318
subst 444 452 442 633 1319
refl 428
law 1321
subst 443 428 442 1320 1322
+ 442 1122
+ 441 853
= 1325 441
+ 465 858
= 1327 465
+ 470 1128
= 1329 470
imp 1328 1330
imp 456 1331
+ 474 54
+ 457 1333
+ 1334 867
= 1335 8
+ 55 1334
+ 1337 1135
= 1338 485
imp 1336 1339
imp 456 1340
all 1341
+ 491 54
+ 474 1343
+ 1344 877
= 1345 8
+ 55 1344
+ 1347 1143
= 1348 242
imp 1346 1349
imp 490 1350
all 1351
all 1352
+ 507 54
+ 491 1354
+ 1355 96
= 1356 8
+ 55 1355
+ 1358 513
= 1359 242
imp 1357 1360
imp 490 1361
all 1362
all 1363
all 1364
spec 529 441 542
spec 1365 853 1366
spec 1353 54 1367
spec 1342 441 1368
spec 1332 0 1369
mp 456 1370 548
+ 440 661
= 1372 440
+ 464 669
= 1374 464
+ 557 906
= 1376 557
imp 1375 1377
imp 456 1378
+ 1333 680
= 1380 8
+ 55 1333
+ 1382 913
= 1383 485
imp 1381 1384
imp 456 1385
all 1386
+ 1343 692
= 1388 8
+ 55 1343
+ 1390 921
= 1391 242
imp 1389 1392
imp 490 1393
all 1394
all 1395
+ 1354 96
= 1397 8
+ 55 1354
+ 1399 513
= 1400 242
imp 1398 1401
imp 490 1402
all 1403
all 1404
all 1405
spec 529 440 542
spec 1406 661 1407
spec 1396 54 1408
spec 1387 440 1409
spec 1379 8 1410
mp 456 1411 548
+ 601 771
= 1413 601
imp 456 1414
imp 456 1415
= 1413 485
imp 1211 1417
imp 456 1418
all 1419
= 1413 242
imp 1211 1421
imp 490 1422
all 1423
all 1424
+ 601 513
= 1426 242
imp 1222 1427
imp 490 1428
all 1429
all 1430
all 1431
spec 529 54 542
spec 1432 1 1433
spec 1425 54 1434
spec 1420 54 1435
spec 1416 20 1436
mp 456 1437 548
mp 456 1438 548
mp 1373 1412 1439
mp 1326 1371 1440
= 429 442
+ 438 465
= 374 1443
+ 1443 0
= 436 1445
imp 1242 1446
imp 1444 1447
= 393 8
+ 393 1
= 1450 11
imp 1242 1451
imp 1449 1452
all 1453
= 414 8
+ 414 20
= 1456 11
imp 212 1457
imp 1455 1458
all 1459
all 1460
spec 219 429 267
spec 1461 1 1462
spec 1454 442 1463
spec 1448 1122 1464
= 374 0
+ 54 22
+ 54 373
= 1468 0
+ 451 447
+ 450 446
= 1471 441
+ 462 459
= 1473 465
+ 468 467
= 1475 470
imp 1474 1476
imp 597 1477
+ 479 476
= 1479 8
+ 483 482
= 1481 485
imp 1480 1482
imp 597 1483
all 1484
+ 496 493
= 1486 8
+ 500 499
= 1488 242
imp 1487 1489
imp 781 1490
all 1491
all 1492
+ 1154 787
= 1494 242
imp 1153 1495
imp 781 1496
all 1497
all 1498
all 1499
spec 803 450 816
spec 1500 446 1501
spec 1493 54 1502
spec 1485 441 1503
spec 1478 0 1504
mp 597 1505 630
+ 449 445
= 1507 440
+ 461 458
= 1509 464
+ 555 554
= 1511 557
imp 1510 1512
imp 597 1513
+ 478 475
= 1515 8
+ 564 563
= 1517 485
imp 1516 1518
imp 597 1519
all 1520
+ 495 492
= 1522 8
+ 573 572
= 1524 242
imp 1523 1525
imp 781 1526
all 1527
all 1528
+ 1193 787
= 1530 242
imp 1192 1531
imp 781 1532
all 1533
all 1534
all 1535
spec 803 449 816
spec 1536 445 1537
spec 1529 54 1538
spec 1521 440 1539
spec 1514 8 1540
mp 597 1541 630
+ 599 598
= 1543 601
imp 456 1544
imp 597 1545
= 1543 485
imp 1211 1547
imp 597 1548
all 1549
= 1543 242
imp 1211 1551
imp 781 1552
all 1553
all 1554
+ 599 787
= 1556 242
imp 1222 1557
imp 781 1558
all 1559
all 1560
all 1561
spec 803 54 816
spec 1562 1 1563
spec 1555 54 1564
spec 1550 54 1565
spec 1546 20 1566
mp 597 1567 630
mp 456 1568 548
mp 1508 1542 1569
mp 1472 1506 1570
= 22 447
= 373 0
= 1468 1243
imp 1573 1574
imp 1241 1575
= 392 0
+ 54 392
= 1578 11
imp 1577 1579
imp 1247 1580
all 1581
spec 1257 22 1258
spec 1582 451 1583
spec 1576 447 1584
mp 634 1585 1293
+ 51 446
+ 1587 854
+ 446 853
= 1589 446
+ 459 858
= 1591 459
+ 51 459
+ 1593 862
= 1594 467
imp 1592 1595
imp 597 1596
+ 476 867
= 1598 8
+ 51 476
+ 1600 871
= 1601 485
imp 1599 1602
imp 597 1603
all 1604
+ 493 877
= 1606 8
+ 51 493
+ 1608 881
= 1609 242
imp 1607 1610
imp 781 1611
all 1612
all 1613
+ 51 509
+ 1615 787
= 1616 242
imp 511 1617
imp 781 1618
all 1619
all 1620
all 1621
spec 803 446 816
spec 1622 853 1623
spec 1614 54 1624
spec 1605 446 1625
spec 1597 0 1626
mp 597 1627 630
+ 445 661
= 1629 445
+ 458 669
= 1631 458
+ 554 906
= 1633 554
imp 1632 1634
imp 456 1635
+ 475 680
= 1637 8
+ 563 913
= 1639 485
imp 1638 1640
imp 456 1641
all 1642
+ 492 692
= 1644 8
+ 572 921
= 1646 242
imp 1645 1647
imp 490 1648
all 1649
all 1650
spec 589 661 590
spec 1651 54 1652
spec 1643 445 1653
spec 1636 8 1654
mp 456 1655 548
+ 598 771
= 1657 598
imp 770 1658
imp 456 1659
= 1657 485
imp 776 1661
imp 456 1662
all 1663
= 1657 242
imp 776 1665
imp 490 1666
all 1667
all 1668
spec 623 1 624
spec 1669 54 1670
spec 1664 1 1671
spec 1660 20 1672
mp 456 1673 548
mp 770 1674 823
mp 1630 1656 1675
mp 1590 1628 1676
= 21 1587
+ 448 459
= 213 1679
+ 1679 0
= 373 1681
imp 88 1682
imp 1680 1683
= 412 8
+ 412 20
= 1686 11
imp 212 1687
imp 1685 1688
all 1689
all 1690
spec 219 21 267
spec 1691 0 1692
spec 845 1587 1693
spec 1684 854 1694
= 213 0
+ 665 852
+ 664 662
= 1698 446
+ 671 670
= 1700 459
+ 675 861
= 1702 1593
imp 1701 1703
imp 770 1704
+ 682 681
= 1706 8
+ 686 870
= 1708 937
imp 1707 1709
imp 770 1710
all 1711
+ 694 693
= 1713 8
+ 698 880
= 1715 242
imp 1714 1716
imp 942 1717
all 1718
all 1719
+ 494 508
+ 1721 96
= 1722 8
+ 51 1721
+ 1724 513
= 1725 242
imp 1723 1726
imp 942 1727
all 1728
all 1729
all 1730
spec 962 664 963
spec 1731 662 1732
spec 1720 1 1733
spec 1712 446 1734
spec 1705 0 1735
mp 770 1736 823
+ 729 728
= 1738 554
imp 1632 1739
imp 597 1740
+ 737 736
= 1742 485
imp 1638 1743
imp 597 1744
all 1745
+ 746 745
= 1747 242
imp 1645 1748
imp 781 1749
all 1750
all 1751
+ 51 508
+ 1753 787
= 1754 242
imp 581 1755
imp 781 1756
all 1757
all 1758
all 1759
spec 803 445 816
spec 1760 661 1761
spec 1752 54 1762
spec 1746 445 1763
spec 1741 8 1764
mp 597 1765 630
mp 1630 1766 1675
mp 1699 1737 1767
= 96 1075
+ 1075 0
= 213 1770
imp 212 1771
imp 1769 1772
= 235 11
imp 831 1774
imp 981 1775
all 1776
= 232 8
+ 232 20
= 1779 11
imp 212 1780
imp 1778 1781
all 1782
all 1783
spec 219 20 267
spec 1784 8 1785
spec 1777 665 1786
spec 1773 852 1787
mp 827 1788 1117
mp 974 1789 1036
subst 1696 1697 1587 1768 1790
mp 1678 1695 1791
mp 973 1792 1071
subst 1573 1588 447 1677 1793
mp 1572 1586 1794
subst 1469 1470 442 1571 1795
spec 222 22 267
subst 1466 1467 442 1796 1797
mp 1442 1465 1798
mp 1239 1799 1314
subst 437 1324 442 1441 1800
subst 437 442 428 1323 1801
mp 434 435 1802
intro 1803
mp 391 432 1804
+ 381 0
= 1806 213
imp 1807 83
all 1808
imp 1809 83
+ 395 0
= 1811 235
imp 1812 83
all 1813
imp 1814 83
+ 235 8
= 401 1816
imp 1817 83
all 1818
imp 1819 83
imp 368 1820
imp 1815 1821
+ 648 0
= 1823 412
imp 1824 83
all 1825
imp 1826 83
+ 650 0
+ 412 8
= 1828 1829
imp 1830 83
all 1831
imp 1832 83
imp 92 1833
imp 1827 1834
all 1835
+ 412 231
+ 1837 0
= 1838 96
imp 1839 83
all 1840
imp 1841 83
+ 1837 20
+ 1843 0
= 1844 119
imp 1845 83
all 1846
imp 1847 83
imp 92 1848
imp 1842 1849
all 1850
all 1851
spec 128 427 267
spec 1852 21 1853
spec 1836 54 1854
spec 1822 0 1855
= 22 96
imp 1857 83
all 1858
imp 1859 83
+ 213 0
= 1861 111
imp 1862 83
all 1863
imp 1864 83
= 112 8
imp 1866 83
all 1867
imp 1868 83
+ 111 8
= 1811 1870
imp 1871 83
all 1872
imp 1873 83
imp 1869 1874
imp 1865 1875
+ 235 0
= 1877 232
imp 1878 83
all 1879
imp 1880 83
+ 392 0
+ 232 8
= 1882 1883
imp 1884 83
all 1885
imp 1886 83
imp 92 1887
imp 1881 1888
all 1889
+ 412 0
= 1891 96
imp 1892 83
all 1893
imp 1894 83
+ 1686 0
= 1896 119
imp 1897 83
all 1898
imp 1899 83
imp 92 1900
imp 1895 1901
all 1902
all 1903
spec 128 11 267
spec 1904 20 1905
spec 1890 20 1906
spec 1876 8 1907
= 1861 8
imp 1909 83
all 1910
imp 1911 83
imp 851 1912
spec 94 11 267
spec 1913 20 1914
mp 164 1915 267
mp 1860 1908 1916
mp 101 1917 267
mp 1810 1856 1918
mp 368 1919 267
mp 387 1805 1920
mp 379 380 1921
intro 1922
mp 369 372 1923
mp 362 364 1924
= 10 1
imp 1926 83
all 1927
imp 1928 83
imp 1929 83
spec 209 0 267
spec 208 1 1931
= 221 1
imp 1933 83
all 1934
imp 1935 83
spec 152 1 267
= 221 9
imp 1938 83
all 1939
imp 1940 83
= 221 139
imp 1942 83
all 1943
imp 1944 83
imp 175 368
imp 1945 1946
= 221 20
imp 1948 83
all 1949
imp 1950 83
imp 92 368
imp 1951 1952
all 1953
spec 109 54 267
spec 1954 156 1955
spec 1947 1 1956
= 221 156
spec 1939 0 267
+ 54 8
= 1960 0
+ 55 450
= 0 9
= 9 0
+ 451 854
+ 468 862
+ 55 462
= 1966 1967
imp 1127 1968
imp 597 1969
+ 483 871
= 1971 485
imp 1134 1972
imp 597 1973
all 1974
+ 500 881
= 1976 242
imp 1142 1977
imp 781 1978
all 1979
all 1980
spec 1500 853 1501
spec 1981 54 1982
spec 1975 450 1983
spec 1970 0 1984
mp 597 1985 630
mp 1125 1986 1237
= 1960 1243
imp 88 1988
imp 1241 1989
spec 1257 0 1258
spec 1256 451 1991
spec 1990 854 1992
mp 634 1993 1293
mp 973 1994 1071
subst 1961 1965 1962 1987 1995
spec 222 0 267
subst 1964 221 1962 1996 1997
refl 156
law 1999
subst 1963 156 1962 1998 2000
mp 634 1993 1318
mp 973 2002 1071
subst 1961 1965 1962 1987 2003
subst 1961 1962 156 2001 2004
mp 1958 1959 2005
intro 2006
mp 1941 1957 2007
mp 1929 2008 267
mp 1936 1937 2009
intro 2010
mp 1930 1932 2011
mp 86 1925 2012
intro 2013
intro 2014
gen 2015
gen 2016
gen 2017
mp 256 358 2018
intro 2019
v n7
* 2021 8
+ 2022 232
* 231 8
+ 2024 111
+ 2023 2025
= 2026 0
* 233 0
+ 2028 235
+ 2021 231
* 2030 8
+ 2031 412
= 2032 0
+ 70 235
* 96 8
+ 2035 412
+ 2035 0
= 2036 2037
refl 2034
law 2039
subst 2038 235 8 267 2040
+ 64 412
= 2032 2042
refl 2029
law 2044
subst 2043 233 20 267 2045
subst 2033 2034 242 2041 2046
* 0 232
* 0 231
+ 96 111
+ 2049 2050
+ 2048 2051
= 0 2032
+ 2048 2049
+ 2054 2050
* 8 231
* 8 2021
+ 2056 2057
+ 2058 0
+ 2057 0
+ 2056 2060
= 2059 2061
* 20 2021
+ 2063 8
+ 2064 0
+ 2063 11
= 2065 2066
all 2067
spec 26 2048 267
spec 2068 2049 2069
spec 2062 2050 2070
+ 2054 235
+ 2058 412
= 2073 2059
+ 0 232
= 284 2075
spec 18 111 267
spec 2076 96 2077
refl 2072
law 2079
subst 2074 235 2050 2078 2080
+ 0 412
= 2032 2082
= 2031 0
+ 232 231
* 2085 0
+ 231 2021
* 2087 8
= 2088 0
+ 239 237
+ 2024 2022
= 2091 0
+ 2048 237
+ 2056 2022
+ 2056 0
= 2094 2095
* 2021 0
* 0 2021
= 2097 2098
spec 66 231 267
spec 2099 0 2100
refl 2093
law 2102
subst 2096 237 2049 2101 2103
+ 0 2022
= 2091 2105
= 237 2049
spec 66 232 267
spec 2107 0 2108
refl 2090
law 2110
subst 2106 239 2048 2109 2111
subst 2092 2093 2054 2104 2112
* 2087 0
+ 237 2097
= 2114 2115
+ 2021 8
* 2117 0
+ 2097 59
= 2118 2119
all 2120
spec 80 232 267
spec 2121 231 2122
spec 2116 0 2123
subst 2089 2090 2054 2113 2124
= 2031 64
+ 2021 0
+ 0 2021
= 2127 2128
spec 18 231 267
spec 2129 232 2130
refl 2028
law 2132
subst 2126 233 2085 2131 2133
subst 2084 2086 2054 2125 2134
subst 2083 2028 2054 2135 2045
subst 2033 2072 2055 2081 2136
subst 2033 2055 2052 2071 2137
subst 2053 2029 2052 2138 2045
+ 2049 111
+ 2048 96
+ 2140 2141
+ 2057 232
+ 2056 111
+ 2143 2144
= 2145 0
+ 2048 2050
+ 2049 2147
+ 2057 2095
= 2149 2061
v n8
* 20 2151
+ 2152 11
+ 2152 0
+ 8 2154
= 2153 2155
all 2156
spec 37 2049 267
spec 2157 2048 2158
spec 2150 2050 2159
+ 111 2141
+ 2049 2161
+ 232 2144
+ 2057 2163
= 2164 2060
= 2163 0
+ 2048 235
+ 2056 412
= 2168 2095
refl 2167
law 2170
subst 2169 235 2050 2078 2171
+ 232 2095
+ 2056 284
= 2173 2174
+ 231 11
+ 231 0
+ 8 2177
= 2176 2178
all 2179
spec 37 111 267
spec 2180 2048 2181
spec 2175 96 2182
subst 2166 2167 2147 2172 2183
refl 2162
law 2185
subst 2165 2161 2147 2184 2186
+ 2143 0
+ 2057 284
= 2188 2189
+ 2152 8
+ 2191 0
= 2192 2153
all 2193
spec 26 2049 267
spec 2194 111 2195
spec 2190 2141 2196
subst 2146 2162 2148 2187 2197
subst 2146 2148 2052 2160 2198
+ 2140 240
+ 2143 2025
= 2201 2188
+ 0 111
= 2025 2203
refl 240
law 2205
subst 2204 239 2048 2109 2206
refl 2200
law 2208
subst 2202 240 2141 2207 2209
+ 0 2025
= 2026 2211
= 2023 2075
refl 238
law 2214
subst 2213 237 2049 2101 2215
refl 241
law 2217
subst 2212 238 2140 2216 2218
subst 2027 2200 2142 2210 2219
subst 2027 2142 2052 2199 2220
subst 2027 2052 2029 2139 2221
subst 2027 2029 242 2047 2222
intro 2223
intro 2224
gen 2225
gen 2226
gen 2227
gen 2228
gen 2229
gen 2230
gen 2231
mp 252 2020 2232
intro 2233
+ 460 8
= 0 2235
= 2235 0
spec 6 0 267
= 2235 16
refl 225
law 2240
subst 2239 224 1 1009 2241
subst 2237 5 0 2238 2242
subst 2236 225 0 2243 2241
subst 212 0 225 2244 267
intro 2245
gen 2246
gen 2247
gen 2248
mp 230 2234 2249
intro 2250
+ 0 54
spec 18 0 267
spec 17 54 2253
+ 8 54
= 0 2255
= 2255 0
s 2
s 999
= 2259 156
refl 2258
law 2261
subst 2260 2 0 1042 2262
addS 0 1
law 2264
subst 2257 2258 156 2263 2265
refl 2252
law 2267
subst 2256 2252 156 2266 2268
subst 1964 2252 221 2254 2269
gen 2270
mp 223 2251 2271
intro 2272
= 235 0
+ 8 20
+ 20 96
= 2276 28
refl 2275
law 2278
subst 2277 20 0 267 2279
+ 0 96
= 235 2281
refl 213
law 2283
subst 2282 96 8 267 2284
subst 2274 2275 11 2280 2285
intro 2286
intro 2287
gen 2288
gen 2289
gen 2290
gen 2291
mp 220 2273 2292
intro 2293
imp 167 83
spec 205 0 267
spec 204 8 2296
mp 2295 2297 267
mp 175 267 2298
intro 2299
dne 2300
intro 2301
gen 2302
gen 2303
mp 210 2294 2304
intro 2305
= 0 8
imp 2307 83
spec 178 0 267
spec 177 8 2309
imp 105 83
= 11 96
imp 2312 83
all 2313
imp 2314 83
imp 2311 2315
spec 169 8 267
spec 2316 0 2317
mp 163 2318 267
mp 167 2310 2319
imp 212 105
spec 94 8 267
spec 2321 0 2322
refl 0
law 2324
subst 2307 0 8 267 2325
mp 88 2323 2326
mp 92 267 2327
intro 2328
mp 2308 2320 2329
intro 2330
gen 2331
gen 2332
mp 206 2306 2333
intro 2334
+ 20 54
+ 2336 0
= 2337 2255
imp 2338 83
all 2339
imp 2340 83
+ 1870 0
= 2342 21
imp 2343 83
all 2344
imp 2345 83
= 112 20
imp 2347 83
all 2348
imp 2349 83
imp 2346 2350
all 2351
spec 137 8 267
spec 2352 0 2353
spec 135 54 2354
= 140 2255
imp 2356 83
all 2357
imp 2358 83
= 2337 139
imp 2360 83
all 2361
imp 2362 83
+ 96 54
+ 2364 0
= 2365 257
imp 2366 83
all 2367
imp 2368 83
= 299 8
imp 2370 83
all 2371
imp 2372 83
= 2365 8
imp 2374 83
all 2375
imp 2376 83
imp 2373 2377
imp 2369 2378
+ 111 54
+ 2380 0
= 2381 20
imp 2382 83
all 2383
imp 2384 83
= 2381 8
imp 2386 83
all 2387
imp 2388 83
imp 92 2389
imp 2385 2390
all 2391
spec 109 2255 267
spec 2392 9 2393
spec 2379 2252 2394
= 2255 9
= 2336 0
imp 2397 2377
spec 94 2255 267
spec 2398 9 2399
= 0 139
= 139 0
= 28 45
spec 18 8 267
spec 2403 54 2404
= 0 2336
s 1088
= 2407 156
refl 2259
law 2409
subst 2408 999 8 1001 2410
addS 8 1
law 2412
subst 2397 2259 9 2411 2413
refl 2255
law 2415
subst 2406 2255 9 2414 2416
subst 2402 2255 1960 2405 2417
refl 9
law 2419
subst 2401 9 1960 2418 2420
subst 2397 1960 9 2421 2405
mp 2396 2400 2422
mp 2363 2395 2423
= 10 2255
imp 2425 83
all 2426
imp 2427 83
= 299 139
imp 2429 83
all 2430
imp 2431 83
imp 175 2373
imp 2432 2433
s 111
+ 2435 0
= 2436 20
imp 2437 83
all 2438
imp 2439 83
= 2436 8
imp 2441 83
all 2442
imp 2443 83
imp 92 2444
imp 2440 2445
all 2446
spec 109 9 267
spec 2447 156 2448
spec 2434 2252 2449
mp 144 2450 267
= 156 2252
imp 1964 175
spec 94 156 267
spec 2453 2252 2454
subst 2256 2252 221 2254 2268
subst 1964 221 2252 2456 2270
mp 2452 2455 2457
mp 2428 2451 2458
mp 2359 2424 2459
mp 2341 2355 2460
intro 2461
gen 2462
gen 2463
mp 199 2335 2464
intro 2465
mp 188 267 267
intro 2467
intro 2468
mp 191 267 2469
intro 2470
dne 2471
mp 187 2472 267
intro 2473
intro 2474
gen 2475
gen 2476
gen 2477
mp 196 2466 2478
intro 2479
= 140 20
imp 2481 83
all 2482
imp 2483 83
spec 152 8 267
= 299 20
imp 2486 83
all 2487
imp 2488 83
imp 92 2373
imp 2489 2490
spec 2447 0 2448
spec 2491 8 2492
imp 212 83
imp 2494 2373
imp 105 2495
spec 178 8 267
spec 2496 0 2497
mp 92 2498 267
mp 171 2499 267
mp 175 2493 2500
mp 167 2501 267
mp 2484 2485 2502
intro 2503
dne 2504
intro 2505
intro 2506
gen 2507
gen 2508
mp 183 2480 2509
intro 2510
spec 161 0 267
mp 155 2512 267
= 2436 96
imp 2514 83
all 2515
imp 2516 83
spec 2515 0 267
+ 2435 8
= 2519 0
= 0 96
= 0 117
refl 119
law 2523
subst 2522 119 20 267 2524
refl 20
law 2526
subst 2521 20 119 2525 2527
= 2519 112
= 0 20
refl 8
law 2531
subst 2530 8 156 267 2532
+ 54 2281
+ 96 156
+ 111 9
= 0 2536
= 2536 0
+ 96 221
+ 111 1960
= 2540 0
+ 54 97
+ 54 1870
= 2543 221
= 112 2203
spec 18 96 267
spec 2545 0 2546
refl 2542
law 2548
subst 2544 97 2281 2547 2549
+ 111 221
+ 54 112
= 2551 2552
+ 232 11
+ 8 284
= 2554 2555
all 2556
spec 37 96 267
spec 2557 54 2558
spec 2553 0 2559
subst 2541 2542 2534 2550 2560
= 2536 112
refl 2535
law 2563
subst 2562 156 221 2270 2564
subst 2538 2539 2534 2561 2565
subst 2537 2535 2534 2566 2564
+ 1221 0
+ 54 111
+ 2569 8
= 2570 0
+ 2569 0
= 2572 2552
+ 1960 0
+ 54 11
= 2574 2575
all 2576
spec 26 54 267
spec 2577 96 2578
spec 2573 0 2579
subst 2571 2542 2534 2550 2580
= 2519 16
= 2435 0
spec 2545 54 2546
= 0 2380
= 2380 0
+ 96 1
s 2587
+ 111 1
s 2589
= 2590 156
add0 96
law 2592
refl 2588
law 2594
subst 2591 2587 96 2593 2595
addS 96 1
law 2597
subst 2586 2588 257 2596 2598
refl 2364
law 2600
subst 2585 2364 257 2599 2601
subst 2583 2364 1221 2584 2602
refl 299
law 2604
subst 2582 257 1221 2603 2605
subst 2520 2568 2534 2581 2606
subst 2520 2534 2535 2567 2607
subst 2529 156 8 2533 2608
subst 2520 119 20 2528 2609
mp 2486 2518 2610
intro 2611
mp 2517 267 2612
intro 2613
gen 2614
mp 159 2513 2615
intro 2616
dne 2617
mp 2489 267 2618
intro 2619
= 96 97
subst 2307 0 1 267 2325
= 0 2587
refl 1088
law 2624
subst 2623 1088 20 1090 2625
subst 2621 1 0 2622 2626
subst 831 28 8 267 2627
mp 40 267 2628
intro 2629
dne 2630
mp 2489 267 2631
intro 2632
mp 155 2620 2633
intro 2634
dne 2635
mp 2489 267 2636
intro 2637
gen 2638
mp 91 267 2639
intro 2640
dne 2641
intro 2642
intro 2643
gen 2644
gen 2645
mp 179 2511 2646
intro 2647
= 11 139
imp 2649 83
all 2650
imp 2651 83
imp 207 2652
all 2653
imp 169 2654
all 2655
imp 86 83
imp 2657 362
all 2658
ind 169
spec 86 0 267
mp 86 267 2661
intro 2662
dne 2663
intro 2664
gen 2665
mp 2659 2660 2666
= 28 257
imp 2668 83
all 2669
imp 2670 83
= 11 2435
imp 2672 83
all 2673
imp 2674 83
spec 146 0 267
spec 145 20 2676
imp 1869 83
imp 282 83
all 2679
imp 2680 83
imp 2678 2681
spec 2682 0 267
= 2436 9
imp 2684 83
all 2685
imp 2686 83
imp 1869 2687
spec 146 20 267
spec 2688 0 2689
mp 105 2690 267
subst 2444 156 8 2533 2691
mp 2489 267 2692
intro 2693
mp 2311 2683 2694
mp 2315 2677 2695
subst 2675 156 8 2533 2696
mp 2671 267 2697
intro 2698
gen 2699
mp 159 2513 2700
intro 2701
dne 2702
mp 2652 267 2703
intro 2704
= 11 257
imp 2706 83
all 2707
imp 2708 83
spec 86 9 267
subst 2709 1 0 2622 2710
mp 2652 267 2711
intro 2712
mp 155 2705 2713
intro 2714
dne 2715
intro 2716
gen 2717
intro 2718
gen 2719
mp 2656 2667 2720
mp 170 2648 2721
intro 2722
= 156 1
imp 2724 83
= 9 156
imp 2726 83
all 2727
imp 2728 83
imp 2725 2729
imp 161 2730
all 2731
imp 1305 83
= 1 156
imp 2734 83
all 2735
imp 2736 83
imp 2733 2737
ind 161
mp 1305 267 1311
intro 2740
dne 2741
intro 2742
mp 2738 2739 2743
= 156 156
spec 2727 0 267
mp 2745 2746 2000
intro 2747
intro 2748
intro 2749
gen 2750
mp 2732 2744 2751
mp 162 2723 2752
intro 2753
nz 0
law 2755
+ 8 156
= 2757 999
+ 0 9
= 2759 2
= 9 1
imp 2760 2761
+ 0 139
= 2763 16
= 139 8
imp 2764 2765
all 2766
spec 49 156 267
spec 2767 1 2768
spec 2762 8 2769
+ 20 9
= 2771 0
+ 139 8
= 2773 0
= 0 1088
refl 999
law 2776
subst 2775 999 8 1001 2777
subst 2774 8 999 2778 267
+ 54 16
= 0 2773
+ 1252 8
= 2782 0
+ 54 21
= 2784 221
spec 2403 0 2404
refl 2575
law 2787
subst 2785 11 16 2786 2788
+ 1252 0
+ 54 28
= 2790 2791
spec 2577 8 2578
spec 2792 0 2793
subst 2783 2575 2780 2789 2794
= 2773 16
refl 10
law 2797
subst 2796 9 1960 2418 2798
subst 2774 2574 2780 2795 2799
subst 2781 10 2780 2800 2798
+ 8 221
+ 20 1960
= 2803 0
+ 20 221
= 2805 2791
+ 96 11
+ 8 97
= 2807 2808
all 2809
spec 37 8 267
spec 2810 54 2811
spec 2806 0 2812
subst 2804 2575 2780 2789 2813
= 2771 28
refl 2757
law 2816
subst 2815 156 221 2270 2817
subst 2772 2802 2780 2814 2818
subst 2772 2780 10 2801 2819
subst 2772 10 999 2779 2820
mp 2758 2770 2821
mp 2724 2756 2822
mp 83 267 2823
intro 2824
gen 2825
mp 150 267 2826
intro 2827
dne 2828
intro 2829
gen 2830
mp 153 2754 2831
intro 2832
spec 2430 0 267
+ 257 8
= 2835 156
= 0 119
refl 28
law 2838
subst 2837 28 8 267 2839
subst 2530 8 28 2840 2532
= 2835 0
+ 54 45
s 28
s 119
= 0 2845
= 2845 0
+ 45 54
+ 8 96
+ 2849 54
= 2850 0
+ 0 1252
= 2802 2575
spec 37 0 267
spec 36 54 2854
spec 2853 20 2855
+ 0 2336
+ 8 2364
= 2858 11
= 97 2281
spec 18 20 267
spec 2860 54 2861
refl 2857
law 2863
subst 2859 2336 1252 2862 2864
+ 2849 0
= 2866 2808
spec 26 0 267
spec 25 20 2868
spec 2867 54 2869
subst 2851 2857 2852 2865 2870
subst 2851 2852 2843 2856 2871
s 45
= 0 2850
+ 45 1
s 2875
+ 2849 1
s 2877
= 2878 156
add0 45
law 2880
refl 2876
law 2882
subst 2879 2875 45 2881 2883
addS 45 1
law 2885
subst 2851 2876 2873 2884 2886
refl 2848
law 2888
subst 2874 2848 2873 2887 2889
= 2845 156
spec 2860 0 2861
refl 2844
law 2893
subst 2891 28 45 2892 2894
subst 2847 2873 2848 2890 2895
subst 2847 2848 2843 2872 2896
subst 2846 2844 2843 2897 2894
+ 1221 8
= 2899 0
+ 54 119
= 2901 221
refl 2791
law 2903
subst 2902 28 45 2892 2904
= 2568 2542
spec 2577 20 2578
spec 2906 0 2907
subst 2900 2791 2843 2905 2908
= 2835 16
= 257 0
= 0 2364
= 2364 0
= 2588 156
refl 2407
law 2915
subst 2914 1088 20 1090 2916
addS 20 1
law 2918
subst 2913 2407 139 2917 2919
refl 2336
law 2921
subst 2912 2336 139 2920 2922
subst 2911 2336 1252 2862 2923
refl 140
law 2925
subst 2910 139 1252 2924 2926
subst 2842 2790 2843 2909 2927
subst 2842 2843 2844 2898 2928
subst 2836 28 8 2841 2929
mp 141 2834 2930
intro 2931
mp 2432 267 2932
intro 2933
gen 2934
mp 91 267 2935
intro 2936
dne 2937
intro 2938
gen 2939
gen 2940
mp 147 2833 2941
intro 2942
spec 114 0 267
+ 97 8
= 2945 21
= 2342 97
= 1870 96
imp 2947 2948
+ 1779 0
= 2950 11
= 1779 8
imp 2951 2952
all 2953
spec 43 97 267
spec 2954 20 2955
spec 2949 8 2956
+ 1870 20
= 2958 0
+ 0 2849
+ 117 8
= 0 2961
= 2961 0
+ 20 111
+ 2964 8
= 2965 0
+ 8 2281
spec 2810 0 2811
spec 35 96 2968
+ 20 1870
= 2970 28
refl 2808
law 2972
subst 2971 97 2281 2547 2973
+ 2964 0
+ 20 112
= 2975 2976
= 130 2807
all 2978
spec 26 8 267
spec 2979 96 2980
spec 2977 0 2981
subst 2966 2808 2967 2974 2982
subst 2966 2967 2960 2969 2983
= 2961 16
spec 2545 8 2546
refl 130
law 2987
subst 2985 119 2849 2986 2988
subst 2963 2866 2960 2984 2989
subst 2962 130 2960 2990 2988
+ 2281 8
+ 8 111
+ 2993 20
= 2994 0
+ 0 119
+ 8 117
= 2997 11
refl 2996
law 2999
subst 2998 119 2849 2986 3000
+ 2993 0
+ 8 112
= 3002 3003
spec 25 96 2868
spec 3004 8 3005
subst 2995 2996 2960 3001 3006
= 2958 45
refl 2945
law 3009
subst 3008 97 2281 2547 3010
subst 2959 2992 2960 3007 3011
subst 2959 2960 130 2991 3012
subst 2959 130 21 267 3013
mp 2946 2957 3014
mp 98 2944 3015
intro 3016
mp 116 267 3017
intro 3018
gen 3019
mp 133 267 3020
intro 3021
dne 3022
intro 3023
gen 3024
gen 3025
gen 3026
mp 138 2943 3027
intro 3028
+ 232 96
+ 3030 0
= 3031 117
imp 3032 83
all 3033
imp 3034 83
+ 231 111
+ 3036 0
= 3037 3030
imp 3038 83
all 3039
imp 3040 83
+ 3030 11
= 3042 117
spec 3039 11 267
+ 3036 21
= 3045 2281
= 0 232
+ 231 20
= 0 3048
refl 1883
law 3050
subst 3049 1883 111 267 3051
refl 111
law 3053
subst 3047 111 1883 3052 3054
+ 3048 0
= 3045 3056
= 0 1870
refl 97
law 3059
subst 3058 97 20 267 3060
subst 2521 20 97 3061 2527
= 3045 0
+ 96 232
+ 8 3064
+ 0 3065
+ 1883 97
+ 3048 1870
= 0 3068
= 3068 0
+ 8 232
+ 3071 2281
+ 20 231
+ 3073 2993
= 3074 0
+ 0 3064
+ 8 3076
spec 35 3064 2968
+ 232 2281
+ 8 3079
+ 231 2993
+ 20 3081
= 3082 28
= 3081 0
+ 0 3030
+ 8 3036
= 3086 11
+ 0 231
= 2177 3088
spec 18 232 267
spec 3089 96 3090
refl 3085
law 3092
subst 3087 3030 3064 3091 3093
+ 2021 11
+ 8 2127
= 3095 3096
all 3097
spec 37 232 267
spec 3098 0 3099
spec 2179 96 3100
subst 3084 3085 3076 3094 3101
refl 3080
law 3103
subst 3083 3079 3076 3102 3104
+ 3073 0
+ 20 2177
= 3106 3107
spec 2979 232 2980
spec 3108 2281 3109
subst 3075 3080 3077 3105 3110
subst 3075 3077 3066 3078 3111
+ 3071 97
+ 3073 1870
= 3114 3106
refl 3113
law 3116
subst 3115 97 2281 2547 3117
+ 0 1870
= 3068 3119
spec 3089 8 3090
refl 3067
law 3122
subst 3120 1883 3071 3121 3123
subst 3070 3113 3072 3118 3124
subst 3070 3072 3066 3112 3125
subst 3069 3067 3066 3126 3123
+ 3064 16
+ 111 231
+ 3129 2275
= 3130 0
+ 0 3071
+ 96 3132
+ 8 3073
+ 111 3134
= 3135 0
+ 96 3071
+ 0 3137
+ 111 3073
+ 8 3139
= 3140 11
+ 111 28
= 3142 2976
spec 2557 8 2558
spec 3143 232 3144
refl 3138
law 3146
subst 3141 3137 3065 3145 3147
+ 111 11
= 3149 3003
spec 2557 0 2558
spec 3150 3071 3151
subst 3136 3138 3066 3148 3152
+ 232 16
+ 96 3154
+ 231 2275
+ 111 3156
= 3157 112
= 3156 0
+ 0 1883
+ 8 3048
= 3161 11
refl 3160
law 3163
subst 3162 1883 3071 3121 3164
spec 2179 8 3100
subst 3159 3160 3132 3165 3166
refl 3155
law 3168
subst 3158 3154 3132 3167 3169
+ 3129 0
+ 111 2177
= 3171 3172
+ 1883 0
= 3174 2554
all 3175
spec 26 96 267
spec 3176 232 3177
spec 3173 16 3178
subst 3131 3155 3133 3170 3179
subst 3131 3133 3066 3153 3180
+ 3064 11
+ 3129 21
= 3183 3171
refl 3182
law 3185
subst 3184 11 16 2786 3186
+ 0 21
= 3045 3188
refl 3042
law 3190
subst 3189 3030 3064 3091 3191
subst 3063 3182 3128 3187 3192
subst 3063 3128 3066 3181 3193
subst 3063 3066 3067 3127 3194
subst 3057 97 20 3062 3195
subst 3046 1883 111 3055 3196
mp 3043 3044 3197
intro 3198
mp 3041 267 3199
intro 3200
gen 3201
mp 100 267 3202
intro 3203
dne 3204
mp 3035 267 3205
intro 3206
gen 3207
mp 115 267 3208
intro 3209
dne 3210
intro 3211
intro 3212
gen 3213
gen 3214
gen 3215
gen 3216
mp 129 3029 3217
intro 3218
= 284 96
imp 3220 83
all 3221
imp 3222 83
= 3149 20
spec 3221 11 267
+ 232 21
= 3226 0
= 3226 16
= 0 111
= 0 1779
refl 1870
law 3231
subst 3230 1870 96 267 3232
refl 96
law 3234
subst 3229 96 1870 3233 3235
+ 0 2993
+ 1779 8
= 0 3238
= 3238 0
+ 20 232
+ 3241 8
= 3242 0
+ 8 2203
spec 35 111 2968
+ 20 1883
= 3246 28
spec 2076 0 2077
refl 3003
law 3249
subst 3247 112 2203 3248 3250
+ 3241 0
+ 20 284
= 3252 3253
spec 2979 111 2980
spec 3254 0 3255
subst 3243 3003 3244 3251 3256
subst 3243 3244 3237 3245 3257
= 3238 16
spec 2076 8 2077
refl 2342
law 3261
subst 3259 1870 2993 3260 3262
subst 3240 3002 3237 3258 3263
subst 3239 2342 3237 3264 3262
+ 111 16
+ 232 2275
= 3267 0
+ 8 1779
= 3269 11
refl 3119
law 3271
subst 3270 1870 2993 3260 3272
spec 2180 0 2181
spec 2556 8 3274
subst 3268 3119 3237 3273 3275
= 3226 284
refl 3149
law 3278
subst 3277 11 16 2786 3279
subst 3227 3266 3237 3276 3280
subst 3227 3237 2342 3265 3281
subst 3228 1870 96 3236 3282
subst 3227 97 20 3062 3283
mp 3224 3225 3284
intro 3285
mp 3223 267 3286
intro 3287
gen 3288
mp 100 267 3289
intro 3290
dne 3291
mp 2350 267 3292
intro 3293
gen 3294
mp 100 267 3295
intro 3296
dne 3297
intro 3298
intro 3299
gen 3300
gen 3301
gen 3302
mp 110 3219 3303
intro 3304
= 999 0
spec 90 1 267
= 1088 0
subst 3308 8 0 267 1001
mp 3306 3307 3309
intro 3310
intro 3311
gen 3312
gen 3313
mp 95 3305 3314
intro 3315
spec 84 0 267
mp 6 3317 2238
intro 3318
gen 3319
mp 87 3316 3320
intro 3321
* 213 8
= 3323 0
* 0 21
* 8 213
= 3326 0
* 0 20
+ 3328 64
* 8 96
* 8 20
+ 3330 3331
= 3332 0
+ 70 64
+ 2035 3331
= 3335 2037
spec 66 0 267
spec 65 8 3337
refl 3334
law 3339
subst 3336 64 59 3338 3340
+ 0 3331
= 3332 3342
spec 65 20 3337
refl 3329
law 3345
subst 3343 3328 70 3344 3346
subst 3333 3334 77 3341 3347
* 8 97
+ 3330 59
= 3349 3350
spec 74 0 267
spec 73 20 3352
spec 3351 8 3353
subst 3327 3329 77 3348 3354
* 213 0
* 0 213
= 3356 3357
spec 66 21 267
spec 3358 0 3359
subst 3324 3325 77 3355 3360
gen 3361
gen 3362
gen 3363
mp 81 3322 3364
intro 3365
* 20 2757
* 20 156
+ 69 3368
= 3367 3369
imp 72 3370
all 3371
* 8 2
* 8 1
+ 59 3374
= 3373 3375
ind 72
* 20 999
= 3378 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3382 3383
* 20 1
= 0 3385
mul0 8
law 3387
refl 3374
law 3389
subst 3386 3374 1 3388 3390
refl 3381
law 3392
subst 3384 1 3374 3391 3393
= 0 3382
add0 59
law 3396
subst 3395 3381 59 3397 3393
subst 3380 3381 3375 3394 3398
= 3378 70
refl 3373
law 3401
subst 3400 2 0 1042 3402
subst 3379 59 3375 3399 3403
mp 3376 3377 3404
* 96 2771
= 3406 0
* 20 12
s 21
* 96 3409
= 3410 0
+ 68 20
* 96 21
+ 3413 96
= 3414 0
+ 71 20
* 96 20
+ 3417 2035
+ 3418 96
= 3419 0
+ 70 20
+ 69 3421
+ 2035 96
+ 3417 3423
+ 3417 0
= 3424 3425
* 96 9
= 0 3427
mulS 20 0
law 3429
refl 3368
law 3431
subst 3428 3368 3421 3430 3432
refl 3422
law 3434
subst 3426 3421 3368 3433 3435
+ 3418 0
+ 3417 2037
= 3437 3438
* 111 96
+ 3440 8
+ 3441 0
+ 3440 11
= 3442 3443
all 3444
spec 26 69 267
spec 3445 70 3446
spec 3439 20 3447
subst 3420 3422 3369 3436 3448
= 3414 2281
refl 3412
law 3451
subst 3450 68 71 267 3452
subst 3415 3416 3369 3449 3453
mulS 20 11
law 3455
subst 3411 3412 3369 3454 3456
* 96 0
= 3406 3458
addS 8 0
law 3460
refl 3367
law 3462
subst 3459 2757 12 3461 3463
subst 3407 3408 3369 3457 3464
intro 3465
gen 3466
mp 3372 3405 3467
gen 3468
gen 3469
mp 75 3366 3470
intro 3471
* 8 156
* 156 8
= 3473 3474
imp 65 3475
all 3476
* 0 1
= 3478 51
ind 65
= 3374 0
= 0 448
refl 51
law 3483
subst 3482 51 1 1030 3484
mul0 0
law 3486
subst 3481 1 51 3485 3487
mp 3479 3480 3488
* 20 9
= 3490 0
+ 59 8
+ 69 20
= 3493 0
+ 64 8
* 9 20
= 0 3496
spec 62 0 267
spec 61 8 3498
refl 3474
law 3500
subst 3497 3474 3495 3499 3501
= 3493 45
refl 3492
law 3504
subst 3503 59 64 267 3505
subst 3494 3495 3474 3502 3506
mulS 8 0
law 3508
subst 3491 3492 3474 3507 3509
intro 3510
gen 3511
mp 3477 3489 3512
gen 3513
mp 67 3472 3514
intro 3515
* 9 156
+ 3473 156
= 3517 3518
imp 61 3519
all 3520
* 156 1
+ 3478 1
= 3522 3523
ind 61
* 9 1
= 3526 0
+ 3374 1
= 0 3528
add0 3478
law 3530
refl 3523
law 3532
subst 3529 3523 3478 3531 3533
= 0 3374
refl 3478
law 3536
subst 3535 3478 1 3487 3537
subst 1242 3478 3523 3534 3538
mul0 156
law 3540
subst 3527 1 3523 3539 3541
mp 3524 3525 3542
* 139 9
= 3544 0
+ 58 9
* 139 8
+ 3547 139
= 3548 0
+ 60 9
+ 69 8
+ 3551 139
= 3552 0
+ 60 8
s 3554
+ 3551 20
s 3556
= 3557 0
+ 3492 0
s 3559
+ 3493 8
s 3561
= 3562 0
+ 3492 156
+ 3493 9
= 3565 2759
= 0 3490
refl 3473
law 3568
subst 3567 3473 3492 3509 3569
refl 3564
law 3571
subst 3566 3492 3473 3570 3572
= 0 3565
addS 3492 0
law 3575
subst 3574 3564 3560 3576 3572
subst 3563 3564 3518 3573 3577
= 3557 156
+ 3551 0
+ 3383 8
= 3580 3581
+ 3417 8
+ 3583 0
+ 3425 8
= 3584 3585
all 3586
spec 32 59 267
spec 3587 0 3588
spec 3582 8 3589
refl 3555
law 3591
subst 3579 3554 3559 3590 3592
subst 3558 3560 3518 3578 3593
addS 60 8
law 3595
subst 3553 3555 3518 3594 3596
= 3548 2763
refl 3546
law 3599
subst 3598 58 60 267 3600
subst 3549 3550 3518 3597 3601
mulS 9 0
law 3603
subst 3545 3546 3518 3602 3604
intro 3605
gen 3606
mp 3521 3543 3607
gen 3608
mp 63 3516 3609
intro 3610
* 54 156
= 3612 156
imp 56 3613
all 3614
* 54 1
= 3616 1
ind 56
mul0 54
law 3619
mp 3617 3618 3620
* 54 9
= 3622 0
+ 438 54
= 3624 0
s 598
+ 438 1
s 3627
= 3628 0
s 55
s 438
= 3631 156
refl 3630
law 3633
subst 3632 55 0 267 3634
= 3628 156
add0 55
law 3637
refl 3626
law 3639
subst 3636 598 55 3638 3640
subst 3629 3630 156 3635 3641
addS 55 1
law 3643
subst 3625 3626 156 3642 3644
mulS 54 0
law 3646
subst 3623 601 156 3645 3647
intro 3648
gen 3649
mp 3615 3621 3650
mp 57 3611 3651
intro 3652
* 1 156
= 3654 1
imp 52 3655
all 3656
* 1 1
= 3658 1
ind 52
mul0 1
law 3661
mp 3659 3660 3662
* 1 9
= 3664 0
+ 448 1
= 3666 0
add0 51
law 3668
subst 3667 51 1 267 3669
mulS 1 0
law 3671
subst 3665 771 1 3670 3672
intro 3673
gen 3674
mp 3657 3663 3675
mp 53 3653 3676
intro 3677
= 97 28
= 96 20
imp 3679 3680
= 112 11
imp 3682 981
all 3683
spec 43 20 267
spec 3684 8 3685
spec 3681 0 3686
= 119 0
= 2849 0
spec 17 8 2253
subst 3689 16 11 3690 267
subst 3688 45 11 3691 2892
mp 39 3687 3692
intro 3693
gen 3694
gen 3695
gen 3696
mp 50 3678 3697
intro 3698
+ 20 156
= 3700 2757
imp 3701 40
imp 41 3702
all 3703
= 999 2
imp 3705 88
ind 41
subst 3308 2 0 1042 267
subst 212 999 0 3708 2778
intro 3709
mp 3706 3707 3710
= 2844 12
inj 28 11
law 3713
+ 96 9
= 3715 0
subst 3716 2757 12 3461 267
= 0 3715
addS 20 0
law 3719
refl 3700
law 3721
subst 3718 3700 2844 3720 3722
subst 2847 3700 12 3717 3723
mp 3712 3714 3724
mp 39 267 3725
intro 3726
intro 3727
gen 3728
mp 3704 3711 3729
gen 3730
gen 3731
mp 44 3699 3732
intro 3733
+ 96 21
= 3735 0
+ 2275 0
+ 2276 0
+ 20 97
= 3738 3739
spec 2979 20 2980
spec 3740 0 3741
= 373 16
spec 2860 8 2861
refl 22
law 3745
subst 3743 21 2275 3744 3746
subst 1573 3737 34 3742 3747
= 0 373
+ 96 28
= 1861 3750
= 2342 3149
all 3752
spec 26 20 267
spec 3753 8 3754
spec 3751 0 3755
subst 3749 22 23 3756 3746
subst 3736 22 34 3748 3757
gen 3758
gen 3759
gen 3760
mp 38 3734 3761
intro 3762
+ 20 16
+ 119 20
= 0 3765
spec 3753 0 3754
spec 2978 8 3767
refl 29
law 3769
subst 3766 29 3764 3768 3770
= 3735 97
refl 23
law 3773
subst 3772 11 16 2786 3774
subst 3736 3764 29 3771 3775
subst 1573 23 29 3776 3756
gen 3777
gen 3778
gen 3779
mp 33 3763 3780
intro 3781
+ 21 156
+ 20 2757
= 3783 3784
imp 24 3785
all 3786
+ 11 1
+ 8 2
= 3788 3789
ind 24
+ 21 1
= 3792 0
= 21 28
= 0 999
refl 2
law 3796
subst 3795 2 0 1042 3797
refl 11
law 3799
subst 3794 0 2 3798 3800
add0 11
law 3802
subst 3793 11 3789 3801 3803
mp 3790 3791 3804
+ 213 9
= 3806 0
s 23
s 3735
= 3809 0
+ 20 12
+ 96 3409
= 3812 97
= 0 2771
subst 3814 2757 12 3461 2817
refl 3811
law 3816
subst 3813 12 2757 3815 3817
= 0 3812
addS 20 11
law 3820
subst 3819 3811 3808 3821 3817
subst 3810 3811 3784 3818 3822
= 374 156
refl 429
law 3825
subst 3824 22 23 267 3826
subst 1466 3808 3784 3823 3827
addS 21 0
law 3829
subst 3807 429 3784 3828 3830
intro 3831
gen 3832
mp 3787 3805 3833
gen 3834
gen 3835
mp 27 3782 3836
intro 3837
+ 156 8
= 2757 3839
imp 17 3840
all 3841
= 2 5
ind 17
= 0 993
refl 5
law 3846
subst 3845 5 0 2238 3847
subst 3306 0 5 3848 1042
mp 3843 3844 3849
= 3409 0
s 16
+ 9 20
= 0 3853
spec 14 0 267
spec 13 8 3855
refl 3839
law 3857
subst 3854 3839 3852 3856 3858
= 3409 156
refl 12
law 3861
subst 3860 11 16 267 3862
subst 3851 3852 3839 3859 3863
subst 2772 12 3839 3864 3461
intro 3865
gen 3866
mp 3842 3850 3867
gen 3868
mp 19 3838 3869
intro 3870
+ 9 156
s 2757
= 3872 3873
imp 13 3874
all 3875
+ 156 1
= 3877 2258
ind 13
+ 9 1
= 3880 0
subst 2726 0 2 3798 2000
add0 156
law 3883
subst 3881 156 2258 3882 3884
mp 3878 3879 3885
+ 139 9
= 3887 0
s 10
s 2773
= 3890 0
s 12
s 3409
= 3893 156
refl 3892
law 3895
subst 3894 12 2757 3815 3896
= 3890 156
refl 3889
law 3899
subst 3898 10 12 267 3900
subst 3891 3892 3873 3897 3901
addS 9 0
law 3903
subst 3888 3889 3873 3902 3904
intro 3905
gen 3906
mp 3876 3886 3907
gen 3908
mp 15 3871 3909
intro 3910
+ 1 156
= 3912 156
imp 6 3913
all 3914
ind 6
mp 770 3916 1007
+ 1 9
= 3918 0
s 5
s 993
= 3921 156
refl 3920
law 3923
subst 3922 5 0 267 3924
addS 1 0
law 3926
subst 3919 3920 156 3925 3927
intro 3928
gen 3929
mp 3915 3917 3930
mp 7 3911 3931
intro 3932
gen 1042
mp 4 3933 3934"
open AntiPA.ReplayBlock
theorem goalOk : allowed AntiPA.Theory.pa target := by decide +kernel
noncomputable def part0 := take AntiPA.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take AntiPA.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take AntiPA.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done AntiPA.Theory.pa target part2.rest := by decide +kernel
theorem verified : AntiPA.accept AntiPA.Theory.pa target certificate := 
  finish AntiPA.Theory.pa target certificate goalOk
    (link AntiPA.Theory.pa target (start certificate) 23 result0
    (link AntiPA.Theory.pa target part0.rest 11 result1
    (link AntiPA.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → False)) → False) → ((n1 + n2) = n0)) → ((((n1 + n2) = n0) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → False)) → False)) → False)) → False)))) :=
  AntiPA.export_negative verified AntiPA.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) ∧ (((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0)))) → ((n1 + n2) = n0)) ∧ (((n1 + n2) = n0) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) ∧ (((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))))))))) :=
  AntiPA.export_correct verified AntiPA.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end AntiPAReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace AntiPAReplay
open AntiPA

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

end AntiPAReplay
