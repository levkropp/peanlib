import FinTableBase
import Mathlib.Data.Option.NAry
namespace Peanlib.OptionNAryExact
open Peanlib.FinTableBase Option Function
set_option linter.unusedVariables false
abbrev DistinctLaw:=¬(0:Nat)=1
abbrev MulZeroLaw:=∀ a:Nat,a*0=0
abbrev ZeroMulLaw:=∀ a:Nat,0*a=0
abbrev MulOneLaw:=∀ a:Nat,a*1=a
abbrev OneMulLaw:=∀ a:Nat,1*a=a
abbrev AssocLaw:=∀ a b c:Nat,(a*b)*c=a*(b*c)
abbrev CommLaw:=∀ a b:Nat,a*b=b*a
abbrev LeftCommLaw:=∀ a b c:Nat,a*(b*c)=b*(a*c)
abbrev RightCommLaw:=∀ a b c:Nat,(a*b)*c=(a*c)*b
abbrev ProdZeroLaw:=∀ a b:Nat,NLt a 2  →  a*b=0  →  (¬a=0)  →  b=0
abbrev ProdOneLLaw:=∀ a b:Nat,NLt a 2  →  a*b=1  →  a=1
abbrev ProdOneRLaw:=∀ a b:Nat,NLt b 2  →  a*b=1  →  b=1
abbrev IdemLaw:=∀ a:Nat,NLt a 2  →  a*a=a
abbrev Cert := NPair DistinctLaw (NPair MulZeroLaw (NPair ZeroMulLaw (NPair MulOneLaw (NPair OneMulLaw (NPair AssocLaw (NPair CommLaw (NPair LeftCommLaw (NPair RightCommLaw (NPair ProdZeroLaw (NPair ProdOneLLaw (NPair ProdOneRLaw (IdemLaw))))))))))))
theorem withLaws (c:Cert) (h:DistinctLaw  →  MulZeroLaw  →  ZeroMulLaw  →  MulOneLaw  →  OneMulLaw  →  AssocLaw  →  CommLaw  →  LeftCommLaw  →  RightCommLaw  →  ProdZeroLaw  →  ProdOneLLaw  →  ProdOneRLaw  →  IdemLaw  →  False) : False := c (fun dist q=>q (fun mz q=>q (fun zm q=>q (fun mo q=>q (fun om q=>q (fun assoc q=>q (fun comm q=>q (fun lc q=>q (fun rc q=>q (fun pz q=>q (fun pol q=>q (fun por idem=>h dist mz zm mo om assoc comm lc rc pz pol por idem))))))))))))

theorem distinct (c:Cert):(0:Nat)≠1 := fun h=>withLaws c (fun d _ _ _ _ _ _ _ _ _ _ _ _=>d h)
theorem mulZero (c:Cert) (a:Nat):a*0=0 := Decidable.byContradiction (fun no=>withLaws c (fun _ mz _ _ _ _ _ _ _ _ _ _ _=>no (mz a)))
theorem zeroMul (c:Cert) (a:Nat):0*a=0 := Decidable.byContradiction (fun no=>withLaws c (fun _ _ zm _ _ _ _ _ _ _ _ _ _=>no (zm a)))
theorem mulOne (c:Cert) (a:Nat):a*1=a := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ mo _ _ _ _ _ _ _ _ _=>no (mo a)))
theorem oneMul (c:Cert) (a:Nat):1*a=a := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ om _ _ _ _ _ _ _ _=>no (om a)))
theorem assoc (c:Cert) (a b d:Nat):(a*b)*d=a*(b*d) := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ aL _ _ _ _ _ _ _=>no (aL a b d)))
theorem comm (c:Cert) (a b:Nat):a*b=b*a := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ cL _ _ _ _ _ _=>no (cL a b)))
theorem leftComm (c:Cert) (a b d:Nat):a*(b*d)=b*(a*d) := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ lc _ _ _ _ _=>no (lc a b d)))
theorem rightComm (c:Cert) (a b d:Nat):(a*b)*d=(a*d)*b := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ rc _ _ _ _=>no (rc a b d)))
theorem prodZero (c:Cert) {a b:Nat} (h:a<2) (e:a*b=0) (ne:a≠0):b=0 := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ pz _ _ _=>no (pz a b ((nLtIff _ _).mpr h) e ne)))
theorem prodOneL (c:Cert) {a b:Nat} (h:a<2) (e:a*b=1):a=1 := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ po _ _=>no (po a b ((nLtIff _ _).mpr h) e)))
theorem prodOneR (c:Cert) {a b:Nat} (h:b<2) (e:a*b=1):b=1 := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ po _=>no (po a b ((nLtIff _ _).mpr h) e)))
theorem idem (c:Cert) {a:Nat} (h:a<2):a*a=a := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ _ _ _ _ _ _ _ idm=>no (idm a ((nLtIff _ _).mpr h))))

def tag {α:Type u} : Option α  →  Nat | none=>0 | some _=>1
theorem tagBound {α:Type u} (a:Option α):tag a<2 := by
  cases a
  · exact (by decide : 0<2)
  · exact (by decide : 1<2)
theorem tagZeroNone (c:Cert) {α:Type u} (a:Option α) (h:tag a=0):a=none := by
 cases a with
 | none=>rfl
 | some a=>exact False.elim (distinct c h.symm)
theorem tagOneSome (c:Cert) {α:Type u} (a:Option α) (h:tag a=1):∃ x,a=some x := by
 cases a with
 | none=>exact False.elim (distinct c h)
 | some a=>exact ⟨a,rfl⟩
theorem tagMap {α:Type u} {β:Type v} (f:α → β) (a:Option α):tag (a.map f)=tag a := by cases a <;> rfl
theorem tagMap2 {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (a:Option α) (b:Option β):tag (Option.map₂ f a b)=tag a*tag b := by cases a <;> cases b <;> rfl
theorem tagApp {α β:Type u} (f:Option (α → β)) (a:Option α):tag (f <*> a)=tag f*tag a := by cases f <;> cases a <;> rfl
theorem optionEq (c:Cert) {α:Type u} {a b:Option α} (ht:tag a=tag b) (hp:∀ x y,a=some x → b=some y → x=y):a=b := by
 cases a with
 | none=>cases b with
   | none=>rfl
   | some b=>exact False.elim (distinct c ht)
 | some a=>cases b with
   | none=>exact False.elim (distinct c ht.symm)
   | some b=>exact congrArg some (hp a b rfl rfl)

macro "tags" : tactic => `(tactic| repeat first | rw [tagMap2] | rw [tagMap] | rw [tagApp])

theorem map2Def (c:Cert) {α β γ:Type u} (f:α → β → γ) (a:Option α) (b:Option β) : Option.map₂ f a b=f <$> a <*> b := by
 apply optionEq c
 · tags
   change tag a*tag b=tag (a.map f)*tag b
   rw [tagMap]
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy <;> rfl

theorem map2Some (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (a:α) (b:β) : Option.map₂ f (some a) (some b)=some (f a b) := by
 apply optionEq c
 · rw [tagMap2];exact oneMul c 1
 · intro x y hx hy;cases hx;cases hy;rfl

theorem map2NoneLeft (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (b:Option β) : Option.map₂ f none b=none := by
 apply tagZeroNone c
 rw [tagMap2];exact zeroMul c (tag b)

theorem map2NoneRight (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (a:Option α) : Option.map₂ f a none=none := by
 apply tagZeroNone c
 rw [tagMap2];exact mulZero c (tag a)

theorem map2CoeLeft (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (a:α) (b:Option β) : Option.map₂ f (some a) b=b.map (fun b=>f a b) := by
 apply optionEq c
 · rw [tagMap2,tagMap];exact oneMul c (tag b)
 · cases b <;> intro x y hx hy <;> cases hx <;> cases hy <;> rfl

theorem map2CoeRight (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (a:Option α) (b:β) : Option.map₂ f a (some b)=a.map (fun a=>f a b) := by
 apply optionEq c
 · rw [tagMap2,tagMap];exact mulOne c (tag a)
 · cases a <;> intro x y hx hy <;> cases hx <;> cases hy <;> rfl

theorem memEq {α:Type u} (a:α) (x:Option α) : a∈x ↔ x=some a := Iff.rfl

theorem map2SomeIff (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (a:Option α) (b:Option β) (x:γ) :
 Option.map₂ f a b=some x ↔ ∃ a' b',a'∈a∧b'∈b∧f a' b'=x := by
 constructor
 · intro h
   have htag : tag a*tag b=1 := (tagMap2 f a b).symm.trans (congrArg tag h)
   obtain ⟨a',ha⟩:=tagOneSome c a (prodOneL c (tagBound a) htag)
   obtain ⟨b',hb⟩:=tagOneSome c b (prodOneR c (tagBound b) htag)
   subst a;subst b
   exact ⟨a',b',rfl,rfl,Option.some.inj h⟩
 · intro h;obtain ⟨a',b',ha,hb,hf⟩:=h
   have ea: a=some a':=(memEq a' a).mp ha
   have eb: b=some b':=(memEq b' b).mp hb
   subst a;subst b
   exact (map2Some c f a' b').trans (congrArg some hf)

theorem map2MemIff (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (a:Option α) (b:Option β) (x:γ) :
 x∈Option.map₂ f a b ↔ ∃ a' b',a'∈a∧b'∈b∧f a' b'=x := (memEq x _).trans (map2SomeIff c f a b x)

theorem map2NoneIff (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (a:Option α) (b:Option β) : Option.map₂ f a b=none ↔ a=none∨b=none := by
 constructor
 · intro h
   have htag:tag a*tag b=0:=(tagMap2 f a b).symm.trans (congrArg tag h)
   by_cases ha:tag a=0
   · exact Or.inl (tagZeroNone c a ha)
   · exact Or.inr (tagZeroNone c b (prodZero c (tagBound a) htag ha))
 · intro h;cases h with
   | inl ha=>subst a;exact map2NoneLeft c f b
   | inr hb=>subst b;exact map2NoneRight c f a

theorem map2Swap (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (a:Option α) (b:Option β) : Option.map₂ f a b=Option.map₂ (fun b a=>f a b) b a := by
 apply optionEq c
 · tags;exact comm c (tag a) (tag b)
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy <;> rfl

theorem mapMap2 (c:Cert) {α β γ δ:Type*} (f:α → β → γ) (g:γ → δ) (a:Option α) (b:Option β) : (Option.map₂ f a b).map g=Option.map₂ (fun a b=>g (f a b)) a b := by
 apply optionEq c
 · tags
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy <;> rfl

theorem map2MapLeft (c:Cert) {α β γ δ:Type*} (f:γ → β → δ) (g:α → γ) (a:Option α) (b:Option β) : Option.map₂ f (a.map g) b=Option.map₂ (fun a b=>f (g a) b) a b := by
 apply optionEq c
 · tags
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy <;> rfl

theorem map2MapRight (c:Cert) {α β γ δ:Type*} (f:α → γ → δ) (g:β → γ) (a:Option α) (b:Option β) : Option.map₂ f a (b.map g)=Option.map₂ (fun a b=>f a (g b)) a b := by
 apply optionEq c
 · tags
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy <;> rfl

theorem map2Curry (c:Cert) {α β γ:Type*} (f:α×β → γ) (a:Option α) (b:Option β) : Option.map₂ (Function.curry f) a b=(Option.map₂ Prod.mk a b).map f := by
 apply optionEq c
 · tags
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy <;> rfl

theorem mapUncurry (c:Cert) {α β γ:Type*} (f:α → β → γ) (x:Option (α×β)) : x.map (Function.uncurry f)=Option.map₂ f (x.map Prod.fst) (x.map Prod.snd) := by
 apply optionEq c
 · tags;exact (idem c (tagBound x)).symm
 · cases x <;> intro a b hx hy <;> cases hx <;> cases hy <;> rfl

variable {α β γ δ ε α' β' δ' ε':Type*}

theorem map2Assoc (k:Cert) {f:δ → γ → ε} {g:α → β → δ} {f':α → ε' → ε} {g':β → γ → ε'} (a:Option α) (b:Option β) (c:Option γ)
 (h:∀ a b c,f (g a b) c=f' a (g' b c)) : Option.map₂ f (Option.map₂ g a b) c=Option.map₂ f' a (Option.map₂ g' b c) := by
 apply optionEq k
 · tags;exact assoc k (tag a) (tag b) (tag c)
 · cases a <;> cases b <;> cases c <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _ _

theorem map2Comm (k:Cert) {f:α → β → γ} {g:β → α → γ} (a:Option α) (b:Option β) (h:∀ a b,f a b=g b a) : Option.map₂ f a b=Option.map₂ g b a := by
 apply optionEq k
 · tags;exact comm k (tag a) (tag b)
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _

theorem map2LeftComm (k:Cert) {f:α → δ → ε} {g:β → γ → δ} {f':α → γ → δ'} {g':β → δ' → ε} (a:Option α) (b:Option β) (c:Option γ)
 (h:∀ a b c,f a (g b c)=g' b (f' a c)) : Option.map₂ f a (Option.map₂ g b c)=Option.map₂ g' b (Option.map₂ f' a c) := by
 apply optionEq k
 · tags;exact leftComm k (tag a) (tag b) (tag c)
 · cases a <;> cases b <;> cases c <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _ _

theorem map2RightComm (k:Cert) {f:δ → γ → ε} {g:α → β → δ} {f':α → γ → δ'} {g':δ' → β → ε} (a:Option α) (b:Option β) (c:Option γ)
 (h:∀ a b c,f (g a b) c=g' (f' a c) b) : Option.map₂ f (Option.map₂ g a b) c=Option.map₂ g' (Option.map₂ f' a c) b := by
 apply optionEq k
 · tags;exact rightComm k (tag a) (tag b) (tag c)
 · cases a <;> cases b <;> cases c <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _ _

theorem distrib (k:Cert) {f:α → β → γ} {g:γ → δ} {f':α' → β' → δ} {g1:α → α'} {g2:β → β'} (a:Option α) (b:Option β)
 (h:∀ a b,g (f a b)=f' (g1 a) (g2 b)) : (Option.map₂ f a b).map g=Option.map₂ f' (a.map g1) (b.map g2) := by
 apply optionEq k
 · tags
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _

theorem distribLeft (k:Cert) {f:α → β → γ} {g:γ → δ} {f':α' → β → δ} {g':α → α'} (a:Option α) (b:Option β)
 (h:∀ a b,g (f a b)=f' (g' a) b) : (Option.map₂ f a b).map g=Option.map₂ f' (a.map g') b := by
 apply optionEq k
 · tags
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _

theorem distribRight (k:Cert) {f:α → β → γ} {g:γ → δ} {f':α → β' → δ} {g':β → β'} (a:Option α) (b:Option β)
 (h:∀ a b,g (f a b)=f' a (g' b)) : (Option.map₂ f a b).map g=Option.map₂ f' a (b.map g') := by
 apply optionEq k
 · tags
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _

theorem mapLeftComm (k:Cert) {f:α' → β → γ} {g:α → α'} {f':α → β → δ} {g':δ → γ} (a:Option α) (b:Option β)
 (h:∀ a b,f (g a) b=g' (f' a b)) : Option.map₂ f (a.map g) b=(Option.map₂ f' a b).map g' := by
 apply optionEq k
 · tags
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _

theorem mapRightComm (k:Cert) {f:α → β' → γ} {g:β → β'} {f':α → β → δ} {g':δ → γ} (a:Option α) (b:Option β)
 (h:∀ a b,f a (g b)=g' (f' a b)) : Option.map₂ f a (b.map g)=(Option.map₂ f' a b).map g' := by
 apply optionEq k
 · tags
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _

theorem antiDistrib (k:Cert) {f:α → β → γ} {g:γ → δ} {f':β' → α' → δ} {g1:β → β'} {g2:α → α'} (a:Option α) (b:Option β)
 (h:∀ a b,g (f a b)=f' (g1 b) (g2 a)) : (Option.map₂ f a b).map g=Option.map₂ f' (b.map g1) (a.map g2) := by
 apply optionEq k
 · tags;exact comm k (tag a) (tag b)
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _

theorem antiDistribLeft (k:Cert) {f:α → β → γ} {g:γ → δ} {f':β' → α → δ} {g':β → β'} (a:Option α) (b:Option β)
 (h:∀ a b,g (f a b)=f' (g' b) a) : (Option.map₂ f a b).map g=Option.map₂ f' (b.map g') a := by
 apply optionEq k
 · tags;exact comm k (tag a) (tag b)
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _

theorem antiDistribRight (k:Cert) {f:α → β → γ} {g:γ → δ} {f':β → α' → δ} {g':α → α'} (a:Option α) (b:Option β)
 (h:∀ a b,g (f a b)=f' b (g' a)) : (Option.map₂ f a b).map g=Option.map₂ f' b (a.map g') := by
 apply optionEq k
 · tags;exact comm k (tag a) (tag b)
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _

theorem mapLeftAntiComm (k:Cert) {f:α' → β → γ} {g:α → α'} {f':β → α → δ} {g':δ → γ} (a:Option α) (b:Option β)
 (h:∀ a b,f (g a) b=g' (f' b a)) : Option.map₂ f (a.map g) b=(Option.map₂ f' b a).map g' := by
 apply optionEq k
 · tags;exact comm k (tag a) (tag b)
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _

theorem mapRightAntiComm (k:Cert) {f:α → β' → γ} {g:β → β'} {f':β → α → δ} {g':δ → γ} (a:Option α) (b:Option β)
 (h:∀ a b,f a (g b)=g' (f' b a)) : Option.map₂ f a (b.map g)=(Option.map₂ f' b a).map g' := by
 apply optionEq k
 · tags;exact comm k (tag a) (tag b)
 · cases a <;> cases b <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _ _

theorem leftIdentity (k:Cert) {f:α → β → β} (a:α) (h:∀ b,f a b=b) (o:Option β) : Option.map₂ f (some a) o=o := by
 apply optionEq k
 · tags;exact oneMul k (tag o)
 · cases o <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _

theorem rightIdentity (k:Cert) {f:α → β → α} (b:β) (h:∀ a,f a b=a) (o:Option α) : Option.map₂ f o (some b)=o := by
 apply optionEq k
 · tags;exact mulOne k (tag o)
 · cases o <;> intro x y hx hy <;> cases hx <;> cases hy
   exact h _
end Peanlib.OptionNAryExact
#print axioms Peanlib.OptionNAryExact.withLaws
#print axioms Peanlib.OptionNAryExact.distinct
#print axioms Peanlib.OptionNAryExact.mulZero
#print axioms Peanlib.OptionNAryExact.zeroMul
#print axioms Peanlib.OptionNAryExact.mulOne
#print axioms Peanlib.OptionNAryExact.oneMul
#print axioms Peanlib.OptionNAryExact.assoc
#print axioms Peanlib.OptionNAryExact.comm
#print axioms Peanlib.OptionNAryExact.leftComm
#print axioms Peanlib.OptionNAryExact.rightComm
#print axioms Peanlib.OptionNAryExact.prodZero
#print axioms Peanlib.OptionNAryExact.prodOneL
#print axioms Peanlib.OptionNAryExact.prodOneR
#print axioms Peanlib.OptionNAryExact.idem
#print axioms Peanlib.OptionNAryExact.tag
#print axioms Peanlib.OptionNAryExact.tagBound
#print axioms Peanlib.OptionNAryExact.tagZeroNone
#print axioms Peanlib.OptionNAryExact.tagOneSome
#print axioms Peanlib.OptionNAryExact.tagMap
#print axioms Peanlib.OptionNAryExact.tagMap2
#print axioms Peanlib.OptionNAryExact.tagApp
#print axioms Peanlib.OptionNAryExact.optionEq
#print axioms Peanlib.OptionNAryExact.map2Def
#print axioms Peanlib.OptionNAryExact.map2Some
#print axioms Peanlib.OptionNAryExact.map2NoneLeft
#print axioms Peanlib.OptionNAryExact.map2NoneRight
#print axioms Peanlib.OptionNAryExact.map2CoeLeft
#print axioms Peanlib.OptionNAryExact.map2CoeRight
#print axioms Peanlib.OptionNAryExact.memEq
#print axioms Peanlib.OptionNAryExact.map2SomeIff
#print axioms Peanlib.OptionNAryExact.map2MemIff
#print axioms Peanlib.OptionNAryExact.map2NoneIff
#print axioms Peanlib.OptionNAryExact.map2Swap
#print axioms Peanlib.OptionNAryExact.mapMap2
#print axioms Peanlib.OptionNAryExact.map2MapLeft
#print axioms Peanlib.OptionNAryExact.map2MapRight
#print axioms Peanlib.OptionNAryExact.map2Curry
#print axioms Peanlib.OptionNAryExact.mapUncurry
#print axioms Peanlib.OptionNAryExact.map2Assoc
#print axioms Peanlib.OptionNAryExact.map2Comm
#print axioms Peanlib.OptionNAryExact.map2LeftComm
#print axioms Peanlib.OptionNAryExact.map2RightComm
#print axioms Peanlib.OptionNAryExact.distrib
#print axioms Peanlib.OptionNAryExact.distribLeft
#print axioms Peanlib.OptionNAryExact.distribRight
#print axioms Peanlib.OptionNAryExact.mapLeftComm
#print axioms Peanlib.OptionNAryExact.mapRightComm
#print axioms Peanlib.OptionNAryExact.antiDistrib
#print axioms Peanlib.OptionNAryExact.antiDistribLeft
#print axioms Peanlib.OptionNAryExact.antiDistribRight
#print axioms Peanlib.OptionNAryExact.mapLeftAntiComm
#print axioms Peanlib.OptionNAryExact.mapRightAntiComm
#print axioms Peanlib.OptionNAryExact.leftIdentity
#print axioms Peanlib.OptionNAryExact.rightIdentity
