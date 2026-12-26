import ListOptionShape
import FinDecision
namespace Peanlib.OptionReachExact
open Peanlib.FinTableBase Peanlib.FinCountClean Peanlib.ListBoolCount Peanlib.ListOptionShape Peanlib.NatCountPA
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
abbrev ReachLaw:=∀ a b c d n:Nat,Steps a b c d n→Cell c d 0 0→Bits a b n→
  ∀ k y z,NLe k n→Cell c d k y→NLe z y→NEx (fun i=>NPair (NLe i k) (Cell c d i z))
abbrev Cert:=NPair Peanlib.ListBoolCount.Cert ReachLaw
theorem listCert (c:Cert) : Peanlib.ListBoolCount.Cert := fun no=>c (fun h _=>h no)
theorem reachLaw (c:Cert) : ReachLaw := fun a b x y n st ini bits k value z hk hv hz no=>
  c (fun _ h=>h a b x y n st ini bits k value z hk hv hz no)
theorem prefixReach (cert:Cert) {α:Type u} (p:α→Bool) (l:List α) (k:Nat) (hk:k≤l.countP p) :
    ∃ i:Nat,i<l.length+1 ∧ tally (readBool p l) i=k := by
  letI : Decidable (∃ i:Nat,i<l.length+1 ∧ tally (readBool p l) i=k) :=
    Peanlib.FinDecision.existsLT (p:=fun i=>tally (readBool p l) i=k) (l.length+1)
  apply Decidable.byContradiction
  intro no
  let F:=readBool p l
  apply tableExists (append (listCert cert)) F l.length
  intro a ha
  apply ha
  intro b t
  apply tableExists (append (listCert cert)) (tally F) (l.length+1)
  intro c hc
  apply hc
  intro d u
  have H:=reachLaw cert a b c d l.length (stepsCode F t u)
    (u 0 ((nLtIff _ _).mpr (Nat.succ_pos _))) (bitsCode p l t)
    l.length (tally F l.length) k ((nLeIff _ _).mpr (Nat.le_refl _))
    (u _ ((nLtIff _ _).mpr (Nat.lt_succ_self _)))
    ((nLeIff _ _).mpr ((countTally p l) ▸ hk))
  exact H (fun i hi=>hi (fun hb hc=>by
    have hi': i<l.length+1 := Nat.lt_succ_of_le ((nLeIff _ _).mp hb)
    exact no ⟨i,hi',(cellUnique hc (u i ((nLtIff _ _).mpr hi'))).symm⟩))
theorem countStep {α:Type u} (p:α→Bool) (a:α) (l:List α) :
    (a::l).countP p=bit p a+l.countP p := by
  exact (countTally p (a::l)).trans ((tallyCons p a l l.length).trans
    (congrArg (Nat.add (bit p a)) (countTally p l).symm))
theorem takeTally {α:Type u} (p:α→Bool) (l:List α) (i:Nat) (hi:i≤l.length) :
    (l.take i).countP p=tally (readBool p l) i := by
  induction l generalizing i with
  | nil=>have e:=Nat.eq_zero_of_le_zero hi;subst i;rfl
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      change (a::l.take i).countP p=tally (readBool p (a::l)) (i+1)
      rw [countStep,tallyCons,ih i (Nat.le_of_succ_le_succ hi)]
theorem sliceAppend {α:Type u} (l:List α) (i:Nat) : l.take i++l.drop i=l := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons a) (ih i)
theorem splitCount (cert:Cert) {α:Type u} (p:α→Bool) (l:List α) (k:Nat) (hk:k≤l.countP p) :
    ∃ u v:List α,l=u++v ∧ u.countP p=k := by
  obtain ⟨i,hi,e⟩:=prefixReach cert p l k hk
  exact ⟨l.take i,l.drop i,(sliceAppend l i).symm,(takeTally p l i (Nat.le_of_lt_succ hi)).trans e⟩
theorem reduceAppend {α:Type u} (l r:List (Option α)) : (l++r).reduceOption=l.reduceOption++r.reduceOption := by
  induction l with
  | nil=>rfl
  | cons a l ih=>cases a with | none=>exact ih | some a=>exact congrArg (List.cons a) ih
theorem appLength {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm
theorem splitLength (cert:Cert) {α:Type u} (l:List (Option α)) (k:Nat) (hk:k≤l.reduceOption.length) :
    ∃ u v:List (Option α),l=u++v ∧ u.reduceOption.length=k := by
  obtain ⟨u,v,e,h⟩:=splitCount cert Option.isSome l k ((reduceCount l) ▸ hk)
  exact ⟨u,v,e,(reduceCount u).trans h⟩
theorem appendEqParts {α:Type u} (l r p q:List α) (hl:l.length=p.length) (he:l++r=p++q) :
    l=p∧r=q := by
  induction l generalizing p with
  | nil=>cases p with | nil=>exact ⟨rfl,he⟩ | cons a p=>exact False.elim (nomatch hl)
  | cons a l ih=>
    cases p with
    | nil=>exact False.elim (nomatch hl)
    | cons b p=>
      have hh:=List.cons.inj he
      obtain ⟨h1,h2⟩:=ih p (Nat.succ.inj hl) hh.2
      exact ⟨congrArg₂ List.cons hh.1 h1,h2⟩
theorem appendIff (cert:Cert) {α:Type u} (l:List (Option α)) (p q:List α) :
    l.reduceOption=p++q↔∃ u v:List (Option α),l=u++v∧u.reduceOption=p∧v.reduceOption=q := by
  constructor
  · intro h
    have hk:p.length≤l.reduceOption.length := (congrArg List.length h).symm ▸ ((appLength p q).symm ▸ Nat.le_add_right p.length q.length)
    obtain ⟨u,v,e,hu⟩:=splitLength cert l p.length hk
    have he:u.reduceOption++v.reduceOption=p++q:=(reduceAppend u v).symm.trans ((congrArg List.reduceOption e).symm.trans h)
    obtain ⟨h1,h2⟩:=appendEqParts u.reduceOption v.reduceOption p q hu he
    exact ⟨u,v,e,h1,h2⟩
  · intro ⟨u,v,h,h1,h2⟩
    exact (congrArg List.reduceOption h).trans ((reduceAppend u v).trans (congrArg₂ List.append h1 h2))
theorem allNoneRep {α:Type u} (l:List (Option α)) (h:∀ x∈l,x=none) :
    l=List.replicate l.length none := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg₂ List.cons (h a (.head _)) (ih (fun x hx=>h x (.tail _ hx)))
theorem allRepNone {α:Type u} (n:Nat) (x:Option α) (h:x∈List.replicate n none) : x=none := by
  induction n with
  | zero=>nomatch h
  | succ n ih=>cases h with | head=>rfl | tail _ h=>exact ih h
theorem cancelRight {a b c:Nat} (h:a+c=b+c) : a=b := by
  induction c with
  | zero=>exact h
  | succ c ih=>exact ih (Nat.succ.inj h)
theorem nilIff (cert:Cert) {α:Type u} (l:List (Option α)) :
    l.reduceOption=[]↔∃ n:Nat,l=List.replicate n none := by
  have rel:=optionPartition (listCert cert) l
  have eqCount:(l.filter Option.isNone).length=l.countP Option.isNone :=
    (filterTally Option.isNone l).trans (countTally Option.isNone l).symm
  constructor
  · intro h
    rw [h] at rel
    change l.length=0+(l.filter Option.isNone).length at rel
    rw [Nat.zero_add] at rel
    have full:=rel.trans eqCount
    refine ⟨l.length,allNoneRep l ?_⟩
    intro a ha
    cases a with
    | none=>rfl
    | some x=>
      have lt: l.countP Option.isNone<l.length:=(ltLength (listCert cert) l Option.isNone).mpr ⟨some x,ha,rfl⟩
      exact False.elim (Nat.ne_of_lt lt full.symm)
  · intro ⟨n,h⟩
    have full:=fullEq (listCert cert) Option.isNone l (fun a ha=>by
      have hm:=Eq.mp (congrArg (fun s=>a∈s) h) ha
      rw [allRepNone n a hm];rfl)
    have e:(l.filter Option.isNone).length=l.length:=eqCount.trans full
    rw [e] at rel
    have zero:l.reduceOption.length=0:=by
      have h':l.reduceOption.length+l.length=0+l.length:=rel.symm.trans (Nat.zero_add _).symm
      exact cancelRight h'
    cases hr:l.reduceOption with
    | nil=>rfl
    | cons a r=>rw [hr] at zero;nomatch zero
theorem replicateNone (cert:Cert) {α:Type u} (n:Nat) : (List.replicate n (@none α)).reduceOption=[] :=
  (nilIff cert _).mpr ⟨n,rfl⟩
theorem singletonIff (cert:Cert) {α:Type u} (l:List (Option α)) (a:α) :
    l.reduceOption=[a]↔∃ m n:Nat,l=List.replicate m none++some a::List.replicate n none := by
  constructor
  · intro h
    induction l with
    | nil=>nomatch h
    | cons b l ih=>
      cases b with
      | none=>
        obtain ⟨m,n,he⟩:=ih h
        exact ⟨m+1,n,congrArg (List.cons none) he⟩
      | some b=>
        have hh:=List.cons.inj h
        obtain ⟨n,he⟩:=(nilIff cert l).mp hh.2
        exact ⟨0,n,congrArg₂ List.cons (congrArg some hh.1) he⟩
  · intro ⟨m,n,h⟩
    rw [h,reduceAppend,replicateNone cert]
    change a::(List.replicate n none).reduceOption=[a]
    rw [replicateNone cert]
theorem concatEq {α:Type u} (l:List α) (a:α) : l.concat a=l++[a] := by
  induction l with | nil=>rfl | cons b l ih=>exact congrArg (List.cons b) ih
theorem assoc {α:Type u} (l r s:List α) : (l++r)++s=l++(r++s) := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem appNil {α:Type u} (l:List α) : l++[]=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem concatIff (cert:Cert) {α:Type u} (l:List (Option α)) (p:List α) (a:α) :
    l.reduceOption=p.concat a↔∃ u v:List (Option α),l=u++some a::v∧u.reduceOption=p∧v.reduceOption=[] := by
  rw [concatEq]
  constructor
  · intro h
    obtain ⟨u,s,e,hu,hs⟩:=(appendIff cert l p [a]).mp h
    obtain ⟨m,n,es⟩:=(singletonIff cert s a).mp hs
    refine ⟨u++List.replicate m none,List.replicate n none,?_,?_,replicateNone cert n⟩
    · exact e.trans ((congrArg (List.append u) es).trans (assoc u (List.replicate m none) _).symm)
    · exact (reduceAppend u (List.replicate m none)).trans ((congrArg₂ List.append hu (replicateNone cert m)).trans (appNil p))
  · intro ⟨u,v,e,hu,hv⟩
    exact (congrArg List.reduceOption e).trans ((reduceAppend u (some a::v)).trans (congrArg₂ List.append hu (congrArg (List.cons a) hv)))
theorem memSplit {α:Type u} (a:α) {l:List α} (h:a∈l) : ∃ p q:List α,l=p++a::q := by
  induction h with
  | head=>exact ⟨[],_,rfl⟩
  | tail b h ih=>obtain ⟨p,q,e⟩:=ih;exact ⟨b::p,q,congrArg (List.cons b) e⟩
theorem memAppendLeft {α:Type u} {a:α} {l:List α} (r:List α) (h:a∈l) : a∈l++r := by
  induction h with | head=>exact .head _ | tail b h ih=>exact .tail b ih
theorem memAppendRight {α:Type u} {a:α} (p:List α) {l:List α} (h:a∈l) : a∈p++l := by
  induction p with | nil=>exact h | cons b p ih=>exact .tail b ih
theorem memIff (cert:Cert) {α:Type u} (a:α) (l:List (Option α)) :
    a∈l.reduceOption↔some a∈l := by
  constructor
  · intro h
    obtain ⟨p,q,e⟩:=memSplit a h
    obtain ⟨u,v,he,hu,hv⟩:=(appendIff cert l p (a::q)).mp e
    obtain ⟨r,s,hv',hr,hs⟩:=(appendIff cert v [a] q).mp hv
    obtain ⟨m,n,er⟩:=(singletonIff cert r a).mp hr
    have hm:some a∈r:=Eq.mp (congrArg (fun l=>some a∈l) er.symm) (memAppendRight (List.replicate m none) (.head _))
    exact Eq.mp (congrArg (fun l=>some a∈l) he.symm) (memAppendRight u
      (Eq.mp (congrArg (fun l=>some a∈l) hv'.symm) (memAppendLeft s hm)))
  · intro h
    obtain ⟨p,q,e⟩:=memSplit (some a) h
    exact Eq.mp (congrArg (fun l=>a∈l) ((congrArg List.reduceOption e).trans (reduceAppend p (some a::q))).symm)
      (memAppendRight p.reduceOption (.head _))
-- Clean stock structurally recursive optional read; exact native source matching is
-- separately confirmed by the grouped Kernel.isDefEq/typed-let gate.
def readOpt {α:Type u} : List α→Nat→Option α
  | [], _=>none
  | a::_,0=>some a
  | _::l,i+1=>readOpt l i
theorem memIndexIff {α:Type u} (a:α) (l:List α) :
    a∈l↔∃ i:Nat,readOpt l i=some a := by
  induction l with
  | nil=>
    constructor
    · intro h;nomatch h
    · intro ⟨i,h⟩;cases i <;> exact False.elim (nomatch h)
  | cons b l ih=>
    constructor
    · intro h
      cases h with
      | head=>exact ⟨0,rfl⟩
      | tail _ h=>obtain ⟨i,hi⟩:=ih.mp h;exact ⟨i+1,hi⟩
    · intro ⟨i,hi⟩
      cases i with
      | zero=>
        have e:some b=some a:=hi
        exact Eq.mp (congrArg (fun x=>x∈b::l) (Option.some.inj e)) (.head _)
      | succ i=>exact .tail b (ih.mpr ⟨i,hi⟩)
theorem getQReachIff (cert:Cert) {α:Type u} (a:α) (l:List (Option α)) :
    (∃ i:Nat,readOpt l i=some (some a))↔∃ i:Nat,readOpt l.reduceOption i=some a :=
  (memIndexIff (some a) l).symm.trans ((memIff cert a l).symm.trans (memIndexIff a l.reduceOption))

end Peanlib.OptionReachExact
#print axioms Peanlib.OptionReachExact.prefixReach
#print axioms Peanlib.OptionReachExact.splitCount
#print axioms Peanlib.OptionReachExact.splitLength
#print axioms Peanlib.OptionReachExact.appendIff
#print axioms Peanlib.OptionReachExact.nilIff
#print axioms Peanlib.OptionReachExact.replicateNone
#print axioms Peanlib.OptionReachExact.singletonIff
#print axioms Peanlib.OptionReachExact.concatIff

#print axioms Peanlib.OptionReachExact.memIff
#print axioms Peanlib.OptionReachExact.getQReachIff
