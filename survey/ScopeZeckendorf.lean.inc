namespace Peanlib.ScopeListSum
open Peanlib.GreatestFibView
abbrev ZFib := Peanlib.Compare.nFib
abbrev ZSearch := Peanlib.GreatestFibView.SearchPA
abbrev zFib := Peanlib.Compare.fibNat
abbrev zGF := Peanlib.GreatestFibView.cleanGreatestFib
abbrev zSub (n k r : Nat) := (((NLe k n → k + r = n) → (NLe n k → r = 0) → False) → False)
structure ZeckLaws where
  total : ∀ n : Nat,NEx (ZFib n)
  low : ∀ n g a : Nat,ZSearch n g→ZFib g a→NLe a n
  high : ∀ n g b : Nat,ZSearch n g→ZFib (g+1) b→NLt n b
  searchLe : ∀ n g m a : Nat,ZSearch n g→ZFib m a→NPair (NLe m g→NLe a n) (NLe a n→NLe m g)
  searchLt : ∀ n g m a : Nat,ZSearch n g→ZFib m a→NPair (NLt g m→NLt n a) (NLt n a→NLt g m)
  residue : ∀ n g a r h k : Nat,n≠0→ZSearch n g→ZFib g a→zSub n a r→ZSearch r h→zSub g 2 k→NLe h k
  zero : ∀ n g : Nat,ZSearch n g→NPair (g=0→n=0) (n=0→g=0)
  positive : ∀ n x : Nat,NLt 0 n→ZFib n x→NLt 0 x
  mono : ∀ n m x y : Nat,NLe n m→ZFib n x→ZFib m y→NLe x y
  step : ∀ n z x y : Nat,ZFib (n+2) z→ZFib n x→ZFib (n+1) y→z=x+y

theorem zGraph (L : ZeckLaws) (n : Nat) : ZFib n (zFib n) := (Peanlib.Compare.nFibIff L.total n _).mpr rfl

theorem zSearchGraph (L : ZeckLaws) (n : Nat) : ZSearch n (zGF n) := searchGraph L.total n

theorem zFGLow (L : ZeckLaws) (n : Nat) : zFib (zGF n)≤n :=
  (nLeIff _ _).mp (L.low n (zGF n) _ (zSearchGraph L n) (zGraph L (zGF n)))

theorem zFGHigh (L : ZeckLaws) (n : Nat) : n<zFib (zGF n+1) :=
  (nLtIff _ _).mp (L.high n (zGF n) _ (zSearchGraph L n) (zGraph L (zGF n+1)))

theorem zGFLe (L : ZeckLaws) (n m : Nat) (h : zFib m≤n) : m≤zGF n := by
  apply Decidable.byContradiction
  intro bad
  apply L.searchLe n (zGF n) m (zFib m) (zSearchGraph L n) (zGraph L m)
  intro f g
  exact bad ((nLeIff _ _).mp (g ((nLeIff _ _).mpr h)))

theorem zGFLt (L : ZeckLaws) (n m : Nat) (h : n<zFib m) : zGF n<m := by
  apply Decidable.byContradiction
  intro bad
  apply L.searchLt n (zGF n) m (zFib m) (zSearchGraph L n) (zGraph L m)
  intro f g
  exact bad ((nLtIff _ _).mp (g ((nLtIff _ _).mpr h)))

theorem zGFGeTwo (L : ZeckLaws) (n : Nat) (h : 0<n) : 2≤zGF n := zGFLe L n 2 h

theorem zFibPos (L : ZeckLaws) (n : Nat) (h : 0<n) : 0<zFib n :=
  (nLtIff _ _).mp (L.positive n _ ((nLtIff _ _).mpr h) (zGraph L n))

theorem zFibMono (L : ZeckLaws) (n m : Nat) (h : n≤m) : zFib n≤zFib m :=
  (nLeIff _ _).mp (L.mono n m _ _ ((nLeIff _ _).mpr h) (zGraph L n) (zGraph L m))

theorem zFibStep (L : ZeckLaws) (n : Nat) : zFib (n+2)=zFib n+zFib (n+1) :=
  L.step n _ _ _ (zGraph L (n+2)) (zGraph L n) (zGraph L (n+1))

theorem zSubGraph (n k : Nat) : zSub n k (n-k) := (Peanlib.Compare.nsubIff n k _).mpr rfl

theorem zResidualBound (L : ZeckLaws) (n : Nat) (hn : 0<n) : zGF (n-zFib (zGF n))+2≤zGF n := by
  have b := (nLeIff _ _).mp (L.residue n (zGF n) (zFib (zGF n)) (n-zFib (zGF n)) (zGF (n-zFib (zGF n))) (zGF n-2)
    (Nat.ne_of_gt hn) (zSearchGraph L n) (zGraph L (zGF n)) (zSubGraph n _) (zSearchGraph L _) (zSubGraph (zGF n) 2))
  have e : (zGF n-2)+2=zGF n := (Nat.add_comm _ _).trans (addSub (zGFGeTwo L n hn))
  exact Eq.mp (congrArg (fun k=>zGF (n-zFib (zGF n))+2≤k) e) (Nat.add_le_add_right b 2)

theorem zTermValue (L : ZeckLaws) (n : Nat) (hn : 0<n) : n-zFib (zGF n)<n :=
  Nat.sub_lt hn (zFibPos L _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (zGFGeTwo L n hn)))

theorem zTermination (n : Nat) (hn : 0<n) : n-zFib (zGF n)<n := by
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro total rest
  apply rest
  intro low rest
  apply rest
  intro high rest
  apply rest
  intro searchLe rest
  apply rest
  intro searchLt rest
  apply rest
  intro residue rest
  apply rest
  intro zero rest
  apply rest
  intro positive rest
  apply rest
  intro mono step
  exact bad (zTermValue ⟨total,low,high,searchLe,searchLt,residue,zero,positive,mono,step⟩ n hn)

def cleanZeckStep (n : Nat) (rec : (y : Nat) → InvImage (fun x y : Nat=>x<y) (fun x : Nat=>x) y n→List Nat) : List Nat :=
  Nat.casesOn (motive:=fun n : Nat=>((y : Nat)→y<n→List Nat)→List Nat) n
    (fun _=>[]) (fun k r=>letI a:=zGF (k+1); a::r ((k+1)-zFib a) (zTermination _ (Nat.zero_lt_succ _))) rec

def cleanZeckendorf : Nat→List Nat := WellFounded.Nat.fix (fun x : Nat=>x) cleanZeckStep

theorem zeckGoSucc (fuel n : Nat) (h : n+1<fuel+1) :
    WellFounded.Nat.fix.go (fun x : Nat=>x) cleanZeckStep (fuel+1) (n+1) h =
      zGF (n+1)::WellFounded.Nat.fix.go (fun x : Nat=>x) cleanZeckStep fuel (n+1-zFib (zGF (n+1)))
      (Nat.lt_of_lt_of_le (zTermination _ (Nat.zero_lt_succ _)) (Nat.le_of_lt_succ h)) := rfl

theorem zeckGoCongr (f g n : Nat) (hf : n<f) (hg : n<g) :
    WellFounded.Nat.fix.go (fun x : Nat=>x) cleanZeckStep f n hf =
    WellFounded.Nat.fix.go (fun x : Nat=>x) cleanZeckStep g n hg := by
  induction f generalizing g n with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ hg)
    | succ g =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [zeckGoSucc,zeckGoSucc]
        exact congrArg (List.cons (zGF (n+1))) (ih _ _ _ _)

theorem zeckFuel (f n : Nat) (h : n<f) : cleanZeckendorf n=WellFounded.Nat.fix.go (fun x : Nat=>x) cleanZeckStep f n h := by
  unfold cleanZeckendorf WellFounded.Nat.fix
  exact zeckGoCongr _ _ _ _ _

theorem cleanZeckZero : cleanZeckendorf 0=[] := (zeckFuel 1 0 (Nat.zero_lt_succ _)).trans rfl

theorem cleanZeckSucc (n : Nat) : cleanZeckendorf (n+1)=zGF (n+1)::cleanZeckendorf (n+1-zFib (zGF (n+1))) := by
  have e := zeckFuel (n+2) (n+1) (Nat.lt_succ_self _)
  rw [zeckGoSucc] at e
  have tail := zeckFuel (n+1) (n+1-zFib (zGF (n+1))) (zTermination _ (Nat.zero_lt_succ _))
  exact e.trans (congrArg (List.cons (zGF (n+1))) tail.symm)

abbrev zRep (l : List Nat) := List.IsChain (fun a b : Nat=>b+2≤a) (l++[0])
abbrev zSum (l : List Nat) := sumNat (l.map zFib)

def zChainDec : (l : List Nat) → Decidable (List.IsChain (fun a b : Nat=>b+2≤a) l)
  | [] => .isTrue List.IsChain.nil
  | [a] => .isTrue (List.IsChain.singleton a)
  | a::b::l =>
    match (inferInstance : Decidable (b+2≤a)), zChainDec (b::l) with
    | .isTrue h, .isTrue t => .isTrue (List.IsChain.cons_cons h t)
    | .isFalse h, _ => .isFalse (fun e=>by cases e with | cons_cons q _ => exact h q)
    | _, .isFalse t => .isFalse (fun e=>by cases e with | cons_cons _ q => exact t q)

def zRepDec (l : List Nat) : Decidable (zRep l) := zChainDec (l++[0])

theorem zRepNil : zRep [] := List.IsChain.singleton 0

theorem zChainCons (a : Nat) (l : List Nat) (h : zRep l) (head : ∀ b∈(l++[0]).head?, b+2≤a) : zRep (a::l) :=
  List.IsChain.cons h head

theorem zChainTail (a : Nat) (l : List Nat) (h : zRep (a::l)) : zRep l := by
  cases l with
  | nil => exact zRepNil
  | cons b l =>
    change List.IsChain (fun a b : Nat=>b+2≤a) (a::b::(l++[0])) at h
    cases h with
    | cons_cons hd tl => exact tl

theorem zChainBound (a : Nat) (l : List Nat) (h : zRep (a::l)) : ∀ b∈(l++[0]).head?, b+2≤a := by
  cases l with
  | nil =>
    change List.IsChain (fun a b : Nat=>b+2≤a) [a,0] at h
    intro b hb
    change some 0=some b at hb
    have eb := (Option.some.inj hb).symm
    subst b
    cases h with
    | cons_cons hd tl => exact hd
  | cons b l =>
    change List.IsChain (fun a b : Nat=>b+2≤a) (a::b::(l++[0])) at h
    intro c hc
    change some b=some c at hc
    have ec := (Option.some.inj hc).symm
    subst c
    cases h with
    | cons_cons hd tl => exact hd

theorem zChainHeadGeTwo (a : Nat) (l : List Nat) (h : zRep (a::l)) : 2≤a := by
  cases l with
  | nil => exact zChainBound a [] h 0 rfl
  | cons b l => exact Nat.le_trans (Nat.le_add_left 2 b) (zChainBound a (b::l) h b rfl)

theorem zGapOne (b a : Nat) (h : b+2≤a) : b<a-1 := by
  have h1 : 1≤a := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_trans (Nat.le_add_left 2 b) h)
  have e : (a-1)+1=a := (Nat.add_comm _ _).trans (addSub h1)
  exact Nat.le_of_succ_le_succ (Eq.mpr (congrArg (fun t=>b+2≤t) e) h)

theorem zFibPrevSum (L : ZeckLaws) (a : Nat) (ha : 2≤a) : zFib a+zFib (a-1)=zFib (a+1) := by
  have e1 : (a-1)+1=a := (Nat.add_comm _ _).trans (addSub (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) ha))
  have e2 : (a-1)+2=a+1 := congrArg Nat.succ e1
  have e := zFibStep L (a-1)
  rw [e1,e2] at e
  exact (Nat.add_comm _ _).trans e.symm

theorem zSumLessValue (L : ZeckLaws) (l : List Nat) (n : Nat) (h : zRep l) (head : ∀ a∈(l++[0]).head?, a<n) : zSum l<zFib n := by
  induction l generalizing n with
  | nil => exact zFibPos L n (head 0 rfl)
  | cons a l ih =>
    have h2 := zChainHeadGeTwo a l h
    have tl := zChainTail a l h
    have bound := ih (a-1) tl (fun b hb=>zGapOne b a (zChainBound a l h b hb))
    have ha := head a rfl
    change zFib a+zSum l<zFib n
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left bound (zFib a)) (Eq.mpr (congrArg (·≤zFib n) (zFibPrevSum L a h2)) (zFibMono L (a+1) n ha))

theorem zRepOfValue (L : ZeckLaws) (n : Nat) : zRep (cleanZeckendorf n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [cleanZeckZero]; exact zRepNil
    | succ n =>
      rw [cleanZeckSucc]
      let g := zGF (n+1)
      let r := n+1-zFib g
      have tail := ih r (zTermValue L _ (Nat.zero_lt_succ _))
      apply zChainCons g (cleanZeckendorf r) tail
      intro b hb
      cases e : r with
      | zero =>
        have z : cleanZeckendorf r=[] := e ▸ cleanZeckZero
        rw [z] at hb
        change some 0=some b at hb
        have eb := (Option.some.inj hb).symm
        subst b
        exact zGFGeTwo L (n+1) (Nat.zero_lt_succ _)
      | succ k =>
        have z : cleanZeckendorf r=zGF r::cleanZeckendorf (r-zFib (zGF r)) := e ▸ cleanZeckSucc k
        rw [z] at hb
        change some (zGF r)=some b at hb
        have eb := (Option.some.inj hb).symm
        subst b
        exact zResidualBound L (n+1) (Nat.zero_lt_succ _)

theorem zSumOfValue (L : ZeckLaws) (n : Nat) : zSum (cleanZeckendorf n)=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [cleanZeckZero]; rfl
    | succ n =>
      rw [cleanZeckSucc]
      change zFib (zGF (n+1))+zSum (cleanZeckendorf (n+1-zFib (zGF (n+1))))=n+1
      exact (congrArg (zFib (zGF (n+1))+·) (ih _ (zTermValue L _ (Nat.zero_lt_succ _)))).trans (addSub (zFGLow L _))

theorem zOfSumValue (L : ZeckLaws) (l : List Nat) (h : zRep l) : cleanZeckendorf (zSum l)=l := by
  induction l with
  | nil => exact cleanZeckZero
  | cons a l ih =>
    have h2 := zChainHeadGeTwo a l h
    have hpos := zFibPos L a (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h2)
    have bnd := zSumLessValue L (a::l) (a+1) h (fun b hb=>by
      change some a=some b at hb
      exact Eq.mp (congrArg (·<a+1) (Option.some.inj hb)) (Nat.lt_succ_self _))
    have e1 : a≤zGF (zSum (a::l)) := zGFLe L _ a (Nat.le_add_right _ _)
    have e2 : zGF (zSum (a::l))≤a := Nat.le_of_lt_succ (zGFLt L _ _ bnd)
    have e := Nat.le_antisymm e2 e1
    have nz : 0<zSum (a::l) := Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)
    have unfoldZeck : ∀ n : Nat,0<n→cleanZeckendorf n=zGF n::cleanZeckendorf (n-zFib (zGF n)) := by
      intro n hn; cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ hn)
      | succ n => exact cleanZeckSucc n
    rw [unfoldZeck _ nz,e]
    change a::cleanZeckendorf (zFib a+zSum l-zFib a)=a::l
    exact congrArg (List.cons a) ((congrArg cleanZeckendorf (undo _ _)).trans (ih (zChainTail a l h)))
end Peanlib.ScopeListSum
