namespace Peanlib.PartrecEval
open Nat.Partrec.Code
abbrev Code := Nat.Partrec.Code
abbrev UnpairPair := ∀ a b:Nat,Nat.unpair (Nat.pair a b)=(a,b)
abbrev PairUnpair := ∀ n:Nat,Nat.pair (Nat.unpair n).1 (Nat.unpair n).2=n

inductive Exec : Nat→Code→Nat→Nat→Prop
  | zero {k n} (h:n≤k) : Exec (k+1) .zero n 0
  | succ {k n} (h:n≤k) : Exec (k+1) .succ n (n+1)
  | left {k n a b} (h:n≤k) (p:Nat.pair a b=n) : Exec (k+1) .left n a
  | right {k n a b} (h:n≤k) (p:Nat.pair a b=n) : Exec (k+1) .right n b
  | pair {k n a b y z} (h:n≤k) (f:Exec (k+1) a n y) (g:Exec (k+1) b n z) :
      Exec (k+1) (.pair a b) n (Nat.pair y z)
  | comp {k n a b y x} (h:n≤k) (g:Exec (k+1) b n y) (f:Exec (k+1) a y x) :
      Exec (k+1) (.comp a b) n x
  | prec0 {k n a b u x} (h:n≤k) (p:Nat.pair u 0=n) (f:Exec (k+1) a u x) :
      Exec (k+1) (.prec a b) n x
  | precS {k n a b u m y x} (h:n≤k) (p:Nat.pair u (m+1)=n)
      (prev:Exec k (.prec a b) (Nat.pair u m) y) (next:Exec (k+1) b (Nat.pair u (Nat.pair m y)) x) :
      Exec (k+1) (.prec a b) n x
  | find0 {k n a u m} (h:n≤k) (p:Nat.pair u m=n) (f:Exec (k+1) a n 0) :
      Exec (k+1) (.rfind' a) n m
  | findS {k n a u m y x} (h:n≤k) (p:Nat.pair u m=n) (f:Exec (k+1) a n y) (hy:y≠0)
      (next:Exec k (.rfind' a) (Nat.pair u (m+1)) x) : Exec (k+1) (.rfind' a) n x

theorem guardEq (p:Prop) [Decidable p] (o:Option Nat) :
    (do guard p; o)=(if p then o else none) := by
  change ((if p then some () else none).bind (fun _=>o))=_
  by_cases hp:p
  · rw [if_pos hp,if_pos hp];rfl
  · rw [if_neg hp,if_neg hp];rfl

theorem guardRead {p:Prop} [Decidable p] {o:Option Nat} {x:Nat} (h:(do guard p; o)=some x) : p ∧ o=some x := by
  rw [guardEq] at h
  by_cases hp:p
  · exact ⟨hp,(if_pos hp : (if p then o else none)=o).symm.trans h⟩
  · rw [if_neg hp] at h
    cases h

theorem guardWrite {p:Prop} [Decidable p] {o:Option Nat} {x:Nat} (hp:p) (h:o=some x) :
    (do guard p; o)=some x := (guardEq p o).trans ((if_pos hp).trans h)

theorem bindRead {o:Option Nat} {f:Nat→Option Nat} {x:Nat} (h:o.bind f=some x) :
    ∃ y,o=some y ∧ f y=some x := by
  cases o with
  | none=>cases h
  | some y=> exact ⟨y,rfl,h⟩

theorem pairRead {a b:Option Nat} {x:Nat} (h:Nat.pair <$> a <*> b=some x) :
    ∃ u v,a=some u ∧ b=some v ∧ Nat.pair u v=x := by
  cases a with
  | none=>cases h
  | some u=>
    cases b with
    | none=>cases h
    | some v=>exact ⟨u,v,rfl,rfl,Option.some.inj h⟩

theorem execSound (pairInv:UnpairPair) (unpairInv:PairUnpair) {k c n x} (h:Exec k c n x) :
    evalCF k c n=some x := by
  induction h with
  | zero hn=>rw [evalStepEq]; exact guardWrite hn rfl
  | succ hn=>rw [evalStepEq]; exact guardWrite hn rfl
  | @left k n a b hn p=>
    rw [evalStepEq]
    apply guardWrite hn
    change some (Nat.unpair n).1=some a
    rw [←p,pairInv]
  | @right k n a b hn p=>
    rw [evalStepEq]
    apply guardWrite hn
    change some (Nat.unpair n).2=some b
    rw [←p,pairInv]
  | @pair k n a b y z hn f g hf hg=>
    rw [evalStepEq]
    apply guardWrite hn
    change Nat.pair <$> evalCF (k+1) a n <*> evalCF (k+1) b n=some (Nat.pair y z)
    rw [hf,hg]
    rfl
  | @comp k n a b y x hn g f hg hf=>
    rw [evalStepEq]
    apply guardWrite hn
    change (evalCF (k+1) b n).bind (fun u=>evalCF (k+1) a u)=some x
    rw [hg]
    exact hf
  | @prec0 k n a b u x hn p f hf=>
    rw [evalStepEq]
    apply guardWrite hn
    unfold Nat.unpaired
    rw [←p,pairInv]
    exact hf
  | @precS k n a b u m y x hn p prev next hp hg=>
    rw [evalStepEq]
    apply guardWrite hn
    unfold Nat.unpaired
    rw [←p,pairInv]
    change (evalCF k (.prec a b) (Nat.pair u m)).bind (fun i=>evalCF (k+1) b (Nat.pair u (Nat.pair m i)))=some x
    rw [hp]
    exact hg
  | @find0 k n a u m hn p f hf=>
    rw [evalStepEq]
    apply guardWrite hn
    unfold Nat.unpaired
    rw [←p,pairInv]
    change (evalCF (k+1) a (Nat.pair u m)).bind (fun y=>if h:y=0 then some m else evalCF k (.rfind' a) (Nat.pair u (m+1)))=some m
    rw [p,hf]
    rfl
  | @findS k n a u m y x hn p f hy g hf hg=>
    rw [evalStepEq]
    apply guardWrite hn
    unfold Nat.unpaired
    rw [←p,pairInv]
    change (evalCF (k+1) a (Nat.pair u m)).bind (fun y=>if h:y=0 then some m else evalCF k (.rfind' a) (Nat.pair u (m+1)))=some x
    rw [p,hf]
    change (if _ : y=0 then some m else evalCF k (.rfind' a) (Nat.pair u (m+1)))=some x
    rw [dif_neg hy]
    exact hg

theorem execComplete (pairInv:UnpairPair) (unpairInv:PairUnpair) :
    ∀ p:P,∀ n x,evalCF p.1 p.2 n=some x→Exec p.1 p.2 n x := by
  intro p
  induction p using Nat.Partrec.Code.evaln._unary._proof_1.induction with
  | h p ih=>
    rcases p with ⟨f,c⟩
    intro n x h
    cases f with
    | zero=>rw [evalStepEq] at h;cases h
    | succ k=>
      rw [evalStepEq] at h
      cases c with
      | zero=>
        let ⟨hn,e⟩:=guardRead h
        cases e
        exact Exec.zero hn
      | succ=>
        let ⟨hn,e⟩:=guardRead h
        cases e
        exact Exec.succ hn
      | left=>
        let ⟨hn,e⟩:=guardRead h
        cases e
        exact Exec.left hn (unpairInv n)
      | right=>
        let ⟨hn,e⟩:=guardRead h
        cases e
        exact Exec.right hn (unpairInv n)
      | pair a b=>
        obtain ⟨hn,e⟩:=guardRead h
        obtain ⟨u,v,eu,ev,ep⟩:=pairRead e
        cases ep
        exact Exec.pair hn (ih ⟨k+1,a⟩ (pairL k a b) n u eu) (ih ⟨k+1,b⟩ (pairR k a b) n v ev)
      | comp a b=>
        obtain ⟨hn,e⟩:=guardRead h
        obtain ⟨u,eu,ev⟩:=bindRead e
        exact Exec.comp hn (ih ⟨k+1,b⟩ (compR k a b) n u eu) (ih ⟨k+1,a⟩ (compL k a b) u x ev)
      | prec a b=>
        obtain ⟨hn,e⟩:=guardRead h
        unfold Nat.unpaired at e
        let u:=(Nat.unpair n).1
        let m:=(Nat.unpair n).2
        have ep:Nat.pair u m=n:=unpairInv n
        change (Nat.casesOn m (evalCF (k+1) a u) (fun y=>do
          let i←evalCF k (.prec a b) (Nat.pair u y)
          evalCF (k+1) b (Nat.pair u (Nat.pair y i))))=some x at e
        cases em:m with
        | zero=>
          rw [em] at ep e
          exact Exec.prec0 hn ep (ih ⟨k+1,a⟩ (precL k a b) u x e)
        | succ m=>
          rw [em] at ep e
          obtain ⟨v,ev,ex⟩:=bindRead e
          exact Exec.precS hn ep (ih ⟨k,.prec a b⟩ (prevFuel k _) (Nat.pair u m) v ev)
            (ih ⟨k+1,b⟩ (precR k a b) (Nat.pair u (Nat.pair m v)) x ex)
      | rfind' a=>
        obtain ⟨hn,e⟩:=guardRead h
        unfold Nat.unpaired at e
        let u:=(Nat.unpair n).1
        let m:=(Nat.unpair n).2
        have ep:Nat.pair u m=n:=unpairInv n
        change ((evalCF (k+1) a (Nat.pair u m)).bind (fun y=>if h:y=0 then some m
          else evalCF k (.rfind' a) (Nat.pair u (m+1))))=some x at e
        rw [ep] at e
        obtain ⟨y,ey,ex⟩:=bindRead e
        by_cases hy:y=0
        · rw [dif_pos hy] at ex
          have ex':m=x:=Option.some.inj ex
          rw [←ex']
          exact Exec.find0 hn ep (ih ⟨k+1,a⟩ (rfindL k a) n 0 (hy ▸ ey))
        · rw [dif_neg hy] at ex
          exact Exec.findS hn ep (ih ⟨k+1,a⟩ (rfindL k a) n y ey) hy
            (ih ⟨k,.rfind' a⟩ (prevFuel k _) (Nat.pair u (m+1)) x ex)
end Peanlib.PartrecEval
