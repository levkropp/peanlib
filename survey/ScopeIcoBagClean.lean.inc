namespace Peanlib.IcoBagClean
open Peanlib.ScopeIco
theorem readSub {x y z:Nat} (h:x+z=y) : z=y-x := (undo x z).symm.trans (congrArg (fun w=>w-x) h)
theorem addSub {x y:Nat} (h:x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (Nat.add x) (readSub e)).symm.trans e
theorem splitFuel (m:Nat) (hm:0<m) (fuel n:Nat) (hn:n<fuel) :
    m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]
      exact Nat.zero_add _
theorem splitCore {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _
theorem halfDecrease (n:Nat) (hn:0<n) : n/2<n := by
  apply Nat.lt_of_not_ge
  intro h
  have split := splitCore (m:=2) (Nat.succ_pos 1) n
  have qle := Nat.add_le_add h h
  have twice : 2*(n/2)=n/2+n/2 := (Nat.succ_mul 1 _).trans (congrArg (fun z=>z+n/2) (Nat.one_mul _))
  have dle : n/2+n/2≤2*(n/2) := Nat.le_of_eq twice.symm
  have rle : 2*(n/2)≤n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq split)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_trans qle dle) rle) ((Nat.add_zero n) ▸ Nat.add_lt_add_left hn n)
abbrev NatPS := PSigma (fun _ : Nat=>Nat)
def bitMeasure (p:NatPS) : Nat := PSigma.casesOn p (fun n _=>n)
def cleanBitStep (f:Bool→Bool→Bool) (p:NatPS)
    (rec:(q:NatPS)→InvImage (fun x y:Nat=>x<y) bitMeasure q p→Nat) : Nat :=
  PSigma.casesOn (motive:=fun p:NatPS=>((q:NatPS)→InvImage (fun x y:Nat=>x<y) bitMeasure q p→Nat)→Nat) p
    (fun n m r=>
      if h:n=0 then
        if _h':f false true=true then m else 0
      else if _h':m=0 then
        if _h'':f true false=true then n else 0
      else
        let n' := n/2
        let m' := m/2
        let b1 := n%2=1
        let b2 := m%2=1
        let val := r ⟨n',m'⟩ (halfDecrease n (Nat.pos_of_ne_zero h))
        if _h'':f (decide b1) (decide b2)=true then val+val+1 else val+val) rec
def cleanBitwise (f:Bool→Bool→Bool) (n m:Nat) : Nat := WellFounded.Nat.fix bitMeasure (cleanBitStep f) ⟨n,m⟩
def cleanLand (n m:Nat) : Nat := cleanBitwise and n m
abbrev noBit {α:Type u} (l:List α) : Prop := cleanLand 1 (Nat.shiftRight 1 l.ctorIdx)≠1
theorem noBitCons {α:Type u} (a:α) (l:List α) : noBit (a::l) := by
  change (0:Nat)≠1
  exact fun h=>Nat.noConfusion h
def sparseCF {α:Type u} {motive:List α→Sort v} (l:List α) (nil:motive []) (other:noBit l→motive l) : motive l :=
  List.rec (motive:=fun t:List α=>(noBit t→motive t)→motive t)
    (fun _=>nil) (fun a tail _ other=>other (noBitCons a tail)) l other
def matchCF {α:Type u} (motive:List α→List α→Sort v) (l r:List α)
    (h1:∀ x,motive [] x) (h2:∀ x,motive x []) (h3:∀ a l r,motive (a::l) r) : motive l r :=
  List.casesOn (motive:=fun l=>motive l r) l (h1 r)
    (fun a l=>sparseCF (motive:=fun x=>motive (a::l) x) r (h2 (a::l)) (fun _=>h3 a l r))
abbrev Below {α:Type u} (l:List α) := List.below (motive:=fun _ :List α=>List α→List α) l
def bagBody {α:Type u} [BEq α] (l:List α) (f:Below l) (r:List α) : List α :=
  matchCF (fun l _=>Below l→List α) l r (fun _ _=>[]) (fun _ _=>[])
    (fun a _ r f=>if List.elem a r then a::f.1 (r.erase a) else f.1 r) f
def bagCF {α:Type u} [BEq α] (l r:List α) : List α := List.brecOn (motive:=fun _ :List α=>List α→List α) l bagBody r
end Peanlib.IcoBagClean
namespace Peanlib.IcoBagClean
def bagNat (l r:List Nat) : List Nat := @bagCF Nat instBEqOfDecidableEq l r
theorem elemFalseDecEqCF (a:Nat) (r:List Nat) (h:a∉r) : @List.elem Nat instBEqOfDecidableEq a r=false := by
  induction r with
  | nil=>rfl
  | cons b r ih=>
    have he:a≠b:=fun e=>h (e.symm ▸ List.Mem.head r)
    rw [List.elem.eq_2]
    have hebool:@BEq.beq Nat instBEqOfDecidableEq a b=false:=decide_eq_false he
    rw [hebool]
    exact ih (fun hm=>h (List.Mem.tail b hm))
theorem bagEmptyCF (l r:List Nat) (h:∀ a,a∈l→a∉r) : bagNat l r=[] := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases r with
    | nil=>rfl
    | cons b r=>
      have e:=elemFalseDecEqCF a (b::r) (h a (List.Mem.head l))
      change (if @List.elem Nat instBEqOfDecidableEq a (b::r) then a::bagNat l (@List.erase Nat instBEqOfDecidableEq (b::r) a) else bagNat l (b::r))=[]
      rw [if_neg (fun q=>Bool.noConfusion (e.symm.trans q))]
      exact ih (fun x hx=>h x (List.Mem.tail a hx))
end Peanlib.IcoBagClean
