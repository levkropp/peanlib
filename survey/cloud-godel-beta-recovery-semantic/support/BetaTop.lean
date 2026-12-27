import BetaGraphHost
namespace Peanlib.CloudGodel
open Peanlib.FinTableBase
set_option maxHeartbeats 12000000

def top (l:List Nat) := Nat.max l.length (((List.finRange l.length).map (listData l)).foldr Nat.max 0)
theorem foldMaxLe (l:List Nat) (t:Nat) : l.foldr Nat.max 0≤t ↔ ∀ x ∈ l,x≤t := by
  induction l with
  | nil=>simp
  | cons x l ih=>simp [ih]
theorem foldMaxMem (l:List Nat) : l.foldr Nat.max 0=0 ∨ l.foldr Nat.max 0∈l := by
  induction l with
  | nil=>exact Or.inl rfl
  | cons a l ih=>
    change Nat.max a (l.foldr Nat.max 0)=0 ∨ Nat.max a (l.foldr Nat.max 0)∈a::l
    rcases Nat.le_total a (l.foldr Nat.max 0) with h|h
    · have e : Nat.max a (l.foldr Nat.max 0)=l.foldr Nat.max 0 := Nat.max_eq_right h
      rw [e]
      rcases ih with z|m
      · exact Or.inl z
      · exact Or.inr (List.mem_cons_of_mem _ m)
    · have e : Nat.max a (l.foldr Nat.max 0)=a := Nat.max_eq_left h
      rw [e]
      exact Or.inr List.mem_cons_self

theorem topGe (l:List Nat) : l.length≤top l := Nat.le_max_left _ _
theorem topBound (l:List Nat) (i:Fin l.length) : listData l i≤top l := by
  apply Nat.le_trans ((foldMaxLe _ _).mp (Nat.le_refl _ ) _ _) (Nat.le_max_right _ _)
  exact List.mem_map.mpr ⟨i,by simp,rfl⟩
theorem topLast (l:List Nat) : top l=l.length ∨ ∃ i:Fin l.length,listData l i=top l := by
  unfold top
  let xs := (List.finRange l.length).map (listData l)
  change Nat.max l.length (xs.foldr Nat.max 0)=l.length ∨ ∃ i:Fin l.length,listData l i=Nat.max l.length (xs.foldr Nat.max 0)
  rcases Nat.le_total (xs.foldr Nat.max 0) l.length with h|h
  · exact Or.inl (Nat.max_eq_left h)
  · have e : Nat.max l.length (xs.foldr Nat.max 0)=xs.foldr Nat.max 0 := Nat.max_eq_right h
    rw [e]
    rcases foldMaxMem xs with z|m
    · exact Or.inl (Nat.le_antisymm (z.symm ▸ Nat.zero_le l.length) h)
    · obtain ⟨i,_,e⟩:=List.mem_map.mp m
      exact Or.inr ⟨i,e⟩
theorem topUniq (l:List Nat) (t:Nat) (h0:l.length≤t) (h1:∀ i:Fin l.length,listData l i≤t) (h2:t=l.length ∨ ∃ i:Fin l.length,listData l i=t) : t=top l := by
  apply Nat.le_antisymm
  · rcases h2 with h|⟨i,h⟩
    · exact h ▸ topGe l
    · exact h ▸ topBound l i
  · unfold top
    apply Nat.max_le.mpr ⟨h0,?_⟩
    apply (foldMaxLe _ _).mpr
    intro x hx
    obtain ⟨i,_,e⟩:=List.mem_map.mp hx
    exact e ▸ h1 i

theorem supRealize (l:List Nat) (A B:Nat) (ht:Table A B l.length (readData (listData l))) : SupG A B l.length (top l) := by
  apply npIff.mpr
  refine ⟨(nLeIff _ _).mpr (topGe l),npIff.mpr ⟨?_,?_⟩⟩
  · intro j x hj hx
    have h: j<l.length := (nLtIff _ _).mp hj
    have e:=cellUnique hx (ht j hj)
    rw [e,readData,dif_pos h]
    exact (nLeIff _ _).mpr (topBound l ⟨j,h⟩)
  · intro no
    rcases topLast l with bad|⟨i,e⟩
    · exact False.elim (no bad)
    · apply neIff.mpr
      refine ⟨i.val,npIff.mpr ⟨(nLtIff _ _).mpr i.isLt,?_⟩⟩
      have hc:=ht i.val ((nLtIff _ _).mpr i.isLt)
      unfold readData at hc
      rw [dif_pos i.isLt,e] at hc
      exact hc

theorem supValue (l:List Nat) (A B t:Nat) (ht:∀ i:Fin l.length,Cell A B i.val (listData l i)) (hs:SupG A B l.length t) : t=top l := by
  classical
  obtain ⟨hn,hx⟩:=npIff.mp hs
  obtain ⟨hb,hl⟩:=npIff.mp hx
  apply topUniq l t ((nLeIff _ _).mp hn)
  · intro i
    exact (nLeIff _ _).mp (hb i.val _ ((nLtIff _ _).mpr i.isLt) (ht i))
  · by_cases h:t=l.length
    · exact Or.inl h
    · obtain ⟨j,hj⟩:=neIff.mp (hl h)
      obtain ⟨hj0,hv⟩:=npIff.mp hj
      let i:Fin l.length:=⟨j,(nLtIff _ _).mp hj0⟩
      exact Or.inr ⟨i,cellUnique (ht i) hv⟩

theorem finProdNative (f n:Nat) : finiteProd f n = ∏ i:Fin n,modulus f i.val := by
  induction n with
  | zero=>simp [finiteProd]
  | succ n ih=>
    rw [finiteProd,Fin.prod_univ_castSucc,ih]
    rfl

theorem nativeProdBound (l:List Nat) : (crtList l).val<finiteProd (Nat.factorial (top l+1)) l.length := by
  rw [finProdNative]
  exact crtBound l
end Peanlib.CloudGodel
