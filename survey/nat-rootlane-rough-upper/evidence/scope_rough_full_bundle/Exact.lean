import Replay
import RoughView
namespace Peanlib.RoughExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.SmoothFilterPilot Peanlib.SmoothSubsetView Peanlib.RoughCountView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
def countOp (f:Nat→Bool) (x d:Nat) := if f d=true then x+1 else x
theorem foldCountEnd (f:Nat→Bool) (l:List Nat) (v:Nat) : foldScan (countOp f) l v l.length = v+(l.filter f).length := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    change foldScan (countOp f) (a::l) v (l.length+1)=v+((a::l).filter f).length
    rw [foldScanCons]; unfold countOp
    by_cases h:f a=true
    · rw [if_pos h, List.filter_cons_of_pos h]
      change foldScan (countOp f) l (v+1) l.length=v+((l.filter f).length+1)
      exact (ih (v+1)).trans (Nat.add_right_comm v 1 (l.filter f).length)
    · rw [if_neg h,List.filter_cons_of_neg h]
      exact ih v
theorem rangeLen (a n:Nat) : (List.range' a n).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg (·+1) (ih (a+1))

theorem rangeRead (a n i:Nat) (h:i<n) : readNat (List.range' a n) i=a+i := by
  induction n generalizing a i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      exact (ih (a+1) i (Nat.lt_of_succ_lt_succ h)).trans (divisorRangeUpperEq a i)

abbrev DeltaPA (t i x y u v:Nat) := NEx fun h=>NEx fun k=>NPair (u=x+h) (NPair (v=y+k) (NPair (NLe h k) (i=t→NLt h k)))
abbrev TraceBoundLaw := ∀ a b c d L A B t, Cell a b 0 0 → Cell c d 0 0 → Cell a b L A → Cell c d L B → (∀ j x y u v, NLt j L → Cell a b j x → Cell c d j y → Cell a b (j+1) u → Cell c d (j+1) v → DeltaPA t j x y u v) → NPair (NLe A B) (NLt t L→NLt A B)
abbrev QStepLaw := ∀ n p x y, nQuot n p x → NPair (DvdGraphPA p (n+1)→y=x+1) ((DvdGraphPA p (n+1)→False)→y=x) → nQuot (n+1) p y
theorem qInc (law : QStepLaw) (i p:Nat) (hd:p∣i+1) : (i+1)/p=i/p+1 := by
  have h:=law i p (i/p) (i/p+1) ((ndivIff _ _ _).mpr rfl) (fun deny=>deny (fun _=>rfl) (fun no=>False.elim (no ((nDvdIff _ _).mpr hd))))
  exact ((ndivIff _ _ _).mp h).symm
theorem qSame (law : QStepLaw) (i p:Nat) (hd:¬p∣i+1) : (i+1)/p=i/p := by
  have h:=law i p (i/p) (i/p) ((ndivIff _ _ _).mpr rfl) (fun deny=>deny (fun yes=>False.elim (hd ((nDvdIff _ _).mp yes))) (fun _=>rfl))
  exact ((ndivIff _ _ _).mp h).symm
theorem qMono (law : QStepLaw) (i p:Nat) : i/p≤(i+1)/p := by
  let : Decidable (p∣i+1):=cleanDvdDec p (i+1)
  by_cases h:p∣i+1
  · rw [qInc law i p h]; exact Nat.le_succ _
  · rw [qSame law i p h]
theorem sumEnd (i:Nat) (l:List Nat) (v:Nat) : foldScan (fun x p=>x+i/p) l v l.length=v+sumNat (l.map (fun p=>i/p)) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    change foldScan (fun x p=>x+i/p) (a::l) v (l.length+1)=v+(i/a+sumNat (l.map (fun p=>i/p)))
    rw [foldScanCons]; exact (ih (v+i/a)).trans (Nat.add_assoc _ _ _)
theorem memberIndex (l:List Nat) (p:Nat) (h:p∈l) : ∃ i,i<l.length ∧ readNat l i=p := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨0,Nat.zero_lt_succ _,rfl⟩
    | tail _ h => obtain ⟨i,hi,he⟩:=ih h; exact ⟨i+1,Nat.succ_lt_succ hi,he⟩
theorem eraseKeeps (l:List Nat) (p a:Nat) (hne:p≠a) (hp:p∈l) : p∈l.erase a := by
  induction l with
  | nil => cases hp
  | cons x l ih =>
    rw [List.erase.eq_2]
    cases he:x==a with
    | false =>
      cases hp with
      | head => exact List.Mem.head _
      | tail _ hp => exact List.Mem.tail _ (ih hp)
    | true =>
      have ex : x=a := of_decide_eq_true he
      cases hp with
      | head => exact False.elim (hne ex)
      | tail _ hp => exact hp
theorem diffKeeps (l r:List Nat) (p:Nat) (hp:p∈l) (hn:p∉r) : p∈l.diff r := by
  induction r generalizing l with
  | nil => rw [List.diff.eq_1]; exact hp
  | cons a r ih =>
    rw [List.diff.eq_2]
    have hnot : p∉r := fun h=>hn (List.Mem.tail _ h)
    by_cases he:List.elem a l=true
    · rw [if_pos he]; exact ih _ (eraseKeeps _ _ _ (fun e=>hn (e ▸ List.Mem.head _)) hp) hnot
    · rw [if_neg he]; exact ih _ hp hnot
theorem badMember (l:List Nat) (k:Nat) (h:¬∀ p∈l,p<k) : ∃ p,p∈l ∧ ¬p<k := by
  induction l with
  | nil => exact False.elim (h (fun _ hm=>False.elim (List.not_mem_nil hm)))
  | cons a l ih =>
    by_cases ha:a<k
    · have ht : ¬∀ p∈l,p<k := fun hall=>h (fun p hp=>by cases hp with | head=>exact ha | tail _ hp=>exact hall _ hp)
      obtain ⟨p,hp,hk⟩:=ih ht; exact ⟨p,List.Mem.tail _ hp,hk⟩
    · exact ⟨a,List.Mem.head _,ha⟩
theorem roughWitness (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw) (N k d:Nat) (hd:d≤N) (hr:d≠0 ∧ ¬CleanSmooth k d) : ∃ p,p∈cleanPrimeDiff N k ∧ p∣d := by
  obtain ⟨p,hm,hk⟩:=badMember (cleanPrimeFactorsList d) k (fun all=>hr.2 ⟨hr.1,all⟩)
  have hp:=factorPrimeAtMember base evenLaw advance terminal leastPrime hm
  have hdvd:=factorMemberDvdValue app product member hm
  have hl : p<N+1 := Nat.lt_succ_of_le (Nat.le_trans (dvdSmaller hdvd hr.1) hd)
  have htest : pTest p=true := @decide_eq_true _ (Peanlib.FactorizationView.primeDecision p) hp
  have hm' : p∈pBelow (N+1) := (filterMember _ _ _).mpr ⟨(cleanRangeMem _ _).mpr hl,htest⟩
  have hn : p∉pBelow k := fun h=>hk ((cleanRangeMem _ _).mp (filterMember _ _ _ |>.mp h |>.1))
  exact ⟨p,diffKeeps _ _ _ hm' hn,hdvd⟩

def qSum (ps:List Nat) (i:Nat) : Nat := sumNat (ps.map (fun p=>i/p))
theorem zeroQuot (p:Nat) : 0/p=0 := ((ndivIff 0 p 0).mp (fun h=>h (fun _=>rfl) (fun hp deny=>deny 0 (fun no=>no hp (Nat.mul_zero p))))).symm
theorem qSumZero (ps:List Nat) : qSum ps 0=0 := by
  induction ps with
  | nil => rfl
  | cons a l ih =>
    change 0/a+qSum l 0=0
    rw [ih,zeroQuot]
theorem qSumRel (app:AppendLaw) (law:TraceBoundLaw) (qLaw:QStepLaw) (ps:List Nat) (i t:Nat) (w:∀ j, j<ps.length → j=t → readNat ps j∣i+1) : qSum ps i≤qSum ps (i+1) ∧ (t<ps.length→qSum ps i<qSum ps (i+1)) := by
  let F:=foldScan (fun x p=>x+i/p) ps 0
  let G:=foldScan (fun x p=>x+(i+1)/p) ps 0
  apply Stable.take; intro deny
  apply withTwoTables app ps.length F G
  intro a b c d tf tg
  have step : ∀ j x y u v, NLt j ps.length → Cell a b j x → Cell c d j y → Cell a b (j+1) u → Cell c d (j+1) v → DeltaPA t j x y u v := by
    intro j x y u v hj cx cy cu cv
    have hj' := (nLtIff _ _).mp hj
    have h0 := (nLtIff j (ps.length+1)).mpr (Nat.lt_succ_of_lt hj')
    have h1 := (nLtIff (j+1) (ps.length+1)).mpr (Nat.succ_lt_succ hj')
    rw [cellUnique cx (tf j h0),cellUnique cy (tg j h0),cellUnique cu (tf (j+1) h1),cellUnique cv (tg (j+1) h1)]
    intro eA; apply eA (i/readNat ps j); intro eB; apply eB ((i+1)/readNat ps j)
    intro hA; apply hA rfl; intro hB; apply hB rfl; intro hL
    apply hL ((nLeIff _ _).mpr (qMono qLaw i (readNat ps j)))
    intro e
    apply (nLtIff _ _).mpr
    rw [qInc qLaw i _ (w j hj' e)]; exact Nat.lt_succ_self _
  have result:=law a b c d ps.length (F ps.length) (G ps.length) t (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step
  apply result
  intro hle hlt
  have ef : F ps.length=qSum ps i := (sumEnd i ps 0).trans (Nat.zero_add _)
  have eg : G ps.length=qSum ps (i+1) := (sumEnd (i+1) ps 0).trans (Nat.zero_add _)
  apply deny
  constructor
  · exact Eq.mp (congrArg₂ Nat.le ef eg) ((nLeIff _ _).mp hle)
  · intro h; exact Eq.mp (congrArg₂ Nat.lt ef eg) ((nLtIff _ _).mp (hlt ((nLtIff _ _).mpr h)))
theorem qSumMono (app:AppendLaw) (law:TraceBoundLaw) (qLaw:QStepLaw) (ps:List Nat) (i:Nat) : qSum ps i≤qSum ps (i+1) :=
  (qSumRel app law qLaw ps i ps.length (fun _j hj e=>False.elim (Nat.lt_irrefl _ (e ▸ hj)))).1
theorem qSumStrict (app:AppendLaw) (law:TraceBoundLaw) (qLaw:QStepLaw) (ps:List Nat) (i p:Nat) (hp:p∈ps) (hd:p∣i+1) : qSum ps i<qSum ps (i+1) := by
  obtain ⟨t,ht,he⟩:=memberIndex ps p hp
  exact (qSumRel app law qLaw ps i t (fun j hj e=>Eq.mpr (congrArg (fun v=>v∣i+1) ((congrArg (readNat ps) e).trans he)) hd)).2 ht

theorem deltaNative (t i x y u v h k:Nat) (e1:u=x+h) (e2:v=y+k) (hle:h≤k) (hs:i=t→h<k) : DeltaPA t i x y u v := by
  intro ex; apply ex h; intro ey; apply ey k
  intro a; apply a e1; intro b; apply b e2; intro c; apply c ((nLeIff _ _).mpr hle)
  intro e; exact (nLtIff _ _).mpr (hs e)
def roughTest (k d:Nat) : Bool := @decide _ (roughDec k d)
theorem roughBound (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw) (law:TraceBoundLaw) (qLaw:QStepLaw) (N k:Nat) : (roughList N k).length≤sumDiv N k := by
  let ps:=cleanPrimeDiff N k
  let l:=List.range' 1 N
  let F:=foldScan (countOp (roughTest k)) l 0
  let G:=qSum ps
  have hlen:l.length=N := rangeLen 1 N
  have zh : G 0=0 := qSumZero ps
  have hRange:List.range (N+1)=0::l := cleanRangeRange' _
  have rz:roughTest k 0=false := @decide_eq_false _ (roughDec k 0) (fun h=>h.1 rfl)
  change ((List.range (N+1)).filter (roughTest k)).length≤G N
  rw [hRange,List.filter_cons_of_neg (fun h=>Bool.noConfusion (rz.symm.trans h))]
  apply Stable.take; intro deny
  apply withTwoTables app l.length F G
  intro a b c d tf tg
  have step : ∀ j x y u v, NLt j l.length → Cell a b j x → Cell c d j y → Cell a b (j+1) u → Cell c d (j+1) v → DeltaPA l.length j x y u v := by
    intro j x y u v hj cx cy cu cv
    have hj' := (nLtIff _ _).mp hj
    have h0 := (nLtIff j (l.length+1)).mpr (Nat.lt_succ_of_lt hj')
    have h1 := (nLtIff (j+1) (l.length+1)).mpr (Nat.succ_lt_succ hj')
    rw [cellUnique cx (tf j h0),cellUnique cy (tg j h0),cellUnique cu (tf (j+1) h1),cellUnique cv (tg (j+1) h1)]
    have hjN : j<N := Eq.mp (congrArg (Nat.lt j) hlen) hj'
    have read : readNat l j=j+1 := (rangeRead 1 N j hjN).trans (Nat.add_comm 1 j)
    change DeltaPA l.length j (F j) (G j) (countOp (roughTest k) (F j) (readNat l j)) (G (j+1))
    rw [read]
    by_cases h : roughTest k (j+1)=true
    · unfold countOp; rw [if_pos h]
      have hr : (j+1)≠0 ∧ ¬CleanSmooth k (j+1) := @of_decide_eq_true _ (roughDec k (j+1)) h
      obtain ⟨p,hp,hd⟩:=roughWitness app product member base evenLaw advance terminal leastPrime N k (j+1) hjN hr
      have hs : G j<G (j+1) := qSumStrict app law qLaw ps j p hp hd
      obtain ⟨e,he⟩:=Nat.le.dest hs
      change G j+1+e=G (j+1) at he
      have hv : G (j+1)=G j+(1+e) := he.symm.trans (Nat.add_assoc (G j) 1 e)
      exact deltaNative _ _ _ _ _ _ 1 (1+e) rfl hv (Nat.le_add_right _ _) (fun e=>False.elim (Nat.lt_irrefl _ (Eq.mp (congrArg (fun x=>j<x) e.symm) hj')) )
    · unfold countOp; rw [if_neg h]
      have hle : G j≤G (j+1) := qSumMono app law qLaw ps j
      obtain ⟨e,he⟩:=Nat.le.dest hle
      exact deltaNative _ _ _ _ _ _ 0 e rfl he.symm (Nat.zero_le _) (fun eq=>False.elim (Nat.lt_irrefl _ (Eq.mp (congrArg (fun x=>j<x) eq.symm) hj')) )
  have firstG : Cell c d 0 0 := Eq.mp (congrArg (Cell c d 0) zh) (firstCell tg)
  have result:=law a b c d l.length (F l.length) (G l.length) l.length (firstCell tf) firstG (lastCell tf) (lastCell tg) step
  apply result; intro hle hs
  have ef : F l.length=(l.filter (roughTest k)).length := (foldCountEnd _ _ 0).trans (Nat.zero_add _)
  have eg : G l.length=G N := congrArg G hlen
  exact deny (Eq.mp (congrArg₂ Nat.le ef eg) ((nLeIff _ _).mp hle))
theorem roughUpper : ∀ N k:Nat, (roughList N k).length≤sumDiv N k := by
  intro N k
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro smooth rest
  apply smooth; intro previous other
  apply previous
  intro app more; apply more
  intro product more; apply more
  intro member more; apply more
  intro base more; apply more
  intro evenLaw more; apply more
  intro advance more; apply more
  intro terminal more; apply more
  intro leastPrime occurs
  apply rest; intro qLaw law
  exact deny (roughBound app product member base evenLaw advance terminal leastPrime law qLaw N k)
end Peanlib.RoughExact
#print axioms Peanlib.RoughExact.roughUpper
