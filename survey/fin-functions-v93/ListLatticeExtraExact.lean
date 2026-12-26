import ListUnionInterExact
namespace Peanlib.ListLatticeExtraExact
open Peanlib.ListBagInterExact Peanlib.ListUnionInterExact Peanlib.ListCountErase Peanlib.ListNodupCount Peanlib.ListDedupCount Peanlib.ListBagClean
abbrev Cert:=Peanlib.ListCountErase.Cert
set_option linter.style.haveILetI false

theorem appendCount {α:Type u} [BEq α] (a:α) (l r:List α) : (l++r).count a=l.count a+r.count a := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons b l ih=>change (b::(l++r)).count a=(b::l).count a+r.count a
                 rw [countStep,countStep,ih,Nat.add_assoc]
theorem reverseAuxCount {α:Type u} [BEq α] (a:α) (l r:List α) : (l.reverseAux r).count a=l.count a+r.count a := by
  induction l generalizing r with
  | nil=>exact (Nat.zero_add _).symm
  | cons b l ih=>
    change (l.reverseAux (b::r)).count a=(b::l).count a+r.count a
    rw [ih,countStep,countStep,Nat.add_assoc,Nat.add_left_comm (l.count a) _ _]
theorem reverseCount {α:Type u} [BEq α] (a:α) (l:List α) : l.reverse.count a=l.count a := (reverseAuxCount a l []).trans (Nat.add_zero _)
theorem reverseMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : a∈l.reverse↔a∈l := by
  constructor
  · intro h;exact countPositiveMem c a l (reverseCount a l ▸ lower (listCert c) a l.reverse h)
  · intro h;exact countPositiveMem c a l.reverse ((reverseCount a l).symm ▸ lower (listCert c) a l h)
theorem interRev (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) : l.inter r.reverse=l.inter r := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    cases memOrNot b r with
    | inl h=>rw [interConsMem c b l r.reverse ((reverseMem c b r).mpr h),interConsMem c b l r h,ih]
    | inr h=>rw [interConsNot c b l r.reverse (fun he=>h ((reverseMem c b r).mp he)),interConsNot c b l r h,ih]
theorem interNilLeft (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (r:List α) : ([]:List α).inter r=[] :=
  noMemNil _ (fun a h=>nomatch ((interMem c a [] r).mp h).1)

theorem bagNilLeft (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (r:List α) : bagCF [] r=[] :=
  noMemNil _ (fun a h=>nomatch ((bagMem c a [] r).mp h).1)
theorem bagNilRight (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) : bagCF l []=[] :=
  noMemNil _ (fun a h=>nomatch ((bagMem c a l []).mp h).2)
theorem eraseConsEq {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : (a::l).erase a=l := by
  change (match a==a with | true=>l | false=>a::l.erase a)=l
  rw [beq_self_eq_true]
theorem eraseConsNe {α:Type u} [BEq α] [LawfulBEq α] (a b:α) (l:List α) (h:a≠b) : (a::l).erase b=a::l.erase b := by
  have e:(a==b)=false:=by cases z:a==b with | false=>rfl | true=>exact False.elim (h (eq_of_beq z))
  change (match a==b with | true=>l | false=>a::l.erase b)=a::l.erase b
  rw [e]
theorem eraseComm {α:Type u} [BEq α] [LawfulBEq α] (a b:α) (l:List α) : (l.erase a).erase b=(l.erase b).erase a := by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    cases xeq: x==a with
    | true=>
      have xa:=eq_of_beq xeq
      subst x
      letI : Decidable (a=b) := if h:a==b then isTrue (eq_of_beq h) else isFalse (fun e=>h (e ▸ beq_self_eq_true a))
      by_cases ab:a=b
      · rw [ab]
      · rw [eraseConsEq,eraseConsNe a b l ab,eraseConsEq]
    | false=>
      have xa:a≠x:=fun e=>Bool.noConfusion (xeq.symm.trans ((congrArg (fun y=>y==a) e.symm).trans (beq_self_eq_true a)))
      -- The clean BEq equality tells us the exact erased head branch.
      have xna:x≠a:=fun e=>xa e.symm
      letI : Decidable (x=b) := if h:x==b then isTrue (eq_of_beq h) else isFalse (fun e=>h (e ▸ beq_self_eq_true x))
      by_cases xb:x=b
      · subst x;rw [eraseConsNe b a l xna,eraseConsEq,eraseConsEq]
      · rw [eraseConsNe x a l xna,eraseConsNe x b (l.erase a) xb,eraseConsNe x b l xb,eraseConsNe x a (l.erase b) xna,ih]
theorem memEraseOther (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a b:α) (l:List α) (h:a≠b) : a∈l.erase b↔a∈l := by
  have e:(b==a)=false:=by cases he:b==a with | false=>rfl | true=>exact False.elim (h (eq_of_beq he).symm)
  have eq:(l.erase b).count a=l.count a:=(eraseSingle c l a b).trans (by rw [if_neg (fun hb=>Bool.noConfusion (e.symm.trans hb)),Nat.sub_zero])
  exact ⟨fun hm=>countPositiveMem c a l (eq ▸ lower (listCert c) a (l.erase b) hm),fun hm=>countPositiveMem c a (l.erase b) (eq.symm ▸ lower (listCert c) a l hm)⟩
theorem eraseAbsentMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a b:α) (l:List α) (h:a∉l) : a∉l.erase b := by
  apply (countZero (listCert c) a _).mp
  rw [eraseSingle c,(countZero (listCert c) a l).mpr h,Nat.zero_sub]
theorem bagConsRightAbsent (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∉l) : bagCF l (a::r)=bagCF l r := by
  induction l generalizing r with
  | nil=>rfl
  | cons b l ih=>
    have hba:b≠a:=fun e=>h (Eq.mp (congrArg (fun x=>x∈b::l) e) (List.Mem.head _))
    have ha:a∉l:=fun hm=>h (.tail _ hm)
    cases memOrNot b r with
    | inl hr=>
      rw [consMem c b l (a::r) (.tail _ hr),consMem c b l r hr,eraseConsNe a b r (fun e=>hba e.symm),ih _ ha]
    | inr hr=>
      have hn:b∉a::r:=fun hm=>by cases hm with | head=>exact hba rfl | tail _ hm=>exact hr hm
      rw [consNotMem c b l (a::r) hn,consNotMem c b l r hr,ih _ ha]
theorem bagEraseRightAbsent (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∉l) : bagCF l (r.erase a)=bagCF l r := by
  induction l generalizing r with
  | nil=>rfl
  | cons b l ih=>
    have hba:b≠a:=fun e=>h (Eq.mp (congrArg (fun x=>x∈b::l) e) (List.Mem.head _))
    have ha:a∉l:=fun hm=>h (.tail _ hm)
    have e:=memEraseOther c b a r hba
    cases memOrNot b r with
    | inl hr=>rw [consMem c b l (r.erase a) (e.mpr hr),consMem c b l r hr,eraseComm a b r,ih _ ha]
    | inr hr=>rw [consNotMem c b l (r.erase a) (fun hm=>hr (e.mp hm)),consNotMem c b l r hr,ih _ ha]
theorem bagEraseLeftAbsent (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∉r) : bagCF (l.erase a) r=bagCF l r := by
  induction l generalizing r with
  | nil=>rfl
  | cons b l ih=>
    letI : Decidable (b=a) := if h:b==a then isTrue (eq_of_beq h) else isFalse (fun e=>h (e ▸ beq_self_eq_true b))
    by_cases e:b=a
    · subst b;rw [eraseConsEq,consNotMem c a l r h]
    · rw [eraseConsNe b a l e]
      cases memOrNot b r with
      | inl hb=>rw [consMem c b (l.erase a) r hb,consMem c b l r hb,ih _ (eraseAbsentMem c a b r h)]
      | inr hb=>rw [consNotMem c b (l.erase a) r hb,consNotMem c b l r hb,ih _ h]
theorem singletonMember {α:Type u} {a b:α} (h:b∈[a]) : b=a := by cases h with | head=>rfl | tail _ h=>nomatch h
theorem eqSingletonOfAll {α:Type u} (a:α) (l:List α) (ha:a∈l) (hn:l.Nodup) (h:∀ b∈l,b=a) : l=[a] := by
  cases l with
  | nil=>exact False.elim (nomatch ha)
  | cons b l=>
    have e:b=a:=h b (.head _)
    subst b
    have tail:l=[]:=by
      cases l with
      | nil=>rfl
      | cons b l=>
        have eq:b=a:=h b (.tail _ (.head _))
        cases hn with
        | cons hn ht=>exact False.elim (hn b (.head _) eq.symm)
    rw [tail]
theorem singletonBag (c:Cert) {α:Type u} [DecidableEq α] (a:α) (r:List α) :
    bagCF [a] r=@ite (List α) (a∈r) (decMemCF a r) [a] [] := by
  letI := decMemCF a r
  by_cases h:a∈r
  · rw [if_pos h,consMem c a [] r h,bagNilLeft c]
  · rw [if_neg h,consNotMem c a [] r h,bagNilLeft c]
theorem bagSingleton (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) :
    bagCF l [a]=@ite (List α) (a∈l) (decMemCF a l) [a] [] := by
  letI := decMemCF a l
  by_cases h:a∈l
  · rw [if_pos h]
    exact eqSingletonOfAll a _ ((bagMem c a l [a]).mpr ⟨h,.head _⟩) (nodupRight c l [a] (List.Pairwise.cons (fun _ h=>nomatch h) List.Pairwise.nil)) (fun b hb=>singletonMember ((bagMem c b l [a]).mp hb).2)
  · rw [if_neg h]
    exact noMemNil _ (fun b hb=>h (Eq.mp (congrArg (fun x=>x∈l) (singletonMember ((bagMem c b l [a]).mp hb).2)) ((bagMem c b l [a]).mp hb).1))
theorem eraseSublist {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : (l.erase a).Sublist l := by
  induction l with
  | nil=>exact .slnil
  | cons b l ih=>
    letI : Decidable (b=a) := if h:b==a then isTrue (eq_of_beq h) else isFalse (fun e=>h (e ▸ beq_self_eq_true b))
    by_cases h:b=a
    · subst b;rw [eraseConsEq];exact .cons a (subRefl l)
    · rw [eraseConsNe b a l h];exact .cons_cons b ih
theorem bagSublistInter (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) : (bagCF l r).Sublist (l.inter r) := by
  induction l generalizing r with
  | nil=>exact .slnil
  | cons a l ih=>
    cases memOrNot a r with
    | inl h=>rw [consMem c a l r h,interConsMem c a l r h];exact .cons_cons a ((ih (r.erase a)).trans (sublistInterL c l (eraseSublist a r)))
    | inr h=>rw [consNotMem c a l r h,interConsNot c a l r h];exact ih r
end Peanlib.ListLatticeExtraExact
#print axioms Peanlib.ListLatticeExtraExact.interRev
#print axioms Peanlib.ListLatticeExtraExact.interNilLeft
#print axioms Peanlib.ListLatticeExtraExact.bagNilLeft
#print axioms Peanlib.ListLatticeExtraExact.bagNilRight
#print axioms Peanlib.ListLatticeExtraExact.bagConsRightAbsent
#print axioms Peanlib.ListLatticeExtraExact.bagEraseRightAbsent
#print axioms Peanlib.ListLatticeExtraExact.bagEraseLeftAbsent
#print axioms Peanlib.ListLatticeExtraExact.singletonBag
#print axioms Peanlib.ListLatticeExtraExact.bagSingleton
#print axioms Peanlib.ListLatticeExtraExact.bagSublistInter
