import ExactKummer
namespace Peanlib.KummerGraphExact
open Peanlib.ScopeListSum Peanlib.DigitTelescopeExact Peanlib.LegendreExact Peanlib.KummerCarryExact Peanlib.KummerExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev NPr (p:Nat) := NPair (NLe 2 p) (∀ d:Nat, KummerVal.Compare.nDvd d p → (d=1 → False) → d=p)
abbrev NFac (n p e:Nat) := NPair (NPr p → KummerVal.ValuationView.nVal p n e) ((NPr p → False) → e=0)
abbrev DGraph (n d q r:Nat) := NPair (NLt r d) (d*q+r=n)
abbrev PGraph (p i d:Nat) := KummerVal.Compare.nTrace (fun _ x=>x*p) i d
abbrev CGraph (n k c:Nat) := KummerChoose.Compare.nChoose n k c
abbrev StepGraph (p n k l ac astr bc bs cc cs tc ts:Nat) :=
  ∀ i a b c t:Nat, NLt i l → Cell ac astr i a → Cell bc bs i b → Cell cc cs i c → Cell tc ts i t →
    NEx fun aa => NEx fun bb => NEx fun ccc => NEx fun bit => NEx fun d => NEx fun ra => NEx fun rb => NEx fun rc =>
    NPair (QGraphPA a p aa) (NPair (QGraphPA b p bb) (NPair (QGraphPA c p ccc)
      (NPair (PGraph p (i+1) d) (NPair (DGraph n d aa ra) (NPair (DGraph k d bb rb) (NPair (DGraph (n+k) d ccc rc)
      (NPair (NLt (ra+rb) d → bit=0) (NPair (NLe d (ra+rb) → bit=1)
      (NPair (Cell ac astr (i+1) aa) (NPair (Cell bc bs (i+1) bb)
      (NPair (Cell cc cs (i+1) ccc) (Cell tc ts (i+1) (t+bit)))))))))))))
abbrev GraphLaw := ∀ p n k l h coeff expo ac astr bc bs cc cs tc ts:Nat,
  NPr p → CGraph (n+k) k coeff → NFac coeff p expo →
  Cell ac astr 0 n → Cell bc bs 0 k → Cell cc cs 0 (n+k) → Cell tc ts 0 0 →
  Cell ac astr l 0 → Cell bc bs l 0 → Cell cc cs l 0 → Cell tc ts l h →
  StepGraph p n k l ac astr bc bs cc cs tc ts → expo=h

theorem appendLaw : AppendLaw := by
  intro a b n y reject
  apply Replay.exportedNegative
  intro app _
  exact app a b n y reject

theorem powAt (p i:Nat) : PGraph p i (Nat.pow p i) := by
  intro deny
  apply tableExists appendLaw (fun j=>Nat.pow p j) (i+1)
  intro a ha; apply ha; intro b tab
  apply deny a; intro next; apply next b; intro pair
  apply pair (firstCell tab); intro rest
  apply rest
  · intro j x hj hx
    have hj' := (nLtIff _ _).mp hj
    have old := (nLtIff _ _).mpr (Nat.lt_trans hj' (Nat.lt_succ_self _))
    have advance := (nLtIff _ _).mpr (Nat.succ_lt_succ hj')
    have ea := cellUnique hx (tab j old)
    cases ea
    exact tab (j+1) advance
  · exact lastCell tab

theorem powTotal (p i:Nat) : KummerVal.Compare.nEx (KummerVal.Compare.nTrace (fun _ x=>x*p) i) := by
  intro reject; exact reject _ (powAt p i)

theorem primeGraph (p:Nat) (hp:cleanPrime p):NPr p :=
  (KummerVal.Compare.nPrimeIff p).mpr ((KummerVal.MathlibView.primeIff p).mpr hp)

open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← Elab.Term.elabType (← `(∀ p n:Nat, cleanVal p n = KummerVal.ValuationView.padicValNat p n))
  let t ← instantiateMVars t
  let e ← Elab.Term.elabTerm (← `(fun p n:Nat => @Eq.refl Nat (cleanVal p n))) none
  let e ← instantiateMVars e
  addDecl (.thmDecl {name := `Peanlib.KummerGraphExact.valUnified, levelParams := [], type := t, value := e})

theorem facGraph (p n:Nat) (hp:cleanPrime p):NFac n p (cleanVal p n) := by
  intro reject
  apply reject
  · intro _; exact (KummerVal.ValuationView.nValIff powTotal p n _).mpr (valUnified p n)
  · intro no; exact False.elim (no (primeGraph p hp))

theorem chooseGraph (n k:Nat) : CGraph n k (chooseNat n k) :=
  (KummerChoose.Compare.nChooseIff KummerChoose.Checked.factorial_total.exportedNegative n k _).mpr rfl

def bitAt (p n k i:Nat):Nat := if Nat.pow p i ≤ n%Nat.pow p i+k%Nat.pow p i then 1 else 0

def countScan (p n k:Nat):Nat→Nat
  | 0=>0
  | i+1=>countScan p n k i + bitAt p n k (i+1)

theorem filterConsFalse (f:Nat→Bool) (x:Nat) (l:List Nat) (h:f x=false) :
    (x::l).filter f=l.filter f := by
  rw [List.filter,h]

theorem filterConsTrue (f:Nat→Bool) (x:Nat) (l:List Nat) (h:f x=true) :
    (x::l).filter f=x::l.filter f := by
  rw [List.filter,h]

theorem filterAppendCF (f:Nat→Bool) (a b:List Nat): (a++b).filter f=a.filter f++b.filter f := by
  induction a with
  | nil=>rfl
  | cons x xs ih=>
    change (x::(xs++b)).filter f=(x::xs).filter f++b.filter f
    cases h:f x
    · exact (filterConsFalse f x (xs++b) h).trans (ih.trans (congrArg (·++b.filter f) (filterConsFalse f x xs h)).symm)
    · exact (filterConsTrue f x (xs++b) h).trans ((congrArg (x::·) ih).trans (congrArg (·++b.filter f) (filterConsTrue f x xs h)).symm)

theorem countRange (p n k:Nat) (i:Nat) : countScan p n k i = ((List.range' 1 i).filter (carryAt p n k)).length := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change countScan p n k i+bitAt p n k (i+1)=((List.range' 1 (i+1)).filter (carryAt p n k)).length
    rw [ih,rangeSnocCF 1 i,filterAppendCF,appendLen]
    rw [Nat.add_comm 1 i]
    unfold bitAt
    by_cases h:Nat.pow p (i+1)≤n%Nat.pow p (i+1)+k%Nat.pow p (i+1)
    · have hf:carryAt p n k (i+1)=true := decide_eq_true h
      rw [if_pos h,filterConsTrue _ _ [] hf]
      rfl
    · have hf:carryAt p n k (i+1)=false := decide_eq_false h
      rw [if_neg h,filterConsFalse _ _ [] hf]
      rfl

theorem stepLaw (p n k l ac astr bc bs cc cs tc ts:Nat) (hp:0<p)
    (ta:Table ac astr (l+1) (quotientScan p n))
    (tb:Table bc bs (l+1) (quotientScan p k))
    (tc':Table cc cs (l+1) (quotientScan p (n+k)))
    (tt:Table tc ts (l+1) (countScan p n k)) : StepGraph p n k l ac astr bc bs cc cs tc ts := by
  intro i a b c t hi ea eb ec et reject
  have live := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have next := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have ea' := cellUnique ea (ta i old)
  have eb' := cellUnique eb (tb i old)
  have ec' := cellUnique ec (tc' i old)
  have et' := cellUnique et (tt i old)
  cases ea';cases eb';cases ec';cases et'
  let d:=Nat.pow p (i+1)
  have dp:0<d:=powPosCF p hp (i+1)
  apply reject (quotientScan p n (i+1)); intro r1
  apply r1 (quotientScan p k (i+1)); intro r2
  apply r2 (quotientScan p (n+k) (i+1)); intro r3
  apply r3 (bitAt p n k (i+1)); intro r4
  apply r4 d; intro r5
  apply r5 (n%d); intro r6
  apply r6 (k%d); intro r7
  apply r7 ((n+k)%d); intro r8
  apply r8 (quotGraphPA (quotientScan p n i) p); intro r9
  apply r9 (quotGraphPA (quotientScan p k i) p); intro r10
  apply r10 (quotGraphPA (quotientScan p (n+k) i) p); intro r11
  apply r11 (powAt p (i+1)); intro r12
  have divAt (x:Nat):DGraph x d (quotientScan p x (i+1)) (x%d) := by
    intro reject
    apply reject ((nLtIff _ _).mpr (Nat.mod_lt x dp))
    exact Eq.mp (congrArg (fun q=>d*q+x%d=x) (quotPowCF p x hp (i+1)).symm) (splitNat dp x)
  apply r12 (divAt n); intro r13
  apply r13 (divAt k); intro r14
  apply r14 (divAt (n+k)); intro r15
  apply r15
  · intro no
    exact if_neg (Nat.not_le_of_lt ((nLtIff _ _).mp no))
  intro r16
  apply r16
  · intro yes
    exact if_pos ((nLeIff _ _).mp yes)
  intro r17
  apply r17 (ta (i+1) next); intro r18
  apply r18 (tb (i+1) next); intro r19
  exact r19 (tc' (i+1) next) (tt (i+1) next)

theorem valChooseGraph (claim:GraphLaw) (p n k b:Nat) (hp:cleanPrime p) (hnb:DigitLenPA.Compare.floorLog p (n+k)<b) :
    cleanVal p (chooseNat (n+k) k)=carryCount p k n b := by
  apply Decidable.byContradiction
  intro bad
  have hp1:=ValMulPA.MathlibView.lower p hp
  have hp0:=Nat.lt_trans (Nat.succ_pos 0) hp1
  have hbK:=Nat.lt_of_le_of_lt (floorMono p k (n+k) hp1 (Nat.le_add_left _ _)) hnb
  have hbN:=Nat.lt_of_le_of_lt (floorMono p n (n+k) hp1 (Nat.le_add_right _ _)) hnb
  let A:=quotientScan p n
  let B:=quotientScan p k
  let C:=quotientScan p (n+k)
  let T:=countScan p n k
  apply withThreeTables appendLaw b A B C
  intro ac astr bc bs cc cs ta tb tc
  apply tableExists appendLaw T (b+1)
  intro dc hd; apply hd; intro ds td
  have lastA:A b=0:=quotientAtLogBound p n b hp1 hbN
  have lastB:B b=0:=quotientAtLogBound p k b hp1 hbK
  have lastC:C b=0:=quotientAtLogBound p (n+k) b hp1 hnb
  have zA := Eq.mp (congrArg (Cell ac astr b) lastA) (lastCell ta)
  have zB := Eq.mp (congrArg (Cell bc bs b) lastB) (lastCell tb)
  have zC := Eq.mp (congrArg (Cell cc cs b) lastC) (lastCell tc)
  have e:=claim p n k b (T b) (chooseNat (n+k) k) (cleanVal p (chooseNat (n+k) k)) ac astr bc bs cc cs dc ds
    (primeGraph p hp) (chooseGraph (n+k) k) (facGraph p _ hp)
    (firstCell ta) (firstCell tb) (firstCell tc) (firstCell td) zA zB zC (lastCell td)
    (stepLaw p n k b ac astr bc bs cc cs dc ds hp0 ta tb tc td)
  -- The final exponent b contributes no carry, since n+k < p^b.
  have bound : n+k<Nat.pow p b := by
    by_cases zero:n+k=0
    · exact Eq.mp (congrArg (fun x=>x<Nat.pow p b) zero.symm) (powPosCF p hp0 b)
    · have hi:=(DigitLenPA.Compare.floorBounds hp1 (Nat.pos_of_ne_zero zero)).2
      exact Nat.lt_of_lt_of_le hi (powMonoCF p (Nat.le_of_lt hp1) hnb)
  have remOfLt (x:Nat) (hx:x<Nat.pow p b):x%Nat.pow p b=x:=by
    have dp:=powPosCF p hp0 b
    have split:=splitNat dp x
    rw [divZeroOfLtCF x _ dp hx,Nat.mul_zero,Nat.zero_add] at split
    exact split
  have remN:=remOfLt n (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound)
  have remK:=remOfLt k (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound)
  have lastBit:bitAt p n k b=0:=by
    unfold bitAt;rw [remN,remK];exact if_neg (Nat.not_le_of_lt bound)
  cases b with
  | zero=>exact False.elim (Nat.not_lt_zero _ hnb)
  | succ b=>
    have countEq:T (b+1)=countScan p n k b:=(congrArg (countScan p n k b+·) lastBit).trans (Nat.add_zero _)
    have swap:((List.range' 1 b).filter (carryAt p n k)).length=carryCount p k n (b+1):=by
      unfold carryCount
      change ((List.range' 1 b).filter (carryAt p n k)).length=((List.range' 1 b).filter (carryAt p k n)).length
      induction List.range' 1 b with
      | nil=>rfl
      | cons i l ih=>
        have ce:carryAt p n k i=carryAt p k n i:=by unfold carryAt;rw [Nat.add_comm (n%Nat.pow p i) (k%Nat.pow p i)]
        cases h:carryAt p k n i
        · exact (congrArg List.length (filterConsFalse _ _ _ (ce.trans h))).trans (ih.trans (congrArg List.length (filterConsFalse _ _ _ h)).symm)
        · exact (congrArg List.length (filterConsTrue _ _ _ (ce.trans h))).trans ((congrArg Nat.succ ih).trans (congrArg List.length (filterConsTrue _ _ _ h)).symm)

    exact bad (e.trans (countEq.trans ((countRange p n k b).trans swap)))
end Peanlib.KummerGraphExact
#print axioms Peanlib.KummerGraphExact.appendLaw
#print axioms Peanlib.KummerGraphExact.powAt
#print axioms Peanlib.KummerGraphExact.stepLaw
#print axioms Peanlib.KummerGraphExact.valChooseGraph
#print axioms Peanlib.KummerGraphExact.valUnified
#print axioms Peanlib.KummerGraphExact.facGraph
#print axioms Peanlib.KummerGraphExact.chooseGraph
#print axioms Peanlib.KummerGraphExact.primeGraph
#print axioms Peanlib.KummerGraphExact.filterConsFalse
#print axioms Peanlib.KummerGraphExact.filterConsTrue
#print axioms Peanlib.KummerGraphExact.filterAppendCF
#print axioms Peanlib.KummerGraphExact.countRange
