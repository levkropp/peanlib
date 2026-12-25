namespace Peanlib.ScopeListSum
open Lean Elab Command

abbrev RawMultiCons : Prop := ∀ (x:Nat) (m:Multiset Nat),
  (x ::ₘ m).multinomial = Nat.choose (x+m.sum) x * m.multinomial

abbrev ClosedMultiCons : Prop := ∀ a b c d e f g h N x ss pp mm ss' pp' mm' ff ff' q q' cc : Nat,
  Cell c d 0 0→Cell e f 0 1→Cell g h 0 1→MultiStepGraph a b c d e f g h (N+1)→
  Cell a b N x→Cell c d N ss→Cell e f N pp→Cell g h N mm→
  Cell c d (N+1) ss'→Cell e f (N+1) pp'→Cell g h (N+1) mm'→
  MultiFactGraph ss ff→MultiFactGraph ss' ff'→Peanlib.Compare.nQuot ff pp q→Peanlib.Compare.nQuot ff' pp' q'→MultiChooseGraph (ss+x) x cc→q'=cc*q

def RawMultisetConsRep : Prop := ∀ x : Nat, ∀ l : List Nat,
    ((x ::ₘ (Quot.mk List.Perm l : Multiset Nat)).multinomial = Nat.choose (x + Multiset.sum (Quot.mk List.Perm l)) x * Multiset.multinomial (Quot.mk List.Perm l)) ↔
    (cleanSetMultiCons x (Quot.mk List.Perm l) = MultiChoose (x+cleanSetSum (Quot.mk List.Perm l)) x * cleanSetMulti (Quot.mk List.Perm l))

theorem cleanRepIff (x : Nat) (l : List Nat) :
    (cleanListMulti (x::l) = MultiChoose (x+sumNat l) x * cleanListMulti l) ↔
    (cleanListMulti (x::l) = MultiChoose (x+sumNat l) x * cleanListMulti l) := Iff.rfl

run_cmd do
  let env ← getEnv
  let some (.thmInfo clean) := env.find? `Peanlib.ScopeListSum.cleanRepIff | throwError "clean theorem missing"
  let rawType := mkConst `Peanlib.ScopeListSum.RawMultisetConsRep
  let .ok true := Kernel.isDefEq env {} rawType clean.type | throwError "representative type conversion failed"
  let .ok _ := Kernel.check env {} (Expr.letE `checked rawType (mkConst `Peanlib.ScopeListSum.cleanRepIff) (.bvar 0) false) | throwError "representative typed let failed"
  liftCoreM <| addDecl (.thmDecl {name := `Peanlib.ScopeListSum.rawRepIff, levelParams := [], type := rawType, value := mkConst `Peanlib.ScopeListSum.cleanRepIff})

def multiBetaRead (a b i : Nat) : Nat := a % modulus b i

theorem multiBetaCell (a b i : Nat) : Cell a b i (multiBetaRead a b i) := by
  have hp : 0<modulus b i := Nat.succ_pos _
  intro h
  exact h ((nLtIff _ _).mpr (Nat.mod_lt a hp)) (fun no=>no (a/modulus b i)
    ((Peanlib.Compare.splitNat hp a).symm.trans (congrArg (·+multiBetaRead a b i) (Nat.mul_comm _ _))))

def multiCodedRep (a b n : Nat) : List Nat := ((List.range n).map (multiBetaRead a b)).reverse

theorem multiReverseNilAppend (l : List Nat) : l++[]=l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem multiReverseAppend (l r : List Nat) : (l++r).reverse=r.reverse++l.reverse := by
  induction l with
  | nil => exact (multiReverseNilAppend r.reverse).symm
  | cons a l ih =>
    change (a::(l++r)).reverse=r.reverse++(a::l).reverse
    rw [reverseCons,reverseCons,ih]
    exact appendAssoc _ _ _

theorem multiCodedRepSucc (a b n : Nat) : multiCodedRep a b (n+1)=multiBetaRead a b n::multiCodedRep a b n := by
  unfold multiCodedRep
  rw [factRangeSnoc,factRangeMapAppend,multiReverseAppend]
  rfl

def multiCodeScan (a b : Nat) : Nat→MultiState
  | 0 => multiInitial
  | n+1 => multiNext (multiCodeScan a b n) (multiBetaRead a b n)

theorem multiCodeScanEnd (a b n : Nat) : multiCodeScan a b n=(sumNat (multiCodedRep a b n),prodNat ((multiCodedRep a b n).map MultiFac),cleanListMultiRec (multiCodedRep a b n)) := by
  have fold : multiCodeScan a b n=(multiCodedRep a b n).foldr (fun x st=>multiNext st x) multiInitial := by
    induction n with
    | zero => rfl
    | succ n ih => rw [multiCodedRepSucc]; exact congrArg (fun t=>multiNext t (multiBetaRead a b n)) ih
  exact fold.trans (multiFoldState _)

theorem multiCodeCells (facTotal : MultiFactTotal) {a b c d e f g h L : Nat}
    (si : Cell c d 0 0) (pi : Cell e f 0 1) (mi : Cell g h 0 1) (step : MultiStepGraph a b c d e f g h L) :
    ∀ i : Nat,i≤L→(Cell c d i (multiCodeScan a b i).1 ∧ Cell e f i (multiCodeScan a b i).2.1 ∧ Cell g h i (multiCodeScan a b i).2.2) := by
  intro i
  induction i with
  | zero => exact fun _=>⟨si,pi,mi⟩
  | succ i ih =>
    intro hi
    have prev := ih (Nat.le_of_lt hi)
    let st := multiCodeScan a b i
    let x := multiBetaRead a b i
    have cur := step i x st.1 st.2.1 st.2.2 (MultiFac x) (MultiChoose (st.1+x) x)
      ((nLtIff _ _).mpr hi) (multiBetaCell a b i) prev.1 prev.2.1 prev.2.2
      ((Peanlib.Compare.nFactorialIff facTotal x _).mpr rfl) ((Peanlib.Compare.nChooseIff facTotal (st.1+x) x _).mpr rfl)
    constructor
    · intro no; apply cur; intro first rest; exact first no
    · constructor
      · intro no; apply cur; intro first rest; apply rest; intro second third; exact second no
      · intro no; apply cur; intro first rest; apply rest; intro second third; exact third no

theorem multiClosedCodeRead (facTotal : MultiFactTotal) {a b c d e f g h L k ss pp ff q : Nat}
    (si : Cell c d 0 0) (pi : Cell e f 0 1) (mi : Cell g h 0 1) (step : MultiStepGraph a b c d e f g h L)
    (hk : k≤L) (hs : Cell c d k ss) (hp : Cell e f k pp) (hf : MultiFactGraph ss ff) (hq : Peanlib.Compare.nQuot ff pp q) :
    ss=sumNat (multiCodedRep a b k) ∧ q=cleanListMulti (multiCodedRep a b k) := by
  have st := multiCodeCells facTotal si pi mi step k hk
  have coded := multiCodeScanEnd a b k
  have es := (cellUnique hs st.1).trans (congrArg Prod.fst coded)
  have ep := (cellUnique hp st.2.1).trans (congrArg (fun s : MultiState=>s.2.1) coded)
  have ef := ((Peanlib.Compare.nFactorialIff facTotal ss ff).mp hf).trans (congrArg MultiFac es)
  exact ⟨es,(((Peanlib.Compare.ndivIff ff pp q).mp hq).trans (congrArg₂ Nat.div ef ep)).trans (multiClosedForm _).symm⟩

theorem rawToCodedWith (facTotal : MultiFactTotal) (raw : RawMultiCons) : ClosedMultiCons := by
  intro a b c d e f g h N x ss pp mm ss' pp' mm' ff ff' q q' cc si pi mi step hx hs hp hm hs' hp' hm' hf hf' hq hq' hc
  let l := multiCodedRep a b N
  have old := multiClosedCodeRead facTotal si pi mi step (Nat.le_succ N) hs hp hf hq
  have new := multiClosedCodeRead facTotal si pi mi step (Nat.le_refl (N+1)) hs' hp' hf' hq'
  have rep : multiCodedRep a b (N+1)=x::l := (multiCodedRepSucc a b N).trans (congrArg (·::l) (cellUnique (multiBetaCell a b N) hx))
  have eqNew := new.2.trans (congrArg cleanListMulti rep)
  have eqChoose := ((Peanlib.Compare.nChooseIff facTotal (ss+x) x cc).mp hc).trans (congrArg (fun s=>MultiChoose s x) ((congrArg (·+x) old.1).trans (Nat.add_comm _ _)))
  have rawClean : cleanListMulti (x::l)=MultiChoose (x+sumNat l) x*cleanListMulti l :=
    (rawRepIff x l).mp (raw x (Quot.mk List.Perm l))
  exact eqNew.trans (rawClean.trans (congrArg₂ Nat.mul eqChoose.symm old.2.symm))

theorem multiStepFromTables (facTotal : MultiFactTotal) {a b c d e f g h L : Nat} (v : List Nat)
    (tb : Table a b (L+1) (readNat v)) (ts : Table c d (L+1) (fun i=>(multiScan v multiInitial i).1))
    (tp : Table e f (L+1) (fun i=>(multiScan v multiInitial i).2.1)) (tm : Table g h (L+1) (fun i=>(multiScan v multiInitial i).2.2)) : MultiStepGraph a b c d e f g h L := by
  intro i x ss pp mm ff cc hi hx hs hp hm hf hc
  have il := (nLtIff _ _).mp hi
  have hi' := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have next := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have ex := cellUnique hx (tb i hi')
  have es := cellUnique hs (ts i hi')
  have ep := cellUnique hp (tp i hi')
  have em := cellUnique hm (tm i hi')
  have ef := ((Peanlib.Compare.nFactorialIff facTotal x ff).mp hf).trans (congrArg MultiFac ex)
  have ec := ((Peanlib.Compare.nChooseIff facTotal (ss+x) x cc).mp hc).trans (congrArg₂ MultiChoose (congrArg₂ Nat.add es ex) ex)
  have nextS : Cell c d (i+1) (ss+x) := Eq.mpr (congrArg (Cell c d (i+1)) (congrArg₂ Nat.add es ex)) (ts (i+1) next)
  have nextP : Cell e f (i+1) (ff*pp) := Eq.mpr (congrArg (Cell e f (i+1)) (congrArg₂ Nat.mul ef ep)) (tp (i+1) next)
  have nextM : Cell g h (i+1) (cc*mm) := Eq.mpr (congrArg (Cell g h (i+1)) (congrArg₂ Nat.mul ec em)) (tm (i+1) next)
  exact fun no=>no nextS (fun no'=>no' nextP nextM)

theorem codedToRawWith (app : AppendLaw) (facTotal : MultiFactTotal) (coded : ClosedMultiCons) : RawMultiCons := by
  intro x m
  induction m using Quot.ind
  rename_i l
  apply (rawRepIff x l).mpr
  change cleanListMulti (x::l)=MultiChoose (x+sumNat l) x*cleanListMulti l
  apply Decidable.byContradiction
  intro bad
  let n := l.length
  let v := (x::l).reverse
  let st := multiScan v multiInitial
  have oldState : st n=(sumNat l,prodNat (l.map MultiFac),cleanListMultiRec l) := by
    change multiScan (x::l).reverse multiInitial l.length=_
    rw [reverseCons]
    exact (multiScanPrefix l.reverse [x] _ l.length ((reverseLen l).symm ▸ Nat.le_refl l.length)).trans ((multiRevScanEnd l _).trans (multiFoldState l))
  have newState : st (n+1)=(sumNat (x::l),prodNat ((x::l).map MultiFac),cleanListMultiRec (x::l)) := (multiRevScanEnd (x::l) _).trans (multiFoldState (x::l))
  have lastX : readNat v n=x := by
    change readNat (x::l).reverse l.length=x
    rw [reverseCons]
    exact reverseLen l ▸ readAppendLast l.reverse x
  apply tableExists app (readNat v) (n+2)
  intro a ar; apply ar; intro b tb
  apply tableExists app (fun i=>(st i).1) (n+2)
  intro c cr; apply cr; intro d ts
  apply tableExists app (fun i=>(st i).2.1) (n+2)
  intro e er; apply er; intro f tp
  apply tableExists app (fun i=>(st i).2.2) (n+2)
  intro g gr; apply gr; intro h tm
  have step := multiStepFromTables facTotal v tb ts tp tm
  have live0 := (nLtIff _ _).mpr (Nat.zero_lt_succ (n+1))
  have live1 := (nLtIff _ _).mpr (Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n+1)))
  have live2 := (nLtIff _ _).mpr (Nat.lt_succ_self (n+1))
  have inputX := Eq.mp (congrArg (Cell a b n) lastX) (tb n live1)
  have s0 := Eq.mp (congrArg (Cell c d n) (congrArg Prod.fst oldState)) (ts n live1)
  have p0 := Eq.mp (congrArg (Cell e f n) (congrArg (fun t : MultiState=>t.2.1) oldState)) (tp n live1)
  have m0 := Eq.mp (congrArg (Cell g h n) (congrArg (fun t : MultiState=>t.2.2) oldState)) (tm n live1)
  have s1 := Eq.mp (congrArg (Cell c d (n+1)) (congrArg Prod.fst newState)) (ts (n+1) live2)
  have p1 := Eq.mp (congrArg (Cell e f (n+1)) (congrArg (fun t : MultiState=>t.2.1) newState)) (tp (n+1) live2)
  have m1 := Eq.mp (congrArg (Cell g h (n+1)) (congrArg (fun t : MultiState=>t.2.2) newState)) (tm (n+1) live2)
  have F0 := (Peanlib.Compare.nFactorialIff facTotal (sumNat l) (MultiFac (sumNat l))).mpr rfl
  have F1 := (Peanlib.Compare.nFactorialIff facTotal (sumNat (x::l)) (MultiFac (sumNat (x::l)))).mpr rfl
  have q0 := (Peanlib.Compare.ndivIff (MultiFac (sumNat l)) (prodNat (l.map MultiFac)) (cleanListMulti l)).mpr (multiClosedForm l)
  have q1 := (Peanlib.Compare.ndivIff (MultiFac (sumNat (x::l))) (prodNat ((x::l).map MultiFac)) (cleanListMulti (x::l))).mpr (multiClosedForm (x::l))
  have choose := (Peanlib.Compare.nChooseIff facTotal (sumNat l+x) x (MultiChoose (x+sumNat l) x)).mpr (congrArg (fun s=>MultiChoose s x) (Nat.add_comm _ _))
  exact bad (coded a b c d e f g h n x _ _ _ _ _ _ _ _ _ _ _ (ts 0 live0) (tp 0 live0) (tm 0 live0) step inputX s0 p0 m0 s1 p1 m1 F0 F1 q0 q1 choose)

-- These wrappers discharge representation witnesses using the verified PA
-- bundle, which includes both totality and the closed-form cons theorem.
theorem codedTarget : ClosedMultiCons := by
  intro a b c d e f g h n x ss pp mm ss' pp' mm' ff ff' q q' cc si pi mi step hx hs hp hm hs' hp' hm' hf hf' hq hq' hc
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro facTotal rest
  apply rest
  intro balance rest
  apply rest
  intro chooseTotal rest
  apply rest
  intro chooseFact rest
  apply rest
  intro chooseDiv coded
  exact bad (coded a b c d e f g h n x ss pp mm ss' pp' mm' ff ff' q q' cc si pi mi step hx hs hp hm hs' hp' hm' hf hf' hq hq' hc)

theorem rawToCoded (raw : RawMultiCons) : ClosedMultiCons := by
  intro a b c d e f g h n x ss pp mm ss' pp' mm' ff ff' q q' cc si pi mi step hx hs hp hm hs' hp' hm' hf hf' hq hq' hc
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro facTotal rest
  exact bad (rawToCodedWith facTotal raw a b c d e f g h n x ss pp mm ss' pp' mm' ff ff' q q' cc si pi mi step hx hs hp hm hs' hp' hm' hf hf' hq hq' hc)

theorem codedToRaw (coded : ClosedMultiCons) : RawMultiCons := by
  intro x m
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro facTotal rest
  exact bad (codedToRawWith app facTotal coded x m)

theorem closedSemanticEquivalence : RawMultiCons ↔ ClosedMultiCons := ⟨rawToCoded,codedToRaw⟩
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.codedTarget
#print axioms Peanlib.ScopeListSum.rawToCoded
#print axioms Peanlib.ScopeListSum.codedToRaw
#print axioms Peanlib.ScopeListSum.closedSemanticEquivalence
