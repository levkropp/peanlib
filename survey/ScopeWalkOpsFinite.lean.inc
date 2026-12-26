namespace Peanlib.WalkOpsFinite
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkEndDarts Peanlib.WalkNilIndex Peanlib.WalkSupportRelations Peanlib.WalkDecompose Peanlib.WalkConstructInverse Peanlib.WalkBasicFinite Peanlib.WalkReverse Peanlib.WalkReverseDarts Peanlib.WalkSubwalkBase Peanlib.FunctionIterate Peanlib.ScopeListSum
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem appendAssocPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk b d) (r:G.Walk d e) :
    p.append (q.append r)=(p.append q).append r := by
  apply walkExtDartsPA c
  calc
    _=p.darts++(q.append r).darts:=dartsAppendPA c _ _
    _=p.darts++(q.darts++r.darts):=congrArg (List.append p.darts) (dartsAppendPA c q r)
    _=(p.darts++q.darts)++r.darts:=(appendAssocCF p.darts q.darts r.darts).symm
    _=(p.append q).darts++r.darts:=congrArg (fun l=>l++r.darts) (dartsAppendPA c p q).symm
    _=_:=(dartsAppendPA c _ _).symm
theorem appendConcatPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk b d) (h:G.Adj d e) :
    p.append (q.concat h)=(p.append q).concat h :=
  appendAssocPA c p q (Walk.cons h Walk.nil)
theorem concatAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (h:G.Adj b d) (q:G.Walk d e) :
    (p.concat h).append q=p.append (Walk.cons h q) :=
  (appendAssocPA c p (Walk.cons h Walk.nil) q).symm
theorem reverseAuxDartsCF {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk a d) :
    (p.reverseAux q).darts=(p.darts.map Dart.symm).reverse++q.darts := by
  induction p with
  | nil=>rfl
  | @cons a b e h p ih=>
    let d:G.Dart:=⟨(b,a),h.symm⟩
    have hd:(Walk.cons h.symm q).darts=d::q.darts:=rfl
    have hm:(Walk.cons h p).darts.map Dart.symm=d::p.darts.map Dart.symm:=rfl
    calc
      _=(p.darts.map Dart.symm).reverse++(Walk.cons h.symm q).darts:=ih (Walk.cons h.symm q)
      _=(p.darts.map Dart.symm).reverse++(d::q.darts):=congrArg (List.append (p.darts.map Dart.symm).reverse) hd
      _=((p.darts.map Dart.symm).reverse++[d])++q.darts:=(appendAssocCF (p.darts.map Dart.symm).reverse [d] q.darts).symm
      _=(d::p.darts.map Dart.symm).reverse++q.darts:=congrArg (fun l=>l++q.darts) (rotReverseCons d _).symm
      _=_:=congrArg (fun l=>l.reverse++q.darts) hm.symm
theorem reverseAuxEqPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk a d) :
    p.reverseAux q=p.reverse.append q := by
  apply walkExtDartsPA c
  exact (reverseAuxDartsCF p q).trans ((congrArg (fun l=>l++q.darts) (dartsReversePA c p).symm).trans (dartsAppendPA c _ _).symm)
theorem appendReverseAuxPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk b d) (r:G.Walk a e) :
    (p.append q).reverseAux r=q.reverseAux (p.reverseAux r) := by
  calc
    _=(p.append q).reverse.append r:=reverseAuxEqPA c _ _
    _=(q.reverse.append p.reverse).append r:=congrArg (fun t=>t.append r) (walkReverseAppendPA c p q)
    _=q.reverse.append (p.reverse.append r):=(appendAssocPA c _ _ _).symm
    _=q.reverse.append (p.reverseAux r):=congrArg (q.reverse.append) (reverseAuxEqPA c p r).symm
    _=_:=(reverseAuxEqPA c q _).symm
theorem reverseAuxAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk a d) (r:G.Walk d e) :
    (p.reverseAux q).append r=p.reverseAux (q.append r) := by
  calc
    _=(p.reverse.append q).append r:=congrArg (fun t=>t.append r) (reverseAuxEqPA c p q)
    _=p.reverse.append (q.append r):=(appendAssocPA c _ _ _).symm
    _=_:=(reverseAuxEqPA c p _).symm
theorem concatPositivePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (h:G.Adj b d) : 0<(p.concat h).length := by
  rw [show p.concat h=p.append (Walk.cons h Walk.nil) from rfl,walkAppendLengthPA (arithC c)]
  exact Nat.zero_lt_succ _
theorem concatInjPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk a d}
    {h:G.Adj b e} {g:G.Adj d e} (he:p.concat h=q.concat g) : ∃ hv:b=d,p.copy rfl hv=q := by
  have ep:p.length+1=(p.concat h).length:=(walkAppendLengthPA (arithC c) p (Walk.cons h Walk.nil)).symm
  have eq:q.length+1=(q.concat g).length:=(walkAppendLengthPA (arithC c) q (Walk.cons g Walk.nil)).symm
  have hlen:p.length=q.length:=Nat.succ.inj (ep.trans ((congrArg Walk.length he).trans eq.symm))
  have e1:(p.concat h).getVert p.length=b:=(appendVertLeftPA c p (Walk.cons h Walk.nil) p.length (Nat.le_refl _)).trans (walkEndpointPA c p p.length (Nat.le_refl _))
  have e2:(q.concat g).getVert p.length=d:=(congrArg (q.concat g).getVert hlen).trans ((appendVertLeftPA c q (Walk.cons g Walk.nil) q.length (Nat.le_refl _)).trans (walkEndpointPA c q q.length (Nat.le_refl _)))
  have ev:b=d:=e1.symm.trans ((congrArg (fun t=>t.getVert p.length) he).trans e2)
  refine ⟨ev,?_⟩
  cases ev
  apply walkExtIndexPA c hlen
  intro i hi
  have hj:i≤q.length:=Eq.mp (congrArg (fun n=>i≤n) hlen) hi
  exact (appendVertLeftPA c p (Walk.cons h Walk.nil) i hi).symm.trans ((congrArg (fun t=>t.getVert i) he).trans (appendVertLeftPA c q (Walk.cons g Walk.nil) i hj))
theorem appendNilIffPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} {p:G.Walk a b} {q:G.Walk b d} :
    (p.append q).Nil↔p.Nil∧q.Nil := by
  constructor
  · intro hn
    have e:p.length+q.length=0:=(walkAppendLengthPA (arithC c) p q).symm.trans ((lenNilCF _).mpr hn)
    have hp:p.length≤0:=Eq.mp (congrArg (fun n=>p.length≤n) e) (leAddBoundCF p.length q.length)
    have hq:q.length≤0:=Eq.mp (congrArg (fun n=>q.length≤n) ((addComm (arithC c) q.length p.length).trans e)) (leAddBoundCF q.length p.length)
    exact ⟨(lenNilCF p).mp (Nat.eq_zero_of_le_zero hp),(lenNilCF q).mp (Nat.eq_zero_of_le_zero hq)⟩
  · intro h;cases h.1;cases h.2;exact Walk.Nil.nil
theorem nilReversePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} :
    p.reverse.Nil↔p.Nil :=
  (lenNilCF p.reverse).symm.trans ((⟨fun e=>(walkReverseLengthPA (arithC c) p).symm.trans e,fun e=>(walkReverseLengthPA (arithC c) p).trans e⟩ : _↔_).trans (lenNilCF p))
theorem supportConcatEndPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.support=p.support.dropLast.concat b :=
  (supportDropLastConcatPA c p).symm.trans (concatAppendCF _ _)
theorem adjStartSndPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:¬p.Nil) :
    G.Adj a p.snd :=
  Eq.mp (congrArg (fun v=>G.Adj v p.snd) p.getVert_zero) (getVertAdjPA c p 0 (positiveLenCF p h))
theorem consTailPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:¬p.Nil) :
    Walk.cons (adjStartSndPA c p h) p.tail=p := by
  apply walkExtSupportPA c
  exact (congrArg (List.cons a) (supportTailPA c p h)).trans (supportHeadTailCF p).symm
theorem concatDropLastPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:G.Adj p.penultimate b) :
    p.dropLast.concat h=p := by
  have hn:¬p.Nil:=fun hp=>by cases hp;exact G.loopless.irrefl _ h
  apply walkExtSupportPA c
  exact (supportAppendPA c p.dropLast (Walk.cons h Walk.nil)).trans ((congrArg (fun s=>s++[b]) (supportDropLastPA c p hn)).trans (supportDropLastConcatPA c p))
theorem consExistsConcatPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (h:G.Adj a b) (p:G.Walk b d) :
    ∃ (x:V) (q:G.Walk a x) (h':G.Adj x d),Walk.cons h p=q.concat h' := by
  let z:=Walk.cons h p
  have hn:¬z.Nil:=fun hn=>Nat.noConfusion ((lenNilCF z).mpr hn)
  exact ⟨z.penultimate,z.dropLast,adjPenultimatePA c z hn,(concatDropLastPA c z _).symm⟩
theorem concatExistsConsPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (h:G.Adj b d) :
    ∃ (x:V) (g:G.Adj a x) (q:G.Walk x d),p.concat h=Walk.cons g q := by
  let z:=p.concat h
  have hn:¬z.Nil:=fun hn=>Nat.ne_of_gt (concatPositivePA c p h) ((lenNilCF z).mpr hn)
  exact ⟨z.snd,adjStartSndPA c z hn,z.tail,(consTailPA c z hn).symm⟩
end Peanlib.WalkOpsFinite
