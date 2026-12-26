namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PairView Nat.Partrec.Code

def readField (field:Row→Nat) (l:List Row) (i:Nat) : Nat :=
  if h:i<l.length then field (l[i]'h) else 0

theorem fieldRead (field:Row→Nat) (l:List Row) (i:Nat) (h:i<l.length) :
    readField field l i=field (l[i]'h) := dif_pos h

abbrev RowTables (T:Tables) (l:List Row) :=
    Table T.a0 T.b0 l.length (readField Row.spent l) ∧
    Table T.a1 T.b1 l.length (readField Row.code l) ∧
    Table T.a2 T.b2 l.length (readField Row.input l) ∧
    Table T.a3 T.b3 l.length (readField Row.out l)

theorem nodeAt {T:Tables} {l:List Row} (tb:RowTables T l) (i:Nat) (hi:i<l.length) :
    NodeG T i (l[i]'hi) :=
  np (Eq.mp (congrArg (Cell T.a0 T.b0 i) (fieldRead Row.spent l i hi)) (tb.1 i ((nLtIff _ _).mpr hi)))
    (np (Eq.mp (congrArg (Cell T.a1 T.b1 i) (fieldRead Row.code l i hi)) (tb.2.1 i ((nLtIff _ _).mpr hi)))
      (np (Eq.mp (congrArg (Cell T.a2 T.b2 i) (fieldRead Row.input l i hi)) (tb.2.2.1 i ((nLtIff _ _).mpr hi)))
        (Eq.mp (congrArg (Cell T.a3 T.b3 i) (fieldRead Row.out l i hi)) (tb.2.2.2 i ((nLtIff _ _).mpr hi)))))

theorem rowEq (r s:Row) (e0:r.spent=s.spent) (e1:r.code=s.code) (e2:r.input=s.input) (e3:r.out=s.out) : r=s := by
  cases r
  cases s
  cases e0;cases e1;cases e2;cases e3;rfl

theorem nodeUnique {T:Tables} {i:Nat} {r s:Row} (a:NodeG T i r) (b:NodeG T i s) : r=s := by
  apply rowEq
  · exact Decidable.byContradiction (fun no=>a (fun x _=>b (fun y _=>no (cellUnique x y))))
  · exact Decidable.byContradiction (fun no=>a (fun _ x=>b (fun _ y=>x (fun a _=>y (fun b _=>no (cellUnique a b))))))
  · exact Decidable.byContradiction (fun no=>a (fun _ x=>b (fun _ y=>x (fun _ a=>y (fun _ b=>a (fun a _=>b (fun b _=>no (cellUnique a b))))))))
  · exact Decidable.byContradiction (fun no=>a (fun _ x=>b (fun _ y=>x (fun _ a=>y (fun _ b=>a (fun _ a=>b (fun _ b=>no (cellUnique a b))))))))

theorem earlierGraph {T:Tables} {l:List Row} (tb:RowTables T l) (i:Nat) (r:Row) (h:Earlier l i r) : ChildG T i r := by
  obtain ⟨j,hj,hl,e⟩:=h
  exact ne j (np ((nLtIff _ _).mpr hj) (e ▸ nodeAt tb j hl))

theorem lawOfRows {T:Tables} {K:Nat} {l:List Row} {root:Row}
    (wt:WT K (l++[root])) (tb:RowTables T (l++[root])) : LawG T l.length K := by
  intro i d c n x hi node
  have il:i<(l++[root]).length := by
    rw [lengthAppend]
    exact Nat.lt_succ_of_le ((nLeIff _ _).mp hi)
  let rr:=(l++[root])[i]'il
  have eq: (⟨d,c,n,x⟩:Row)=rr := nodeUnique node (nodeAt tb i il)
  have info:=wt.info i il
  have valid:NPair (NLt (rr.input+rr.spent) K) (RulesG T i rr) :=
    np ((nLtIff _ _).mpr info.1) (ruleToGraph T i (earlierGraph tb i) info.2)
  exact Eq.mpr (congrArg (fun r=>NPair (NLt (r.input+r.spent) K) (RulesG T i r)) eq) valid

theorem traceOfRows (app:AppendLaw) {K c n x:Nat} (l:List Row)
    (wt:WT K (l++[⟨0,c,n,x⟩])) : TraceG K c n x := by
  let root:Row:=⟨0,c,n,x⟩
  let rows:=l++[root]
  intro deny
  apply tableExists app (readField Row.spent rows) rows.length
  intro a0 ha0
  apply ha0
  intro b0 t0
  apply tableExists app (readField Row.code rows) rows.length
  intro a1 ha1
  apply ha1
  intro b1 t1
  apply tableExists app (readField Row.input rows) rows.length
  intro a2 ha2
  apply ha2
  intro b2 t2
  apply tableExists app (readField Row.out rows) rows.length
  intro a3 ha3
  apply ha3
  intro b3 t3
  let T:Tables:=⟨a0,b0,a1,b1,a2,b2,a3,b3⟩
  have tb:RowTables T rows:=⟨t0,t1,t2,t3⟩
  have hi:l.length<rows.length := by
    unfold rows;rw [lengthAppend];exact Nat.lt_succ_self _
  have nr:NodeG T l.length root := (readSnocEnd l root hi) ▸ nodeAt tb l.length hi
  have law:=lawOfRows wt tb
  exact deny a0 (ne b0 (ne a1 (ne b1 (ne a2 (ne b2 (ne a3 (ne b3 (ne l.length (np nr law)))))))))

theorem traceOfExec (app:AppendLaw) {k:Nat} {a:Code} {n x:Nat} (h:Exec k a n x) :
    TraceG k (encodeCode a) n x := by
  obtain ⟨l,h⟩:=traceFromExec h k 0 (Nat.add_zero k)
  exact traceOfRows app l h
end Peanlib.PartrecEval
