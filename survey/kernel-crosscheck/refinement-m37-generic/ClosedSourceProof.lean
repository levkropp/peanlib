import ClosedSource
open Lean
namespace StockSourceProof
set_option maxHeartbeats 1000000
open StockSource

def closed (e:Expr) : Bool := !e.hasLooseBVars && !e.hasFVar && !e.hasMVar && !e.hasLevelParam

theorem read_cons (p:Table) (i j:Nat) (e:Expr) :
    StockSource.read ((i,e)::p) j = if i=j then some e else StockSource.read p j := by
  by_cases h:i=j <;> simp [StockSource.read,h]

theorem read_mem (p:Table) (j:Nat) (e:Expr) (h:StockSource.read p j=some e) :
    (j,e)∈p := by
  induction p with
  | nil=>simp [StockSource.read] at h
  | cons a as ih=>
    obtain ⟨i,v⟩:=a
    rw [read_cons] at h
    split at h
    · rename_i hi
      have hv:v=e:=Option.some.inj h
      subst i; subst v; simp
    · exact .tail _ (ih h)

theorem decodeSource_preserve (p q:Table) (rs:List ExprRow) (j:Nat) (e:Expr)
    (h:decodeSource p rs=some q) (hr:StockSource.read p j=some e) :
    StockSource.read q j=some e := by
  induction rs generalizing p q with
  | nil=>simp [decodeSource] at h; subst q; exact hr
  | cons r rs ih=>
    unfold decodeSource at h
    cases hpr:StockSource.read p r.id with
    | some v=>simp [hpr] at h
    | none=>
      have hi:r.id≠j:=by intro hij;rw [hij,hr] at hpr; contradiction
      cases hn:node p r.node with
      | none=>simp [hpr,hn] at h
      | some v=>
        have hh:decodeSource ((r.id,v)::p) rs=some q:=by simpa [hpr,hn] using h
        exact ih _ _ hh (by simp [read_cons,hi,hr])

theorem decodeValues_preserve (ts:Table) (ids:List Nat) (es:Array RawEnv.RawSlots)
    (ss:Subs) (p q:Table) (rs:List ValueRow) (j:Nat) (e:Expr)
    (h:decodeValues ts ids es ss p rs=some q) (hr:StockSource.read p j=some e) :
    StockSource.read q j=some e := by
  induction rs generalizing p q with
  | nil=>simp [decodeValues] at h; subst q; exact hr
  | cons r rs ih=>
    unfold decodeValues at h
    cases hpr:StockSource.read p r.raw with
    | some v=>simp [hpr] at h
    | none=>
      have hi:r.raw≠j:=by intro hij;rw [hij,hr] at hpr; contradiction
      cases hn:val ts ids es ss p r.node with
      | none=>simp [hpr,hn] at h
      | some v=>
        simp [hpr,hn] at h
        exact ih _ _ h.2 (by simp [read_cons,hi,hr])

theorem decodeValues_closed (ts:Table) (ids:List Nat) (es:Array RawEnv.RawSlots)
    (ss:Subs) (p q:Table) (rs:List ValueRow) (hp:∀ x∈p,closed x.2=true)
    (h:decodeValues ts ids es ss p rs=some q) :
    ∀ x∈q,closed x.2=true := by
  induction rs generalizing p q with
  | nil=>simp [decodeValues] at h; subst q; exact hp
  | cons r rs ih=>
    unfold decodeValues at h
    cases hpr:StockSource.read p r.raw with
    | some v=>simp [hpr] at h
    | none=>
      cases hn:val ts ids es ss p r.node with
      | none=>simp [hpr,hn] at h
      | some v=>
        simp [hpr,hn] at h
        have hc:closed v=true:=by simpa [closed] using h.1
        apply ih _ _ _ h.2
        intro x hx
        rcases List.mem_cons.mp hx with he|he
        · subst x;exact hc
        · exact hp x he

theorem valueLookup_closed (ts:Table) (ids:List Nat) (es:Array RawEnv.RawSlots)
    (ss:Subs) (q:Table) (rs:List ValueRow) (j:Nat) (e:Expr)
    (h:decodeValues ts ids es ss [] rs=some q) (hr:StockSource.read q j=some e) :
    closed e=true :=
by
  have hg:=decodeValues_closed ts ids es ss [] q rs (by simp) h
  exact hg (j,e) (read_mem q j e hr)

/-- Explicit projection reconstruction preserves the exact original
structure name, field ordinal and already decoded value. -/
theorem proj_exact (ts:Table) (ids:List Nat) (es:Array RawEnv.RawSlots) (ss:Subs) (p:Table)
    (s:Name) (i v:Nat) (out:Expr)
    (h:val ts ids es ss p (.proj s i v)=some out) :
    ∃ x,StockSource.read p v=some x ∧ out=.proj s i x := by
  unfold val at h
  cases hv:StockSource.read p v with
  | none=>simp [hv] at h
  | some x=>simp [hv] at h;exact ⟨x,rfl,h.symm⟩

/-- Exact source closure contract, conditional on actual original expression
and actual logical environment binding. Only official stock Expr-level
substitution primitives used; no assumed native evaluator correctness. -/
theorem closeSource_exact (term:Expr) (p:Table) (slots:RawEnv.RawSlots)
    (sub:List Name×List Level) (out:Expr)
    (h:closeSource term p slots sub=some out) :
    sub.1.length=sub.2.length ∧ sub.1.Nodup ∧
    (∀ i∈(List.range (term.instantiateLevelParams sub.1 sub.2).looseBVarRange).filter
      (term.instantiateLevelParams sub.1 sub.2).hasLooseBVar,
      (slots[i]?.join.bind (StockSource.read p)).isSome=true) ∧
    out=(term.instantiateLevelParams sub.1 sub.2).instantiate
      (slots.map (fun i=>(i.bind (StockSource.read p)).getD (.sort .zero))).toArray ∧
    closed out=true := by
  by_cases hs:sub.1.length=sub.2.length ∧ sub.1.Nodup
  · let t:=term.instantiateLevelParams sub.1 sub.2
    let used:=(List.range t.looseBVarRange).filter t.hasLooseBVar
    let args:=slots.map fun i=>(i.bind (StockSource.read p)).getD (.sort .zero)
    let res:=t.instantiate args.toArray
    have h0 : (if used.all (fun i=>(slots[i]?.join.bind (StockSource.read p)).isSome) then
      if closed res then some res else none else none)=some out := by
        simpa [closeSource,hs,t,used,args,res,closed] using h
    by_cases hu:used.all (fun i=>(slots[i]?.join.bind (StockSource.read p)).isSome)=true
    · by_cases hc:closed res=true
      · simp [hu,hc] at h0
        have he:out=res:=h0.symm
        refine ⟨hs.1,hs.2,?_,?_,?_⟩
        · exact List.all_eq_true.mp hu
        · exact he
        · rw [he];exact hc
      · simp [hu,hc] at h0
    · simp [hu] at h0
  · simp [closeSource,hs] at h

#print axioms read_mem
#print axioms decodeSource_preserve
#print axioms decodeValues_preserve
#print axioms decodeValues_closed
#print axioms valueLookup_closed
#print axioms proj_exact
#print axioms closeSource_exact
end StockSourceProof