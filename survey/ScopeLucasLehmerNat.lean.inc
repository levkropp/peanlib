namespace Peanlib.ScopeListSum

def llStepNat (q x:Nat) : Nat := (Nat.pow x 2+(q-2))%q

def cleanLLNat (q:Nat) : Nat→Nat
  | 0=>4%q
  | n+1=>llStepNat q (cleanLLNat q n)

def cleanLLAux (z q:Nat) : Nat→Nat
  | 0=>z
  | n+1=>llStepNat q (cleanLLAux z q n)

def cleanLLGo (q:Nat) : Nat→Nat→Nat
  | 0,z=>z
  | n+1,z=>cleanLLGo q n (llStepNat q z)

def cleanLLTail (q n:Nat) : Nat := cleanLLGo q n (4%q)

theorem llGoStep (q n z:Nat) : cleanLLGo q (n+1) z=llStepNat q (cleanLLGo q n z) := by
  induction n generalizing z with
  | zero=>rfl
  | succ n ih=>exact ih (llStepNat q z)

theorem llSquare (x:Nat) : Nat.pow x 2=x*x := congrArg (fun z=>z*x) (Nat.one_mul x)

theorem llStepSquare (q x:Nat) : llStepNat q x=(x*x+(q-2))%q := by unfold llStepNat; rw [llSquare]

abbrev LLStepPA (a b N q d:Nat) := ∀ i x,NLt i N→Cell a b i x→NEx fun y=>NPair (RGraphPA (x*x+d) q y) (Cell a b (i+1) y)
abbrev LLTraceUnique := ∀ a b c d N q sft v u w,Cell a b 0 v→Cell c d 0 v→LLStepPA a b N q sft→LLStepPA c d N q sft→Cell a b N u→Cell c d N w→u=w

theorem llTraceWitness (app:AppendLaw) (q:Nat) (f:Nat→Nat) (h:∀ i,f (i+1)=llStepNat q (f i)) (N:Nat) (no:∀ a b,Cell a b 0 (f 0)→LLStepPA a b N q (q-2)→Cell a b N (f N)→False) : False := by
  apply tableExists app f (N+1)
  intro a na; apply na; intro b tb
  have a0:=tb 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have aN:=tb N ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have step:LLStepPA a b N q (q-2) := by
    intro i x hi hx
    have ilt: i<N := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tb i ((nLtIff _ _).mpr (Nat.lt_trans ilt (Nat.lt_succ_self _))))
    intro reject
    apply reject (f (i+1))
    intro deny
    have er:f (i+1)=(x*x+(q-2))%q := (h i).trans ((llStepSquare q (f i)).trans (congrArg (fun x=>(x*x+(q-2))%q) ex.symm))
    exact deny (Eq.mpr (congrArg (RGraphPA (x*x+(q-2)) q) er) (remGraphPA _ _)) (tb (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ilt)))
  exact no a b a0 step aN

theorem llTraceEqValue (app:AppendLaw) (law:LLTraceUnique) (q N:Nat) (f g:Nat→Nat) (base:f 0=g 0) (hf:∀ i,f (i+1)=llStepNat q (f i)) (hg:∀ i,g (i+1)=llStepNat q (g i)) : f N=g N := by
  apply Decidable.byContradiction; intro bad
  apply llTraceWitness app q f hf N
  intro a b a0 s1 aN
  apply llTraceWitness app q g hg N
  intro c d c0 s2 cN
  exact bad (law a b c d N q (q-2) (f 0) (f N) (g N) a0 (Eq.mpr (congrArg (Cell c d 0) base) c0) s1 s2 aN cN)

theorem llAuxEqValue (app:AppendLaw) (law:LLTraceUnique) (q n:Nat) : cleanLLAux (4%q) q n=cleanLLNat q n := llTraceEqValue app law q n (cleanLLAux (4%q) q) (cleanLLNat q) rfl (fun _=>rfl) (fun _=>rfl)

theorem llTailEqValue (app:AppendLaw) (law:LLTraceUnique) (q n:Nat) : cleanLLTail q n=cleanLLNat q n := llTraceEqValue app law q n (cleanLLTail q) (cleanLLNat q) rfl (fun k=>llGoStep q k (4%q)) (fun _=>rfl)
end Peanlib.ScopeListSum
