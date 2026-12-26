namespace Peanlib.ScopeListSum

def llZCast (n:Nat) : Nat→ZMod n := Nat.casesOn n Int.ofNat (fun m a=>⟨a%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def llZZero (n:Nat) : ZMod n := Nat.casesOn n (Int.ofNat 0) (fun m=>⟨0,Nat.succ_pos m⟩)
def llZOne (n:Nat) : ZMod n := Nat.casesOn n (Int.ofNat 1) (fun m=>⟨1%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def llZMul (n:Nat) : ZMod n→ZMod n→ZMod n := Nat.casesOn n Int.mul (fun m a b=>⟨(a.val*b.val)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def llZSub (n:Nat) : ZMod n→ZMod n→ZMod n := Nat.casesOn n Int.sub (fun m a b=>⟨((m.succ-b.val)+a.val)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def llZPow (n:Nat) : Nat→ZMod n→ZMod n := Nat.casesOn n (fun k a=>Int.pow a k) (fun m=> @npowRec (Fin m.succ) ⟨llZOne m.succ⟩ ⟨llZMul m.succ⟩)
def llZInt (n:Nat) : Int→ZMod n := Nat.casesOn n id (fun m a=> if 0≤a then ⟨a.natAbs%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩ else ⟨(m.succ-a.natAbs%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)

def cleanLLZModQ (q:Nat) : Nat→ZMod q
  | 0=>llZCast q 4
  | i+1=>llZSub q (llZPow q 2 (cleanLLZModQ q i)) (llZCast q 2)

def cleanLLZMod (p:Nat) := cleanLLZModQ (llQ p)

def cleanLLPlain : Nat→Int
  | 0=>4
  | i+1=>Int.sub (Int.pow (cleanLLPlain i) 2) 2

def llPlainNat : Nat→Nat
  | 0=>4
  | i+1=>Nat.pow (llPlainNat i) 2-2

abbrev LLAddReduce := ∀ x r d q u v,RGraphPA x q r→RGraphPA (x+d) q u→RGraphPA (r+d) q v→u=v
abbrev LLSquareReduce := ∀ x r d q u v,RGraphPA x q r→RGraphPA (x*x+d) q u→RGraphPA (r*r+d) q v→u=v
abbrev LLPlainStep (a b N:Nat) := ∀ i x,NLt i N→Cell a b i x→NEx fun y=>NPair (LLSub (x*x) 2 y) (NPair (NLe 2 (x*x)) (Cell a b (i+1) y))
abbrev LLPlainModTrace := ∀ a b c d N q sft initial u v,NLe 2 q→LLSub q 2 sft→RGraphPA 4 q initial→Cell a b 0 4→Cell c d 0 initial→LLPlainStep a b N→LLStepPA c d N q sft→Cell a b N u→Cell c d N v→RGraphPA u q v
abbrev LLModulusGe3 := ∀ p q,LLPower p (q+1)→NLe 2 p→NLe 3 q
abbrev LLRemUnique := ∀ x q a b,RGraphPA x q a→RGraphPA x q b→a=b

theorem llZIntOfNat (q x:Nat) : llZInt q (Int.ofNat x)=llZCast q x := by
  cases q with
  | zero=>rfl
  | succ q=>
    change (if 0≤Int.ofNat x then (⟨x%q.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin q.succ) else ⟨(q.succ-x%q.succ)%q.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)=⟨x%q.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩
    exact if_pos (show (0:Int)≤Int.ofNat x from (llIntLeNat 0 x).mpr (Nat.zero_le _))

theorem llFinExt {n:Nat} (a b:Fin n) (h:a.val=b.val) : a=b := by cases a; cases b; cases h; rfl

def llZDecEq (q:Nat) : (a b:ZMod q)→Decidable (a=b) := by
  cases q with
  | zero=>exact fun a b=>inferInstance
  | succ q=>
    intro a b
    match Nat.decEq a.val b.val with
    | isTrue h=>exact isTrue (llFinExt a b h)
    | isFalse h=>exact isFalse (fun e=>h (congrArg Fin.val e))

theorem llZValPowTwo (small:LLSmallRem) (m:Nat) (h:3≤m+1) (a:ZMod (m+1)) : (llZPow (m+1) 2 a).val=(a.val*a.val)%(m+1) := by
  change (((1%(m+1)*a.val)%(m+1))*a.val)%(m+1)=_
  have h1:1<m+1 := Nat.lt_of_lt_of_le (by decide:1<3) h
  rw [llSmallRemValue small 1 _ h1,Nat.one_mul,llSmallRemValue small a.val _ a.isLt]

theorem llZValStep (small:LLSmallRem) (red:LLAddReduce) (m:Nat) (h:3≤m+1) (a:ZMod (m+1)) :
    (llZSub (m+1) (llZPow (m+1) 2 a) (llZCast (m+1) 2)).val=llStepNat (m+1) a.val := by
  have h2:2<m+1 := h
  have t2:=llSmallRemValue small 2 _ h2
  have pw:=llZValPowTwo small m h a
  rw [llStepSquare]
  change ((m+1-2%(m+1))+(llZPow (m+1) 2 a).val)%(m+1)=_
  rw [t2,pw,Nat.add_comm (m+1-2)]
  exact (red (a.val*a.val) ((a.val*a.val)%(m+1)) (m+1-2) (m+1) _ _ (remGraphPA _ _) (remGraphPA _ _) (remGraphPA _ _)).symm

theorem llZModValValue (app:AppendLaw) (uniq:LLTraceUnique) (small:LLSmallRem) (red:LLAddReduce) (m i:Nat) (h:3≤m+1) :
    (cleanLLZModQ (m+1) i).val=cleanLLNat (m+1) i :=
  llTraceEqValue app uniq (m+1) i (fun k=>(cleanLLZModQ (m+1) k).val) (cleanLLNat (m+1)) rfl (fun k=>llZValStep small red m h (cleanLLZModQ (m+1) k)) (fun _=>rfl)

theorem llNatBound (m i:Nat) (hm:0<m) : cleanLLNat m i<m := by
  cases i with | zero=>exact Nat.mod_lt _ hm | succ i=>exact Nat.mod_lt _ hm

theorem llZModNatValue (app:AppendLaw) (uniq:LLTraceUnique) (small:LLSmallRem) (red:LLAddReduce) (q i:Nat) (h:3≤q) : cleanLLZModQ q i=llZCast q (cleanLLNat q i) := by
  cases q with
  | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
  | succ m=>
    apply llFinExt
    change (cleanLLZModQ (m+1) i).val=cleanLLNat (m+1) i%(m+1)
    exact (llZModValValue app uniq small red m i h).trans ((llSmallRemValue small _ _ (llNatBound (m+1) i (Nat.zero_lt_succ _))).symm)

theorem llAddLeCancel (a b c:Nat) (h:a+b≤a+c) : b≤c := by
  induction a with
  | zero=>rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih=>rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.le_of_succ_le_succ h)

theorem llPlainGe4 (n:Nat) : 4≤llPlainNat n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    change 4≤Nat.pow (llPlainNat n) 2-2
    rw [llSquare]
    have h:6≤llPlainNat n*llPlainNat n := Nat.le_trans (by decide:6≤4*4) (Nat.mul_le_mul ih ih)
    have h2:2≤llPlainNat n*llPlainNat n := Nat.le_trans (by decide:2≤6) h
    exact llAddLeCancel 2 4 _ (Eq.mpr (congrArg (Nat.le 6) (addSub h2)) h)

theorem llPlainIntEq (i:Nat) : cleanLLPlain i=Int.ofNat (llPlainNat i) := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change Int.sub (Int.pow (cleanLLPlain i) 2) 2=Int.ofNat (Nat.pow (llPlainNat i) 2-2)
    rw [ih]
    change Int.subNatNat (Nat.pow (llPlainNat i) 2) 2=_
    rw [llSquare]
    exact llSubIntNat _ _ (llSquareNatGe2 _ (Nat.le_trans (by decide:2≤4) (llPlainGe4 i)))

theorem llPlainTraceWitness (app:AppendLaw) (N:Nat) (no:∀ a b,Cell a b 0 4→LLPlainStep a b N→Cell a b N (llPlainNat N)→False) : False := by
  apply tableExists app llPlainNat (N+1)
  intro a na; apply na; intro b tb
  have first:Cell a b 0 4 := tb 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have final:=tb N ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have st:LLPlainStep a b N := by
    intro i x hi hx
    have ilt:i<N := (nLtIff _ _).mp hi
    have e:=cellUnique hx (tb i ((nLtIff _ _).mpr (Nat.lt_trans ilt (Nat.lt_succ_self _))))
    have ff:llPlainNat (i+1)=x*x-2 := by change Nat.pow (llPlainNat i) 2-2=_; rw [llSquare,←e]
    have hh:2≤x*x := llSquareNatGe2 x (Nat.le_trans (by decide:2≤4) (e ▸ llPlainGe4 i))
    intro reject; apply reject (llPlainNat (i+1)); intro go
    exact go (Eq.mpr (congrArg (LLSub (x*x) 2) ff) (llSubWitness _ _)) (fun no=>no ((nLeIff _ _).mpr hh) (tb (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ilt))))
  exact no a b first st final

theorem llPlainModValue (app:AppendLaw) (trace:LLPlainModTrace) (rem:LLRemUnique) (q n:Nat) (hq:2≤q) : llPlainNat n%q=cleanLLNat q n := by
  apply Decidable.byContradiction; intro bad
  apply llPlainTraceWitness app n
  intro a b a0 sa aN
  apply llTraceWitness app q (cleanLLNat q) (fun _=>rfl) n
  intro c d c0 sc cN
  have e:=trace a b c d n q (q-2) (4%q) (llPlainNat n) (cleanLLNat q n) ((nLeIff _ _).mpr hq) (llSubWitness q 2) (remGraphPA 4 q) a0 c0 sa sc aN cN
  exact bad (rem (llPlainNat n) q _ _ (remGraphPA _ _) e)

theorem llQGe3Value (app:AppendLaw) (law:LLModulusGe3) (p:Nat) (hp:2≤p) : 3≤llQ p := (nLeIff _ _).mp (law p (llQ p) (llPowerWitness app p) ((nLeIff _ _).mpr hp))

theorem llZModEqPlainValue (app:AppendLaw) (uniq:LLTraceUnique) (small:LLSmallRem) (red:LLAddReduce) (trace:LLPlainModTrace) (rem:LLRemUnique) (ge3:LLModulusGe3) (p i:Nat) (hp:2≤p) :
    cleanLLZMod p i=llZInt (llQ p) (cleanLLPlain i) := by
  have qh:=llQGe3Value app ge3 p hp
  have q2:2≤llQ p := Nat.le_trans (by decide:2≤3) qh
  have eq:=llPlainModValue app trace rem (llQ p) i q2
  rw [llPlainIntEq,llZIntOfNat]
  calc
    cleanLLZMod p i=llZCast (llQ p) (cleanLLNat (llQ p) i) := llZModNatValue app uniq small red _ i qh
    _=llZCast (llQ p) (llPlainNat i) := by
      cases E:llQ p with
      | zero=>exact False.elim (Nat.not_succ_le_zero _ (E ▸ qh))
      | succ m=>
        apply llFinExt
        change cleanLLNat (m+1) i%(m+1)=llPlainNat i%(m+1)
        rw [E] at eq
        rw [←eq]
        exact llSmallRemValue small _ _ (Nat.mod_lt _ (Nat.zero_lt_succ _))

theorem llZModEqSignedValue (app:AppendLaw) (uniq:LLTraceUnique) (pos:LLModulusPos) (ge2:LLModulusGe2) (bound:LLRemBound) (negBound:LLNegBound) (small:LLSmallRem) (shift:LLModShift) (red:LLAddReduce) (ge3:LLModulusGe3) (p i:Nat) :
    cleanLLZMod p i=llZInt (llQ p) (cleanLLSigned p i) := by
  cases p with
  | zero=>
    change cleanLLZModQ 0 i=cleanLLSigned 0 i
    induction i with
    | zero=>rfl
    | succ i ih=>
      change Int.sub (Int.pow (cleanLLZModQ 0 i) 2) 2=Int.emod (Int.sub (Int.pow (cleanLLSigned 0 i) 2) 2) 0
      rw [ih,llIntRemZero]
  | succ p=>
    cases p with
    | zero=>
      change cleanLLZModQ 1 i=llZInt 1 (cleanLLSigned 1 i)
      apply llFinExt
      exact Nat.le_antisymm (Nat.le_trans (Nat.le_of_lt_succ (cleanLLZModQ 1 i).isLt) (Nat.zero_le _)) (Nat.le_trans (Nat.le_of_lt_succ (llZInt 1 (cleanLLSigned 1 i)).isLt) (Nat.zero_le _))
    | succ p=>
      have hp:2≤p+2:=Nat.le_add_left 2 p
      have qh:=llQGe3Value app ge3 (p+2) hp
      rw [←llSignedNatEqValue app uniq pos ge2 bound negBound small shift (p+2) i hp,llZIntOfNat]
      exact llZModNatValue app uniq small red _ i qh
end Peanlib.ScopeListSum
