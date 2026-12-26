namespace Peanlib.ScopeListSum

def llZAdd (n:Nat) : ZMod n→ZMod n→ZMod n := Nat.casesOn n Int.add (fun m a b=>⟨(a.val+b.val)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def llZNeg (n:Nat) : ZMod n→ZMod n := Nat.casesOn n Int.neg (fun m a=>⟨(m.succ-a.val)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)

def llXZero (q:Nat) : LucasLehmer.X q := (llZZero q,llZZero q)
def llXOne (q:Nat) : LucasLehmer.X q := (llZOne q,llZZero q)
def llXAdd (q:Nat) (x y:LucasLehmer.X q) : LucasLehmer.X q := (llZAdd q x.1 y.1,llZAdd q x.2 y.2)
def llXNeg (q:Nat) (x:LucasLehmer.X q) : LucasLehmer.X q := (llZNeg q x.1,llZNeg q x.2)
def llXMul (q:Nat) (x y:LucasLehmer.X q) : LucasLehmer.X q := (llZAdd q (llZMul q x.1 y.1) (llZMul q (llZMul q (llZCast q 3) x.2) y.2),llZAdd q (llZMul q x.1 y.2) (llZMul q x.2 y.1))
def llXNatCast (q n:Nat) : LucasLehmer.X q := (llZCast q n,llZZero q)
def llXIntCast (q:Nat) (z:Int) : LucasLehmer.X q := (llZInt q z,llZZero q)

def llIntCode : Int→Nat | .ofNat n=>2*n | .negSucc n=>2*n+1
def llZCode (q:Nat) : ZMod q→Nat := Nat.casesOn q llIntCode (fun _m v=>v.val)

abbrev LLXEvenCode := ∀ a b,2*a=2*b→a=b
abbrev LLXOddCode := ∀ a b,2*a+1=2*b+1→a=b
abbrev LLXCodeDisjoint := ∀ a b,2*a=2*b+1→False
abbrev LLXPairProject := ∀ c d x y u v,Cell c d 0 x→Cell c d 1 y→Cell c d 0 u→Cell c d 1 v→NPair (x=u) (y=v)

theorem llIntCodeEq (even:LLXEvenCode) (odd:LLXOddCode) (dis:LLXCodeDisjoint) (a b:Int) (h:llIntCode a=llIntCode b) : a=b := by
  cases a with
  | ofNat a=>
    cases b with
    | ofNat b=>exact congrArg Int.ofNat (even a b h)
    | negSucc b=>exact False.elim (dis a b h)
  | negSucc a=>
    cases b with
    | ofNat b=>exact False.elim (dis b a h.symm)
    | negSucc b=>exact congrArg Int.negSucc (odd a b h)

theorem llZCodeEq (even:LLXEvenCode) (odd:LLXOddCode) (dis:LLXCodeDisjoint) (q:Nat) (a b:ZMod q) (h:llZCode q a=llZCode q b) : a=b := by
  cases q with
  | zero=>exact llIntCodeEq even odd dis a b h
  | succ q=>exact llFinExt a b h

theorem llXProdEq {q:Nat} (a b:LucasLehmer.X q) (h:a.1=b.1) (k:a.2=b.2) : a=b := by cases a; cases b; cases h; cases k; rfl

def llXDecEq (q:Nat) (a b:LucasLehmer.X q) : Decidable (a=b) :=
  match llZDecEq q a.1 b.1, llZDecEq q a.2 b.2 with
  | isTrue h,isTrue k=>isTrue (llXProdEq a b h k)
  | isFalse h,_=>isFalse (fun e=>h (congrArg Prod.fst e))
  | _,isFalse k=>isFalse (fun e=>k (congrArg Prod.snd e))

theorem llXCoordsValue (app:AppendLaw) (even:LLXEvenCode) (odd:LLXOddCode) (dis:LLXCodeDisjoint) (law:LLXPairProject) (q:Nat) (x:LucasLehmer.X q) (a b:ZMod q) (h1:x.1=a) (h2:x.2=b) : x.1=a∧x.2=b := by
  let : Decidable (x.1=a∧x.2=b) := @instDecidableAnd _ _ (llZDecEq q x.1 a) (llZDecEq q x.2 b)
  apply Decidable.byContradiction; intro bad
  let f:=fun i:Nat=>if i=0 then llZCode q x.1 else llZCode q x.2
  apply tableExists app f 2
  intro c nc; apply nc; intro d tab
  have first:Cell c d 0 (llZCode q x.1) := tab 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have second:Cell c d 1 (llZCode q x.2) := tab 1 ((nLtIff _ _).mpr (Nat.lt_succ_self 1))
  have other1:=Eq.mp (congrArg (fun z=>Cell c d 0 (llZCode q z)) h1) first
  have other2:=Eq.mp (congrArg (fun z=>Cell c d 1 (llZCode q z)) h2) second
  exact law c d _ _ _ _ first second other1 other2 (fun e g=>bad ⟨llZCodeEq even odd dis q _ _ e,llZCodeEq even odd dis q _ _ g⟩)

theorem llXExtValue (app:AppendLaw) (even:LLXEvenCode) (odd:LLXOddCode) (dis:LLXCodeDisjoint) (law:LLXPairProject) (q:Nat) (a b:LucasLehmer.X q) (h1:a.1=b.1) (h2:a.2=b.2) : a=b := by
  have eq:=llXCoordsValue app even odd dis law q a b.1 b.2 h1 h2
  exact llXProdEq a b eq.1 eq.2
end Peanlib.ScopeListSum
