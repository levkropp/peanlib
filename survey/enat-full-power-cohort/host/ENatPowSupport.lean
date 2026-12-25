import ENatPowGraphRealize
import ENatConcreteSupport
namespace Peanlib.ENatPow
open Peanlib.ENatPowCompare Peanlib.ENatConcrete Peanlib.ENatBridge Peanlib.ENatPowerBridge
local instance (priority := high) : HPow Nat Nat Nat := ⟨Nat.pow⟩
local instance (priority := high) : DecidableEq ENat := WithTop.decidableEq (α:=Nat)
def PowG (a n z:Nat) := nTrace (fun _ x=>x*a) n z
theorem powGraph (a n z:Nat) : PowG a n z ↔ z = a^n :=
  nPowerIff Peanlib.ENatPowChecked.power_total.exportedNegative a n z
theorem powReal (a n:Nat) : PowG a n (a^n) := (powGraph a n _).mpr rfl
def PosCert : Prop := ∀ a:Nat,nle 1 a→∀ n x:Nat,PowG a n x→nle 1 x
def MonoBaseCert : Prop := ∀ a b:Nat,nle a b→∀ n x y:Nat,PowG a n x→PowG b n y→nle x y
def MonoExpCert : Prop := ∀ a n m x y:Nat,nle 1 a→nle n m→PowG a n x→PowG a m y→nle x y
def StrictExpCert : Prop := ∀ a n m x y:Nat,nle 2 a→nle n.succ m→PowG a n x→PowG a m y→nle x.succ y
def AddExpCert : Prop := ∀ a n x:Nat,PowG a n x→∀ m y:Nat,PowG a m y→PowG a (n+m) (x*y)
def MulBaseCert : Prop := ∀ a b n x y:Nat,PowG a n x→PowG b n y→PowG (a*b) n (x*y)
def MulExpCert : Prop := ∀ a n x:Nat,PowG a n x→∀ m y:Nat,PowG x m y→PowG a (n*m) y
theorem natPos (H:PosCert) {a n:Nat} (h:0<a) : 0<a^n :=
  (nltIff 0 _).mp (H a ((nltIff 0 _).mpr h) n _ (powReal a n))
theorem natMonoBase (H:MonoBaseCert) {a b n:Nat} (h:a≤b) : a^n≤b^n :=
  (nleIff _ _).mp (H a b ((nleIff _ _).mpr h) n _ _ (powReal a n) (powReal b n))
theorem natMonoExp (H:MonoExpCert) {a n m:Nat} (ha:0<a) (h:n≤m) : a^n≤a^m :=
  (nleIff _ _).mp (H a n m _ _ ((nltIff 0 _).mpr ha) ((nleIff _ _).mpr h) (powReal a n) (powReal a m))
theorem natStrictExp (H:StrictExpCert) {a n m:Nat} (ha:1<a) (h:n<m) : a^n<a^m :=
  (nltIff _ _).mp (H a n m _ _ ((nltIff 1 _).mpr ha) ((nltIff _ _).mpr h) (powReal a n) (powReal a m))
theorem natAddExp (H:AddExpCert) (a n m:Nat) : a^(n+m)=a^n*a^m :=
  ((powGraph a (n+m) _).mp (H a n _ (powReal a n) m _ (powReal a m))).symm
theorem natMulBase (H:MulBaseCert) (a b n:Nat) : (a*b)^n=a^n*b^n :=
  ((powGraph (a*b) n _).mp (H a b n _ _ (powReal a n) (powReal b n))).symm
theorem natMulExp (H:MulExpCert) (a n m:Nat) : a^(n*m)=(a^n)^m :=
  ((powGraph a (n*m) _).mp (H a n _ (powReal a n) m _ (powReal (a^n) m))).symm
theorem ePowZero (x:ENat) : epow x ezero=eone := by cases x using ENat.recTopCoe <;> rfl
theorem ePowOne (x:ENat) : epow x eone=x := by
  cases x using ENat.recTopCoe with
  | top=>rfl
  | coe a=>exact congrArg (fun n:Nat=>(n:ENat)) (Nat.one_mul a)
theorem eOnePow (y:ENat) : epow eone y=eone := by
  cases y using ENat.recTopCoe with
  | top=>rfl
  | coe n=>exact congrArg (fun n:Nat=>(n:ENat)) (Nat.one_pow _)
theorem eZeroPow {y:ENat} (h:y≠ezero) : epow ezero y=ezero := by
  cases y using ENat.recTopCoe with
  | top=>rfl
  | coe n=>
    cases n with
    | zero=>exact False.elim (h rfl)
    | succ n=>exact congrArg (fun n:Nat=>(n:ENat)) (Nat.mul_zero _)
theorem eTopPow {y:ENat} (h:y≠ezero) : epow etop y=etop := by
  cases y using ENat.recTopCoe with
  | top=>rfl
  | coe n=>cases n with
    | zero=>exact False.elim (h rfl)
    | succ n=>rfl
theorem ePowTop {x:ENat} (h:eone<x) : epow x etop=etop := by
  cases x using ENat.recTopCoe with
  | top=>rfl
  | coe a=>
    cases a with
    | zero=>exact False.elim (Nat.noConfusion (Nat.le_antisymm ((castLT _ _).mp h) (Nat.zero_le _)))
    | succ a=>cases a with
      | zero=>exact False.elim (Nat.lt_irrefl _ ((castLT _ _).mp h))
      | succ a=>rfl
theorem eZeroLe (x:ENat) : ezero≤x := by
  cases x using ENat.recTopCoe with
  | top=>exact eLeTop _
  | coe a=>exact (castLE _ _).mpr (Nat.zero_le _)
theorem eRefl (x:ENat) : x≤x := by
  cases x using ENat.recTopCoe with
  | top=>exact eLeTop _
  | coe a=>exact (castLE _ _).mpr (Nat.le_refl _)
theorem eOneLe {x:ENat} (h:x≠ezero) : eone≤x := by
  cases x using ENat.recTopCoe with
  | top=>exact eLeTop _
  | coe a=>cases a with
    | zero=>exact False.elim (h rfl)
    | succ a=>exact (castLE _ _).mpr (Nat.succ_le_succ (Nat.zero_le _))
theorem ePowPos (H:PosCert) {x y:ENat} (h:x≠ezero) : ezero<epow x y := by
  cases x using ENat.recTopCoe with
  | top=>cases y using ENat.recTopCoe with
    | top=>exact eNatLtTop 0
    | coe b=>cases b with
      | zero=>exact (castLT _ _).mpr (Nat.zero_lt_succ 0)
      | succ b=>exact eNatLtTop 0
  | coe a=>
    cases a with
    | zero=>exact False.elim (h rfl)
    | succ a=>cases y using ENat.recTopCoe with
      | top=>cases a with
        | zero=>exact (castLT _ _).mpr (Nat.zero_lt_succ 0)
        | succ a=>exact eNatLtTop 0
      | coe b=>exact (castLT _ _).mpr (natPos H (Nat.zero_lt_succ a))
theorem ePosNe {x:ENat} (h:ezero<x) : x≠ezero := by
  intro eq; rw [eq] at h
  exact Nat.lt_irrefl _ ((castLT _ _).mp h)
theorem ePowOneLe (H:PosCert) {x y:ENat} (h:x≠ezero) : eone≤epow x y :=
  eOneLe (ePosNe (ePowPos H h))
theorem ePowEqZero (H:PosCert) (x y:ENat) : epow x y=ezero ↔ x=ezero ∧ y≠ezero := by
  constructor
  · intro h
    have hx : x=ezero := Decidable.byContradiction (fun ne=>ePosNe (ePowPos H ne) h)
    have hy : y≠ezero := by intro eq;subst y;rw [ePowZero] at h;exact Nat.noConfusion (Nat.succ.inj (show 2=1 from congrArg code h))
    exact ⟨hx,hy⟩
  · intro h
    rw [h.1]
    exact eZeroPow h.2

theorem ePowRightMono (H:MonoExpCert) {x y z:ENat} (hx:x≠ezero) (h:y≤z) : epow x y≤epow x z := by
  cases y using ENat.recTopCoe with
  | top=>
    cases z using ENat.recTopCoe with
    | top=>exact eRefl _
    | coe z=>exact False.elim (eTopNotLeNat z h)
  | coe y=>
    cases z using ENat.recTopCoe with
    | top=>
      cases x using ENat.recTopCoe with
      | top=>exact eLeTop _
      | coe x=>cases x with
        | zero=>exact False.elim (hx rfl)
        | succ x=>cases x with
          | zero=>simp only [show ((1:Nat):ENat)=eone from rfl,eOnePow]; exact eRefl _
          | succ x=>exact eLeTop _
    | coe z=>
      cases x using ENat.recTopCoe with
      | top=>
        cases z with
        | zero=>
          have hy:=Nat.eq_zero_of_le_zero ((castLE _ _).mp h)
          subst y; exact eRefl _
        | succ z=>exact eLeTop _
      | coe x=>
        cases x with
        | zero=>exact False.elim (hx rfl)
        | succ x=>exact (castLE _ _).mpr (natMonoExp H (Nat.zero_lt_succ x) ((castLE _ _).mp h))
theorem ePowLeftMono (H:MonoBaseCert) (P:PosCert) {x y z:ENat} (h:x≤z) : epow x y≤epow z y := by
  cases y using ENat.recTopCoe with
  | top=>
    cases x using ENat.recTopCoe with
    | top=>cases z using ENat.recTopCoe with
      | top=>exact eRefl _
      | coe z=>exact False.elim (eTopNotLeNat z h)
    | coe x=>cases x with
      | zero=>exact eZeroLe _
      | succ x=>cases x with
        | zero=>
          have hn:z≠ezero:=by intro eq;subst z;exact Nat.noConfusion (Nat.eq_zero_of_le_zero ((castLE _ _).mp h))
          exact ePowOneLe P hn
        | succ x=>
          cases z using ENat.recTopCoe with
          | top=>exact eLeTop _
          | coe z=>cases z with
            | zero=>exact False.elim (Nat.noConfusion (Nat.eq_zero_of_le_zero ((castLE _ _).mp h)))
            | succ z=>cases z with
              | zero=>exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le x))) ((castLE _ _).mp h)))
              | succ z=>exact eRefl _
  | coe y=>
    cases y with
    | zero=>simp only [show ((0:Nat):ENat)=ezero from rfl,ePowZero]; exact eRefl _
    | succ y=>
      cases z using ENat.recTopCoe with
      | top=>exact eLeTop _
      | coe z=>
        cases x using ENat.recTopCoe with
        | top=>exact False.elim (eTopNotLeNat z h)
        | coe x=>exact (castLE _ _).mpr (natMonoBase H ((castLE _ _).mp h))
theorem ePowEqOne (H:MonoExpCert) (x y:ENat) : epow x y=eone ↔ x=eone ∨ y=ezero := by
  constructor
  · intro h
    by_cases hy:y=ezero
    · exact Or.inr hy
    · apply Or.inl
      cases x using ENat.recTopCoe with
      | top=>change epow etop y=eone at h; rw [eTopPow hy] at h; exact False.elim (eTopNeNat 1 h)
      | coe x=>cases x with
        | zero=>change epow ezero y=eone at h;rw [eZeroPow hy] at h; exact False.elim (Nat.noConfusion (Nat.succ.inj (show 1=2 from congrArg code h)))
        | succ x=>cases x with
          | zero=>rfl
          | succ x=>
            have hp:=ePowRightMono H (x:=((x.succ.succ:Nat):ENat)) (y:=eone) (z:=y) (by intro eq;cases eq) (eOneLe hy)
            rw [ePowOne,h] at hp
            exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le x))) ((castLE _ _).mp hp)))
  · intro h
    cases h with
    | inl hx=>rw [hx,eOnePow]
    | inr hy=>rw [hy,ePowZero]

theorem eMulZero (x:ENat) : emul x ezero=ezero := by
  cases x using ENat.recTopCoe with
  | top=>rfl
  | coe x=>exact congrArg (fun n:Nat=>(n:ENat)) (Nat.mul_zero _)
theorem eZeroMul (x:ENat) : emul ezero x=ezero := by
  cases x using ENat.recTopCoe with
  | top=>rfl
  | coe x=>exact congrArg (fun n:Nat=>(n:ENat)) (Nat.zero_mul _)
theorem eOneMul (x:ENat) : emul eone x=x := by
  cases x using ENat.recTopCoe with
  | top=>rfl
  | coe x=>exact congrArg (fun n:Nat=>(n:ENat)) (Nat.one_mul _)
theorem eMulOne (x:ENat) : emul x eone=x := by
  cases x using ENat.recTopCoe with
  | top=>rfl
  | coe x=>exact congrArg (fun n:Nat=>(n:ENat)) (Nat.mul_one _)
theorem eTopMul {x:ENat} (h:x≠ezero) : emul etop x=etop := by
  cases x using ENat.recTopCoe with
  | top=>rfl
  | coe x=>cases x with
    | zero=>exact False.elim (h rfl)
    | succ x=>rfl
theorem eMulTop {x:ENat} (h:x≠ezero) : emul x etop=etop := by
  cases x using ENat.recTopCoe with
  | top=>rfl
  | coe x=>cases x with
    | zero=>exact False.elim (h rfl)
    | succ x=>rfl
theorem eNonzeroAdd {x y:ENat} (h:x≠ezero) : x+y≠ezero := by
  cases x using ENat.recTopCoe with
  | top=>exact eTopNeNat _
  | coe x=>cases x with
    | zero=>exact False.elim (h rfl)
    | succ x=>cases y using ENat.recTopCoe with
      | top=>exact eTopNeNat _
      | coe y=>intro eq; exact Nat.noConfusion (Nat.eq_zero_of_add_eq_zero_right (Nat.succ.inj (show (x.succ+y).succ=1 from congrArg code eq)))
theorem eAddTop (x:ENat) : x+etop=etop := by cases x using ENat.recTopCoe <;> rfl
theorem eTopAdd (x:ENat) : etop+x=etop := by cases x using ENat.recTopCoe <;> rfl
theorem eAddPow (H:AddExpCert) (P:PosCert) (x y z:ENat) : epow x (y+z)=emul (epow x y) (epow x z) := by
  by_cases hx:x=ezero
  · subst x
    by_cases hy:y=ezero
    · subst y;rw [eAddZeroLeft,ePowZero,eOneMul]
    · rw [eZeroPow hy,eZeroMul,eZeroPow (eNonzeroAdd hy)]
  · by_cases hx1:x=eone
    · subst x; rw [eOnePow,eOnePow,eOnePow,eOneMul]
    · have hgt:eone<x:=by
        cases x using ENat.recTopCoe with
        | top=>exact eNatLtTop 1
        | coe a=>cases a with
          | zero=>exact False.elim (hx rfl)
          | succ a=>cases a with
            | zero=>exact False.elim (hx1 rfl)
            | succ a=>exact (castLT _ _).mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
      cases y using ENat.recTopCoe with
      | top=>change epow x (etop+z)=emul (epow x etop) (epow x z);rw [eTopAdd,ePowTop hgt,eTopMul (ePosNe (ePowPos P hx))]
      | coe y=>
        cases z using ENat.recTopCoe with
        | top=>change epow x ((y:ENat)+etop)=emul (epow x (y:ENat)) (epow x etop);rw [eAddTop,ePowTop hgt,eMulTop (ePosNe (ePowPos P hx))]
        | coe z=>
          cases x using ENat.recTopCoe with
          | top=>
            cases y with
            | zero=>rw [show ((0:Nat):ENat)=ezero from rfl,eAddZeroLeft,ePowZero,eOneMul]
            | succ y=>
              cases z with
              | zero=>rw [show ((0:Nat):ENat)=ezero from rfl,show ((y.succ:Nat):ENat)+ezero=((y.succ:Nat):ENat) from rfl,ePowZero,eMulOne]
              | succ z=>rfl
          | coe x=>exact congrArg (fun n:Nat=>(n:ENat)) (natAddExp H x y z)

theorem eGtOne {x:ENat} (h0:x≠ezero) (h1:x≠eone) : eone<x := by
  cases x using ENat.recTopCoe with
  | top=>exact eNatLtTop 1
  | coe a=>cases a with
    | zero=>exact False.elim (h0 rfl)
    | succ a=>cases a with
      | zero=>exact False.elim (h1 rfl)
      | succ a=>exact (castLT _ _).mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
theorem eGtOneNeZero {x:ENat} (h:eone<x) : x≠ezero := by
  intro eq;subst x;exact Nat.noConfusion (Nat.eq_zero_of_le_zero ((castLT _ _).mp h))
theorem eMulGtOne {x y:ENat} (hx:eone<x) (hy:eone<y) : eone<emul x y := by
  cases x using ENat.recTopCoe with
  | top=>
    change eone<emul etop y
    rw [eTopMul (eGtOneNeZero hy)]
    exact eNatLtTop 1
  | coe x=>cases y using ENat.recTopCoe with
    | top=>
      change eone<emul (x:ENat) etop
      rw [eMulTop (eGtOneNeZero hx)]
      exact eNatLtTop 1
    | coe y=>
      have ax:2≤x:=(castLT 1 x).mp hx
      have ay:2≤y:=(castLT 1 y).mp hy
      exact (castLT 1 _).mpr (Nat.le_trans (show 2≤2*2 from by decide) (Nat.mul_le_mul ax ay))
theorem eMulPow (H:MulBaseCert) (P:PosCert) (x y z:ENat) : epow (emul x y) z=emul (epow x z) (epow y z) := by
  by_cases hz:z=ezero
  · subst z;rw [ePowZero,ePowZero,ePowZero,eOneMul]
  · by_cases hx:x=ezero
    · subst x; rw [eZeroMul,eZeroPow hz,eZeroMul]
    · by_cases hy:y=ezero
      · subst y;rw [eMulZero,eZeroPow hz,eMulZero]
      · cases z using ENat.recTopCoe with
        | top=>
          change epow (emul x y) etop=emul (epow x etop) (epow y etop)
          by_cases hx1:x=eone
          · subst x;rw [eOneMul,eOnePow,eOneMul]
          · by_cases hy1:y=eone
            · subst y;rw [eMulOne,eOnePow,eMulOne]
            · have gx:=eGtOne hx hx1
              have gy:=eGtOne hy hy1
              rw [ePowTop (eMulGtOne gx gy),ePowTop gx,ePowTop gy]
              rfl
        | coe z=>
          cases x using ENat.recTopCoe with
          | top=>
            change epow (emul etop y) (z:ENat)=emul (epow etop (z:ENat)) (epow y (z:ENat))
            rw [eTopMul hy,eTopPow hz,eTopMul (ePosNe (ePowPos P hy))]
          | coe x=>
            cases y using ENat.recTopCoe with
            | top=>
              change epow (emul (x:ENat) etop) (z:ENat)=emul (epow (x:ENat) (z:ENat)) (epow etop (z:ENat))
              rw [eMulTop hx,eTopPow hz,eMulTop (ePosNe (ePowPos P hx))]
            | coe y=>exact congrArg (fun n:Nat=>(n:ENat)) (natMulBase H x y z)
theorem eMulNonzero {x y:ENat} (hx:x≠ezero) (hy:y≠ezero) : emul x y≠ezero := by
  cases x using ENat.recTopCoe with
  | top=>change emul etop y≠ezero;rw [eTopMul hy];exact eTopNeNat _
  | coe x=>cases y using ENat.recTopCoe with
    | top=>change emul (x:ENat) etop≠ezero;rw [eMulTop hx];exact eTopNeNat _
    | coe y=>
      intro eq
      have eq0:x*y=0:=Nat.succ.inj (show (x*y).succ=1 from congrArg code eq)
      exact (Nat.mul_eq_zero.mp eq0).elim (fun h=>hx (congrArg (fun n:Nat=>(n:ENat)) h)) (fun h=>hy (congrArg (fun n:Nat=>(n:ENat)) h))
theorem ePowGtOne (H:MonoExpCert) {x y:ENat} (hx:eone<x) (hy:y≠ezero) : eone<epow x y := by
  have h:=ePowRightMono H (x:=x) (y:=eone) (z:=y) (eGtOneNeZero hx) (eOneLe hy)
  rw [ePowOne] at h
  cases x using ENat.recTopCoe with
  | top=>
    have eq:epow ⊤ y=etop:=eTopPow hy
    rw [eq];exact eNatLtTop 1
  | coe x=>
    generalize hv:epow (x:ENat) y=v at h ⊢
    cases v using ENat.recTopCoe with
    | top=>exact eNatLtTop 1
    | coe v=>exact (castLT 1 v).mpr (Nat.le_trans ((castLT 1 x).mp hx) ((castLE x v).mp h))
theorem ePowMul (H:MulExpCert) (M:MonoExpCert) (x y z:ENat) : epow x (emul y z)=epow (epow x y) z := by
  by_cases hy:y=ezero
  · subst y;rw [eZeroMul,ePowZero,eOnePow]
  · by_cases hz:z=ezero
    · subst z;rw [eMulZero,ePowZero,ePowZero]
    · by_cases hx:x=ezero
      · subst x;rw [eZeroPow (eMulNonzero hy hz),eZeroPow hy,eZeroPow hz]
      · by_cases hx1:x=eone
        · subst x;rw [eOnePow,eOnePow,eOnePow]
        · have hg:=eGtOne hx hx1
          cases y using ENat.recTopCoe with
          | top=>
            change epow x (emul etop z)=epow (epow x etop) z
            rw [eTopMul hz,ePowTop hg,eTopPow hz]
          | coe y=>
            cases z using ENat.recTopCoe with
            | top=>
              change epow x (emul (y:ENat) etop)=epow (epow x (y:ENat)) etop
              rw [eMulTop hy,ePowTop hg,ePowTop (ePowGtOne M hg hy)]
            | coe z=>
              cases x using ENat.recTopCoe with
              | top=>
                change epow etop (emul (y:ENat) (z:ENat))=epow (epow etop (y:ENat)) (z:ENat)
                rw [eTopPow (eMulNonzero hy hz),eTopPow hy,eTopPow hz]
              | coe x=>exact congrArg (fun n:Nat=>(n:ENat)) (natMulExp H x y z)

def eDecLtTop (y:ENat) : Decidable (y<etop) :=
  match y with
  | none=>isFalse (eTopNotLt etop)
  | some n=>isTrue (eNatLtTop n)
def ePowDefRhs (x y:ENat) : ENat :=
  @ite ENat (y<etop) (eDecLtTop y) (npow x (ENat.toNat y)) (if x=ezero then ezero else if x=eone then eone else etop)
def TotalCert : Prop := ∀ a n:Nat,nEx (PowG a n)
theorem ePowDef (H:TotalCert) (x y:ENat) : epow x y=ePowDefRhs x y := by
  cases y using ENat.recTopCoe with
  | top=>rfl
  | coe y=>
    cases x using ENat.recTopCoe with
    | top=>rfl
    | coe x=>
      have h : PowG x y (Nat.pow x y) := (nPowerIff H x y _).mpr rfl
      exact congrArg (fun n:Nat=>(n:ENat)) ((nPowerIff H x y _).mp h)
end Peanlib.ENatPow
