import ENatConcreteSupport
namespace Peanlib.ENatLayer
open Peanlib.ENatBridge Peanlib.ENatConcrete Peanlib.Compare

def LiftCodeCert:Prop := ∀ c v d:Nat,c=v.succ→nPair (c=d.succ→v=d) (v=d→c=d.succ)
def SuccShiftCert:Prop := ∀ x y:Nat,nPair (nle x y→nle x.succ y.succ) (nle x.succ y.succ→nle x y)
def SuccPosCert:Prop := ∀ x:Nat,nle x.succ x.succ

theorem liftCodeIffCF (H:LiftCodeCert) (c v d:Nat) (h:c=v.succ) : c=d.succ↔v=d :=
  (nBiIff Iff.rfl Iff.rfl).mp (H c v d h)

theorem natSuccShiftCF (H:SuccShiftCert) (a b:Nat) : a≤b↔a<b.succ :=
  (nBiIff (nleIff _ _) (nltIff _ _)).mp (H a b)

theorem natSuccLeCF (H:SuccShiftCert) (a b:Nat) : a.succ≤b↔a<b :=
  ⟨fun h=>Nat.lt_of_succ_lt_succ ((natSuccShiftCF H a.succ b).mp h),
    fun h=>(natSuccShiftCF H a.succ b).mpr (Nat.succ_lt_succ h)⟩

def elift (a:ENat) (h:a<etop) : Nat :=
  WithTop.untop a (fun e=>by
    change a=etop at e
    exact eTopNotLt etop (e ▸ h))

theorem eliftCode (a:ENat) (h:a<etop) : code a=(elift a h).succ := by
  cases a using ENat.recTopCoe with
  | top=>exact False.elim (eTopNotLt etop h)
  | coe a=>rfl

theorem eliftCastCF (H:LiftCodeCert) (a:ENat) (h:a<etop) : ((elift a h:Nat):ENat)=a :=
  injectCode ((liftCodeIffCF H (code a) (elift a h) (elift a h) (eliftCode a h)).mpr rfl).symm

theorem eliftToNatCF (H:LiftCodeCert) (a:ENat) (h:a<etop) : elift a h=ENat.toNat a :=
  (liftCodeIffCF H (code a) (elift a h) (ENat.toNat a) (eliftCode a h)).mp (toNatFiniteCode a ((finiteLt a).mpr h))

theorem eliftLtCF (H:LiftCodeCert) (a:ENat) (h:a<etop) (n:Nat) : elift a h<n↔a<(n:ENat) :=
  (castLT _ _).symm.trans (iff_of_eq (congrArg (fun x:ENat=>x<(n:ENat)) (eliftCastCF H a h)))

theorem eliftLeCF (H:LiftCodeCert) (a:ENat) (h:a<etop) (n:Nat) : elift a h≤n↔a≤(n:ENat) :=
  (castLE _ _).symm.trans (iff_of_eq (congrArg (fun x:ENat=>x≤(n:ENat)) (eliftCastCF H a h)))

theorem ltEliftCF (H:LiftCodeCert) (n:Nat) (a:ENat) (h:a<etop) : n<elift a h↔(n:ENat)<a :=
  (castLT _ _).symm.trans (iff_of_eq (congrArg (fun x:ENat=>(n:ENat)<x) (eliftCastCF H a h)))

theorem leEliftCF (H:LiftCodeCert) (n:Nat) (a:ENat) (h:a<etop) : n≤elift a h↔(n:ENat)≤a :=
  (castLE _ _).symm.trans (iff_of_eq (congrArg (fun x:ENat=>(n:ENat)≤x) (eliftCastCF H a h)))

theorem eliftNatCF (H:LiftCodeCert) (n:Nat) : elift (n:ENat) (eNatLtTop n)=n :=
  eliftToNatCF H _ _

theorem eAddLtLeft (a b:ENat) (h:a+b<etop) : a<etop := by
  cases a using ENat.recTopCoe with
  | top=>exact False.elim (eTopNotLt etop h)
  | coe a=>exact eNatLtTop a

theorem eAddLtRight (a b:ENat) (h:a+b<etop) : b<etop := by
  apply eAddLtLeft b a
  rwa [eAddComm]

theorem eliftAddCF (H:LiftCodeCert) (a b:ENat) (h:a+b<etop) :
    elift (a+b) h=elift a (eAddLtLeft a b h)+elift b (eAddLtRight a b h) := by
  apply (liftCodeIffCF H (code (a+b)) (elift (a+b) h) _ (eliftCode _ _)).mp
  have E:= congrArg code ((congrArg₂ (fun x y:ENat=>x+y) (eliftCastCF H a (eAddLtLeft a b h)) (eliftCastCF H b (eAddLtRight a b h))).symm)
  exact E

theorem eToNatEqCF (H:LiftCodeCert) (a:ENat) (n:Nat) (hn:n≠0) :
    ENat.toNat a=n↔a=(n:ENat) := by
  cases a using ENat.recTopCoe with
  | top=>
    exact ⟨fun e=>False.elim (hn e.symm),fun e=>False.elim (eTopNeNat n e)⟩
  | coe a=>
    exact ((liftCodeIffCF H a.succ a n rfl).symm.trans ⟨fun h=>injectCode h,fun h=>congrArg code h⟩)

def esucc (a:ENat) : ENat :=
  match a with
  | none => none
  | some n => if n.succ=n then none else some n.succ

theorem esuccNatCF (H:SuccPosCert) (n:Nat) : esucc (n:ENat)=(n.succ:ENat) := by
  have hn:n.succ≠n:=fun e=>Nat.lt_irrefl n (Eq.mp (congrArg (Nat.lt n) e) ((nltIff n n.succ).mp (H n)))
  change (if n.succ=n then none else some n.succ)=(some n.succ:ENat)
  rw [if_neg hn]

theorem esuccTopCF (H:SuccPosCert) : esucc etop=etop := by
  apply injectCode
  -- the sentinel equality is the zero case of the certified successor identity.
  exact Nat.le_antisymm (Nat.zero_le _) (Nat.zero_le _)

theorem esuccAddCF (H:SuccPosCert) (a:ENat) : esucc a=a+eone := by
  cases a using ENat.recTopCoe with
  | top=>exact esuccTopCF H
  | coe a=>exact esuccNatCF H a

def bcode : WithBot ENat→Nat
  | none=>0
  | some a =>(code a).succ

def bdecode : Nat→WithBot ENat
  | 0=>none
  | n+1=>some (decode n)

theorem bdecodeCode (a:WithBot ENat): bdecode (bcode a)=a := by
  cases a with
  | bot=>rfl
  | coe a=>exact congrArg (fun a:ENat=>some a) (decode_code a)

def tcode : WithTop ENat→Nat := fun x=>bcode x
def tdecode : Nat→WithTop ENat := fun n=>bdecode n

def bcast (n:Nat) : WithBot ENat := some (n:ENat)
def bbot : WithBot ENat := none
def btop : WithBot ENat := some etop
def badd (a b:WithBot ENat) : WithBot ENat := Option.map₂ (fun x y:ENat=>x+y) a b

def tcast (n:Nat) : WithTop ENat := some (n:ENat)
def ttop : WithTop ENat := none
def tinner : WithTop ENat := some etop
def tadd (a b:WithTop ENat) : WithTop ENat := Option.map₂ (fun x y:ENat=>x+y) a b

def ble (a b:WithBot ENat) : Prop := @WithBot.LE ENat _ a b
def blt (a b:WithBot ENat) : Prop := @WithBot.LT ENat _ a b

theorem bBotLe (a:WithBot ENat) : ble bbot a := @WithBot.LE.bot_le ENat _ a
theorem bBotLtSome (a:ENat) : blt bbot (some a) := @WithBot.LT.bot_lt ENat _ a
theorem bSomeNotLeBot (a:ENat) : ¬ble (some a) bbot := by intro h;cases h
theorem bSomeNotLtBot (a:ENat) : ¬blt (some a) bbot := by intro h;cases h
theorem bBotNotLtBot : ¬blt bbot bbot := by intro h;cases h

theorem bSomeLe (a b:ENat) : ble (some a) (some b)↔a≤b := by
  constructor
  · intro h;cases h with | coe_le_coe h=>exact h
  · intro h;exact @WithBot.LE.coe_le_coe ENat _ a b h
theorem bSomeLt (a b:ENat) : blt (some a) (some b)↔a<b := by
  constructor
  · intro h;cases h with | coe_lt_coe h=>exact h
  · intro h;exact @WithBot.LT.coe_lt_coe ENat _ a b h

theorem bAddComm (a b:WithBot ENat) : badd a b=badd b a := by
  cases a with
  | bot=>cases b <;> rfl
  | coe a=>cases b with
    | bot=>rfl
    | coe b=>exact congrArg (fun x:ENat=>(some x:WithBot ENat)) (eAddComm a b)

theorem bAddCancelCF (H:AddCancelCert) (a b:WithBot ENat) (c:Nat) :
    badd a (bcast c)=badd b (bcast c)↔a=b := by
  constructor
  · intro h
    cases a with
    | bot=>cases b with
      | bot=>rfl
      | coe b=>cases h
    | coe a=>cases b with
      | bot=>cases h
      | coe b=>
        have E:a+(c:ENat)=b+(c:ENat):=Option.some.inj h
        exact congrArg (fun x:ENat=>(some x:WithBot ENat)) (eAddInjectRightCF H (c:ENat) a b (eNatNeTop c) E)
  · intro e;rw [e]

theorem bAddCancelLeftCF (H:AddCancelCert) (a b:WithBot ENat) (c:Nat) :
    badd (bcast c) a=badd (bcast c) b↔a=b := by
  have E:=bAddCancelCF H a b c
  rw [bAddComm (bcast c) a,bAddComm (bcast c) b]
  exact E

theorem eAddLePreserve (n a b:ENat) (h:a≤b) : n+a≤n+b := by
  cases n using ENat.recTopCoe with
  | top=>exact eLeTop _
  | coe n=>
    cases b using ENat.recTopCoe with
    | top=>exact eLeTop _
    | coe b=>
      cases a using ENat.recTopCoe with
      | top=>exact False.elim (eTopNotLeNat b h)
      | coe a=>exact (castLE _ _).mpr (Nat.add_le_add_left ((castLE _ _).mp h) n)

theorem bAddLeCancelCF (H:SubBoundCert) (a b:WithBot ENat) (c:Nat) :
    ble (badd (bcast c) a) (badd (bcast c) b)↔ble a b := by
  cases a with
  | bot=>cases b <;> exact ⟨fun _=>bBotLe _,fun _=>bBotLe _⟩
  | coe a=>cases b with
    | bot=>exact ⟨fun h=>False.elim (bSomeNotLeBot _ h),fun h=>False.elim (bSomeNotLeBot _ h)⟩
    | coe b=>
      exact ⟨fun h=>(bSomeLe a b).mpr (eCancelLeCF H (c:ENat) a b (eNatNeTop c) ((bSomeLe _ _).mp h)),
        fun h=>(bSomeLe _ _).mpr (eAddLePreserve (c:ENat) a b ((bSomeLe _ _).mp h))⟩

theorem bAddLeCancelRightCF (H:SubBoundCert) (a b:WithBot ENat) (c:Nat) :
    ble (badd a (bcast c)) (badd b (bcast c))↔ble a b := by
  rw [bAddComm a (bcast c),bAddComm b (bcast c)]
  exact bAddLeCancelCF H a b c

theorem bLtAddOneIffCF (H:SuccShiftCert) (n:WithBot ENat) (m:Nat) :
    blt n (badd (bcast m) (bcast 1))↔ble n (bcast m) := by
  cases n with
  | bot=>exact ⟨fun _=>bBotLe _,fun _=>bBotLtSome _⟩
  | coe n=>
    cases n using ENat.recTopCoe with
    | top=>exact ⟨fun h=>False.elim (eTopNotLt _ ((bSomeLt _ _).mp h)),fun h=>False.elim (eTopNotLeNat _ ((bSomeLe _ _).mp h))⟩
    | coe n=>exact (bSomeLt _ _).trans ((castLT _ _).trans (((natSuccShiftCF H n m).symm).trans ((castLE _ _).symm.trans (bSomeLe _ _).symm)))

theorem bAddOneLeIffCF (H:SuccShiftCert) (n:Nat) (m:WithBot ENat) :
    ble (badd (bcast n) (bcast 1)) m↔blt (bcast n) m := by
  cases m with
  | bot=>exact ⟨fun h=>False.elim (bSomeNotLeBot _ h),fun h=>False.elim (bSomeNotLtBot _ h)⟩
  | coe m=>
    cases m using ENat.recTopCoe with
    | top=>exact ⟨fun _=>bSomeLt _ _ |>.mpr (eNatLtTop n),fun _=>bSomeLe _ _ |>.mpr (eLeTop _)⟩
    | coe m=>exact (bSomeLe _ _).trans ((castLE _ _).trans ((natSuccLeCF H n m).trans ((castLT _ _).symm.trans (bSomeLt _ _).symm)))

theorem bAddOneLeNatIffCF (H:SuccShiftCert) (n:WithBot ENat) (m:Nat) :
    ble (badd n (bcast 1)) (bcast m)↔blt n (bcast m) := by
  cases n with
  | bot=>exact ⟨fun _=>bBotLtSome _,fun _=>bBotLe _⟩
  | coe n=>
    cases n using ENat.recTopCoe with
    | top=>exact ⟨fun h=>False.elim (eTopNotLeNat _ ((bSomeLe _ _).mp h)),fun h=>False.elim (eTopNotLt _ ((bSomeLt _ _).mp h))⟩
    | coe n=>exact bAddOneLeIffCF H n (bcast m)

theorem bAddOneLeZeroIffCF (H:SuccShiftCert) (n:WithBot ENat) :
    ble (badd n (bcast 1)) (bcast 0)↔n=bbot := by
  constructor
  · intro h
    have E: blt n (bcast 0):=(bAddOneLeNatIffCF H n 0).mp h
    cases n with
    | bot=>rfl
    | coe n=>
      cases n using ENat.recTopCoe with
      | top=>exact False.elim (eTopNotLt _ ((bSomeLt _ _).mp E))
      | coe n=>exact False.elim (Nat.not_lt_zero _ ((castLT _ _).mp ((bSomeLt _ _).mp E)))
  · intro h;rw [h];exact bBotLe _

theorem natSuccPosCF (H:SuccPosCert) (n:Nat) : n<n.succ := (nltIff _ _).mp (H n)

theorem eNatLtTopPACF (H:SuccPosCert) (n:Nat) : (n:ENat)<etop :=
  (finiteLt (n:ENat)).mp (fun e=>Nat.not_lt_zero _ (Eq.mp (congrArg (Nat.lt n) (show n.succ=0 from e)) (natSuccPosCF H n)))

theorem bEqTopForallCF (H:SuccPosCert) (a:WithBot ENat) : a=btop↔∀ n:Nat,ble (bcast n) a := by
  constructor
  · intro e n;rw [e];exact (bSomeLe _ _).mpr (eLeTop _)
  · intro h
    cases a with
    | bot=>exact False.elim (bSomeNotLeBot _ (h 0))
    | coe a=>
      cases a using ENat.recTopCoe with
      | top=>rfl
      | coe a=>
        have E: a.succ≤a:=(castLE _ _).mp ((bSomeLe _ _).mp (h a.succ))
        exact False.elim (Nat.not_lt_of_ge E (natSuccPosCF H a))

def tle (a b:WithTop ENat):Prop := @WithBot.LE (OrderDual ENat) _ b a
def tlt (a b:WithTop ENat):Prop := @WithBot.LT (OrderDual ENat) _ b a

theorem tLeOuter (a:WithTop ENat):tle a ttop := @WithBot.LE.bot_le (OrderDual ENat) _ a
theorem tSomeLtOuter (a:ENat):tlt (some a) ttop := @WithBot.LT.bot_lt (OrderDual ENat) _ a
theorem tOuterNotLeSome (a:ENat):¬tle ttop (some a) := by intro h;cases h
theorem tOuterNotLtSome (a:ENat):¬tlt ttop (some a) := by intro h;cases h

theorem tSomeLe (a b:ENat):tle (some a) (some b)↔a≤b := by
  constructor
  · intro h;cases h with | coe_le_coe h=>exact h
  · intro h;exact @WithBot.LE.coe_le_coe (OrderDual ENat) _ b a h

theorem tSomeLt (a b:ENat):tlt (some a) (some b)↔a<b := by
  constructor
  · intro h;cases h with | coe_lt_coe h=>exact h
  · intro h;exact @WithBot.LT.coe_lt_coe (OrderDual ENat) _ b a h

theorem tAddOneNatCF (H:SuccShiftCert) (m:Nat) (n:WithTop ENat) (h:tlt (tcast m) n) : tle (tcast m.succ) n := by
  cases n with
  | top=>exact tLeOuter _
  | coe n=>
    cases n using ENat.recTopCoe with
    | top=>exact (tSomeLe _ _).mpr (eLeTop _)
    | coe n=>exact (tSomeLe _ _).mpr ((castLE _ _).mpr ((natSuccLeCF H m n).mpr ((castLT _ _).mp ((tSomeLt _ _).mp h))))

theorem tNatNeInnerCF (H:SuccPosCert) (m:Nat):tcast m≠tinner := by
  intro h
  have G:m.succ.succ=1:=congrArg tcode h
  exact Nat.not_lt_zero _ (Eq.mp (congrArg (Nat.lt m) (Nat.succ.inj G)) (natSuccPosCF H m))

theorem tAddOneEqInnerCF (H:SuccPosCert) (n:WithTop ENat):tadd n (tcast 1)=tinner↔n=tinner := by
  cases n with
  | top=>
    exact ⟨fun e=>False.elim (Nat.noConfusion (show 0=1 from congrArg tcode e)),fun e=>False.elim (Nat.noConfusion (show 0=1 from congrArg tcode e))⟩
  | coe n=>
    cases n using ENat.recTopCoe with
    | top=>exact Iff.rfl
    | coe n=>
      exact ⟨fun e=>False.elim (tNatNeInnerCF H n.succ e),fun e=>False.elim (tNatNeInnerCF H n e)⟩

theorem tOneLeNonzeroCF (H:SuccShiftCert) (n:WithTop ENat):tle (tcast 1) n↔n≠tcast 0 := by
  cases n with
  | top=>
    exact ⟨fun _ e=>Nat.noConfusion (show 0=2 from congrArg tcode e),fun _=>tLeOuter _⟩
  | coe n=>
    cases n using ENat.recTopCoe with
    | top=>exact ⟨fun _ e=>Nat.noConfusion (Nat.succ.inj (show 1=2 from congrArg tcode e)),fun _=>(tSomeLe _ _).mpr (eLeTop _)⟩
    | coe n=>
      constructor
      · intro e ne
        have L:1≤n:=(castLE _ _).mp ((tSomeLe _ _).mp e)
        have E:n=0:=Nat.succ.inj (Nat.succ.inj (show n.succ.succ=2 from congrArg tcode ne))
        exact Nat.not_lt_zero _ (E ▸ (natSuccLeCF H 0 n).mp L)
      · intro ne
        have E:n≠0:=fun e=>ne (congrArg tcast e)
        exact (tSomeLe _ _).mpr ((castLE _ _).mpr ((natSuccLeCF H 0 n).mpr (Nat.pos_of_ne_zero E)))

theorem tNatLtOfInnerCF (H:SuccPosCert) (N:WithTop ENat) (h:tle tinner N) (n:Nat):tlt (tcast n) N := by
  cases N with
  | top=>exact tSomeLtOuter _
  | coe N=>
    cases N using ENat.recTopCoe with
    | top=>exact (tSomeLt _ _).mpr (eNatLtTopPACF H n)
    | coe N=>exact False.elim (eTopNotLeNat N ((tSomeLe _ _).mp h))

theorem eLeOfLtCF (a b:ENat) (h:a<b):a≤b := by
  cases a using ENat.recTopCoe with
  | top=>exact False.elim (eTopNotLt b h)
  | coe a=>
    cases b using ENat.recTopCoe with
    | top=>exact eLeTop _
    | coe b=>exact (castLE _ _).mpr (Nat.le_of_lt ((castLT _ _).mp h))

theorem tNatLeOfInnerCF (H:SuccPosCert) (N:WithTop ENat) (h:tle tinner N) (n:Nat):tle (tcast n) N := by
  have L:=tNatLtOfInnerCF H N h n
  cases N with
  | top=>exact tLeOuter _
  | coe N=>exact (tSomeLe _ _).mpr (eLeOfLtCF _ _ ((tSomeLt _ _).mp L))

end Peanlib.ENatLayer
#print axioms Peanlib.ENatLayer.bEqTopForallCF
#print axioms Peanlib.ENatLayer.tAddOneNatCF
#print axioms Peanlib.ENatLayer.tNatNeInnerCF
#print axioms Peanlib.ENatLayer.tAddOneEqInnerCF
#print axioms Peanlib.ENatLayer.tOneLeNonzeroCF
#print axioms Peanlib.ENatLayer.tNatLtOfInnerCF
#print axioms Peanlib.ENatLayer.tNatLeOfInnerCF
#print axioms Peanlib.ENatLayer.eliftCastCF
#print axioms Peanlib.ENatLayer.eliftToNatCF
#print axioms Peanlib.ENatLayer.eliftLtCF
#print axioms Peanlib.ENatLayer.eliftLeCF
#print axioms Peanlib.ENatLayer.ltEliftCF
#print axioms Peanlib.ENatLayer.leEliftCF
#print axioms Peanlib.ENatLayer.eliftNatCF
#print axioms Peanlib.ENatLayer.eliftAddCF
#print axioms Peanlib.ENatLayer.eToNatEqCF
#print axioms Peanlib.ENatLayer.esuccNatCF
#print axioms Peanlib.ENatLayer.esuccTopCF
#print axioms Peanlib.ENatLayer.esuccAddCF
#print axioms Peanlib.ENatLayer.bAddCancelCF
#print axioms Peanlib.ENatLayer.bAddCancelLeftCF
#print axioms Peanlib.ENatLayer.bAddLeCancelCF
#print axioms Peanlib.ENatLayer.bAddLeCancelRightCF
#print axioms Peanlib.ENatLayer.bLtAddOneIffCF
#print axioms Peanlib.ENatLayer.bAddOneLeIffCF
#print axioms Peanlib.ENatLayer.bAddOneLeNatIffCF
#print axioms Peanlib.ENatLayer.bAddOneLeZeroIffCF
