namespace Peanlib.ListEncodeGraph
open Peanlib.PairView Peanlib.Compare
universe u v
def sigmaDecodeCF {α:Type u} {β:α→Type v} [Encodable α] [∀ a,Encodable (β a)] (n:Nat) : Option (Sigma β) :=
  (Encodable.decode (cleanUnpair n).1).bind fun a=> (Encodable.decode (cleanUnpair n).2).map (Sigma.mk a)
def sigmaEncodeCF {α:Type u} {β:α→Type v} [Encodable α] [∀ a,Encodable (β a)] (p:Sigma β) : Nat := cleanPair (Encodable.encode p.1) (Encodable.encode p.2)
theorem sigmaDecodeAtPairPA (c:LECert) {α:Type u} {β:α→Type v} [Encodable α] [∀ a,Encodable (β a)] (a b:Nat) :
    sigmaDecodeCF (β:=β) (cleanPair a b)=(Encodable.decode a).bind fun x=>(Encodable.decode b).map (Sigma.mk x) := by
  unfold sigmaDecodeCF
  rw [leUnpairPairPA c a b]
theorem sigmaDecodePA (c:LECert) {α:Type u} {β:α→Type v} [Encodable α] [∀ a,Encodable (β a)] (n:Nat) :
    sigmaDecodeCF (β:=β) n=(Encodable.decode (cleanUnpair n).1).bind fun a=>(Encodable.decode (cleanUnpair n).2).map (Sigma.mk a) :=
  (congrArg (sigmaDecodeCF (β:=β)) (lePairUnpairPA c n)).symm.trans (sigmaDecodeAtPairPA c (cleanUnpair n).1 (cleanUnpair n).2)
theorem sigmaInversePA (c:LECert) {α:Type u} {β:α→Type v} [Encodable α] [∀ a,Encodable (β a)] (p:Sigma β) : sigmaDecodeCF (β:=β) (sigmaEncodeCF p)=some p := by
  cases p with
  | mk a b=>
    unfold sigmaEncodeCF
    rw [sigmaDecodeAtPairPA c,Encodable.encodek]
    change (Encodable.decode (Encodable.encode b)).map (Sigma.mk a)=some (Sigma.mk a b)
    rw [Encodable.encodek]
    rfl
@[instance_reducible] def sigmaEncodableCF (c:LECert) (α:Type u) (β:α→Type v) [Encodable α] [∀ a,Encodable (β a)] : Encodable (Sigma β) := ⟨sigmaEncodeCF,sigmaDecodeCF,sigmaInversePA c⟩
def productDecodeCF {α:Type u} {β:Type v} [Encodable α] [Encodable β] (n:Nat) : Option (α×β) :=
    (sigmaDecodeCF (β:=fun _:α=>β) n).map fun p=>(p.1,p.2)
def productEncodeCF {α:Type u} {β:Type v} [Encodable α] [Encodable β] (p:α×β) : Nat := cleanPair (Encodable.encode p.1) (Encodable.encode p.2)
theorem prodDecodeAtPairPA (c:LECert) {α:Type u} {β:Type v} [Encodable α] [Encodable β] (a b:Nat) :
    productDecodeCF (α:=α) (β:=β) (cleanPair a b)=(Encodable.decode a).bind fun x=>(Encodable.decode b).map (Prod.mk x) := by
  unfold productDecodeCF
  rw [sigmaDecodeAtPairPA c]
  cases Encodable.decode (α:=α) a with
  | none=>rfl
  | some a=>cases Encodable.decode (α:=β) b <;> rfl
theorem prodDecodePA (c:LECert) {α:Type u} {β:Type v} [Encodable α] [Encodable β] (n:Nat) :
    productDecodeCF (α:=α) (β:=β) n=(Encodable.decode (cleanUnpair n).1).bind fun a=>(Encodable.decode (cleanUnpair n).2).map (Prod.mk a) :=
  (congrArg (productDecodeCF (α:=α) (β:=β)) (lePairUnpairPA c n)).symm.trans (prodDecodeAtPairPA c (cleanUnpair n).1 (cleanUnpair n).2)
theorem productInversePA (c:LECert) {α:Type u} {β:Type v} [Encodable α] [Encodable β] (p:α×β) : productDecodeCF (α:=α) (β:=β) (productEncodeCF p)=some p := by
  cases p with
  | mk a b=>unfold productEncodeCF;rw [prodDecodeAtPairPA c,Encodable.encodek];change (Encodable.decode (Encodable.encode b)).map (Prod.mk a)=some (a,b);rw [Encodable.encodek];rfl
@[instance_reducible] def productEncodableCF (c:LECert) (α:Type u) (β:Type v) [Encodable α] [Encodable β] : Encodable (α×β) := ⟨productEncodeCF,productDecodeCF,productInversePA c⟩
theorem sigmaDecodeOfNatPA (c:LECert) {α:Type u} {β:α→Type v} [Denumerable α] [∀ a,Denumerable (β a)] (n:Nat) :
    sigmaDecodeCF (β:=β) n=some (Sigma.mk (leElemOfNatCF (α:=α) (cleanUnpair n).1) (leElemOfNatCF (cleanUnpair n).2)) := by
  rw [sigmaDecodePA c]
  have e1:Encodable.decode (cleanUnpair n).1=some (leElemOfNatCF (α:=α) (cleanUnpair n).1):=(leSomeGetCF _ _).symm
  rw [e1]
  change (Encodable.decode (cleanUnpair n).2).map (Sigma.mk (leElemOfNatCF (α:=α) (cleanUnpair n).1))=some ⟨_,_⟩
  have e2:Encodable.decode (cleanUnpair n).2=some (leElemOfNatCF (α:=β (leElemOfNatCF (cleanUnpair n).1)) (cleanUnpair n).2):=(leSomeGetCF _ _).symm
  rw [e2]
  rfl
theorem prodDecodeOfNatPA (c:LECert) {α:Type u} {β:Type v} [Denumerable α] [Denumerable β] (n:Nat) :
    productDecodeCF (α:=α) (β:=β) n=some (leElemOfNatCF (α:=α) (cleanUnpair n).1,leElemOfNatCF (α:=β) (cleanUnpair n).2) := by
  rw [prodDecodePA c]
  have e1:Encodable.decode (cleanUnpair n).1=some (leElemOfNatCF (α:=α) (cleanUnpair n).1):=(leSomeGetCF _ _).symm
  have e2:Encodable.decode (cleanUnpair n).2=some (leElemOfNatCF (α:=β) (cleanUnpair n).2):=(leSomeGetCF _ _).symm
  rw [e1,e2]
  rfl
def sigmaOfNatCF (c:LECert) {α:Type u} {β:α→Type v} [Denumerable α] [∀ a,Denumerable (β a)] (n:Nat) : Sigma β :=
    (sigmaDecodeCF (β:=β) n).get ((sigmaDecodeOfNatPA c (β:=β) n).symm ▸ rfl)
def productOfNatCF (c:LECert) {α:Type u} {β:Type v} [Denumerable α] [Denumerable β] (n:Nat) : α×β :=
    (productDecodeCF (α:=α) (β:=β) n).get ((prodDecodeOfNatPA c (α:=α) (β:=β) n).symm ▸ rfl)
theorem sigmaOfNatPA (c:LECert) {α:Type u} {β:α→Type v} [Denumerable α] [∀ a,Denumerable (β a)] (n:Nat) :
    sigmaOfNatCF c (β:=β) n=Sigma.mk (leElemOfNatCF (α:=α) (cleanUnpair n).1) (leElemOfNatCF (cleanUnpair n).2) :=
  Option.some.inj ((leSomeGetCF _ _).trans (sigmaDecodeOfNatPA c n))
theorem productOfNatPA (c:LECert) {α:Type u} {β:Type v} [Denumerable α] [Denumerable β] (n:Nat) :
    productOfNatCF c (α:=α) (β:=β) n=(leElemOfNatCF (cleanUnpair n).1,leElemOfNatCF (cleanUnpair n).2) :=
  Option.some.inj ((leSomeGetCF _ _).trans (prodDecodeOfNatPA c n))
end Peanlib.ListEncodeGraph
