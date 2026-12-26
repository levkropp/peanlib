namespace Peanlib.ScopeListSum
universe u v
def vec3ConsChecked {A:Type u} (c:F2Cert) {n:Nat} (a:A) (v:Vector3 A n) :
    {w:Vector3 A (n+1)//vec3ListCF w=a::vec3ListCF v} :=
  ⟨Peanlib.Fin2Native.consCF a v,vec3ListNativeConsPA c a v⟩
noncomputable def vec3AppendChecked {A:Type u} (c:F2Cert) {m n:Nat} (v:Vector3 A m) (w:Vector3 A n) :
    {t:Vector3 A (n+m)//vec3ListCF t=vec3ListCF v++vec3ListCF w} :=
  ⟨vec3NativeAppendCF v w,vec3AppendListPA c v w⟩
theorem vec3AppendNilPA {A:Type u} (c:F2Cert) {n:Nat} (w:Vector3 A n) :
    (vec3AppendChecked c (Vector3.nil:Vector3 A 0) w).val=w :=
  Eq.refl (vec3AppendChecked c (Vector3.nil:Vector3 A 0) w).val
theorem vec3AppendConsPA {A:Type u} (c:F2Cert) {m n:Nat} (a:A) (v:Vector3 A m) (w:Vector3 A n) :
    (vec3AppendChecked c (Peanlib.Fin2Native.consCF a v) w).val=Peanlib.Fin2Native.consCF a (vec3AppendChecked c v w).val :=
  Eq.refl (vec3AppendChecked c (Peanlib.Fin2Native.consCF a v) w).val
theorem vec3ConsElimComputePA {A:Type u} (c:F2Cert) {n:Nat}
    {C:Vector3 A (n+1)→Sort v} {H:∀ (a:A) (t:Vector3 A n),C (Peanlib.Fin2Native.consCF a t)}
    {a:A} {t:Vector3 A n} :
    H (vec3HeadCF (vec3ConsChecked c a t).val) (vec3TailCF (vec3ConsChecked c a t).val)=H a t :=
  Eq.refl (H (vec3HeadCF (vec3ConsChecked c a t).val) (vec3TailCF (vec3ConsChecked c a t).val))
noncomputable def vec3AllPChecked {A:Type u} (c:F2Cert) {n:Nat} (p:A→Prop) (v:Vector3 A n) :
    {P:Prop//P↔∀ a∈vec3ListCF v,p a} := ⟨vec3AllPCF p v,vec3AllPListPA c p v⟩
theorem vec3AllPNilPA {A:Type u} (c:F2Cert) (p:A→Prop) :
    (vec3AllPChecked c p (Vector3.nil:Vector3 A 0)).val=True :=
  Eq.refl (vec3AllPChecked c p (Vector3.nil:Vector3 A 0)).val
theorem vec3AllPSinglePA {A:Type u} (c:F2Cert) (p:A→Prop) (a:A) :
    (vec3AllPChecked c p (Peanlib.Fin2Native.consCF a (Vector3.nil:Vector3 A 0))).val=p a :=
  Eq.refl (vec3AllPChecked c p (Peanlib.Fin2Native.consCF a (Vector3.nil:Vector3 A 0))).val
end Peanlib.ScopeListSum
