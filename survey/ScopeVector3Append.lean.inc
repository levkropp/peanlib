namespace Peanlib.ScopeListSum
universe u v
noncomputable def vec3NativeAppendCF {A:Type u} {m n:Nat} (v:Vector3 A m) (w:Vector3 A n) : Vector3 A (n+m) :=
  vec3FoldCF (C:=fun m=>Vector3 A (n+m)) w (fun _ a _ t=>Peanlib.Fin2Native.consCF a t) v
theorem vec3ListNativeConsPA {A:Type u} (c:F2Cert) {n:Nat} (a:A) (v:Vector3 A n) :
    vec3ListCF (Peanlib.Fin2Native.consCF a v)=a::vec3ListCF v := by
  have shift:VecShift:=fun n i h=>(nLtIff _ _).mpr (f2Shift c ((nLtIff _ _).mp h))
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (f2Unshift c ((nLtIff _ _).mp h))
  have zero:VecZero:=fun n=>(nLtIff _ _).mpr (f2Zero c n)
  change List.ofFn (fun i:Fin (n+1)=>Peanlib.Fin2Native.consCF a v (f2OfCF i)) = a::List.ofFn (fun i:Fin n=>v (f2OfCF i))
  rw [ofFnSuccCF]
  apply congrArg (List.cons a)
  apply ofFnPointwisePA shift unshift zero
  intro i
  exact congrArg (Peanlib.Fin2Native.consCF a v) (f2OfSucc c i)
theorem f2LeftNatCF {n:Nat} (i:Fin2 n) (k:Nat) : (Fin2.left k i).toNat=i.toNat := by
  induction i with
  | fz=>rfl
  | fs i ih=>exact congrArg Nat.succ ih
theorem f2AddNatCF {n:Nat} (i:Fin2 n) (k:Nat) : (Fin2.add i k).toNat=i.toNat+k := by
  induction k with
  | zero=>rfl
  | succ k ih=>exact congrArg Nat.succ ih
theorem vec3AppendListPA {A:Type u} (c:F2Cert) {m n:Nat} (v:Vector3 A m) (w:Vector3 A n) :
    vec3ListCF (vec3NativeAppendCF v w)=vec3ListCF v++vec3ListCF w := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    calc
      _=vec3HeadCF v::vec3ListCF (vec3NativeAppendCF (vec3TailCF v) w):=
        vec3ListNativeConsPA c (vec3HeadCF v) (vec3NativeAppendCF (vec3TailCF v) w)
      _=vec3HeadCF v::(vec3ListCF (vec3TailCF v)++vec3ListCF w):=
        congrArg (List.cons (vec3HeadCF v)) (ih (vec3TailCF v))
      _=(vec3HeadCF v::vec3ListCF (vec3TailCF v))++vec3ListCF w:=rfl
      _=_:=congrArg (fun l=>l++vec3ListCF w) (vec3ListHeadTailPA c v).symm
theorem vec3AppendLeftPA {A:Type u} (c:F2Cert) {m:Nat} (i:Fin2 m) (v:Vector3 A m) {n:Nat} (w:Vector3 A n) :
    vec3NativeAppendCF v w (Fin2.left n i)=v i := by
  have read:=vec3ListReadPA c (vec3NativeAppendCF v w) (Fin2.left n i)
  rw [vec3AppendListPA c, f2LeftNatCF] at read
  have hi:i.toNat<(vec3ListCF v).length := (ofFnLenCF _ _).symm ▸ f2BoundPA c i
  exact Option.some.inj (read.symm.trans ((rotGetAppendLeft (vec3ListCF v) (vec3ListCF w) _ hi).trans (vec3ListReadPA c v i)))
theorem vec3AppendAddPA {A:Type u} (c:F2Cert) {m:Nat} (v:Vector3 A m) {n:Nat} (w:Vector3 A n) (i:Fin2 n) :
    vec3NativeAppendCF v w (Fin2.add i m)=w i := by
  have read:=vec3ListReadPA c (vec3NativeAppendCF v w) (Fin2.add i m)
  rw [vec3AppendListPA c, f2AddNatCF, Nat.add_comm i.toNat m] at read
  have hlen:(vec3ListCF v).length=m:=ofFnLenCF _ _
  have read':(vec3ListCF v++vec3ListCF w).rotGetOpt ((vec3ListCF v).length+i.toNat)=some (vec3NativeAppendCF v w (Fin2.add i m)) :=
    Eq.mpr (congrArg (fun k=> (vec3ListCF v++vec3ListCF w).rotGetOpt (k+i.toNat)=some (vec3NativeAppendCF v w (Fin2.add i m))) hlen) read
  exact Option.some.inj (read'.symm.trans ((rotGetAppendAt (vec3ListCF v) (vec3ListCF w) i.toNat).trans (vec3ListReadPA c w i)))
end Peanlib.ScopeListSum
