namespace Peanlib.Fin2Native
universe u
def casesCF {n:Nat} {C:Fin2 (n+1)→Sort u} (H1:C (@Fin2.fz n)) (H2:∀ a:Fin2 n,C (Fin2.fs a)) (x:Fin2 (n+1)) : C x :=
  Fin2.casesOn (motive:=fun k z=>n+1=k→HEq x z→C x) x
    (fun {_k} h=>Eq.ndrec (motive:=fun k=>HEq x (@Fin2.fz k)→C x)
      (fun e=>Eq.ndrec (motive:=C) H1 (eq_of_heq e).symm) (Nat.succ.inj h))
    (fun {_k} a h=>(Eq.ndrec (motive:=fun k=>∀ (a:Fin2 k),HEq x (Fin2.fs a)→C x)
      (fun a e=>Eq.ndrec (motive:=C) (H2 a) (eq_of_heq e).symm) (Nat.succ.inj h)) a)
    rfl (HEq.refl x)
def consCF {A:Type u} {n:Nat} (a:A) (v:Vector3 A n) : Vector3 A (n+1) := fun i=>casesCF (n:=n) (C:=fun _=>A) a v i
end Peanlib.Fin2Native
