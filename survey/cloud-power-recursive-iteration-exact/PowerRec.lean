import PowOrderPort
import Mathlib.Algebra.Group.Basic
namespace Peanlib.CloudPowerRec
open Peanlib.CloudNatCastMapPrime
universe u
variable {M:Type u}
private theorem succNZ (k:Nat) : k.succ≠0 := fun h=>Nat.noConfusion h
private theorem twoMulSuccNZ (k:Nat) : 2*(k+1)≠0 := by
  rw [Nat.mul_succ]
  exact fun h=>Nat.noConfusion h
private theorem subAdd : ∀ m n:Nat,m≤n→(n-m)+m=n
  | 0,n,_=>by rw [Nat.sub_zero,Nat.add_zero]
  | m+1,0,h=>False.elim (Nat.not_succ_le_zero _ h)
  | m+1,n+1,h=>by rw [Nat.succ_sub_succ_eq_sub,Nat.add_succ,subAdd m n (Nat.le_of_succ_le_succ h)]
section Semigroup
variable [One M] [Semigroup M]
theorem recAdd (m n:Nat) (hn:n≠0) (a:M) (ha:1*a=a) : npowRec (m+n) a = npowRec m a * npowRec n a := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    refine propagate (fun k=>npowRec (m+(k+1)) a=npowRec m a*npowRec (k+1) a) ?_ ?_ n
    · change npowRec m a*a=npowRec m a*(1*a); rw [ha]
    · intro k h
      change npowRec (m+((k+1)+1)) a=npowRec m a*npowRec ((k+1)+1) a
      rw [←Nat.add_assoc,npowRec,npowRec,h,mul_assoc]
theorem recSucc (n:Nat) (hn:n≠0) (a:M) (ha:1*a=a) : npowRec (n+1) a=a*npowRec n a := by
  rw [Nat.add_comm,recAdd 1 n hn a ha,npowRec,npowRec,ha]
private theorem recPos (k:Nat) (h:k≠0) (m:M) : npowRec' (k+1) m=npowRec' k m*m := by
  cases k with
  | zero=>exact False.elim (h rfl)
  | succ k=>rfl
private theorem coreRecTwo (k:Nat) (m:M) : npowRec' (2*k) m=npowRec' k (m*m) := by
  cases k with
  | zero=>rfl
  | succ k=>
    refine propagate (fun j=>npowRec' (2*(j+1)) m=npowRec' (j+1) (m*m)) ?_ ?_ k
    · rfl
    · intro j h
      change npowRec' (2*((j+1)+1)) m=npowRec' ((j+1)+1) (m*m)
      rw [Nat.mul_succ]
      change npowRec' ((2*(j+1)+1)+1) m=npowRec' ((j+1)+1) (m*m)
      rw [recPos _ (succNZ _),recPos _ (twoMulSuccNZ _),recPos _ (succNZ _),h,mul_assoc]
private theorem coreRecComm {k:Nat} (hk:k≠0) (m:M) : m*npowRec' k m=npowRec' k m*m := by
  cases k with
  | zero=>exact False.elim (hk rfl)
  | succ k=>
    refine propagate (fun j=>m*npowRec' (j+1) m=npowRec' (j+1) m*m) ?_ ?_ k
    · rfl
    · intro j h
      change m*npowRec' ((j+1)+1) m=npowRec' ((j+1)+1) m*m
      rw [recPos _ (succNZ _),←mul_assoc,h]
private theorem coreRecEq (k:Nat) (m:M) : npowRec (k+1) m=1*npowRec' (k+1) m := by
  refine propagate (fun j=>npowRec (j+1) m=1*npowRec' (j+1) m) ?_ ?_ k
  · rfl
  · intro j h
    change npowRec ((j+1)+1) m=1*npowRec' ((j+1)+1) m
    rw [npowRec,recPos _ (succNZ _),←mul_assoc,h]
end Semigroup
section AddSemigroup
variable [Zero M] [AddSemigroup M]
theorem smulRecAdd (m n:Nat) (hn:n≠0) (a:M) (ha:0+a=a) : nsmulRec (m+n) a = nsmulRec m a + nsmulRec n a := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    refine propagate (fun k=>nsmulRec (m+(k+1)) a=nsmulRec m a+nsmulRec (k+1) a) ?_ ?_ n
    · change nsmulRec m a+a=nsmulRec m a+(0+a); rw [ha]
    · intro k h
      change nsmulRec (m+((k+1)+1)) a=nsmulRec m a+nsmulRec ((k+1)+1) a
      rw [←Nat.add_assoc,nsmulRec,nsmulRec,h,add_assoc]
theorem smulRecSucc (n:Nat) (hn:n≠0) (a:M) (ha:0+a=a) : nsmulRec (n+1) a=a+nsmulRec n a := by
  rw [Nat.add_comm,smulRecAdd 1 n hn a ha,nsmulRec,nsmulRec,ha]
private theorem smulPos (k:Nat) (h:k≠0) (m:M) : nsmulRec' (k+1) m=nsmulRec' k m+m := by
  cases k with | zero=>exact False.elim (h rfl) | succ k=>rfl
private theorem coreSmulTwo (k:Nat) (m:M) : nsmulRec' (2*k) m=nsmulRec' k (m+m) := by
  cases k with
  | zero=>rfl
  | succ k=>
    refine propagate (fun j=>nsmulRec' (2*(j+1)) m=nsmulRec' (j+1) (m+m)) ?_ ?_ k
    · rfl
    · intro j h
      change nsmulRec' (2*((j+1)+1)) m=nsmulRec' ((j+1)+1) (m+m)
      rw [Nat.mul_succ]
      change nsmulRec' ((2*(j+1)+1)+1) m=nsmulRec' ((j+1)+1) (m+m)
      rw [smulPos _ (succNZ _),smulPos _ (twoMulSuccNZ _),smulPos _ (succNZ _),h,add_assoc]
private theorem coreSmulComm {k:Nat} (hk:k≠0) (m:M) : m+nsmulRec' k m=nsmulRec' k m+m := by
  cases k with
  | zero=>exact False.elim (hk rfl)
  | succ k=>
    refine propagate (fun j=>m+nsmulRec' (j+1) m=nsmulRec' (j+1) m+m) ?_ ?_ k
    · rfl
    · intro j h
      change m+nsmulRec' ((j+1)+1) m=nsmulRec' ((j+1)+1) m+m
      rw [smulPos _ (succNZ _),←add_assoc,h]
private theorem coreSmulEq (k:Nat) (m:M) : nsmulRec (k+1) m=0+nsmulRec' (k+1) m := by
  refine propagate (fun j=>nsmulRec (j+1) m=0+nsmulRec' (j+1) m) ?_ ?_ k
  · rfl
  · intro j h
    change nsmulRec ((j+1)+1) m=0+nsmulRec' ((j+1)+1) m
    rw [nsmulRec,smulPos _ (succNZ _),←add_assoc,h]
end AddSemigroup
section Monoid
variable [Monoid M] {m n:Nat}
private theorem powAdd (a:M) (m n:Nat) : a^(m+n)=a^m*a^n := by
  refine propagate (fun k=>a^(m+k)=a^m*a^k) ?_ ?_ n
  · rw [Nat.add_zero,pow_zero,mul_one]
  · intro k h
    change a^(m+(k+1))=a^m*a^(k+1)
    rw [←Nat.add_assoc,pow_succ,pow_succ,h,mul_assoc]
theorem powSplit (a:M) (h:m≤n) : a^m*a^(n-m)=a^n := by
  rw [←powAdd,Nat.add_comm m,subAdd _ _ h]
theorem powSplitRev (a:M) (h:m≤n) : a^(n-m)*a^m=a^n := by
  rw [←powAdd,subAdd _ _ h]
theorem powPred (hn:n≠0) (a:M) : a^(n-1)*a=a^n := by
  calc
    a^(n-1)*a = a^(n-1)*a^1 := congrArg (fun z:M=>a^(n-1)*z) (pow_one a).symm
    _ = a^((n-1)+1) := (powAdd a (n-1) 1).symm
    _ = a^n := congrArg (fun k:Nat=>a^k) (subAdd _ _ (Nat.pos_of_ne_zero hn))
theorem leftIter (a b:M) : (a*·)^[n] b=a^n*b := by
  apply propagate (fun k=>∀ b:M,(a*·)^[k] b=a^k*b) _ _ n b
  · intro b
    rw [Function.iterate_zero,id,pow_zero,one_mul]
  · intro k h b
    rw [Function.iterate_succ_apply,h,pow_succ,mul_assoc]
theorem rightIter (a b:M) : (·*a)^[n] b=b*a^n := by
  apply propagate (fun k=>∀ b:M,(·*a)^[k] b=b*a^k) _ _ n b
  · intro b
    rw [Function.iterate_zero,id,pow_zero,mul_one]
  · intro k h b
    rw [Function.iterate_succ_apply,h,mul_assoc]
    have q : a*a^k=a^(k+1) := by calc
      a*a^k = a^1*a^k := congrArg (fun z:M=>z*a^k) (pow_one a).symm
      _ = a^(1+k) := (powAdd a 1 k).symm
      _ = a^(k+1) := congrArg (fun j:Nat=>a^j) (Nat.add_comm 1 k)
    rw [q]
theorem leftOne (a:M) : (a*·)^[n] 1=a^n := by rw [leftIter,mul_one]
theorem rightOne (a:M) : (·*a)^[n] 1=a^n := by rw [rightIter,one_mul]
end Monoid
section AddMonoid
variable [AddMonoid M] {n:Nat}
private theorem smulAdd (a:M) (m n:Nat) : (m+n)•a=m•a+n•a := by
  refine propagate (fun k=>(m+k)•a=m•a+k•a) ?_ ?_ n
  · rw [Nat.add_zero,zero_nsmul,add_zero]
  · intro k h
    change (m+(k+1))•a=m•a+(k+1)•a
    rw [←Nat.add_assoc,succ_nsmul,succ_nsmul,h,add_assoc]
theorem addLeftIter (a b:M) : (a+·)^[n] b=n•a+b := by
  apply propagate (fun k=>∀ b:M,(a+·)^[k] b=k•a+b) _ _ n b
  · intro b
    rw [Function.iterate_zero,id,zero_nsmul,zero_add]
  · intro k h b
    rw [Function.iterate_succ_apply,h,succ_nsmul,add_assoc]
theorem addRightIter (a b:M) : (·+a)^[n] b=b+n•a := by
  apply propagate (fun k=>∀ b:M,(·+a)^[k] b=b+k•a) _ _ n b
  · intro b
    rw [Function.iterate_zero,id,zero_nsmul,add_zero]
  · intro k h b
    rw [Function.iterate_succ_apply,h,add_assoc]
    have q : a+k•a=(k+1)•a := by calc
      a+k•a = 1•a+k•a := congrArg (fun z:M=>z+k•a) (one_nsmul a).symm
      _ = (1+k)•a := (smulAdd a 1 k).symm
      _ = (k+1)•a := congrArg (fun j:Nat=>j•a) (Nat.add_comm 1 k)
    rw [q]
theorem addLeftZero (a:M) : (a+·)^[n] 0=n•a := by rw [addLeftIter,add_zero]
theorem addRightZero (a:M) : (·+a)^[n] 0=n•a := by rw [addRightIter,zero_add]
end AddMonoid
section SemigroupOrder
variable [Semigroup M] [One M]
theorem recTwo (k:Nat) (m:M) : npowRec' (2*k) m=npowRec' k (m*m) := coreRecTwo k m
theorem recComm {k:Nat} (hk:k≠0) (m:M) : m*npowRec' k m=npowRec' k m*m := coreRecComm hk m
theorem recEq (k:Nat) (m:M) : npowRec (k+1) m=1*npowRec' (k+1) m := coreRecEq k m
end SemigroupOrder
section AddSemigroupOrder
variable [AddSemigroup M] [Zero M]
theorem smulTwo (k:Nat) (m:M) : nsmulRec' (2*k) m=nsmulRec' k (m+m) := coreSmulTwo k m
theorem smulComm {k:Nat} (hk:k≠0) (m:M) : m+nsmulRec' k m=nsmulRec' k m+m := coreSmulComm hk m
theorem smulEq (k:Nat) (m:M) : nsmulRec (k+1) m=0+nsmulRec' (k+1) m := coreSmulEq k m
end AddSemigroupOrder
end Peanlib.CloudPowerRec
