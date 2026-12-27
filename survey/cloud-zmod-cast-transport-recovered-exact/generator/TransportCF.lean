import Mathlib.Data.ZMod.Basic
namespace Peanlib.CloudZModTransport
def zmul (n : Nat) : ZMod n → ZMod n → ZMod n := Nat.casesOn n Int.mul (fun n a b => ⟨(a.val*b.val)%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zadd (n : Nat) : ZMod n → ZMod n → ZMod n := Nat.casesOn n Int.add (fun n a b => ⟨(a.val+b.val)%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
abbrev RingIso (m n:Nat) := @RingEquiv (ZMod m) (ZMod n) ⟨zmul m⟩ ⟨zmul n⟩ ⟨zadd m⟩ ⟨zadd n⟩
def congrCF {m n:Nat} (h:m=n) : RingIso m n := by
  rcases m with - | m <;> rcases n with - | n
  · exact { toFun := id, invFun := id, left_inv := fun _=>rfl, right_inv := fun _=>rfl,
            map_mul' := fun _ _=>rfl, map_add' := fun _ _=>rfl }
  · exact False.elim (Nat.noConfusion h.symm)
  · exact False.elim (Nat.noConfusion h)
  · exact { toFun := Fin.cast h, invFun := Fin.cast h.symm,
            left_inv := fun _=>Fin.eq_of_val_eq rfl, right_inv := fun _=>Fin.eq_of_val_eq rfl,
            map_mul' := fun a b => Fin.eq_of_val_eq (by
               change (a.val*b.val)%m.succ=(a.val*b.val)%n.succ
               exact congrArg (fun j=>(a.val*b.val)%j) h),
            map_add' := fun a b => Fin.eq_of_val_eq (by
               change (a.val+b.val)%m.succ=(a.val+b.val)%n.succ
               exact congrArg (fun j=>(a.val+b.val)%j) h) }

def ipos : Int→Nat
  | .ofNat n=>n
  | .negSucc _=>0
def ineg : Int→Nat
  | .ofNat _=>0
  | .negSucc n=>n.succ
def pos (n:Nat) : ZMod n→Nat := Nat.casesOn n ipos (fun _ x=>x.val)
def neg (n:Nat) : ZMod n→Nat := Nat.casesOn n ineg (fun _ _=>0)
theorem canonical (n:Nat) (x:ZMod n) : pos n x*neg n x=0 := by
  cases n with
  | zero =>
    cases x with
    | ofNat a => exact Nat.mul_zero _
    | negSucc a => exact Nat.zero_mul _
  | succ n => exact Nat.mul_zero _
theorem magnitude (n:Nat) (x:ZMod n) : pos n x+neg n x=ZMod.val x := by
  cases n with
  | zero =>
    cases x with
    | ofNat a => exact Nat.add_zero _
    | negSucc a => exact Nat.zero_add _
  | succ n => exact Nat.add_zero _
theorem coordsInject (n:Nat) {x y:ZMod n} (hp:pos n x=pos n y) (hq:neg n x=neg n y) : x=y := by
  cases n with
  | zero =>
    cases x with
    | ofNat a =>
      cases y with
      | ofNat b => exact congrArg Int.ofNat hp
      | negSucc b => exact False.elim (Nat.noConfusion hq)
    | negSucc a =>
      cases y with
      | ofNat b => exact False.elim (Nat.noConfusion hq)
      | negSucc b => exact congrArg Int.negSucc (congrArg Nat.pred hq)
  | succ n => exact Fin.eq_of_val_eq hp
abbrev transport {m n:Nat} (h:m=n) (x:ZMod m) : ZMod n := (congrCF h).toEquiv.toFun x
theorem transportBalanced {m n:Nat} (h:m=n) (x:ZMod m) :
    pos m x+neg n (transport h x)=neg m x+pos n (transport h x) := by
  subst n
  cases m with
  | zero => exact Nat.add_comm _ _
  | succ n => exact Nat.add_comm _ _

end Peanlib.CloudZModTransport
#print axioms Peanlib.CloudZModTransport.congrCF
#print axioms Peanlib.CloudZModTransport.coordsInject
