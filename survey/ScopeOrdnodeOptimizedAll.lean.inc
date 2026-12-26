namespace Peanlib.OrdnodePA
open Ordnode
universe u

theorem allNode3LCF {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : (Ordnode.node3L l x m y r).All p↔l.All p∧p x∧m.All p∧p y∧r.All p :=
  ⟨fun h=>⟨h.1.1,h.1.2.1,h.1.2.2,h.2.1,h.2.2⟩,fun h=>⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩⟩

theorem allNode4LCF {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : (Ordnode.node4L l x m y r).All p↔l.All p∧p x∧m.All p∧p y∧r.All p := by
  cases m with
  | nil=>exact allNode3LCF p l x Ordnode.nil y r
  | node s ml z mr=>exact ⟨fun h=>⟨h.1.1,h.1.2.1,⟨h.1.2.2,h.2.1,h.2.2.1⟩,h.2.2.2⟩,
      fun h=>⟨⟨h.1,h.2.1,h.2.2.1.1⟩,h.2.2.1.2.1,h.2.2.1.2.2,h.2.2.2⟩⟩

theorem allNode4RCF {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : (Ordnode.node4R l x m y r).All p↔l.All p∧p x∧m.All p∧p y∧r.All p := by
  cases m with
  | nil=>exact Iff.rfl
  | node s ml z mr=>exact allNode4LCF p l x (Ordnode.node s ml z mr) y r

theorem allRotLCF {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (r:Ordnode α) : (Ordnode.rotateL l x r).All p↔l.All p∧p x∧r.All p := by
  cases r with
  | nil=>exact Iff.rfl
  | node s m y r=>
    change (if m.size<Ordnode.ratio*r.size then Ordnode.node3L l x m y r else Ordnode.node4L l x m y r).All p↔l.All p∧p x∧(Ordnode.node s m y r).All p
    split_ifs
    · exact allNode3LCF p l x m y r
    · exact allNode4LCF p l x m y r

theorem allRotRCF {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (r:Ordnode α) : (Ordnode.rotateR l x r).All p↔l.All p∧p x∧r.All p := by
  cases l with
  | nil=>exact Iff.rfl
  | node s l y m=>
    change (if m.size<Ordnode.ratio*l.size then Ordnode.node3R l y m x r else Ordnode.node4R l y m x r).All p↔(Ordnode.node s l y m).All p∧p x∧r.All p
    split_ifs
    · exact ⟨fun h=>⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩,fun h=>⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩⟩
    · exact (allNode4RCF p l y m x r).trans ⟨fun h=>⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩,fun h=>⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩⟩

theorem allBalancePrimeCF {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (r:Ordnode α) : (Ordnode.balance' l x r).All p↔l.All p∧p x∧r.All p := by
  unfold Ordnode.balance';split_ifs
  · exact Iff.rfl
  · exact allRotLCF p l x r
  · exact allRotRCF p l x r
  · exact Iff.rfl

theorem allBalanceLeftPA (c:OptCert) {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (r:Ordnode α) (hl:l.Balanced) (hr:r.Balanced) (sl:l.Sized) (sr:r.Sized)
  (H:(∃ l',Ordnode.Raised l' l.size∧Ordnode.BalancedSz l' r.size)∨∃ r',Ordnode.Raised r.size r'∧Ordnode.BalancedSz l.size r') : (Ordnode.balanceL l x r).All p↔l.All p∧p x∧r.All p :=
  (balanceLeftPrimePA c l x r hl hr sl sr H).symm ▸ allBalancePrimeCF p l x r

theorem allBalanceRightPA (c:OptCert) {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (r:Ordnode α) (hl:l.Balanced) (hr:r.Balanced) (sl:l.Sized) (sr:r.Sized)
  (H:(∃ l',Ordnode.Raised l.size l'∧Ordnode.BalancedSz l' r.size)∨∃ r',Ordnode.Raised r' r.size∧Ordnode.BalancedSz l.size r') : (Ordnode.balanceR l x r).All p↔l.All p∧p x∧r.All p :=
  (balanceRightPrimePA c l x r hl hr sl sr H).symm ▸ allBalancePrimeCF p l x r
end Peanlib.OrdnodePA
