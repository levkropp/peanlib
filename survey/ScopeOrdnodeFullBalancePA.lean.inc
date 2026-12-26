namespace Peanlib.OrdnodePA
open Ordnode Peanlib.Compare
universe u
abbrev OptCert := type_of% Replay.exportedNegative

theorem optBase (c:OptCert) : Cert := fun h=>c (fun b _=>b h)

theorem smallLeftZero (c:OptCert) (a b:Nat) (h:a+b+1≤1) : a=0 :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun law _=>no (law a b ((nleIff _ _).mpr h)))))
theorem smallRightZero (c:OptCert) (a b:Nat) (h:a+b+1≤1) : b=0 :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun law _=>no (law a b ((nleIff _ _).mpr h))))))
theorem bothPositive (c:OptCert) (a b:Nat) (ha:0<a) (hb:0<b) : 1<a+b :=
  (nltIff _ _).mp (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law a b ((nltIff _ _).mpr ha) ((nltIff _ _).mpr hb) no)))))
theorem parentPositive (c:OptCert) (a b:Nat) (ha:0<a) (hb:0<b) : 1<a+b+1 :=
  (nltIff _ _).mp (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law a b ((nltIff _ _).mpr ha) ((nltIff _ _).mpr hb) no))))))
theorem heavyBad (c:OptCert) (a b:Nat) (ha:0<a) (hb:b≤1) (h:3*a<b+1) : False :=
  c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ law=>law a b ((nltIff _ _).mpr ha) ((nleIff _ _).mpr hb) ((nltIff _ _).mpr h))))))

theorem zeroAddPA (c:OptCert) (n:Nat) : 0+n=n := sumComm (optBase c) 0 n

theorem smallNodeFieldsPA (c:OptCert) {α:Type u} {s:Nat} {l r:Ordnode α} {x:α} (h:(Ordnode.node s l x r).Sized) (hs:s≤1) : s=1∧l=Ordnode.nil∧r=Ordnode.nil := by
  have hb:l.size+r.size+1≤1:=h.1 ▸ hs
  have hl0:=smallLeftZero c l.size r.size hb
  have hr0:=smallRightZero c l.size r.size hb
  have hs1:s=1:=h.1.trans (congrArg₂ (fun a b=>a+b+1) hl0 hr0)
  exact ⟨hs1,(sizeZeroPA (optBase c) l h.2.1).mp hl0,(sizeZeroPA (optBase c) r h.2.2).mp hr0⟩

def replaceRootCF {α:Type u} (n:Nat) : Ordnode α→Ordnode α
  | .nil=>.nil
  | .node _ l x r=>.node n l x r

theorem restoreRootCF {α:Type u} (t:Ordnode α) (n:Nat) (h:t.size=n) : replaceRootCF n t=t := by cases t with | nil=>rfl | node s l x r=>cases h;rfl

theorem chooseBalanceLPA (_c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hsmall:¬l.size+r.size≤1) (hheavy:Ordnode.delta*l.size<r.size) : Ordnode.balance' l x r=Ordnode.rotateL l x r := by
  unfold Ordnode.balance';rw [if_neg hsmall,if_pos hheavy]

theorem chooseBalanceRPA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hsmall:¬l.size+r.size≤1) (hheavy:Ordnode.delta*r.size<l.size) : Ordnode.balance' l x r=Ordnode.rotateR l x r := by
  have no:¬Ordnode.delta*l.size<r.size:=fun h=>deltaBad (optBase c) _ _ h hheavy
  unfold Ordnode.balance';rw [if_neg hsmall,if_neg no,if_pos hheavy]

theorem chooseBalanceNonePA (_c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hsmall:¬l.size+r.size≤1) (hl:¬Ordnode.delta*l.size<r.size) (hr:¬Ordnode.delta*r.size<l.size) : Ordnode.balance' l x r=Ordnode.node' l x r := by
  unfold Ordnode.balance';rw [if_neg hsmall,if_neg hl,if_neg hr]
end Peanlib.OrdnodePA
