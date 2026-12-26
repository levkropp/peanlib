namespace Peanlib.OrdnodePA
open Ordnode
universe u

theorem sizedNode3LPA (c:Cert) {α:Type u} {l m r:Ordnode α} {x y:α} (hl:l.Sized) (hm:m.Sized) (hr:r.Sized) : (Ordnode.node3L l x m y r).Sized :=
  makeSizedPA c (makeSizedPA c hl hm) hr

theorem sizedNode3RPA (c:Cert) {α:Type u} {l m r:Ordnode α} {x y:α} (hl:l.Sized) (hm:m.Sized) (hr:r.Sized) : (Ordnode.node3R l x m y r).Sized :=
  makeSizedPA c hl (makeSizedPA c hm hr)

theorem sizedNode4LPA (c:Cert) {α:Type u} {l m r:Ordnode α} {x y:α} (hl:l.Sized) (hm:m.Sized) (hr:r.Sized) : (Ordnode.node4L l x m y r).Sized := by
  cases m with
  | nil=>exact sizedNode3LPA c hl hm hr
  | node sz ml z mr=>exact makeSizedPA c (makeSizedPA c hl hm.2.1) (makeSizedPA c hm.2.2 hr)

theorem dualRotateLPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.dual (Ordnode.rotateL l x r)=Ordnode.rotateR (Ordnode.dual r) x (Ordnode.dual l) := by
  cases r with
  | nil=>exact dualNodePA c l x Ordnode.nil
  | node sz m y r=>
    change Ordnode.dual (if m.size<Ordnode.ratio*r.size then Ordnode.node3L l x m y r else Ordnode.node4L l x m y r)=
      (if (Ordnode.dual m).size<Ordnode.ratio*(Ordnode.dual r).size then Ordnode.node3R (Ordnode.dual r) y (Ordnode.dual m) x (Ordnode.dual l) else Ordnode.node4R (Ordnode.dual r) y (Ordnode.dual m) x (Ordnode.dual l))
    rw [sizeDualCF,sizeDualCF]
    split_ifs
    · exact dualNode3LPA c l x m y r
    · exact dualNode4LPA c l x m y r

theorem dualRotateRPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.dual (Ordnode.rotateR l x r)=Ordnode.rotateL (Ordnode.dual r) x (Ordnode.dual l) := by
  have e:=dualRotateLPA c (Ordnode.dual r) x (Ordnode.dual l)
  rw [dualTwiceCF,dualTwiceCF] at e
  exact (congrArg Ordnode.dual e).symm.trans (dualTwiceCF _)

theorem sizedRotateLPA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hl:l.Sized) (hr:r.Sized) : (Ordnode.rotateL l x r).Sized := by
  cases r with
  | nil=>exact makeSizedPA c hl hr
  | node sz m y r=>
    change (if m.size<Ordnode.ratio*r.size then Ordnode.node3L l x m y r else Ordnode.node4L l x m y r).Sized
    split_ifs
    · exact sizedNode3LPA c hl hr.2.1 hr.2.2
    · exact sizedNode4LPA c hl hr.2.1 hr.2.2

theorem sizedRotateRPA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hl:l.Sized) (hr:r.Sized) : (Ordnode.rotateR l x r).Sized := by
  apply (sizedDualIffPA c _).mp
  rw [dualRotateRPA c]
  exact sizedRotateLPA c (sizedDualPA c r hr) (sizedDualPA c l hl)

theorem rotateLSizePA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hr:r.Sized) : (Ordnode.rotateL l x r).size=l.size+r.size+1 := by
  cases r with
  | nil=>rfl
  | node sz m y r=>
    change (if m.size<Ordnode.ratio*r.size then Ordnode.node3L l x m y r else Ordnode.node4L l x m y r).size=l.size+sz+1
    split_ifs
    · exact (node3LSizePA c).trans ((rightSize c l.size m.size r.size).symm.trans (congrArg (fun k=>l.size+k+1) hr.1.symm))
    · exact (node4LSizePA c hr.2.1).trans ((rightSize c l.size m.size r.size).symm.trans (congrArg (fun k=>l.size+k+1) hr.1.symm))

theorem rotateRSizePA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hl:l.Sized) : (Ordnode.rotateR l x r).size=l.size+r.size+1 := by
  rw [← sizeDualCF (Ordnode.rotateR l x r),dualRotateRPA c,rotateLSizePA c (sizedDualPA c l hl),sizeDualCF,sizeDualCF,sumComm c r.size l.size]

theorem dualBalancePA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.dual (Ordnode.balance' l x r)=Ordnode.balance' (Ordnode.dual r) x (Ordnode.dual l) := by
  unfold Ordnode.balance';rw [sizeDualCF,sizeDualCF,sumComm c r.size l.size]
  by_cases h:l.size+r.size≤1
  · rw [if_pos h,if_pos h];exact dualNodePA c l x r
  · rw [if_neg h,if_neg h]
    by_cases hL:Ordnode.delta*r.size<l.size
    · rw [if_pos hL]
      have hR:¬Ordnode.delta*l.size<r.size:=fun g=>deltaBad c l.size r.size g hL
      rw [if_neg hR,if_pos hL];exact dualRotateRPA c l x r
    · rw [if_neg hL]
      by_cases hR:Ordnode.delta*l.size<r.size
      · rw [if_pos hR,if_neg hL,if_pos hR];exact dualRotateLPA c l x r
      · rw [if_neg hR,if_neg hR,if_neg hL];exact dualNodePA c l x r

theorem sizedBalancePA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hl:l.Sized) (hr:r.Sized) : (Ordnode.balance' l x r).Sized := by
  unfold Ordnode.balance';split_ifs
  · exact makeSizedPA c hl hr
  · exact sizedRotateLPA c hl hr
  · exact sizedRotateRPA c hl hr
  · exact makeSizedPA c hl hr

theorem sizeBalancePA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hl:l.Sized) (hr:r.Sized) : (Ordnode.balance' l x r).size=l.size+r.size+1 := by
  unfold Ordnode.balance';split_ifs
  · rfl
  · exact rotateLSizePA c hr
  · exact rotateRSizePA c hl
  · rfl
end Peanlib.OrdnodePA
