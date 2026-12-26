import ADEClassSemantic
namespace Peanlib.ADEClassSemantic
open Multiset
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev PermA {α:Type u} (p q r a b c:α) := (p=a∧q=b∧r=c) ∨ (p=a∧q=c∧r=b) ∨ (p=b∧q=a∧r=c) ∨ (p=b∧q=c∧r=a) ∨ (p=c∧q=a∧r=b) ∨ (p=c∧q=b∧r=a)
theorem pairPermForward {α:Type u} {p q a b:α} (h:List.Perm [p,q] [a,b]) : (p=a∧q=b)∨(p=b∧q=a) := by
  have hp:p∈[a,b]:=h.mem_iff.mp (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e|e
  · subst a
    have h':List.Perm [q] [b]:=List.Perm.cons_inv h
    have hq:q∈[b]:=h'.mem_iff.mp (by simp)
    exact Or.inl ⟨rfl,by simpa using hq⟩
  · subst b
    have h':List.Perm [q] [a]:=List.Perm.cons_inv (h.trans (List.Perm.swap p a []))
    have hq:q∈[a]:=h'.mem_iff.mp (by simp)
    exact Or.inr ⟨rfl,by simpa using hq⟩
theorem triplePermForward {α:Type u} {p q r a b c:α} (h:List.Perm [p,q,r] [a,b,c]) : PermA p q r a b c := by
  have hp:p∈[a,b,c]:=h.mem_iff.mp (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e|e|e
  · subst a
    rcases pairPermForward (List.Perm.cons_inv h) with ⟨eq,er⟩|⟨eq,er⟩
    · exact Or.inl ⟨rfl,eq,er⟩
    · exact Or.inr (Or.inl ⟨rfl,eq,er⟩)
  · subst b
    have h':List.Perm [q,r] [a,c]:=List.Perm.cons_inv (h.trans (List.Perm.swap p a [c]))
    rcases pairPermForward h' with ⟨eq,er⟩|⟨eq,er⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,eq,er⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,eq,er⟩)))
  · subst c
    have h':List.Perm [q,r] [a,b]:=List.Perm.cons_inv (h.trans ((List.Perm.cons a (List.Perm.swap p b [])).trans (List.Perm.swap p a [b])))
    rcases pairPermForward h' with ⟨eq,er⟩|⟨eq,er⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,eq,er⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,eq,er⟩))))
theorem triplePermReverse {α:Type u} {p q r a b c:α} (h:PermA p q r a b c) : List.Perm [p,q,r] [a,b,c] := by
  rcases h with ⟨hp,hq,hr⟩|⟨hp,hq,hr⟩|⟨hp,hq,hr⟩|⟨hp,hq,hr⟩|⟨hp,hq,hr⟩|⟨hp,hq,hr⟩ <;> subst p <;> subst q <;> subst r
  · exact List.Perm.refl _
  · exact List.Perm.cons a (List.Perm.swap b c [])
  · exact List.Perm.swap a b [c]
  · exact (List.Perm.cons b (List.Perm.swap a c [])).trans (List.Perm.swap a b [c])
  · exact (List.Perm.swap a c [b]).trans (List.Perm.cons a (List.Perm.swap b c []))
  · exact (List.Perm.swap b c [a]).trans ((List.Perm.cons b (List.Perm.swap a c [])).trans (List.Perm.swap a b [c]))
abbrev tripleM (p q r:PNat) : Multiset PNat := {p,q,r}
theorem tripleBridge (p q r a b c:PNat) : tripleM p q r=tripleM a b c ↔ Perm6 p.val q.val r.val a.val b.val c.val := by
  change (([p,q,r]:List PNat):Multiset PNat)=([a,b,c]:List PNat) ↔ Perm6 p.val q.val r.val a.val b.val c.val
  rw [Multiset.coe_eq_coe]
  have e : List.Perm [p,q,r] [a,b,c] ↔ PermA p q r a b c:=⟨triplePermForward,triplePermReverse⟩
  simpa only [Perm6,PermA,PNat.coe_inj] using e
theorem permPositive (p q r:PNat) (a b c:Nat) (h:Perm6 p.val q.val r.val a b c) : 0<a ∧ 0<b ∧ 0<c := by
  rcases h with ⟨hp,hq,hr⟩|⟨hp,hq,hr⟩|⟨hp,hq,hr⟩|⟨hp,hq,hr⟩|⟨hp,hq,hr⟩|⟨hp,hq,hr⟩
  · exact ⟨hp ▸ p.2,hq ▸ q.2,hr ▸ r.2⟩
  · exact ⟨hp ▸ p.2,hr ▸ r.2,hq ▸ q.2⟩
  · exact ⟨hq ▸ q.2,hp ▸ p.2,hr ▸ r.2⟩
  · exact ⟨hr ▸ r.2,hp ▸ p.2,hq ▸ q.2⟩
  · exact ⟨hq ▸ q.2,hr ▸ r.2,hp ▸ p.2⟩
  · exact ⟨hr ▸ r.2,hq ▸ q.2,hp ▸ p.2⟩
end Peanlib.ADEClassSemantic


