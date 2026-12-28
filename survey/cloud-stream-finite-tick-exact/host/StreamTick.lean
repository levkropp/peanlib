-- Source-only, distinct finite-index prior PA certificate:
-- cloud-int-cast-order-exact-int_cast_lt/evidence/Replay,
-- GroupedPort, CastMapPrimePort.  No arbitrary stream equality is derived.
import CastMapPrimePort
import Mathlib.Data.Stream.Init
import Mathlib.Data.Seq.Computation
namespace Peanlib.StreamRunResidualDraft
open Stream'
universe u
private theorem propagate (P:Nat→Prop) (h0:P 0) (hs:∀ i,P i→P (i+1)) (n:Nat) : P n :=
  Peanlib.CloudNatCastMapPrime.propagate P h0 hs n
theorem bisimGet {α:Type u} (R:Stream' α→Stream' α→Prop)
    (hb:Stream'.IsBisimulation R) {s t:Stream' α} :
    ∀ n,R s t→s.get n=t.get n ∧ R (s.drop (n+1)) (t.drop (n+1)) := by
  intro n
  refine propagate (fun k=>∀ s t,R s t→s.get k=t.get k ∧ R (s.drop (k+1)) (t.drop (k+1))) ?_ ?_ n s t
  · intro s t h;exact hb h
  · intro k ih s t h;exact ih s.tail t.tail (hb h).2

theorem succIterRead {α:Type u} (n:Nat) (f:α→α) (a:α) :
    (Stream'.iterate f a).get n.succ=(Stream'.iterate f (f a)).get n := by
  refine propagate (fun k=>∀ a,(Stream'.iterate f a).get k.succ=(Stream'.iterate f (f a)).get k)
      (fun _=>rfl) ?_ n a
  intro k ih a
  change f ((Stream'.iterate f a).get k.succ)=f ((Stream'.iterate f (f a)).get k)
  exact congrArg f (ih a)
end Peanlib.StreamRunResidualDraft
-- Source-only. Extends first-stage StreamRunResidual.lean, separate
-- actual CastMapPrimePort finite prefix PA receipt.
namespace Peanlib.StreamRunMoreDraft
open Stream'
universe u
private theorem propRun (P:Nat→Prop) (h0:P 0) (hs:∀ n,P n→P (n+1)) (n:Nat) : P n :=
  Peanlib.CloudNatCastMapPrime.propagate P h0 hs n

theorem unfoldRead {α:Type u} (n:Nat) (s:Stream' α) :
    (Stream'.unfolds Stream'.head Stream'.tail s).get n=s.get n := by
  refine propRun (fun k=>∀ s:Stream' α,
    (Stream'.unfolds Stream'.head Stream'.tail s).get k=s.get k) (fun _=>rfl) ?_ n s
  intro k ih s
  change (Stream'.iterate Stream'.tail s).get (k+1) 0=s.get (k+1)
  rw [Peanlib.StreamRunResidualDraft.succIterRead]
  exact ih s.tail

theorem tailsRead {α:Type u} (n:Nat) (s:Stream' α) :
    (Stream'.tails s).get n=s.tail.drop n := by
  refine propRun (fun k=>∀ s:Stream' α,(Stream'.tails s).get k=s.tail.drop k)
    (fun _=>rfl) ?_ n s
  intro k ih s
  change (Stream'.iterate Stream'.tail s.tail).get (k+1)=s.tail.drop (k+1)
  rw [Peanlib.StreamRunResidualDraft.succIterRead]
  exact ih s.tail

-- Full native stable computation of an already emitted result. Every
-- intermediate tick is traversed using the actual checked finite prefix
-- propagation; use given stable property, never source Computation.le_stable.
theorem compStable {α:Type u} (s:Computation α) {a:α} {m n:Nat}
    (h:m≤n) (e:s.val m=some a) : s.val n=some a := by
  obtain ⟨k,ek⟩:=Nat.le.dest h
  subst n
  refine propRun (fun k=>s.val (m+k)=some a) e ?_ k
  intro k hk
  exact s.property hk
end Peanlib.StreamRunMoreDraft
