import AppSource
import NativeConst
namespace RustApp
open RustInst RustTypedReadback RustLevelFlags SleanMetadata Lean4Lean KernelLevels
set_option maxHeartbeats 8000000

def readsV : VExpr→Nat→Bool
  | .bvar j,i => j==i
  | .app f a,i => readsV f i || readsV a i
  | .lam d b,i | .forallE d b,i => readsV d i || readsV b (i+1)
  | _,_ => false

/-- Exact independence from the unread argument after actual binder removal
and all necessary de Bruijn shifting, even under nested dependent binders. -/
theorem inst_unread (e : VExpr) (k : Nat) (a b : VExpr) (h : readsV e k=false) :
    e.inst a k=e.inst b k := by
  induction e generalizing k with
  | bvar i =>
    simp [readsV] at h
    simp [VExpr.inst,VExpr.instVar,h]
  | sort | const => rfl
  | app f x ihf ihx =>
    simp only [readsV,Bool.or_eq_false_iff] at h
    simp [VExpr.inst,ihf _ h.1,ihx _ h.2]
  | lam d body ihd ihb =>
    simp only [readsV,Bool.or_eq_false_iff] at h
    simp [VExpr.inst,ihd _ h.1,ihb _ h.2]
  | forallE d body ihd ihb =>
    simp only [readsV,Bool.or_eq_false_iff] at h
    simp [VExpr.inst,ihd _ h.1,ihb _ h.2]

/-- Erasure is solely the previously verified metadata/support representation;
it is not used for actual term identity or theorem type matching. -/
def eraseMetadata : RawExpr→SleanMetadata.E
  | .bvar i => .bvar i
  | .sort l => .sort (bitsOf l)
  | .constant _ ls => .const (listBitsOf ls)
  | .app f a => .app (eraseMetadata f) (eraseMetadata a)
  | .lam _ t b _ => .lam (eraseMetadata t) (eraseMetadata b)
  | .pi _ t b _ => .pi (eraseMetadata t) (eraseMetadata b)
  | .letE _ t v b _ => .letE (eraseMetadata t) (eraseMetadata v) (eraseMetadata b)
  | .proj _ _ e => .proj (eraseMetadata e)
  | .natLit _ => .natLit
  | .strLit _ => .strLit
  | .mdataEmpty e => .mdata (eraseMetadata e)

theorem translated_reads (ps : List Nat) (raw : RawExpr) (v : VExpr) (h : toVExpr ps raw=some v) (i : Nat) :
    reads (eraseMetadata raw) i=readsV v i := by
  induction raw generalizing v i with
  | bvar k => simp [toVExpr] at h;subst v;rfl
  | sort l =>
    simp [toVExpr,Option.bind_eq_some_iff] at h
    obtain ⟨u,hu,he⟩ := h
    subst v;rfl
  | constant n ls =>
    simp [toVExpr,Option.bind_eq_some_iff] at h
    obtain ⟨name,hn,us,hu,he⟩ := h
    subst v;rfl
  | app f a ihf iha =>
    simp [toVExpr,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,he⟩ := h
    subst v
    simp [eraseMetadata,reads,readsV,ihf _ hx,iha _ hy]
  | lam n t b bi iht ihb =>
    simp [toVExpr,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,he⟩ := h
    subst v
    simp [eraseMetadata,reads,readsV,iht _ hx,ihb _ hy]
  | pi n t b bi iht ihb =>
    simp [toVExpr,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,he⟩ := h
    subst v
    simp [eraseMetadata,reads,readsV,iht _ hx,ihb _ hy]
  | letE | proj | natLit | strLit | mdataEmpty => cases h

/-- Actual mask/range fast Reads::No branch: the source may push unread
instead of the argument, and the exact independent dependent codomain
instantiation cannot see the placeholder. Fallback support_slow is admitted
only when separately provided a full exact-mask witness. -/
theorem source_fast_unread (ps : List Nat) (raw : RawExpr) (body a placeholder : VExpr)
    (h : toVExpr ps raw=some body) (hr : quickBinder (eraseMetadata raw)=some false) :
    body.inst placeholder=body.inst a := by
  have hb := quick_binder_exact _ _ hr
  rw [translated_reads _ _ _ h 0] at hb
  exact inst_unread body 0 placeholder a hb

theorem source_fallback_unread (ps : List Nat) (raw : RawExpr) (body a placeholder : VExpr)
    (mask : Nat) (h : toVExpr ps raw=some body) (exactMask : ExactMask (eraseMetadata raw) mask)
    (hr : mask.testBit 0=false) : body.inst placeholder=body.inst a := by
  have he := exactMask 0
  rw [hr,translated_reads _ _ _ h 0] at he
  exact inst_unread body 0 placeholder a he.symm

#print axioms inst_unread
#print axioms translated_reads
#print axioms source_fast_unread
#print axioms source_fallback_unread
end RustApp
