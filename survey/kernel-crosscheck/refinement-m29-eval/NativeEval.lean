import CompactNat
import PinnedSource
open Lean4Lean CompactDependent
namespace NativeEval

inductive Expr where
  | sort (l : VLevel)
  | const (n : Name) (ls : List VLevel)
  | nat (n : Nat)
  | app (f a : Expr)
deriving DecidableEq

def toR : Expr → RExpr
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .nat n => .nat n
  | .app f a => .app (toR f) (toR a)

def applyArgs (h : RExpr) (args : List RExpr) : RExpr := args.foldl RExpr.app h
theorem applyArgs_append (h : RExpr) (xs ys : List RExpr) :
    applyArgs h (xs++ys)=applyArgs (applyArgs h xs) ys := by
  simp [applyArgs,List.foldl_append]

/-- Native eval_miss pushes arguments outermost first; fixed and wide walk
reverse the sequence before recursing. -/
def walk : Expr → List Expr → Expr × List Expr
  | .app f a, rev => walk f (rev++[a])
  | e, rev => (e,rev.reverse)

theorem walk_exact (e : Expr) (acc : List Expr) (ls : List VLevel) :
    let p:=walk e acc
    applyArgs (instL ls (toR p.1)) (p.2.map fun a => instL ls (toR a)) =
      applyArgs (instL ls (toR e)) (acc.reverse.map fun a => instL ls (toR a)) := by
  induction e generalizing acc with
  | sort => rfl
  | const => rfl
  | nat => rfl
  | app f a ihf iha =>
    simp only [walk]
    rw [ihf]
    simp [toR,instL,List.reverse_append,applyArgs]

theorem native_spine_exact (e : Expr) (ls : List VLevel) :
    let p := walk e []
    applyArgs (instL ls (toR p.1)) (p.2.map fun a => instL ls (toR a)) =
      instL ls (toR e) := by
  simpa [applyArgs] using walk_exact e [] ls

/-- Logical segmented App readback; raw predecessor and own-argument slices
must be exact and in order. Hash addresses do not establish equality. -/
structure Spine where
  head : RExpr
  priorArgs : List RExpr
  own : List RExpr

def Spine.read (s:Spine) : RExpr := applyArgs s.head (s.priorArgs++s.own)
def shortExtend (s:Spine) (xs:List RExpr) : Spine := ⟨s.head,s.priorArgs,s.own++xs⟩

theorem short_extend_read (s:Spine) (xs:List RExpr) :
    (shortExtend s xs).read=applyArgs s.read xs := by
  simp [Spine.read,shortExtend,applyArgs_append]

def partExtend (s:Spine) (full:Bool) (xs:List RExpr) : Spine :=
  if full then ⟨s.head,s.priorArgs++s.own,xs⟩ else shortExtend s xs

theorem part_extend_read (s:Spine) (full:Bool) (xs:List RExpr) :
    (partExtend s full xs).read=applyArgs s.read xs := by
  cases full <;> simp [partExtend,shortExtend,Spine.read,applyArgs_append]

def longExtend : Spine → List (Bool × List RExpr) → Spine
  | s,[]=>s
  | s,(full,xs)::chunks=>longExtend (partExtend s full xs) chunks

theorem long_extend_read (s:Spine) (chunks:List (Bool×List RExpr)) :
    (longExtend s chunks).read = applyArgs s.read (chunks.flatMap Prod.snd) := by
  induction chunks generalizing s with
  | nil=>rfl
  | cons p ps ih=>
    rcases p with ⟨full,xs⟩
    rw [longExtend,ih,part_extend_read]
    simp [List.flatMap_cons,applyArgs_append]

def packSmall (n:Nat) : Nat × Nat := (n % 2^32,n / 2^32)
def unpackSmall (p:Nat×Nat) : Nat := p.1+p.2*2^32

theorem pack_small_read (n:Nat) : unpackSmall (packSmall n)=n := by
  simp [packSmall,unpackSmall]
  omega

theorem unpack_small_bounded (lo hi:Nat) (hl:lo<2^32) (_hh:hi<2^32) :
    packSmall (unpackSmall (lo,hi))=(lo,hi) := by
  simp [unpackSmall,packSmall]
  constructor <;> omega

structure CacheKey where
  expr : Nat
  env : Nat
  sub : Nat
deriving DecidableEq
structure CacheEntry where
  key : CacheKey
  val : Nat
deriving DecidableEq

def hit (slot : Option CacheEntry) (key:CacheKey) : Option Nat :=
  match slot with
  | some e=>if e.key=key then some e.val else none
  | none=>none

theorem hit_exact (slot:Option CacheEntry) (key:CacheKey) (v:Nat)
    (h:hit slot key=some v) : slot=some ⟨key,v⟩ := by
  cases slot with
  | none=>simp [hit] at h
  | some e=>
    by_cases he:e.key=key
    · simp [hit,he] at h
      rcases e with ⟨k,r⟩
      simp_all
    · simp [hit,he] at h

structure Obs where
  terms : Nat → Option Expr
  levels : Nat → Option (List VLevel)
  values : Nat → Option RExpr

def CacheValid (o:Obs) (entry:CacheEntry) : Prop :=
  ∃ e ls, o.terms entry.key.expr=some e ∧ o.levels entry.key.sub=some ls ∧
  entry.key.env=NativeSource.emptyEnv ∧ o.values entry.val=some (instL ls (toR e))

theorem memo_hit_semantic (o:Obs) (slot:Option CacheEntry) (k:CacheKey) (v:Nat)
    (valid:∀ e,slot=some e→CacheValid o e) (h:hit slot k=some v)
    (readTerm:o.terms k.expr=some e) (readSub:o.levels k.sub=some ls) :
    o.values v=some (instL ls (toR e)) := by
  have hs:=hit_exact slot k v h
  obtain ⟨e',ls',he,hl,_,hv⟩:=valid ⟨k,v⟩ hs
  change o.terms k.expr=some e' at he
  change o.levels k.sub=some ls' at hl
  simp [readTerm,readSub] at he hl
  subst e';subst ls'
  exact hv

theorem eval_app_semantic (e:Expr) (ls:List VLevel) (h:RExpr) (args:List RExpr)
    (headExact:h=instL ls (toR (walk e []).1))
    (argsExact:args=(walk e []).2.map fun a=>instL ls (toR a))
    (out:RExpr) (resultExact:out=applyArgs h args) :
    erase out=(erase (toR e)).instL ls := by
  rw [resultExact,headExact,argsExact,native_spine_exact,erase_instL]

theorem eval_sort_semantic (l:VLevel) (ls:List VLevel) :
    erase (.sort (l.inst ls))=(erase (toR (.sort l))).instL ls := rfl
theorem eval_const_semantic (n:Name) (ls us:List VLevel) :
    erase (.const n (us.map (VLevel.inst ls)))=(erase (toR (.const n us))).instL ls := rfl
theorem eval_nat_semantic (n:Nat) (ls:List VLevel) :
    erase (.nat n)=(erase (toR (.nat n))).instL ls := by simp [toR,erase]

#print axioms walk_exact
#print axioms native_spine_exact
#print axioms short_extend_read
#print axioms part_extend_read
#print axioms long_extend_read
#print axioms pack_small_read
#print axioms unpack_small_bounded
#print axioms hit_exact
#print axioms memo_hit_semantic
#print axioms eval_app_semantic
#print axioms eval_sort_semantic
#print axioms eval_const_semantic
#print axioms eval_nat_semantic
end NativeEval