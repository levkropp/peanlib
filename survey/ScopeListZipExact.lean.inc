namespace Peanlib.ScopeListSum
universe u v w z t
-- Pinned zipWith3 and singleton-specialized Forall use sparse constructor
-- matches. Clone the exact recursor structure with the clean bit guard.
abbrev zipNoConsBit {α:Type u} (l:List α) : Prop := cleanLand 1 (Nat.shiftRight 2 l.ctorIdx)≠1
abbrev zipNoNilBit {α:Type u} (l:List α) : Prop := cleanLand 1 (Nat.shiftRight 1 l.ctorIdx)≠1
theorem zipNoConsNil {α:Type u} : zipNoConsBit ([]:List α) := by
  change cleanLand 1 2≠1
  decide
theorem zipNoNilCons {α:Type u} (a:α) (l:List α) : zipNoNilBit (a::l) := by
  change (0:Nat)≠1
  exact fun h=>Nat.noConfusion h
def zipSparseConsCF {α:Type u} {motive:List α→Sort v} (l:List α) (yes:∀ a tail,motive (a::tail)) (no:zipNoConsBit l→motive l) : motive l :=
  List.rec (motive:=fun t=>(zipNoConsBit t→motive t)→motive t) (fun h=>h zipNoConsNil) (fun a tail _ _=>yes a tail) l no
def zipSparseNilCF {α:Type u} {motive:List α→Sort v} (l:List α) (yes:motive []) (no:zipNoNilBit l→motive l) : motive l :=
  List.rec (motive:=fun t=>(zipNoNilBit t→motive t)→motive t) (fun _=>yes) (fun a tail _ h=>h (zipNoNilCons a tail)) l no
def zip3MatchCF {α:Type u} {β:Type v} {γ:Type w} (motive:List α→List β→List γ→Sort z) (l:List α) (r:List β) (s:List γ)
    (yes:∀ a l b r c s,motive (a::l) (b::r) (c::s)) (no:∀ l r s,motive l r s) : motive l r s :=
  zipSparseConsCF (motive:=fun l=>motive l r s) l
    (fun a l=>zipSparseConsCF (motive:=fun r=>motive (a::l) r s) r (fun b r=>
      zipSparseConsCF (motive:=fun s=>motive (a::l) (b::r) s) s (fun c s=>yes a l b r c s) (fun _=>no (a::l) (b::r) s))
      (fun _=>no (a::l) r s))
    (fun _=>no l r s)
abbrev zip3Below {α:Type u} (β:Type v) (γ:Type w) (δ:Type z) (l:List α) := List.below (motive:=fun _ : List α=>List β→List γ→List δ) l
def zip3Body {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→β→γ→δ) (l:List α) (b:zip3Below β γ δ l) (r:List β) (s:List γ) : List δ :=
  (zip3MatchCF (fun l _r _s=>zip3Below β γ δ l→List δ) l r s
    (fun a _l b r c s rec=>f a b c::rec.1 r s)
    (fun _ _ _ _=>[])) b
def zip3CF {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→β→γ→δ) (l:List α) (r:List β) (s:List γ) : List δ :=
  List.brecOn (motive:=fun _ :List α=>List β→List γ→List δ) l (zip3Body f) r s
def zipForallMatchCF {α:Type u} (motive:List α→Sort v) (l:List α)
    (nil:Unit→motive []) (single:∀ a,motive [a]) (cons:∀ a l,motive (a::l)) : motive l :=
  List.casesOn l (nil ()) (fun a tail=>zipSparseNilCF (motive:=fun tail=>motive (a::tail)) tail (single a) (fun _=>cons a tail))
abbrev zipForallBelow {α:Type u} (l:List α) := List.below (motive:=fun _ :List α=>Prop) l
def zipForallBodyCF {α:Type u} (p:α→Prop) (l:List α) (b:zipForallBelow l) : Prop :=
  (zipForallMatchCF (fun l=>zipForallBelow l→Prop) l (fun _ _=>True) (fun x _=>p x) (fun x _ b=>p x∧b.1)) b
def zipForallCF {α:Type u} (p:α→Prop) (l:List α) : Prop :=
  List.brecOn (motive:=fun _ :List α=>Prop) l (zipForallBodyCF p)
theorem zipForallConsCF {α:Type u} (p:α→Prop) (a:α) (l:List α) : zipForallCF p (a::l)↔p a∧zipForallCF p l := by
  cases l with
  | nil=>exact ⟨fun h=>⟨h,True.intro⟩,fun h=>h.1⟩
  | cons b l=>exact Iff.rfl
theorem zipUnzipBoundPA {α:Type u} {β:Type v} (unshift:VecUnshift) (n:Nat) :
    ∀ l:List (α×β),l.length<n→List.zip l.unzip.1 l.unzip.2=l := by
  induction n with
  | zero=>intro l h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l h
    cases l with
    | nil=>rfl
    | cons a l=>
      obtain ⟨a,b⟩:=a
      have hl:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
      exact congrArg (List.cons (a,b)) (ih l hl)
theorem zipUnzipPA {α:Type u} {β:Type v} (unshift:VecUnshift) (l:List (α×β)) :
    List.zip l.unzip.1 l.unzip.2=l := zipUnzipBoundPA unshift (l.length+1) l (Nat.lt_succ_self _)
theorem zipSwapBoundPA {α:Type u} {β:Type v} (unshift:VecUnshift) (n:Nat) :
    ∀ (l:List α) (r:List β),l.length<n→(l.zip r).map Prod.swap=r.zip l := by
  induction n with
  | zero=>intro l r h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h
    cases l with
    | nil=>cases r <;> rfl
    | cons a l=>
      cases r with
      | nil=>rfl
      | cons b r=>exact congrArg (List.cons (b,a)) (ih l r ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
theorem zipSwapPA {α:Type u} {β:Type v} (unshift:VecUnshift) (l:List α) (r:List β) :
    (l.zip r).map Prod.swap=r.zip l := zipSwapBoundPA unshift (l.length+1) l r (Nat.lt_succ_self _)
theorem unzipSwapBoundPA {α:Type u} {β:Type v} (unshift:VecUnshift) (n:Nat) :
    ∀ l:List (α×β),l.length<n→(l.map Prod.swap).unzip=l.unzip.swap := by
  induction n with
  | zero=>intro l h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l h
    cases l with
    | nil=>rfl
    | cons a l=>
      obtain ⟨a,b⟩:=a
      have hl:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
      exact congrArg (fun r:List β×List α=>(b::r.1,a::r.2)) (ih l hl)
theorem unzipSwapPA {α:Type u} {β:Type v} (unshift:VecUnshift) (l:List (α×β)) :
    (l.map Prod.swap).unzip=l.unzip.swap := unzipSwapBoundPA unshift (l.length+1) l (Nat.lt_succ_self _)
theorem zipForallBoundPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (n:Nat) (f:α→β→γ) (p:γ→Prop) :
    ∀ (l:List α) (r:List β),l.length<n→l.length=r.length→(zipForallCF p (List.zipWith f l r)↔List.Forall₂ (fun a b=>p (f a b)) l r) := by
  induction n with
  | zero=>intro l r h e;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h e
    cases l with
    | nil=>
      cases r with
      | nil=>exact ⟨fun _=>List.Forall₂.nil,fun _=>True.intro⟩
      | cons b r=>exact False.elim (Nat.noConfusion e)
    | cons a l=>
      cases r with
      | nil=>exact False.elim (Nat.noConfusion e)
      | cons b r=>
        have hl:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
        have eqr:l.length=r.length:=Nat.succ.inj e
        have h:=ih l r hl eqr
        constructor
        · intro g
          have e:=(zipForallConsCF p (f a b) (List.zipWith f l r)).mp g
          exact List.Forall₂.cons e.1 (h.mp e.2)
        · intro g
          cases g with
          | cons g q=>exact (zipForallConsCF p (f a b) (List.zipWith f l r)).mpr ⟨g,h.mpr q⟩
theorem zipForallPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f:α→β→γ) (p:γ→Prop) (l:List α) (r:List β) (e:l.length=r.length) :
    zipForallCF p (List.zipWith f l r)↔List.Forall₂ (fun a b=>p (f a b)) l r := zipForallBoundPA unshift (l.length+1) f p l r (Nat.lt_succ_self _) e
theorem zipCongrBoundPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (n:Nat) (f g:α→β→γ) :
    ∀ (l:List α) (r:List β),l.length<n→List.Forall₂ (fun a b=>f a b=g a b) l r→List.zipWith f l r=List.zipWith g l r := by
  induction n with
  | zero=>intro l r h g;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h q
    cases q with
    | nil=>rfl
    | cons e q=>
      have hl:= (nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))
      exact congrArg₂ List.cons e (ih _ _ hl q)
theorem zipCongrPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f g:α→β→γ) (l:List α) (r:List β)
    (h:List.Forall₂ (fun a b=>f a b=g a b) l r) : List.zipWith f l r=List.zipWith g l r :=
  zipCongrBoundPA unshift (l.length+1) f g l r (Nat.lt_succ_self _) h
theorem zipLeftBoundPA {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} {ε:Type t} (unshift:VecUnshift) (n:Nat) (f:δ→γ→ε) (g:α→β→δ) :
    ∀ (l:List α) (r:List β) (s:List γ),l.length<n→List.zipWith f (List.zipWith g l r) s=zip3CF (fun a b c=>f (g a b) c) l r s := by
  induction n with
  | zero=>intro l r s h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r s h
    cases l with
    | nil=>rfl
    | cons a l=>cases r with
      | nil=>rfl
      | cons b r=>cases s with
        | nil=>rfl
        | cons c s=>exact congrArg (List.cons (f (g a b) c)) (ih l r s ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
theorem zipRightBoundPA {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} {ε:Type t} (unshift:VecUnshift) (n:Nat) (f:α→δ→ε) (g:β→γ→δ) :
    ∀ (l:List α) (r:List β) (s:List γ),l.length<n→List.zipWith f l (List.zipWith g r s)=zip3CF (fun a b c=>f a (g b c)) l r s := by
  induction n with
  | zero=>intro l r s h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r s h
    cases l with
    | nil=>rfl
    | cons a l=>cases r with
      | nil=>rfl
      | cons b r=>cases s with
        | nil=>rfl
        | cons c s=>exact congrArg (List.cons (f a (g b c))) (ih l r s ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
theorem zipSameLeftBoundPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (n:Nat) (f:α→α→β→γ) :
    ∀ (l:List α) (r:List β),l.length<n→zip3CF f l l r=List.zipWith (fun a b=>f a a b) l r := by
  induction n with
  | zero=>intro l r h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h
    cases l with
    | nil=>rfl
    | cons a l=>cases r with
      | nil=>rfl
      | cons b r=>exact congrArg (List.cons (f a a b)) (ih l r ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
theorem zipSameMidBoundPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (n:Nat) (f:α→β→α→γ) :
    ∀ (l:List α) (r:List β),l.length<n→zip3CF f l r l=List.zipWith (fun a b=>f a b a) l r := by
  induction n with
  | zero=>intro l r h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h
    cases l with
    | nil=>rfl
    | cons a l=>cases r with
      | nil=>rfl
      | cons b r=>exact congrArg (List.cons (f a b a)) (ih l r ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
theorem zipSameRightBoundPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (n:Nat) (f:α→β→β→γ) :
    ∀ (l:List α) (r:List β),l.length<n→zip3CF f l r r=List.zipWith (fun a b=>f a b b) l r := by
  induction n with
  | zero=>intro l r h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h
    cases l with
    | nil=>rfl
    | cons a l=>cases r with
      | nil=>rfl
      | cons b r=>exact congrArg (List.cons (f a b b)) (ih l r ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
theorem zipSymmBoundPA {α:Type u} {β:Type v} (unshift:VecUnshift) (n:Nat) (f:α→α→β) [IsSymmOp f] :
    ∀ (l r:List α),l.length<n→List.zipWith f l r=List.zipWith f r l := by
  induction n with
  | zero=>intro l r h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h
    cases l with
    | nil=>cases r <;> rfl
    | cons a l=>cases r with
      | nil=>rfl
      | cons b r=>exact congrArg₂ List.cons (IsSymmOp.symm_op (op:=f) a b) (ih l r ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
end Peanlib.ScopeListSum
