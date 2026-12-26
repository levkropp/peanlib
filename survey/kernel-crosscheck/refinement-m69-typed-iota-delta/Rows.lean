import Tree
namespace CanonicalJson

inductive Binder where
  | default | implicit | strictImplicit | instImplicit

def binder : Binder → JVal
  | .default => .str [100,101,102,97,117,108,116]
  | .implicit => .str [105,109,112,108,105,99,105,116]
  | .strictImplicit => .str [115,116,114,105,99,116,73,109,112,108,105,99,105,116]
  | .instImplicit => .str [105,110,115,116,73,109,112,108,105,99,105,116]

inductive Safety where
  | unsafeK | safe | partialK

def safety : Safety → JVal
  | .unsafeK => .str [117,110,115,97,102,101]
  | .safe => .str [115,97,102,101]
  | .partialK => .str [112,97,114,116,105,97,108]

inductive QuotKind where
  | type | ctor | lift | ind

def quotKind : QuotKind → JVal
  | .type => .str [116,121,112,101]
  | .ctor => .str [99,116,111,114]
  | .lift => .str [108,105,102,116]
  | .ind => .str [105,110,100]

inductive Hints where
  | opaqueK | abbrev | regular (n : Nat)
def hint : Hints → JVal
  | .opaqueK => .str [111,112,97,113,117,101]
  | .abbrev => .str [97,98,98,114,101,118]
  | .regular n => (JVal.obj (JFields.cons [114,101,103,117,108,97,114] (JVal.num n) JFields.nil))

def nums : List Nat → JItems
  | [] => .nil
  | n::ns => .cons (.num n) (nums ns)

theorem nums_eq {a b : List Nat} (h : nums a=nums b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [nums]
  | cons n ns ih =>
    cases b with
    | nil => simp [nums] at h
    | cons m ms =>
      simp [nums] at h
      rw [h.1, ih h.2]

theorem binder_eq {a b : Binder} (h : binder a=binder b) : a=b := by
  cases a <;> cases b <;> simp_all [binder]
theorem safety_eq {a b : Safety} (h : safety a=safety b) : a=b := by
  cases a <;> cases b <;> simp_all [safety]
theorem quotKind_eq {a b : QuotKind} (h : quotKind a=quotKind b) : a=b := by
  cases a <;> cases b <;> simp_all [quotKind]
theorem hint_eq {a b : Hints} (h : hint a=hint b) : a=b := by
  cases a <;> cases b <;> simp_all [hint]

inductive Row where
  | metadata (version : List Nat) (hash : List Nat)
  | nameStr (id : Nat) (pre : Nat) (s : List Nat)
  | nameNum (id : Nat) (pre : Nat) (v : Nat)
  | levelSucc (id : Nat) (a : Nat)
  | levelMax (id : Nat) (a : Nat) (b : Nat)
  | levelIMax (id : Nat) (a : Nat) (b : Nat)
  | levelParam (id : Nat) (a : Nat)
  | bvar (id : Nat) (i : Nat)
  | sort (id : Nat) (a : Nat)
  | constant (id : Nat) (n : Nat) (us : List Nat)
  | app (id : Nat) (f : Nat) (a : Nat)
  | lam (id : Nat) (n : Nat) (t : Nat) (b : Nat) (bi : Binder)
  | pi (id : Nat) (n : Nat) (t : Nat) (b : Nat) (bi : Binder)
  | letE (id : Nat) (n : Nat) (t : Nat) (v : Nat) (b : Nat) (nd : Bool)
  | proj (id : Nat) (n : Nat) (i : Nat) (e : Nat)
  | natVal (id : Nat) (v : Nat)
  | strVal (id : Nat) (s : List Nat)
  | mdataEmpty (id : Nat) (e : Nat)
  | axiomR (n : Nat) (t : Nat) (ls : List Nat) (unsafeFlag : Bool)
  | defn (n : Nat) (t : Nat) (v : Nat) (ls : List Nat) (all : List Nat) (h : Hints) (s : Safety)
  | thm (n : Nat) (t : Nat) (v : Nat) (ls : List Nat) (all : List Nat)
  | opaqueR (n : Nat) (t : Nat) (v : Nat) (ls : List Nat) (all : List Nat) (u : Bool)
  | quot (n : Nat) (t : Nat) (ls : List Nat) (k : QuotKind)
  | inductiveR (ctors : JItems) (recs : JItems) (types : JItems)

def Row.json : Row → JVal
  | .metadata version hash => (JVal.obj (JFields.cons [109,101,116,97] (JVal.obj (JFields.cons [101,120,112,111,114,116,101,114] (JVal.obj (JFields.cons [110,97,109,101] (JVal.str [108,101,97,110,52,101,120,112,111,114,116]) (JFields.cons [118,101,114,115,105,111,110] (JVal.str [51,46,49,46,48]) JFields.nil))) (JFields.cons [102,111,114,109,97,116] (JVal.obj (JFields.cons [118,101,114,115,105,111,110] (JVal.str [51,46,49,46,48]) JFields.nil)) (JFields.cons [108,101,97,110] (JVal.obj (JFields.cons [103,105,116,104,97,115,104] (JVal.str hash) (JFields.cons [118,101,114,115,105,111,110] (JVal.str version) JFields.nil))) JFields.nil)))) JFields.nil))
  | .nameStr id pre s => (JVal.obj (JFields.cons [105,110] (JVal.num id) (JFields.cons [115,116,114] (JVal.obj (JFields.cons [112,114,101] (JVal.num pre) (JFields.cons [115,116,114] (JVal.str s) JFields.nil))) JFields.nil)))
  | .nameNum id pre v => (JVal.obj (JFields.cons [105,110] (JVal.num id) (JFields.cons [110,117,109] (JVal.obj (JFields.cons [105] (JVal.num v) (JFields.cons [112,114,101] (JVal.num pre) JFields.nil))) JFields.nil)))
  | .levelSucc id a => (JVal.obj (JFields.cons [105,108] (JVal.num id) (JFields.cons [115,117,99,99] (JVal.num a) JFields.nil)))
  | .levelMax id a b => (JVal.obj (JFields.cons [105,108] (JVal.num id) (JFields.cons [109,97,120] (JVal.arr (JItems.cons (JVal.num a) (JItems.cons (JVal.num b) JItems.nil))) JFields.nil)))
  | .levelIMax id a b => (JVal.obj (JFields.cons [105,108] (JVal.num id) (JFields.cons [105,109,97,120] (JVal.arr (JItems.cons (JVal.num a) (JItems.cons (JVal.num b) JItems.nil))) JFields.nil)))
  | .levelParam id a => (JVal.obj (JFields.cons [105,108] (JVal.num id) (JFields.cons [112,97,114,97,109] (JVal.num a) JFields.nil)))
  | .bvar id i => (JVal.obj (JFields.cons [98,118,97,114] (JVal.num i) (JFields.cons [105,101] (JVal.num id) JFields.nil)))
  | .sort id a => (JVal.obj (JFields.cons [105,101] (JVal.num id) (JFields.cons [115,111,114,116] (JVal.num a) JFields.nil)))
  | .constant id n us => (JVal.obj (JFields.cons [99,111,110,115,116] (JVal.obj (JFields.cons [110,97,109,101] (JVal.num n) (JFields.cons [117,115] (JVal.arr (nums us)) JFields.nil))) (JFields.cons [105,101] (JVal.num id) JFields.nil)))
  | .app id f a => (JVal.obj (JFields.cons [97,112,112] (JVal.obj (JFields.cons [97,114,103] (JVal.num a) (JFields.cons [102,110] (JVal.num f) JFields.nil))) (JFields.cons [105,101] (JVal.num id) JFields.nil)))
  | .lam id n t b bi => (JVal.obj (JFields.cons [105,101] (JVal.num id) (JFields.cons [108,97,109] (JVal.obj (JFields.cons [98,105,110,100,101,114,73,110,102,111] (binder bi) (JFields.cons [98,111,100,121] (JVal.num b) (JFields.cons [110,97,109,101] (JVal.num n) (JFields.cons [116,121,112,101] (JVal.num t) JFields.nil))))) JFields.nil)))
  | .pi id n t b bi => (JVal.obj (JFields.cons [102,111,114,97,108,108,69] (JVal.obj (JFields.cons [98,105,110,100,101,114,73,110,102,111] (binder bi) (JFields.cons [98,111,100,121] (JVal.num b) (JFields.cons [110,97,109,101] (JVal.num n) (JFields.cons [116,121,112,101] (JVal.num t) JFields.nil))))) (JFields.cons [105,101] (JVal.num id) JFields.nil)))
  | .letE id n t v b nd => (JVal.obj (JFields.cons [105,101] (JVal.num id) (JFields.cons [108,101,116,69] (JVal.obj (JFields.cons [98,111,100,121] (JVal.num b) (JFields.cons [110,97,109,101] (JVal.num n) (JFields.cons [110,111,110,100,101,112] (JVal.bool nd) (JFields.cons [116,121,112,101] (JVal.num t) (JFields.cons [118,97,108,117,101] (JVal.num v) JFields.nil)))))) JFields.nil)))
  | .proj id n i e => (JVal.obj (JFields.cons [105,101] (JVal.num id) (JFields.cons [112,114,111,106] (JVal.obj (JFields.cons [105,100,120] (JVal.num i) (JFields.cons [115,116,114,117,99,116] (JVal.num e) (JFields.cons [116,121,112,101,78,97,109,101] (JVal.num n) JFields.nil)))) JFields.nil)))
  | .natVal id v => (JVal.obj (JFields.cons [105,101] (JVal.num id) (JFields.cons [110,97,116,86,97,108] (JVal.str (decimal v)) JFields.nil)))
  | .strVal id s => (JVal.obj (JFields.cons [105,101] (JVal.num id) (JFields.cons [115,116,114,86,97,108] (JVal.str s) JFields.nil)))
  | .mdataEmpty id e => (JVal.obj (JFields.cons [105,101] (JVal.num id) (JFields.cons [109,100,97,116,97] (JVal.obj (JFields.cons [100,97,116,97] (JVal.obj JFields.nil) (JFields.cons [101,120,112,114] (JVal.num e) JFields.nil))) JFields.nil)))
  | .axiomR n t ls unsafeFlag => (JVal.obj (JFields.cons [97,120,105,111,109] (JVal.obj (JFields.cons [105,115,85,110,115,97,102,101] (JVal.bool unsafeFlag) (JFields.cons [108,101,118,101,108,80,97,114,97,109,115] (JVal.arr (nums ls)) (JFields.cons [110,97,109,101] (JVal.num n) (JFields.cons [116,121,112,101] (JVal.num t) JFields.nil))))) JFields.nil))
  | .defn n t v ls all h s => (JVal.obj (JFields.cons [100,101,102] (JVal.obj (JFields.cons [97,108,108] (JVal.arr (nums all)) (JFields.cons [104,105,110,116,115] (hint h) (JFields.cons [108,101,118,101,108,80,97,114,97,109,115] (JVal.arr (nums ls)) (JFields.cons [110,97,109,101] (JVal.num n) (JFields.cons [115,97,102,101,116,121] (safety s) (JFields.cons [116,121,112,101] (JVal.num t) (JFields.cons [118,97,108,117,101] (JVal.num v) JFields.nil)))))))) JFields.nil))
  | .thm n t v ls all => (JVal.obj (JFields.cons [116,104,109] (JVal.obj (JFields.cons [97,108,108] (JVal.arr (nums all)) (JFields.cons [108,101,118,101,108,80,97,114,97,109,115] (JVal.arr (nums ls)) (JFields.cons [110,97,109,101] (JVal.num n) (JFields.cons [116,121,112,101] (JVal.num t) (JFields.cons [118,97,108,117,101] (JVal.num v) JFields.nil)))))) JFields.nil))
  | .opaqueR n t v ls all u => (JVal.obj (JFields.cons [111,112,97,113,117,101] (JVal.obj (JFields.cons [97,108,108] (JVal.arr (nums all)) (JFields.cons [105,115,85,110,115,97,102,101] (JVal.bool u) (JFields.cons [108,101,118,101,108,80,97,114,97,109,115] (JVal.arr (nums ls)) (JFields.cons [110,97,109,101] (JVal.num n) (JFields.cons [116,121,112,101] (JVal.num t) (JFields.cons [118,97,108,117,101] (JVal.num v) JFields.nil))))))) JFields.nil))
  | .quot n t ls k => (JVal.obj (JFields.cons [113,117,111,116] (JVal.obj (JFields.cons [107,105,110,100] (quotKind k) (JFields.cons [108,101,118,101,108,80,97,114,97,109,115] (JVal.arr (nums ls)) (JFields.cons [110,97,109,101] (JVal.num n) (JFields.cons [116,121,112,101] (JVal.num t) JFields.nil))))) JFields.nil))
  | .inductiveR ctors recs types => (JVal.obj (JFields.cons [105,110,100,117,99,116,105,118,101] (JVal.obj (JFields.cons [99,116,111,114,115] (JVal.arr ctors) (JFields.cons [114,101,99,115] (JVal.arr recs) (JFields.cons [116,121,112,101,115] (JVal.arr types) JFields.nil)))) JFields.nil))

set_option maxHeartbeats 0 in
theorem Row.json_injective {a b : Row} (h : a.json=b.json) : a=b := by
  cases a <;> cases b <;> simp only [Row.json,JVal.obj.injEq,JFields.cons.injEq,JVal.num.injEq,JVal.str.injEq,JVal.bool.injEq,JVal.arr.injEq,JItems.cons.injEq] at h
  all_goals simp_all
  all_goals grind [nums_eq,binder_eq,safety_eq,quotKind_eq,hint_eq,decimal_injective]

theorem Row.byte_identity {a b : Row} (h : a.json.bytes=b.json.bytes) : a=b :=
  Row.json_injective (JVal.bytes_injective h)

#print axioms Row.byte_identity
end CanonicalJson

