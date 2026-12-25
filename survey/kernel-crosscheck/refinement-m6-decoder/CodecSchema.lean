import Lean
namespace DecoderBinding

/-- Typed canonical NDJSON record tokens, *after* lexical JSON rendering/parsing.
This is the source-linked writer's semantic field schema, not a proof about
the JSON byte lexer. Each constructor, field position and list boundary is
represented explicitly. Numeric text must be canonical and strings interpreted
as exact content (not a hash or pretty-printed Lean name). -/
inductive WireRow where
  | metadata (version hash : String)
  | nameStr (id pre : Nat) (text : String)
  | nameNum (id pre value : Nat)
  | levelSucc (id a : Nat)
  | levelMax (id a b : Nat)
  | levelIMax (id a b : Nat)
  | levelParam (id name : Nat)
  | bvar (id index : Nat)
  | sort (id level : Nat)
  | constant (id name : Nat) (levels : List Nat)
  | app (id fn arg : Nat)
  | lam (id name ty body binderInfo : Nat)
  | pi (id name ty body binderInfo : Nat)
  | letE (id name ty value body : Nat) (nondep : Bool)
  | proj (id name field struct : Nat)
  | nat (id value : Nat)
  | mdataEmpty (id expr : Nat)
  | declRow (kind : Nat) (names roots counts : List Nat)
      (flags : List Bool) (nested : List (List Nat))
  deriving DecidableEq, Repr

inductive WireTag where
  | metadata | nameStr | nameNum | levelSucc | levelMax | levelIMax | levelParam
  | bvar | sort | constant | app | lam | pi | letE | proj | nat | mdataEmpty | declRow
  deriving DecidableEq, Repr

structure Tokens where
  tag : WireTag
  scalars : List Nat
  texts : List String
  arrays : List (List Nat)
  flags : List Bool
  deriving DecidableEq, Repr

def wireEncode : WireRow → Tokens
  | .metadata v h => ⟨.metadata,[],[v,h],[],[]⟩
  | .nameStr i p s => ⟨.nameStr,[i,p],[s],[],[]⟩
  | .nameNum i p n => ⟨.nameNum,[i,p,n],[],[],[]⟩
  | .levelSucc i a => ⟨.levelSucc,[i,a],[],[],[]⟩
  | .levelMax i a b => ⟨.levelMax,[i,a,b],[],[],[]⟩
  | .levelIMax i a b => ⟨.levelIMax,[i,a,b],[],[],[]⟩
  | .levelParam i n => ⟨.levelParam,[i,n],[],[],[]⟩
  | .bvar i n => ⟨.bvar,[i,n],[],[],[]⟩
  | .sort i l => ⟨.sort,[i,l],[],[],[]⟩
  | .constant i n us => ⟨.constant,[i,n],[],[us],[]⟩
  | .app i f a => ⟨.app,[i,f,a],[],[],[]⟩
  | .lam i n t b bi => ⟨.lam,[i,n,t,b,bi],[],[],[]⟩
  | .pi i n t b bi => ⟨.pi,[i,n,t,b,bi],[],[],[]⟩
  | .letE i n t v b nd => ⟨.letE,[i,n,t,v,b],[],[],[nd]⟩
  | .proj i n k s => ⟨.proj,[i,n,k,s],[],[],[]⟩
  | .nat i n => ⟨.nat,[i,n],[],[],[]⟩
  | .mdataEmpty i e => ⟨.mdataEmpty,[i,e],[],[],[]⟩
  | .declRow k ns rs cs fs xs => ⟨.declRow,[k],[],ns::rs::cs::xs,fs⟩

def wireDecode : Tokens → Option WireRow
  | ⟨.metadata,[],[v,h],[],[]⟩ => some (.metadata v h)
  | ⟨.nameStr,[i,p],[s],[],[]⟩ => some (.nameStr i p s)
  | ⟨.nameNum,[i,p,n],[],[],[]⟩ => some (.nameNum i p n)
  | ⟨.levelSucc,[i,a],[],[],[]⟩ => some (.levelSucc i a)
  | ⟨.levelMax,[i,a,b],[],[],[]⟩ => some (.levelMax i a b)
  | ⟨.levelIMax,[i,a,b],[],[],[]⟩ => some (.levelIMax i a b)
  | ⟨.levelParam,[i,n],[],[],[]⟩ => some (.levelParam i n)
  | ⟨.bvar,[i,n],[],[],[]⟩ => some (.bvar i n)
  | ⟨.sort,[i,l],[],[],[]⟩ => some (.sort i l)
  | ⟨.constant,[i,n],[],[us],[]⟩ => some (.constant i n us)
  | ⟨.app,[i,f,a],[],[],[]⟩ => some (.app i f a)
  | ⟨.lam,[i,n,t,b,bi],[],[],[]⟩ => some (.lam i n t b bi)
  | ⟨.pi,[i,n,t,b,bi],[],[],[]⟩ => some (.pi i n t b bi)
  | ⟨.letE,[i,n,t,v,b],[],[],[nd]⟩ => some (.letE i n t v b nd)
  | ⟨.proj,[i,n,k,s],[],[],[]⟩ => some (.proj i n k s)
  | ⟨.nat,[i,n],[],[],[]⟩ => some (.nat i n)
  | ⟨.mdataEmpty,[i,e],[],[],[]⟩ => some (.mdataEmpty i e)
  | ⟨.declRow,[k],[],ns::rs::cs::xs,fs⟩ => some (.declRow k ns rs cs fs xs)
  | _ => none

theorem wire_decode_encode (r : WireRow) : wireDecode (wireEncode r) = some r := by
  cases r <;> rfl

theorem wire_schema_injective {r s : WireRow} (h : wireEncode r = wireEncode s) : r = s := by
  have e := congrArg wireDecode h
  simpa only [wire_decode_encode,Option.some.injEq] using e

/-- The actual Rust byte readback check proves equality of encoded rows.
Given canonical rendering's remaining lexical injectivity, it identifies
the exact typed row including tag, order, IDs, payload and metadata. -/
theorem byte_reencode_identity
    (render : Tokens → List UInt8)
    (lexicallyInjective : ∀ a b, render a = render b → a = b)
    {intended actual : WireRow}
    (check : render (wireEncode actual) = render (wireEncode intended)) :
    actual = intended :=
  wire_schema_injective (lexicallyInjective _ _ check)

theorem byte_stream_identity
    (render : Tokens → List UInt8)
    (lexicallyInjective : ∀ a b, render a = render b → a = b)
    {source actual : List WireRow}
    (h : actual.map (fun r => render (wireEncode r)) =
      source.map (fun r => render (wireEncode r))) :
    actual = source := by
  induction actual generalizing source with
  | nil => cases source <;> simp_all
  | cons r rs ih =>
    cases source with
    | nil => simp at h
    | cons s ss =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [byte_reencode_identity render lexicallyInjective h.1, ih h.2]

#print axioms wire_decode_encode
#print axioms wire_schema_injective
#print axioms byte_reencode_identity
#print axioms byte_stream_identity
end DecoderBinding

