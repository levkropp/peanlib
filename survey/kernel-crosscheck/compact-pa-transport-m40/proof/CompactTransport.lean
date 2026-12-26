import BoundPA
open Lean WholeSource StockSource
namespace CompactTransport
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false

def args (j : Json) : Except String (List Json) := (·.toList) <$> j.getArr?
def nat := Json.getNat?
def str := Json.getStr?
def bool := Json.getBool?
def list (f : Json → Except String α) (j : Json) : Except String (List α) := do
 let xs ← args j
 xs.mapM f
def opt (f : Json → Except String α) (j : Json) : Except String (Option α) :=
 match j with
 | .null=>pure none
 | _=>some <$> f j
def pair (f : Json → Except String α) (g : Json → Except String β) (j : Json) : Except String (α×β) := do
 let [x,y] ← args j | throw "bad pair arity"
 return (←f x,←g y)

inductive Part where | text (s : String) | number (n : Nat)
def parts : Name → List Part
 | .anonymous=>[]
 | .str p s=>parts p ++ [.text s]
 | .num p n=>parts p ++ [.number n]
def fromParts (base : Name) : List Part → Name
 | []=>base
 | .text s::ps=>fromParts (.str base s) ps
 | .number n::ps=>fromParts (.num base n) ps
theorem fromParts_append (base : Name) (xs ys : List Part) :
 fromParts base (xs++ys)=fromParts (fromParts base xs) ys := by
 induction xs generalizing base with
 | nil=>rfl
 | cons x xs ih=>cases x <;> exact ih _
theorem name_roundtrip (n : Name) : fromParts .anonymous (parts n)=n := by
 induction n with
 | anonymous=>rfl
 | str p s ih=>change fromParts .anonymous (parts p++[.text s])=.str p s;rw [fromParts_append,ih];rfl
 | num p n ih=>change fromParts .anonymous (parts p++[.number n])=.num p n;rw [fromParts_append,ih];rfl
def part (j : Json) : Except String Part :=
 match j with
 | .str s=>pure (.text s)
 | .num _=>Part.number <$> nat j
 | _=>throw "invalid structured name component"
def name (j : Json) : Except String Name :=
 fromParts .anonymous <$> list part j

partial def level (j : Json) : Except String Level := do
 match ← args j with
 | [.str "zero"]=>pure .zero
 | [.str "succ",x]=>Level.succ <$> level x
 | [.str "max",x,y]=>return .max (←level x) (←level y)
 | [.str "imax",x,y]=>return .imax (←level x) (←level y)
 | [.str "param",n]=>Level.param <$> name n
 | _=>throw "invalid level constructor or arity"
def binder (j : Json) : Except String BinderInfo := do
 match ← str j with
 | "default"=>pure .default
 | "implicit"=>pure .implicit
 | "strictImplicit"=>pure .strictImplicit
 | "instImplicit"=>pure .instImplicit
 | _=>throw "bad binder information"
def termNode (j : Json) : Except String StockSource.Node := do
 match ← args j with
 | [.str "bvar",i]=>StockSource.Node.bvar <$> nat i
 | [.str "sort",l]=>StockSource.Node.sort <$> level l
 | [.str "const",n,ls]=>return .const (←name n) (←list level ls)
 | [.str "nat",n]=>StockSource.Node.nat <$> nat n
 | [.str "app",f,a]=>return .app (←nat f) (←nat a)
 | [.str "lam",n,A,b,bi]=>return .lam (←name n) (←nat A) (←nat b) (←binder bi)
 | [.str "pi",n,A,b,bi]=>return .pi (←name n) (←nat A) (←nat b) (←binder bi)
 | [.str "proj",n,i,v]=>return .proj (←name n) (←nat i) (←nat v)
 | _=>throw "bad raw source Expr tag/arity"
def termRow (j : Json) : Except String ExprRow := do
 let [i,n] ← args j | throw "bad source row"
 return ⟨←nat i,←termNode n⟩
def slots (j : Json) := list (opt nat) j
def envNode (j : Json) : Except String EnvArena.Node := do
 match ← args j with
 | [.str "empty"]=>pure .empty
 | [.str "run",first,base,len]=>return .run (←slots first) (←nat base) (←nat len)
 | [.str "dense",first,tail,len,skip]=>return .dense (←slots first) (←nat tail) (←nat len) (←opt (pair nat nat) skip)
 | [.str "sparse",mask,values,len]=>return .sparse (←list bool mask) (←list nat values) (←nat len)
 | _=>throw "bad native environment tag/arity"
def envRow (j : Json) : Except String EnvArena.Row := do
 let [id,raw,node,observed] ← args j | throw "bad env row"
 return ⟨←nat id,←nat raw,←envNode node,←slots observed⟩
def valNode (j : Json) : Except String StockSource.Value := do
 match ← args j with
 | [.str "const",n,ls]=>return .const (←name n) (←list level ls)
 | [.str "sort",l]=>StockSource.Value.sort <$> level l
 | [.str "nat",n]=>StockSource.Value.nat <$> nat n
 | [.str "app",h,a]=>return .app (←nat h) (←list nat a)
 | [.str "closure",isPi,s,e,u]=>return .closure (←bool isPi) (←nat s) (←nat e) (←nat u)
 | [.str "proj",n,i,v]=>return .proj (←name n) (←nat i) (←nat v)
 | _=>throw "bad native runtime value tag/arity"
def valRow (j : Json) : Except String ValueRow := do
 let [i,n] ← args j | throw "bad value row"
 return ⟨←nat i,←valNode n⟩
def subRow (j : Json) : Except String (Nat×(List Name×List Level)) :=
 pair nat (pair (list name) (list level)) j
def mode (j : Json) : Except String Mode := do
 match ← str j with
 | "T"=>pure .T
 | "A"=>pure .A
 | "E"=>pure .E
 | "C"=>pure .C
 | _=>throw "bad frame mode"
def frameRow (j : Json) : Except String Frame := do
 let [i,p,m,l,r,res,act,cs,mark,memo,scope,locals] ← args j | throw "bad frame row arity"
 return ⟨←nat i,←nat p,←mode m,←nat l,←nat r,←nat res,←nat act,←list nat cs,←str mark,
   ←opt nat memo,←nat scope,←list (pair nat nat) locals⟩
def target (j : Json) : Except String Target := do
 let [n,ty,pv,t,v,s,inf,h,x] ← args j | throw "bad target row"
 return ⟨←name n,←nat ty,←nat pv,←nat t,←nat v,←nat s,←nat inf,←nat h,←nat x⟩
structure Packet where
 wire : String
 trace : String
 data : Data
def decode (j : Json) : Except String Packet := do
 let [.str "peanis/native-bound-v1",wire,trace,ts,es,vs,ss,fs,t,cs] ← args j | throw "wrong compact transport schema/arity"
 return ⟨←str wire,←str trace,⟨←list termRow ts,←list envRow es,←list valRow vs,
   ←list subRow ss,←list frameRow fs,←target t,←list (pair nat (list nat)) cs⟩⟩
def pin (wire trace : String) (pkt : Packet) : Option Data :=
 if decide (pkt.wire=wire ∧ pkt.trace=trace) then some pkt.data else none
theorem pin_sound {wire trace pkt d} (h:pin wire trace pkt=some d) :
 pkt.wire=wire ∧ pkt.trace=trace ∧ d=pkt.data := by
 unfold pin at h
 split at h
 · rename_i hguard
   have hg : pkt.wire=wire ∧ pkt.trace=trace := of_decide_eq_true hguard
   cases h
   exact ⟨hg.1,hg.2,rfl⟩
 · cases h
def decodePinned (wire trace bytes : String) : Except String Data := do
 let packet ← decode (←Json.parse bytes)
 match pin wire trace packet with
 | none=>throw "wrong independently expected native wire/trace identity"
 | some d=>pure d

-- Canonical row re-encoder: tests compare identical canonical bytes for
-- the imported original elaborated M37 data and the runtime-decoded data.
def arr (xs : List Json) := Json.arr xs.toArray
def jlist (f : α→Json) (xs : List α) := arr (xs.map f)
def jopt (f : α→Json) : Option α→Json | none=>.null | some x=>f x
def jpair (f : α→Json) (g : β→Json) (x : α×β) := arr [f x.1,g x.2]
def jname (n : Name) : Json := jlist (fun | .text s=>Json.str s | .number n=>toJson n) (parts n)
def jlevel : Level→Json
 | .zero=>arr [toJson "zero"]
 | .succ x=>arr [toJson "succ",jlevel x]
 | .max x y=>arr [toJson "max",jlevel x,jlevel y]
 | .imax x y=>arr [toJson "imax",jlevel x,jlevel y]
 | .param n=>arr [toJson "param",jname n]
 | .mvar _=>arr [toJson "unsupported-mvar"]
def jbinder : BinderInfo→Json
 | .default=>toJson "default"
 | .implicit=>toJson "implicit"
 | .strictImplicit=>toJson "strictImplicit"
 | .instImplicit=>toJson "instImplicit"
def jterm : StockSource.Node→Json
 | .bvar i=>arr [toJson "bvar",toJson i]
 | .sort l=>arr [toJson "sort",jlevel l]
 | .const n ls=>arr [toJson "const",jname n,jlist jlevel ls]
 | .nat i=>arr [toJson "nat",toJson i]
 | .app f a=>arr [toJson "app",toJson f,toJson a]
 | .lam n A b bi=>arr [toJson "lam",jname n,toJson A,toJson b,jbinder bi]
 | .pi n A b bi=>arr [toJson "pi",jname n,toJson A,toJson b,jbinder bi]
 | .proj n i v=>arr [toJson "proj",jname n,toJson i,toJson v]
 | .letE ..=>arr [toJson "unsupported-let"]
def jtermRow (r : ExprRow) := arr [toJson r.id,jterm r.node]
def jslots (s : RawEnv.RawSlots) := jlist (jopt toJson) s
def jenv : EnvArena.Node→Json
 | .empty=>arr [toJson "empty"]
 | .run f b l=>arr [toJson "run",jslots f,toJson b,toJson l]
 | .dense f t l s=>arr [toJson "dense",jslots f,toJson t,toJson l,jopt (jpair toJson toJson) s]
 | .sparse m v l=>arr [toJson "sparse",jlist toJson m,jlist toJson v,toJson l]
def jenvRow (r : EnvArena.Row) := arr [toJson r.id,toJson r.rawId,jenv r.node,jslots r.observed]
def jval : StockSource.Value→Json
 | .const n ls=>arr [toJson "const",jname n,jlist jlevel ls]
 | .sort l=>arr [toJson "sort",jlevel l]
 | .nat n=>arr [toJson "nat",toJson n]
 | .app h a=>arr [toJson "app",toJson h,jlist toJson a]
 | .closure i s e u=>arr [toJson "closure",toJson i,toJson s,toJson e,toJson u]
 | .proj n i v=>arr [toJson "proj",jname n,toJson i,toJson v]
def jvalRow (r : ValueRow) := arr [toJson r.raw,jval r.node]
def jsub (x : Nat×(List Name×List Level)) : Json := jpair toJson (jpair (jlist jname) (jlist jlevel)) x
def jmode : Mode→Json | .T=>toJson "T" | .A=>toJson "A" | .E=>toJson "E" | .C=>toJson "C"
def jframe (f : Frame) := arr [toJson f.id,toJson f.parent,jmode f.mode,toJson f.left,toJson f.right,
 toJson f.result,toJson f.actualType,jlist toJson f.children,toJson f.marker,jopt toJson f.memo,
 toJson f.scope,jlist (jpair toJson toJson) f.locals]
def jtarget (t : Target) := arr [jname t.name,toJson t.typeExpr,toJson t.valueExpr,toJson t.typeVal,toJson t.valueVal,
 toJson t.typeSort,toJson t.inferred,toJson t.headerId,toJson t.valueId]
def jdata (wire trace : String) (d : Data) : Json :=
 arr [toJson "peanis/native-bound-v1",toJson wire,toJson trace,jlist jtermRow d.terms,jlist jenvRow d.envs,
 jlist jvalRow d.values,jlist jsub d.subs,jlist jframe d.frames,jtarget d.target,
 jlist (jpair toJson (jlist toJson)) d.contexts]

#print axioms name_roundtrip
#print axioms pin_sound
end CompactTransport
