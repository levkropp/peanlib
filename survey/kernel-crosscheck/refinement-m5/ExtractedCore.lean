import CoreTyping
namespace CoreTyping
def checkArg (api : API) (a d : V) : Option Bool := do
  let atype ← api.checkV a
  if atype == d then some true
  else if !api.eagerArg a then api.defEq api.eagerMode atype d
  else api.defEq true atype d

-- Suffix after check_app_shown selects either head or cached prefix.
-- 'keep' represents key/keep_check success on the intermediate prefix,
-- and has no effect on representation in this immutable abstraction.
def appSuffix (api : API) (keep : V → Option Unit) :
    V → List V → Option V
  | ft, [] => some ft
  | ft, a::rest => do
    let p ← api.ensurePi ft
    let d ← api.dom p
    if !(← checkArg api a d) then none else do
      let ft' ← api.inst p a
      if !rest.isEmpty then
        let _ ← keep ft'
        appSuffix api keep ft' rest
      else appSuffix api keep ft' rest

-- Part construction is exact left-associative mk_app. The proof binds represented terms.
def partsBuild (mkApp : V → V → V) : V → List V → List V
  | h, [] => [h]
  | h, a::rest => h :: partsBuild mkApp (mkApp h a) rest

-- Actual longest-prior-prefix scan: decrement from args.len, test indices > 0.
-- Option distinguishes a key/row error from a successful scan with no hit.
def findPrior (parts : List V) (key : V → Option V) (cached : V → Option V) :
    Nat → Option (Option (Nat × V))
  | 0 | 1 => some none
  | n+2 => do
    let p ← parts[n+1]?
    let k ← key p
    match cached k with
    | some t => some (some (n+1,t))
    | none => findPrior parts key cached (n+1)

def shownApp (api : API) (mkApp : V → V → V) (key : V → Option V)
    (cached : V → Option V) (keep : V → Option Unit)
    (h : V) (args : List V) : Option V := do
  let hit ← findPrior (partsBuild mkApp h args) key cached args.length
  match hit with
  | none =>
    let ft ← api.checkV h
    appSuffix api keep ft args
  | some (i,ft) =>
    appSuffix api keep ft (args.drop i)

-- Real ensure_pi returns an existing Pi/PiTyped handle, or WHNF and tests tag.
def ensurePiBranch (isPi : V → Bool) (whnf : V → Option V) (t : V) :
    Option V := do
  if isPi t then some t
  else
    let w ← whnf t
    if isPi w then some w else none

-- Actual dom: direct n.d for Pi/PiTyped, other term binder eval in fallback.
def domBranch (isPi : V → Bool) (fieldD : V → V) (evalOther : V → Option V)
    (p : V) : Option V :=
  if isPi p then some (fieldD p) else evalOther p

-- Normal check_app_v, specialized to a singleton application spine (len=1)
-- and shown()=false. Neither inner chain can take its continuation branch.
-- Helper names expose the actual state transitions instead of assuming inst.
structure FastAPI where
  api : API
  tagPi : V → Bool
  replaceDomainEmpty : V → Option V
  bindReplaceBody : V → V → Option V
  closureDomain : V → V
  readAndPushEvalBody : V → V → Option V

def fastSingle (f : FastAPI) (h a : V) : Option V := do
  let ft ← f.api.checkV h
  let p ← f.api.ensurePi ft
  if !f.tagPi p then do
    let d ← f.replaceDomainEmpty p
    if !(← checkArg f.api a d) then none else f.bindReplaceBody p a
  else
    if !(← checkArg f.api a (f.closureDomain p)) then none
    else f.readAndPushEvalBody p a

-- Actual local_type obtains immutable entry by node a; out-of-bounds modeled none.
def localBranch (ts : List (Option V)) (i : Nat) : Option V := do
  let t ← ts[i]?
  t

-- Actual Sort dispatch, with abstract level-ID operations.
def sortBranch (valid : V → Option Unit) (succ : V → V) (mkSort : V → V)
    (l : V) : Option V := do
  let _ ← valid l
  return mkSort (succ l)

-- Actual Const dispatch invokes const_use before const_type; monomorphic specialization.
def constBranch (useConst : V → Option Unit) (cached : V → Option V)
    (evalType : V → Option V) (c : V) : Option V := do
  let _ ← useConst c
  match cached c with
  | some t => some t
  | none => evalType c
end CoreTyping
