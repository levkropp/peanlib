from pathlib import Path
import sys
old='  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"'
new='''  let mut queue := #[proof]
  let mut visited : Std.HashSet Name := {}
  let mut exportReached := false
  while queue.size > 0 do
    let name := queue.back!
    queue := queue.pop
    if visited.contains name then continue
    visited := visited.insert name
    if name == source then throwError "original source is a transitive dependency"
    if name == `Replay.exportedNegative then exportReached := true
    if let some decl := env.find? name then
      queue := queue ++ decl.type.getUsedConstants
      if let some val := decl.value? (allowOpaque := true) then
        queue := queue ++ val.getUsedConstants
  unless exportReached do throwError "transitive checked PA export missing"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "direct negative PA export missing"
  logInfo m!"opaque-inclusive transitive dependency audit: source absent; PA export reached; visited {visited.size}"'''
for pat in sys.argv[1:]:
 p=Path(pat)
 for f in p.glob('*Fresh*.lean'):
  s=f.read_text(); n=s.count(old)
  if n:f.write_text(s.replace(old,new)); print(f,n)
