param([Parameter(Mandatory=$true)][string]$MathlibWorkspace)
$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot
$mathlib=Join-Path $MathlibWorkspace '.lake/packages/mathlib'
if((git -C $mathlib rev-parse HEAD).Trim() -ne '0df444a360eaa60ab8c11dca51a86af692955474'){throw 'Wrong pinned Mathlib revision'}
if((lean --version) -notmatch '4\.33\.1'){throw 'Wrong stock Lean version'}
$meta=Get-Content -Raw semantic-evidence.json|ConvertFrom-Json
foreach($p in $meta.file_sha256.PSObject.Properties){
  if((Get-FileHash -LiteralPath (Join-Path $PSScriptRoot $p.Name) -Algorithm SHA256).Hash.ToLowerInvariant() -ne $p.Value){throw "Hash mismatch: $($p.Name)"}
}
$paths=((Get-ChildItem (Join-Path $MathlibWorkspace '.lake/packages') -Directory|%{Join-Path $_.FullName '.lake/build/lib/lean'}|?{Test-Path $_}) -join [IO.Path]::PathSeparator)
$env:LEAN_PATH=''
$env:LEAN_SRC_PATH=''
lean --root=. -o Replay.olean Replay.lean
if($LASTEXITCODE -ne 0){throw 'Standalone PA replay failed'}
$env:LEAN_PATH=$paths
lean RawTypeAudit.lean
if($LASTEXITCODE -ne 0){throw 'Independent raw source audit failed'}
$env:LEAN_PATH=$PSScriptRoot+[IO.Path]::PathSeparator+$paths
foreach($module in @('FinTableBase','FinXorNumGraph','FinCycleRangeClean','FinCycleRangeExact','FinCycleIntervalClean','FinCycleIntervalExact','FinCycleOrbitClean','FinCycleOrbitExact','FinRotateOrbitExact','FinRotateSupportSemantic')){
  lean --root=. -o "$module.olean" "$module.lean"
  if($LASTEXITCODE -ne 0){throw "Native source proof failed: $module"}
}
lean FreshSemantic.lean
if($LASTEXITCODE -ne 0){throw 'Fresh whole raw iff kernel gate failed'}
