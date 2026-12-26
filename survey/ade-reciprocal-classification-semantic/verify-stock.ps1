param([Parameter(Mandatory=$true)][string]$MathlibWorkspace)
$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot
$mathlib=Join-Path $MathlibWorkspace '.lake/packages/mathlib'
$pin=(git -C $mathlib rev-parse HEAD).Trim()
if($LASTEXITCODE -ne 0 -or $pin -ne '0df444a360eaa60ab8c11dca51a86af692955474'){throw "Wrong Mathlib revision: $pin"}
$lean=(lean --version)
if($LASTEXITCODE -ne 0 -or $lean -notmatch '4\.33\.1'){throw "Wrong stock Lean version: $lean"}
$meta=Get-Content -Raw semantic-evidence.json|ConvertFrom-Json
foreach($p in $meta.file_sha256.PSObject.Properties){$hash=(Get-FileHash -LiteralPath (Join-Path $PSScriptRoot $p.Name) -Algorithm SHA256).Hash.ToLowerInvariant();if($hash -ne $p.Value){throw "Hash mismatch: $($p.Name)"}}
Push-Location $MathlibWorkspace
$paths=lake env node -p 'process.env.LEAN_PATH'
Pop-Location
$env:LEAN_PATH=''
$env:LEAN_SRC_PATH=''
lean --root=. -o Replay.olean Replay.lean
if($LASTEXITCODE -ne 0){throw 'Standalone PA replay rejected'}
$env:LEAN_PATH=$PSScriptRoot+[IO.Path]::PathSeparator+$paths
lean RawTypeAudit.lean
if($LASTEXITCODE -ne 0){throw 'Raw original source audit failed'}
foreach($module in @('ADEClassSemantic','ADEMultisetBridge','ADEOriginalEquiv')){lean --root=. -o "$module.olean" "$module.lean";if($LASTEXITCODE -ne 0){throw "Host module rejected: $module"}}
lean FreshSemantic.lean
if($LASTEXITCODE -ne 0){throw 'Fresh raw semantic equivalence rejected'}
