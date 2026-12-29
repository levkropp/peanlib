param([string]$Lean="lean",[string]$BuildDir=(Join-Path ([IO.Path]::GetTempPath()) ("peanlib-padic-multiplicity-"+[Guid]::NewGuid().ToString("N"))))
$ErrorActionPreference='Stop';$old=$env:LEAN_PATH
if(Test-Path $BuildDir){throw "Choose a fresh build directory"}
New-Item -ItemType Directory $BuildDir|Out-Null;$BuildDir=(Resolve-Path $BuildDir).Path
$modules=@('Replay','MultReplay','GatewayCompare','MultiplicityBridge','MultiplicityNative')
foreach($n in $modules){Copy-Item (Join-Path $PSScriptRoot ("../host/"+$n+'.lean')) (Join-Path $BuildDir ($n+'.lean'))}
foreach($n in @('RawTypeAudit','FreshSemantic','ExactProbe')){Copy-Item (Join-Path $PSScriptRoot ($n+'.lean')) (Join-Path $BuildDir ($n+'.lean'))}
$env:LEAN_PATH="$BuildDir";$env:LEAN_SRC_PATH='';$env:LEAN_NUM_THREADS='2'
Push-Location $BuildDir
try {
 & $Lean --version
 foreach($n in $modules[0..2]){& $Lean --root=. -o ($n+'.olean') ($n+'.lean');if($LASTEXITCODE){throw "Stock-only compile failed $n"}}
 $env:LEAN_PATH="$BuildDir;$old"
 foreach($n in $modules[3..4]){& $Lean --root=. -o ($n+'.olean') ($n+'.lean');if($LASTEXITCODE){throw "Pinned Mathlib compile failed $n"}}
 foreach($n in @('RawTypeAudit','FreshSemantic','ExactProbe')){& $Lean ($n+'.lean');if($LASTEXITCODE){throw "Stock audit failed $n"}}
} finally {Pop-Location;$env:LEAN_PATH=$old}

