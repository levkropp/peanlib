param([string]$Lean="lean",[string]$BuildDir=(Join-Path ([IO.Path]::GetTempPath()) ("peanlib-prime-divergence-"+[Guid]::NewGuid().ToString("N"))))
$ErrorActionPreference='Stop'
$old=$env:LEAN_PATH
if(Test-Path $BuildDir){throw "Use a fresh build directory"}
New-Item -ItemType Directory $BuildDir | Out-Null
$BuildDir=(Resolve-Path $BuildDir).Path
$mods=@('Replay','GraphHost','FactorView','FilterView','SubsetView','RoughReciprocalFullGraph','RoughReciprocalFullNative','RoughReciprocalFullSemantic','DivergenceEquivalence','DivergenceReplay','DivergenceSemantic')
foreach($n in $mods){Copy-Item (Join-Path $PSScriptRoot ("host/"+$n+'.lean')) (Join-Path $BuildDir ($n+'.lean'))}
foreach($n in @('RawTypeAudit','FreshSemantic')){Copy-Item (Join-Path $PSScriptRoot ($n+'.lean')) (Join-Path $BuildDir ($n+'.lean'))}
$original=(Join-Path $PSScriptRoot 'Replay.lean')
$env:LEAN_PATH="$BuildDir;$old"
$env:LEAN_SRC_PATH=''
$env:LEAN_NUM_THREADS='2'
Push-Location $BuildDir
try {
 & $Lean --version
 foreach($n in $mods){& $Lean --root=. -o ($n+'.olean') ($n+'.lean'); if($LASTEXITCODE){throw "Stock compile failed $n"}}
 foreach($n in @('RawTypeAudit','FreshSemantic')) { & $Lean ($n+'.lean'); if($LASTEXITCODE){throw "Stock audit failed $n"}}
} finally {Pop-Location;$env:LEAN_PATH=$old}

