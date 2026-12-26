param([string]$Lean="lean",[string]$BuildDir=(Join-Path ([IO.Path]::GetTempPath()) ("peanlib-half-graph-"+[Guid]::NewGuid().ToString("N"))))
$ErrorActionPreference='Stop'
$old=$env:LEAN_PATH
New-Item -ItemType Directory -Force $BuildDir|Out-Null
$BuildDir=(Resolve-Path $BuildDir).Path
$modules=@('Replay','GraphHost','FactorView','FilterView','SubsetView','SmoothRange','RoughReciprocalFullGraph','RoughReciprocalFullNative','RoughReciprocalFullSemantic','HalfReciprocalFullGraph','HalfGraphDecomp','HalfEnumNative','HalfMaskNative','HalfReciprocalFullNative','HalfReciprocalFullSemantic')
foreach($n in ($modules+@('RawTypeAudit','FreshSemantic'))){Copy-Item (Join-Path $PSScriptRoot ($n+'.lean')) (Join-Path $BuildDir ($n+'.lean'))}
$env:LEAN_PATH="$BuildDir;$old"
Push-Location $BuildDir
try {
 & $Lean --version
 foreach($n in $modules){& $Lean -o ($n+'.olean') ($n+'.lean');if($LASTEXITCODE){throw "Stock build failed: $n"}}
 foreach($n in @('RawTypeAudit','FreshSemantic')){& $Lean ($n+'.lean');if($LASTEXITCODE){throw "Raw audit failed: $n"}}
} finally {Pop-Location;$env:LEAN_PATH=$old}
