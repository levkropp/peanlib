param([string]$Lean="lean",[string]$BuildDir=(Join-Path ([IO.Path]::GetTempPath()) ("peanlib-divisor-fold-"+[Guid]::NewGuid().ToString("N"))))
$ErrorActionPreference='Stop'
$old=$env:LEAN_PATH
$evidence=Join-Path $PSScriptRoot 'evidence/antidiagonal-divisor-fold'
New-Item -ItemType Directory -Force $BuildDir|Out-Null
$BuildDir=(Resolve-Path $BuildDir).Path
$modules=@('Replay','GraphHost','FactorView','FilterView','SmoothRange','PrimeDivisorFold','PrimePowerDivisorFold','AntidiagonalDivisorFold','AntidiagonalDivisorFoldExact')
$fresh=@('Fresh_exactAntiProd','Fresh_exactAntiSwapProd','Fresh_exactAntiSum','Fresh_exactAntiSwapSum','Fresh_exactQuotProd','Fresh_exactQuotSum')
foreach($name in ($modules+$fresh)){Copy-Item (Join-Path $evidence ($name+'.lean')) (Join-Path $BuildDir ($name+'.lean'))}
$env:LEAN_PATH="$BuildDir;$old"
Push-Location $BuildDir
try {
 & $Lean --version
 foreach($name in $modules){& $Lean -o ($name+'.olean') ($name+'.lean');if($LASTEXITCODE){throw "Stock build failed: $name"}}
 foreach($name in $fresh){& $Lean ($name+'.lean');if($LASTEXITCODE){throw "Raw source gate failed: $name"}}
} finally {Pop-Location;$env:LEAN_PATH=$old}


