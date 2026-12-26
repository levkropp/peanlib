param([string]$Lean="lean",[string]$BuildDir=(Join-Path ([System.IO.Path]::GetTempPath()) ("peanlib-smooth-"+[Guid]::NewGuid().ToString("N"))))
$ErrorActionPreference='Stop'
$previousLeanPath=$env:LEAN_PATH
$evidence=Join-Path $PSScriptRoot "evidence/smooth-card-bound"
New-Item -ItemType Directory -Force $BuildDir | Out-Null
$BuildDir=(Resolve-Path $BuildDir).Path
$files=@('Replay','GraphHost','FactorView','FilterView','SubsetView','SmoothRange','SmoothExistingReplay','SmoothExistingExact','SmoothCardBound','SmoothCardBoundExact','FreshSmoothCardBound')
foreach($name in $files) { Copy-Item (Join-Path $evidence ($name+'.lean')) (Join-Path $BuildDir ($name+'.lean')) }
$env:LEAN_PATH="$BuildDir;$previousLeanPath"
Push-Location $BuildDir
try {
  & $Lean --version
  foreach($name in $files[0..9]){
    & $Lean -o ($name+'.olean') ($name+'.lean')
    if($LASTEXITCODE -ne 0){throw "Stock build failed: $name"}
  }
  & $Lean FreshSmoothCardBound.lean
  if($LASTEXITCODE -ne 0){throw "Fresh raw source gate failed"}
} finally { Pop-Location; $env:LEAN_PATH=$previousLeanPath }
