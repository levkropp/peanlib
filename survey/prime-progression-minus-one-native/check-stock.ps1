param([string]$Lean="lean",[string]$BuildDir=(Join-Path ([IO.Path]::GetTempPath()) ("peanlib-progression-native-"+[Guid]::NewGuid().ToString("N"))))
$ErrorActionPreference='Stop';$old=$env:LEAN_PATH
if(Test-Path $BuildDir){throw "Choose a fresh build directory"}
New-Item -ItemType Directory $BuildDir|Out-Null;$BuildDir=(Resolve-Path $BuildDir).Path
$modules=@('GraphHost','FactorView','ProgressionGraph','Replay','CountReplay','ProgressionNative')
foreach($n in ($modules+@('FreshNative'))){Copy-Item (Join-Path $PSScriptRoot ("host/"+$n+'.lean')) (Join-Path $BuildDir ($n+'.lean'))}
$env:LEAN_PATH="$BuildDir;$old";$env:LEAN_SRC_PATH='';$env:LEAN_NUM_THREADS='2'
Push-Location $BuildDir
try { & $Lean --version;foreach($n in $modules){& $Lean --root=. -o ($n+'.olean') ($n+'.lean');if($LASTEXITCODE){throw "Stock compile failed $n"}};& $Lean FreshNative.lean;if($LASTEXITCODE){throw "FreshNative failed"}}finally{Pop-Location;$env:LEAN_PATH=$old}

