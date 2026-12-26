param([Parameter(Mandatory=$true)][string]$MathlibProject,[string]$Lean='lean',[string]$Scratch='.work/siegel-stock-recheck',[int]$MaxMB=4096)
$ErrorActionPreference='Stop'
$repo=(Get-Location).Path
$base='survey/siegel-lemma-semantic'
$indexPath="$base/composed/component-index.json"
$index=Get-Content -LiteralPath $indexPath -Raw | ConvertFrom-Json
$scratch=(New-Item -ItemType Directory -Force $Scratch).FullName
function Install-Checked([string]$Path,[string]$Expected,[string]$Module){
 $actual=(Get-FileHash -Algorithm SHA256 -LiteralPath $Path).Hash.ToLower()
 if($actual -ne $Expected){throw "Changed source $Path"}
 $dst=Join-Path $scratch "$Module.lean";Copy-Item -LiteralPath $Path -Destination $dst -Force
}
function Compile([string]$Module){
 $fp=Join-Path $scratch "$Module.lean";$op=Join-Path $scratch "$Module.olean";$lg=Join-Path $scratch "$Module.log"
 & $Lean -M $MaxMB -o $op $fp > $lg 2>&1
 if($LASTEXITCODE -ne 0){Get-Content $lg -Tail 30;throw "Stock compile failed $Module"}
 Get-Content $lg -Tail 8
}
$anchor=$index.PSObject.Properties | Where-Object {$_.Value.replay_path -eq $_.Value.linked_path}
if(@($anchor).Count -ne 1){throw 'No unique checked anchor'}
Install-Checked $anchor.Value.replay_path $anchor.Value.replay_sha256 'Replay'
$env:LEAN_PATH=$scratch
Compile 'Replay'
$preludePath="$base/composed/composition-prelude.json"
if(Test-Path -LiteralPath $preludePath){$prelude=Get-Content -LiteralPath $preludePath -Raw | ConvertFrom-Json;Install-Checked $prelude.legacyBlock.path $prelude.legacyBlock.sha256 'LegacyBlockSupport';Compile 'LegacyBlockSupport'}
foreach($c in $index.PSObject.Properties){$v=$c.Value;if($v.linked_path -eq $v.replay_path){continue};$module=[IO.Path]::GetFileNameWithoutExtension($v.linked_path);Install-Checked $v.linked_path $v.linked_sha256 $module;Compile $module}
$record=Get-Content -LiteralPath "$base/composed/terminal/semantic-evidence.json" -Raw |ConvertFrom-Json
Install-Checked $record.formalCompositionEvidencePath $record.formalCompositionEvidenceSha256 'SiegelFormal';Compile 'SiegelFormal'
$mathlib=(Resolve-Path -LiteralPath $MathlibProject).Path
$env:LEAN_PATH="$scratch;$(Join-Path $mathlib '.lake/packages/mathlib/.lake/build/lib/lean')"
Get-ChildItem (Join-Path $mathlib '.lake/packages') -Directory|ForEach-Object{$q=Join-Path $_.FullName '.lake/build/lib/lean';if(Test-Path -LiteralPath $q){$env:LEAN_PATH+=";$q"}}
foreach($v in $record.semanticBridgeFiles){$module=[IO.Path]::GetFileNameWithoutExtension($v.path);Install-Checked $v.path $v.sha256 $module;Compile $module}
foreach($name in @('RawTypeAudit','FreshSemantic')){
 $expected=$record.file_sha256."$name.lean";Install-Checked "$base/composed/terminal/$name.lean" $expected $name
 & $Lean -M $MaxMB (Join-Path $scratch "$name.lean") > (Join-Path $scratch "$name.log") 2>&1
 if($LASTEXITCODE -ne 0){Get-Content (Join-Path $scratch "$name.log");throw "Fresh stock audit failed $name"}
 Get-Content (Join-Path $scratch "$name.log")
}
