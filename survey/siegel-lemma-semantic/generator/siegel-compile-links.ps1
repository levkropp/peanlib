param([string[]]$Keys)
$ErrorActionPreference='Stop'
$base=(Resolve-Path '.work/siegel-split-checked').Path
$out=(New-Item -ItemType Directory -Force '.work/siegel-compose').FullName
$anchor=(Resolve-Path '.work/siegel-native').Path
$env:LEAN_PATH="$anchor;$out"
$lean='C:/Users/Med/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe'
$raw=[IO.File]::ReadAllText((Join-Path $base 'append/Replay.lean'))
$pre=$raw.Substring(0,$raw.IndexOf('namespace Replay'))
if((Get-FileHash -Algorithm SHA256 (Join-Path $base 'append/Replay.lean')).Hash -ne (Get-FileHash -Algorithm SHA256 (Join-Path $anchor 'Replay.lean')).Hash){throw 'anchor changed'}
foreach($k in $Keys){
  $module='Siegel'+$k.Substring(0,1).ToUpper()+$k.Substring(1)
  $r=(Join-Path $base "$k/Replay.lean");$s=[IO.File]::ReadAllText($r);$i=$s.IndexOf('namespace Replay');if($i -lt 0 -or $s.Substring(0,$i) -cne $pre){throw "not identical checked prelude $k"}
  $linked="import Replay`n`n"+[regex]::Replace($s.Substring($i),'\bReplay\b',$module)
  $fp=Join-Path $out "$module.lean";$log=Join-Path $out "$module.log";$olean=Join-Path $out "$module.olean"
  [IO.File]::WriteAllText($fp,$linked,(New-Object System.Text.UTF8Encoding($false)))
  & $lean -M 4096 -o $olean $fp > $log 2>&1
  if($LASTEXITCODE -ne 0){Get-Content $log -Tail 10;throw "stock link failed $k"}
  $actual=[IO.File]::ReadAllText($log)
  $e=Get-Content (Join-Path $base "$k/evidence.json") -Raw | ConvertFrom-Json
  foreach($name in $e.zeroAxiomDeclarations){$n=$name.Replace('Replay.',$module+'.');if(!$actual.Contains("'$n' does not depend on any axioms")){throw "missing zero audit $n"}}
  if($actual.Contains('depends on axioms:')){throw "nonzero audit $k"}
  Write-Output "$k exact stock-linked pass"
}
