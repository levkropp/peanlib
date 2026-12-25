param([Parameter(Mandatory=$true)][string]$Checkout)
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $Checkout
try {
 if ((git rev-parse HEAD).Trim() -ne 'a4a914958b8daf0f66f02625f6a7455b61d6ac00') { throw 'wrong revision' }
 $pins = @{
 'ports/slean-kernel-lean/src/codec.rs' = 'B1E42653BE619B3FA77F6F4C63734FFEC63E79683B669C8E91B3B0993FCBE68F'
 'ports/slean-kernel-lean/src/nbe_bridge.rs' = '7F0EE09C85BE7F4FDD43FE6450C5774682D3CDB7E653184977FE56AA4B311765'
 'ports/slean-kernel-lean/src/names.rs' = 'AD617BDEE110A6F845DAB836C0D3F47078A60C08FAFB60A673C78FC0E2573CEB'
 }
 foreach ($file in $pins.Keys) {
   if ((Get-FileHash -Algorithm SHA256 -LiteralPath $file).Hash -ne $pins[$file]) { throw "source mismatch: $file" }
 }
 Write-Output 'Exact M15 source pins match'
} finally { Pop-Location }

