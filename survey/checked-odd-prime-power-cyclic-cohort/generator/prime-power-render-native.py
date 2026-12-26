from pathlib import Path
import json,re,hashlib
out=Path('.work/prime-power-split-exact');old=Path('.work/prime-cyclic-split-exact')
mod_names=[p.stem for p in out.glob('PrimePowerLinked_*.lean')]
assert len(mod_names)>=1
(out/'PrimePowerCyclicExact.lean').write_text('''import PrimePowerCyclicSupport
import PrimePowerIsoFormal
import Lean.Util.CollectAxioms
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
namespace Peanlib.PrimePowerCyclicExact
open Peanlib.PrimePowerCyclicSupport Peanlib.CyclicSupport Peanlib.ZModInt
theorem cert : PowerCycCert := Peanlib.PrimePowerIsoFormal.exportedNegative
theorem oddPowerExact (p:Nat) (hp:znatPrime p) (h2:p≠2) (n:Nat) : cleanCyclic (Nat.pow p n) := oddPowCyclic cert p hp h2 n
end Peanlib.PrimePowerCyclicExact
#print axioms Peanlib.PrimePowerCyclicExact.cert
#print axioms Peanlib.PrimePowerCyclicExact.oddPowerExact
''')
p=(old/'PrimitiveRootFresh_cyclicPrime.lean').read_text()
p=p.replace('import PrimitiveRootExact','import PrimePowerCyclicExact').replace('ZMod.isCyclic_units_prime','ZMod.isCyclic_units_of_prime_pow').replace('Peanlib.PrimitiveRootExact.cyclicPrime','Peanlib.PrimePowerCyclicExact.oddPowerExact').replace('Peanlib.PrimitiveRootIsoPrimitiveRootFormal.exportedNegative','Peanlib.PrimePowerIsoFormal.exportedNegative')
lines=p.splitlines()
for i,line in enumerate(lines):
 if 'then components :=' in line:
  line=line.replace(' then components :=',' || n == `Peanlib.PrimePowerIsoFormal.fullDerivation' + ''.join(' || n == `PrimePowerIso'+m+'.paProof' for m in sorted(mod_names))+' then components :=')
  lines[i]=line
 if 'components.size == 10' in line:lines[i]=line.replace('components.size == 10',f'components.size == {11+len(mod_names)}')
(out/'PrimePowerCyclicFresh.lean').write_text('\n'.join(lines)+'\n')
print('Native fresh expects exact traversed PA declarations',11+len(mod_names))
