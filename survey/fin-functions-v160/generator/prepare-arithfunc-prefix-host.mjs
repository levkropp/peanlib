import fs from 'node:fs'
const a='C:/Users/Med/peanlib/survey/fin-functions-v151/evidence/antidiagonal-divisor-fold/',d='.work/arithfunc-prefix-build/'
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n');fs.mkdirSync(d,{recursive:true})
const s=read(a+'Replay.lean'),i=s.lastIndexOf('theorem exportedNegative :'),j=s.indexOf(' :=',i);if(i<0||j<0)throw Error('missing old formula');const ty=s.slice(i+'theorem exportedNegative :'.length,j);fs.writeFileSync(d+'OldProjection.lean','import Replay\nnamespace OldProjection\ntheorem exportedNegative :'+ty+' := by\n  intro reject\n  exact Replay.exportedNegative (fun old _ => old reject)\nend OldProjection\n#print axioms OldProjection.exportedNegative\n')
for(const n of ['GraphHost','FactorView','FilterView','SmoothRange','PrimeDivisorFold','PrimePowerDivisorFold','AntidiagonalDivisorFold','AntidiagonalDivisorFoldExact']){let s=read(a+n+'.lean');if(n==='AntidiagonalDivisorFoldExact')s=s.replace('import Replay','import OldProjection');s=s.replaceAll('Replay.exportedNegative','OldProjection.exportedNegative');fs.writeFileSync(d+n+'.lean',s)}
console.log('literal prior formal projection and native divisor fold support prepared')
