import fs from 'node:fs'
const old='C:/Users/Med/peanlib/survey/finite-data/prime-set-power-product/scope_prime_set_power_product_finsupp/',dir='.work/arithfunc-squarefree-expansion-build/',oldHost='.work/arithfunc-factorization-build/',current='.work/arithfunc-lcm-val-build/'
fs.mkdirSync(dir,{recursive:true})
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n')
const orig=read(old+'Replay.lean'),i=orig.lastIndexOf('theorem exportedNegative :'),j=orig.indexOf(' :=',i);if(i<0||j<0)throw Error('old declaration missing');const ty=orig.slice(i+'theorem exportedNegative :'.length,j)
fs.writeFileSync(dir+'OldProjection.lean','import Replay\nnamespace OldProjection\ntheorem exportedNegative :'+ty+' := by\n  intro reject\n  exact Replay.exportedNegative (fun old _ => old reject)\nend OldProjection\n#print axioms OldProjection.exportedNegative\n')
fs.writeFileSync(dir+'FiniteExact.lean',read(old+'FiniteExact.lean').replace('import Replay','import OldProjection').replaceAll('Replay.exportedNegative','OldProjection.exportedNegative'))
for(const f of ['ArithFactorization','ArithLcm'])fs.writeFileSync(dir+f+'.lean',read(oldHost+f+'.lean').replaceAll('Replay.exportedNegative','OldProjection.exportedNegative'))
for(const f of ['ArithPrimeFold','ExpansionSupport'])fs.writeFileSync(dir+f+'.lean',read(current+f+'.lean'))
console.log('formal old projection and native support prepared')
