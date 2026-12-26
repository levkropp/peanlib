import fs from 'node:fs'
const old='C:/Users/Med/peanlib/survey/finite-data/prime-set-power-product/scope_prime_set_power_product_finsupp/'
const dir='.work/arithfunc-lcm-val-build/';fs.mkdirSync(dir,{recursive:true})
const orig=fs.readFileSync(old+'Replay.lean','utf8').replaceAll('\r\n','\n');const i=orig.lastIndexOf('theorem exportedNegative :'),j=orig.indexOf(' :=',i);if(i<0||j<0)throw Error('old type declaration missing');const ty=orig.slice(i+'theorem exportedNegative :'.length,j)
fs.writeFileSync(dir+'OldProjection.lean','import Replay\nnamespace OldProjection\ntheorem exportedNegative :'+ty+' := by\n  intro reject\n  exact Replay.exportedNegative (fun old _ => old reject)\nend OldProjection\n#print axioms OldProjection.exportedNegative\n')
let src=fs.readFileSync(old+'FiniteExact.lean','utf8').replaceAll('\r\n','\n').replace('import Replay','import OldProjection').replaceAll('Replay.exportedNegative','OldProjection.exportedNegative');fs.writeFileSync(dir+'FiniteExact.lean',src)
let factor=fs.readFileSync('.work/arithfunc-factorization-build/ArithFactorization.lean','utf8').replaceAll('\r\n','\n').replaceAll('Replay.exportedNegative','OldProjection.exportedNegative');fs.writeFileSync(dir+'ArithFactorization.lean',factor)
console.log('generated old projection and native host sources')
