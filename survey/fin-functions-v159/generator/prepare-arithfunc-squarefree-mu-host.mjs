import fs from 'node:fs'
const a='C:/Users/Med/peanlib/survey/fin-functions-v158/evidence/arithfunc-squarefree-expansion/',b='C:/Users/Med/peanlib/survey/finite-data/moebius-multiplicative/scope_moebius_multiplicative_mult/',d='.work/arithfunc-squarefree-mu-build/'
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n');fs.mkdirSync(d,{recursive:true})
function project(src,name,order){const s=read(src+'Replay.lean'),i=s.lastIndexOf('theorem exportedNegative :'),j=s.indexOf(' :=',i);if(i<0||j<0)throw Error('missing old formula');const ty=s.slice(i+'theorem exportedNegative :'.length,j);fs.writeFileSync(d+name+'.lean','import Replay\nnamespace '+name+'\ntheorem exportedNegative :'+ty+' := by\n  intro reject\n  exact Replay.exportedNegative (fun '+order+' => old reject)\nend '+name+'\n#print axioms '+name+'.exportedNegative\n')}
project(a,'PriorProjection','old _');project(b,'MuProjection','_ old')
for(const n of ['OldProjection','FiniteExact','ArithFactorization','ArithLcm','ArithPrimeFold','ExpansionSupport','ArithExpansion']){let s=read(a+n+'.lean');if(n==='OldProjection')s=s.replace('import Replay','import PriorProjection');s=s.replaceAll('Replay.exportedNegative','PriorProjection.exportedNegative');fs.writeFileSync(d+n+'.lean',s)}
const mu=read(b+'FiniteExact.lean').replace('import Replay','import MuProjection').replaceAll('Replay.exportedNegative','MuProjection.exportedNegative').replaceAll(/\bPeanlib\b/g,'MuNative');fs.writeFileSync(d+'MuNativeExact.lean',mu)
console.log('two exact prior PA projections and disjoint native namespaces prepared')
