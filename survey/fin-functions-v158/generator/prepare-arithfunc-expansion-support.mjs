import fs from 'node:fs'
const old='C:/Users/Med/peanlib/survey/fin-functions-v151/evidence/antidiagonal-divisor-fold/'
const read=f=>fs.readFileSync(old+f+'.lean','utf8').replaceAll('\r\n','\n'),pick=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<0)throw Error(a+' '+b);return s.slice(i,j)}
const sm=read('SmoothRange'),pr=read('PrimeDivisorFold'),an=read('AntidiagonalDivisorFold');let text='import ArithPrimeFold\nimport Mathlib.NumberTheory.Divisors\nnamespace Peanlib.ArithExpansion\nopen Peanlib.Compare Peanlib.ScopeListSum Peanlib.ArithFactorization Peanlib.ArithLcm Peanlib.ArithPrimeFold\nuniverse u\n'
text+=pick(sm,'theorem divisorRangeUpperEq','theorem divisorRangeSnoc')+'\n'+pick(sm,'theorem filterMember','end Peanlib.SmoothCountExact')+'\n'
text+=pick(pr,'def dvdDecisionCF','def propList')+'\n'+pick(pr,'def foldP','abbrev PrimeLowerLaw')+'\n'+pick(pr,'theorem divMem','theorem properMem')+'\n'+pick(pr,'theorem rangeOrdered','theorem headLe').replace(/theorem properOrdered[\s\S]*$/,'')+'\n'
text+=pick(an,'def antiList','theorem quotientProduct')+'\n'
text+='abbrev QuotLaw := ∀ n a : Nat, a∣n ↔ a*(n/a)=n\n'
text+=pick(an,'theorem pairFilter','theorem quotientData').replaceAll('QuotProductLaw','QuotLaw').replaceAll('quotientProduct law n a','law n a')+'\n'
text+='end Peanlib.ArithExpansion\n'
fs.writeFileSync('.work/arithfunc-lcm-val-build/ExpansionSupport.lean',text);console.log('generated native divisor support',text.length)

