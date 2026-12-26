import fs from 'fs';import {normalizedTypeForDeclaration} from '../../tools/scope-coverage.mjs';
const p='.work/pnat-factor-multiset86/',ns='Peanlib.PNatFactorsExact.',exact=fs.readFileSync(p+'Exact.lean','utf8');
let rows=[['PrimeMultiset.prod_ofNatList','natProd'],['PrimeMultiset.prod_ofPNatList','pnatProd'],['PrimeMultiset.mem_ofNatList','natMem']].map(([src,key])=>({src,key,normalized:true,sig:normalizedTypeForDeclaration(exact,ns+key)}));
fs.writeFileSync(p+'rows.json',JSON.stringify(rows,null,2));
let template=fs.readFileSync('.work/nat-lucas76/Check_generalNat.lean','utf8');for(let row of rows){let f=template.replaceAll('Choose.choose_modEq_choose_mod_mul_choose_div_nat',row.src).replaceAll('Peanlib.LucasExact.generalNat',ns+row.key);fs.writeFileSync(p+'Check_'+row.key+'.lean',f)}
