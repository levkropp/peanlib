import {loadPlan,saveCompactPlan} from './plan-compact.mjs';
const p=loadPlan('.work/fin-functions/plans-nat-binaryrec-exact.json')[0],P='Peanlib.NatBoddRecExact.',Q='Peanlib.NatBinaryRecExact.',T='∀ {motive:Nat→Sort u} (H:∀ b n,motive (Nat.bit b n)) (n:Nat), ',rows=[];
function addRow(name,binders,host,normalizedType){rows.push({...p,name,binders,host,normalizedType,boddRecSupport:true})}
addRow('Nat.binaryRec_of_ne_zero',['C','z','f','n','h'],P+'recBodd certificate z f h',`∀ {C:Nat→Sort u} (z:C 0) (f:∀ b n,C n→C (Nat.bit b n)) {n:Nat}, n≠0 → ${Q}binaryRecCF z f n=(congrArg C (${P}boddRecon n) ▸ f (Peanlib.BitView.cleanBodd n) (n/2) (${Q}binaryRecCF z f (n/2)))`);
addRow('Nat.bitCasesOn_bit0',['motive','H','n'],Q+'casesBit certificate H false n',T+`${Q}bitCasesCF (2*n) H=H false n`);
addRow('Nat.bitCasesOn_bit1',['motive','H','n'],Q+'casesBit certificate H true n',T+`${Q}bitCasesCF (2*n+1) H=H true n`);
const compact=saveCompactPlan('.work/fin-functions/plans-nat-bodd-rec-exact.json',rows);console.log(p.id,compact.expandedSHA256,rows.length);