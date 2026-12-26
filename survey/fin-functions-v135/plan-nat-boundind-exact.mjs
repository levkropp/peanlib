import '../../tools/proofs.mjs';
import{request}from'../../tools/calculus.mjs';
import{sha,line}from'../../tools/environment.mjs';
import{saveCompactPlan}from'./plan-compact.mjs';
const row=request('sub_add_cancel'),ast=row[1],proof=row[2],task=['pa',ast,'?'],id='natboundind_'+sha(line(task)).slice(0,16),P='Peanlib.NatBoundedIndExact.',rows=[];
function add(name,binders,host){rows.push({name:'Nat.'+name,task,ast,proof,id,binders:binders.split(' '),host:P+host,natBoundIndSupport:true})}
add('le_induction','m P base succ n hmn','leInd certificate base succ n hmn');
add('set_induction_bounded','n k S hk step h','setBounded certificate hk step h');
add('set_induction','S h0 step n','setAll certificate h0 step n');
const compact=saveCompactPlan('.work/fin-functions/plans-nat-boundind-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length);

