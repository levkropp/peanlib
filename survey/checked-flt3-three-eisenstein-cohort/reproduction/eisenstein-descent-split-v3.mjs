import './eisenstein-full-descent.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,every,imp,lemma,use} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
import fs from 'node:fs'
const plan={
 setup:['ei_descent_setup',['ei_cube_graph_base_divides','ei_ediv_mul_left','ei_lambda_cube_sum_implies_residue_sum','ei_lambda_cube_sum_four','ei_lambda4_cube_graph_to_lambda2','ei_rotate_preserves_solution','ei_factor_cube_sum_graph','ei_factor_zero_root']],
 reduce:['ei_descent_reduce',['ei_factor_lambda_full_reduction','ei_reduced_factor_pair_coprime_01','ei_reduced_factor_pair_coprime_02','ei_reduced_factor_pair_coprime_12','ei_ediv_nonzero_divisor','ei_cube_graph_nonzero','ei_unit_nonzero','ei_domain_no_zero_product']],
 extractBases:['ei_descent_extract_bases',['ei_three_coprime_cube_graph','ei_cubeunit_base_divides','ei_lambda_free_divisor','ei_coprime_div_right','ei_coprime_div_left','ei_ediv_nonzero_divisor','ei_factor_linear_quotients','ei_linear_units_substitute']],
 finishBases:['ei_descent_finish_bases',['ei_norm_graph_descent','ei_signed_unit_descent_solution']],
 stepSmall:['ei_descent_from_reduced_split',['ei_descent_extract_bases','ei_descent_finish_bases']],
 finishExists:['ei_descent_finish_exists',['ei_norm_graph_descent','ei_signed_unit_descent_solution']],
 stepScoped:['ei_descent_from_reduced_scoped',['ei_descent_extract_bases','ei_descent_finish_exists']],
 reduceScoped:['ei_descent_reduce_scoped',['ei_descent_reduce']],
 setupScoped:['ei_descent_setup_reduce_scoped',['ei_descent_setup','ei_descent_reduce_scoped']],
 step:['ei_descent_from_reduced',['ei_three_coprime_cube_graph','ei_cubeunit_base_divides','ei_lambda_free_divisor','ei_coprime_div_right','ei_coprime_div_left','ei_ediv_nonzero_divisor','ei_norm_graph_descent','ei_factor_linear_quotients','ei_linear_units_substitute','ei_signed_unit_descent_solution']],
 combine:['ei_generalized_flt3_descent',['ei_descent_setup','ei_descent_reduce','ei_descent_from_reduced']],
 setupReduce:['ei_descent_setup_reduce',['ei_descent_setup','ei_descent_reduce']],
 combineSmall:['ei_generalized_flt3_descent_split',['ei_descent_setup_reduce','ei_descent_from_reduced']],
 induction:['ei_generalized_flt3_impossible',['ei_generalized_flt3_descent']]
}
const part=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'setup', [target,assumptions]=plan[part]
const proof=conditionalRequest(target,assumptions),task=['pa',proof[1],'?']
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(resolve(process.argv[2],'task.json'),JSON.stringify(task)+'\n');fs.writeFileSync(resolve(process.argv[2],'proof.json'),JSON.stringify(proof)+'\n');process.exit(0)}
const worker=prover([]);try{console.log('part',part,'bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
