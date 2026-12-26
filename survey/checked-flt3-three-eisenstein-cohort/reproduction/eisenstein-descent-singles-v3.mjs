import './eisenstein-full-descent.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,every,imp,lemma,conj,pack,use,lower} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
import fs from 'node:fs'
const asFormula=names=>{const xs=names.map(k=>{const e=entries.get(k);if(!e)throw Error('missing registered lemma '+k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))});return xs.length===1?xs[0]:conj(...xs)}
const raw=names=>lower(asFormula(names))
const task=p=>JSON.parse(fs.readFileSync(p))[1]
const strip=(f,n)=>{while(n-->0){if(f[0]!=='imp')throw Error('bad premise');f=f[2]}return f}
const actualOr=(p,names)=>{const expected=raw(names);if(fs.existsSync(p)){const actual=task(p);if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error('actual task differs: '+p)}return expected}
const pool={
 domain:task('.work/eisenstein-domain-checked/task.json'),
 norm:task('.work/eisenstein-norm-full-checked/task.json'),
 basic:task('.work/eisenstein-coprime-basic-checked/task.json'),
 gcdApps:JSON.parse(fs.readFileSync('.work/eisenstein-gcd-formal/full-apps-target.json')),
 cubeBase:task('.work/eisenstein-cubeg-checked/task.json'),
 cubeMain:JSON.parse(fs.readFileSync('.work/eisenstein-gcd-formal/full-cubeg-main-target.json')),
 algebra:JSON.parse(fs.readFileSync('.work/eisenstein-gcd-formal/full-cubeg-algebra-target.json')),
 lambdaPrime:task('.work/eisenstein-lambda-prime-checked/task.json'),
 cube9:task('.work/eisenstein-cube-checked/task.json'),
 lambda4:task('.work/eisenstein-lambda-four-checked/task.json'),
 lambdaGraph:strip(task('.work/eisenstein-lambda-graph-cond-checked/task.json'),3),
 rotation:task('.work/eisenstein-root-direct/eisenstein-rotate-stock-receipt/task.json'),
 factorpair:task('.work/eisenstein-root-direct/eisenstein-factor-pair-stock-receipt/task.json'),
 residue:task('.work/eisenstein-root-direct/eisenstein-residue-stock-receipt/task.json'),
 factorization:task('.work/eisenstein-factorization-checked/task.json'),
 lambdaFactor:actualOr('.work/eisenstein-lambda-factor-reduce-checked/task.json',['ei_lambda_no_div_product','ei_lambda_cancel_div_1','ei_lambda_cancel_div_2','ei_lambda_cancel_div_3','ei_lambda_cancel_div_4','ei_lambda_square_div_lambda_cancel','ei_factor_lambda_div_1','ei_factor_lambda_div_2','ei_factor_lambda_quotient_free_1','ei_factor_lambda_quotient_free_2']),
 normDescent:actualOr('.work/eisenstein-norm-descent-checked/task.json',['ei_norm_numeric_descent','ei_norm_any_nonzero','ei_cube_graph_nonzero','ei_norm_graph_descent'])
}
const plans={
 rotationSolution:{names:['ei_omega_cube_graph','ei_omega2_cube_graph','ei_unit_left_lambda_free','ei_rotate_preserves_solution'],deps:{rotation:['ei_lambda_rotate_square'],gcdApps:['ei_coprime_mul_gcd'],cubeBase:['ei_cube_graph_mul']}},
 reducedCoprime:{names:['ei_lambda_factor_unit','ei_reduced_factor_pair_coprime_01','ei_reduced_factor_pair_coprime_02','ei_reduced_factor_pair_coprime_12'],deps:{factorpair:['ei_factor_pair_common_lambda_01','ei_factor_pair_common_lambda_02','ei_factor_pair_common_lambda_12'],gcdApps:['ei_gcd_any','ei_bezout_unit'],domain:['ei_domain_cancel'],lambdaPrime:['ei_lambda_prime'],basic:['ei_ediv_trans']}},
 reductionBase:{names:['ei_lambda2_nonzero','ei_lambda4_nonzero','ei_factor_lambda_reduce_equation','ei_factor_lambda_cancel_four'],deps:{lambdaGraph:['ei_lambda2_cube_graph_const'],cubeBase:['ei_cube_graph_mul_read'],domain:['ei_domain_cancel']}},
 reduction:{names:['ei_factor_lambda_full_reduction'],deps:{reductionBase:['ei_factor_lambda_reduce_equation','ei_factor_lambda_cancel_four'],cubeBase:['ei_cube_graph_total'],lambdaFactor:['ei_lambda_no_div_product','ei_lambda_cancel_div_4','ei_factor_lambda_div_1','ei_factor_lambda_div_2','ei_factor_lambda_quotient_free_1','ei_factor_lambda_quotient_free_2']}},
 cubeunit:{names:['ei_unit_inverse','ei_unit_mul','ei_coprime_unit','ei_coprime_cube_graph_unit_rhs','ei_three_coprime_cube_graph'],deps:{cubeMain:['ei_coprime_cube_graph_factor'],gcdApps:['ei_coprime_mul_gcd'],basic:['ei_coprime_sym']}},
 linear:{names:['ei_factor_linear_identity','ei_factor_linear_quotients','ei_neg_unit','ei_cube_neg_graph','ei_linear_units_substitute','ei_linear_div_unit'],deps:{domain:['ei_domain_cancel']}},
 sign:{names:['ei_lambda_unit_sign_reduce'],deps:{cube9:['ei_lambda_free_cube_nine'],domain:['ei_unit_general_classification'],lambda4:['ei_emod9_to3']}},
 signBase:{names:['ei_cube_graph_base_divides','ei_cubeunit_base_divides','ei_lambda_free_divisor','ei_lambda_free_neg','ei_coprime_neg_right'],deps:{basic:['ei_ediv_trans']}},
 signSolution:{names:['ei_signed_unit_descent_solution'],deps:{cubeunit:['ei_unit_mul','ei_unit_inverse'],sign:['ei_lambda_unit_sign_reduce'],linear:['ei_neg_unit','ei_cube_neg_graph','ei_linear_div_unit'],cubeBase:['ei_cube_graph_mul'],lambdaGraph:['ei_lambda_cube_graph_const'],signBase:['ei_lambda_free_neg','ei_coprime_neg_right']}},
 setup:{names:['ei_descent_setup'],deps:{signBase:['ei_cube_graph_base_divides'],residue:['ei_lambda_cube_sum_implies_residue_sum'],lambda4:['ei_lambda_cube_sum_four'],lambdaGraph:['ei_lambda4_cube_graph_to_lambda2'],rotationSolution:['ei_rotate_preserves_solution'],factorization:['ei_factor_cube_sum_graph']}},
 reduce:{names:['ei_descent_reduce'],deps:{reduction:['ei_factor_lambda_full_reduction'],reducedCoprime:['ei_reduced_factor_pair_coprime_01','ei_reduced_factor_pair_coprime_02','ei_reduced_factor_pair_coprime_12'],algebra:['ei_ediv_nonzero_divisor'],normDescent:['ei_cube_graph_nonzero'],domain:['ei_unit_nonzero','ei_domain_no_zero_product']}},
 extractBases:{names:['ei_descent_extract_bases'],deps:{cubeunit:['ei_three_coprime_cube_graph'],signBase:['ei_cubeunit_base_divides','ei_lambda_free_divisor'],basic:['ei_coprime_div_left','ei_coprime_div_right'],algebra:['ei_ediv_nonzero_divisor'],linear:['ei_factor_linear_quotients','ei_linear_units_substitute']}},
 finishExists:{names:['ei_descent_finish_exists'],deps:{normDescent:['ei_norm_graph_descent'],signSolution:['ei_signed_unit_descent_solution']}},
 step:{names:['ei_descent_from_reduced_scoped'],deps:{extractBases:['ei_descent_extract_bases'],finishExists:['ei_descent_finish_exists']}},
 setupReduce:{names:['ei_descent_setup_reduce'],deps:{setup:['ei_descent_setup'],reduce:['ei_descent_reduce']}},
 combine:{names:['ei_generalized_flt3_descent_split'],deps:{setupReduce:['ei_descent_setup_reduce'],step:['ei_descent_from_reduced_split']}},
 induction:{names:['ei_generalized_flt3_impossible'],deps:{combine:['ei_generalized_flt3_descent_split']}},
}
for(const [k,p] of Object.entries(plans))pool[k]=raw(p.names)
const part=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'rotationSolution',plan=plans[part]
const targets=plan.names
const id=targets.length===1?targets[0]:'scope_eisenstein_'+part.toLowerCase()
if(targets.length>1)lemma(id,[],[],asFormula(targets),pack(...targets.map(k=>use(k))))
const bundles=Object.entries(plan.deps).map(([name,members])=>({name,formula:pool[name],members}))
const proof=conditionalRequest(id,[],bundles),requestTask=['pa',proof[1],'?']
let f=proof[1],premises=[];for(const b of bundles){if(f[0]==='imp'&&JSON.stringify(f[1])===JSON.stringify(b.formula)){premises.push(b.name);f=f[2]}}
if(JSON.stringify(f)!==JSON.stringify(pool[part]))throw Error('discharged formula mismatch')
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(resolve(process.argv[2],'task.json'),JSON.stringify(requestTask)+'\n');fs.writeFileSync(resolve(process.argv[2],'proof.json'),JSON.stringify(proof)+'\n');fs.writeFileSync(resolve(process.argv[2],'premises.json'),JSON.stringify({part,premises,target:pool[part]},null,2)+'\n');process.exit(0)}
const worker=prover([]);try{console.log('part',part,'premises',premises,'bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(requestTask,proof[2]):await worker.verify(requestTask,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
