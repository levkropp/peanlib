import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host=read('survey/ScopeNumResidualSupport.lean.inc')
const pr=read('survey/ScopeNumResidualCert.lean.inc')
const c=(source,type,intro,proof)=>['num_residual_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('Num.castNum_eq_bitwise','∀ {f:Num→Num→Num} {g:Bool→Bool→Bool} (p:PosNum→PosNum→Num),g false false=false→f 0 0=0→(∀ n,f 0 (.pos n)=cond (g false true) (.pos n) 0)→(∀ n,f (.pos n) 0=cond (g true false) (.pos n) 0)→(∀ m n,f (.pos m) (.pos n)=p m n)→p 1 1=cond (g true true) 1 0→(∀ b n,p 1 (PosNum.bit b n)=Num.bit (g true b) (cond (g false true) (.pos n) 0))→(∀ a m,p (PosNum.bit a m) 1=Num.bit (g a true) (cond (g true false) (.pos m) 0))→(∀ a b m n,p (PosNum.bit a m) (PosNum.bit b n)=Num.bit (g a b) (p m n))→∀ m n:Num,nVal (f m n)=cleanNatBitwise g (nVal m) (nVal n)','f g p gff f00 f0n fn0 fnn p11 p1b pb1 pbb','exact residualBitwiseCF C p gff f00 f0n fn0 fnn p11 p1b pb1 pbb'),
c("Num.mem_ofZNum'","∀ {m:Num} {n:ZNum},m∈Num.ofZNum' n↔n=Num.toZNum m",'m n','exact residualMemOfZCF C m n'),
c('ZNum.zero_add','∀ n:ZNum,ZNum.add 0 n=n','n','apply (zIntInjCF C.g _ _).mp\nrw [zAddCF C,zIntVal 0,zIntVal n,← Peanlib.CheckedQuad.Difference.add]\nchange Peanlib.CheckedQuad.Difference.value (0+Peanlib.CheckedBinaryCompare.zP n) (0+Peanlib.CheckedBinaryCompare.zN n)=Peanlib.CheckedQuad.Difference.value (Peanlib.CheckedBinaryCompare.zP n) (Peanlib.CheckedBinaryCompare.zN n)\nrw [Nat.zero_add,Nat.zero_add]'),
c('_private.Mathlib.Data.Num.ZNum.0.ZNum.mul_comm','∀ a b:ZNum,ZNum.mul a b=ZNum.mul b a','a b','apply (zIntInjCF C.g _ _).mp\nrw [zMulCF C,zMulCF C,zIntVal a,zIntVal b,← Peanlib.CheckedQuad.Difference.mul,← Peanlib.CheckedQuad.Difference.mul]\ncongr 1\n· rw [Nat.mul_comm (Peanlib.CheckedBinaryCompare.zP a),Nat.mul_comm (Peanlib.CheckedBinaryCompare.zN a)]\n· rw [Nat.mul_comm (Peanlib.CheckedBinaryCompare.zN a),Nat.mul_comm (Peanlib.CheckedBinaryCompare.zP a),Nat.add_comm]')
]
await groupedCohort({stage:process.argv[2],taskId:'binarybitwise',cohort:'num-residual',sharedReceipt:'num-residual-core',host,cases,description:'Actual finite binary structural bitwise recursion and arithmetic conversion; checked PA binary value, bit, signed pair and cast certificates, no source proofs.'})
