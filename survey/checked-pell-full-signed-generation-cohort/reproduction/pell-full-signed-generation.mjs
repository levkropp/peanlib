import './pell-fundamental-generation-split.mjs'
import {magVariant} from './pell-positive-variant.mjs'
import {FF,norms} from './pell-fundamental.mjs'
import {Pos,Nonneg,rawPell} from './pell-general-invariants.mjs'
import {PP} from './pell-general-powers.mjs'
import {icode,ecode,flat,imag,inorm,iN} from './eisenstein-core-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,absurd,cases,entries,request,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,convert,change} from '../tools/order.mjs'
const D=icode(),A=ecode(),B=ecode(),[k]=vars('k'),M=[iN(imag(B[0])),iN(imag(B[1]))]
const hs=[inorm(D),...norms(D,A),FF(D,A),...norms(D,B)]
const magH=[...norms(D,M),Pos(M[0]),Nonneg(M[1]),magVariant(B,M)]
const sourceGen=and(le(k,imag(M[0])),PP(D,A,k,M))
const target=ex(k,conj(le(k,imag(B[0])),PP(D,A,k,M),magVariant(B,M)))
const derive=have(Pos(D),apply('pf_d_positive',flat(D,A)),unpack(magH,apply('pell_positive_variant',flat(D,B)),
 obtain(k,sourceGen,apply('pf_eq_pow_nonneg',flat(D,A,M)),unpack([le(k,imag(M[0])),PP(D,A,k,M)],'hyp',
 witness(k,pack(convert(k,imag(B[0]),k,imag(M[0]),'hyp'),'hyp','hyp'))))))
lemma('pf_signed_generation',flat(D,A,B),hs,target,derive)
