import '../../tools/proofs.mjs'
import {vars,exists,eq,conj,neg,mul,add,obtain,witnesses,pack,lemma,apply,use} from '../../tools/calculus.mjs'
import {prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {quotient as Q} from '../../tools/graphs.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_FLOOR_LIB='1';process.env.QR_LATTICE_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {F}=await import('./floor-sum.mjs')
await import('./lattice.mjs')
const [p,q,l,m,x,y]=vars('prime coefficient halfP halfQ sumP sumQ')
const target=exists([l,m,x,y],conj(Q(p,2,l),Q(q,2,m),F(p,q,l,x),F(q,p,m,y),eq(add(x,y),mul(l,m))))
const proof=obtain(l,Q(p,2,l),use('quotient_total',p,2),
 obtain(m,Q(q,2,m),use('quotient_total',q,2),
 obtain(x,F(p,q,l,x),use('scope_qr_floor_total',p,q,l),
 obtain(y,F(q,p,m,y),use('scope_qr_floor_total',q,p,m),
 witnesses([l,m,x,y],pack('hyp','hyp','hyp','hyp',apply('scope_qr_floor_half_identity',[p,q,l,m,x,y])))))))
lemma('scope_qr_floor_closed_identity',[p,q],[Pr(p),neg(dvd(p,q))],target,proof)
await finish('scope_qr_floor_closed_identity','.work/quadratic-reciprocity')
