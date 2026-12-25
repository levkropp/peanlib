import {proposition as p,supportIds as i,comparisonLemmas,auxiliaryProofs} from '../nat-roots13/canonical-power-bridge.mjs';import {lowerBits} from './lower-bits.mjs';
export const proposition=ast=>p(lowerBits(ast)),supportIds=ast=>i(lowerBits(ast))
export {comparisonLemmas,auxiliaryProofs}
