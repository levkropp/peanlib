import {translation as prior} from '../nat-roots13/translate.mjs';import {lowerBits} from './lower-bits.mjs'
export const translation=ast=>prior(lowerBits(ast))
