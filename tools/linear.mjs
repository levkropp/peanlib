// Register the portable library in its canonical declaration order even
// when an independent tool loads the solver before the rest of Peanlib.
import './proofs.mjs'
export {linearScript} from './linear-search.mjs'
