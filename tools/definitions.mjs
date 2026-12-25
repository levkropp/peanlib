import {signedPatterns} from './signed-codes.mjs'
import {skip,turn} from './minor.mjs'
import {permutation,deleted} from './permutation.mjs'
import {lower,vars} from './calculus.mjs'
import {product} from './product.mjs'
import {distance,difference,rowProduct,absoluteVandermonde} from './vandermonde.mjs'
import {graphs,predicates} from './graphs.mjs'
import {coprimeCount} from './count-graph.mjs'
import {entry,divides,cells} from './sequence.mjs'
import {select,pair} from './matrix.mjs'
import {mapsInto,injective,surjective,preservesBlock} from './finite.mjs'
import {rowSum,colSum,byRows,byCols} from './sums.mjs'

// A pattern only abbreviates first-order syntax. In particular a trace
// predicate cannot be used as a claim of totality or uniqueness.
export const matrixPatterns=[
  ['matrix_selector','row column diagonal fallback value',select],
  ['matrix_at','code stride row column value',(a,b,i,j,x)=>entry(a,b,pair(i,j),x)],
  ['matrix_row_sum','code stride row width total',rowSum],
  ['matrix_column_sum','code stride column height total',colSum],
  ['matrix_by_rows','code stride height width total',byRows],
  ['matrix_by_columns','code stride height width total',byCols]
]
export const finitePatterns=[
  ['finite_map','code stride length bound',mapsInto],
  ['finite_injective','code stride length',injective],
  ['finite_surjective','code stride length bound',surjective],
  ['finite_block_iff','code stride length cut',preservesBlock]
]
export const productPatterns=[
  ['array_product','code stride length result',(a,b,n,p)=>product(cells(a,b),n,p)],
  ['distance','left right gap',distance],
  ['difference','code stride i j gap',(a,b,i,j,z)=>difference(a,b,j)(i,z)],
  ['vandermonde_row','code stride row result',(a,b,j,q)=>rowProduct(a,b)(j,q)],
  ['absolute_vandermonde','code stride length result',absoluteVandermonde]
]
export const minorPatterns=[
  ['minor_index','pivot index position',skip],
  ['minor_turn','pivot position result',turn],
  ['permutation','code stride length',permutation],
  ['perm_deleted','code stride minor minorStride size column row',deleted]
]
export const arithmeticPatterns=[
  ['sub','minuend subtrahend result',graphs.sub],
  ['pred','number result',graphs.pred],
  ['min','left right result',graphs.min],
  ['max','left right result',graphs.max],
  ['even','number',predicates.even],
  ['odd','number',predicates.odd],
  ['prime','number',predicates.prime],
  ['mod_eq','modulus left right',predicates.modEq],
  ['coprime','left right',predicates.coprime],
  ['gcd','left right divisor',graphs.gcd],
  ['lcm','left right multiple',graphs.lcm],
  ['mod','number modulus remainder',graphs.mod],
  ['div','number divisor quotient',graphs.div],
  ['pow','base exponent result',graphs.pow],
  ['factorial','number result',graphs.factorial],
  ['sqrt','number result',graphs.sqrt],
  ['fib','number result',graphs.fib],
  ['choose','number size result',graphs.choose],
  ['central_binom','number result',graphs.centralBinom],
  ['multichoose','number size result',graphs.multichoose],
  ['asc_factorial','number size result',graphs.ascFactorial],
  ['desc_factorial','number size result',graphs.descFactorial],
  ['coprime_count','modulus length result',coprimeCount],
  ['totient','number result',graphs.totient],
  ['log','base number result',graphs.log],
  ['clog','base number result',graphs.clog],
  ['log2','number result',graphs.log2]
]
export const definitions=[
  ['divides','divisor number',divides],
  ['entry','code stride index value',entry],
  ...arithmeticPatterns,
  ...signedPatterns,
  ...matrixPatterns,
  ...finitePatterns,
  ...productPatterns,
  ...minorPatterns
].map(([name,parameters,f])=>{
  const xs=parameters?vars(parameters):[]
  return {name,parameters:xs.map(x=>x.name),formula:lower(f(...xs),[...xs].reverse())}
})
