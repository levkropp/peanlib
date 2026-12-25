// Contract for the local JSON-RPC and CLI clients. The underlying
// Peanis requests are still ordinary arrays, pinned in PA.
const string={type:'string'},array={type:'array'},name={type:'string',minLength:1}
const request={type:'array',minItems:3,maxItems:3}
const define=(suffix,description,properties={},required=Object.keys(properties))=>({
  name:'peanlib_'+suffix,description,
  inputSchema:{type:'object',properties,required,additionalProperties:false},
  annotations:{readOnlyHint:true,destructiveHint:false,idempotentHint:true,openWorldHint:false}
})
export const tools=[
  define('coverage','Read global coverage, the source pin, grammar scope and unknown denominator.'),
  define('search','Find canonical PA lemmas, predicate templates, recognized Mathlib targets, supplementary source certificates and separately verified semantic equivalents. Semantic equivalents do not count toward exact coverage; counterpart means a PA receipt without an exact type match. Results are paginated.',
    {query:string,kind:{type:'string',enum:['all','lemma','predicate','mathlib','supplementary','semantic','open','verified','counterpart','unproved']},
      offset:{type:'integer',minimum:0},limit:{type:'integer',minimum:1,maximum:100}},[]),
  define('lemma','Inspect a pinned lemma, parameters, direct dependencies, verified evidence and any ordinary Lean premise.',{name}),
  define('specialize','Specialize a lemma at an initial segment of its number terms. Returns the resulting formula, closure flag and use step.',{name,terms:array}),
  define('predicate','Expand a predicate template at all its arguments. This supplies a formula only.',{name,terms:array}),
  define('mathlib','Read a recognized or supplementary Mathlib declaration, immutable PA target, source line and proof status. Canonical and supplementary exact matches report their saved theorem and comparison audit separately from source-type dependencies. A counterpart awaits a type match. A semantic-equivalent has a separate verified full-original-proposition equivalence, with disclosed host axioms, and no exact source credit.',{name}),
  define('source_certificate','Read an audited portable PA certificate by exact verified Mathlib source name. Summary includes original artifact paths, hashes and recorded exact source match; full additionally returns exact linked submission, task, replay and evidence text. Does not perform a new kernel or source import check or register a canonical lemma.',
    {name,artifacts:{type:'string',enum:['summary','full']}},['name']),
  define('link','Insert the minimal checked library dependencies into a draft and test the result against its task. Returns a portable submission. Kernel verification is separate.',{task:request,draft:request}),
  define('trials','Check multiple proof fields for the same PA task in an isolated sequence. Use the returned issues to repair a candidate. No kernel credit.',{task:request,proofs:{type:'array',minItems:1,items:{}}}),
  define('linear','Find an ordinary PA certificate for a natural linear implication. A success always checks the pinned proof in Lean and replays the standalone export. By default return the verification summary. Request draft to include editable steps or full for steps, linked proof and source. Search failure is inconclusive.',
    {task:request,artifacts:{type:'string',enum:['summary','draft','full']}},['task']),
  define('rewrite','Rewrite a PA goal with specialized equivalences. Paths follow formula children from the goal, applied in order. Terms are in scope at the occurrence. Omit proof to get a preview with a hole and the new obligation. Supply a proof of that obligation to verify the original task through standalone Lean. A preview never counts as a proof.',
    {task:request,steps:{type:'array',minItems:1,maxItems:32,items:{type:'object',
        properties:{name,path:{type:'array',maxItems:64,items:{type:'integer',enum:[1,2]}},terms:array},
        required:['name','path'],additionalProperties:false}},
      proof:{type:['string','array']},artifacts:{type:'string',enum:['summary','draft','full']}},['task','steps']),
  define('verify','Link and verify a draft against the immutable task. Recheck the standalone Lean proof and report hashes, premises and axiom audits.',{task:request,draft:request}),
  define('module','Build a self-contained Lean module and import it in a second Lean process. Select up to eight canonical library IDs or canonical exact Mathlib names. Optionally include one verified PA task and draft, solve a linearTask, or freshly recheck the linked PA certificate for exact sourceName. A sourceName module is PA-only and does not recreate the archived Mathlib host alias. Eligible arithmetic statements include an unconditional theorem over Lean naturals. Pass mathlib for a separate checked AsMathlib module with the pinned Mathlib installed. Use lake to obtain its environment or lean-path to inherit it. Returns Lean sources and axiom audits. No output path is accepted.',
    {names:{type:'array',maxItems:8,items:name},task:request,draft:request,linearTask:request,sourceName:name,mathlib:{type:'string',enum:['lake','lean-path']}},[]),
  define('emit','Verify a pinned draft and return its complete standalone Lean source, linked submission and any arithmetic companion.',{task:request,draft:request})
]
export const resources=[
  {uri:'peanlib://guide',name:'Proof agent guide',mimeType:'text/markdown'},
  {uri:'peanlib://index',name:'PA lemma index',mimeType:'application/json'},
  {uri:'peanlib://predicates',name:'Predicate templates',mimeType:'application/json'},
  {uri:'peanlib://example',name:'Composed triangle bound',mimeType:'application/json'},
  {uri:'peanlib://coverage',name:'Global Mathlib progress',mimeType:'application/json'}
]
export const instructions='Every Peanlib theorem has a PA certificate and a Lean replay. Preserve [theory,goal,"?"] separately and edit only index 2 of a copy. Search, inspect, specialize, then use trials. Use rewrite with an iff lemma to preview or solve a transformed goal against the original PA pin. Use linear to solve a natural linear task with Lean verification. Use verify, emit or module to check a draft in Lean. Inspect ok, kernel, standalone, theory, ordinaryExportPremise and arithmetic. Recognized Mathlib targets are proposals until a checked comparison is recorded.'
export const protocols=['2026-07-28','2025-11-25','2025-06-18','2025-03-26']
export const serverInfo={name:'peanlib',version:'0.1.0-dev'}
