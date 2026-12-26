"use strict";
;(()=>{
const d=PeanlibScopeMap;
const labels={translated_arithmetic:"Current arithmetic grammar",nat_grammar_extension:"Nat grammar extension",natural_number_hidden_structure_review:"Nat structures",finite_data_encoding_review:"Finite-data encodings",signed_rational_encoding_review:"Signed / rational",formal_syntax_computability_review:"Formal syntax / computability",real_complex_analysis_or_topology_review:"Analysis / topology",abstract_algebra_or_order_review:"Abstract algebra / order",higher_order_generic_review:"Higher-order / generic",higher_structure_review:"Higher structures",set_cardinal_foundations_review:"Set / cardinal foundations",unassessed_review:"Unassessed",unresolved_source_name:"Unresolved source names"};
const colors={translated_arithmetic:"#109f71",nat_grammar_extension:"#7465ed",natural_number_hidden_structure_review:"#3684c8",finite_data_encoding_review:"#27a6aa",signed_rational_encoding_review:"#d78632",formal_syntax_computability_review:"#cd779e",real_complex_analysis_or_topology_review:"#9783d0",abstract_algebra_or_order_review:"#8594ae",higher_order_generic_review:"#b99972",higher_structure_review:"#a76d92",set_cardinal_foundations_review:"#6a7386",unassessed_review:"#d6dbe7",unresolved_source_name:"#dfaaad"};
const priority=new Set(["translated_arithmetic","nat_grammar_extension","natural_number_hidden_structure_review","finite_data_encoding_review","signed_rational_encoding_review"]);
const label=i=>labels[d.lanes[i]]||d.lanes[i],color=i=>colors[d.lanes[i]]||"#e8ebf1";
const accepts=(id,filter)=>!filter||(filter==="priority"?priority.has(d.lanes[id]):d.lanes[id]===filter);
const counts=(path,includeOther=false)=>{const row=d.files[path]||[[],[]];const values=new Map(row[0]);if(includeOther)for(const [id,n]of row[1])values.set(id,(values.get(id)||0)+n);return [...values].sort((a,b)=>b[1]-a[1]||a[0]-b[0])};
const dominant=(path,filter="")=>{const all=counts(path);return (all.length?all:counts(path,true)).find(([id])=>accepts(id,filter))?.[0]};
const clamp=(v,min,max)=>Math.max(min,Math.min(Math.max(min,max),v));
// The tooltip must not overlap the actual hovered cell. Prefer a side with
// enough space, then above/below; in very narrow maps allow vertical overflow
// rather than moving the dark tooltip back across the pointer.
function tooltipPosition(width,height,w,h,x,y,cellW,cellH,gap=10){
 const right=width-x-cellW-gap,left=x-gap;
 if(right>=w)return {left:x+cellW+gap,top:clamp(y-h/2,0,height-h)};
 if(left>=w)return {left:x-w-gap,top:clamp(y-h/2,0,height-h)};
 const above=y-gap,below=height-y-cellH-gap;
 if(above>=h||above>=below)return {left:clamp(x+(cellW-w)/2,0,width-w),top:y-h-gap};
 return {left:clamp(x+(cellW-w)/2,0,width-w),top:y+cellH+gap};
}
const statusText=s=>({exact_pa_port_recorded:"Canonical exact PA port recorded",scope_exact_pa_port_recorded:"Supplementary exact PA port and fresh import verified (zero axioms)",recognized_target_proof_pending:"PA target open",nat_surface_grammar_gap:"Nat grammar gap",nat_bridge_locally_verified_PA_certificate_pending:"Axiom-free bridge checked; canonical PA port pending",nat_bridge_PA_replay_verified_exact_import_pending:"PA certificate and standalone replay verified; axiom-free exact import pending",unassessed_outside_direct_grammar:"Arithmetic equivalence unassessed",unresolved_source_slot:"Unresolved source slot",non_theorem_declaration:"Other declaration; not a theorem slot",pa_translation_proved_exact_bridge_pending:"PA translation proved; exact bridge pending"})[s]||s.replaceAll("_"," ");
const evidenceText=e=>({source_path_and_name:"Source path/name triage",source_header_lexical:"Pinned source header",elaborated_footprint:"Elaborated Lean type footprint",manual_source_review:"Manual source review + recorded evidence"})[e]||e;
// Use the exact combined source-type count, never the recognized grammar or library helper count.
const coverageGoal=s=>{const verified=s.totalVerified??s.verified,percent=s.coverageGoalPercent??10,target=Math.ceil(s.total*percent/100);return {verified,target,percent,progress:Math.min(verified,target),remaining:Math.max(0,target-verified)}};
// Overlay proof evidence on the immutable source-grammar inventory. Count by
// exact source name, not by PA certificate or translation. This leaves the
// research lanes and grammar classes untouched, even when proofs are added.
function proofOverlay(header,goalRows){
 const files=header.files.map(([path,key,verified,recognized,total,unknown,others,state,paOnly,nat,outside])=>({
  path,key,verified,recognized,total,unknown,others,state,paOnly,nat,outside,supplemental:0,supplementalPending:0,
  displayVerified:verified,displayAwaitingMatch:paOnly,displayOpen:recognized-verified-paOnly,proofState:state}));
 const byPath=new Map(files.map(f=>[f.path,f])),goals=new Map(goalRows.map(row=>[row[0],{path:row[1],id:row[6],counterpart:row[9]}]));
 const exact=new Map(),pending=new Map(),semantic=new Map();
 for(const r of header.supplemental?.exact||[]){
  const f=byPath.get(r.path),g=goals.get(r.name);
  if(!f||g?.id||exact.has(r.name))continue;
  exact.set(r.name,r);f.supplemental++;f.displayVerified++;
  if(g?.path===f.path){if(g.counterpart)f.displayAwaitingMatch--;else f.displayOpen--}
 }
 for(const r of header.supplemental?.pending||[]){
  const f=byPath.get(r.path),g=goals.get(r.name);
  if(!f||g?.id||g?.counterpart||exact.has(r.name)||pending.has(r.name))continue;
  pending.set(r.name,r);f.supplementalPending++;f.displayAwaitingMatch++;
  if(g?.path===f.path)f.displayOpen--;
 }
 for(const r of header.semantic||[]){
  const f=byPath.get(r.path),g=goals.get(r.name);
  if(!f||g?.id||exact.has(r.name)||semantic.has(r.name)||r.countsTowardExactCoverage!==false)continue;
  semantic.set(r.name,r);f.semanticCount=(f.semanticCount||0)+1;
 }
 for(const f of files){
  f.proofState=f.displayVerified>0?(f.displayVerified===f.total?'matched':'partial'):
   f.displayAwaitingMatch>0?'counterpart':f.displayOpen>0?'ready':f.nat>0?'nat':f.total?'outside':'other';
 }
 return {files,byPath,exact,pending,semantic};
}
function proofFileAccept(f,kind){
 if(!kind)return true;
 if(kind==='verified')return f.displayVerified>0;
 if(kind==='semantic')return (f.semanticCount||0)>0;
 if(kind==='arithmetic')return f.recognized>0;
 if(kind==='counterpart')return f.displayAwaitingMatch>0;
 if(kind==='unproved')return f.displayOpen>0;
 if(kind==='nat')return f.nat>0;
 if(kind==='outside')return f.outside>0;
 return f.proofState===kind;
}
globalThis.PeanlibScopeUI={proofOverlay,proofFileAccept,coverageGoal,d,labels,colors,priority,label,color,accepts,counts,dominant,tooltipPosition,statusText,evidenceText};})();
