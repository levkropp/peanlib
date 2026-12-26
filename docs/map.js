'use strict'
;(()=>{
  const {$,esc,fmt,file,link,pre,source,badge,buttons,norm,page}=PeanlibUI
  const {summary:s,grouped,lemmas}=Peanlib_header
  const scope=PeanlibScopeUI; if(scope.d.revision!==s.revision)throw Error("Scope revision does not match Mathlib")
  const {files:all,byPath,exact:supplementary,pending:supplementaryPending,semantic}=scope.proofOverlay(Peanlib_header,Peanlib_arithmetic.goals)
  globalThis.PeanlibProofLegendCounts=scope.proofLegendCounts(all)
  for(const f of all)f.search=norm(f.path+'.lean')
  // New headers carry only status identity plus a version token per group.
  // Old full headers continue to work without a chunk request.
  const detailTokens=Peanlib_header.supplemental?.detailChunks||{},details=new Map(),detailLoaded=new Set(),detailPending=new Map()
  for(const r of [...supplementary.values(),...supplementaryPending.values()])if(typeof r.taskPath==='string')details.set(r.name,r)
  globalThis.PeanlibSupplementalDetails={add(key,token,payload){
    if(!Object.hasOwn(detailTokens,key)||detailTokens[key]!==token)throw Error('Supplementary evidence generation changed; reload the dashboard.')
    const checked=[],seen=new Set()
    for(const [state,index] of [['exact',supplementary],['pending',supplementaryPending]]){
      const expected=[...index.values()].filter(r=>byPath.get(r.path)?.key===key),rows=payload?.[state]
      if(!Array.isArray(rows)||rows.length!==expected.length)throw Error('Incomplete supplementary evidence chunk '+key)
      for(const r of rows){
        const x=index.get(r.name)
        if(!x||x.path!==r.path||x.line!==r.line||byPath.get(r.path)?.key!==key||seen.has(r.name)||
            !['taskPath','proofPath','replayPath','evidencePath'].every(k=>typeof r[k]==='string')||
            (state==='exact'?!(r.exact&&typeof r.exact.comparison_path==='string'&&typeof r.exact.fresh_import_path==='string'):r.exact!==null))
          throw Error('Invalid supplementary evidence record '+r.name)
        seen.add(r.name);checked.push(r)
      }
    }
    for(const r of checked)details.set(r.name,r)
    detailLoaded.add(key)
  }}
  function loadSupplementalDetails(key){
    if(detailLoaded.has(key))return Promise.resolve()
    if(!Object.hasOwn(detailTokens,key))return Promise.reject(Error('Supplementary evidence unavailable; reload the dashboard.'))
    if(!detailPending.has(key))detailPending.set(key,new Promise((ok,fail)=>{
      const node=document.createElement('script')
      node.src='supplemental-detail/'+key+'.js'+(location.protocol==='file:'?'':'?v='+detailTokens[key])
      const error=()=>{detailPending.delete(key);fail(Error('Could not load matching supplementary evidence for '+key+'. Reload the dashboard or try again.'))}
      node.onload=()=>detailLoaded.has(key)?ok():error();node.onerror=error;document.head.appendChild(node)
    }))
    return detailPending.get(key)
  }
  const priorityCount=Object.values(scope.d.files).reduce((sum,r)=>sum+r[0].reduce((n,[id,count])=>n+(scope.accepts(id,'priority')?count:0),0),0)
  const goals=new Map(Peanlib_arithmetic.goals.map(([n,p,l,f,req,hash,id,statement,needs,counterpart,typeAxioms,view])=>[n,{n,p,l,f,req,hash,id,statement,needs,counterpart,typeAxioms,view}]))
  const statusOf=([name,,kind,ast,cls])=>kind==='?'?'unknown':kind==='d'?'definition':supplementary.has(name)?'scopeExact':semantic.has(name)?'semantic':supplementaryPending.has(name)?'scopePending':
    (cls==='arithmetic'||ast)?(goals.get(name)?.id?'verified':goals.get(name)?.counterpart?'counterpart':'open'):
    cls==='nat'?'nat':'outside'
  const set=(id,v)=>{$(id).textContent=v}
  set('lemmaCount',fmt(lemmas))
  set('floor',s.globalFloorPercent??s.floorPercent)
  set('basis',fmt(s.totalVerified??s.verified)+' verified source types / '+fmt(s.total)+' indexed theorem slots · '+fmt(s.verified)+' canonical + '+fmt(s.supplementalExact??0)+' supplementary'+(s.catalogVersion>1?' · Catalog v'+s.catalogVersion+' (v1: '+fmt(s.historicalSourceSlots)+' slots)':''))
  set('scopePriorityTotal',fmt(priorityCount))
  if($('semanticCount'))set('semanticCount',fmt(semantic.size))
  set('scopeOverview',fmt(s.total+s.otherDeclarations)+' declaration slots indexed; '+fmt(s.supplementalExact??0)+' supplementary exact source types are included in the global total. Research leads are not a claim of PA expressibility.')
  const goal=scope.coverageGoal(s)
  set('goalCount',goal.remaining?fmt(goal.remaining)+' more exact ports':'Goal reached')
  $('goalMeter').max=goal.target
  $('goalMeter').value=goal.progress
  const milestonePercent=goal.percent??Math.round(100*goal.target/s.total)
  if($('goalTargetLabel'))set('goalTargetLabel',milestonePercent+'% indexed coverage milestone')
  $('goalMeter').setAttribute('aria-valuetext',fmt(goal.verified)+' verified of '+fmt(goal.target)+' for the '+milestonePercent+'% coverage goal')
  set('pin','Mathlib @ '+s.revision.slice(0,8)+' ↗')
  $('pin').href='https://github.com/leanprover-community/mathlib4/tree/'+s.revision+'/Mathlib'
  for(const key of Object.keys(grouped).sort())$('area').add(new Option(key+' ('+fmt(grouped[key])+')',key))
  for(const [i,lane] of scope.d.lanes.entries())$('scopeLane').add(new Option(scope.label(i),lane))
  $('scopeLegend').innerHTML=scope.d.lanes.map((_,i)=>'<span><i class="mark" style="background:'+scope.color(i)+'"></i>'+esc(scope.label(i))+'</span>').join('')
  const loaded=new Set(),pending=new Map(),scopeLoaded=new Set(),scopePending=new Map()
  globalThis.PeanlibScopeCatalog={add(key,rows){if(!Object.hasOwn(grouped,key))throw Error('Unknown scope catalog');for(const [path,data] of rows){const f=byPath.get(path);if(!f||f.key!==key)throw Error('Inconsistent scope catalog');f.scopeRows=data;delete f.scopeByDecl}scopeLoaded.add(key)}}
  function loadScope(key){if(scopeLoaded.has(key))return Promise.resolve();if(!scopePending.has(key))scopePending.set(key,new Promise((ok,fail)=>{const node=document.createElement('script');node.src='scope-catalog/'+key+'.js';const error=()=>{scopePending.delete(key);fail(Error('Could not load scope catalog '+key))};node.onload=()=>scopeLoaded.has(key)?ok():error();node.onerror=error;document.head.appendChild(node)}));return scopePending.get(key)}
  function scopeOf(f,d){if(!f.scopeRows||!f.decls)return null;if(f.scopeRows.length!==f.decls.length)throw Error('Scope and source catalogs differ for '+f.path);if(!f.scopeByDecl)f.scopeByDecl=new Map(f.decls.map((row,i)=>[row,f.scopeRows[i]]));return f.scopeByDecl.get(d)||null}
  function matchesLane(f,d){const rec=scopeOf(f,d);return !$('scopeLane').value||(rec&&scope.accepts(rec[0],$('scopeLane').value))}
  globalThis.PeanlibIndex={add(key,rows){
    if(!Object.hasOwn(grouped,key))throw Error('Unknown catalog')
    for(const [path,,imports,decls] of rows){
      const f=byPath.get(path)
      if(!f||f.key!==key)throw Error('Inconsistent catalog '+path)
      f.imports=imports
      f.decls=decls
      delete f.scopeByDecl;delete f.terms
    }
    loaded.add(key)
  }}
  function loadBase(key){
    if(loaded.has(key))return Promise.resolve()
    if(!pending.has(key))pending.set(key,new Promise((ok,fail)=>{
      const node=document.createElement('script')
      node.src='catalog/'+key+'.js'
      const error=()=>{pending.delete(key);fail(Error('Could not load '+node.src+'. Keep the catalog directory with the page.'))}
      node.onload=()=>loaded.has(key)?ok():error()
      node.onerror=error
      document.head.appendChild(node)
    }))
    return pending.get(key)
  }

  function load(key){return Promise.all([loadBase(key),loadScope(key)])}

  const home=byPath.get('Data/Nat/Dist')??all[0]
  // Optional warm row: do not mark its whole directory loaded. Global
  // searches still load their ordinary complete source and scope catalogs.
  const warm=Peanlib_header.home
  if(warm?.revision===s.revision&&warm.source?.[0]===home.path&&warm.scope?.[0]===home.path&&
      Array.isArray(warm.source[2])&&Array.isArray(warm.source[3])&&Array.isArray(warm.scope[1])&&
      warm.source[3].length===warm.scope[1].length){
    home.imports=warm.source[2];home.decls=warm.source[3];home.scopeRows=warm.scope[1]
  }
  let colorMode='proof'
  let active=home,focus='',shown=all,view='map',at=0,rev=0,detailRev=0,filter='',matches=new Map()
  const size=10
  function error(e){$('detail').innerHTML='<p role="alert" class="error">'+esc(e.message)+'</p>'}
  function pathLink(f,n=''){
    const params=new URLSearchParams({file:f.path})
    if(n)params.set('name',n)
    return '#'+params
  }
  function route(f,n='',push=false){
    if(!f)return
    active=f;focus=n
    const hash=pathLink(f,n)
    if(location.hash!==hash)history[push?'pushState':'replaceState'](null,'',hash)
    render()
    inspect().catch(error)
  }
  function goToFile(f,n=''){
    if(!shown.includes(f)){clear();shown=all;matches.clear();filter=''}
    at=Math.floor(shown.indexOf(f)/size)
    route(f,n,true)
  }
  function handles(){
    document.querySelectorAll('#detail a[data-path]').forEach(a=>a.onclick=e=>{
      if(e.ctrlKey||e.metaKey||e.shiftKey)return
      e.preventDefault()
      goToFile(byPath.get(a.dataset.path),a.dataset.name||'')
    })
  }
  function back(){
    const p=new URLSearchParams(location.hash.slice(1)),f=byPath.get(p.get('file'))||home
    if(location.hash==='#method')return
    clear();shown=all;filter='';matches.clear()
    active=f;focus=p.get('name')||'';at=Math.floor(all.indexOf(f)/size)
    render();return inspect().then(()=>true).catch(error)
  }
  function local(f,n,title){
    return '<a data-path="'+esc(f.path)+'" data-name="'+esc(n)+'" href="'+esc(pathLink(f,n))+'">'+esc(title)+'</a>'
  }
  function showDeclaration(f,d){
    const [name,line]=d,target=goals.get(name),state=statusOf(d),normalizedExact=state==='scopeExact'&&details.get(name).exact.normalized
    const exactPort=state==='verified'||state==='scopeExact',paCounterpart=state==='counterpart'||state==='scopePending'
    let html='<div class="crumbs">'+local(f,'','← '+f.path+'.lean')+badge(state)+'</div><h3><code>'+esc(name)+'</code></h3>'+
      '<div class="links">'+link(source(f.path,line),'Mathlib line '+line+' ↗')+'</div>'
    const rec=scopeOf(f,d)
    if(rec){const [lane,ev,st]=rec,review=scope.d.reviews[f.path+'\0'+name];html+='<div class="scope-inspector"><h4>Research scope</h4><p><i class="mark" style="background:'+scope.color(lane)+'"></i> '+esc(scope.label(lane))+'</p><p class="small">'+(exactPort||paCounterpart||state==='semantic'?'':esc(scope.evidenceText(scope.d.evidence[ev]))+' · ')+esc(state==='verified'?'Canonical exact PA port verified':state==='scopeExact'?(normalizedExact?'Supplementary normalized exact port; axiom-free saved theorem and fresh kernel type assignment':'Supplementary exact PA port and fresh import verified (zero axioms)'):state==='scopePending'?'Supplementary PA certificate and replay verified; exact source type open':state==='counterpart'?'Canonical PA certificate and replay verified; exact source type open':state==='semantic'?'Complete original proposition equivalent to a proven PA encoding':scope.statusText(scope.d.statuses[st]))+'</p><p class="small">'+(exactPort?'This exact source theorem counts toward global verified coverage. The research lane is retained for indexing.':paCounterpart?'The PA derivation is verified, but this source slot earns no exact coverage credit until its original Mathlib type is checked.':state==='semantic'?'The PA encoding and full two-way stock Lean equivalence are verified. This distinct tier does not add exact-port credit.':'This research lane is an encoding-review classification; it does not grant PA proof credit.')+'</p>'+ (review?'<p class="small"><b>'+(exactPort?'Encoding route:':'Proposed encoding:')+'</b> '+esc(review.encoding)+'</p><p class="small"><b>Review note:</b> '+esc(exactPort?'Exact source type verified.':paCounterpart?'PA certificate and replay verified; exact source type comparison remains open.':state==='semantic'?'Full semantic equivalence verified; original type is not definitionally equal to the PA-coded type.':review.obligation)+'</p>':'')+(review?.scope_pa_replay&&state!=='scopeExact'?'<div class="links">'+file(review.scope_pa_replay.evidence_path,'PA replay evidence')+file(review.scope_pa_replay.task_path??review.scope_pa_replay.evidence_path.replace(/evidence\.json$/,'task.json'),'Pinned task')+file(review.scope_pa_replay.replay_path??review.scope_pa_replay.evidence_path.replace(/evidence\.json$/,'Replay.lean'),'Standalone Lean replay')+(review.scope_pa_replay.exact_import?file(review.scope_pa_replay.exact_import.comparison_path,'Exact type proof')+file(review.scope_pa_replay.exact_import.fresh_import_path,'Fresh import check'):'')+'</div>':'')+'</div>'}
    if(state==='scopeExact'){
      const r=details.get(name),e=r.exact,composed=r.composedProof
      if(normalizedExact){
        html+='<p class="small">'+(composed?'Independently verified composed PA derivation':'Independently verified supplemental PA certificate and standalone replay')+'; the saved normalized theorem is axiom-free and uses no additional premises. A fresh Lean kernel conversion and typed assignment check confirms the original Mathlib type. Counted in global verified coverage.</p>'+
          '<h4>Dependencies of the original Mathlib type</h4><p class="small">'+e.source_type_axioms.map(k=>'<code>'+esc(k)+'</code>').join(' · ')+'</p>'+
          '<p class="small">These dependencies belong to the original type spelling, not the saved normalized theorem or independent PA replay.</p>'+
          '<h4>Checked normalized type (zero axioms)</h4>'+pre(e.normalized_type)+
          '<p class="small">Fresh check: kernel definitional equality and typed assignment at the unmodified source type.</p>'
      }else html+='<p class="small">'+(composed?'Independently verified composed PA derivation and axiom-free exact source import.':'Independently verified supplemental PA certificate, standalone replay and axiom-free exact source import.')+' Counted in global verified coverage.</p>'
      html+='<div class="links">'+file(r.taskPath,'Task')+file(r.proofPath,'Proof')+file(r.replayPath,composed?'Terminal-step replay':'Lean replay')+file(r.evidencePath,'Evidence')+(composed?link('guide.html#source-replay','Replay the full PA derivation'):'')+file(e.comparison_path,normalizedExact?'Normalized exact proof':'Exact source proof')+file(e.fresh_import_path,'Fresh import')+(e.fresh_import_report_path?file(e.fresh_import_report_path,'Fresh audit report'):'')+'</div>'
      if(composed)html+='<p class="small">The terminal replay checks the conditional final step. The complete checked PA derivation assembles '+esc(String(composed.componentCount))+' components.</p>'
    }
    else if(state==='scopePending'){const r=details.get(name);html+='<p class="small">Independently verified supplemental PA certificate and standalone replay. An exact Mathlib type comparison is still open, so this source receives no exact coverage credit.</p><div class="links">'+file(r.taskPath,'Task')+file(r.proofPath,'Proof')+file(r.replayPath,'Lean replay')+file(r.evidencePath,'Evidence')+'</div>'}
    else if(state==='semantic'){
      const r=semantic.get(name)
      const deps=x=>x.length?x.map(k=>'<code>'+esc(k)+'</code>').join(' · '):'None'
      html+='<h4>Verified PA formulation (separate tier)</h4><p class="small">Stock Lean verified the complete original source proposition in both directions against the axiom-free PA-coded theorem. No original theorem proof was used. This gives a verified representation, not a definitionally exact port.</p><h4>Dependencies of the original type</h4><p class="small">'+deps(r.rawTypeAxioms)+'</p><h4>Host axioms used by the equivalence</h4><p class="small">'+deps(r.semanticEquivalenceAxioms)+'</p><p class="small">The PA certificate and coded target themselves have zero axiom dependencies.</p><div class="links">'+file(r.readmePath,'Interpretation and reproduction')+file(r.recordPath,'Semantic evidence')+file(r.taskPath,'Pinned task')+file(r.proofPath,'PA proof')+file(r.replayPath,'Standalone Lean replay')+file(r.freshLogPath,'Fresh stock audit')+'</div>'
      if(supplementaryPending.has(name)){const prior=details.get(name);html+='<h4>Awaiting match · exact source type</h4><p class="small">The earlier PA counterpart remains independently verified. Its exact Mathlib type comparison is still open, so the source receives no exact coverage credit.</p><div class="links">'+file(prior.taskPath,'Original task')+file(prior.proofPath,'Original PA proof')+file(prior.replayPath,'Original Lean replay')+file(prior.evidencePath,'Original evidence')+'</div>'}
      }
    else if(state==='verified'){
      html+='<div class="statement">'+esc(target.statement)+'</div><p class="small">PA certificate · standalone Lean proof · exact Mathlib type. This comparison uses the unconditional negative export and has zero axiom dependencies.</p>'+
        buttons(target.id)+'<div class="links">'+link('library.html#'+target.id,'Use '+target.id+' →')+file('sources/comparisons.json','Comparison')+'</div>'
      if(target.view)html+='<h4>Checked Mathlib view</h4><p class="small">Lean verified a definitionally equal type. The saved theorem has zero axioms and no extra premises.</p>'+
        pre('Peanlib.AsMathlib.'+target.id,'Copy')+
        '<details><summary>Show the normalized type</summary>'+pre(target.view)+'</details>'+
        '<div class="links">'+link('guide.html#counterparts','How the kernel checks conversion')+'</div>'
      if(target.needs.length)html+='<p class="small">Additional PA proofs used by the Lean correspondence</p><div class="links">'+
        target.needs.map(k=>link('library.html#'+k,k+' ↗')).join('')+'</div>'
    }else if(state==='counterpart'){
      const id=target.counterpart
      html+='<p class="small">The pinned arithmetic translation has a PA certificate and a standalone Lean replay. The original Mathlib type has no verified comparison here. This entry earns no percentage credit.</p>'+
        buttons(id)+'<div class="links">'+link('library.html#'+id,'Use '+id+' →')+
        link('guide.html#counterparts','Why is the comparison open?')+'</div>'
    }else{
      const explanation={open:'This statement has an arithmetic translation. The translation is a proposed goal. It has no verified port here.',
        nat:'This is a first-order statement about Nat that the current direct translation grammar does not yet represent. It remains a candidate for PA encoding; this is not a proof of impossibility. See any independently verified research evidence above.',
        outside:'The original type is not in the current direct first-order Nat grammar. It may involve other data types, higher-order objects, typeclasses or functions; an arithmetic encoding may still exist. This is not a judgment of PA unprovability.',
        unknown:'The source index contains this name, but the compiled declaration kind was unresolved. It remains in the denominator.',
        definition:'This declaration is available for context. Only theorem slots count toward coverage.'}
      html+='<p class="small">'+explanation[state]+'</p>'
    }
    if(target&&d[3]){
      if(target.typeAxioms.length)html+='<h4>Dependencies of the original type</h4><p class="small">'+
        target.typeAxioms.map(k=>'<code>'+esc(k)+'</code>').join(' · ')+
        '</p><p class="small">These belong to the original Mathlib spelling. They are absent from the independent PA replay.</p>'
      html+='<h4>Original PA task</h4>'+pre(JSON.stringify(['pa',target.f,'?']),'Copy')+
        '<details><summary>Translation and pin</summary><p class="small">Relations used · '+esc(target.req.join(', ')||'primitives only')+'</p>'+
        '<p>SHA-256 · <code>'+esc(target.hash)+'</code></p>'+pre(JSON.stringify(d[3]))+'</details>'
    }
    return html
  }
  async function inspect(){
    const token=++detailRev,f=active,aside=$('detail')
    if(!shown.length){aside.innerHTML='<h3>No selection</h3><p class="small">Clear your search to see every file again.</p>';return}
    if(!f.decls||!f.scopeRows){
      aside.innerHTML='<h3>'+esc(f.path)+'</h3><p class="small">Reading source index…</p>'
      await load(f.key)
      if(token!==detailRev)return
    }
    const d=f.decls.find(r=>r[0]===focus)
    if(d){
      const state=statusOf(d)
      if((state==='scopeExact'||state==='scopePending'||(state==='semantic'&&supplementaryPending.has(d[0])))&&!details.has(d[0])){
        aside.innerHTML='<h3>'+esc(d[0])+'</h3><p class="small">Reading verified source evidence.</p>'
        try{await loadSupplementalDetails(f.key)}catch(e){if(token!==detailRev)return;throw e}
        if(token!==detailRev)return
        if(!details.has(d[0]))throw Error('Missing supplementary source detail '+d[0])
      }
      aside.innerHTML=showDeclaration(f,d);handles();return
    }
    const parts=f.path.split('/'),name=parts.pop()
    const match=matches.get(f.path)
    const sourceNames=(match?.length?match:f.decls).filter(row=>matchesLane(f,row))
    const order={verified:0,scopeExact:0,semantic:1,counterpart:1,scopePending:1,open:2,nat:3,outside:4,unknown:5,definition:6}
    const ordered=[...sourceNames].sort((a,b)=>order[statusOf(a)]-order[statusOf(b)]||a[1]-b[1])
    const counts=fmt(f.displayVerified)+' / '+fmt(f.total)+' exact source types ('+fmt(f.verified)+' canonical + '+fmt(f.supplemental)+' supplementary) · '+fmt(f.displayAwaitingMatch)+' awaiting exact comparison · '+fmt(f.displayOpen)+' direct targets awaiting proof'+(f.semanticCount?' · '+fmt(f.semanticCount)+' verified PA equivalents (separate)':'')
    const grammar=fmt(f.recognized)+' direct grammar · '+fmt(f.nat)+' Nat translation needed · '+fmt(f.outside)+' broader encoding review'+(f.unknown?' · '+fmt(f.unknown)+' unresolved':'')
    aside.innerHTML='<div class="crumbs"><span>'+esc(['Mathlib',...parts].join(' / '))+'</span>'+badge(f.proofState)+'</div>'+
      '<h3>'+esc(name)+'.lean</h3><p class="small">'+counts+'</p><p class="small"><b>Original grammar inventory:</b> '+grammar+' (includes ports verified through additional encodings).</p><div class="scope-inspector"><h4>Research lanes in this file</h4><p class="small">'+scope.counts(f.path,true).map(([i,n])=>esc(scope.label(i))+' · '+fmt(n)).join('  |  ')+'</p></div><div class="links">'+link(source(f.path),'View source ↗')+
      '<a href="'+esc(pathLink(f))+'">Permalink</a></div>'+
      '<details><summary>'+fmt(f.imports.length)+' direct Mathlib imports</summary><div class="stack">'+
      f.imports.map(p=>local(byPath.get(p),'',p+'.lean')).join('')+'</div></details>'+
      '<h4>'+fmt(ordered.length)+(match?.length?' matching declarations':' declarations')+'</h4>'+
      '<div id="declarations" class="stack"></div><div id="dpager" class="pager"></div>'
    function renderDecls(i){
      const n=60
      const box=$('declarations')
      box.innerHTML=ordered.slice(i*n,i*n+n).map(row=>
        '<button class="row" data-name="'+esc(row[0])+'"><span>'+esc(row[0])+(colorMode==='scope'&&scopeOf(f,row)?'<small>'+esc(scope.label(scopeOf(f,row)[0]))+'</small>':'')+'</span>'+badge(statusOf(row))+'</button>').join('')
      box.querySelectorAll('button').forEach(b=>b.onclick=()=>goToFile(f,b.dataset.name))
      box.scrollTop=0
      $('dpager').hidden=ordered.length<=n
      if(ordered.length>n)page($('dpager'),i,Math.ceil(ordered.length/n),renderDecls)
    }
    renderDecls(0)
    handles()
  }

  const canvas=$('map'),tooltip=$('tooltip'),box=$('drawing'),hoverCell=$('hoverCell')
  const scopeColor=f=>scope.color(scope.dominant(f.path,$('scopeLane').value))
  const colorVars={matched:'--ok',partial:'--partial',ready:'--open',counterpart:'--proof-blue',nat:'--proof-violet',outside:'--todo',other:'--other'}
  const fallbackColors={matched:'#109f71',partial:'#eb9e37',ready:'#7465ed',counterpart:'#2180b5',nat:'#9a86d6',outside:'#c6ccdb',other:'#e8ebf1'}
  let cols=0,step=0,pad=3
  function draw(){
    if(view!=='map'||!shown.length)return
    const width=Math.floor(box.clientWidth)
    if(!width)return
    const ratio=Math.max(1,window.devicePixelRatio||1)
    const palette=typeof getComputedStyle==='function'?getComputedStyle(document.documentElement):null
    const colors=Object.fromEntries(Object.entries(colorVars).map(([k,v])=>[k,palette?.getPropertyValue(v).trim()||fallbackColors[k]]))
    const ideal=Math.min(430,Math.max(238,width*.54))
    const interior=width-2*pad
    step=Math.max(3,Math.min(30,Math.floor(Math.sqrt(interior*ideal/shown.length))))
    cols=Math.max(1,Math.floor(interior/step))
    const height=Math.ceil(shown.length/cols)*step+2*pad
    canvas.width=Math.round(width*ratio);canvas.height=Math.round(height*ratio)
    canvas.style.height=height+'px'
    const ctx=canvas.getContext('2d')
    ctx.setTransform(ratio,0,0,ratio,0,0)
    const side=step-(step>=11?2:1)
    for(let i=0;i<shown.length;i++){
      const f=shown[i],x=pad+(i%cols)*step,y=pad+Math.floor(i/cols)*step
      ctx.fillStyle=colorMode==='scope'?scopeColor(f):colors[f.proofState]
      ctx.fillRect(x,y,side,side)
    }
    const i=shown.indexOf(active)
    if(i>=0){
      const x=pad+(i%cols)*step,y=pad+Math.floor(i/cols)*step
      ctx.strokeStyle=palette?.getPropertyValue('--paper').trim()||'#131831';ctx.lineWidth=2;ctx.strokeRect(x-2,y-2,side+4,side+4)
      ctx.strokeStyle=palette?.getPropertyValue('--ink').trim()||'white';ctx.lineWidth=1;ctx.strokeRect(x-.5,y-.5,side+1,side+1)
      canvas.setAttribute('aria-label','Selected '+active.path+'.lean, file '+(i+1)+' of '+shown.length+'. Use arrow keys to select another file or switch to list view.')
    }
  }
  function hit(e){
    const rect=canvas.getBoundingClientRect(),x=e.clientX-rect.left-pad,y=e.clientY-rect.top-pad
    const c=Math.floor(x/step),r=Math.floor(y/step)
    return step>0&&r>=0&&c>=0&&c<cols?shown[r*cols+c]:null
  }
  canvas.onpointermove=e=>{
    const f=hit(e);tooltip.hidden=hoverCell.hidden=!f;if(!f)return
    const i=shown.indexOf(f),x=pad+(i%cols)*step,y=pad+Math.floor(i/cols)*step,side=step-(step>=11?2:1)
    hoverCell.style.left=x+'px';hoverCell.style.top=y+'px';hoverCell.style.width=side+'px';hoverCell.style.height=side+'px'
    const lane=scope.dominant(f.path,$('scopeLane').value)
    tooltip.innerHTML='<b>'+esc(f.path)+'.lean</b><span>'+fmt(f.displayVerified)+' / '+fmt(f.total)+' exact ports · '+fmt(f.displayAwaitingMatch)+' awaiting match</span>'+(f.semanticCount?'<span>'+fmt(f.semanticCount)+' verified PA equivalents (separate)</span>':'')+(lane===undefined?'':'<span class="tooltip-lane">'+esc(scope.label(lane))+' · review lane</span>')
    const r=box.getBoundingClientRect();const pos=scope.tooltipPosition(r.width,r.height,tooltip.offsetWidth,tooltip.offsetHeight,x,y,side,side)
    tooltip.style.left=pos.left+'px';tooltip.style.top=pos.top+'px'
  }
  canvas.onpointerleave=()=>{tooltip.hidden=hoverCell.hidden=true}
  canvas.onclick=e=>{
    const f=hit(e);tooltip.hidden=hoverCell.hidden=true
    if(f){route(f);if(innerWidth<=850)$('detail').scrollIntoView({block:'nearest'})}
  }
  canvas.onkeydown=e=>{
    const pos=shown.indexOf(active),dest={ArrowLeft:pos-1,ArrowRight:pos+1,ArrowUp:pos-cols,ArrowDown:pos+cols,Home:0,End:shown.length-1}
    if(Object.hasOwn(dest,e.key)){e.preventDefault();route(shown[Math.min(shown.length-1,Math.max(0,dest[e.key]))])}
  }
  new ResizeObserver(draw).observe(box)
  window.addEventListener?.('peanlib-theme',draw)
  function list(){
    const subset=shown.slice(at*size,at*size+size)
    $('results').innerHTML=subset.map((f,i)=>{
      const found=matches.get(f.path)
      return '<button class="row '+(active===f?'selected':'')+'" data-i="'+i+'"><span><strong>'+esc(f.path)+'.lean</strong><small>'+
        (found?.length?esc(found[0][0])+(found.length>1?' +'+fmt(found.length-1)+' more':''):fmt(f.total)+' theorem slots · '+fmt(f.displayVerified)+' exact verified'+(f.semanticCount?' · '+fmt(f.semanticCount)+' PA equivalents':''))+
        '</small></span>'+(colorMode==='scope'?'<span class="tag"><i class="mark" style="background:'+scopeColor(f)+'"></i>'+esc(scope.label(scope.dominant(f.path,$('scopeLane').value))||'Other')+'</span>':badge(f.proofState))+'</button>'
    }).join('')
    $('results').querySelectorAll('button').forEach(b=>b.onclick=()=>{
      const f=subset[Number(b.dataset.i)],m=matches.get(f.path)
      route(f,m?.length===1?m[0][0]:'',true)
      if(innerWidth<=850)$('detail').scrollIntoView({block:'start'})
    })
    page($('pager'),at,Math.ceil(shown.length/size),i=>{at=i;list()})
  }
  function render(){
    set('resultCount',fmt(shown.length)+(shown.length===1?' file':' files')+(shown.length<all.length?' of '+fmt(all.length):''))
    $('tiles').setAttribute('aria-pressed',String(view==='map'))
    $('rows').setAttribute('aria-pressed',String(view==='list'))
    $('mapView').hidden=view!=='map'||!shown.length
    $('listView').hidden=view!=='list'||!shown.length
    $('empty').hidden=shown.length>0
    tooltip.hidden=hoverCell.hidden=true
    $('proofMode').setAttribute('aria-pressed',String(colorMode==='proof'));$('scopeMode').setAttribute('aria-pressed',String(colorMode==='scope'));$('proofLegend').hidden=colorMode!=='proof';$('scopeLegend').hidden=colorMode!=='scope';$('mapHint').textContent=colorMode==='scope'?'Each square is a file; color shows its dominant research lane, not PA expressibility. Select a square to see individual declarations.':'Each square is one file. Legend counts show matching files across Mathlib; categories can overlap. Select a square to inspect its declarations.'
    if(view==='map')draw()
    else if(shown.length)list()
  }
  function clear(){
    rev++
    $('query').value='';$('area').value='';$('state').value='';$('scopeLane').value=''
  }
  async function search(){
    const token=++rev,q=norm($('query').value).replace(/^mathlib /,''),area=$('area').value,state=$('state').value
    const lane=$('scopeLane').value;const pool=all.filter(f=>(!area||f.key===area)&&scope.proofFileAccept(f,state)&&(!lane||scope.counts(f.path,true).some(([id])=>scope.accepts(id,lane))))
    if(q){
      set('resultCount','Searching…')
      const groups=[...new Set(pool.map(f=>f.key))]
      await Promise.all(groups.map(load))
      if(token!==rev)return
    }
    matches.clear()
    shown=pool.filter(f=>{
      if(!q)return true
      if(!f.terms)f.terms=f.decls.map(row=>norm(row[0]))
      const hits=f.decls.filter((row,i)=>f.terms[i].includes(q)&&matchesLane(f,row))
      if(hits.length)matches.set(f.path,hits)
      return hits.length||f.search.includes(q)
    })
    const exact=shown.find(f=>matches.get(f.path)?.some(d=>norm(d[0])===q))
    if(q!==filter){view=q?'list':'map';filter=q}
    const file=exact||shown.find(f=>f.search===q)||shown[0]
    at=file?Math.floor(shown.indexOf(file)/size):0
    if(!file){render();await inspect();return}
    const focus=exact?matches.get(file.path).find(d=>norm(d[0])===q)[0]:''
    route(file,focus)
  }
  let timer
  $('query').oninput=()=>{rev++;clearTimeout(timer);timer=setTimeout(()=>search().catch(error),110)}
  $('area').onchange=$('state').onchange=()=>search().catch(error)
  $('scopeLane').onchange=()=>{if($('scopeLane').value)colorMode='scope';search().catch(error)}
  $('proofMode').onclick=()=>{colorMode='proof';render();inspect().catch(error)}
  $('scopeMode').onclick=()=>{colorMode='scope';render();inspect().catch(error)}
  $('reset').onclick=()=>{clearTimeout(timer);clear();filter='';matches.clear();shown=all;at=0;view='map';route(home)}
  if($('semanticFilter'))$('semanticFilter').onclick=()=>{clear();$('state').value='semantic';view='list';search().catch(error)}
  $('tiles').onclick=()=>{view='map';render()}
  $('rows').onclick=()=>{view='list';at=0;render()}
  addEventListener('popstate',back)
  if(location.hash&&location.hash!=='#method'){
    const incomingHash=location.hash,p=new URLSearchParams(incomingHash.slice(1)),incomingFile=byPath.get(p.get('file')),incomingName=p.get('name')
    back().then(ok=>{
      if(!ok||!incomingName||!incomingFile||location.hash!==incomingHash||active!==incomingFile||focus!==incomingName||!incomingFile.decls?.some(d=>d[0]===incomingName))return
      const detail=$('detail');detail.focus?.({preventScroll:true});detail.scrollIntoView?.({block:'start'})
    })
  }else{render();inspect().catch(error)}
})()
