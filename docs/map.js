'use strict'
;(()=>{
  const {$,esc,fmt,percent,file,link,pre,source,badge,buttons,norm,page}=PeanlibUI
  const {summary:s,files,grouped,lemmas}=Peanlib_header
  const all=files.map(([path,key,verified,recognized,total,unknown,others,state,paOnly])=>({
    path,key,verified,recognized,total,unknown,others,state,paOnly,search:norm(path+'.lean')}))
  const byPath=new Map(all.map(x=>[x.path,x]))
  const goals=new Map(Peanlib_arithmetic.goals.map(([n,p,l,f,req,hash,id,statement,needs,counterpart,typeAxioms,view])=>[n,{n,p,l,f,req,hash,id,statement,needs,counterpart,typeAxioms,view}]))
  const statusOf=([name,,kind,ast])=>kind==='?'?'unknown':kind==='d'?'definition':ast?
    (goals.get(name)?.id?'verified':goals.get(name)?.counterpart?'counterpart':'open'):'unreviewed'
  const set=(id,v)=>{$(id).textContent=v}
  set('lemmaCount',fmt(lemmas))
  set('floor',s.floorPercent)
  set('basis',fmt(s.verified)+' ports / '+fmt(s.total)+' potential theorem slots')
  set('verified',fmt(s.verified))
  set('paOnly',fmt(s.paOnly))
  set('open',fmt(s.awaitingProof))
  set('unknown',fmt(s.unclassified))
  set('knownCount',fmt(s.verified)+' / '+fmt(s.recognized)+' · '+percent(s.recognizedPercent))
  $('meter').max=s.recognized
  $('meter').value=s.verified
  set('pin','Mathlib @ '+s.revision.slice(0,8)+' ↗')
  $('pin').href='https://github.com/leanprover-community/mathlib4/tree/'+s.revision+'/Mathlib'
  set('methodCount','We scanned all '+fmt(s.files)+' Mathlib source files in this revision. The global denominator includes '+fmt(s.theorems)+
    ' named theorems and '+fmt(s.unresolved)+' unresolved names, even when the arithmetic encoding is unknown. '+fmt(s.otherDeclarations)+
    ' other declarations are available in the explorer. '+fmt(s.verified)+' source matches use '+fmt(s.distinctStatements)+' distinct pinned PA formulas. Filters never change the totals.')
  $('scopeLinks').innerHTML=file('sources/mathlib.json','Source inventory')+file('survey/Scan.lean','Signature scanner')+
    file('sources/targets.json','Target hashes')+file('sources/counterparts.json','PA translations')+file('sources/type-dependencies.json','Type audits')+file('sources/comparisons.json','Comparison record')+link('guide.html#evidence','Replay the checks')
  for(const key of Object.keys(grouped).sort())$('area').add(new Option(key+' ('+fmt(grouped[key])+')',key))
  const loaded=new Set(),pending=new Map()
  globalThis.PeanlibIndex={add(key,rows){
    if(!Object.hasOwn(grouped,key))throw Error('Unknown catalog')
    for(const [path,,imports,decls] of rows){
      const f=byPath.get(path)
      if(!f||f.key!==key)throw Error('Inconsistent catalog '+path)
      f.imports=imports
      f.decls=decls
    }
    loaded.add(key)
  }}
  function load(key){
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

  const home=byPath.get('Data/Nat/Dist')??all[0]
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
    render();inspect().catch(error)
  }
  function local(f,n,title){
    return '<a data-path="'+esc(f.path)+'" data-name="'+esc(n)+'" href="'+esc(pathLink(f,n))+'">'+esc(title)+'</a>'
  }
  function showDeclaration(f,d){
    const [name,line]=d,target=goals.get(name),state=statusOf(d)
    let html='<div class="crumbs">'+local(f,'','← '+f.path+'.lean')+badge(state)+'</div><h3><code>'+esc(name)+'</code></h3>'+
      '<div class="links">'+link(source(f.path,line),'Mathlib line '+line+' ↗')+'</div>'
    if(state==='verified'){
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
        unreviewed:'The current arithmetic grammar does not recognize this theorem. Its PA status is unknown.',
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
    if(!f.decls){
      aside.innerHTML='<h3>'+esc(f.path)+'</h3><p class="small">Reading source index…</p>'
      await load(f.key)
      if(token!==detailRev)return
    }
    const d=f.decls.find(r=>r[0]===focus)
    if(d){aside.innerHTML=showDeclaration(f,d);handles();return}
    const parts=f.path.split('/'),name=parts.pop()
    const match=matches.get(f.path)
    const sourceNames=match?.length?match:f.decls
    const order={verified:0,counterpart:1,open:2,unreviewed:3,unknown:4,definition:5}
    const ordered=[...sourceNames].sort((a,b)=>order[statusOf(a)]-order[statusOf(b)]||a[1]-b[1])
    const counts=fmt(f.verified)+' verified · '+fmt(f.paOnly)+' awaiting comparison · '+fmt(f.recognized-f.verified-f.paOnly)+' awaiting proof · '+fmt(f.total-f.recognized)+' to classify'
    aside.innerHTML='<div class="crumbs"><span>'+esc(['Mathlib',...parts].join(' / '))+'</span>'+badge(f.state)+'</div>'+
      '<h3>'+esc(name)+'.lean</h3><p class="small">'+counts+'</p><div class="links">'+link(source(f.path),'View source ↗')+
      '<a href="'+esc(pathLink(f))+'">Permalink</a></div>'+
      '<details><summary>'+fmt(f.imports.length)+' direct Mathlib imports</summary><div class="stack">'+
      f.imports.map(p=>local(byPath.get(p),'',p+'.lean')).join('')+'</div></details>'+
      '<h4>'+fmt(ordered.length)+(match?.length?' matching declarations':' declarations')+'</h4>'+
      '<div id="declarations" class="stack"></div><div id="dpager" class="pager"></div>'
    function renderDecls(i){
      const n=60
      const box=$('declarations')
      box.innerHTML=ordered.slice(i*n,i*n+n).map(row=>
        '<button class="row" data-name="'+esc(row[0])+'"><span>'+esc(row[0])+'</span>'+badge(statusOf(row))+'</button>').join('')
      box.querySelectorAll('button').forEach(b=>b.onclick=()=>goToFile(f,b.dataset.name))
      box.scrollTop=0
      $('dpager').hidden=ordered.length<=n
      if(ordered.length>n)page($('dpager'),i,Math.ceil(ordered.length/n),renderDecls)
    }
    renderDecls(0)
    handles()
  }

  const canvas=$('map'),tooltip=$('tooltip'),box=$('drawing')
  const colors={matched:'#109f71',partial:'#eb9e37',ready:'#7465ed',counterpart:'#2180b5',unreviewed:'#c6ccdb',other:'#e8ebf1'}
  let cols=0,step=0,pad=3
  function draw(){
    if(view!=='map'||!shown.length)return
    const width=Math.floor(box.clientWidth)
    if(!width)return
    const ratio=Math.max(1,window.devicePixelRatio||1)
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
      ctx.fillStyle=colors[f.state]
      ctx.fillRect(x,y,side,side)
    }
    const i=shown.indexOf(active)
    if(i>=0){
      const x=pad+(i%cols)*step,y=pad+Math.floor(i/cols)*step
      ctx.strokeStyle='#131831';ctx.lineWidth=2;ctx.strokeRect(x-2,y-2,side+4,side+4)
      ctx.strokeStyle='white';ctx.lineWidth=1;ctx.strokeRect(x-.5,y-.5,side+1,side+1)
      canvas.setAttribute('aria-label','Selected '+active.path+'.lean, file '+(i+1)+' of '+shown.length+'. Use arrow keys to select another file or switch to list view.')
    }
  }
  function hit(e){
    const rect=canvas.getBoundingClientRect(),x=e.clientX-rect.left-pad,y=e.clientY-rect.top-pad
    const c=Math.floor(x/step),r=Math.floor(y/step)
    return r>=0&&c>=0&&c<cols?shown[r*cols+c]:null
  }
  canvas.onpointermove=e=>{
    const f=hit(e)
    tooltip.hidden=!f
    if(!f)return
    tooltip.innerHTML='<b>'+esc(f.path)+'.lean</b><span>'+fmt(f.verified)+' verified · '+fmt(f.total)+' potential targets</span>'
    const r=box.getBoundingClientRect()
    tooltip.style.left=Math.max(0,Math.min(r.width-tooltip.offsetWidth,e.clientX-r.left+13))+'px'
    tooltip.style.top=Math.max(0,Math.min(r.height-tooltip.offsetHeight,e.clientY-r.top-55))+'px'
  }
  canvas.onpointerleave=()=>tooltip.hidden=true
  canvas.onclick=e=>{
    const f=hit(e);tooltip.hidden=true
    if(f){route(f);if(innerWidth<=850)$('detail').scrollIntoView({block:'nearest'})}
  }
  canvas.onkeydown=e=>{
    const pos=shown.indexOf(active),dest={ArrowLeft:pos-1,ArrowRight:pos+1,ArrowUp:pos-cols,ArrowDown:pos+cols,Home:0,End:shown.length-1}
    if(Object.hasOwn(dest,e.key)){e.preventDefault();route(shown[Math.min(shown.length-1,Math.max(0,dest[e.key]))])}
  }
  new ResizeObserver(draw).observe(box)
  function list(){
    const subset=shown.slice(at*size,at*size+size)
    $('results').innerHTML=subset.map((f,i)=>{
      const found=matches.get(f.path)
      return '<button class="row '+(active===f?'selected':'')+'" data-i="'+i+'"><span><strong>'+esc(f.path)+'.lean</strong><small>'+
        (found?.length?esc(found[0][0])+(found.length>1?' +'+fmt(found.length-1)+' more':''):fmt(f.total)+' theorem slots · '+fmt(f.verified)+' verified')+
        '</small></span>'+badge(f.state)+'</button>'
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
    tooltip.hidden=true
    if(view==='map')draw()
    else if(shown.length)list()
  }
  function clear(){
    rev++
    $('query').value='';$('area').value='';$('state').value=''
  }
  function accept(f,kind){
    if(!kind)return true
    if(kind==='verified')return f.verified>0
    if(kind==='arithmetic')return f.recognized>0
    if(kind==='counterpart')return f.paOnly>0
    if(kind==='unproved')return f.recognized>f.verified+f.paOnly
    return f.state===kind
  }
  async function search(){
    const token=++rev,q=norm($('query').value).replace(/^mathlib /,''),area=$('area').value,state=$('state').value
    const pool=all.filter(f=>(!area||f.key===area)&&accept(f,state))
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
      const hits=f.decls.filter((_,i)=>f.terms[i].includes(q))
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
  $('reset').onclick=()=>{clearTimeout(timer);clear();filter='';matches.clear();shown=all;at=0;view='map';route(home)}
  $('tiles').onclick=()=>{view='map';render()}
  $('rows').onclick=()=>{view='list';at=0;render()}
  addEventListener('popstate',back)
  if(location.hash&&location.hash!=='#method')back()
  else{render();inspect().catch(error)}
})()
