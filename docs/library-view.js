'use strict'
;(()=>{
  const {$,esc,fmt,norm,buttons,pre,link,file,page}=PeanlibUI
  const {names,definitions}=Peanlib_library
  const defs=definitions.map(x=>({...x,type:'definition',key:'predicate/'+x.name,depends:[]}))
  const lemmas=names.map(([name,parameters,depends,port,em,formula,counterpart,eligible])=>({name,parameters,depends,port,em,formula,counterpart,eligible,type:'lemma',key:name}))
  const rows=lemmas.map(r=>[r.name,r.formula])
  const sorted=[...lemmas,...defs].sort((a,b)=>a.name.localeCompare(b.name))
  const catalog=new Map(sorted.map(r=>[r.key,r]))
  let shown=sorted,selected=catalog.get('nat_dist_triangle_inequality')||lemmas[0],at=0
  const size=11
  $('libraryIntro').textContent=fmt(lemmas.length)+' individually replayable PA lemmas and '+fmt(defs.length)+' predicate templates. Every lemma has a standalone Lean proof.'
  const typeName=r=>r.type==='definition'?'Predicate':r.port?'Mathlib port':r.counterpart?'Awaiting match':'PA lemma'
  const heading=r=>'<i class="mark '+(r.type==='definition'?'other':r.port?'verified':r.counterpart?'counterpart':'ready')+'"></i>'+typeName(r)
  function results(){
    $('count').textContent=fmt(shown.length)+' '+(shown.length===1?'entry':'entries')
    const body=$('list')
    body.innerHTML=shown.slice(at*size,at*size+size).map(r=>
      '<a class="item '+(selected===r?'selected':'')+'" href="#'+esc(r.key)+'"><span><code>'+esc(r.name)+'</code>'+
        '<small>'+esc(r.port||r.counterpart||r.parameters.join(' · ')||'No parameters')+'</small></span><span class="tag">'+heading(r)+'</span></a>').join('')
    body.scrollTop=0
    $('pager').hidden=shown.length===0
    if(!shown.length)body.innerHTML='<p class="empty">No matching entries.</p>'
    else page($('pager'),at,Math.ceil(shown.length/size),i=>{at=i;results()})
  }
  function command(r){
    const box=$('instance')
    try{
      const args=PeanlibTerms.parse($('terms').value)
      const x=r.type==='lemma'?PeanlibTerms.specialize(rows,r.name,args):PeanlibTerms.expand(definitions,r.name,args)
      const draft=x.proof?['pa',x.formula,x.proof]:x.formula
      const task=x.closed?['pa',x.formula,'?']:null
      box.innerHTML='<p class="small">'+(x.closed?'Closed formula. ':'Open formula. Supply a surrounding binder before checking. ')+
        (x.proof?'Link the named dependencies before verification.':'A predicate does not supply a proof.')+'</p>'+
        (x.proof?'<h4>Proof step</h4>'+pre(JSON.stringify(x.proof)):'')+
        (task?'<h4>New task</h4>'+pre(JSON.stringify(task)):'')+
        (x.proof&&x.closed?'<h4>Draft submission</h4>'+pre(JSON.stringify(draft)):
          '<h4>Formula</h4>'+pre(JSON.stringify(x.formula)))+
        '<h4>CLI</h4>'+pre('node peanlib.mjs '+(x.proof?'specialize ':'formula ')+r.name+" '"+JSON.stringify(args)+"'")
    }catch(e){box.innerHTML='<p class="error" role="alert">'+esc(e.message)+'</p>'}
  }
  function inspect(){
    const r=selected,aside=$('entry')
    if(!r){aside.innerHTML='<h3>No entry</h3><p class="small">Clear the filters or change your query.</p>';return}
    const proof=r.type==='lemma'
    const label=proof?'Specialize':'Expand'
    const example=proof?(r.name==='nat_dist_triangle_inequality'?[3,5,8]:[]):r.parameters.map((_,i)=>i+1)
    const sourceName=r.port||r.counterpart
    const via=sourceName?link('index.html#'+new URLSearchParams({file:portPaths[sourceName],name:sourceName}),'↗ '+sourceName):''
    let html='<div class="crumbs"><span class="tag">'+heading(r)+'</span>'+via+'</div>'+
      '<h2><code>'+esc(r.name)+'</code></h2>'+
      '<p class="small">Parameters · '+esc(r.parameters.join(', ')||'none')+'</p>'
    if(proof){
      html+=buttons(r.name)+'<p class="feedback">PA → PA · Six Lean declarations audited with zero axioms.</p>'+
        (r.em?'<p class="warning">The ordinary export takes an excluded-middle argument. The negative export is unconditional.</p>':
        '<p class="small">Both Lean exports are unconditional.</p>')+
        (r.port?'<p class="small">Lean also checks an unconditional proof at the original Mathlib type.</p>':'')+
        (r.counterpart?'<p class="small">This proves a pinned PA translation. Checking the exact Mathlib type remains open.</p>':'')+
        (r.eligible?'<p class="small">The module builder can also check a direct <a href="guide.html#arithmetic">arithmetic statement</a> with no extra logical premise.</p>':'')
    }else html+='<p class="small">An abbreviation for a formula over natural numbers. Graph totality and uniqueness need their own proofs.</p>'
    html+='<h4>'+label+' with Peanis terms</h4><p class="small">'+(proof?'Supply any initial segment of the parameters.':'Supply one term per parameter.')+'</p>'+
      '<form class="specialize" id="specialize"><input type="text" autocomplete="off" spellcheck="false" aria-label="JSON number terms" id="terms" value="'+esc(JSON.stringify(example))+'"><button type="submit">'+label+'</button></form>'+
      '<div id="instance" aria-live="polite"></div>'
    if(proof){
      html+='<h4>Direct dependencies</h4><div class="deps">'+(r.depends.map(d=>catalog.has(d)?
        link('#'+d,d):'<code title="Peanis built-in">'+esc(d)+'</code>').join('')||'<span class="small">No named dependencies</span>')+'</div>'
      const uses=lemmas.filter(l=>l.depends.includes(r.name))
      if(uses.length)html+='<details><summary>Used by '+fmt(uses.length)+' lemmas</summary><div class="deps">'+
        uses.map(l=>link('#'+l.key,l.name)).join('')+'</div></details>'
      html+='<h4>Independent replay</h4>'+pre('lean replays/'+r.name+'.lean')+
        '<h4>Import in Lean</h4>'+pre('node peanlib.mjs module .work/'+r.name+' '+r.name)+
        pre('import Peanlib\nopen Peanlib.Checked\n#check '+r.name+'.paProof\n#check '+r.name+'.'+
          (r.port?'original':r.eligible?'arithmetic':'exportedNegative'))+
        '<p class="small">'+link('guide.html#module','Module guide')+'</p>'
    }
    html+='<details><summary>Original formula</summary>'+pre(JSON.stringify(r.formula))+'</details>'+
      '<div class="links">'+(proof?file('pa.json','Portable library')+file('index.json','Dependency index'):file('formulas.json','Predicate catalog'))+
        link('guide.html#linking','How to link and verify')+'</div>'
    aside.innerHTML=html
    $('specialize').onsubmit=e=>{e.preventDefault();command(r)}
    $('terms').oninput=()=>{$('instance').innerHTML='<p class="small">Updated terms. Select '+label+' to see the result.</p>'}
    command(r)
  }
  const portPaths=Object.fromEntries(Peanlib_arithmetic.goals.map(([name,path])=>[name,path]))
  function filter(clear=false){
    if(clear){$('query').value='';$('kind').value=''}
    const kind=$('kind').value,term=norm($('query').value)
    shown=sorted.filter(r=>(!kind||r.type===kind||kind==='port'&&r.port||kind==='counterpart'&&r.counterpart||
      kind==='arithmetic'&&r.eligible||
      kind==='em'&&r.em||kind==='direct'&&r.type==='lemma'&&!r.em)&&
      norm([r.name,r.port||r.counterpart||'',...r.parameters,...r.depends].join(' ')).includes(term))
    selected=shown.find(r=>term&&(norm(r.name)===term||norm(r.port||r.counterpart||'')===term))||shown[0]
    at=Math.max(0,Math.floor(shown.indexOf(selected)/size))
    history.replaceState(null,'',selected?'#'+selected.key:location.pathname)
    results();inspect()
  }
  function fromHash(){
    const r=catalog.get(location.hash.slice(1))
    if(r)selected=r
    if(!shown.includes(selected)){
      shown=sorted
      $('query').value=''
      $('kind').value=''
    }
    at=Math.max(0,Math.floor(shown.indexOf(selected)/size))
    results();inspect()
  }
  $('query').oninput=()=>filter()
  $('kind').onchange=()=>filter()
  $('reset').onclick=()=>filter(true)
  addEventListener('hashchange',fromHash)
  fromHash()
})()
