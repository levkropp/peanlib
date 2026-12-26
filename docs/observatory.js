'use strict';
(() => {
  const root = document.documentElement;
  const getStored = () => { try { return localStorage.getItem('peanlib-theme') } catch { return null } }
  const setStored = value => { try { localStorage.setItem('peanlib-theme', value) } catch {} }
  const theme = getStored();
  root.dataset.theme = theme === 'dark' ? 'dark' : 'light';
  if (theme === 'dark') window.dispatchEvent(new Event('peanlib-theme'));
  const nav = document.querySelector('header .nav');
  if (nav) {
    const button = document.createElement('button');
    button.className = 'theme-toggle';
    button.type = 'button';
    const draw = () => {
      const light = root.dataset.theme === 'light';
      button.innerHTML = light
        ? '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M20.7 14.5A8.9 8.9 0 019.5 3.3 9 9 0 1020.7 14.5Z"/></svg>'
        : '<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="4"/><path d="M12 2v3m0 14v3M2 12h3m14 0h3M5 5l2 2m10 10 2 2M19 5l-2 2M7 17l-2 2"/></svg>';
      button.title = button.ariaLabel = light ? 'Use dark theme' : 'Use light theme';
      button.setAttribute('aria-label',button.title);
      button.setAttribute('aria-pressed',String(light));
    };
    button.onclick = () => {
      root.dataset.theme = root.dataset.theme === 'light' ? 'dark' : 'light';
      setStored(root.dataset.theme);
      draw();
      // The canvas reads the current visual palette; redraw without reloading data.
      window.dispatchEvent(new Event('peanlib-theme'));
    };
    draw(); nav.append(button);
  }
  const $ = id => document.getElementById(id);
  const updateMilestone = () => {
    // Derived from the same immutable header count and existing scope goal.
    if (!$('goalMilestone') || !globalThis.Peanlib_header || !globalThis.PeanlibScopeUI) return;
    const s = Peanlib_header.summary;
    const g = PeanlibScopeUI.coverageGoal(s);
    const verified=s.totalVerified??s.verified;
    if($('floor') && Number.isSafeInteger(verified) && Number.isSafeInteger(s.total) && s.total>0){
      const exact=s.globalFloorPercent??s.floorPercent??(Math.floor(verified*10000000/s.total)/100000).toFixed(5);
      $('floor').textContent=(Math.floor(verified*10000/s.total)/100).toFixed(2);
      $('floor').setAttribute('title','Full conservative precision: '+exact+'%');
    }
    if($('basis'))$('basis').textContent=(s.totalVerified??s.verified).toLocaleString('en-US')+' of '+s.total.toLocaleString('en-US')+' indexed theorem slots verified';
    $('goalMilestone').textContent = g.target.toLocaleString('en-US')+' verified source slots';
    $('goalPercent').textContent = ((100 * g.progress / g.target).toFixed(1))+'% of milestone';
    $('goalHalf').textContent = Math.ceil(g.target/2).toLocaleString('en-US');
  };
  updateMilestone();
  // Deliberate jump only. Browsing or hovering the map never causes this.
  $('detailJump')?.addEventListener('click', () => {
    const detail = $('detail');
    detail?.focus?.({preventScroll:true});
    detail?.scrollIntoView?.({block:'start'});
  });
  const history = $('coverageHistory');
  if (history && globalThis.Peanlib_header) {
    // Audited published release snapshots. Exact source counts only; no interpolated dates or fabricated values.
    // Live count is read from the same generated header as the headline.
    const rows = [
      ['2834d54',631,'Initial source milestone'],
      ['b91b39ca5f9b213b4d26a87e3821d659a4225627',1286,'1,286 verified'],
      ['6ae4dd23',5003,'5,003 verified'],
      ['2f185de930b80d295c52569e64cbf5800277d5d3',6128,'6,128 verified']
    ];
    const s = Peanlib_header.summary;
    const current = s.totalVerified ?? s.verified;
    const observed = rows.filter(row => row[1] <= current);
    const max = Math.max(1,current);
    for (const [commit,count,label] of observed) {
      const row = document.createElement('div'); row.className = 'history-row';
      const a = document.createElement('a'); a.href = 'https://github.com/levkropp/peanlib/tree/'+commit;
      a.textContent = commit.slice(0,8); a.title = label+' · source at published commit';
      const track = document.createElement('div'); track.className='history-track'; track.setAttribute('aria-hidden','true');
      const fill = document.createElement('div'); fill.className='history-fill'; fill.style.width=(100*count/max)+'%';track.append(fill);
      const n = document.createElement('strong'); n.textContent = count.toLocaleString('en-US');row.append(a,track,n);history.append(row);
    }
    if (!observed.length || observed.at(-1)[1] !== current) {
      const row = document.createElement('div'); row.className='history-row';
      const a = document.createElement('span'); a.textContent='Current release'; a.className='small';
      const track=document.createElement('div');track.className='history-track';track.setAttribute('aria-hidden','true');
      const fill=document.createElement('div');fill.className='history-fill';fill.style.width='100%';track.append(fill);
      const n=document.createElement('strong');n.textContent=current.toLocaleString('en-US');row.append(a,track,n);history.append(row);
    }
  }
  // Explanations use an in-flow caption below the legend. It never overlays
  // the canvas, a legend button, or the user's pointer.
  const legendHelp=$('legendHelp'), mapHint=$('mapHint'), descriptions=$('legendDescriptions');
  let hoveredHelp=null, focusedHelp=null, pinnedHelp=null;
  const visibleHelp=button=>button && !button.parentNode?.hidden;
  const renderHelp=()=>{
    if(!legendHelp||!mapHint)return;
    const button=[hoveredHelp,focusedHelp,pinnedHelp].find(visibleHelp);
    const text=button?.dataset.help;
    legendHelp.hidden=!text;
    mapHint.hidden=!!text;
    legendHelp.textContent=text||'';
  };
  const attachHelp=(button,id,text)=>{
    if(!text||!descriptions)return;
    button.dataset.help=text;
    const description=document.createElement('span');
    description.id=id;description.textContent=text;descriptions.append(description);
    button.setAttribute('aria-describedby',id);
    button.addEventListener('pointerenter',()=>{hoveredHelp=button;renderHelp()});
    button.addEventListener('pointerleave',()=>{if(hoveredHelp===button)hoveredHelp=null;renderHelp()});
    button.addEventListener('focus',()=>{focusedHelp=button;renderHelp()});
    button.addEventListener('blur',()=>{if(focusedHelp===button)focusedHelp=null;renderHelp()});
  };
  const pinHelp=(button,selected)=>{pinnedHelp=selected?button:null;renderHelp()};
  for(const id of ['proofMode','scopeMode','reset'])$(''+id)?.addEventListener('click',()=>{
    hoveredHelp=focusedHelp=pinnedHelp=null;
    queueMicrotask(renderHelp);
  });
  const filter = $('state');
  const controls = $('proofLegend');
  if (filter && controls) {
    const states = ['matched','partial','counterpart','ready','nat','outside','other'];
    [...controls.children].forEach((item,i) => {
      if (!states[i]) return;
      const button = document.createElement('button');
      button.type = 'button'; button.className = 'legend-filter';
      button.dataset.filter = states[i];
      while (item.firstChild) button.append(item.firstChild);
      const count=globalThis.PeanlibProofLegendCounts?.[states[i]];
      if(Number.isSafeInteger(count)){
        const stat=document.createElement('span');stat.className='legend-count';stat.textContent=count.toLocaleString('en-US');
        stat.setAttribute('aria-label',stat.textContent+' matching files');button.append(stat);
      }
      item.replaceWith(button);
      attachHelp(button,'proof-help-'+states[i],globalThis.PeanlibUI?.statusHelp?.[states[i]]);
      button.onclick = () => {
        filter.value = filter.value === states[i] ? '' : states[i];
        filter.dispatchEvent(new Event('change',{bubbles:true}));
        sync();
        pinHelp(button,filter.value===states[i]);
      };
    });
    const sync = () => controls.querySelectorAll('button').forEach(b =>
      b.setAttribute('aria-pressed', String(filter.value === b.dataset.filter)));
    filter.addEventListener('change',()=>{sync();if(pinnedHelp?.dataset.filter&&pinnedHelp.dataset.filter!==filter.value){pinnedHelp=null;renderHelp()}});
    $('reset')?.addEventListener('click',()=>queueMicrotask(sync));
    $('semanticFilter')?.addEventListener('click',()=>{
      queueMicrotask(sync);
      const target=$('exploreTitle'); target?.focus?.({preventScroll:true}); target?.scrollIntoView?.({block:'start'});
    });
    window.addEventListener('hashchange',()=>queueMicrotask(sync));
    sync();
  }
  const laneSelect=$('scopeLane'), laneLegend=$('scopeLegend');
  if(laneSelect && laneLegend && globalThis.PeanlibScopeUI) {
    const lanes=PeanlibScopeUI.d?.lanes??[];
    [...laneLegend.children].forEach((item,i)=>{
      if(!lanes[i])return;
      const button=document.createElement('button');button.type='button';button.className='legend-filter';button.dataset.lane=lanes[i];
      while(item.firstChild)button.append(item.firstChild);
      item.replaceWith(button);
      attachHelp(button,'lane-help-'+i,PeanlibScopeUI.laneDescription?.(i));
      button.onclick=()=>{
        laneSelect.value=laneSelect.value===lanes[i]?'':lanes[i];
        laneSelect.dispatchEvent(new Event('change',{bubbles:true}));syncLanes();
        pinHelp(button,laneSelect.value===lanes[i]);
      };
    });
    const syncLanes=()=>laneLegend.querySelectorAll('button').forEach(b=>
      b.setAttribute('aria-pressed',String(laneSelect.value===b.dataset.lane)));
    laneSelect.addEventListener('change',()=>{syncLanes();if(pinnedHelp?.dataset.lane&&pinnedHelp.dataset.lane!==laneSelect.value){pinnedHelp=null;renderHelp()}});
    $('reset')?.addEventListener('click',()=>queueMicrotask(syncLanes));
    window.addEventListener('hashchange',()=>queueMicrotask(syncLanes));
    syncLanes();
  }
})();
