'use strict';
(() => {
  const { operations, measured } = window.STEPS;
  const atlas = document.getElementById('atlas');
  const found = sel => atlas.querySelector(sel);
  const esc = s => String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
  const art = TrailMap.panorama();
  const icons={
    check:'<path d="M4 12l5 5 11-11" stroke-width="3"/>',
    proof:'<path d="M12 2l8 3v7q0 6-8 10-8-4-8-10V5zM8 12l3 3 5-6"/>',
    marker:'<path d="M5 22V3m0 1c5-4 10 4 15 0v11c-5 4-10-4-15 0"/>',
    book:'<path d="M2 5q5-2 10 1 5-3 10-1v14q-5-2-10 1-5-3-10-1zM12 6v14"/>',
    map:'<path d="M2 5l7-2 6 3 7-2v15l-7 2-6-3-7 2zM9 3v15M15 6v15"/>',
    table:'<rect x="3" y="4" width="18" height="16" rx="1.5"/><path d="M3 9h18M3 14h18M9 9v11"/>',
    speed:'<path d="M3 12h18m-6-6 6 6-6 6"/>',
    chevron:'<path d="M6 9l6 6 6-6"/>',
    hut:'<path d="M2 11L12 3l10 8M5 9v12h14V9M10 21v-7h4v7M16 6V3h2v5"/>',
    code:'<path d="M8 6l-6 6 6 6m8-12 6 6-6 6m-3-15-4 18"/>',
    fork:'<path d="M6 17V7m12 0v1c0 5-12 3-12 9"/><circle cx="6" cy="5" r="2.5"/><circle cx="6" cy="19" r="2.5"/><circle cx="18" cy="5" r="2.5"/>',
    close:'<path d="M5 5l14 14M5 19 19 5"/>',
    peak:'<path d="M1 20L10 4l5 9 3-5 5 12zM6 11l3 2 2-3 3 1"/>',
    trail:'<circle cx="4" cy="17" r="2.5"/><circle cx="20" cy="6" r="2.5"/><path d="M7 17h9a3 3 0 0 0 0-6H8a2.5 2.5 0 0 1 0-5h9"/>',
    next:'<path d="M9 5l7 7-7 7"/>',prev:'<path d="M15 5l-7 7 7 7"/>'
  };
  const icon=(name)=>`<svg aria-hidden="true" class="icon" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round" stroke-linecap="round">${icons[name]}</svg>`;
  const logo = `<svg aria-hidden="true" viewBox="0 0 52 46" class="logo">
    <path fill="var(--ink)" d="M2 13L26 1l24 12v20L26 45 2 33z"/>
    <path fill="var(--snow)" d="M5 15L26 4l21 11v16L26 42 5 31z"/>
    <circle fill="var(--sun)" cx="31" cy="17" r="8"/>
    <path fill="var(--ink)" d="M4 32l16-21 11 14 6-6 11 13-22 11z"/>
    <path fill="var(--snow)" d="M12 26l8-11 7 9-6-3-2 3-2-2zM33 27l4-5 5 6-5-3z"/>
    <path fill="none" stroke="var(--sun)" stroke-width="2.2" d="M25 42c-15-12 15-7-2-16"/>
  </svg>`;
  let op,step,position,comparing,display='program';
  let size='1000000';
  const sizes = () => [...new Set(op.steps.flatMap(s=>Object.keys(s.speed)))].sort((a,b)=>a-b);
  const sizeName = n => n>=1e6?`${n/1e6} MB`:n>=1e3?`${n/1e3} kB`:`${n} B`;
  const speed = s => s?.speed[size]?.megabytesPerSecond;
  const fmt = n => n.toLocaleString('en-US',{maximumFractionDigits:3});
  const at = n => `#${op.id}/${n}`;
  const stat = status=>`<span class="status">${icon(status==='proven'?'proof':'book')}${esc(status[0].toUpperCase()+status.slice(1))}</span>`;
  const ratio = (s,ref) => {
    if (!speed(s) || !speed(ref)) return '';
    if (+size===1e6) {
      const value=ref.number===1?s.timesFirst:s.timesPrevious;
      if(value!=null) return fmt(value);
    }
    return fmt(+(speed(s)/speed(ref)).toFixed(2));
  };
  function markup(code) {
    // Escape outside tokens too: Lean uses angle brackets and ampersands as operators.
    const pattern=/\/-(?:.|\n)*?(?:-\/|$)|--[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'|\b(?:def|let|do|by|in|then|else|if|match|with|termination_by|decreasing_by|theorem|fun|using|show|simp|simpa|decide|omega)\b|[∃∀↔∧∨]|\b(?:[0-9]+|true|false|none|some)\b/g;
    let text='',i=0;
    for (const match of code.matchAll(pattern)) {
      const token=match[0];
      const cls=/^(\/-|--)/.test(token)?'comment':/^(\d|["']|none|some|true|false)/.test(token)?'literal':'key';
      text+=esc(code.slice(i,match.index))+token.split('\n').map(line=>`<span class="${cls}">${esc(line)}</span>`).join('\n');
      i=match.index+token.length;
    }
    return text+esc(code.slice(i));
  }
  const lean = code=>`<pre tabindex="0"><code>${markup(code)}</code></pre>`;
  const action=(name,label,img='')=>`<button class="plain" data-open="${name}">${img?icon(img):''}${label}</button>`;
  function header() {
    const back=position>0?`<a class="sign back" href="${at(position-1)}" aria-label="${position===1?'Statement':'Previous step'}">${icon('prev')}<span>${position===1?'Back':'Step '+(position-1)}</span></a>`:'';
    const next=position<op.steps.length?`<a class="sign ahead" href="${at(position+1)}" aria-label="${position?'Next step':'Start at step 1'}"><span>${position?'Step '+(position+1):'Start at step 1'}</span>${!position?`<span class="mini">Step ${op.steps[0].number}</span>`:''}${icon('next')}</a>`:'';
    return `<header><nav class="wrap" aria-label="Code trails">
      <a class="brand" href="${at(0)}" aria-label="fvdep statement">${logo}fvdep</a>
      <div class="choose"><select aria-label="Choose an operation">${operations.map(o=>`<option value="${o.id}" ${o===op?'selected':''}>${esc(o.id)}</option>`).join('')}</select>${icon('chevron')}</div>
      <a class="home-link${!step&&!comparing?' here':''}" href="${at(0)}">${icon('marker')}Statement</a>
      <button class="compare${comparing?' here':''}" data-compare>${icon(comparing?'close':'map')}${comparing?'Close comparison':'Compare steps'}</button>
      <div class="signs">${back}${next}</div>
    </nav></header>`;
  }
  function heroText() {
    if (comparing) return `<div class="legend">${icon('map')}${esc(op.id)}</div>
      <h1>Compare ${op.steps.length===1?'programs':`all ${op.steps.length} steps`}</h1>
      <p>${sizes().length?'Higher means more lines. Farther right means faster.':esc(op.note||'Speed has not been measured.')}</p>
      <div class="numbers">${summary()}</div>`;
    if (!step) return `<div class="legend">${icon('book')}${esc(op.standard)}</div>
      <h1>${esc(op.title)}</h1><p>${esc(op.statement.short)}</p>
      <div class="example">Example <b>${esc(op.example.input)}</b>${icon('speed')}<b>${esc(op.example.result)}</b></div>`;
    return `<div class="legend">${icon('hut')}Step ${position} of ${op.steps.length} ${stat(step.proof.status)}</div>
      <h1>${esc(step.title)}</h1><p>${esc(step.idea)}</p>
      <div class="numbers"><span><b>${step.lines}</b> lines</span>
      <span>${speed(step)?`<b>${fmt(speed(step))}</b> MB/s`:'Speed not measured'}</span>
      ${comparison(step,op.steps[position-2])}</div>`;
  }
  function comparison(s,ref) {
    const r=ratio(s,ref);
    if (!r) return '';
    if (speed(s)<speed(ref)) return `<span><b>${Math.round(100*(1-speed(s)/speed(ref)))}%</b> slower than step ${ref.number}</span>`;
    return `<span><b>${r}×</b> the speed of step ${ref.number}</span>`;
  }
  function summary() {
    const available=op.steps.filter(s=>speed(s));
    if (available.length<2) return '';
    const first=available[0], last=available.at(-1);
    return `<span>Step ${last.number}</span>${comparison(last,first)}`;
  }
  function controls() {
    const list=sizes();
    return `<div class="guide-key"><div class="wrap">${list.length?`
      <div class="axes">${icon('speed')}Speed in MB/s <span>(log scale)</span></div>
      <div class="jump">${icon('hut')}Select a hut to open a step</div>
      <div class="inputs" role="group" aria-label="Input size"><span>Input</span>${list.map(n=>`<button data-size="${n}" aria-label="${Number(n).toLocaleString('en-US')} bytes" aria-pressed="${n===size}">${sizeName(n)}</button>`).join('')}</div>`:
      `<span>Speed has not been measured.</span><a class="solo" href="${at(1)}">${icon('hut')}Step 1: ${esc(op.steps[0].title)}</a>`}
      </div></div>`;
  }
  function report() {
    if(!sizes().length) return '';
    const missing=op.steps.filter(s=>!s.speed[size]),falls=op.steps.filter((s,i)=>speed(s)<speed(op.steps[i-1]));
    if(!missing.length&&!falls.length) return '';
    return `<div class="notice"><div class="wrap">${icon('trail')}<span>${missing.length?`No ${sizeName(size)} measurement for ${missing.length===1?'step':'steps'} ${missing.map(s=>`<a href="${at(s.number)}">${s.number}</a>`).join(', ')}. `:''}${falls.map(s=>`At ${sizeName(size)}, <a href="${at(s.number)}">step ${s.number}</a> is slower than step ${s.number-1} (${fmt(speed(s))} vs ${fmt(speed(op.steps[s.number-2]))} MB/s).`).join(' ')}</span></div></div>`;
  }
  function statement() {
    const st=op.statement;
    return `<section aria-label="The statement" class="statement">
      <div class="section-title"><h2>The statement</h2><div class="links">${action('statement','Full statement in Lean','code')}${action('helpers','Helpers ('+st.helpers.length+')','book')}</div></div>
      <p class="lead">${esc(st.says)}</p>
      <div class="pair-row column-titles"><div>In words</div><div>In Lean</div></div>
      ${st.clauses.map(c=>`<div class="pair-row clause"><p>${esc(c.plain)}</p>${lean(c.lean)}</div>`).join('')}
      <div class="only"><div>${stat(st.only.status)}<p>${esc(st.only.plain)}</p></div>${action('only','See the theorem','book')}</div>
      ${op.note?`<p>${esc(op.note)}</p>`:''}
      <a class="sign ahead" href="${at(1)}">Step 1: ${esc(op.steps[0].title)} ${icon('next')}</a>
    </section>`;
  }
  function source() {
    const diff = display==='changes' && step.change;
    const data = diff?step.change:step.code.split('\n').map(text=>({text,kind:'same'}));
    const html=markup(data.map(row=>row.text).join('\n')).split('\n');
    const lines=data.map(({kind},i)=>`<span class="code-line ${kind}" data-line="${diff?({added:'+',removed:'−',same:''})[kind]:i+1}">${html[i]}</span>`).join('\n');
    return `<div class="source-head"><button data-display="program" aria-pressed="${!diff}">${icon('code')}Lean program</button>
      ${step.change?`<button data-display="changes" aria-pressed="${!!diff}">${icon('fork')}Changes from step ${position-1}</button>`:''}
      ${diff?`<span class="diff-label">+ added &nbsp; − removed</span>`:''}
      </div><pre tabindex="0" aria-label="${diff?'Changes':'Program'}"><code>${lines}</code></pre>`;
  }
  function program() {
    const st=step.proof;
    return `<section class="program"><aside>
      <h2>Why this step?</h2><p>${esc(step.why)}</p>
      <h3>What you need to know</h3><p>${esc(step.learn)}</p>
      <div class="assurance">${stat(st.status)}<p>${st.status==='proven'?'A machine checked the proof against the statement.':esc(st.status)}</p>
      ${action('proof','See the theorem','book')}
      </div><a class="back-to-statement" href="${at(0)}">${icon('marker')}Read the statement</a>
    </aside><div class="source">${source()}</div></section>`;
  }
  function table() {
    const records = op.steps.map(s=>{
      const m = s.speed[size];
      return `<tr data-row="${s.number}" ${s===step?'class="selected"':''}><th scope="row"><a href="${at(s.number)}"><span class="tag">${s.number}</span>${esc(s.title)}</a></th><td>${s.lines}</td><td>${m?fmt(speed(s)):'Not measured'}</td><td>${ratio(s,op.steps[0])?ratio(s,op.steps[0])+'×':'—'}</td><td>${m?fmt(m.milliseconds):'—'}</td><td>${m?fmt(m.memoryMiB):'—'}</td><td>${stat(s.proof.status)}</td></tr>`;
    }).join('');
    return `<section class="tableview"><h2>Step measurements${sizes().length?' at '+sizeName(size):''}</h2>
      <div class="scroll" tabindex="0"><table><thead><tr><th>Program</th><th>Lines</th><th>MB/s</th><th>vs step 1</th><th>Time (ms)</th><th>Process (MiB)</th><th>Proof</th></tr></thead><tbody>${records}</tbody></table></div>
      ${sizes().length?`<p>Input: ${Number(size).toLocaleString('en-US')} bytes. Memory is for the whole process.</p>`:''}
      <p>Proven means that a machine checked the proof against the statement.</p></section>`;
  }
  function modal(name) {
    const st=op.statement, pane=found('dialog');
    const theorem = proof=>`${stat(proof.status)}${proof.status==='proven'?'<p>A machine checked this proof.</p>':''}${proof.plain?`<p>${esc(proof.plain)}</p>`:''}<p class="theorem-name">${esc(proof.theorem)}</p>${lean(proof.statement)}${proof.lines?`<p>${proof.lines} lines of proof.</p>`:''}`;
    const [title,body]= name==='statement'?['Full statement in Lean',`<p>${esc(st.says)}</p>${lean(st.lean)}${lean(st.correctLean)}<button class="plain" data-open="helpers">${icon('book')}Helpers</button>`]:name==='helpers'?['Helpers',st.helpers.map(h=>`<h3>${esc(h.name)}</h3>${lean(h.lean)}`).join('')]:name==='only'?['One correct result',theorem(st.only)]:['Proof of correctness',theorem(step.proof)];
    pane.innerHTML=`<div class="modal-top"><h2>${title}</h2><form method="dialog"><button aria-label="Close">${icon('close')}</button></form></div>${body}`;
    pane.setAttribute('aria-label',title);
    if(!pane.open) pane.showModal();
    else pane.querySelector('form button').focus();
    pane.scrollTop=0;
  }
  function draw() {
    const plot=found('.plot');
    const cap=found('.caption');
    const compactOverview=comparing&&plot.clientWidth>=900;
    const needed=cap.offsetHeight+(compactOverview?182:208);
    found('.plate').style.setProperty('--elevation',Math.max(compactOverview?285:420,needed)+'px');
    const art=found('.panorama');
    const sun=found('#sun');
    // Keep the sun circular when the illustration changes aspect ratio.
    const aspect=art.clientWidth/1440/(art.clientHeight/400);
    sun.setAttribute('rx',74/Math.sqrt(aspect));
    sun.setAttribute('ry',74*Math.sqrt(aspect));
    plot.innerHTML=TrailMap.survey(plot.clientWidth,plot.clientHeight,op,size,position,cap.offsetHeight,compactOverview);
    const tip=found('.tip');
    for (const hut of plot.querySelectorAll('.hut')) {
      const s=op.steps.find(step=>step.number===+hut.dataset.num);
      hut.setAttribute('aria-label',`Step ${s.number}: ${s.title}. ${s.lines} lines, ${fmt(speed(s))} MB/s`);
      const row=found('[data-row="'+s.number+'"]');
      if (row) {
        const on=()=>hut.classList.add('highlight');
        const off=()=>hut.classList.remove('highlight');
        row.onmouseenter=row.onfocusin=on;
        row.onmouseleave=row.onfocusout=off;
      }
      const hide=()=>{tip.hidden=true;row?.classList.remove('highlight');};
      const show=()=>{
        row?.classList.add('highlight');
        tip.innerHTML=`<strong>${s.number}. ${esc(s.title)}</strong><span>${s.lines} lines &nbsp; ${fmt(speed(s))} MB/s</span>`;
        tip.hidden=false;
        const r=hut.querySelector('.marker').getBoundingClientRect(),box=plot.getBoundingClientRect();
        const w=tip.offsetWidth,h=tip.offsetHeight;
        const x=(r.left+r.right-w)/2,y=(r.top+r.bottom-h)/2;
        const markers=[...plot.querySelectorAll('.marker')].map(m=>m.getBoundingClientRect());
        const slots=[[x,r.top-h-7],[x,r.bottom+7],[r.right+9,y],[r.left-w-9,y]];
        const fits=([a,b])=>a>8&&a+w<box.right-8&&b>box.top+4&&b+h<box.bottom-5&&
          !markers.some(m=>m.left<a+w&&m.right>a&&m.top<b+h&&m.bottom>b);
        const [left,top]=slots.find(fits)||slots[r.top-box.top>h+10?0:1];
        tip.style.left=Math.max(8,Math.min(left-box.left,box.width-w-8))+'px';
        tip.style.top=top-box.top+'px';
      };
      hut.addEventListener('mouseenter',show);
      hut.addEventListener('mouseleave',hide);
      hut.addEventListener('focus',show);
      hut.addEventListener('blur',hide);
    }
    tip.hidden=true;
  }
  function render() {
    const [id,part]=location.hash.slice(1).split('/');
    op=operations.find(o=>o.id===id)||operations[0];
    step=op.steps.find(s=>s.number===+part);
    position=step?.number||0;
    comparing=new URLSearchParams(location.search).has('compare');
    if(sizes().length&&!sizes().includes(size)) size=sizes().includes('1000000')?'1000000':sizes()[0];
    if(!step?.change) display='program';
    document.title=`${op.id}: ${comparing?'Compare steps':step?step.title:'Statement'} | fvdep`;
    atlas.innerHTML=`${header()}<main class="${comparing?'overview':''}">
      <section class="plate ${!step&&!comparing?'intro':''}" aria-label="Trail profile">
        ${art}<div class="caption wrap">${heroText()}</div>
        <div class="plot"></div><div hidden role="tooltip" class="tip"></div>
      </section>${controls()}${report()}
      <div class="wrap pages">${comparing?table():step?program():statement()}</div>
    </main><footer class="wrap">${icon('peak')}${sizes().length?`Measured on ${esc(measured.date)} with ${esc(measured.processor)}`:esc(op.standard)}</footer><dialog></dialog>`;
    draw();
  }
  function navigate(hash,showMap=false) {
    history.pushState({},'',location.pathname+(showMap?'?compare':'')+hash);
    render();
    scrollTo(0,0);
  }
  atlas.addEventListener('change',event=>{
    if (event.target.matches('select')) navigate(`#${event.target.value}/0`);
  });
  atlas.addEventListener('click',event=>{
    if (event.metaKey||event.ctrlKey||event.altKey||event.shiftKey||event.button!==0) return;
    const link=event.target.closest('a[href^="#"]');
    if (link) {
      event.preventDefault();
      navigate(link.getAttribute('href'));
      if (!event.detail) {
        const title=found('h1'); title.tabIndex=-1; title.focus({preventScroll:true});
      }
      return;
    }
    const btn=event.target.closest('button');
    if(!btn) return;
    if(btn.dataset.open) modal(btn.dataset.open);
    else if(btn.hasAttribute('data-compare')) {
      navigate(at(position),!comparing);
      if(!event.detail) found('[data-compare]').focus();
    } else if(btn.dataset.size) {
      size=btn.dataset.size;
      render(); found(`[data-size="${size}"]`).focus({preventScroll:true});
    } else if(btn.dataset.display) {
      display=btn.dataset.display;
      found('.source').innerHTML=source();
      found(`[data-display="${display}"]`).focus({preventScroll:true});
    }
  });
  window.addEventListener('popstate',render);
  window.addEventListener('resize',draw);
  window.addEventListener('keydown',e=>{
    if (found('dialog').open) return;
    if (e.key==='Escape') {
      if(!found('.tip').hidden) found('.tip').hidden=true;
      else if(comparing) navigate(at(position));
    }
    if(e.metaKey||e.ctrlKey||e.altKey||e.shiftKey||e.target.closest('select,pre,.scroll'))return;
    const delta=e.key==='ArrowLeft'?-1:e.key==='ArrowRight'?1:0;
    if (delta&&position+delta>=0&&position+delta<=op.steps.length) {
      e.preventDefault(); navigate(at(position+delta));
    }
  });
  render();
  document.fonts.ready.then(draw);
})();
