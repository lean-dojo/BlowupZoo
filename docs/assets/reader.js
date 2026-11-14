(() => {
  'use strict';
  const $ = id => document.getElementById(id);
  const all = (q, root=document) => [...root.querySelectorAll(q)];
  // Keep source text intact: copying an excerpt must reproduce the archive.
  const leanKeywords=new Set(('theorem lemma def abbrev opaque axiom example instance structure class inductive coinductive where extends deriving namespace end section variable variables universe universes open export import noncomputable private protected public scoped local attribute set_option in include omit notation infix infixl infixr prefix postfix macro syntax elab initialize mutual by fun let have show suffices if then else match with do return for while try catch finally true false Prop Type Sort').split(' '));
  const leanTactics=new Set(('exact apply refine intro intros rintro obtain rcases cases case induction constructor left right use exists specialize generalize revert rename_i clear change convert congr ext funext dsimp simp simpa simp_all only aesop omega linarith nlinarith norm_num ring ring_nf field_simp positivity norm_cast exact_mod_cast push_cast rw rfl trivial assumption contradiction exfalso by_contra by_cases decide native_decide classical unfold split repeat first all_goals any_goals fail_if_success guard_target guard_hyp trace_state done sorry admit cas cega derive integrate').split(' '));
  const leanTypes=new Set(['ℝ','ℕ','ℤ','ℚ','ℂ','Bool','Nat','Int','Rat','Float','String','Char','Unit','Fin','Set','Function']);
  const leanIdentifier=/^[\p{L}\p{Nl}_][\p{L}\p{M}\p{N}_'!?]*(?:\.[\p{L}\p{Nl}_][\p{L}\p{M}\p{N}_'!?]*)*/u;
  const highlighted=new WeakMap();
  function highlightLean(code){
    const source=code.textContent;
    if(highlighted.get(code)===source)return;
    const fragment=document.createDocumentFragment();let i=0,plain='';
    function flush(){if(plain){fragment.append(document.createTextNode(plain));plain='';}}
    function token(kind,text){flush();const span=document.createElement('span');span.className='lean-token lean-'+kind;span.textContent=text;fragment.append(span);}
    while(i<source.length){
      const start=i,rest=source.slice(i);let match;
      if(rest.startsWith('--')){
        const end=source.indexOf('\n',i);i=end<0?source.length:end;token('comment',source.slice(start,i));
      }else if(rest.startsWith('/-')){
        i+=2;let depth=1;
        while(i<source.length&&depth){if(source.startsWith('/-',i)){depth++;i+=2;}else if(source.startsWith('-/',i)){depth--;i+=2;}else i++;}
        token('comment',source.slice(start,i));
      }else if(source[i]==='"'){
        i++;while(i<source.length){if(source[i]==='\\'){i+=Math.min(2,source.length-i);}else if(source[i++]==='"')break;}
        token('string',source.slice(start,i));
      }else if(source[i]==='«'){
        const end=source.indexOf('»',i+1);i=end<0?source.length:end+1;token('name',source.slice(start,i));
      }else if((match=rest.match(/^(?:0[xX][\da-fA-F]+|0[bB][01]+|\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)/))){
        i+=match[0].length;token('number',match[0]);
      }else if((match=rest.match(leanIdentifier))){
        const name=match[0],last=name.split('.').at(-1);i+=name.length;
        const kind=leanKeywords.has(name)?'keyword':leanTactics.has(name)?'tactic':leanTypes.has(name)||/^\p{Lu}/u.test(last)?'type':'name';
        token(kind,name);
      }else if((match=rest.match(/^(?:@\[|:=|=>|->|<-|[∀∃λ→←↔⇒⟨⟩∈∉⊆⊂⊇∧∨¬≤≥≠≃≅⊢⊤⊥∞∫∑∏‖|=+*/^:<>-])/))){
        i+=match[0].length;token('operator',match[0]);
      }else{plain+=source[i++];}
    }
    flush();code.replaceChildren(fragment);code.classList.add('language-lean');highlighted.set(code,source);
  }
  function highlightCode(root){
    all('code',root).forEach(code=>{
      if(code.closest('[hidden],.json,.bash,.sh,.shell,.text')||code.id==='source-revision')return;
      highlightLean(code);
    });
  }
  highlightCode($('paper'));
  function revealCurrentPaper(){
    const switcher=document.querySelector('.paper-switcher');
    const current=switcher?.querySelector('[aria-current="page"]');
    if(!current)return;
    const strip=switcher.getBoundingClientRect(), tab=current.getBoundingClientRect();
    if(tab.left<strip.left||tab.right>strip.right)
      switcher.scrollLeft+=tab.left-strip.left-(switcher.clientWidth-tab.width)/2;
  }
  revealCurrentPaper();addEventListener('resize',revealCurrentPaper);
  const safeGet = key => {try{return localStorage.getItem('dg-reader-'+key);}catch{return null;}};
  const safeSet = (key,value) => {try{localStorage.setItem('dg-reader-'+key,value);}catch{}};
  function open(id){if(!$(id).open)$(id).showModal();}
  function toast(message){$('toast').textContent=message;$('toast').classList.add('visible');setTimeout(()=>$('toast').classList.remove('visible'),2200);}
  all('[data-close]').forEach(b=>b.addEventListener('click',()=>b.closest('dialog').close()));
  all('dialog').forEach(d=>d.addEventListener('click',e=>{if(e.target===d){const r=d.getBoundingClientRect();if(e.clientX<r.left||e.clientX>r.right||e.clientY<r.top||e.clientY>r.bottom)d.close();}}));
  const mobile=()=>matchMedia('(max-width:850px)').matches;
  function syncContents(){const hidden=mobile()?!document.body.classList.contains('mobile-contents'):document.body.classList.contains('contents-hidden');$('contents').inert=hidden;$('contents-toggle').setAttribute('aria-expanded',String(!hidden));}
  function toggleContents(){if(mobile())document.body.classList.toggle('mobile-contents');else document.body.classList.toggle('contents-hidden');syncContents();}
  syncContents();addEventListener('resize',syncContents);
  $('contents-toggle').addEventListener('click',toggleContents);
  $('mobile-scrim').addEventListener('click',toggleContents);
  $('toc').addEventListener('click',e=>{if(e.target.closest('a')&&mobile()){document.body.classList.remove('mobile-contents');syncContents();}});
  function setDetail(level){$('detail-level').value=level;$('detail-value').textContent=level+' / 4';all('details[data-tier]').forEach(d=>d.open=+d.dataset.tier<=level);}
  $('detail-level').addEventListener('input',e=>setDetail(+e.target.value));setDetail(2);
  $('detail-help').addEventListener('click',()=>open('help-dialog'));
  $('settings-open').addEventListener('click',()=>open('settings-dialog'));
  function setTheme(theme){if(!['light','sepia','dark'].includes(theme))theme='light';document.documentElement.dataset.theme=theme;all('[data-theme]').filter(x=>x.tagName==='BUTTON').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.theme===theme)));safeSet('theme',theme);}
  all('button[data-theme]').forEach(b=>b.addEventListener('click',()=>setTheme(b.dataset.theme)));
  setTheme(safeGet('theme')||'light');
  function setFont(size){size=Math.min(22,Math.max(16,+size||18));document.documentElement.style.setProperty('--text-size',size+'px');$('font-size').value=size;$('font-size-value').textContent=size+' px';safeSet('size',String(size));}
  setFont(safeGet('size')||18);$('font-size').addEventListener('input',e=>setFont(e.target.value));
  $('print-paper').addEventListener('click',()=>window.print());
  let printState=[];
  window.addEventListener('beforeprint',()=>{printState=all('details').map(d=>[d,d.open]);printState.forEach(([d])=>d.open=true);});
  window.addEventListener('afterprint',()=>printState.forEach(([d,state])=>d.open=state));
  // Index the source text before MathJax adds its accessible duplicates.
  const clean = text => text.replace(/\\(?:begin|end|label|tag)\{[^}]*\}/g,' ').replace(/\\[a-zA-Z]+/g,' ').replace(/[{}\\]/g,'').replace(/\s+/g,' ').trim();
  const index=all('#article section[id]').map(sec=>{
    const h=[...sec.children].find(x=>/^H[234]$/.test(x.tagName));
    if(!h)return null;
    const own=[...sec.children].filter(x=>x.tagName!=='SECTION').map(x=>x.textContent).join(' ');
    return {id:sec.id,title:clean(h.textContent.replace(/§$/,'')),text:clean(own)};
  }).filter(Boolean);
  function search(){const query=$('search-input').value.trim().toLocaleLowerCase();const results=query?index.filter(x=>(x.title+' '+x.text).toLocaleLowerCase().includes(query)):index.filter(x=>$(x.id).classList.contains('level1'));
    $('search-results').replaceChildren();$('search-status').textContent=query?(results.length+' section'+(results.length===1?'':'s')+' found'):'Browse the main sections, or type a search term.';
    results.slice(0,40).forEach(item=>{const a=document.createElement('a');a.href='#'+item.id;const title=document.createElement('strong');title.textContent=item.title;const desc=document.createElement('span');const pos=query?item.text.toLocaleLowerCase().indexOf(query):0;const start=Math.max(0,pos-65);const excerpt=(start?'…':'')+item.text.slice(start,start+210)+(start+210<item.text.length?'…':'');
      if(query&&excerpt.toLocaleLowerCase().includes(query)){const p=excerpt.toLocaleLowerCase().indexOf(query);desc.append(document.createTextNode(excerpt.slice(0,p)));const mark=document.createElement('mark');mark.textContent=excerpt.slice(p,p+query.length);desc.append(mark,document.createTextNode(excerpt.slice(p+query.length)));}else desc.textContent=excerpt;
      a.append(title,desc);a.addEventListener('click',()=>{$('search-dialog').close();revealTarget(item.id);});$('search-results').append(a);});
    if(!results.length){const p=document.createElement('p');p.textContent='No matching section. Try a broader term such as “energy”, “profile”, or “time”.';$('search-results').append(p);}}
  function openSearch(){open('search-dialog');search();$('search-input').focus();}
  $('search-open').addEventListener('click',openSearch);$('search-input').addEventListener('input',search);
  document.addEventListener('keydown',e=>{if((e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='k'){e.preventDefault();openSearch();}if(e.key==='Escape'&&document.body.classList.contains('mobile-contents'))toggleContents();});
  function revealTarget(id){const target=$(decodeURIComponent(id));if(!target)return;for(let p=target;p;p=p.parentElement)if(p.tagName==='DETAILS')p.open=true;}
  window.addEventListener('hashchange',()=>revealTarget(location.hash.slice(1)));
  if(location.hash)revealTarget(location.hash.slice(1));
  window.addEventListener('reader-math-ready',()=>{if(location.hash){revealTarget(location.hash.slice(1));const target=$(decodeURIComponent(location.hash.slice(1)));if(target)target.scrollIntoView({behavior:'instant',block:'start'});}updateProgress();});
  const chapterLinks=all('.toc-main');const chapters=chapterLinks.map(a=>$(a.hash.slice(1))).filter(Boolean);
  const subsectionLinks=all('#toc .toc-sub');
  const subsections=subsectionLinks.map(link=>({link,target:$(link.hash.slice(1))})).filter(item=>item.target);
  const chapterGroups=chapterLinks.map((link,index)=>{
    const children=[];
    for(let next=link.nextElementSibling;next&&next.classList.contains('toc-sub');next=next.nextElementSibling)children.push(next);
    if(!children.length)return null;
    const group=document.createElement('div');group.className='toc-chapter';
    const heading=document.createElement('div');heading.className='toc-chapter-heading';
    const list=document.createElement('div');list.className='toc-subsections';list.id='toc-subsections-'+index;
    const button=document.createElement('button');button.type='button';button.className='toc-chapter-toggle';button.setAttribute('aria-controls',list.id);
    const chevron=document.createElement('span');chevron.setAttribute('aria-hidden','true');chevron.textContent='›';button.append(chevron);
    link.before(group);heading.append(link,button);list.append(...children);group.append(heading,list);
    const entry={link,list,button};
    button.addEventListener('click',()=>{chapterOverrides.set(link.hash,list.hidden);syncChapters();});
    return entry;
  }).filter(Boolean);
  const chapterOverrides=new Map();let activeChapterHash=null;let contentsMobile=mobile();
  function syncChapters(){
    chapterGroups.forEach(({link,list,button})=>{
      const expanded=chapterOverrides.has(link.hash)?chapterOverrides.get(link.hash):link.hash===activeChapterHash;
      list.hidden=!expanded;button.setAttribute('aria-expanded',String(expanded));
      button.setAttribute('aria-label',(expanded?'Hide':'Show')+' subsections for '+link.textContent.trim());
    });
  }
  let ticking=false;
  function updateProgress(){const topBoundary=document.querySelector(".toolbar").getBoundingClientRect().bottom+32;const max=document.documentElement.scrollHeight-innerHeight;const ratio=max>0?Math.min(1,Math.max(0,scrollY/max)):0;$('reading-progress').style.width=(ratio*100)+'%';let active=null;for(const chapter of chapters){if(chapter.getBoundingClientRect().top<=topBoundary)active=chapter;else break;}
    if(max>0&&max-scrollY<=2)active=chapters.at(-1)||active;
    const nextHash=active?'#'+active.id:null;const nowMobile=mobile();
    if(nowMobile!==contentsMobile||(!nowMobile&&nextHash!==activeChapterHash))chapterOverrides.clear();
    activeChapterHash=nextHash;contentsMobile=nowMobile;
    let activeSubsection=null;
    if(active)for(const item of subsections){if(active.contains(item.target)&&item.target.getBoundingClientRect().top<=topBoundary)activeSubsection=item.link;}
    chapterLinks.forEach(a=>{const yes=a.hash===activeChapterHash;a.classList.toggle('active',yes);if(yes)a.setAttribute('aria-current','location');else a.removeAttribute('aria-current');});
    subsectionLinks.forEach(link=>{const yes=link===activeSubsection;link.classList.toggle('active',yes);if(yes)link.setAttribute('aria-current','location');else link.removeAttribute('aria-current');});syncChapters();ticking=false;}
  addEventListener('scroll',()=>{if(!ticking){ticking=true;requestAnimationFrame(updateProgress);}},{passive:true});addEventListener('resize',updateProgress);updateProgress();
  const notation=JSON.parse(document.getElementById('paper-notation')?.textContent || 'null') || [
    ['omega','\\(\\omega\\)','Physical vorticity, solving the original equation in physical space and time.','sec:introduction'],
    ['u','\\(u\\)','Origin-normalized physical velocity. Its spatial derivative is the Hilbert transform of the vorticity.','eq:hilbert'],
    ['normalized-vorticity','\\(w=\\widetilde\\omega\\)','Two names for the same normalized vorticity: w(y,τ) = a(τ)ω(ℓ(τ)y,t(τ)).','rescaling-derivation',['\\(w\\)','\\(\\widetilde\\omega\\)','\\(\\widetilde{\\omega}\\)','\\(\\tilde\\omega\\)','\\(\\tilde{\\omega}\\)']],
    ['normalized-velocity','\\(v=\\widetilde u\\)','Normalized velocity: v(y,τ) = (a(τ)/ℓ(τ))u(ℓ(τ)y,t(τ)), with v(0,τ) = 0. The letter v is also used locally for the perturbation velocity U_q.','rescaling-derivation',['\\(\\widetilde u\\)','\\(\\widetilde{u}\\)','\\(\\tilde u\\)','\\(\\tilde{u}\\)']],
    ['normalized-scales','\\(a,\\ell\\)','Scales in normalized time: a′ = c_ω a, ℓ′ = −c_l ℓ, and t′ = a. The physical vorticity is multiplied by 1/a, and physical position by ℓ. This a(τ) is distinct from the fixed transport parameter a = 1.','the-clock-and-the-reconstruction',['\\(a\\)','\\(\\ell\\)','\\(a(\\tau)\\)','\\(\\ell(\\tau)\\)']],
    ['physical-scales','\\(A(t),L(t)\\)','The same scales expressed in physical time: A(t) = a(τ(t)), L(t) = ℓ(τ(t)), where τ(t) is the inverse clock. Thus A(t)ω(L(t)y,t) = w(y,τ(t)).','the-clock-and-the-reconstruction',['\\(A,L\\)','\\(A(t)\\)','\\(L(t)\\)','\\(A\\)','\\(L\\)']],
    ['f0','\\(f_0\\)','The exact reference spline defined by the nodal data and the exact slope equations. It is the center of the stability estimates.','sec:profile'],
    ['candidate-profile','\\(\\widehat f_0\\)','The candidate spline using the stored proposed slopes, with the same exact nodal values as f₀. Certified slope-error bounds compare it with f₀.','exact-slopes-and-candidate-slopes',['\\(\\widehat{f}_0\\)','\\(\\widehat{f_0}\\)']],
    ['reference-residual','\\(F_0\\)','The stationary residual of the exact reference: F₀ = (c₀ + u₀′)f₀ − (c₀x + u₀)f₀′, with u₀ = U_f₀ and c₀ = −u₀(10)/10. It is the fixed forcing in the perturbation equation.','perturbation-equation-proof',['\\(F_{0}\\)']],
    ['candidate-residual','\\(F_c\\)','The same stationary-residual expression evaluated using the candidate spline, its Hilbert velocity, and its own endpoint normalization. Candidate-to-reference transfer bounds compare F_c and its derivatives with F₀ and its derivatives.','five-numerical-bounds',['\\(F_{c}\\)']],
    ['Omega','\\(\\Omega\\)','The exact stationary profile obtained as a limit of the normalized evolution. It is distinct from the reference spline.','convergence-to-a-stationary-profile'],
    ['q','\\(q\\)','The perturbation of the normalized vorticity about the exact reference: q = w − f₀ = ω̃ − f₀.','perturbation-equation-proof'],
    ['phi','\\(\\phi\\)','The singular positive weight in the vorticity energy. Near the origin it has an x⁻⁴ lower bound.','sec:weights'],
    ['psi','\\(\\psi\\)','The positive derivative-energy weight. It is combined with the vorticity energy with coefficient 1/50.','sec:weights'],
    ['tau','\\(\\tau\\)','Normalized time. The stable trajectory continues to τ = ∞ while physical time approaches a finite T.','the-clock-and-the-reconstruction'],
    ['epsilon','\\(\\varepsilon\\)','An upper bound for the weighted norm of the exact reference residual. The squared forcing budget bounds ε².','the-canonical-numbers'],
    ['R','\\(R\\)','The energy barrier radius; canonically R = 1/2000. The initial perturbation is chosen strictly inside this ball.','a-parameterized-energy-barrier'],
    ['X','\\(X\\)','The signed paired moment matrix. It need not be symmetric; its fourth-power trace controls a self-adjoint finite-rank operator.','prop:gram'],
    ['c','\\(c\\)','The common limiting normalization rate, with c = −U(10)/10 ≤ −67/100. Equal limiting rates give similarity exponent −1.','eq:stationarylimit']
  ];
  notation.forEach(([key,math,desc,context])=>{const dt=document.createElement('dt');dt.textContent=math;const dd=document.createElement('dd');dd.append(document.createTextNode(desc));const a=document.createElement('a');a.href='#'+context;a.textContent='See the definition in context →';a.addEventListener('click',()=>{$('notation-dialog').close();revealTarget(context);});dd.append(a);$('glossary').append(dt,dd);});
  const notationByMath=new Map();
  notation.forEach(n=>[n[1],...(n[4]||[])].forEach(math=>{
    const key=math.replace(/\s+/g,'');
    if(!notationByMath.has(key))notationByMath.set(key,n);
  }));
  function notationApplies(span,math){
    // Bare letters have other local meanings; their qualified aliases remain unambiguous.
    if(math==='\\(w\\)')return !!span.closest('#rescaling-derivation,#support-normalization-proof,#perturbation-equation-proof,#blowup-visualization,#integrable-speed-proof,#compatible-limits-proof,#sobolev-limit-proof,#stationary-limit-proof,#physical-blowup-proof,#initial-trace-proof,#time-differentiated-proof,#notation-across-proof');
    if(math==='\\(a\\)')return !!span.closest('#rescaling-derivation,#the-clock-and-the-reconstruction,#blowup-visualization,#physical-blowup-proof,#notation-across-proof');
    if(math==='\\(A\\)'||math==='\\(L\\)')return !!span.closest('#sec\\:theorem,#the-clock-and-the-reconstruction');
    return true;
  }
  all('#article .math.inline').forEach(span=>{const math=span.textContent.replace(/\s+/g,'');const n=notationByMath.get(math);if(!n||!notationApplies(span,math)||span.closest('a,button'))return;const button=document.createElement('button');button.type='button';button.className='notation-term';button.title=n[2];button.setAttribute('aria-label','Notation: '+n[0]+'. '+n[2]);span.replaceWith(button);button.append(span);button.addEventListener('click',()=>{open('notation-dialog');setTimeout(()=>all('#glossary dt')[notation.indexOf(n)].scrollIntoView({block:'center'}),20);});});
  $('notation-open').addEventListener('click',()=>open('notation-dialog'));
  let sourceData;
  function sourceLabel(source){
    if(/challenge/i.test(source.status))return /^theorem\b/m.test(source.code)?'Challenge statement · proof placeholder':'Challenge definition';
    if(/proof continues/i.test(source.status))return 'Statement excerpt';
    if(/^(Source declaration|Lean declaration)/.test(source.status))return 'Lean declaration';
    return source.status;
  }
  async function showSource(key){open('source-dialog');$('source-title').textContent='Loading declaration…';$('source-code').textContent='';$('source-copy').disabled=true;
    try{if(!sourceData){const response=await fetch(document.body.dataset.sources || 'assets/sources.json');if(!response.ok)throw Error('Source archive unavailable');sourceData=await response.json();}const source=sourceData[key];if(!source)throw Error('Declaration not found');$('source-title').textContent=source.name;$('source-revision').textContent=(source.revision || 'c8e689f2f09a836fca9119fd35854c1792e4747d').slice(0,12);$('source-status').textContent=sourceLabel(source);$('source-url').href=source.url;$('source-code').textContent=source.code;highlightLean($('source-code'));$('source-path').textContent=source.path+':'+source.line;$('source-copy').disabled=false;}
    catch(error){$('source-title').textContent='Source could not be loaded';$('source-code').textContent='Please open the pinned source repository from the page header.';$('source-status').textContent='Network error';$('source-url').href=document.querySelector('.repo-top').href;}}
  document.addEventListener('click',e=>{const b=e.target.closest('[data-source]');if(b)showSource(b.dataset.source);});
  $('source-copy').addEventListener('click',async()=>{try{await navigator.clipboard.writeText($('source-code').textContent);toast('Lean excerpt copied');}catch{toast('Select the excerpt to copy it in this browser.');}});
  let previewPanel=null,previewLink=null,previewNumber=0;
  function closePreview(){if(previewPanel)previewPanel.remove();if(previewLink){previewLink.setAttribute('aria-expanded','false');previewLink.removeAttribute('aria-controls');}previewPanel=null;previewLink=null;}
  document.addEventListener('click',e=>{
    const a=e.target.closest('a[data-preview]');if(!a||e.ctrlKey||e.metaKey||e.shiftKey||e.altKey)return;
    const target=$(a.dataset.preview);if(!target)return;e.preventDefault();
    const wasOpen=previewLink===a;closePreview();if(wasOpen)return;
    const copy=target.cloneNode(true);all('[id]',copy).forEach(n=>n.removeAttribute('id'));copy.removeAttribute('id');if(copy.getAttribute('role')==='listitem')copy.removeAttribute('role');all('button.notation-term',copy).forEach(n=>n.replaceWith(...n.childNodes));all('button,details,.permalink',copy).forEach(n=>n.remove());
    const panel=document.createElement('aside');panel.className='xref-inline';panel.id='reference-preview-'+(++previewNumber);panel.setAttribute('role','region');panel.setAttribute('aria-label','Reference preview: '+a.textContent);
    const top=document.createElement('div');top.className='xref-inline-top';const title=document.createElement('span');title.textContent='Reference · '+a.textContent;const close=document.createElement('button');close.type='button';close.textContent='×';close.setAttribute('aria-label','Close reference preview');close.addEventListener('click',()=>{closePreview();a.focus({preventScroll:true});});top.append(title,close);
    const go=document.createElement('a');go.href='#'+a.dataset.preview;go.textContent=target.classList.contains('csl-entry')?'Go to the reference →':'Go to the statement →';go.addEventListener('click',()=>{revealTarget(a.dataset.preview);closePreview();});
    panel.append(top,copy,go);highlightCode(copy);const anchor=a.closest('p,li,h2,h3')||a;if(anchor.tagName==='LI')anchor.append(panel);else anchor.insertAdjacentElement('afterend',panel);previewPanel=panel;previewLink=a;a.setAttribute('aria-expanded','true');a.setAttribute('aria-controls',panel.id);
  });
  document.addEventListener('keydown',e=>{if(e.key==='Escape'&&previewPanel){const link=previewLink;closePreview();if(link)link.focus({preventScroll:true});}});
})();
