// Glossary popovers for the `{{cNN.key}}` markers in chapter HTML. The build renders a marker as
//   <span class="gloss"><button class="gloss-term" aria-describedby="gloss-N">label</button>
//     <span class="gloss-text" id="gloss-N" hidden>definition</span></span>
// so a screen reader announces the definition with the button. For sighted readers one shared
// popover, fixed to the viewport and appended to <body>, shows the definition on hover, on
// keyboard focus and on tap; living outside the prose, it is not clipped by the scrolling and
// masked wrappers of tables. Escape, a tap elsewhere, or leaving the term closes it.

let popover: HTMLDivElement | null = null;
let current: HTMLButtonElement | null = null;
let pinned = false;
let hideTimer = 0;

function ensurePopover(): HTMLDivElement {
  if (popover) return popover;
  popover = document.createElement('div');
  popover.className = 'gloss-popover';
  popover.setAttribute('role', 'tooltip');
  popover.hidden = true;
  popover.addEventListener('pointerenter', () => window.clearTimeout(hideTimer));
  popover.addEventListener('pointerleave', () => { if (!pinned) scheduleHide(); });
  document.body.appendChild(popover);
  return popover;
}

function place(term: HTMLElement, box: HTMLElement): void {
  const margin = 8;
  const rect = term.getBoundingClientRect();
  box.style.left = '0px';
  box.style.top = '0px';
  const width = box.offsetWidth;
  const height = box.offsetHeight;
  const left = Math.min(Math.max(margin, rect.left), window.innerWidth - width - margin);
  const below = rect.bottom + 6;
  const top = below + height + margin > window.innerHeight && rect.top - height - 6 > margin
    ? rect.top - height - 6 : below;
  box.style.left = `${Math.max(margin, left)}px`;
  box.style.top = `${top}px`;
}

function show(term: HTMLButtonElement, pin: boolean): void {
  window.clearTimeout(hideTimer);
  const text = term.parentElement?.querySelector('.gloss-text');
  if (!text) return;
  const box = ensurePopover();
  if (current && current !== term) current.setAttribute('aria-expanded', 'false');
  current = term;
  pinned = pin;
  box.innerHTML = text.innerHTML;
  box.hidden = false;
  term.setAttribute('aria-expanded', 'true');
  place(term, box);
}

export function hideGlossary(): void {
  window.clearTimeout(hideTimer);
  if (popover) popover.hidden = true;
  current?.setAttribute('aria-expanded', 'false');
  current = null;
  pinned = false;
}

function scheduleHide(): void {
  window.clearTimeout(hideTimer);
  hideTimer = window.setTimeout(hideGlossary, 180);
}

function termOf(target: EventTarget | null): HTMLButtonElement | null {
  return target instanceof Element ? target.closest<HTMLButtonElement>('button.gloss-term') : null;
}

/** Wire the glossary markers under `root`; returns the cleanup function. */
export function attachGlossary(root: HTMLElement | null): () => void {
  if (!root) return () => {};
  const over = (event: PointerEvent) => {
    const term = termOf(event.target);
    if (term && event.pointerType === 'mouse' && !(pinned && current === term)) show(term, false);
  };
  const out = (event: PointerEvent) => {
    const term = termOf(event.target);
    if (term && term === current && !pinned && !(event.relatedTarget instanceof Node && term.contains(event.relatedTarget))) scheduleHide();
  };
  const click = (event: MouseEvent) => {
    const term = termOf(event.target);
    if (!term) return;
    event.preventDefault();
    if (current === term && pinned) hideGlossary();
    else show(term, true);
  };
  const focusIn = (event: FocusEvent) => {
    const term = termOf(event.target);
    if (term && term.matches(':focus-visible')) show(term, false);
  };
  const focusOut = (event: FocusEvent) => {
    if (termOf(event.target) === current && !pinned) scheduleHide();
  };
  const outside = (event: PointerEvent) => {
    if (!current || !(event.target instanceof Node)) return;
    if (current.contains(event.target) || popover?.contains(event.target)) return;
    hideGlossary();
  };
  const key = (event: KeyboardEvent) => { if (event.key === 'Escape' && current) { current.focus(); hideGlossary(); } };
  const reposition = () => { if (current && popover && !popover.hidden) place(current, popover); };
  root.addEventListener('pointerover', over);
  root.addEventListener('pointerout', out);
  root.addEventListener('click', click);
  root.addEventListener('focusin', focusIn);
  root.addEventListener('focusout', focusOut);
  document.addEventListener('pointerdown', outside);
  document.addEventListener('keydown', key);
  window.addEventListener('scroll', reposition, { passive: true, capture: true });
  window.addEventListener('resize', reposition);
  return () => {
    root.removeEventListener('pointerover', over);
    root.removeEventListener('pointerout', out);
    root.removeEventListener('click', click);
    root.removeEventListener('focusin', focusIn);
    root.removeEventListener('focusout', focusOut);
    document.removeEventListener('pointerdown', outside);
    document.removeEventListener('keydown', key);
    window.removeEventListener('scroll', reposition, { capture: true });
    window.removeEventListener('resize', reposition);
    hideGlossary();
  };
}
