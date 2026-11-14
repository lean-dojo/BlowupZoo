import { useEffect, useState } from 'react';

// Reading mode. "Plain" (the default) shows chapters with their details blocks closed, so the
// plain-words boxes, statements and figures carry the story; "Full" opens every details block.
// The choice is stored in localStorage and shared by every component that asks for it.
export type ReadingMode = 'plain' | 'full';
const STORAGE_KEY = 'fluid-book-reading-mode';
const listeners = new Set<(mode: ReadingMode) => void>();

export function storedReadingMode(): ReadingMode {
  try { return localStorage.getItem(STORAGE_KEY) === 'full' ? 'full' : 'plain'; } catch { return 'plain'; }
}

export function setReadingMode(mode: ReadingMode): void {
  try { localStorage.setItem(STORAGE_KEY, mode); } catch { /* localStorage may be unavailable */ }
  for (const listener of listeners) listener(mode);
}

export function useReadingMode(): [ReadingMode, (mode: ReadingMode) => void] {
  const [mode, setMode] = useState<ReadingMode>(storedReadingMode);
  useEffect(() => {
    listeners.add(setMode);
    const fromOtherTab = (event: StorageEvent) => { if (event.key === STORAGE_KEY) setMode(storedReadingMode()); };
    window.addEventListener('storage', fromOtherTab);
    return () => { listeners.delete(setMode); window.removeEventListener('storage', fromOtherTab); };
  }, []);
  return [mode, setReadingMode];
}

/** Open or close every details block under `root` to match the mode. */
export function applyReadingMode(root: ParentNode | null, mode: ReadingMode): void {
  if (!root) return;
  for (const details of root.querySelectorAll<HTMLDetailsElement>('details.details-block')) details.open = mode === 'full';
}

/** Open every details block that encloses `target` (or is `target`), innermost first. */
export function revealTarget(target: Element): void {
  let details: HTMLDetailsElement | null = target instanceof HTMLDetailsElement ? target : target.closest('details');
  while (details) {
    details.open = true;
    details = details.parentElement?.closest('details') ?? null;
  }
}

export function ReadingModeToggle() {
  const [mode, setMode] = useReadingMode();
  return <div className="reading-mode" role="group" aria-label="Reading mode">
    <button type="button" aria-pressed={mode === 'plain'} onClick={() => setMode('plain')}
      title="Derivations and proofs folded away">Plain</button>
    <button type="button" aria-pressed={mode === 'full'} onClick={() => setMode('full')}
      title="Every derivation and proof open">Full</button>
  </div>;
}
