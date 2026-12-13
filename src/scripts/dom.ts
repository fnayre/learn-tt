// Tiny DOM helper shared by the interactive widgets.
export const h = <K extends keyof HTMLElementTagNameMap>(tag: K, props: Record<string, string> = {}, ...kids: (Node | string)[]) => {
  const el = document.createElement(tag);
  for (const [k, v] of Object.entries(props)) {
    if (k === 'class') el.className = v; else el.setAttribute(k, v);
  }
  el.append(...kids);
  return el;
};

/**
 * Lay out the arrow chains (.pi-chain) under root: a chain that fits the width of its list item
 * stays on one line (moving to the next line whole if it must), and a longer one goes one binder
 * per line (.broken). Call again when the width changes; hidden chains are left as they are.
 */
export function fitChains(root: HTMLElement) {
  for (const el of root.querySelectorAll<HTMLElement>('.pi-chain')) {
    el.classList.remove('broken');
    if (!el.getClientRects().length) continue;
    const box = el.closest('li') ?? el.parentElement!;
    const cs = getComputedStyle(box);
    const room = box.clientWidth - parseFloat(cs.paddingLeft) - parseFloat(cs.paddingRight);
    if (el.getBoundingClientRect().width > room) el.classList.add('broken');
  }
}
