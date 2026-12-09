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
 * Fill `el` (a monospace block) with `text(columns)`, laid out for as many columns as fit in it,
 * at most `max` (long lines are hard to read), and lay it out again when its width changes.
 */
export function fitColumns<E extends HTMLElement>(el: E, text: (columns: number) => string, max = 80): E {
  let cols = 0;
  const fill = () => {
    const probe = h('span', { style: 'position:absolute;visibility:hidden;white-space:pre' }, '0'.repeat(50));
    el.append(probe);
    const ch = probe.getBoundingClientRect().width / 50;
    probe.remove();
    const cs = getComputedStyle(el);
    const inner = el.clientWidth - parseFloat(cs.paddingLeft) - parseFloat(cs.paddingRight);
    const n = ch > 0 && inner > 0 ? Math.min(max, Math.max(30, Math.floor(inner / ch) - 1)) : max;
    if (n !== cols) { cols = n; el.textContent = text(n); }
  };
  el.textContent = text(max);
  new ResizeObserver(fill).observe(el);
  return el;
}
