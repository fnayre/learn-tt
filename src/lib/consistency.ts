// Chapter 15: type consistency, the relation of gradual typing.
//
// A ~ B when A and B agree wherever both are known: ? is consistent with every type, and two
// types built the same way are consistent when their parts are. Consistency is reflexive and
// symmetric but not transitive (Nat ~ ? and ? ~ Bool, but not Nat ~ Bool): that is why it can
// replace equality in the checker without making every program well typed.

import type { Type } from './syntax';
import { typeEq } from './syntax';

export const DYN: Type = { tag: 'Dyn' };

export function consistent(A: Type, B: Type): boolean {
  if (A.tag === 'Dyn' || B.tag === 'Dyn') return true;
  switch (A.tag) {
    case 'Arrow': return B.tag === 'Arrow' && consistent(A.from, B.from) && consistent(A.to, B.to);
    case 'Prod': case 'Sum': return B.tag === A.tag && consistent(A.left, B.left) && consistent(A.right, (B as typeof A).right);
    case 'Record':
      return B.tag === 'Record' && A.fields.length === B.fields.length &&
        A.fields.every((f, i) => f.label === B.fields[i].label && consistent(f.type, B.fields[i].type));
    default: return typeEq(A, B);
  }
}

/** Does T mention ? anywhere? */
export function hasDyn(T: Type): boolean {
  switch (T.tag) {
    case 'Dyn': return true;
    case 'Arrow': return hasDyn(T.from) || hasDyn(T.to);
    case 'Prod': case 'Sum': return hasDyn(T.left) || hasDyn(T.right);
    case 'Record': return T.fields.some((f) => hasDyn(f.type));
    default: return false;
  }
}

/**
 * The ground type of a type that is not ?: its outermost constructor, with ? for every part.
 * Bool, Nat and Unit are their own ground types; Nat → Bool has ground type ? → ?.
 * A value of type ? is a value of some ground type, tagged with it.
 */
export function ground(T: Type): Type {
  switch (T.tag) {
    case 'Arrow': return { tag: 'Arrow', from: DYN, to: DYN };
    case 'Prod': case 'Sum': return { tag: T.tag, left: DYN, right: DYN };
    case 'Record': return { tag: 'Record', fields: T.fields.map((f) => ({ label: f.label, type: DYN })) };
    default: return T;
  }
}

export const isGround = (T: Type) => T.tag !== 'Dyn' && typeEq(T, ground(T));
