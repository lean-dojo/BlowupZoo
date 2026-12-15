# Sharp Hölder bounds for the inviscid, unforced 2D Boussinesq equations in the upper half-plane

The vorticity is odd under horizontal reflection. Part I, Section 3 of Chen and Hou estimates differences of the
velocity gradient at pairs of points. The direction of the pair matters: a vertical strain difference uses a
horizontal seminorm as well as a vertical one.

[`Bounds.lean`](Bounds.lean) collects six inequalities for the integral constants. The shear bounds use the exact
anisotropy parameter of the weight, not its rounded decimal. [`SingularIntegral.lean`](Strain/Formal/SingularIntegral.lean)
identifies the rectangular integral in the mixed strain and applies the directional estimates to it.
This does not bound all the terms in the velocity remainder or discharge Part II,
Lemma 2.3 for a computed profile. The five [Part I theorems](../../README.md#chenhou-part-i) remain implications.
