# HolderConstants

Chen and Hou use six sharp Hölder bounds for the velocity in their study of the inviscid,
unforced 2D Boussinesq equations in the upper half-plane with horizontal reflection symmetry.
This library proves the bounds, not the existence of a blowup profile. The constants are the integrals of
Part I, Section 3, as PDEAtlas defines them in `PDE.Fluid.Incompressible.HalfPlane.SharpHolder`;
the authors bound them in Supplement II of Part II, Section 5, with interval routines in Matlab.
This library proves the six bounds of Part I, at the printed values, in the kernel, from PDEAtlas's
integral bounds, with no code of the authors. The bounds of Lemmas 3.4 and 3.5 are proved at the
exact `τ = (8√3 + 10)/41` below, the value that the authors' routines use, not at the printed `0.582`:
the constants grow with `τ`, so a bound at
`0.582` would give one at the exact `τ`, not conversely.

The nodes, endpoints and quadrature parameters are exact rationals in the JSON files next to
the Lean definitions that read them. Reading a table does not prove its bound: the proofs
check the finite inequalities and apply the integral estimates. This is not a default target:
`lake build HolderConstants`.

## The map

Pages are those of Part I. Every constant is an extended real `ℝ≥0∞` in PDEAtlas, in the namespace
`IncompressibleFlow.SharpHolder`, so that a bound needs no integrability.

| Bound of Part I (p. 29) | PDEAtlas | Routine of the authors | Used in Part I |
|---|---|---|---|
| Lemma 3.1: `C₁(b) ≤ 2.55` for every `b > 0` (`u_x`, `C_x^{1/2}`) | `strainConstant b` | `Holder_ux_const`: a bound of `C₁(b)` for `b ≤ a_{j+1}` on each window of a mesh `a` from `0.05` to `10⁸`, and at `b = ∞` | (2.68a) and (2.71), pp. 23–24; `M₀`, p. 25; Remark 3.8, p. 33; the windows `C₁((k+1)h/\|x−z\|)` in Part II, §4.3.3 |
| Lemma 3.3: `C₂(a) ≤ 4.26/π` (`u_x`, `C_y^{1/2}`) | `strainCrossConstant a` | `Holder_ux_const`, the second table less `τ/2` times the first | `M₀`, p. 25 |
| Lemma 3.4: `C₁(τ)/π ≤ 2.53` (`v_x`, `C_x^{1/2}`) | `shearResidualConstant τ` | `Holder_vx_const_itl`, the `v_x` tables in `A = min(x₂, B)` and `B` | (2.68b) and (2.71), p. 24 |
| Lemma 3.4: `C₂(τ)/π ≤ 1.55` (`u_y`, `C_x^{1/2}`) | `shearConstant τ` | `Holder_vx_const_itl`, the `u_y` tables | the statement only |
| Lemma 3.5: `C₃(τ)/π ≤ 2.60` (`v_x`, `C_y^{1/2}`) | `shearVerticalResidualConstant τ` | `Holder_vx_const_Y_simp_itl`, the scalar of `v_x` | the statement only |
| Lemma 3.5: `C₄(τ)/π ≤ 2.61` (`u_y`, `C_y^{1/2}`) | `shearVerticalConstant τ` | `Holder_vx_const_Y_simp_itl`, the tables of `u_y` in `m` | the statement only |

The two remaining numbers:

* `τ = g₁(1,0)/g₁(0,1)` (p. 29, with the weights (5.11), p. 61, and `q⃗₁ = (0.12, 0.01, 0.25)` of
  (C.1b), p. 145) is `(√0.12 + 0.25)/(1 + 0.25·√0.01) = (8√3 + 10)/41 = 0.5818635…`, which the
  paper calls "about 0.582". The authors' routines take `τ` as an interval around this value.
* `M₀ = C₁(∞) + (½C₁(∞) + C₂(∞))` (p. 25), the constant of the uniform estimate (2.75) of
  `[u_x]_{C^{1/2}}`, has no printed value; the bounds above give `M₀ ≤ (3/2)·2.55 + 4.26/π`.

Part I uses the constants of the first three rows at their printed bounds in the places of the last
column. The printed bounds of the rows marked "the statement only" are stated in Lemmas 3.4 and 3.5
and not substituted elsewhere in Part I; the estimates of Lemmas 3.1 to 3.5 themselves choose the
Hölder weights and serve the singular nonlocal terms. Part II, §4.3.3, also reads the window
values of the first table.

## Method

`C₁(b)` is `(4/π)` times an integral over the strip `0 < s₂ < b`. PDEAtlas bounds the integral over
a slab `z₀ < s₂ ≤ z₁` by an exact rational cell walk, `strainSlab z₀ z₁`, whose value the kernel
computes (`lintegral_le_strainSlab`), and the parts near `s₂ = 0`, far to the right and far above by
closed bounds. One chain of slabs serves the uniform bound and every window: a bound at the node
`z_m` of the chain is the sum of the slabs below it, and a window `b ≤ a_{j+1}` holds when some node
`z_m ≥ a_{j+1}` has a sum at most the window's value times `π/4`.

## Proved

In the namespace `HolderConstants`, with the axioms `propext`, `Classical.choice` and `Quot.sound`
only:

* `strainConstant_le`: Part I, Lemma 3.1, `C₁(b) ≤ 2.55` for every `b`.
* `strainConstant_le_of_mem_strainWindows`: every window of the authors' table of `C₁`,
  `C₁(b) ≤ t_j` for every `b ≤ a_{j+1}` (3895 windows).
* `strainConstant_le_strainWindowInf`: `C₁(b)` is at most the entry of the table for `b = ∞`,
  `2.5484056809…`, for every `b`.
* `strainCrossConstant_le`: Part I, Lemma 3.3, `C₂(a) ≤ 4.26/π` for every `a`.
* `strainConstant_add_le_of_mem_crossWindows`: every window of the authors' table of `C_y`,
  `(C₁(b)/2) τ + C₂(a) ≤ y_j` for all `a, b ≤ a_{j+1}` (3895 windows).
* `strainConstant_add_le_crossWindowInf`: `(C₁(b)/2) τ + C₂(a)` is at most the entry of the table
  for `b = ∞`, `2.095541…`, for all `a` and `b`.
* `shearConstant_le`: Part I, Lemma 3.4, `C₂(τ)/π ≤ 1.55` for `u_y`.
* `residualConstant_le`: Part I, Lemma 3.4, `C₁(τ)/π ≤ 2.53` for `v_x`.
* `verticalResidualConstant_le`: Part I, Lemma 3.5, `C₃(τ)/π ≤ 2.60` for `v_x`.
* `shearVerticalConstant_div_pi_le`: Part I, Lemma 3.5, `C₄(τ)/π ≤ 2.61` for `u_y`.

The chain of `C₁` has 363 rows from `2^-17` to `2^30`. Its total bounds the integral of `C₁(∞)` by
`2.000996`, which would give `C₁(b) ≤ 2.547747` for every `b`; the theorems state the printed bound
and the entries of the table.
The kernel checks each of its 362 slabs in a theorem of its own, in twelve modules of
`HolderConstants.Strain.Steps` with independent slab checks.

The chain of `C₂` has 4053 rows from `(2^-16)²` to `(2^16)²` over 144292 cells of PDEAtlas's walk
`crossBlock`; its total bounds `√2 ∫_0^∞ F`, that is `π C₂(∞)`, by `4.252604`. A window of the
table of `C_y` reads `C₁` at a row of the chain of `C₁` and `C₂` at a row of the chain of `C₂`,
with the rational `τHigh = 0.5818636 ≥ τ`. The kernel checks the 4052 blocks of the chain in
twelve modules of `HolderConstants.Cross.Steps`.

The chain of `C₂(τ)` of `u_y` has 1370 rows `(t, U, M)` from `(2^-10)²` to `(2^15)²` on
PDEAtlas's mesh `shearHolderNext`: a bound `U` of the upper envelope, passed up the chain, and a
bound `M` of the outer mass, passed down. Each of its 1369 steps is PDEAtlas's walk of one slab
with the weight `τHigh`, and each step checks the envelope against `1.55 √2 π`.
The kernel checks the steps in twenty modules of `HolderConstants.Shear.Steps`.

The constant `C₁(τ)` of `v_x` is bounded by PDEAtlas's envelope at `A = min(h, B)`, in four ranges
of `B`: `B ≤ 6`, `6 < B ≤ 8`, `8 < B ≤ 10` and `B > 10`. Each range has a chain of rows
`(t, U, M, D)` on PDEAtlas's mesh `shearResidualNext` from `(2^-10)²` (377, 414, 442 and 956
rows), the first three to `6`, `8` and `10` (since `A ≤ B`), the last to `(2^15)²`, with a bound `U` of the envelope passed up, a bound `M` of the mass passed down and
the stored walk `D` of the line defect of a slab where its check needs one (858 of the 2185 steps).
The lower cost of the envelope comes from a table of 133 entries: 46 by the bound `6π√A` below
`1/16`, 86 from the stored nodes of two walks of PDEAtlas each, and one above `64`. The kernel
checks the table in twelve modules of `HolderConstants.Residual.LowerSteps` and the
chains in 29 modules of `HolderConstants.Residual.Steps`.

The constant `C₃(τ) = (C_{mid,2} + τ (C_in + (π/2) √2))/√2` of `v_x` is bounded by three walks of
PDEAtlas, the outer walk of `C_{mid,2}` from `(2^-15)²` to `(2^20)²` (801 slabs), the walk of the
rows of `C_in` from `(2^-15)²` to `0.5774` (334 slabs) and the walk of its remainder from `0` to
`1 - (2^-15)²` (1321 cells), and by closed bounds of the parts beyond their ends. The values of the
walks would give `C₃(τ)/π ≤ 2.592442`; the theorem states the printed bound. The kernel checks their
steps one theorem a step in sixteen modules of `HolderConstants.Vertical.Steps`, eight side by
side.

The constant `C₄(τ)` of `u_y` is the supremum over `m > 1` of
`(C_out(m) + τ (C_in + C_{mid,1}(m)))/√2`. On `(1, 1.001]` PDEAtlas's bound near `m = 1` gives it
from `C₃(τ)/π ≤ 2.60`. From `1.001` to `20` there are seven windows `[m_j, m_{j+1}]`, and a last
window `m ≥ 20`: on a window the term is at most `C_out(m_j)`, from an outer walk with the cut
`p > m_j`, in the height from a bottom `a_j` to `(2^20)²` (573, 521, 494, 481, 477, 461, 446 and
419 nodes), plus `τHigh` times
`C_in ≤ 3.515001` (from the walks of `C₃(τ)`) and a bound of `C_{mid,1}` on the window: rational
bounds on the four windows to `1.338749`, and closed bounds in `√`, `arctan` and `log`
(`shearColumnWindowBound`, `shearColumnTailBound`) on `[1.338749, 2]`, `[2, 4]`, `[4, 20]` and
`m ≥ 20`, compared with `2.61 √2 π` by FloatLib's `interval`. The kernel checks the steps of the
walks one theorem a step in sixteen modules each of `HolderConstants.Uy.Steps` and
`HolderConstants.UyFar.Steps`.

## Checks in the build

* `HolderConstants.Manifest`: the window lists `strainWindows` and `crossWindows` have the count
  (3895), the first and the last window, the sum of the ends, and the sum of the values with the
  entry `b = ∞` of the authors' stored tables (`strainWindows_manifest`, `crossWindows_manifest`), from
  the manifests that a script read from the tables (`Strain/Data/Manifest.lean`,
  `Cross/Data/Manifest.lean`). Dropping a row fails the count check.
* The data modules read the window lists and other exact tables from adjacent JSON files.
  The manifest checks the stated counts and sums; it does not by itself identify every row.

The chains of `u_y` and `v_x` pass their bounds by one induction, `PDE.Analysis.bounds_of_chain`
(`Upstream/PDEAtlas/Analysis/Integration/BoundChains.lean`), for any type of rows.
