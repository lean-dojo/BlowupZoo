# Checked comparison reductions

This change implements a positive-reference comparison for the Euler scalar
system, an arctangent lifespan argument for the periodic Hou–Luo model, and a
fixed-parameter covariance correction adapter for Navier–Stokes. The baseline is
BlowupZoo commit `0964eac2dfb8a882a8a3f864e754890eb3904c89`.

The Hou–Luo change reduces the active source dependency closure. The Euler
change gives stronger estimates through reusable comparison lemmas, but its
first formalization increases the active source closure. These are different
results; neither is a claim that every proof in the repository became shorter.

## What has been proved

For Euler, write $S_Y(t)=|Y(t)|+|Y_1(t)|$ and
$S_{Y-Z}(t)=|Y(t)-Z(t)|+|Y_1(t)-Z_1(t)|$. Here $Y_1$ is the second state component;
for a forced solution, $Y'=Y_1+f$. The positive reference $U$ is the original
zero-slope homogeneous solution. Under the existing assumptions
$0<\varepsilon\le1/4$, $1\le\Theta$, and $0\le a\le t\le b\le\Theta$:

| Estimate | Baseline coefficient | New proved coefficient |
| --- | --- | --- |
| Homogeneous propagation, multiplying $(U(t)/U(a))S_Y(a)$ | $20\Theta^8$ | $6\Theta^2$ |
| Perturbed propagation, multiplying $(U(t)/U(a))S_Y(a)$ | $40\Theta^8$ | $12\Theta^2$ |
| Initial difference, multiplying $(U(t)/U(a))S_{Y-Z}(a)$ | $20\Theta^8$ | $6\Theta^2$ |
| Forcing error, multiplying $(U(t)/U(a))S_Y(a)$ | $800\delta\Theta^{17}$ | $36\delta\Theta^5$ |
| Forcing error when $a=0$, multiplying $U(t)S_Y(0)$ | $800\delta\Theta^{17}$ | $33\delta\Theta^3$ |

The perturbed estimates retain the original interval-dependent hypothesis

$$20\Theta^8\delta(b-a)\le\tfrac12,\qquad\delta\ge0.$$

The sharper homogeneous coefficient before rounding the initial weight is
$\frac{11}{2}\sqrt{1+\varepsilon^4a^4}$. The complete zero-start difference bound is

$$S_{Y-Z}(t)\le U(t)\bigl(6S_{Y-Z}(0)+33\delta\Theta^3S_Y(0)\bigr).$$

The new theorem names are
`Euler.PacketGrowth.scalarODE_propagator_le_positive`,
`Euler.PacketGrowth.scalarODE_relative_propagator_quadratic`, and, in
`Euler.PacketPerturbation`,
`scalarODE_perturbed_reference_bounds`,
`scalarODE_perturbed_bound_quadratic`,
`scalarODE_perturbed_difference_bound_quadratic`, and
`scalarODE_perturbed_difference_bound_zero`.

For Hou–Luo, the new theorem `HouLuo.lifespan_lt_arctan` gives

$$T<\frac{\pi L}{\sqrt{2I_0}},$$

with the same initial-data and solution-regularity assumptions as the existing
`HouLuo.lifespan_lt`. The coefficient of $L/\sqrt{I_0}$ changes from
$2\,3^{1/4}\approx2.632148$ to $\pi/\sqrt2\approx2.221441$: the proved upper
bound is about **15.60% smaller**. This is an improvement in the estimate, not
a percentage of proof lines or a claim of an optimal lifespan constant.
`HouLuo.sine_lifespan_lt_one_arctan` also certifies the numerical bound $T<3.94$
for the unit-period, unit-temperature-amplitude sine datum.

## Euler: the proof in natural language

Transform the scalar equation to the existing Liouville variables $(y,q)$,
which solve $y'=\rho q$, $q'=\rho\kappa y$, with positive rate $\rho$ and
$2\le\kappa<9/4$. Construct a positive balanced solution $(W,P)$ of the same
system with initial pair $(1,1)$. Its ratio satisfies
$1\le P/W\le3/2$. It is comparable to the transformed original solution:
$mU\le W\le2mU$, where $m=(1+\varepsilon^4t^4)^{1/4}$.

The construction does not assume a new solution exists. Starting from the
positive zero-slope solution, reduction of order constructs the companion
with initial pair $(0,1)$; adding the two solutions gives the balanced
reference. A Wronskian identity and a hyperbolic comparison bound the companion.

Divide componentwise by this reference: $r=y/W$, $s=q/P$. Then

$$r'=\alpha(s-r),\qquad s'=\beta(r-s),\qquad\alpha,\beta\ge0.$$

At a component of largest absolute value, the interaction points inward.
Consequently $\max(|r|,|s|)$ cannot increase. Converting between this maximum
and the physical state gives the coefficient
$\frac{11}{2}m(a)^2$. The elementary bound
$m(a)^2\le\frac{17}{16}\Theta^2$ gives $6\Theta^2$.

For the forced equation, the same normalized system has additive terms $F,G$.
The maximum $\max(|F|,|G|)$ is at most $K\max(|r|,|s|)$, where
$K=\frac{187}{64}\delta\Theta^2$. A one-sided-slope comparison gives exponential
growth and a corresponding difference estimate. This avoids assuming the
maximum is differentiable where its components tie. Since
$K\le20\Theta^8\delta$, the original smallness hypothesis gives
$K(b-a)\le1/2$. The bounds $e^x\le2$ and $e^x-1\le2x$ on $[0,1/2]$ finish the
estimate. Retaining the initial weight until the last step produces
$36\delta\Theta^5$; at $a=0$, the weight equals one and yields
$33\delta\Theta^3$.

## Hou–Luo: the proof in natural language

The unchanged PDE estimates give $I'\ge J$, $J'\ge cI^2$,
$I(0)=I_0>0$, and $J(0)\ge0$, with $c=2/L^2$. Set
$w(t)=I_0+\int_0^tJ(s)\,ds$. Then $w'=J$, $w\le I$, and $J,w$ increase.
The cubic energy is monotone because

$$\frac{d}{dt}\left(J^2-\frac{2c}{3}w^3\right)
=2J(J'-cw^2)\ge0.$$

Thus

$$J^2\ge\frac{2c}{3}(w^3-I_0^3)
\ge\frac{2c}{3}(w-I_0)(w+I_0/2)^2.$$

Let $z=\sqrt{2(w-I_0)/(3I_0)}$. On the open time interval,
$z'\ge\frac12\sqrt{cI_0}(1+z^2)$, so
$(\arctan z)'\ge\frac12\sqrt{cI_0}$. The clock begins at zero and stays strictly
below $\pi/2$ at every finite endpoint. The mean-value inequality therefore
gives $T<\pi/\sqrt{cI_0}$. Only continuity is used at the initial endpoint,
where differentiating the square root would require care. Substituting
$c=2/L^2$ gives the new lifespan bound.

## Integration and source size

The three active Euler consumers `Stability.Propagator`, `Frame.RaySystem`,
and `Stability.Neighbor.Stability` now import `Stability.ReferencePerturbation`.
The former `Stability.Perturbation` path still exports the old theorem types,
the four public kernels, and variation of constants. The kernels live in the
optional `KernelFormulas` module and are outside the active stability closure.
The existing perturbation bounds are corollaries of the new ones.

The geometry's public $\Theta^{29}$ estimate and the complete stage guard
$\Theta^{40}$ retain their previous budgets. This change does not prove a
smaller global guard or replace the frame, ray, pressure, and label arguments.

| Measured active source closure | Physical-line change | Code-line change |
| --- | ---: | ---: |
| `HouLuo.Blowup` | −506 | −259 |
| `Euler.Amplification.Stability` | +613 | +508 |

The Hou–Luo change removes
`PDE.Solution.Singularity.FiniteTime.Comparison.QuadraticSystem`,
`PDE.Solution.Singularity.FiniteTime.Comparison.QuadraticGrowth`, and
`PDE.Solution.Singularity.FiniteTime.Norm.Trajectory` from that closure, adding `ArctanComparison`.
Counting these affected modules together with `HouLuo/Blowup.lean`, code lines
fall from **602 to 343** (43.02%). That percentage refers to this affected
slice, not to the whole Hou–Luo development. The Euler count includes every
new shared comparison module; moving code into helpers is not counted as a
reduction. Existing dependency files are not deleted from their packages.

The measurements use Lean's actual import-header parser. Code lines are
nonblank lines after removal of nested comments, with strings preserved.
Mathlib, Lean, Init, and Std are shared external boundaries. All other modules
in each import closure are counted once. These are source-size measurements,
not theorem-term sizes or measures of mathematical difficulty. See
[`import-closure-metrics.json`](import-closure-metrics.json) and the reproducible measurement script.

## Navier–Stokes adapter

`NavierStokes.MomentRepair.exists_unique_exact_covariance_correction` applies
the existing small-correction theorem to the quadratic covariance $B(w,w)$.
Under the explicit hypothesis $Az=B(w,Lz)+B(Lz,w)$, the identity

$$B(w+Lz,w+Lz)-B(w,w)=Az+B(Lz,Lz)$$

reduces the desired increment to the existing moment-repair problem. The
theorem supplies existence and uniqueness within the stated coefficient ball,
under explicit inverse, remainder, Lipschitz, and smallness bounds. It does
not require symmetry of the bilinear map.

This is a fixed-parameter algebraic step. Parameter regularity, weighted
estimates, localization, curl completion, and preservation of an infinite
iteration remain separate obligations. The adapter does not change the
Navier–Stokes cycle or establish a result for unforced Navier–Stokes.

## Reproduce the checks

Use the repository's unchanged `lean-toolchain` (Lean 4.35.0) and
`lake-manifest.json`. After fetching the pinned dependencies, run:

```sh
python3 scripts/check_proof_reductions.py
lake env python3 scripts/measure_import_closure.py
```

The proof checker builds the complete `HouLuo` target; the active Euler
stability aggregator and the three direct consumers; the old compatibility
module; and the NS algebraic adapter. It then assigns six existing Euler
theorem constants to their exact baseline types and audits the axioms of
17 representative new and existing theorems. All audited dependencies are
limited to `propext`, `Classical.choice`, and `Quot.sound`.

The proof modules use the repository's default kernel certificate profile
and strict linter options, with warnings treated as errors. The diagnostic
test file permits hash commands solely to print the axiom reports. No admitted
proofs or new axioms are introduced. The ten pre-existing public theorem
headers in `HouLuo/Blowup.lean` and eight public declaration headers in the
former Euler perturbation module are preserved; see
[`interface-compatibility.json`](interface-compatibility.json).

[`validation.json`](validation.json), [`build.log`](build.log), and
[`interfaces-and-axioms.log`](interfaces-and-axioms.log) record the checked
scope and source hashes. The local baseline snapshot used for measurement was
checked byte-for-byte against all 43 relevant upstream files; see
[`exact-baseline-audit.json`](exact-baseline-audit.json). This validation does not include a complete `Euler`
or `NavierStokes` target build, or a Comparator rerun. Other proposed
reductions in the wider project remain research candidates rather than
claims established by this change.
