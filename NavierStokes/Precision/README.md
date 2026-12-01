# How small the waves are, and what a number format keeps of them

How many digits would a computation need to see the waves beside the vortex? This is Hou's sixth question about the forced blowup of level 7, and its first answer is that the waves are very small next to the base flow. In the chart of band $n$, every component $w_i$ of the waves of stage zero satisfies

$$
\lvert w_i\rvert\leq K\thinspace\varepsilon_n^{1/2}\max(1,S_n)^d\thinspace\lvert b_\theta\rvert,\qquad\varepsilon_n=2^{-hn},\quad S_n=n^2,
$$

where $b_\theta$ is the swirl of the base flow, and the pulses live in bands $n\geq5708\times10^{66}$.

This folder turns bounds of this kind into three answers about the construction behind `NavierStokesR3.breakdown`: how small the waves are next to the base flow, what a floating-point format keeps of them, and when the flow starts. In the module docstrings these are the question `precision` (Hou's sixth question: what a finite arithmetic precision keeps of the construction) and two parts of the question `zoom` (Hou's fifth question, numerics and depth: can a mesh resolve the waves, and where do the pulses begin). The thought experiments `precision` and `depth` are those of [`Experiments/`](../Experiments/README.md).

The radix, the precision, the exponent function and the round-to-nearest rule are parameters of the absorption statements (`Relative`, `Absorbed`, `Law`, `Stored`, `StageSize`, `StagePhysical`), and the named formats are instances. None of the theorems is a statement about a simulation, a discretization or the propagation of rounding errors, and none is a stability statement for the blowup.

The answer has a rather precise shape. Let $k(p)$ be the last band in which the waves are at least $\beta^{-p}/2$ times the swirl, the threshold of a format with $p$ digits in radix $\beta$. For the waves of stage zero, $k(p)/p\to2\log\beta/(h\log2)$, so $k(p)$ grows linearly in the precision. The constants $K$ and $d$ aren't computed, though, so no number of bits is proved for the first pulse band. The headline theorems carry the tag `answers` of [`Questions.Answers`](../../Questions/Answers.lean) with their scope word. The folder answers the questions `precision` and `zoom` of [`Questions.NavierStokes`](../../Questions/NavierStokes.lean): `zoom` in the modules `Aliasing`, `Resolution` and `Depth`, `precision` in the others.

## What we prove

A few conventions first.

- $\beta$ is the radix, $p$ the precision and `fexp` the exponent function of a format in FloatLib's rounding model, a real grid with no largest number, so overflow is not modelled. "A format with at most $p$ digits" means `ValidExp fexp` and $e-p\leq\mathrm{fexp}\thinspace e$ for every integer $e$, and the absorption statements also assume $p\geq0$. The formats with $p\geq1$ digits and unbounded exponents (FLX) and with a minimal exponent (FLT) are such formats. No format has at most $0$ digits, so a statement with $p\geq0$ has content for $p\geq1$. For a format with a minimal exponent, $e_{\min}$ is the exponent of its smallest positive number $\beta^{e_{\min}}$ (FloatLib's `minSubnormalExponent`: $-1074$ for binary64; IEEE 754 uses the name `emin` for $-1022$).
- A "round-to-nearest rule" is a `rnd` with `ValidRndToNearest rnd`, for every tie rule. A "monotone rule" is a `rnd` with `ValidRnd rnd`: monotone, and it fixes the integers.
- $\varepsilon_n=2^{-hn}$, $S_n=n^2$ and $Q_n=2^{-n}$. $M$ and $N$ are the constant and the band threshold of the prepared geometry, and both are existential. The labels of the pulses live in bands $n\geq N$.
- Every bound for a component is a bound for its absolute value. "The swirl" is the azimuthal component of the base flow in the chart of a band, `base.angular n x`, and its floors are floors for its absolute value.
- The scope words are "all" (every flow of the class that a statement is about), "family", "construction" (the selected construction, every budget `B` and threshold `N0`), "one example", and "lemma" (a general lemma about numbers, formats or functions, which says nothing about how many flows it is applied to). They are the scope words of the tags.

The results:

- **The waves against the swirl.** For the waves of stage zero, at every point of the strip of every band $n$, each component is at most $K\varepsilon_n^{1/2}\max(1,S_n)^d$ times the swirl of the base flow ([`WaveSize.abs_seed_oscillation_le_base`](WaveSize.lean)). The same form holds after any fixed number of correction cycles, in every band from a threshold band on, with constants that depend on the number (`StageSize.exists_isWaveBound_stage`). None of the constants is computed.
- **The waves from below.** In every large band the radial part of the stage-zero waves is at least $A\varepsilon_n^{1/2}$, for one existential $A>0$, at some point of the lifted chart of the band ([`Lower.exists_oscillation_ge`](Lower.lean)).
- **What a format keeps.** If $\lvert w\rvert\leq R\lvert b\rvert$ and $R<\beta^{-p}/2$, then the rounded sum $b+w$ lies between the downward and upward roundings of $b$, differs from every stored value of $b$ by at most one unit in the last place of $b$, equals $b$ when $b$ is a number of the format, and $\lvert w\rvert$ is below half a unit in the last place of $b$ (`Absorbed`, `absorbed_of_ratio`). For the named formats the conditions are $R<2^{-9}$, $2^{-12}$, $2^{-25}$, $2^{-54}$, $2^{-114}$ for bfloat16, binary16, binary32, binary64, binary128, and $R<10^{-16}/2$ for decimal64. Applied to the waves this gives `WaveSize.IsWaveBound.absorbed_swirl`.
- **The precision law.** Let $k(p)$ be the last band in which the waves reach $\beta^{-p}/2$ times the swirl (`WaveSize.lastReach`). For every field with a wave bound, $k(p)$ is at most an affine function of $p$ (`WaveSize.lastReach_le`), and for the waves of stage zero it is at least an affine function of $p$ with slope $2\log\beta/(h\log2)$ for all large $p$ (`Lower.eventually_le_lastReach`), with

  $$
  \frac{k(p)}{p}\longrightarrow\frac{2\log\beta}{h\log2}
  $$

  as $p\to\infty$ ([`Sharp.tendsto_lastReach_div`](Sharp.lean)).
- **At space-time points.** The bounds hold at the chart point of a space-time point, for the waves of stage zero against the base flow (`WaveSize.norm_curl_potential_le_base`), for the stored velocity (`WaveSize.IsWaveBound.absorbed_azimuthal`, `exists_absorbed_cartesian`), and for the velocity of every finite stage in the bands $n\geq\max(4,N)+1$ ([`StagePhysical.norm_sub_base_le`](StagePhysical.lean)).
- **The exponent wall.** The band scale $Q_n=2^{-n}$ rounds to zero in every binary interchange format of FloatLib from the band $2-e_{\min}$ on (`Exponent.round_Q_eq_zero`): from the bands $135$, $26$, $151$, $1076$ and $16496$ in bfloat16, binary16, binary32, binary64 and binary128. Every pulse band of the construction is at least $5708\times10^{66}$, so every named format loses it (`selected_round_Q_eq_zero`). A flow with `NavierStokesR3.RefinedProperties` is at rest until the time $1-2^{-5\times10^{69}}$, so whenever it is not at rest the time left $1-t$ rounds to zero as well (`time_left_rounds_to_zero`).
- **The resolution wall.** A uniform grid of spacing $\Delta>0$ resolves a wave number $k$ exactly when $\lvert k\rvert\leq\pi/\Delta$ (`Aliasing.resolves_iff`). The carrier frequency of band $n$ is $k_n=\lceil\varepsilon_n^{-1/2}\rceil$, and at the pulse bands of the construction a grid in the phase that resolves a wave number with $\lvert\kappa\rvert\geq k_n$ has $\Delta\leq\pi/10^{279}$ ([`Resolution.selected_spacing_le`](Resolution.lean)).
- **A demo.** The model number $\mathrm{ripple}=(n_0^4-1)^{-1}n_0^{1/2}$ with $n_0=5708\times10^{66}$ lies between $2^{-812}$ and $2^{-811}$ (`Demo.ripple_mem`). In radix $2$ with unbounded exponents, $1+\mathrm{ripple}$ rounds to $1$ exactly when $p\leq811$ (`lost_iff`), every monotone rounding keeps it above $1$ from $813$ digits on (`kept`), and every binary interchange format with at most $810$ digits loses every $w$ with $\lvert w\rvert\leq\mathrm{ripple}$ (`lost_of_abs_le`). At every band of the construction the monomial $\varepsilon^{1/2}S^{1/4}$ is at most the ripple (`order_le_ripple`).
- **The start.** For every schedule of cutoff scales the velocity of the named compact fields starts at the time $1-1/a_0$ (`Depth.isStart`), and for $\nu>0$ every admissible force of the rescaled fields starts at the same time (`isStart_force`). This identifies the onset; it does not assert a nonzero force at every later time. The schedules of `NavierStokesR3.breakdown_quantitative` therefore have a velocity and forces that start at $1-1/a_0$ at every viscosity (`breakdown_isStart`), with $a_0$ not evaluated. Every pulse band has $2^{20}M^{41}\leq n^4$ (`pow_le_band`), and the start time transforms simply under the rescaling to another viscosity, the parabolic dilation, the time shift and the retiming about the time one (`isStart_rescale`, `isStart_dilate`, `isStart_later`, `isStart_pull`).

## Comparison with the original result

The questions are those of the page [What changes the blowup](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html#precision), which gives the answer in words, with the Lean theorems behind each part and what is only a model. The construction is that of OpenAI, *Finite time blowup for Navier–Stokes*, [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf), and the thought experiment `precision` quotes, for instance, a gap of about 811 bits between the waves and the base flow at the first pulse band, when the constant of the wave class is taken as one.

The main difference is that we do not compute $K$ and $d$, so no number of bits is proved for the first pulse band. The power of $S_n$ is a natural number $d$, not $1/4$. The 811 bits are the demo, a model number with constant one and the power $S^{1/4}$, and the model replaces two one-sided bounds of the library by equalities; it is not a proved value or upper bound for the wave velocity of the construction.

The lower bound for the waves is for the radial component of the stage-zero seed, at one strip point and one angle of each large band, on the lifted band chart. It is not proved at the chart point of a space-time point, for the other components, for a later stage or for the solution of Theorem 1.1, and its constants are not computed. The lower and the upper bound share the factor $\varepsilon_n^{1/2}$, but matching order without the factor $\max(1,S_n)^d$ is not proved.

The lower half of the precision law and the limit of $k(p)/p$ are for the seed oscillation only, not for an arbitrary chart field (they fail for the zero field), and no rate of convergence is proved. No number of digits for a named format follows from them.

The rounding statements compare sizes. `Reaches` and $k(p)$ compare sizes, and no theorem says that a format with many digits returns a rounded value that differs from the rounded base value. `Absorbed` does not say that $b+w$ and $b$ round to the same number, since $b$ and $b+w$ can lie on the two sides of a rounding midpoint. The constants of stage $j$ depend on $j$, and no wave bound is proved for the cutoff-summed field of Theorem 1.1.

Physical bounds, at space-time points, are proved for the stage-zero waves (the curl of the primary potential) and for the velocity of each finite stage in the bands $n\geq\max(4,N)+1$, and the Cartesian forms are for stage zero only. For the perturbation in chart variables, no comparison throughout the strip is proved in the bands $n\leq N$; the absolute bound holds there (`StageSize.exists_perturbation_bound`), and the relative bound holds wherever the floor of the swirl holds (`StageSize.exists_perturbation_le_base`). The chart comparisons use the absolute swirl of the base flow, and `Physical` also compares norms. No lower bound for the meridional components of the base flow is proved.

The walls are narrow statements. The resolution wall is for a grid in the phase variable. No statement about a physical mesh follows, and "resolves" is not unique reconstruction. The number $10^{279}$ bounds the carrier parameter $k_n$, and no count of wavelengths across the core is proved. The exponent wall is for the band scale and the time left. No underflow of a wave amplitude is proved, and overflow is not modelled.

The start time $1-1/a_0$ is a property of the named fields of this formalization, in which the stage-zero base term also carries the cutoff of the library, and $a_0$ has no number. The band bounds of `Depth`, $2^{20}M^{41}\leq n^4$ and the numbers that follow from it, are necessary lower bounds from the band conditions and the phase constants of this formalization. They are not properties of every version of the construction, and no upper bound for the first band is proved. No theorem of the folder states an obstruction to a simulation.

## Three walls of a number format

A format meets three walls: its precision, its exponent range and the resolution of a grid.

The precision wall rests on one rounding fact. Next to a number $b$, a term $w$ with $\lvert w\rvert<(\beta^{-p}/2)\lvert b\rvert$ cannot move the rounded sum by more than one unit in the last place of $b$. So the size of the waves relative to the base flow is what counts.

At a strip point at most one signed piece of the waves is not zero, because the slots of adjacent labels are disjoint, and each piece is at most $A\varepsilon_n^{1/2}\max(1,S_n)^d$. Where a piece is active the swirl of the base flow is at least $1/(4M^3)$ in the chart of the band of its label, and the change to the chart of band $n$ costs a factor $8$, so $1/(32M^3)\leq\lvert b_\theta\rvert$ and the constant is $K=32M^3A$.

The law for $k(p)$ comes from the competition of the two factors of the bound. $\varepsilon_n^{1/2}=2^{-hn/2}$ decays exponentially in $n$ while $S_n^d=n^{2d}$ grows like a power, and the power can be paid with part of the decay: for every $\eta>0$,

$$
K\varepsilon_n^{1/2}n^{2d}\leq K\thinspace(2d)!\thinspace\Big(\frac{2}{\eta h\log2}\Big)^{2d}e^{-(1-\eta)hn\log2/2}.
$$

A band whose waves reach $\beta^{-p}/2$ times the base therefore has $n$ at most $2p\log\beta/((1-\eta)h\log2)$ plus a constant. For the waves of stage zero the lower bound $A\varepsilon_n^{1/2}$, together with an upper bound for the swirl, gives the matching lower bound with slope $2\log\beta/(h\log2)$, and since $\eta$ is arbitrary, $k(p)/p$ converges to that slope.

The exponent wall is simpler. A real number below half the smallest positive number $\beta^{e_{\min}}$ of a format is closer to zero than to any other number of the format, so every round-to-nearest rule sends it to zero. The band scale of band $n$ is exactly $2^{-n}$, and binary64 loses it from band $1076$ on, far below the first pulse band.

The resolution wall is aliasing. At a grid point $x=j\Delta$ the argument $kx+\varphi$ changes by a multiple of $2\pi$ when $k$ is replaced by $k+2\pi m/\Delta$, so the grid cannot see such a shift. Subtracting the nearest multiple of $2\pi/\Delta$ gives a wave number in $[-\pi/\Delta,\pi/\Delta]$ with the same samples. This is the classical aliasing statement that goes with the sampling theorem, known mathematics formalized here, and the carriers of the pulse bands then need $\Delta\leq\pi/k_n$.

## How the proof is organized

The modules build on each other in this order.

| Step | Main result |
|---|---|
| Rounding a sum with a relatively small term | `Precision.round_eq_of_rel_lt`, `Precision.absorbed_of_ratio` |
| A floor for the swirl where the pulses live | `BaseFloor.prepared_abs_swirl_ge` |
| The size of one pulse in the chart of a band | `PulseSize.abs_velocity_le` |
| The stage-zero waves against the swirl | `WaveSize.abs_seed_oscillation_le_base` |
| What a format with $p$ digits keeps, and the upper half of the law | `WaveSize.IsWaveBound.absorbed_swirl`, `lastReach_le` |
| The waves of every stage | `StageSize.exists_isWaveBound_stage` |
| A lower bound and the lower half of the law | `Lower.exists_oscillation_ge`, `Lower.eventually_le_lastReach` |
| The slope of the law | `Sharp.tendsto_lastReach_div` |
| Space-time points and the stored velocity | `WaveSize.norm_curl_potential_le_base`, `WaveSize.IsWaveBound.exists_absorbed_cartesian`, `StagePhysical.norm_sub_base_le` |
| The exponent wall | `Exponent.selected_round_Q_eq_zero`, `Exponent.time_left_rounds_to_zero` |
| Aliasing and the resolution wall | `Aliasing.resolves_iff`, `Resolution.selected_spacing_le` |
| The start of the flow and the depth of the first band | `Depth.breakdown_isStart`, `Depth.pow_le_band` |

[`Relations.lean`](Relations.lean) relates the statements to each other and to earlier ones (`Relations.round_bpow_add`, `order_lost_of_exp`, `round_add_ne_round`, `eventually_lastReach_between`). The modules import `NavierStokes`, `NavierStokesRobustness`, `NavierStokesQuantitative`, `NavierStokesLeiRen` and `NavierStokesExperiments` (and `Questions`, for the tags) and change none of them. The statements about the band scale, the binary interchange formats and the demo number are in radix $2$. Every public theorem of the folder depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Certified computation

The demo certifies one explicit number, the ripple. The two inequalities $2^{-812}<\mathrm{ripple}<2^{-811}$ are reduced, after squaring, to the inequalities $(n_0^4-1)^2<(2^{812})^2n_0$ and $(2^{811})^2n_0<(n_0^4-1)^2$ between natural numbers of more than 1,800 binary digits, which the kernel evaluates (`Demo.ripple_mem`). No `sorry`, `admit` or `native_decide` is used.

## Navigating the formalization

The theorems are in the namespace `NavierStokes.Precision`. The last column gives the scope words of the tags.

| Module | Content | Main theorems | Scope |
|---|---|---|---|
| [`Relative.lean`](Relative.lean) | Rounding a sum with a relatively small term | `rel_le_abs_sub`, `round_eq_of_rel_lt`, `round_add_eq`, `round_add_mem_Icc_round`, `abs_round_add_sub_round_le`, `abs_lt_half_ulp`, `round_add_ne_flx` | all |
| [`Absorbed.lean`](Absorbed.lean) | Four rounding guarantees for a relatively small term | `Absorbed`, `absorbed_of_ratio`, `absorbed_flx`, `absorbed_flt`, `absorbed_binary`, `absorbed_bf16`, `absorbed_fp16`, `absorbed_fp32`, `absorbed_fp64`, `absorbed_fp128`, `absorbed_binary_of_le`, `absorbed_decimal`, `absorbed_decimal64`, `absorbed_coord`, `exists_absorbed_coord`, `abs_coord_lt_half_ulp_norm` | all; families; instances |
| [`BaseFloor.lean`](BaseFloor.lean) | A floor for the swirl of the base flow where the pulses live | `BaseFloor.frozen_frequency_ge`, `abs_frequency_ge`, `abs_radius_mul_frequency_ge`, `prepared_abs_frequency_ge`, `prepared_abs_swirl_ge` | family (every phase family; every prepared geometry) |
| [`PulseSize.lean`](PulseSize.lean) | The size of one pulse in the chart of a band | `PulseSize.exact_amplitude_uniform`, `exact_amplitude_bound`, `abs_velocity_le` | construction |
| [`WaveSize.lean`](WaveSize.lean) | The stage-zero seed oscillation against the swirl of the base flow | `WaveSize.velocity_eq_zero_of_ne`, `abs_seed_oscillation_le`, `abs_base_angular_ge_of_window`, `abs_base_angular_ge_of_ne`, `abs_seed_oscillation_le_base_of_le`, `abs_seed_oscillation_le_base` | construction |
| [`Law.lean`](Law.lean) | What a format with $p$ digits keeps of the waves | `WaveSize.exists_isWaveBound`, `WaveSize.IsWaveBound.absorbed_swirl`, `WaveSize.IsWaveBound.lt_half_ulp`, `WaveSize.IsWaveBound.absorbed_swirl_binary`, `waveRatio_eq_order`, `waveRatio_le_bound`, `waveRatio_le_firstBand`, `waveRatio_lt_of_exp`, `eventually_waveRatio_lt`, `WaveSize.IsWaveBound.exists_band_absorbed_swirl`, `Reaches`, `lastReach`, `WaveSize.Reaches.le_lastReach`, `reaches_lastReach`, `lastReach_eq_zero`, `lastReach_le` | family (every chart field with a wave bound, $(K,d)$ a parameter); all formats; all (`waveRatio_lt_of_exp`, `eventually_waveRatio_lt`); construction (`exists_isWaveBound`, `waveRatio_le_firstBand`) |
| [`Physical.lean`](Physical.lean) | The size of the waves against the base flow at space-time points | `WaveSize.chartPoint`, `chartPoint_mem_strip_iff`, `exists_chartPoint_mem_strip`, `seed_oscillation_chartPoint`, `base_chartPoint`, `abs_curl_potential_le_swirl`, `norm_curl_potential_le_base`, `norm_curl_potential_le_base_of_scale` | construction (stage zero) |
| [`Stored.lean`](Stored.lean) | The stored velocity at a space-time point | `WaveSize.IsWaveBound.abs_curl_potential_le`, `norm_curl_potential_le`, `absorbed_azimuthal`, `exists_absorbed_cartesian`, `abs_cartesian_lt_half_ulp`, `WaveSize.exists_band_absorbed_azimuthal` | construction (stage zero), $(K,d)$ a parameter; all formats |
| [`Lower.lean`](Lower.lean) | A lower bound for the stage-zero waves and the lower half of the precision law | `Lower.abs_frequency_le`, `prepared_abs_swirl_le`, `abs_base_angular_le`, `CenterPoint`, `exists_center`, `exists_centerPoint_oscillation_ge`, `exists_oscillation_ge`, `exists_oscillation_ge_base`, `exists_le_lastReach`, `exists_floor_le_lastReach`, `eventually_le_lastReach`, `tendsto_lastReach` | family; construction (stage zero, lifted chart) |
| [`Sharp.lean`](Sharp.lean) | The slope of the precision law for the stage-zero waves | `Sharp.waveRatio_lt_of_rate`, `le_of_reaches`, `lastReach_le_rate`, `lastReach_le_affine`, `tendsto_lastReach_div` | all; family (every chart field with a wave bound); construction (stage zero, lifted chart) |
| [`StagePhysical.lean`](StagePhysical.lean) | The velocity of every stage against the base flow at space-time points | `StagePhysical.totalVelocity_chartPoint`, `perturbation_chartPoint`, `abs_sub_base_le`, `norm_sub_base_le`, `exists_absorbed_azimuthal`, `exists_band_point`, `exists_band_absorbed` | construction, every finite stage; all formats |
| [`StageSize.lean`](StageSize.lean) | The waves of every stage against the swirl of the base flow | `StageSize.exists_isWaveBound`, `exists_isWaveBound_stage`, `state_zero_oscillation`, `abs_base_angular_ge`, `exists_mean_bound`, `exists_perturbation_bound`, `exists_perturbation_le_base_stage`, `exists_absorbed_perturbation_stage` | family (every cycle state with the invariant); construction (every stage); all formats |
| [`Exponent.lean`](Exponent.lean) | The exponent wall: two scales of the construction underflow | `Exponent.round_Q_eq_zero`, `round_Q`, `band_round_Q_eq_zero`, `selected_round_Q_eq_zero`, `time_left_lt`, `exists_time_left`, `time_left_rounds_to_zero`, `exists_time_left_rounds_to_zero` | family; construction; all flows of the class |
| [`Aliasing.lean`](Aliasing.lean) | Aliasing: oscillations sampled on a uniform grid | `Aliasing.periodic_alias`, `sameSamples_iff`, `exists_le_nyquist`, `wall`, `resolves_iff`, `wall_of_le`, `Aliasing.Resolves.spacing_le` | all |
| [`Resolution.lean`](Resolution.lean) | The resolution wall: the carriers of the pulse bands on a grid in the phase | `Resolution.carrier_eq`, `band_spacing_le`, `carrier_resolves_iff`, `carrier_resolves`, `large_spacing_le`, `selected_aliased`, `selected_spacing_le` | all (`carrier_eq`); family; construction |
| [`Demo.lean`](Demo.lean) | A demo: one ripple next to the reference value one | `Demo.ripple_mem`, `lost_iff`, `lost_of_abs_le`, `lost_fp64`, `lost_fp128`, `kept`, `order_le_ripple`, `order_lost` | one example; family (`lost_of_abs_le`: every binary interchange format with at most 810 digits); construction |
| [`Depth.lean`](Depth.lean) | When this formalization's compact velocity and admissible forces start | `Depth.origin_cut`, `origin_cut_schedule`, `origin_ne_zero_iff`, `restBefore`, `isStart`, `isStart_scaled`, `isStart_force`, `breakdown_isStart`, `pow_le_band`, `firstBand_pow_le`, `Depth.Retimed.isStart_iff`, `isStart_rescale`, `isStart_dilate`, `isStart_later`, `isStart_pull` | family; construction; all fields |
| [`Relations.lean`](Relations.lean) | How the statements of this folder relate to each other and to the earlier ones | `Relations.round_bpow_add`, `order_lost_of_exp`, `round_add_ne_round`, `eventually_lastReach_between` | all; one example; construction (`eventually_lastReach_between`) |

To build this part of the library:

`lake build NavierStokesPrecision`

## Further reading

- [Level 7 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-7.html)
- [What changes the blowup: the precision of a computation](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html#precision)
- [How the results of the further libraries fit together](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#fit-folder-precision)
- [Comparison of the level 7 theorem with the original](https://lean-dojo.github.io/BlowupZoo/sheets/level-7.pdf)
- [Level 7: the forced Navier–Stokes equations](../README.md)
- [Experiments](../Experiments/README.md), with the thought experiments `precision` and `depth` and their rounding laws
