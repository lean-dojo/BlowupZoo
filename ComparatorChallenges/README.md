# The Comparator challenges

Each challenge has a statement file `<Challenge>.lean` and a configuration `<Challenge>.json`. The statement file
imports Mathlib only and ends with a placeholder proof, as [comparator](https://github.com/leanprover/comparator)'s
format requires. The configuration names the library module that proves it and the axioms the proof may use. The
statement files BoussinesqBlowup, EulerBlowup and AffineCore are the `Challenge.lean` files of Alpöge and Buckmaster's
projects and NavierStokes and Euler are OpenAI's, all five byte-identical to the originals. The `.yaml` files are the
[formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) records of the original projects, one
per theorem for the first three and `NavierStokesAndEuler.yaml` for OpenAI's two. NavierStokesNonuniqueness was written
for this repository from the paper of Hou, Wang and Yang alone, before the library's statement was read; its solution
module is the library module that proves `NavierStokes.nonuniqueness`. DeGregorioBlowup was written the same way from
the paper of Chen, Hou and Huang, and `DeGregorio/Comparator/Solution.lean` proves it from `DeGregorio.blowup`.
DeGregorioBlowupExtended adds the uniqueness and smoothness of the same solution, its blowup rate and self-similar form,
and Remarks 1.3 and 1.4; `DeGregorio/Comparator/Extended.lean` proves it from `DeGregorio.blowup_unique`.

| Challenge | Theorems | Proved in | From the library theorems |
| --- | --- | --- | --- |
| [BoussinesqBlowup](BoussinesqBlowup.lean) | `boussinesq_smooth_force_blowup` | [BoussinesqBlowup/Solution.lean](../BoussinesqBlowup/Solution.lean) | `BoussinesqBlowup.Num.Cert.gradientBlowup` |
| [EulerBlowup](EulerBlowup.lean) | `euler_smooth_force_blowup` | [EulerBlowup/Solution.lean](../EulerBlowup/Solution.lean) | `EulerBlowup.Num.Cert.theorem01prime` |
| [AffineCore](AffineCore.lean) | `forced_boussinesq_affine_core_blowup` | [AffineCore/Solution.lean](../AffineCore/Solution.lean) | `AffineCore.StaircaseBlowupStatement.proof` |
| [NavierStokes](NavierStokes.lean) | `NavierStokes.Comparator.navier_stokes_breakdown_R3`, `NavierStokes.Comparator.navier_stokes_breakdown_periodic` | [NavierStokes/Comparator/Solution.lean](../NavierStokes/Comparator/Solution.lean) | `NavierStokesR3.theorem_1_1`, `NavierStokes.PeriodicPaper.periodic_corollary` |
| [Euler](Euler.lean) | `Euler.euler_breakdown_R3`, `Euler.exists_compact_smooth_euler_singularity` | [Euler/Comparator/Solution.lean](../Euler/Comparator/Solution.lean) | `EulerOrdinarySobolev.FiniteLifespan.maximalGradientNorm_limsup` and `EulerOrdinarySobolev.FiniteLifespan.vorticity_lintegral_eq_top` for the lifespan `EulerPacketInduction.lifespan` |
| [DeGregorioBlowup](DeGregorioBlowup.lean) | `DeGregorioBlowup.deGregorio_blowup` | [DeGregorio/Comparator/Solution.lean](../DeGregorio/Comparator/Solution.lean) | `DeGregorio.blowup` |
| [DeGregorioBlowupExtended](DeGregorioBlowupExtended.lean) | `DeGregorioBlowup.deGregorio_blowup_extended` | [DeGregorio/Comparator/Extended.lean](../DeGregorio/Comparator/Extended.lean) | `DeGregorio.blowup_unique`, with the blowup rate, the self-similar form (1.5) and Remarks 1.3 and 1.4 |
| [NavierStokesNonuniqueness](NavierStokesNonuniqueness.lean) | `NavierStokes.nonuniqueness` | [NavierStokes/Nonuniqueness.lean](../NavierStokes/Nonuniqueness.lean) | `NavierStokes.nonuniqueness` itself, from `NavierStokes.Nonuniqueness.Statement.of_unstableProfile` |

## Running a challenge

Comparator needs [landrun](https://github.com/Zouuup/landrun) and
[lean4export](https://github.com/leanprover/lean4export) on `PATH`. Its guarantees assume that the proof has not
been compiled in the checking environment before, so start from a fresh clone. From the repository root,

```sh
lake exe cache get
lake exe comparator ComparatorChallenges/NavierStokes.json
```

builds the statement file on its own, exports it, builds the solution module, checks that it proves exactly the
stated theorems with no axioms beyond `propext`, `Quot.sound` and `Classical.choice`, and replays every proof in Lean's
kernel. The other challenges run the same way with their own `.json` file. A run takes from about a quarter of
an hour for NavierStokes to about three hours for BoussinesqBlowup and EulerBlowup, most of it the kernel replaying the
interval certificates on one thread. The [comparator README](https://github.com/leanprover/comparator) gives the
sandboxed form of the command.

DeGregorioBlowup, DeGregorioBlowupExtended and NavierStokesNonuniqueness are too large for the replay on one thread:
replaying the proof of `DeGregorio.blowup` went past 600 GB of memory, and the closure of `NavierStokes.nonuniqueness`
holds 30,090 natural-number literals of up to 173 million bits, which lean4export prints and Comparator parses back in
quadratic time. Their `.statement.json` configurations set `kernel_replay` to `false`, an option of a patched
Comparator that keeps the statement, definition and axiom checks and skips only the replay. Kernel acceptance of the
proofs then comes from the default build, which checks every certificate in the kernel. The three patches are in
[patches](patches/), against Comparator v4.35.0 (e3dcf308) and lean4export 5a9a355:

- `comparator-kernel-replay.diff` adds the option (default `true`, so the default behaviour is unchanged).
- `lean4export-nat-printer.diff` prints literals above 1,000 digits by splitting at a power of ten. On the full
  De Gregorio export its output is byte-identical to the stock printer.
- `lean4export-nat-parser.diff` adds a fast path to the literal parser for plain digit strings and falls back to
  `String.toNat?` for every other string. The parsed De Gregorio export is identical with and without it, and every
  literal of the nonuniqueness closure was checked against an independent decimal computation.

With the patches, the De Gregorio check takes about four minutes and the nonuniqueness check about 75 minutes, both on
one thread. Both report "Your solution's statements, definitions and axioms are okay (no kernel replay)." The pinned
Comparator ignores `kernel_replay` and replays the proofs.

All the configurations set `enable_nanoda` to `false`. [Nanoda](https://github.com/ammkrn/nanoda_lib) is an optional
second kernel. Many numerical bounds in both halves of the repository are proved with the `cega` tactic of LeanCAS, and
the interval certificates behind them export to a file too large for nanoda. Lean's own kernel still checks every
proof.

## The statements

The Alpöge–Buckmaster statements below are the ones their projects give. The OpenAI statements are paraphrases of the
two Lean files.

### The planar Boussinesq equations

**Theorem.** For every κ > 0 there exist T > 0, maps θ, p, f_θ : ℝ × ℝ² → ℝ and u, f_u : ℝ × ℝ² → ℝ² with the
following properties, every time t below ranging over the half-open interval [0, T).

- θ, u and p are C^∞ on [0, T) × ℝ², u(t, ·) is divergence-free, u(t, ·) and θ(t, ·) are square-integrable, and the
  two equations ∂ₜθ + u·∇θ = f_θ and ∂ₜu + (u·∇)u + ∇p = κ θ e₂ + f_u hold at every point (the time derivative is
  taken within [0, ∞), hence one-sided at t = 0).
- At every t the pair (θ(t, ·), u(t, ·)) is odd under x ↦ −x, that is θ(t, −x) = −θ(t, x) and u(t, −x) = −u(t, x),
  and the forcing pair (f_θ(t, ·), f_u(t, ·)) is odd in the same sense.
- θ(0, ·) and u(0, ·) have compact support.
- f_θ and every component of f_u are C^∞ on [0, T) × ℝ² with every mixed space-time derivative bounded there, and
  vanish outside a fixed ball.
- There is a function g with g(t) → +∞ as t ↑ T such that at every t the gradient of θ satisfies
  ‖∇θ(t, x)‖ ≥ g(t) at some point x. In particular ‖∇θ(t, ·)‖_∞ → ∞.
- θ itself stays bounded: there is a single M with |θ(t, x)| ≤ M at every t and every x.
- For every M there are times t arbitrarily close to T (frequently as t ↑ T) at which the vorticity
  ω = ∂₁u₂ − ∂₂u₁ satisfies |ω(t, x)| ≥ M at some point x, so that ‖ω(t, ·)‖_∞ is unbounded near T in the limsup
  sense.
- For every T′ with 0 < T′ < T, the pair (θ, u) belongs on [0, T′] to the finite-energy Lipschitz class for κ and the
  forces (f_θ, f_u), and every member (θ′, u′) of that class with the same initial temperature and velocity coincides
  with (θ, u) on [0, T′]. The class consists of the pairs (θ, u) locally Lipschitz on [0, T′] × ℝ² with
  sup_t (‖θ(t)‖_{L²} + ‖u(t)‖_{L²}) < ∞ and sup_t (‖∇θ(t)‖_{L^∞} + ‖∇u(t)‖_{L^∞}) < ∞, with u divergence-free almost
  everywhere at every time, that satisfy the transport equation for θ almost everywhere on [0, T′] × ℝ² and the
  momentum equation with buoyancy κ θ e₂ and force f_u in weak, pressure-free form.

In words: for each buoyancy constant κ > 0 there exist a time T > 0, smooth compactly supported finite-energy
initial data odd under x ↦ −x, and smooth forces vanishing outside a fixed ball with every derivative bounded up to
time T, which together produce a classical solution of the planar inviscid Boussinesq system on [0, T) × ℝ² that is
unique in the natural strong class on every shorter interval, whose temperature remains bounded while its gradient
becomes unbounded as t ↑ T, and whose vorticity is unbounded along a sequence of times approaching T.

### The forced Euler equations in three dimensions

**Theorem.** There exist T > 0, maps u, f : ℝ × ℝ³ → ℝ³ and p : ℝ × ℝ³ → ℝ with the following properties, every
time t below ranging over the half-open interval [0, T).

- u and p are C^∞ on [0, T) × ℝ³, u(t, ·) is divergence-free and square-integrable, and ∂ₜu + (u·∇)u + ∇p = f holds
  at every point (the time derivative is taken within [0, ∞), hence one-sided at t = 0).
- u(0, ·) has compact support.
- Every component of f is C^∞ on [0, T) × ℝ³ with every mixed space-time derivative bounded there, and f vanishes
  outside a fixed ball.
- There is a function g with g(t) → +∞ as t ↑ T such that at every t the vorticity ω = curl u satisfies
  ‖ω(t, x)‖ ≥ g(t) at some point x. In particular ‖ω(t, ·)‖_∞ → ∞.
- For every M there exist T′ ∈ [0, T) and an integrable function h ≥ 0 on [0, T′] such that at every s ∈ [0, T′] one
  has h(s) ≤ ‖ω(s, x)‖ at some point x, and ∫₀^{T′} h ≥ M. In particular ∫₀^T ‖ω(t, ·)‖_∞ dt = +∞.
- For every T′ with 0 < T′ < T, u belongs on [0, T′] to the finite-energy Lipschitz class, and every member of that
  class with the same initial velocity coincides with u on [0, T′]. The class consists of the velocity fields locally
  Lipschitz on [0, T′] × ℝ³ with sup_t (‖u(t)‖_{L²} + ‖∇u(t)‖_{L^∞}) < ∞, divergence-free almost everywhere, that
  solve the momentum equation with force f in weak, pressure-free form.

In words: there exist a time T > 0, smooth compactly supported finite-energy initial data, and a smooth force vanishing
outside a fixed ball with every derivative bounded up to time T, which together produce a classical solution of the
incompressible Euler equations on [0, T) × ℝ³ that is unique in the natural strong class on every shorter interval and
whose vorticity becomes unbounded as t ↑ T.

### The affine core

Write ℝ² with coordinates (x₁, x₂), the direction of x₂ being the direction of gravity. The two-dimensional inviscid
Boussinesq system with buoyancy constant 1 and forcing (f_θ, f_u) for a temperature θ, a velocity u and a pressure p is
∂ₜθ + (u·∇)θ = f_θ, ∂ₜu + (u·∇)u + ∇p = θ e₂ + f_u, div u = 0.

**Theorem.** For every real A₀ ≥ 1 and every radial smooth compactly supported cut-off χ₀ : ℝ² → ℝ equal to 1 on the
open ball of radius 2 about the origin, there exist a finite time T > 0, forcing terms f_θ, f_u and a classical
solution (θ, u, p) of finite energy on [0, T) × ℝ² of the Boussinesq system with buoyancy constant 1, with the
following properties, every time t below ranging over the half-open interval [0, T).

- θ(t), u(t) and the forces are odd under x ↦ −x.
- The initial temperature is θ(0, x) = −(A₀/N₀) sin(N₀ x₂) χ₀(x) with N₀ = ⌈(√A₀)/2⌉ and the initial velocity is
  zero, both initial data compactly supported.
- The forces are C^∞ on [0, T) × ℝ² with every mixed space-time derivative bounded there (derivatives taken within
  [0, T) × ℝ², hence one-sided at t = 0).
- One fixed ball contains the supports of θ(t), of the vorticity curl u(t) and of both forces for every t.
- u(t) is the Biot–Savart velocity of its vorticity through the logarithmic kernel, and the pressure vanishes at the
  origin.
- The temperature stays bounded on [0, T) × ℝ² while the supremum norm of its gradient tends to +∞ as t ↑ T, and the
  supremum norm of the vorticity has limes superior +∞ as t ↑ T.
- On every [0, T′] with 0 < T′ < T the pair (θ, u) belongs to the finite-energy Lipschitz class defined with these
  forces (momentum equation in weak, pressure-free form) and is the only member of that class with its initial values.

In words: for explicit odd initial temperature data and zero initial velocity there are a finite time T and a smooth,
compactly supported forcing with every derivative bounded up to T which together produce a classical solution of the
forced planar Boussinesq system whose temperature stays bounded while its gradient blows up at time T, the solution
being unique in the natural strong class on every shorter interval.

The precise content is the proposition `AffineCore.External.Theorem1` defined in [AffineCore.lean](AffineCore.lean).
The library module [AffineCore/Statement/External.lean](../AffineCore/Statement/External.lean) repeats its
definitions word for word and in the same order, because comparator compares the names of auxiliary lemmas, which
Lean assigns per file. The library also proves an internal form of the theorem that carries the staircase of stage
times and amplitudes, and the statement above is a corollary of it.

### Navier–Stokes on ℝ³ and on the torus, alternatives (C) and (D)

[NavierStokes.lean](NavierStokes.lean) adapts the
[Formal Conjectures formalization](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Millennium/NavierStokes.lean)
of the [Clay problem description](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf), with its
definitions inlined so that the file imports Mathlib only. A global smooth solution with viscosity ν, initial
velocity u₀ and force f is a pair (v, p), C^∞ on ℝ³ × [0, ∞), with ∂ₜv + (v·∇)v = νΔv − ∇p + f, ∇·v = 0 and
v(·, 0) = u₀, the time derivative taken within [0, ∞).

**Theorem (C).** For every ν > 0 there exist a smooth divergence-free u₀ on ℝ³ and a smooth force f on
ℝ³ × [0, ∞) such that every derivative of u₀ decays faster than any power of 1 + |x|, every derivative of f decays
faster than any power of 1 + |x| + t, and no global smooth solution has v(·, t) square-integrable at every t with
∫ |v(x, t)|² dx bounded uniformly in t.

**Theorem (D).** For every ν > 0 there exist a smooth divergence-free u₀ and a smooth force f, both 1-periodic in
each coordinate of space, such that every derivative of f decays faster than any power of 1 + t, and no global
smooth solution has v and p both 1-periodic in space.

In both, the initial velocity of the construction is zero and the force is the one the construction produces.

### The unforced Euler equations on ℝ³

[Euler.lean](Euler.lean) specializes the same definitions to zero viscosity and zero force. Formal Conjectures has
no Euler statement, and this one was written for OpenAI's project.

**Theorem (`Euler.euler_breakdown_R3`).** There is a smooth divergence-free u₀ on ℝ³, with every derivative decaying
faster than any power of 1 + |x|, from which ∂ₜv + (v·∇)v = −∇p, ∇·v = 0 has no global smooth solution that is
square-integrable at every time with uniformly bounded energy.

**Theorem (`Euler.exists_compact_smooth_euler_singularity`).** There are a nonzero, compactly supported such u₀, a
time T* with 0 < T* ≤ 1 and a solution (v, p) on [0, T*) with the following properties.

- (v, p) solves the Euler equations on [0, T*) in the all-order Sobolev class: v(·, t) is smooth, v and its strong
  time derivative have every spatial derivative in L², continuous in time, and the pressure is differentiable in space
  at interior times. The energy ∫ |v(x, t)|² dx is bounded on [0, T*).
- For T > 0, a solution in this class from u₀ exists on [0, T] exactly when T < T*.
- On every [0, T] with T < T*, the C¹ norm sup |v| + sup |∇v| is bounded and ∫₀^T ‖ω(t)‖_∞ dt is finite, where ω is
  the vorticity.
- The C¹ norm has limsup +∞ as t ↑ T*, and ∫₀^{T*} ‖ω(t)‖_∞ dt = ∞.
- No global smooth finite-energy solution from u₀ exists.

### Nonuniqueness of suitable Leray–Hopf solutions

[NavierStokesNonuniqueness.lean](NavierStokesNonuniqueness.lean) states Theorem 1 of
[Hou, Wang and Yang](https://arxiv.org/abs/2509.25116v2) with its Definition 1 (Leray–Hopf solutions) and Remark 1
(suitability), every notion defined from Mathlib.

**Theorem (`NavierStokes.nonuniqueness`).** There is a compactly supported u₀ on ℝ³, divergence-free in the sense of
distributions, smooth away from the origin and in Lᵠ for every q < 3, and a sequence of velocities uₙ with pressures
pₙ such that for m ≠ n the set of (t, x) ∈ (0, 1) × ℝ³ where uₘ(t, x) ≠ uₙ(t, x) has positive measure, and with the
following properties for every n.

- uₙ is a Leray–Hopf solution of ∂ₜu + u·∇u − Δu + ∇p = 0, div u = 0 on ℝ³ × [0, 1) with datum u₀: uₙ and its weak
  gradient are jointly measurable on (0, 1) × ℝ³, uₙ(0) = u₀ almost everywhere, uₙ is divergence-free and in L² with a
  weak gradient in L² at almost every time, the weak form
  −∫∫⟨u, ∂ₜv⟩ + ∫∫⟨∇u, ∇v⟩ + ∫∫⟨u·∇u, v⟩ = ⟨u₀, v(0)⟩ for smooth compactly supported divergence-free v vanishing near
  t = 1, and the energy inequality ½‖u(t)‖² + ∫₀ᵗ‖∇u‖² ≤ ½‖u₀‖² at every t ∈ [0, 1).
- (uₙ, pₙ) is suitable: pₙ ∈ L^{3/2}_loc((0, 1) × ℝ³), (uₙ, pₙ) solves the equations in the sense of distributions on
  (0, 1) × ℝ³, and the local energy inequality (∂ₜ − Δ)½|u|² + |∇u|² + div((½|u|² + p)u) ≤ 0 holds there.
- uₙ is smooth on (0, 1] × ℝ³, one-sided at t = 1.
- uₙ ∈ Lˢ(0, 1; Lᵠ(ℝ³)) for all q, s ∈ [1, ∞] with q ≥ 2 and 3/q + 2/s > 1, infinite exponents included.

The paper's energy inequality integrates the dissipation to T; the statement uses the intended upper limit t. The
docstring of the file lists how each phrase of the theorem is read.

### The De Gregorio model

[DeGregorioBlowup.lean](DeGregorioBlowup.lean) states Theorem 1 of
[Chen, Hou and Huang](https://arxiv.org/abs/1905.06387v3) for ω_t + u ω_x = u_x ω, u_x = Hω on the real line, with
its Definition 1.1, every notion defined from Mathlib. The docstring of the file lists how each phrase of the theorem
is read.

**Theorem (`DeGregorioBlowup.deGregorio_blowup`).** There are a C^∞ compactly supported w₀, a time T > 0 and a
classical solution w on ℝ × [0, T) with w(·, 0) = w₀ that is an expanding asymptotically self-similar singularity.

- w is C¹ in (x, t) on ℝ × [0, T) and compactly supported at every time, and with a velocity u with u(0, t) = 0 and
  u_x the principal-value Hilbert transform of w it satisfies the equation at every point, the time derivative being
  one-sided at t = 0.
- sup_x |w(x, t)| → ∞ as t ↑ T.
- For some positive C_ω(t) and C_l(t), C_ω(t) w(C_l(t) x, t) → Ω in L²((1 + x⁻⁴) dx) as t ↑ T, where Ω ≠ 0 is a
  compactly supported H¹ solution of the self-similar equation (1.4) with c_ω < 0 and scaling exponent
  γ = −c_l / c_ω = −1.

**Theorem (`DeGregorioBlowup.deGregorio_blowup_extended`).**
[DeGregorioBlowupExtended.lean](DeGregorioBlowupExtended.lean) adds, for the same w₀, w and Ω:

- With its velocity u, w is a classical solution from w₀ in the class of reading (R9): w is C¹ in (x, t) on
  ℝ × [0, T), u_x = Hw at every point and u(0, t) = 0 at every time, the equation holds on ℝ × (0, T), and on every
  [0, T′] with T′ < T the vorticity vanishes outside one bounded interval. Every solution (w′, u′) in this class on some
  [0, T′) agrees with (w, u) on ℝ × [0, min T T′).
- w and u are C^∞ in (x, t) on ℝ × [0, T), one-sided in time at t = 0.
- The self-similar form (1.5): (T − t) |w(x, t) − Ω(x / (T − t)^γ) / ((T − t) |c_ω|)| → 0 uniformly in x.
- The blowup rate (T − t) sup_x |w(x, t)| → sup |Ω| / |c_ω|.
- Remark 1.3, |w(x, t)| ≤ M |x| on ℝ × [0, T), and Remark 1.4, boundedness on every bounded interval up to T; in fact
  w(x, t) → (s / |c_ω|) x uniformly on bounded intervals, where s < 0 is the slope of Ω at the origin.
- (Ω′ − s)² / x² and (Ω − s x)² / x⁴ are integrable on (0, ∞).

## Authorship records of the original projects

The original projects describe their authorship as follows. The `automation` and `review` fields of each `.yaml`
record say the same.

> Boussinesq: all Lean code in this directory, the trusted statement file `Challenge.lean` included, was written by
> Claude (Anthropic) under the direction of Levent Alpöge, who wrote no Lean by hand and is to read `Challenge.lean`
> against the theorem stated above before release.

> Euler: all Lean code in this directory, the trusted statement file `Challenge.lean` included, was written by
> Claude (Anthropic) under the direction of Levent Alpöge, who wrote no Lean by hand and read `Challenge.lean` against
> the theorem stated above.

> Affine core: all Lean code in this directory, the trusted statement file `Challenge.lean` included, was written by
> Claude (Anthropic) under the direction of Levent Alpöge, who wrote no Lean by hand. `Challenge.lean` has not yet been
> read against the theorem stated above by the responsible maintainer.

OpenAI's record lists the method as an agent, GPT-6 Astra in Codex, and its review status as self-assessed.
