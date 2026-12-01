# Level 4: The De Gregorio model

What if we go all the way, and put transport into the vortex stretching model of level 3 at full strength? The resulting equation is the De Gregorio model,

$$
\omega_t+u\omega_x=u_x\omega,\qquad u_x=H\omega,
$$

where $H$ is the Hilbert transform on $\mathbb{R}$.

Unlike the models of levels 3 and 3.5, the blowup result of Chen, Hou and Huang is not based on an explicit solution. Their approach is to construct an approximate self-similar profile numerically and establish stability around it in dynamically rescaled variables.

So this is the first level of BlowupZoo where the main theorem relies on certified numerical computation. We formalize the argument starting from the authors' published profile data, including the numerical estimates, the stability argument and the reconstruction of the singularity in physical time.

## What we prove

The main comparator statement, [`deGregorio_blowup`](../ComparatorChallenges/DeGregorioBlowup.lean), establishes the existence of smooth, compactly supported initial data $w_0$, a finite time $T>0$, and a classical solution $\omega$ on $\mathbb{R}\times[0,T)$ with the following properties:

- **Finite-time blowup.** The spatial supremum of $|\omega(x,t)|$ tends to infinity as $t\to T$.
- **Self-similar profile.** There exists a nonzero, compactly supported profile $\Omega\in H^1(\mathbb{R})$ satisfying

  $$
  (c_lx+U)\Omega_x=(c_\omega+U_x)\Omega
  $$

  almost everywhere, where $U(x)=\int_0^xH\Omega$ and $c_\omega<0$.

- **Convergence.** There exist positive scaling factors $C_\omega(t)$ and $C_l(t)$ such that

  $$
  \int_{\mathbb{R}}(1+x^{-4})
  |C_\omega(t)\omega(C_l(t)x,t)-\Omega(x)|^2\thinspace dx
  \longrightarrow 0\quad(t\to T).
  $$

- **Expanding singularity.** The scaling exponent is $\gamma=-c_l/c_\omega=-1$.

The classical solution is continuously differentiable in space and time and compactly supported at each time. Its velocity is normalized by $u(0,t)=0$, and the equation holds pointwise, including at the initial time with a right time derivative.

The underlying library theorem, [`DeGregorio.blowup`](Outline.lean), additionally establishes oddness of the initial datum, proximity to the reference profile in the weighted energy norm, and convergence in both $L^2(\mathbb{R})$ and the paper's weighted space $L^2(\varphi)$ on $(0,10)$.

We also prove [`DeGregorio.blowup_unique`](Blowup.lean), which establishes smoothness of both the vorticity and velocity, as well as uniqueness among classical solutions satisfying the stated local uniform support and regularity conditions.

The [extended comparator statement](../ComparatorChallenges/DeGregorioBlowupExtended.lean) includes the blowup rate, the asymptotically self-similar representation, Remarks 1.3 and 1.4 of the paper, weighted regularity at the origin, and the limiting behavior of the vorticity on bounded spatial intervals.

## Comparison with the original result

Our starting point is Theorem 1 of:

J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D Euler equations*, Communications on Pure and Applied Mathematics, 74 (2021), 1282–1350. [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).

There are several subtleties in translating the result into Lean. For instance, the precise weighted convergence norm is specified later in the paper, and the normalization of the velocity follows from the symmetry used in Section 4. The paper also relies on local well-posedness without explicitly defining the entire solution class in the theorem statement.

We document these choices as (R1)–(R7) in the independent comparator statement. In particular, the basic comparator asks for a $C^1$ solution rather than a smooth and unique one, and its convergence weight $1+x^{-4}$ does not capture the singular behavior of the paper's weight at $x=10$.

The extended comparator recovers several of these properties, although its weighted regularity and convergence statements still do not capture the full weighted space of the paper. These distinctions are worth keeping explicit when comparing the original and formalized results.

## From stability to blowup

The central idea of the proof is to study the singularity in a different coordinate system. Under the dynamic rescaling

$$
\widetilde{\omega}(x,\tau)
=
C_\omega(\tau)\omega(C_l(\tau)x,t(\tau)),
$$

a self-similar singularity becomes a stationary solution of the rescaled equation.

The difficulty is that we do not have an explicit formula for this stationary solution. Instead, we start with a numerically constructed approximate profile $f_0$ and study the evolution of the perturbation

$$
q=\widetilde{\omega}-f_0.
$$

The main question is whether the residual of the approximate profile is sufficiently small compared with the damping available in the linearized equation.

Combining the linear, nonlinear and residual estimates gives the following energy inequality in Lean:

$$
\frac12\frac{dE^2}{d\tau}
\leq
-\frac{3}{20}E^2+100E^3+\varepsilon E,
$$

where $\varepsilon$ measures the residual of $f_0$ in the steady equation. We certify the bound

$$
\varepsilon^2\leq
\frac{29663}{12\times10^{12}}
<2.5\times10^{-9}.
$$

This is sufficient to close the bootstrap at $E_\ast=1/2000$. A solution starting sufficiently close to the reference profile remains close for all rescaled time and eventually converges to an exact stationary profile.

The final step is to return to physical variables. Although the rescaled solution exists globally, the corresponding physical time remains finite. The common scaling rate stays negative, and the vorticity becomes unbounded as the physical time approaches $T$.

The equality of the two scaling rates,

$$
c_l=c_\omega=-\frac{\widetilde{u}(10)}{10},
$$

gives the expanding exponent $\gamma=-1$.

## How the proof is organized

The main entry point is [`Outline.lean`](Outline.lean), where the argument is assembled from eight mathematical steps.

| Step | Main result |
|---|---|
| Residual estimates | `canonical_forcing_energy_le` |
| Linear stability in the weighted $L^2$ norm | `profileCertificate` |
| Stability of the derivative energy | `refined_certificate` |
| Construction of smooth initial data | `exists_normalized_local_trajectory_below_threshold` |
| Global continuation in rescaled time | `exists_global_of_fixed_profile_bounds` |
| Convergence and reconstruction of blowup | `physical_stationary_blowup` |
| Negativity of the scaling rate | `forwardRate_le` |
| Regularity at the initial time | `physical_initial_regularity` |

The numerical part includes bounds on the coefficients of the linearized operator and a certified estimate $\mathrm{tr}(X^4)<16$ for a $6\times6$ matrix of weighted pairings. Together with the derivative estimates, these control the nonlocal terms in the energy argument.

A more detailed mathematical account is available in the [proof in words](https://lean-dojo.github.io/BlowupZoo/overlay/informal-de-gregorio/viewer/index.html). We also document [where the formal proof differs from the original argument](https://lean-dojo.github.io/BlowupZoo/overlay/informal-de-gregorio/viewer/index.html#page=18).

## Certified computation

We reconstruct the reference profile from the 8,001 published values in `w8000.mat`, using binary64 arithmetic. The input files, their SHA-256 hashes and the reconstruction procedure are recorded in [`Profiles/provenance.json`](Profiles/provenance.json).

The numerical inequalities are certified using the `cega` tactic from [SymLean](https://github.com/lean-dojo/SymLean). These include the residual integrals, bounds on the profile and its derivatives, positivity of the energy weights, and the inequalities required to close the stability argument. The default build checks the certificates in Lean's kernel.

The underlying mathematical infrastructure, including the Hilbert transform, characteristics, local existence, uniqueness, energy identities and dynamic rescaling, is developed in [PDEAtlas](https://github.com/lean-dojo/PDEAtlas).

## Understanding the constants

How much can we improve the stability budget by sharpening the residual estimates? And what does that tell us about the scaling rates or the physical blowup time? These are exactly the questions our [web of constants](../Constants/README.md) is for.

[`Constants.lean`](Constants.lean) records the dependencies, and the `propagate_constants` command derives improved bounds together with their Lean proofs.

| Quantity | Certified bound |
|---|---|
| Squared residual energy | $\varepsilon^2\leq2.4604\times10^{-9}$ |
| Common scaling rate | $-0.717137111\leq c_\omega\leq-0.68113711$ |
| Physical blowup time | $1.3944\lesssim T\lesssim1.4682$ |

The exact bounds for the blowup time are

$$
\frac{10^9}{717137111}\leq T
\leq\frac{10^8}{68113711}.
$$

The original paper doesn't give a numerical value for $T$, so these bounds are a nice side effect of making the quantitative dependencies of the proof explicit :)

## Navigating the formalization

| Directory | Contents |
|---|---|
| [`Profiles/`](Profiles) | Reference profile, spline reconstruction, velocity, energy weights and initial data |
| [`Certificates/`](Certificates) | Certified numerical inequalities and residual estimates |
| [`LinearStability/`](LinearStability) | Weighted linear energy estimates, independent of the numerical profile data |
| [`Stability/`](Stability) | Nonlinear estimates, bootstrap and energy evolution |
| [`Dynamics/`](Dynamics) | Local existence, continuation, convergence and physical reconstruction |
| [`Comparator/`](Comparator) | Proofs of the independent comparator statements |
| [`Blowup.lean`](Blowup.lean) | Smoothness and uniqueness |
| [`Outline.lean`](Outline.lean) | Main blowup theorem |

To build this part of the library:

`lake build DeGregorio`

## Further reading

- [Mathematical proof](https://lean-dojo.github.io/BlowupZoo/overlay/informal-de-gregorio/viewer/index.html)
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-4.pdf)
- [Level 4 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-4.html)
- [Previous level: generalized CLM](../GeneralizedCLM/README.md)
- [Next level: the Hou–Luo model](../HouLuo/README.md)
