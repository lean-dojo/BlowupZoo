# Level 6.5: The 3D axisymmetric Euler equations in a periodic cylinder with a solid wall

Level 6 has blowups of the 3D Euler equations in all of $\mathbb{R}^3$ and on the torus. Can a smooth flow also break down inside a container, against a solid wall? Chen and Hou proved that the 3D axisymmetric Euler equations in the cylinder $r\le1$, periodic in $z$, blow up in finite time from smooth data supported near the wall. In the meridian variables $(r,z)$, with the swirl $u^\theta$ and the angular vorticity $\omega^\theta$, the equations are

$$
D_t(ru^\theta)=0,\qquad D_t\frac{\omega^\theta}{r}=\frac{\partial_z((ru^\theta)^2)}{r^4},\qquad D_t=\partial_t+u^r\partial_r+u^z\partial_z,
$$

where the meridional velocity $(u^r,u^z)=(-\tilde\varphi_z,\tilde\varphi_r+\tilde\varphi/r)$ comes from the angular stream function $\tilde\varphi$, which solves $-(\partial_{rr}+r^{-1}\partial_r+\partial_{zz})\tilde\varphi+r^{-2}\tilde\varphi=\omega^\theta$ and vanishes at the wall $r=1$ and on the axis $r=0$.

Near the wall and at a small scale, these equations are a perturbation of the 2D Boussinesq equations in the half-plane, with the square of the angular momentum $ru^\theta$ playing the part of the temperature. So the proof repeats the stability argument of [`BoussinesqBlowup/Boundary`](../../BoussinesqBlowup/Boundary/README.md) for a truncated copy of the Boussinesq profile, with error terms that are small when the scale is small.

We formalize that argument. Like the Boussinesq library, this one takes the computer-assisted part of the proof as hypotheses, so its theorems are implications, and BlowupZoo counts the result as **formalized conditionally on stated numerical bounds**. The cylinder adds rather little to what is assumed: the Euler theorems use the same profile, the same finite-rank data and the same numerical bounds as the Boussinesq theorems, and two more numerical facts.

## What we prove

As with the half-plane library, [`ComparatorChallenges/`](../../ComparatorChallenges/README.md) has no statement file here. [`Statement.lean`](Statement.lean) states the two theorems as propositions, and [`Outline.lean`](Outline.lean) proves them.

Both theorems hold for every profile $P$, all finite-rank data $D$, all budgets $B$ and all numbers $b_V$ that satisfy the five hypotheses listed below. The main one, [`Euler.BoundaryBlowup.blowupFromBounds`](Outline.lean), is Part I, Theorem 2. It gives initial data $(u^\theta_0,\omega^\theta_0)$, a time $T\gt0$ and a classical axisymmetric solution in the cylinder on $[0,T)$ from these data with the following properties:

- **Smooth data at the wall.** $u^\theta_0$ and $\omega^\theta_0$ are smooth and $2$-periodic in $z$, $u^\theta_0$ is even and $\omega^\theta_0$ is odd in $z$, and within one period they vanish outside the half-disk $(r-1)^2+z^2\lt1/4$ at the wall.
- **Classical solution.** The swirl and the angular vorticity are $C^1$ in space and time and the stream function is $C^3$ in space. The fields are odd in $r$, which makes the axis regular, the equations hold for $0\lt r\lt1$, the stream function vanishes at $r=1$ and at $r=0$, and everything has period $2$ in $z$.
- **Finite-time blowup.** The supremum of $\lvert\omega^\theta(r,z,t)\rvert$ over $0\lt r\lt1$ tends to infinity as $t\to T^-$.

The other theorem, [`Euler.BoundaryBlowup.stabilityFromBounds`](Outline.lean), is Part I, Theorem 5 in the form that its proof gives: the truncated profile is stable for the rescaled equations near the wall, for data whose support reaches the truncation radius and for a small enough initial scale. Its conclusion `Stability P` says that there are a truncation cutoff $\tilde\chi$ and a radius $\nu\ge1$ such that for every support size $S_0\ge\nu$ there is $\varepsilon\gt0$ with the following property. Take admissible data $(\omega_0,\theta_0)$, with $\omega_0\in C^{k,\alpha}$ and $\theta_0\in C^{k+1,\alpha}$ for $k\ge5$ and $0\lt\alpha\lt1$, $\omega_0$ odd and $\theta_0$ even in $x$, supported in the ball of radius $S_0$, with $\partial_y\theta_0(0,y)=0$ for $0\le y\lt\nu/2$ and $\theta_0=a_0^2$ for some $a_0\in C^{k+1,\alpha}$ even in $x$, whose support reaches the radius $\nu$ and whose modified energy $E_{\mathrm{in},m}$ of the difference from the truncated profile $(\bar\omega_0,\bar\theta_0)$ is below $E_\ast=5\cdot10^{-6}$. Start them at any scale $C_l(0)\in(0,\varepsilon)$. Then the normalized rescaled system has a global solution from these data with $c_l\equiv\bar c_l$, and for all rescaled times $\tau\ge0$

$$
\lVert\omega-\bar\omega_0\rVert_\infty,\quad\lVert\theta_x-\partial_x\bar\theta_0\rVert_\infty,\quad\lVert\theta_y-\partial_y\bar\theta_0\rVert_\infty\lt200E_\ast,\qquad\lvert c_\omega(\tau)-\bar c_\omega\rvert\lt100E_\ast,
$$

with the norms over the rescaled domain and $\bar c_\omega$ the rate of the two-dimensional profile.

The hypotheses are the four of the Boussinesq theorems, `P.Spec`, `D.Spec P B`, `VelocityEstimates P D B` and `NumericalBounds P D B`, for the same profile, data and budgets, and one more:

| Hypothesis | What it is |
| --- | --- |
| [`CylinderCertificates P D bV`](Stability/NonlinearStability.lean) | The rate $\bar c_l$ of the profile is positive, and the vorticities of the approximate space-time solutions of the modes have bounds in a weighted class, integrated in time, by the numbers $b_V$. |

The paper prints $\bar c_l\approx3.00649798$, Part I (2.14), and uses $\bar c_l\gt2$ to control the support and the flow through the circle $\lvert x\rvert=\nu/2$, (6.115). The time-integrated bounds give the bound of the vorticity of the finite-rank part $\hat W_2$ of the perturbation, which Part I takes from (6.92), and the paper prints no values for them.

Three things are not hypotheses. [`Interfaces/TruncationCutoff.lean`](Interfaces/TruncationCutoff.lean) constructs a truncation cutoff, `stepCutoff`, from the smooth transition function of Mathlib. The positivity of the far-field damping margin of Part I (6.99) follows from the Boussinesq hypotheses (`farDampingMargin_pos`). And the auxiliary radius $\nu_2$ of the proof is set to $1$ in `Outline.lean`.

## Comparison with the original result

The Lean proof follows the papers of Chen and Hou, with Theorems 2 and 5 of Part I as its starting point:

J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with smooth data I: Analysis*, [arXiv:2210.07191v4](https://arxiv.org/abs/2210.07191v4), Section 6.

J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with smooth data II: Rigorous numerics*, [arXiv:2305.05660v3](https://arxiv.org/abs/2305.05660v3).

Most of the readings concern Theorem 5. The Lean statement `Stability P` is the form that its proof uses, and it differs from the printed statement in these points:

- The profile is the truncation (6.64)-(6.66) of the Boussinesq profile, and the energy is $E_{\mathrm{in},m}$ of (6.15) with the weights of (6.74).
- The support of the data reaches the radius $\nu$, so that $S(0)\ge\nu$ as in (6.67), and $\partial_y\theta_0(0,y)=0$ for $0\le y\lt\nu/2$, which Section 6.4.2 uses.
- The quantifiers are those of the proof: first $\nu$, then for every support size a threshold for the initial scale.
- The rate is centred at the rate of the two-dimensional profile, as in (6.111), and not at the rate of the truncated profile at the scale $C_l(\tau)$. Part I writes $\bar c_\omega$ for both.
- The datum $\theta_0$ has a square root of the same regularity, the angular momentum, from which the swirl is recovered. Part I leaves this implicit.
- The rescaled vorticity equation (6.13) carries the term $c_\omega\omega$, as the line above it and (6.73) do.

A few more readings concern the setting. `IsClassicalAxisymmetricSolutionOn` states the equations in the meridian coordinates off the axis, not the Cartesian equations. The rate $c_l=\bar c_l$ of (6.70) is derived and not assumed: the finite initial energy forces the jets of the data at the origin to match those of the profile (`spatialRate_eq_of_modifiedEnergy_lt_top`). In Lemma 6.11 the equation $-\Delta\Psi=\Omega$ alone does not fix the stream function, so Lean takes the solution that vanishes on the boundary, is odd in $x$ and grows more slowly than $\lvert x\rvert^2$.

Two results that Part I uses without a full proof are theorems here. Part I uses the local well-posedness of the axisymmetric Euler equations near the wall (the footnote before (6.63), and a citation in Section 6.5); in Lean it is the theorem `wallWellPosedness`, built on the local theory of the half-plane vorticity-stream system for a general velocity law in [PDEAtlas](https://github.com/lean-dojo/PDEAtlas). Part I only sketches the weighted $C^{1/2}$ bound of Lemma 6.12; here it is proved, with a constant that depends on the cutoff and not on the source.

What the formalization does not capture is what the Boussinesq library does not capture: no profile is constructed, the velocity estimates of Part II, Lemma 2.3 are not proved, and neither are the numerical bounds. The two cylinder facts are hypotheses too; of these, the time-integrated norms of the mode vorticities need the approximate space-time solutions. The constants of Theorem 5, the truncation radius $\nu$ and the threshold of the initial scale, are not computed: the theorem is an existence statement in them, as in the paper. Since $\gamma=\alpha_{g,n}-1/3=10^{-8}$, the required $\nu$ is astronomically large, Part I (6.112).

## From the half-plane to the cylinder

Near the point $r=1$, $z=0$ of the wall, Chen and Hou use the coordinates $x=z/C_l$ and $y=(1-r)/C_l$, and the variables $\theta=C_\theta(ru^\theta)^2$, $\omega=C_\omega\omega^\theta/r$ and $\varphi=C_\omega C_l^{-2}\tilde\varphi$. The scale follows $C_l(\tau)=C_l(0)\exp(-\int_0^\tau c_l)$. With $r=1-C_ly$ the system becomes, on the strip $0\lt y\lt1/C_l$,

$$
\theta_\tau+(c_lx+u)\cdot\nabla\theta=c_\theta\theta,\qquad\omega_\tau+(c_lx+u)\cdot\nabla\omega=c_\omega\omega+\frac{\theta_x}{r^4},
$$

$$
-\Delta\varphi+\frac{C_l}{r}\varphi_y+\frac{C_l^2}{r^2}\varphi=r\omega,\qquad u=-\varphi_y+\frac{C_l}{r}\varphi,\qquad v=\varphi_x,
$$

with $\varphi=0$ at the wall $y=0$. The source $\theta_x/r^4$ is the Boussinesq source plus $((1-r^4)/r^4)\theta_x$, which is small when $C_ly$ is small, and the velocity is the Boussinesq velocity $(-\varphi_y,\varphi_x)$ plus the wall correction $(C_l/r)\varphi$ in its first component. These two terms and the lower-order terms of the elliptic equation are what the cylinder adds.

So the support of the solution has to stay near the wall point. In the rescaled variables it expands, because the dilation $c_lx$ pushes particles outward, but the scale shrinks at the same rate. With a velocity that grows sublinearly, $\lvert u\rvert\lesssim\lvert x\rvert^{1-\delta}$, and $c_l\gt0$, the support size $S(\tau)$ of Definition 6.2 satisfies

$$
C_l(\tau)(1+S(\tau))\le C(S(0))\thinspace C_l(0)\qquad\text{for all }\tau\ge0,
$$

so in physical variables the support stays near the wall point.

The elliptic equation of the cylinder has no explicit kernel. The integrating factor $r^{1/2}$ turns it into a Poisson equation with a lower-order term, Part I (6.16),

$$
-\Delta\varphi^\dagger=\Omega^\dagger-\frac{3C_l^2}{4r^2}\varphi^\dagger,\qquad\varphi^\dagger=\varphi r^{1/2},\qquad\Omega^\dagger=\omega r^{3/2},
$$

and cutoffs localize it, so that the Green potential of the half-plane applies. This gives the estimates of Section 6.2 and the comparison of the 3D velocity with the planar velocity of the same vorticity.

The Boussinesq profile does not have compact support, and a solution in the cylinder must stay away from the axis. So the profile is truncated at a large radius $\nu$, Part I (6.64)-(6.66):

$$
\bar\omega_0=\chi_\nu\bar\omega,\qquad\bar\theta_0=\chi_\nu(m_\nu+\bar\theta),\qquad\chi_\nu(x)=\tilde\chi(\lvert x\rvert/\nu)^2,\qquad m_\nu=2\max_{\lvert x\rvert\le2\nu}\lvert\bar\theta(x)\rvert.
$$

With these pieces, every term of the Boussinesq energy estimate is compared with its Euler counterpart. The differences are bounded by

$$
\lvert J\rvert\le C_1(C_lS+\nu^{-\gamma})(1+E_\ast+E_\ast^2),\qquad\gamma=\alpha_{g,n}-\frac{1}{3},
$$

with a constant $C_1$ fixed before $\nu$. For $\nu$ large and the scale small this is below the margins of the Boussinesq inequalities (Part I, Sections 6.4.4 to 6.4.9). The Euler bootstrap compares with the Boussinesq budgets and does not repeat them. Beyond $\lvert x\rvert=\nu/2$ the energy has other weights for $\xi_1$, the part of the perturbation of $\theta_y$ that the energy measures, and there the estimate closes with the far-field damping margin of (6.98)-(6.99),

$$
-2\bar c_\omega-\alpha_{g,n}\bar c_l-2\mu_6E_\ast\gt0.
$$

Part I obtains it from (D.11), and so does Lean, from the far-field form of the growing-weight inequality among the Boussinesq bounds (`farDampingMargin_pos`). The rate bound $100E_\ast$ holds at every time because the strain of the perturbation is the scalar functional with scale $\mu_6=61$ in the energy $E_{4,m}$ of the bootstrap,

$$
\lvert c_\omega-\bar c_\omega\rvert\le61E_{4,m}(\tau)+C_2(\nu^{-\gamma}+C_lS),
$$

and the choice of $\nu$ and of the initial scale makes the last term smaller than $39E_\ast$.

The solution is then global in rescaled time and stays near the truncated profile. The physical time is the integral of the vorticity scale, $T=\int_0^\infty C_\omega$, which is finite because $c_\omega\le\bar c_\omega+100E_\ast\lt0$. At a point $x_\ast$ with $\lvert x_\ast\rvert\lt\nu$ and $\lvert\bar\omega(x_\ast)\rvert\gt200E_\ast$, where $\bar\omega_0=\bar\omega$, the physical vorticity at the dilated point is at least $C_\omega(\tau)^{-1}(\lvert\bar\omega(x_\ast)\rvert-200E_\ast)$, which tends to infinity. The solution near the wall is lifted to an axisymmetric solution of the cylinder, whose angular vorticity at the physical point is $r$ times the vorticity of the wall system, with $r\ge7/8$ there.

## How the proof is organized

The main entry point is [`Outline.lean`](Outline.lean). It proves the two propositions of `Statement.lean` and names the theorem of each step.

| Step | Main result |
|---|---|
| Local well-posedness near the wall, with the continuation criterion | `wallWellPosedness` |
| The inner estimates, every term compared with its Boussinesq counterpart | `exists_bootstrapEstimates` |
| The finite-rank split $W=W_1+\hat W_2$ on every horizon of the closing argument | `exists_closingEstimates` |
| Closing the bootstrap | `exists_closing_of_certificates` |
| Theorem 5 | `stability_of_certificates` |
| Smooth data near the truncated profile | `exists_smooth_admissibleData` |
| The return to physical time and the lift to the cylinder | `finiteTimeBlowup_of_isGlobalWallSolution`, `finiteTimeBlowup_of_certificates` |

The two headline theorems are `stability_of_certificates` and `finiteTimeBlowup_of_certificates` applied to the bundle `Certificates P D B` of the last three Boussinesq hypotheses, to `P.Spec` and the cylinder bounds, to the cutoff `stepCutoff` and to $\nu_2=1$. They use the Boussinesq estimates through the bundle.

The results of Part I, Section 6 that these steps rest on are theorems of the folder:

| Part I | Lean |
|---|---|
| Lemma 6.4 | `abs_rescaledStream_le` |
| Proposition 6.6 | `exists_norm_fderiv_weightedStream_le` |
| Proposition 6.7 | `exists_hessian_localizedStream_sub_le` |
| Proposition 6.8 | `exists_weightedStream_sub_mixed_le` |
| Proposition 6.9 | `exists_correctedSource_le` |
| Lemma 6.11 | `exists_hessian_expansion` |
| Lemma 6.12 | `exists_abs_correctedHessian_sub_le` |
| Proposition 6.15 | `outerEstimate_of_characteristics` |

A more detailed mathematical account is in the [proof in words, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/informal-chen-hou-boundary/viewer/index.html).

## Navigating the formalization

| Directory | Contents |
|---|---|
| [`Interfaces/`](Interfaces) | The statements: the physical and the rescaled system, the truncated profile, the modified energy, the data and `Stability P`; the well-posedness interface near the wall; a truncation cutoff |
| [`LocalTheory/`](LocalTheory) | The velocity law near the wall and local well-posedness with the continuation criterion |
| [`Normalization/`](Normalization) | The normalized dynamic rescaling equations |
| [`Localized/`](Localized) | Part I, Section 6.2: the localized elliptic equation and Propositions 6.6 to 6.9 |
| [`Velocity/`](Velocity) | The comparison of the velocity with the planar one (Lemmas 6.11 and 6.12) |
| [`Stability/`](Stability) | Part I, Sections 6.3 and 6.4: the residual of the truncated profile, the comparison of every term with its Boussinesq counterpart, the far field (Proposition 6.15), the closing of the bootstrap and Theorem 5 |
| [`Blowup/`](Blowup) | Smooth data, the lift from the wall coordinates to the cylinder, the return to physical time |
| The other modules of this folder | The rescaled system and the change of variables, the integrating factor, the stream function of the cell (Lemma 6.4), the support of the rescaled solution and its control, the symmetry |
| [`Statement.lean`](Statement.lean) | The two theorems as propositions |
| [`Outline.lean`](Outline.lean) | Their proofs, with the theorem of each step |

This library is part of plain `lake build`, and it imports no module of the library `Euler` of level 6. To build this part of the library:

`lake build EulerBoundaryBlowup`

## Further reading

- [Proof in words, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/informal-chen-hou-boundary/viewer/index.html)
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-6.5.pdf)
- [What the boundary blowup assumes](https://lean-dojo.github.io/BlowupZoo/ladder/assumptions/boundary-blowup.html)
- [Level 6.5 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-6.5.html)
- [The argument in the half-plane: 2D Boussinesq](../../BoussinesqBlowup/Boundary/README.md)
- Previous level: the Euler equations, [with a force](../README.md), [without a force](../../Euler/README.md) and [on the torus](../../Euler/Torus/README.md)
- [Next level: the forced Navier–Stokes equations](../../NavierStokes/README.md)
