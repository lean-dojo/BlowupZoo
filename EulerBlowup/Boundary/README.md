# Level 6.5: The inviscid, unforced 3D axisymmetric Euler equations with swirl in a periodic cylinder with a solid wall

Level 6 considers flows without walls. Here the cylinder has radius one and period two in $z$. The initial swirl $u^\theta$ is even in $z$ and the angular vorticity $\omega^\theta$ is odd. From the stated profile and bounds, Chen and Hou's Theorem 2 gives smooth data supported near the wall for which the vorticity becomes unbounded in finite time. In the meridian variables $(r,z)$ the equations are

$$
D_t(ru^\theta)=0,\qquad D_t\frac{\omega^\theta}{r}=\frac{\partial_z((ru^\theta)^2)}{r^4},\qquad D_t=\partial_t+u^r\partial_r+u^z\partial_z,
$$

where the meridional velocity $(u^r,u^z)=(-\tilde\varphi_z,\tilde\varphi_r+\tilde\varphi/r)$ comes from the angular stream function $\tilde\varphi$, which solves $-(\partial_{rr}+r^{-1}\partial_r+\partial_{zz})\tilde\varphi+r^{-2}\tilde\varphi=\omega^\theta$ and vanishes at the wall $r=1$ and on the axis $r=0$.

Near the wall and at a small scale, these equations are a perturbation of the inviscid, unforced 2D Boussinesq equations in the upper half-plane, with the square of the angular momentum $ru^\theta$ playing the part of the temperature. So the proof repeats the stability argument of [`BoussinesqBlowup/Boundary`](../../BoussinesqBlowup/Boundary/README.md) for a truncated copy of the Boussinesq profile, with error terms that are small when the scale is small.

The two theorems in [`Statement.lean`](Statement.lean) are implications. They assume the same computed profile, finite-rank data, Part II velocity estimates and numerical bounds as the planar theorems. These draw on the authors' code checks, stored data and technical conditions; eleven comparisons between physical quantities and computed margins remain open. The cylinder adds one hypothesis: the profile's dilation rate is positive. [Theorem 5 and Theorem 2](Outline.lean) give stability near the truncated profile and finite-time blowup for the corresponding data at sufficiently small initial scale.

The two theorems are conditional **meridian $(r,z)$ theorems**. They use the same profile, responses, velocity estimates and budgets as the half-plane theorems (H1–H4); the only extra assumption for the cylinder is that the profile's spatial rate $\bar c_l$ is positive (H5). No joint instance for the authors' profile and tables is proved. The physical data carry a signed angular momentum $a_0$, but the perturbation energy compares $(\omega_0,\nabla(a_0^2))$ with the truncated profile. It is not a norm on differences of signed swirls.

## What we prove

As with the half-plane library, [`ComparatorChallenges/`](../../ComparatorChallenges/README.md) has no statement file here. [`Statement.lean`](Statement.lean) states the two theorems as propositions, and [`Outline.lean`](Outline.lean) proves them.

Both theorems hold for every profile $P$, all finite-rank data $D$, and all budgets $B$ that satisfy the five hypotheses listed below. The main one, [`Euler.BoundaryBlowup.blowupFromBounds`](Outline.lean), is Part I, Theorem 2, stated for the data of Theorem 5, as the printed theorem refers its precise statement to Theorem 5. Its conclusion `StableCylinderBlowup P` says that for every truncation cutoff $\tilde\chi$ there is a radius $\nu\gt1$ such that the class of data below is not empty, and for every bound $S_0\ge\nu$ of the support there is $\varepsilon\gt0$ such that every datum of the class, started at any scale $C_l(0)\in(0,\varepsilon)$, blows up. A datum is a rescaled vorticity $\omega_0$ and a rescaled angular momentum $a_0$ with $\theta_0=a_0^2$ (`IsCylinderBlowupData`): both smooth, $\omega_0$ odd and $a_0$ even in $x$, both zero outside the ball of radius $S_0$, with $\partial_y\theta_0(0,y)=0$ for $0\le y\lt\nu/2$, a support that reaches the radius $\nu$, so that $\nu\le S(0)\le S_0$, and $E_{\mathrm{in},m}\lt E_\ast$, so that $(\omega_0,\theta_0)$ are data of Theorem 5 below: admissible data with the reach and the energy bound that `StabilityAt` asks as well. Each datum gives initial data $(u^\theta_0,\omega^\theta_0)$ in the cylinder, a time $T\gt0$ and a classical axisymmetric solution on $[0,T)$ from these data with the following properties (`BlowsUpInCylinder`):

- **Smooth data at the wall.** $u^\theta_0$ and $\omega^\theta_0$ are smooth and $2$-periodic in $z$, $u^\theta_0$ is even and $\omega^\theta_0$ is odd in $z$, and within one period they vanish outside the half-disk $(r-1)^2+z^2\lt1/64$ at the wall. They are the datum in physical variables: on the closed cell $\lvert x\rvert\le C_l(0)^{-1}$, $0\le y\le C_l(0)^{-1}$ of (6.12), at $(r,z)=(1-C_l(0)y,C_l(0)x)$, the angular momentum $ru^\theta_0$ is $\sqrt{C_l(0)}\,a_0(x,y)$, with the sign of $a_0$, and $\omega^\theta_0=r\,\omega_0(x,y)$. The cell is $0\le r\le1$, $\lvert z\rvert\le1$, so with the period this fixes the pair on $0\le r\le1$; the statement asks for such a pair.
- **Classical solution.** The swirl and the angular vorticity are $C^1$ in space and time and the stream function is $C^3$ in space. The meridian fields are odd in $r$, the equations hold for $0\lt r\lt1$, the stream function vanishes at $r=1$ and at $r=0$, and everything has period $2$ in $z$. There is no conclusion giving a Cartesian velocity and pressure solving Euler through the axis.
- **Finite energy.** At every time $t\in[0,T)$, $t=0$ included, $r(\lvert u^r\rvert^2+\lvert u^z\rvert^2+\lvert u^\theta\rvert^2)$ is integrable over one period $0\lt r\lt1$, $\lvert z\rvert\le1$: the velocity has finite energy (`AxisymmetricFields.HasFiniteEnergy`).
- **Finite-time blowup.** The supremum of $\lvert\omega^\theta(r,z,t)\rvert$ over $0\lt r\lt1$ tends to infinity as $t\to T^-$.
- **Nearly self-similar.** There are a dynamic rescaling, with the laws (6.8)-(6.11), initial scale $C_l(0)$ and a clock that maps $[0,\infty)$ onto $[0,T)$, and a global solution of the rescaled system (6.13) from $(\omega_0,\theta_0)$, such that at every rescaled time, on the whole closed cell $\lvert x\rvert\le C_l^{-1}$, $0\le y\le C_l^{-1}$ of (6.12), at $(r,z)=(1-C_ly,C_lx)$, the angular vorticity is $rC_\omega^{-1}\omega(x,y)$, the rescaled temperature $\theta(x,y)$ is $C_\theta$ times the square of the angular momentum $ru^\theta$, and the rescaled stream function is $\phi(x,y)=C_\omega C_l^{-2}\tilde\phi(r,z)$, which is (6.10), and the rescaled fields satisfy the bounds of Theorem 5 below around the truncated profile. Staying near the profile is not by itself the blowup of the previous item; that comes from the rate margin $\bar c_\omega+100E_\ast\lt0$ and a positive vorticity observation for the solution inside the unaltered core.

The "constraint on the initial support size" of the printed theorem is the threshold $\varepsilon$ of $C_l(0)$, which depends on $S_0$. The data are given by $a_0$ and not by $\theta_0$ because Theorem 2 has a smooth swirl, given by $ru^\theta_0=\sqrt{C_l(0)}\thinspace a_0$ on the cell above, and a smooth $\theta_0\ge0$ need not have a smooth square root. The one-datum form `FiniteTimeBlowup` (smooth data with the symmetry, the period and the support, a time $T$ and a classical solution from them that blows up at $T$, without the rescaled description) follows in one line (`StableCylinderBlowup.finiteTimeBlowup`); it has no explicit finite-energy conjunct, but finite energy follows from classicality (`Blowup/Energy.lean`).

The other theorem, [`Euler.BoundaryBlowup.stabilityFromBounds`](Outline.lean), is Part I, Theorem 5 of the version of 9 December 2026, in the form its proof gives (for every cutoff, and with the readings listed below): the truncated profile is stable for the rescaled equations near the wall, for data whose support reaches the truncation radius and for a small enough initial scale, and some smooth datum of the class blows up at every sufficiently small scale. Its conclusion `Stability P` says that for every truncation cutoff $\tilde\chi$ of (6.65) there is a radius $\nu\gt1$ with two properties. First, for every bound $S_0\ge\nu$ of the support there is $\varepsilon\gt0$ with the following property (`StabilityAt`). Take admissible data $(\omega_0,\theta_0)$, with $\omega_0\in C^{k,\alpha}$ and $\theta_0\in C^{k+1,\alpha}$ for $k\ge5$ and $0\lt\alpha\lt1$, $\omega_0$ odd and $\theta_0$ even in $x$, supported in the ball of radius $S_0$, with $\partial_y\theta_0(0,y)=0$ for $0\le y\lt\nu/2$, whose support reaches the radius $\nu$ and whose modified energy $E_{\mathrm{in},m}$ of the difference from the truncated profile $(\bar\omega_0,\bar\theta_0)$ is below $E_\ast=5\cdot10^{-6}$. Start them at any scale $C_l(0)\in(0,\varepsilon)$. Then the normalized rescaled system has a global solution from these data with $c_l\equiv\bar c_l$, and for all rescaled times $\tau\ge0$

$$
\lVert\omega-\bar\omega_0\rVert_\infty,\quad\lVert\theta_x-\partial_x\bar\theta_0\rVert_\infty,\quad\lVert\theta_y-\partial_y\bar\theta_0\rVert_\infty\lt200E_\ast,\qquad\lvert u_x(\tau,0)-\bar u_x(0)\rvert,\quad\lvert\bar c_\omega-c_\omega(\tau)\rvert\lt100E_\ast,
$$

with the norms over the rescaled domain, $\bar u$ the rescaled velocity of a stream function $\bar\Psi$ of $\bar\omega_0$ at the initial scale $C_l(0)$ and $\bar c_\omega=\bar c_l/2+\bar u_x(0)$: the profile variables associated with $\bar\theta_0$, $\bar\omega_0$ and $C_l(0)$, as the printed theorem has them. Such a stream function exists, and the bounds of the strain and of the rate hold for every one of them. The rate also stays within $100E_\ast$ of the rate $\bar c_{\omega,2D}$ of the two-dimensional profile, the centre of the estimate (6.112) of the proof. The version of 9 December 2026 prints $201E_\ast$ for the three fields and $101E_\ast$ for $\lvert u_x(t,0)-\bar u_x(0)\rvert$ and $\lvert\bar c_{\omega,2D}-c_\omega(t)\rvert$; the bounds here imply these. Second, the last sentence of the theorem, "In particular, there exists smooth initial data $\omega_0,\theta_0\in C_c^\infty$ in this class with finite energy $\lVert u_0\rVert_{L^2}\lt+\infty$, such that the corresponding solution to the physical equations (6.2)-(6.4) blows up in finite time $T$": at the same $\nu$ there are a datum $(\omega_0,a_0)$ of the class above and $\varepsilon\gt0$ such that the datum blows up in the cylinder, in the sense of `BlowsUpInCylinder`, at every initial scale $C_l(0)\in(0,\varepsilon)$.

The hypotheses are the four of the Boussinesq theorems, `P.Spec`, `D.Spec P B`, `VelocityEstimates P D B` and `NumericalBounds P D B`, for the same profile, data and budgets, and one more:

| Hypothesis | What it is |
| --- | --- |
| [`CylinderCertificates P`](Stability/NonlinearStability.lean) | The rate $\bar c_l$ of the profile is positive. |

The paper prints $\bar c_l\approx3.00649798$, Part I (2.14), and uses $\bar c_l\gt2$ to control the support and the flow through the circle $\lvert x\rvert=\nu/2$, (6.116). The weighted bound of the vorticity of the finite-rank part $\hat W_2$ of the perturbation, which Part I takes from (6.92), is not a hypothesis: under the bootstrap assumption the derivatives of $\hat W_2$ through order four have one bound on the closed half-plane, its vorticity is odd in $x$ and vanishes outside a fixed disc, so it is at most a constant times $\lvert y\rvert$ and its weighted norm is bounded (`finiteRankVorticityBound_of_certificates`). The constant is not computed.

Three things are not hypotheses. [`Interfaces/TruncationCutoff.lean`](Interfaces/TruncationCutoff.lean) constructs a truncation cutoff, `stepCutoff`, from the smooth transition function of Mathlib, so the cutoffs over which `Stability P` and `StableCylinderBlowup P` quantify exist. The positivity of the far-field damping margin of Part I (6.99) follows from the Boussinesq hypotheses (`farDampingMargin_pos`). And the auxiliary radius $\nu_2$ of the proof is set to $1$ in `Outline.lean`.

## Comparison with the original result

The Lean proof follows the papers of Chen and Hou, with Theorems 2 and 5 of Part I as its starting point:

J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with smooth data I: Analysis*, [arXiv:2210.07191](https://arxiv.org/abs/2210.07191). This public link identifies Part I; the equation and page numbers here are those of Section 6 of the December manuscript.

J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with smooth data II: Rigorous numerics*, [arXiv:2305.05660v3](https://arxiv.org/abs/2305.05660v3).

The statements follow Theorems 2 and 5 of the version of 9 December 2026 of Part I, where Theorem 2 is on p. 2 and Theorem 5 on pp. 97 and 98, with the readings below. Most of the readings concern Theorem 5:

- The profile is the truncation (6.64)-(6.66) of the Boussinesq profile, and the energy is $E_{\mathrm{in},m}$ of (6.15) with the weights of (6.74).
- The support of the data reaches the radius $\nu$, so that $S(0)\ge\nu$ as in (6.67), and $\partial_y\theta_0(0,y)=0$ for $0\le y\lt\nu/2$, which Section 6.4.2 uses. The version of 9 December 2026 lists both, as (b) and (a) of Theorem 5, the second for $y\le\nu/2$; the endpoint $y=\nu/2$ follows by continuity of $\partial_y\theta_0$, so the two forms say the same.
- The quantifiers are those of the proof: for every truncation cutoff, which Section 6.4.2 fixes before the theorem, first $\nu$, then for every bound $S_0\ge\nu$ of the support one threshold for the initial scale that serves all support sizes $\nu\le S(0)\le S_0$. This is stronger than one threshold for each $S(0)$, which is the case $S_0=S(0)$.
- The rate bounds about $\bar u_x(0)$ and $\bar c_\omega$ hold for every rescaled stream function of $\bar\omega_0$ at $C_l(0)$; Lean proves that two of them agree on the closed cell (`IsRescaledStream.eqOn`), not on the whole plane where they are defined; the bound about the two-dimensional rate $\bar c_{\omega,2D}$ of (6.112), which the version of 9 December 2026 prints, is stated as well.
- Lean states (6.13) with the term $c_\omega\omega$ in its vorticity equation, as the version of 9 December 2026 prints it, with the line above the display and (6.73).
- The last sentence of the theorem is stated at the radius $\nu$ of the stability, for one datum of the class and every small initial scale. The physical stability theorem places the data within radius $1/8$ of the wall point (squared radius $1/64$); the one-datum corollary `FiniteTimeBlowup` only asks for radius $1/2$ (squared radius $1/4$). The general rescaled stability theorem does not require the temperature to have a smooth signed square root.
- "The corresponding solution" of Theorem 5 is the only one from its data at its initial scale $C_l(0)$ among the solutions of (6.13) with continuous rates $c_l$ and $c_\omega$, temperature slices of class $C^2$, and on every compact time interval fields that vanish on the closed half-plane where $\lvert x\rvert\ge\rho/C_l$ for one $\rho\lt1/16$ (`HasWallControlOn`, `IsUniqueWallRescaledSolution`): every such solution has the same scale and rates, and the same vorticity and temperature on the closed half-plane. The printed theorem names no class; these clauses are what the uniqueness of the half-plane system needs once the rescaling is undone, and the solution of the proof has them. The rescaled solution of Theorem 2 is unique in the same sense.
- "The solution" of Theorem 2 and "the corresponding solution to the physical equations (6.2)-(6.4)" of Theorem 5 are the only classical solutions in the cylinder from their data among those whose swirl and angular vorticity vanish, on every compact time interval, on the period cell $\lvert z\rvert\le1$ outside one half-disc of radius $\rho\lt1/16$ about the wall point $(r,z)=(1,0)$, and whose angular vorticity is odd in $z$ (`HasCylinderSupportsOn`, `IsAxiallyOddOn`, `IsUniqueCylinderSolution`, proved in `Blowup/Descent.lean`): every such solution has the same swirl, angular vorticity and stream function on $0\le r\le1$. The proof descends both solutions to the system (6.7) in the wall coordinates and uses its uniqueness at every common time; the angular momentum, whose square is the temperature there, is fixed by its transport. Uniqueness among all classical solutions in the cylinder is not stated; it is not proved here.

A few more readings concern the setting. `IsClassicalAxisymmetricSolutionOn` states the equations in the meridian coordinates off the axis, not the Cartesian equations. The rate $c_l=\bar c_l$ of (6.69c) is derived and not assumed: the finite initial energy forces the jets of the data at the origin to match those of the profile (`spatialRate_eq_of_modifiedEnergy_lt_top`). In Lemma 6.11 the equation $-\Delta\Psi=\Omega$ alone does not fix the stream function; the version of 9 December 2026 gives $\Psi$ there by the Green formula (6.20) (Lemma 6.12 says only $-\Delta\Psi=\Omega$). Lean takes the Green potential with the four images of the odd extension of $\Omega$ grouped in one integrand (`GreenFunction.quadrantPotential`), which converges for every source of the class $X_1$ (the half-plane integral of (6.20) need not converge absolutely for the decay that $X_1$ allows); it vanishes on the boundary, is odd in $x$ and grows more slowly than $\lvert x\rvert^2$.

Two results that Part I uses without a full proof are theorems here. Part I uses the local well-posedness of the axisymmetric Euler equations near the wall without proving it (Section 6.5 follows [20] for the solution in the cylinder, and footnote 99 obtains the local theory of the $W_1$ equation by following Section 4.4.3); in Lean it is the theorem `wallWellPosedness`, built on the local theory of the half-plane vorticity-stream system for a general velocity law in [PDEAtlas](https://github.com/lean-dojo/PDEAtlas). Part I only sketches the weighted $C^{1/2}$ bound of Lemma 6.12; here it is proved, with a constant that depends on the cutoff and not on the source.

What the formalization does not capture is what the Boussinesq library does not capture: no profile is constructed, the velocity estimates of Part II, Lemma 2.3 are not proved, and neither are the numerical bounds. The cylinder fact $\bar c_l\gt0$ is a hypothesis too. The constants of Theorem 5, the truncation radius $\nu$ and the threshold of the initial scale, are not computed: the theorem is an existence statement in them, as in the paper. Since $\gamma=\alpha_{g,n}-1/3=10^{-8}$, the $\nu$ that this proof takes is astronomically large, Part I (6.113); that is enough for the construction, and no smaller radius is ruled out.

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

The Boussinesq profile does not have compact support, and for the near-wall class the supports of the two rescaled scalars must stay away from the axis. So the profile is truncated at a large radius $\nu$, Part I (6.64)-(6.66):

$$
\bar\omega_0=\chi_\nu\bar\omega,\qquad\bar\theta_0=\chi_\nu(m_\nu+\bar\theta),\qquad\chi_\nu(x)=\tilde\chi(\lvert x\rvert/\nu)^2,\qquad m_\nu=2\max_{\lvert x\rvert\le2\nu,\ y\ge0}\lvert\bar\theta(x)\rvert.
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
\lvert c_\omega-\bar c_{\omega,2D}\rvert\le61E_{4,m}(\tau)+C_2(\delta+\nu^{-\gamma}),
$$

and the choice of $\nu$ and $\delta$ makes the last term smaller than $29E_\ast$. The printed centre $\bar c_\omega=\bar c_l/2+\bar u_x(0)$ differs from $\bar c_{\omega,2D}$ by at most $K(C_l(0)\nu+\nu^{-1/3})$, the truncation error of the strain and the comparison of the rescaled elliptic problem with the planar one (`exists_abs_rescaledStrain_truncatedProfile_sub_le`); a larger $\nu$ and a smaller initial scale keep this below $10E_\ast$, so both rate bounds hold.

The solution is then global in rescaled time and stays near the truncated profile. The physical time is the integral of the vorticity scale, $T=\int_0^\infty C_\omega$, which is finite because $c_\omega\le\bar c_{\omega,2D}+100E_\ast\lt0$. For this solution choose $x_\ast$ inside the unaltered core, where the nonzero slope of $\bar\omega$ dominates the uniformly quadratic perturbation. Write $\kappa>0$ for the resulting lower bound. Then the absolute value $\lvert\omega^\theta/r\rvert$ of the physical scaled vorticity at the dilated point is at least $C_\omega(\tau)^{-1}\kappa$, which tends to infinity. The solution near the wall is lifted to an axisymmetric solution of the cylinder, whose angular vorticity at the physical point has absolute value $\lvert\omega^\theta\rvert=r\lvert\omega^\theta/r\rvert$, with $r\ge7/8$ there, so it tends to infinity too.

## How the proof is organized

The main entry point is [`Outline.lean`](Outline.lean). It proves the two propositions of `Statement.lean` and names the theorem of each step.

| Step | Main result |
|---|---|
| Local well-posedness near the wall, with the continuation criterion | `wallWellPosedness` |
| The inner estimates, every term compared with its Boussinesq counterpart | `exists_bootstrapEstimates` |
| The finite-rank split $W=W_1+\hat W_2$ on every horizon of the closing argument | `exists_closingEstimates` |
| Closing the bootstrap | `exists_closing_of_certificates` |
| The stability of Theorem 5 | `exists_stabilityAt_of_certificates` |
| Smooth data near the truncated profile | `exists_smooth_admissibleData` |
| The return to physical time and the lift to the cylinder | `blowsUpInCylinder_of_isGlobalWallSolution` |
| Stability and blowup at one truncation radius | `exists_blowupRadius_of_certificates` |
| Theorem 5 | `stability_of_certificates` |
| Theorem 2 | `stableCylinderBlowup_of_certificates` |

The two headline theorems are `stability_of_certificates` and `stableCylinderBlowup_of_certificates` applied to the bundle `Certificates P D B` of the last three Boussinesq hypotheses, to `P.Spec` and the positive rate of `CylinderCertificates P` and to $\nu_2=1$. They use the Boussinesq estimates through the bundle.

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
| [`Stability/`](Stability) | Part I, Sections 6.3 and 6.4: the residual of the truncated profile, the comparison of every term with its Boussinesq counterpart, the far field (Proposition 6.15), the closing of the bootstrap and the stability of Theorem 5 |
| [`Blowup/`](Blowup) | Smooth data, the lift from the wall coordinates to the cylinder, the return to physical time, Theorems 5 and 2 |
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
