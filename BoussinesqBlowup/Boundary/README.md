# Level 6.5: The inviscid, unforced 2D Boussinesq equations in the upper half-plane with horizontal reflection symmetry

The blowups of level 6 take place in all of $\mathbb{R}^3$ or on the torus, where the fluid has no boundary. Here the boundary is a straight wall. The inviscid, unforced 2D Boussinesq equations in the upper half-plane are

$$
\omega_t+u\cdot\nabla\omega=\theta_x,\qquad\theta_t+u\cdot\nabla\theta=0,
$$

with $u=(-\psi_y,\psi_x)$, $-\Delta\psi=\omega$ and $\psi=0$ on the boundary. The vorticity is odd and the temperature even in the horizontal coordinate. From the stated profile and bounds, Theorem 1 gives smooth initial data of finite energy whose vorticity becomes unbounded in finite time. The [companion Euler library](../../EulerBlowup/Boundary/README.md) uses this profile near the solid wall of a periodic cylinder.

The approach is the one we met at level 4 for the De Gregorio model: an approximate self-similar profile computed numerically, and stability around it in dynamically rescaled variables. Under the stated bounds, the blowup is nearly self-similar and stable within its symmetry class. The proof of Chen and Hou has an analytic part, Part I, and a computer-assisted part, Part II with Appendix D of Part I, which checks finitely many families of inequalities for the computed profile and proves the velocity estimates with computed constants.

For the first time on the ladder, then, the theorems are conditional. We formalize the analytic part and take the computer-assisted part as hypotheses, so the theorems are implications, and BlowupZoo counts the result as **formalized conditionally on stated numerical bounds**, not as formalized. Lean checks every step from the hypotheses to the blowup, and the hypotheses are written out field by field, each with its equation in the papers.

The hypotheses draw on Part II's lemmas, the authors' code checks and stored data, and technical conditions. Eleven physical bounds on cells, bins or pairs remain open: a sign test alone does not enclose the physical expression on the whole set. See [the authors' code, issue 7](https://github.com/jiajiechen94/Matlab_codes_Euler_singularity/issues/7).

[`Statement.lean`](Statement.lean) gives the three implications for the computed profile. It corrects the numerical stream before forming the stopped budgets. Theorem 1 gives blowup for a nonempty family of smooth symmetric data near that profile, not just one datum; Theorems 3 and 4 give stability of the normalized rescaled solution. The proof entry points are in [`Outline.lean`](Outline.lean).

The three theorems are conditional. For every profile, set of responses and set of budgets satisfying H1–H4, Lean proves stability in rescaled variables and finite-time blowup in physical variables. The physical blowup family consists of **smooth, compactly supported symmetric data** close to the profile in the weighted norm $E_3$. The rescaled stability statement also covers data of finite Hölder regularity; the physical blowup statement does not quantify over all such data. H1 and H2 include facts about the construction, such as the exact Poisson streams and the time dependence of the responses. H3 assumes velocity estimates for every admissible vorticity. Some H4 budgets must bound more than the displayed Appendix D checks. There is no joint instance for the authors' data here. The localized velocity estimates need only finite-energy sources: the corrected frozen error meets this condition. The global estimates still cover the evolved mode error.

## What we prove

There's no statement file for this level in [`ComparatorChallenges/`](../../ComparatorChallenges/README.md). Instead, [`Statement.lean`](Statement.lean) states the three theorems as propositions and proves nothing. To see what is claimed, read that module and the definitions it names in [`Interfaces/`](Interfaces). [`Outline.lean`](Outline.lean) proves them.

Each theorem holds for every profile $P$, all finite-rank data $D$ and all budgets $B$ (numbers and tables) that satisfy the four hypotheses listed below. The main one, [`Boussinesq.BoundaryBlowup.blowupFromBounds`](Outline.lean), is Part I, Theorem 1 on the compactly supported data used in the proof ((4.47)), with the energy $E_3$ of (5.59) for the weighted $C^{1/2}$ norm that the theorem does not name. Compact support asks more than the printed theorem for the existence of data, and covers fewer data for the stability. Its family of data is the class of smooth symmetric data near the profile:

- **Smooth symmetric data.** $\omega_0$ and $\theta_0$ are smooth with compact support on the whole plane, and on the closed upper half-plane $\omega_0$ is odd and $\theta_0$ is even in $x_1$ and $\theta_0=0$ on the axis $x_1=0$.
- **Near the profile.** The difference $f=(\omega_0-\bar\omega,\partial_x\theta_0-\bar\theta_x,\partial_y\theta_0-\bar\theta_y)$ is within $\delta$ of zero in the weighted $C^{1/2}$ norm $E_3$ of (5.59), $E_3(f)\lt\delta$ (`IsNearProfileData`): the largest of the weighted sup norms of the components with the weights $\varphi_i$ and $\varphi_{g,i}$, of $\omega_0-\bar\omega$ with $\varphi_4$, and of the weighted Hölder seminorms $[f_i\psi_i]_{C^{1/2}_{g_i}}$ of (2.82), with the scales of the paper. We take this norm for the closeness "in some weighted $C^{1/2}$ norm" of the printed Theorem 1, which does not say which norm.

The theorem says that there is $\delta\gt0$ for which this family is not empty, and that from every datum of it there are a time $T\gt0$ and a classical solution on $[0,T)$ with the following properties:

- **The solution.** It is classical, its stream function is the Green potential of its vorticity on the closed half-plane and its supports stay bounded on compact time intervals (PDEAtlas `HalfPlane.IsSolutionOn`), and it is the only one of that class from these data: every such solution on an interval $[0,T')$ has the vorticity and the temperature of this solution on the closed half-plane at every time before $T$ and $T'$ (`IsUniqueSolution`).
- **Finite energy.** At every time $t\lt T$ the velocity is in $L^2(\mathbb{R}^2_+)$, the vorticity is bounded, and the vorticity and the temperature are smooth on the closed half-plane.
- **Finite-time blowup.** $\sup_{x\in\mathbb{R}^2_+}\lvert\omega(x,t)\rvert\to\infty$ as $t\to T^-$.
- **Nearly self-similar.** A dynamic rescaling of PDEAtlas (the scales $C_\omega,C_l,C_\theta$ with the differential laws of (2.6), the relation (2.7) of the rates and the compatibility $C_\theta C_l=C_\omega^2$ of the amplitudes, the clock $t(\tau)$; the initial values $1$ of the displayed integrals are not asked) of this physical solution maps the rescaled times $[0,\infty)$ onto $[0,T)$, has the dilation rate $\bar c_l$ of the profile and the rates of the normalization (2.9), and the rescaled solution stays near the profile for all $\tau\ge0$ with the bounds of Theorem 3 below.

The stability of Theorem 1 ("within the same symmetry class, the blowup is stable for initial data close to the profile") is the second statement: the blowup holds for every datum of the class, not for one.

The paper proves Theorem 1 through Theorems 3 and 4, for the data with $E_{\mathrm{in}}(f)\lt E_\ast$. That form is proved as well (`StableBlowupInEnergy`, `stableBlowupInEnergy_of_certificates`). The two closenesses are comparable on the differences $f$ of smooth data with $E_3(f)$ finite: $E_{\mathrm{in}}(f)=\max(E_3(f),E_{4,0}(f,f))$, and of the six scalar terms of $E_{4,0}$ the two point terms $\partial_{xxy}(\theta_0-\bar\theta)(0)$ and $\partial_{xy}(\omega_0-\bar\omega)(0)$ vanish when $E_3(f)$ is finite, while the four strain terms are at most a multiple of $E_3(f)$, so $E_3\le E_{\mathrm{in}}\le CE_3$ (`exists_energy₄_le_mul_energy₃`, [`Blowup/InitialEnergyNorm.lean`](Blowup/InitialEnergyNorm.lean)). With $\delta=E_\ast/C$ the theorem in $E_3$ follows (`StableBlowupInEnergy.stableBlowup`). The constant $C$ is not computed.

The other two theorems are about the dynamically rescaled equations of Part I, Section 2, with rescaled time $\tau$, and about the perturbation $W=(\omega-\bar\omega,\theta_x-\bar\theta_x,\theta_y-\bar\theta_y)$ of the profile $(\bar\omega,\bar\theta)$. The threshold of the energy is $E_\ast=5\cdot10^{-6}$.

- [`Boussinesq.BoundaryBlowup.stabilityFromBounds`](Outline.lean) is Part I, Theorem 3. Admissible data are $\omega_0\in C^{k,\alpha}$ and $\theta_0\in C^{k+1,\alpha}$ with $k\ge5$ and $0\lt\alpha\lt1$, with the symmetry and compact support. If the energy $E_{\mathrm{in}}$ of their difference from the profile is below $E_\ast$, the normalized rescaled equations have a global solution from these data, "the corresponding solution" of the theorem: every solution of the normalized rescaled equations on an interval $[0,T)$ from these data, with continuous rates $c_l$ and $c_\omega$, whose stream function is that of the half-plane, whose supports stay bounded on compact time intervals and whose slices are at every time admissible data of some $C^{k,\alpha}$ with $k\ge2$ (vorticity in $C^{k,\alpha}$, temperature in $C^{k+1,\alpha}$, the symmetry and compact support) has the same vorticity and temperature on the closed upper half-plane at every time of $[0,T)$. The solution stays admissible, has the dilation rate $c_l(\tau)=\bar c_l$ of the profile, and stays near the profile for all $\tau\ge0$:

  $$
  \lVert\omega-\bar\omega\rVert_\infty,\quad\lVert\theta_x-\bar\theta_x\rVert_\infty,\quad\lVert\theta_y-\bar\theta_y\rVert_\infty\lt200E_\ast,\qquad\lvert u_x(\tau,0)-\bar u_x(0)\rvert,\quad\lvert c_\omega(\tau)-\bar c_\omega\rvert\lt100E_\ast.
  $$

- [`Boussinesq.BoundaryBlowup.finiteRankStabilityFromBounds`](Outline.lean) is Part I, Theorem 4. In addition the perturbation splits as $W=W_1+\hat W_2$ with the finite-rank data, the split is unique on $[0,\infty)$, and $E_4(W_1(\tau),W(\tau))\lt E_\ast$ for all $\tau\ge0$.

Theorems 3 and 4 end with the sentence that smooth initial data exist whose solution of the physical equations blows up in finite time. Both headlines end with it in the form of Theorem 1, `StableBlowup P`: for some $\delta>0$ the smooth compactly supported symmetric data within $\delta$ of the profile in $E_3$ form a nonempty family, and from every one of them the solution is unique in its class and blows up in finite time, nearly self-similarly, with its rescaled fields near the profile. This says more than the print. Its existence-only form `FiniteTimeBlowup` follows (`StableBlowup.finiteTimeBlowup`): smooth compactly supported symmetric data, a time $T$ and a classical solution from them with finite energy, bounded vorticity and smooth fields before $T$, whose vorticity norm tends to infinity at $T$. The blowup is stated for smooth data, as printed. For the Hölder data of the stability statements it is not stated: `BlowsUpNearProfile` asks for smooth fields at every time before $T$, and a form with Hölder fields is not proved.

The four hypotheses are:

| Hypothesis | What it is |
| --- | --- |
| [`P.Spec`](Interfaces/ProfileSpec.lean) | Qualitative properties of the approximate profile $(\bar\omega,\bar\theta,\bar\psi,\bar\varphi_1+\bar\varphi_2+\bar\varphi_3,\bar\alpha_1)$, whose numerical stream $\bar\varphi^N$ is defined from the computed one by the correction of Part I (7.12): the symmetry, $C^{4,1}$ regularity up to the boundary of $\bar\omega$, $\bar\theta$ and $\bar\varphi^N$, the Dirichlet problem for $\bar\psi$, and the bounds of the derivatives up to order three (decay, with growth allowed for $\bar\theta$ and $\bar\varphi^N$). The vanishing (7.13) of the Poisson error at the origin is proved, and so is the $C^4$ regularity of $\bar\psi$ up to the boundary ([`Stream/ProfileStream.lean`](Stream/ProfileStream.lean)). |
| [`D.Spec P B`](Interfaces/Bundle.lean) | Qualitative properties of the velocity approximation and of the approximate space-time solutions of the modes. The mode fields of the velocity approximation are asked, by an equation, to be those that Part I, Section 4.3 builds from stored points and radii, and the kernels of the functionals those of (4.26), (4.32), (4.35), (4.44) and (4.45) of the same points, the radii and stored widths, so the smoothness of the fields and the vanishing of their ranges at the origin are proved from the order of the radii. The solutions are built from stored computed states and amplitudes by the corrections of Part II (3.13) and (3.34), so their symmetry and quadratic vanishing (Part I (4.22a)) are proved from the parity of the computed states with $\xi = 0$ on the axis and their regularity, and their jets at time zero and the jet equations of (4.22b) from the amplitudes, which are asked, by an equation, to be those of Duhamel's formula (3.33) of Part II, with a forcing that is continuous off countably many times. The numerical streams of the responses are built from stored computed streams by the correction (3.14) of Part II and the stream of the second correction (3.34). |
| [`VelocityEstimates P D B`](Interfaces/Bundle.lean) | Part II, Lemma 2.3 for the velocity approximation, with tables as constants. Each is a bound for every vorticity of a class. The bounds of Part I that rest on it, (5.60)-(5.61) and the nonlocal terms of (D.2), are theorems. The functionals are integrals against stored kernels with computed bounds of their weighted integrals; their bounds (5.66) by the energy are theorems. |
| [`NumericalBounds P D B`](Interfaces/Bundle.lean) | The inequalities of Part I, Appendix D and of Part II. Every field is an inequality between numbers, between tables at every point or pair of points, or between an integral of fixed tables and a number. For (D.18) only the fixed order-zero mode integrals are needed. Their coefficient-weighted sum at each time and point is exactly the largest possible value over histories satisfying (5.89). |

The budgets are parameters: a smaller stability rate or other tables give the same conclusion, as long as the inequalities hold. Every field has a docstring with its equation in the papers where there is one, and the printed value where the papers print one; the docstring says so where the papers display neither. The page [What the boundary blowup assumes](https://lean-dojo.github.io/BlowupZoo/ladder/assumptions/boundary-blowup.html) lists all fields with this text.

Eight theorems are about the hypotheses themselves. [`exists_scalarInequalities`](Interfaces/ScalarConsistency.lean) shows that the ten scalar inequalities can hold together, those of Part I, Appendix D.1.3, the margin $\lambda>0$, which the papers print with no value, and $\bar c_\omega+100E_\ast<0$, which they use without displaying it, for the rates that Part I prints. [`nonlinearModes_of_printed`](Interfaces/ScalarConsistency.lean) shows that Part I (5.84), $\mu_8\mu_6E_\ast^2+\lvert\partial_{xy}\bar F_1(0)\rvert\lt400E_\ast^2$ and $\mu_7\mu_6E_\ast^2+\lvert\partial_{xy}\bar F_2(0)\rvert\lt800E_\ast^2$ (Section 5.6, p. 83, and Appendix D.1.3, p. 158), gives the two inequalities of the nonlinear modes for all coefficients $\gamma_0\ge400E_\ast$ and $\gamma_1\ge800E_\ast$, the coefficients $5\mu_6$ and $10\mu_6$ of the bootstrap bound (5.83) included. [`nonlinearModes_iff_printed`](Interfaces/ScalarConsistency.lean) shows that for $\gamma=(400E_\ast,800E_\ast)$, the constants $c_i$ of (5.89) that these bounds give and that the consistency check takes, the two inequalities are these two bounds themselves; the left-hand inequality of (5.84), for the state, is proved from the energy estimate. [`finiteRank_le_of_printed`](Interfaces/ScalarConsistency.lean) shows that, with the strain damping $\bar\lambda_{c_\omega}=\bar c_\omega^N+c_\omega(\hat F_{1,1}(0))$ that Part I (5.78) defines, with $\bar c_\omega^N$ for $\bar c_\omega$ in the modified system of Section 5.8, the field `StrainBounds.finiteRank_le` holds when the budget dominates the bound of $N_{\hat W_2,ode}$ printed on p. 157, with $\lvert a_i\rvert\le c_iE_*$ (5.89). [`Certificates.velocityRemainder`](Stability/RemainderTables.lean) shows that the bound (5.60)-(5.61) of the velocity remainder follows from Part II, Lemma 2.3, because the coefficient from the lemma bounds every normalized physical observation entering the forcing price; the nonlocal terms of (D.2) are bounded term by term from it. [`Certificates.profileVelocity_bounds`](Stability/FarFieldGlue.lean) derives the exterior one-point velocity bounds from the polar comparisons. The physical separated margin needs no independent velocity secant. [`CellChecks.boxCertificates`](Interfaces/CellChecks.lean) shows that the hypothesis on the box, `BoxCertificates`, follows from checks of a sufficient cell form of Part I, Appendix D.1: one number per cell of the mesh $0=y_0\lt\dots\lt y_{N-1}=L$ of Part II, Appendix C.1, and one per pair of cells. For (D.16) this form asks for more than the check of the paper, which also partitions the direction of $x-z$ into intervals and bounds the combined margin (5.56) on each (Part I, Section 5.4.5). [`poissonRegions_of_cells`](Interfaces/PoissonErrorCells.lean) shows that bounds of $\bar\varepsilon_1\varphi_{elli}$ on the cells of a mesh with $y_0=0$ give the fields `region` and `holderRegion` of `PoissonErrorCertificates`, with the maximum of $0$ and the numbers of the cells that meet a region as its table, for regions in $[0,\infty)^2$; Part II, Section 4.7 brings a region into the quadrant by a symmetry of the error first, a step that is not formalized.

Beyond these hypotheses, the headline theorems use the axioms `propext`, `Classical.choice` and `Quot.sound` only, and the library has no `sorry`.

## Comparison with the original result

The Lean proof follows the two papers of Chen and Hou, with Theorems 1, 3 and 4 of Part I as its starting point:

J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with smooth data I: Analysis*, [arXiv:2210.07191](https://arxiv.org/abs/2210.07191), in the version of 9 December 2026.

J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with smooth data II: Rigorous numerics*, [arXiv:2305.05660v3](https://arxiv.org/abs/2305.05660v3), with its supplementary material.

The public links identify the papers; the equation and page numbers here refer to the December manuscripts. The statements follow Theorems 1, 3 and 4 of the version of 9 December 2026 (Theorem 1 with the weighted $C^{1/2}$ norm $E_3$ of (5.59), and also in the reading through Theorems 3 and 4 with $E_{\mathrm{in}}\lt E_\ast$; Theorems 1, 3 and 4 for compactly supported data), where Theorem 1 is on p. 2, Theorem 3 on p. 6 and Theorem 4 with (5.125) on p. 95. The numbers and weights that the hypotheses use are those of the version of 9 December 2026, such as $\mu_{51}=61.6$ in (C.5), the cutoff $\chi_{\mathrm{ode}}$ of (5.71) and (C.9d), and the Hölder weight $\psi_1=\lvert x\rvert^{-2}+0.5\lvert x\rvert^{-1/2}+0.2\lvert x\rvert^{-1/6}$ of (C.1a) and (5.9) (see `Interfaces/Parameters.lean`).

A few choices were needed to state the theorems in Lean. Theorems 3 and 4 are stated for compactly supported data, as the version of 9 December 2026 prints them, and its proof uses the compact support: the propagation of compact support after (4.47) (Section 4.4.1) and Lemma 4.7. No local theory for data without compact support is proved here. (4.47) asks it of $\omega_0$ and $\nabla\theta_0$, which with $\theta_0(0,y)=0$ is the same as for $\omega_0$ and $\theta_0$; Lean asks it of $\omega_0$ and $\theta_0$ as functions on the whole plane. The printed "sufficiently close to the profile in the energy $E_{\mathrm{in}}$" of Theorem 3 is realized by the smallness of Theorem 4, $E_{\mathrm{in}}\lt E_\ast$; with $\widehat W_2=0$, $E_{\mathrm{in}}(W_0)=E_4(W_0,W_0)$ (Part I, after (5.125)). The condition $\partial_x\omega_0(0)\ne0$ of (4.47), which the version of 9 December 2026 adds to Theorems 3 and 4, is not a hypothesis, and dropping it admits no further data: it follows from $E_{\mathrm{in}}\lt E_\ast$, since the decaying weight $\varphi_1$ of the energy forces $\lvert\omega_0-\bar\omega\rvert\le M\lvert x\rvert^2$ near the origin, so that $\partial_x\omega_0(0)=\bar\omega_x(0)\ne0$. The identity $\bar u_x(0)=c_\omega(\bar\omega)$ of (5.67) is a theorem for every profile with `P.Spec` (`FrozenProfile.Spec.strain_eq`). The two radii of the far-field treatment are parameters (`Budgets.boxEdge`, `Budgets.innerEdge`), with the conditions that the far-field hypotheses ask of them: $Y\ge2^{45}$, a separation $\rho>0$ with $Y_2+\rho\le Y$, $\sqrt2\,Y_2\lt Y$ and $Y_2\gt0$; the supplementary material of Part I takes the box edge $y_{N-1}>10^{15}$ in (8.4).

Other choices concern what the papers leave implicit or print only approximately. The Dirichlet problem alone does not determine a stream function, since $x_1x_2$ is harmonic and vanishes on the boundary, so `P.Spec` also asks the stream function $\bar\psi$ of the profile to be odd in $x_1$ and to grow more slowly than $\lvert x\rvert^2$. Theorem 1 speaks of "the solution"; the blowup theorem states that its solution is the only one from its data among the classical solutions whose stream function is the Green potential of the vorticity on the closed half-plane and whose supports stay bounded on compact intervals of times (`IsUniqueSolution`), and the rescaled solution of Theorems 3 and 4 is stated to be the only one of its class. Uniqueness among all classical solutions is not stated. In the blowup theorem the finite energy of the solution also pins its velocity: two stream functions of the same vorticity differ by a harmonic function that vanishes on the boundary, and an $L^2$ gradient forces it to vanish. The weights, the couplings and the threshold are the decimals that Part I prints, as rational numbers. The footnote to (C.1a) says that the computations of the authors use double-precision values of these parameters, which can differ from the printed ones by the machine precision; every hypothesis of the library is stated with the printed decimals.

The proof does not require a point where the frozen vorticity exceeds the global stability error $200E_\ast$. Along an interior diagonal the profile has nonzero slope at the origin, while the vorticity perturbation is uniformly quadratic. At one point sufficiently close to the origin, the rescaled vorticity therefore stays bounded away from zero for all time. With the negative rate margin $\bar c_\omega+100E_\ast\lt0$, undoing the rescaling makes the physical vorticity unbounded.

The local theory is a theorem here. Part I cites local well-posedness of the Boussinesq system (the footnote to (4.47), citing Chae, Kim and Nam) and uses it in the form of Lemma 4.7. In Lean it is `wellPosedness`, built on the half-plane theory of [PDEAtlas](https://github.com/lean-dojo/PDEAtlas) (`PDE.Fluid.Boussinesq.HalfPlane`).

What the formalization does not capture:

- No profile and tables are shown here to satisfy H1–H4 together. The kernel checks the implication, not an unconditional blowup result for the authors’ data.
- The proof of the velocity estimates, Part II, Section 4, with the sharp Hölder estimates of Part I, Section 3. The Lean proof uses these estimates only in the form of Part II, Lemma 2.3, a hypothesis, from which it proves the bounds of Part I that rest on it ((5.60) and (5.61), and the nonlocal terms of (D.2)). PDEAtlas has Lemmas 3.1, 3.3, 3.4 and 3.5 of Part I as theorems (`PDE/Fluid/Incompressible/HalfPlane/SharpHolder/`), and the tools Lemmas 3.6 and 3.10 (`PDE/Analysis/Rearrangement/Transport1D.lean`), with their constants as integrals; the numbers that Part I gives for these integrals (2.55, 4.26/π, 2.53, 1.55, 2.60 and 2.61) are proved in the library [`HolderConstants`](../../HolderConstants/README.md), the last four at the exact $\tau=g_1(1,0)/g_1(0,1)$, and `Boussinesq.BoundaryBlowup.sharpHolderConstantBounds` ([`BoundarySharpHolder/Bounds.lean`](../BoundarySharpHolder/Bounds.lean), library `BoussinesqBoundarySharpHolder`, not a default target) assembles them into the statement `SharpHolderConstantBounds` of [`Interfaces/SharpHolder.lean`](Interfaces/SharpHolder.lean). The [two interior strain estimates](../BoundarySharpHolder/Strain/Formal) use the first two certified bounds for reflected rectangular integrals of the weighted vorticity. The headline proofs still take Lemma 2.3 as input: neither estimate identifies that integral with the singular part of the actual velocity remainder. Lemmas 3.1 and 3.3 to 3.5 bound difference quotients of singular integrals by local Hölder seminorms of the integrand, with no weight, Lemma 3.5 without localization at the boundary, and Lemmas 3.6 and 3.10 are estimates of transport and rearrangement on a line. `VelocityCertificates` bounds the weighted remainder of the velocity approximation at every point and for every pair of distinct points on a line parallel to an axis, and passing from one to the other is the proof of Lemma 2.3 in Part II, Section 4: the velocity gradient written as principal values over boxes, the commutator with the weight, and the regular part of the kernels by computed integrals.
- The numerical bounds. [`Interfaces/ScalarConsistency.lean`](Interfaces/ScalarConsistency.lean) proves only that the ten scalar inequalities can hold together, for the rates that Part I prints, and that two of them are the right-hand comparisons of the printed (5.84) for the coefficients $400E_\ast$ and $800E_\ast$ and follow from these for larger ones; none is proved for a profile, and no one choice of the coefficients is shown to meet the scalar rows, the coefficient budgets of the space-time family and the other numerical bounds together. [`Interfaces/CellChecks.lean`](Interfaces/CellChecks.lean) asks for the checks on every pair of cells that holds a pair of nearby points; the reduction of these pairs to finitely many cases, (a.1) to (a.3) of the supplementary material of Part I, Section 8, is not formalized.
- Convergence. The theorems give closeness of the rescaled solution to the profile, as the paper does, and not convergence to an exact self-similar profile.

## Keeping the solution near the profile

The proof works in dynamically rescaled variables. With rates $c_l$, $c_\omega$ and $c_\theta$ the rescaled equations are

$$
\omega_\tau+(c_lx+u)\cdot\nabla\omega=c_\omega\omega+\theta_x,\qquad\theta_\tau+(c_lx+u)\cdot\nabla\theta=c_\theta\theta,
$$

and the normalization fixes the rates by the solution at the origin:

$$
c_l=\frac{2\theta_{xx}(0)}{\omega_x(0)},\qquad c_\omega=\frac{c_l}{2}+u_x(0),\qquad c_\theta=c_l+2c_\omega.
$$

In these variables the proof looks for a solution that stays near a steady profile for all rescaled times; with the uniform negative margin $c_\omega\le\bar c_\omega+100E_\ast\lt0$ of the vorticity rate, a fixed interior point where the rescaled vorticity stays away from zero, and the passage back to physical variables, such a solution blows up (staying near the profile alone is not blowup). The profile is approximate: it solves the steady equations up to a small residual $\bar F$, and the perturbation solves

$$
\partial_\tau W=\bar F+\mathcal{L}W+\mathcal{N}(W),
$$

with the linearized operator $\mathcal{L}$ around the profile and the nonlinear terms $\mathcal{N}$.

The operator $\mathcal{L}$ is a transport part with damping plus terms that are nonlocal in the vorticity. Chen and Hou approximate the nonlocal terms by an operator of finite rank: finitely many linear functionals of the vorticity, each multiplied by a fixed function, its range, and two more modes for the quadratic jets of the nonlinear terms at the origin (Part I, Appendix C.2.1: the second carries the last two of the three jets). For each mode $m$ an approximate solution $\hat F_m$ of $\partial_\tau G=\mathcal{L}G$ from its range is part of the data, and the perturbation splits as

$$
W=W_1+\hat W_2,\qquad\hat W_2(\tau)=\sum_m\int_0^\tau a_m(W_1(s),W(s))\thinspace\hat F_m(\tau-s)\thinspace ds,
$$

with functionals of the perturbation as the coefficients $a_m$. Given $W$, this is a linear Volterra equation for $W_1$.

The energy $E_4$ is the largest of sixteen weighted quantities: weighted sup norms of $W_1$ with decaying and growing weights, weighted Hölder seminorms of $W_1$, and the absolute values of six scalars, three of them functionals of $W_1$ and three of the full perturbation $W$. The quantities under these norms solve transport equations or ordinary differential equations, and along a characteristic a component with coupling $\mu$ in $E_4$ solves $F'=-dF+B$, with a damping $d$ and a forcing $B$. The velocity estimates bound the nonlocal terms by the energy, and the numerical bounds say that, while $E_4\lt E_\ast$, the forcing of every component is below its damping times $E_\ast$ by a margin:

$$
\mu\lvert B\rvert\le b\le dE_\ast-\lambda E_\ast,\qquad\lambda\gt0.
$$

A continuity argument, Part I, Lemma A.2, then keeps $E_4\lt E_\ast$ for all times. The velocity estimates and the numerical bounds enter the proof at this step.

A bounded energy keeps $\nabla u$ and $\nabla\theta$ bounded. The local theory continues a solution as long as $\int_0^\tau(\lVert\nabla u\rVert_\infty+\lVert\nabla\theta\rVert_\infty)$ stays finite, so the solution is global. It also stays near the profile. On the quadrant the growing weights satisfy $\mu_{g,i}\varphi_{g,i}\ge1/67$, which gives $\lvert W_{1,i}\rvert\le100E_4$, (D.18) gives $\lvert\hat W_{2,i}\rvert\lt100E_\ast$, and the symmetry carries the bound $200E_\ast$ to the upper half-plane.

The last step returns to physical time, by what Part I calls a standard rescaling argument. The closeness gives $c_\omega(\tau)\le\bar c_\omega+100E_\ast$, and $\bar c_\omega+100E_\ast\lt0$ is one of the scalar inequalities. So the amplitude decays exponentially and the physical lifetime is finite:

$$
C_\omega(\tau)=\exp\int_0^\tau c_\omega,\qquad T=\int_0^\infty C_\omega\lt\infty.
$$

Along the interior diagonal the profile has nonzero slope, while the perturbation vanishes quadratically, uniformly in time. So for this solution one fixed interior point gives a lower bound $\kappa>0$. At its physical image,

$$
\lVert\omega_{\mathrm{phys}}(t)\rVert_\infty\ge C_\omega(\tau)^{-1}\kappa,
$$

which tends to infinity as $t\to T^-$. The physical solution is the rescaled one taken back through the clock, so the dynamic rescaling of this physical solution is again the rescaled solution near the profile: the blowup is nearly self-similar.

## How the proof is organized

The main entry point is [`Outline.lean`](Outline.lean). It proves the three propositions of `Statement.lean` and names the theorem of each step.

| Step | Main result |
|---|---|
| Local well-posedness in the half-plane, with the continuation criterion | `wellPosedness`, `exists_admissibleHistory` |
| The finite-rank split $W=W_1+\hat W_2$ | `IsAdmissibleHistory.exists_globalSplit` |
| The sixteen components of $E_4$ along characteristics | `SplitHistory.IsSplit.solvesAlongPaths` |
| The bootstrap $E_4\lt E_\ast$ | `SplitHistory.IsSplit.energy_lt` |
| Global existence and closeness to the profile | `IsAdmissibleHistory.lifeSpan_eq_top`, `IsAdmissibleHistory.staysNearProfile` |
| The stability parts of Theorems 4 and 3 | `finiteRankStability_of_certificates`, `nonlinearStability_of_certificates` |
| Smooth data and the return to physical time | `exists_smooth_data`, `exists_isBlowupData`, `blowsUpNearProfile_of_floor`, `stableBlowup_of_certificates` |

The certificate theorems `nonlinearStability_of_certificates`, `finiteRankStability_of_certificates` and `stableBlowup_of_certificates` take the bundle `Certificates P D B`, which puts the second, the third and the fourth hypothesis together. The first two prove the first conjuncts of the headlines of Theorems 3 and 4, the stability itself, with the uniqueness of the solution in its class; the headlines in `Outline.lean` add the last sentence of the theorems. The third proves Theorem 1. The stability of Theorem 3 is proved from that of Theorem 4, and Theorem 1 from the stability of Theorem 4 with a positive vorticity observation from the same split, the existence of the smooth data, the rate margin $\bar c_\omega+100E_\ast\lt0$, the passage back to physical time and the bound $E_{\mathrm{in}}\le CE_3$, so Lean checks these implications as well. The existence-only corollary of Theorem 1, `FiniteTimeBlowup` (one smooth datum whose solution blows up), follows in one line (`StableBlowup.finiteTimeBlowup`, `finiteTimeBlowup_of_certificates`).

A more detailed mathematical account is in the [proof in words, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/informal-chen-hou-boundary/viewer/index.html).

## Understanding the constants

How much room do the scalar inequalities of Part I, Appendix D.1 leave? Which number decides whether the bootstrap closes, and what changes when one number changes?

[`Interfaces/Constants.lean`](Interfaces/Constants.lean) registers these numbers in our [web of constants](../../Constants/README.md), with the rows of the inequalities as relations between them. Each row with the margin $\lambda E_\ast$ gives an upper limit for the stability rate $\lambda$, and the bootstrap needs one $\lambda\gt0$ that every row allows.

| Quantity | Value | Status |
|---|---|---|
| Threshold $E_\ast$, Part I (5.122) | $5\cdot10^{-6}$ | proved, a definition |
| Top exponent $\alpha_{g,n}$ of the growing weights, Part I (C.4) | $1/3+10^{-8}$ | proved, a definition |
| Spatial rate $\bar c_l$ of the profile, Part I (2.14) | $3.00649798$ | printed |
| Vorticity rate $\bar c_\omega$ of the profile, Part I (2.14) | $-1.02942517$ | printed |
| Strain $\bar u_x(0)$ of the profile, Part I (2.14) | $-2.532674$ | printed |
| Strain of the strain mode at time zero, Part I, Section 5.6.2 | about $-2.5$ | printed |

Lean has no profile here, so every other number has a printed value at best, and every row is a printed relation. The numbers that the paper does not print, such as the mixed derivatives and the residual jets of the profile at the origin and the strain budgets, have the values that the consistency check of [`Interfaces/ScalarConsistency.lean`](Interfaces/ScalarConsistency.lean) chooses. They are recorded as chosen values, and no best value and no margin uses them. The scales $(\mu_{51},\mu_{52},\mu_6,\mu_{62},\mu_7,\mu_8)=(61.6,15,61,35.88,9.5,4.5)$ enter the rows as numerals, because they define the energy $E_4$ itself; $\mu_5=76$ enters as a numeral too, as an auxiliary bound of the rows, not as one of the six divisors of $E_4$.

The margins and the limits of the stability rate that the web computes are not certified. A certificate for the numbers of a profile would give them proved values. The far-field rows with their budgets, the weighted inequalities (D.4)-(D.16), the space-time budgets and the Euler bounds are not registered.

## Navigating the formalization

**Appendix D, in reading order.** Each proof distinguishes the fixed numerical input from the analytic conclusion.

1. [Residual increments along rectangles (D.14a)](FiniteRank/ResidualPaths/Formal)
2. [Signed loss on an axis-parallel pair (D.16)](Stability/SignedGap/Formal)
3. [Combined uncut transport (D.17)](Stability/CoupledTransport/Formal)
4. [The order-zero criterion (D.18)](FiniteRank/OrderZero/Formal)
5. [Estimates at the last mesh radius](Stability/FiniteRadius/Formal)

| Directory | Contents |
|---|---|
| [`Interfaces/`](Interfaces) | The definitions: the profile, the weights and the energy $E_4$, the finite-rank data, the statements, the hypotheses field by field, and the numbers of the scalar inequalities in the web of constants |
| [`Stream/`](Stream) | The stream function and the velocity in the half-plane |
| [`WellPosedness/`](WellPosedness) | Local well-posedness with the continuation criterion, from the half-plane theory of PDEAtlas |
| [`FiniteRank/`](FiniteRank) | The split $W=W_1+\hat W_2$, the Volterra system for the coefficients, and the vanishing of the jets of $W_1$ at the origin (Part I, Section 4, Lemma 4.7) |
| [`Analysis/`](Analysis) | The sixteen components of $E_4$, the weights, and Lemma A.2 |
| [`Stability/`](Stability) | Each component of $E_4$ along its characteristics (Part I, Section 5), the bootstrap, global existence and the closeness to the profile (Theorems 3 and 4) |
| [`Blowup/`](Blowup) | Smooth data near the profile, the return to physical time, finite energy (Theorem 1) |
| [`Statement.lean`](Statement.lean) | The three theorems as propositions |
| [`Outline.lean`](Outline.lean) | Their proofs, with the theorem of each step |

Every module starts with a docstring in the same order: the question it answers, the idea, the main results with their scope, the relations to other modules, and what stays open.

This library is part of plain `lake build`. To build this part of the library:

`lake build BoussinesqBoundaryBlowup`

## Further reading

- [Proof in words, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/informal-chen-hou-boundary/viewer/index.html)
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-6.5.pdf)
- [What the boundary blowup assumes](https://lean-dojo.github.io/BlowupZoo/ladder/assumptions/boundary-blowup.html)
- [Level 6.5 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-6.5.html)
- [The same argument in a cylinder: 3D axisymmetric Euler](../../EulerBlowup/Boundary/README.md)
- Previous level: the Euler equations, [with a force](../../EulerBlowup/README.md), [without a force](../../Euler/README.md) and [on the torus](../../Euler/Torus/README.md)
- [Next level: the forced Navier–Stokes equations](../../NavierStokes/README.md)
