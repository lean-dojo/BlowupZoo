# The original proof of level 5

The original proof of level 5 builds the blowup directly in the plane, one layer at a time, and proves the bounds that each stage needs by computation. This folder keeps it as the Lake library `BoussinesqBlowupOriginal`. It proves the theorem of [`BoussinesqBlowup/`](../README.md) by a tower of layers in the plane, each a stage of a reduced system of ordinary differential equations, with interval certificates on eight cells of the box of stage parameters.

The construction is Alpöge and Buckmaster's, and so is the Lean code, from [fluid_lean](https://github.com/tristanbuckmaster/fluid_lean). It follows the multiscale program of Córdoba and Martínez-Zoroa. Our proof of the same theorem, in [`../Outline.lean`](../Outline.lean), takes another route: it derives the theorem from the affine-core theorem by rescaling the buoyancy constant, and it uses no interval certificate.

Why keep it? It proves the same theorem by a different argument, and its tower of layers is the argument that the forced Euler proof of level 6 carries over to the meridional half-plane of an axisymmetric ring.

## What it proves

[`BoussinesqBlowup.Original.boussinesq_smooth_force_blowup`](Solution.lean) is the proposition of [`boussinesq_smooth_force_blowup`](../Solution.lean): for every buoyancy constant $\kappa>0$, a classical solution of the forced Boussinesq system in the plane with odd, compactly supported data and smooth forces, whose temperature gradient becomes unbounded at a finite time $T$ while the temperature stays bounded and the vorticity becomes unbounded, and which is unique in the Lipschitz class before $T$. The two theorems are the same proposition: every definition under the statement is in [`../Main.lean`](../Main.lean), which both import. The [README of the level](../README.md) states the clauses one by one.

`BoussinesqBlowup.Num.gradientBlowup_of_certs` proves the library statement `GradientBlowup` from the interval certificates, and `BoussinesqBlowup.Num.Cert.gradientBlowup`, in [`Num/Cert/Final01.lean`](Num/Cert/Final01.lean), applies it to the certificate data. The construction itself runs at one buoyancy constant, $\kappa=10^5$, in `gradientBlowupAt_of_windows`, and the rescaling `boussinesq_rescale` passes to every $\kappa>0$.

Two intermediate forms show what the argument rests on. `theorem01'` proves `GradientBlowup` from the landing windows, with the two literature propositions supplied by their proofs, and `theorem01''` proves it from the windows of the stage equation alone, `LandingWindowsODE`.

## How it differs from our proof

Our proof, in [`../Outline.lean`](../Outline.lean), derives the theorem from the affine-core theorem of [`AffineCore/`](../../AffineCore/README.md) in two steps: it takes the affine-core solution at the amplitude $A_0=1$ for the buoyancy constant $1$, and rescales the temperature and its force. The affine-core proof uses no interval certificate, so neither does our theorem.

The original proof builds its own tower in the plane at $\kappa=10^5$ and reads the stage equation only through window bounds, which it proves by interval certificates on eight cells that cover $\psi_0c_0\in[0,1/100]$. Both proofs end with the same rescaling of the buoyancy constant, `boussinesq_rescale`: the original from $\kappa=10^5$, ours from $\kappa=1$.

The default library keeps the part of the planar machinery that the libraries `AffineCore` and `EulerBlowup` use, with the box of stage parameters restricted to the first cell, $\psi_0c_0\leq1/800$, the only one that the stages visit: a base stage has $c_0=0$, and every later stage has $\psi_0\leq1/800$.

Each module here is a module of the original proof that the default proof changed or deleted, or one that imports such a module, with `Original` added to the names of the modules it imports from this folder. The other modules of the original proof are unchanged and are imported from the default library, among them [`../Main.lean`](../Main.lean), [`../Elementary.lean`](../Elementary.lean) and the tube invariant of [`../Num/Tube.lean`](../Num/Tube.lean).

## A tower of parked layers

The temperature is a sum of layers of rapidly increasing frequency, and each new layer, planted at the origin, grows on the nearly linear background that the earlier layers leave there. In a stage a stirring motion tilts the parent layer, the parent's shear turns the child until its stripes are horizontal, and the child is parked and becomes the background of the next stage. The parked gradients form a staircase that climbs so fast that infinitely many stages fit before a finite time.

The motion of one stage at the origin is a system of ordinary differential equations, the stage equation, and the construction reads only a few window bounds on its solutions, `LandingWindowsODE`. These are proved by kernel-checked interval certificates. Each layer is built by a recipe from its profiles and its kinematics, with explicit bounds above frequency thresholds. The tower records all layers and the schedule of the stages, the analytic rows bound its backgrounds, and the tower equation, a Volterra equation for the state of all layers, gives local solutions of a stage.

One stage is a shooting argument in the hump length $D$ of the control, Theorem H. For every $D\in[0.2,1.60]$ there is a stage run, and the landing function, the scaled vorticity of the child at the end of the run, is continuous in $D$. The windows give its signs:

$$
\mathrm{landing}(D)>0\quad\text{for }0.2\leq D<1.47,\qquad\mathrm{landing}\text{ changes sign on }[1.47,1.60].
$$

So it has a first zero, which is taken as the hump length, and the child of that run parks. Starting from the base stage, Theorem K applies Theorem H once per stage and glues the stages into an infinite tower: the $n$-th of a sequence of towers has layers $1$ to $n$ parked and agrees with the next one up to its last parking time, and the glued tower takes the eventual value of each field along the sequence. The buoyancy constant $10^5$ is in the range of Theorem K, since $\lvert\log10^5\rvert\leq30$.

The designed temperature and velocity are the sums of the layers plus the stirrer. Their residual is a smooth force, and the readouts at the parking times give the blowup. Uniqueness in the Lipschitz class is an energy estimate for the difference of two solutions. Finally `boussinesq_rescale` passes from $\kappa=10^5$ to every $\kappa>0$.

## How the proof is organized

The main entry point is [`Outline.lean`](Outline.lean). The proof of `BoussinesqBlowup.Num.gradientBlowup_of_certs` uses these step results, in this order. The names are in the namespace `BoussinesqBlowup`.

| Step | Main result |
|---|---|
| The windows from the certificates | [`Num.landingWindowsODE_of_certs`](Num/Final.lean) |
| The two forms of the windows that the construction reads | [`landingWindowsW_of_ODE`](ReducedSystem/LandingWindows/Basic.lean), [`flatWindowsUndressed_of_ODE`](ReducedSystem/LandingWindows/Basic.lean) |
| The literature propositions | [`Lit.bogovskii_annulus_R2`](Lit/BogovskiiAnnulus.lean), [`Lit.potential_theory_R2`](Lit/PotentialTheory.lean) |
| The profiles of the layers | [`Layer.profiles_exist`](Layer/ProfilesExist.lean) |
| The base stage, for all gauges above a constant | [`Tower.base_exists`](Tower/BaseRun/Exists.lean) |
| The analytic rows, for suitable gauges and a row threshold | [`TowerEstimates.pde_rows_discharge`](TowerEstimates/PDE.lean) |
| One threshold above the eleven frequency thresholds, with the cross shear row | [`exists_threshold`](Outline.lean) |
| Theorem K, the infinite tower at $\kappa=10^5$, with Theorem H for one stage | [`Tower.towerExists`](Tower/Gluing.lean), [`Tower.theoremH`](StageStep/NextStage/Statement.lean) |
| The velocity force | [`SolutionConstruction.exists_velocity_force`](SolutionConstruction/TimeRegularity/DesignedResidual.lean) |
| The designed solution | [`designed_pair_solves`](SolutionConstruction/DesignedSolution.lean) |
| The readouts: the gradient, the bounded temperature, the vorticity | [`SolutionConstruction.readout_grad`](SolutionConstruction/Readout/Gradient.lean), [`SolutionConstruction.theta_bounded`](SolutionConstruction/ForceSum.lean), [`SolutionConstruction.readout_vorticity`](SolutionConstruction/Readout.lean) |
| Uniqueness in the Lipschitz class | [`SolutionConstruction.uniqueness_lipschitz_of_smoothForce`](Uniqueness/LipschitzSolutions.lean) |
| Every buoyancy constant | [`boussinesq_rescale`](SolutionConstruction/DesignedSolution.lean) |

The readouts also use `SolutionConstruction.staircase_facts` and `SolutionConstruction.StaircaseFacts.Tstar_pos`. The steps from the profiles to uniqueness are the proof of `gradientBlowupAt_of_windows`. The reduced system in [`ReducedSystem/`](ReducedSystem) and the tower data in [`TowerData/`](TowerData) are the objects that these steps state their results about.

The literature propositions are proved in [`Lit/`](Lit). The modules of the steps import these proofs and use them, so their results do not take the propositions as hypotheses. A few statements still carry them, among them `gradientBlowupAt_of_windows`, `Tower.towerExists` and `Tower.theoremH`, through which the outline passes them, and `theorem01'` supplies the proofs. Mathlib is used throughout. [PDEAtlas](https://github.com/lean-dojo/PDEAtlas) supplies the partial derivative calculus and the planar potential theory behind `PotentialTheoryR2`. From [SymLean](https://github.com/lean-dojo/SymLean) come the `cas` tactic, which closes many routine goals, and the `cega` tactic, which proves many of the numerical inequalities between explicit constants.

## Certified computation

The windows of the stage equation are proved by interval arithmetic checked in the kernel. [`landingWindowsODE_of_certs`](Num/Final.lean) takes a sound smooth-step table, checked undressed sub-boxes, one of which contains $\psi_0c_0=0$, and checked dressed cells that cover the $\psi_0c_0$ axis, and returns `LandingWindowsODE`, a statement about real solutions of real differential equations that mentions no certificate. The eight dressed cells meet exactly and cover $\psi_0c_0\in[0,1/100]$, the whole range of the box of stage parameters,

$$
0<\psi_0\leq\frac{1}{100},\qquad c_0\in[0,1],\qquad w\in[0,3/2].
$$

The method is the one of the default library. The solutions are enclosed in tubes, chains of pieces over intervals of slow time on which every unknown lies between two walls, polynomials with integer coefficients on the scale $2^{-60}$. A solution that starts inside cannot leave if the field points strictly inward wherever it touches a wall (`tube_invariant_piece`), so only this inflow condition has to be checked. The smooth step has no closed form and is read from a certified table (`TableSound`). The checks are decidable statements about integers and rationals, and the generated modules under [`Num/Cert/`](Num/Cert) prove them with `decide +kernel`, so the kernel itself runs every computation. The certificates of the dressed cells are in the folders [`Num/Cert/SubBox0`](Num/Cert/SubBox0) to [`Num/Cert/SubBox7`](Num/Cert/SubBox7).

## Navigating the formalization

| Directory | Contents |
|---|---|
| [`Outline.lean`](Outline.lean), [`Solution.lean`](Solution.lean) | The proof told step by step and the theorem assembled from the steps; the solution of the comparator statement |
| [`ReducedSystem/`](ReducedSystem) | The stage equation, its runs and comparison bounds, the flat interface, and the window bounds with their estimates |
| [`Num/`](Num) | The interval certificates of the window bounds, with the generated data in `Num/Cert/` |
| [`Layer/`](Layer) | One layer, its profiles, recipe and kinematics, its estimates above the frequency thresholds, and the time regularity of the recipe |
| [`TowerData/`](TowerData) | The record of a tower, its state at a stage, the schedule, the thresholds, the analytic rows, the stage runs, the ledger and the escalation rule |
| [`TowerEstimates/`](TowerEstimates) | The analytic rows and Theorem R |
| [`Evolution/`](Evolution) | The tower equation as a Volterra equation, and the local step |
| [`StageStep/`](StageStep) | Theorem H, one stage of the construction |
| [`Tower/`](Tower) | The base stage and Theorem K, the infinite tower |
| [`Uniqueness/`](Uniqueness) | Uniqueness in the Lipschitz class |
| [`SolutionConstruction/`](SolutionConstruction) | The designed solution, its force, the readouts and the rescaling of the buoyancy constant |
| [`Analysis/`](Analysis), [`Kit/`](Kit) | $C^k$ norms, Taylor expansions, parity, polynomial transport and families of fields along a path; ordinary differential and Volterra equations, continuity arguments and gluing, linear propagators, parameter integrals, and a global $C^k$ bound for the Biot–Savart law |
| [`Hypotheses.lean`](Hypotheses.lean), [`Hypotheses/`](Hypotheses), [`Lit/`](Lit) | The literature propositions `PotentialTheoryR2` and `BogovskiiAnnulusR2`, the planar Biot–Savart law and the kernel of the Leray projection; their proofs, with the Calderón–Zygmund and Schauder theory they use |
| [`CurlInversion/`](CurlInversion), [`Fan/`](Fan) | Inverting the curl with compact support; the gap equation of a fan of plane-wave layers |
| [`Basic.lean`](Basic.lean), [`Reduced.lean`](Reduced.lean), [`OverTiltProfile.lean`](OverTiltProfile.lean) | Elementary facts about the objects of the statement, the reduced stage equation, the hump profile |

The module that proves the closing result of a step also describes the whole step in its module text: the main results of the step, how they are proved and its place in the proof.

The modules here keep the declaration names of the original proof, and Lean rejects an import that declares a name a second time. So a module here cannot be imported together with the default module of the same path, where there is one, nor with a module that imports such a default module: `BoussinesqBlowup.Original.Solution` cannot be imported together with `BoussinesqBlowup.Solution`, `AffineCore.Solution` or `EulerBlowup.Solution`.

To build this part of the library:

`lake build BoussinesqBlowupOriginal`

The library is not a default target, so it is not part of plain `lake build`.

## Further reading

- [Our proof of level 5](../README.md)
- [The affine-core theorem](../../AffineCore/README.md)
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-5.pdf)
- [Level 5 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-5.html)
- [Previous level: the Hou–Luo model](../../HouLuo/README.md)
- [Next level: forced Euler](../../EulerBlowup/README.md)
