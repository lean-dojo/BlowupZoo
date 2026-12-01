# The original proofs of three steps of level 6

The [unforced Euler blowup on ℝ³](../README.md) of level 6 proves three of its steps by routes that differ from the paper. The paper's own arguments for these steps are in Lean too, and we keep them in this folder, the Lake library `EulerOriginal`, which holds the original proofs of the three steps of the unforced Euler blowup that the default library proves differently.

Each step has a theorem under a name in `Euler.Original`. After the theorem name it has the text of the default theorem.

## The three steps

| Step | Original argument | Theorem here | Default theorem | The two statements |
| --- | --- | --- | --- | --- |
| The viscous correction of Lemma 3.3 | heat maximal regularity | `Euler.Original.exists_global_gevrey_correction` ([`Correction/Drift/Global/GevreyCorrection.lean`](Correction/Drift/Global/GevreyCorrection.lean)) | `Euler.DriftGlobalGevreyCorrection.exists_global_gevrey_correction` | the same proposition |
| The scalar estimates of §4.4 and §4.5 | growth, inversion and the relative propagator, three arguments | `Euler.Original.exists_geometry` ([`Amplification.lean`](Amplification.lean)) | `Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry` | the same proposition |
| Lemma 3.2 | forms that contain the pressure Hessian | `Euler.Original.mean_grade_profile_bounds` ([`Mean.lean`](Mean.lean)), `Euler.Original.transverse_corrector_time_bound` ([`Transverse.lean`](Transverse.lean)) | `Euler.MeanPacketProvider.Budget.grade_profile_bounds`, `Euler.TransversePacketJoin.Budget.corrector_time_bound` | the original statements, over the original budgets |

For the first two steps the statement and every definition under it are the same Lean terms as in the default library, and some of the declarations under them are declared a second time, unchanged, in modules of this folder.

## How the original routes differ from ours

**The viscous correction.** The existence step of §3.6 of the paper uses heat maximal regularity: on a compact interval, a viscous mild solution with $H^q$ values and forcing in $L^2(I;H^{q-1})$ lies in $L^2(I;H^{q+1})$. Here the gained regularity is obtained at every finite order by completeness: the heat approximations form a Cauchy sequence in the Bochner space $L^2(I;H^{q+2})$, and their limit restricts almost everywhere to the given mild solution. The default proof does without heat maximal regularity. It solves the viscous equation one Sobolev order above the energy estimate and takes the extra derivative from that solution, whose truncation is the solution of the lemma. This works because the source of (3.51) is tame.

**The scalar estimates.** Both proofs study the flux equation (4.21),

$$
(DZ')'=2\thinspace(1-\beta P_0)\thinspace Z,\qquad D=1+P_0^2,\qquad P_0=\beta\tau^2,
$$

for $Z=V_\lambda$ with $Z(0)=1$ and $Z'(0)=\lambda\ge0$. The original route takes three arguments. A comparison with $\cosh(\tau/\sqrt2)$ gives the amplification (4.22), $Z\ge\exp(b_0/\sqrt\beta)$ at $x=\sqrt\beta\thinspace\tau=1$ with $b_0=1/4$. The inversion $\rho=1/x$, with the Riccati equation (4.23), shows that $xZ$ keeps increasing beyond $x=1$ and gives the direction estimate (4.24). The relative propagator is the third. The default proof puts (4.21) in one normal form instead: for $w=D^{1/4}Z$ and in the clock $\theta=\int_0^\tau D^{-1/2}$ it becomes $w_{\theta\theta}=\kappa\thinspace w$ with $2\le\kappa\le2+\beta/2$ on the whole half line, and every estimate is an instance of the Sturm comparison theorems, with no case distinction at $x=1$, no reciprocal coordinate and no reduction-of-order integral.

**Lemma 3.2.** The coefficients of both inverses come from the parent flow: the frame $F$, the velocity gradient $M$ and the pressure Hessian $H$, with the deformation equations of (3.6) and a pointwise upper bound on the Hessian,

$$
F_t=MF,\qquad F_{tt}=-HF,\qquad \langle Hv,v\rangle\le K\lvert v\rvert^2.
$$

The two theorems of Lemma 3.2 here are stated over the original budgets: `Euler.MeanPacketProvider.Budget` with its `SobolevData`, and `Euler.TransversePacketJoin.Budget`, which here also takes the history data `B` as a parameter. These also bound the derivatives of every order of the pressure Hessian (`curvature_bound`, `hessian_bound`) and, for the mean inverse, of the initial velocity gradient (`initial_strain_bound`). The cost functions `Euler.MeanFixedSobolevGevrey.operatorBlockAmplitude`, `Euler.MeanTranslatedGevrey.operatorAmplitude`, `Euler.TransverseFixedSobolev.blockCost` and `Euler.TransverseCoefficientGevrey.formCost` take the constants of these bounds. The default budgets bound $F$ and $F_t$ only. The data of both libraries contain the Jacobi equation $F_{tt}=-HF$ (`Euler.MeanPacketProvider.Data.second_equation`, `Euler.TransversePacketProvider.HistoryData.jacobi`). The default proofs use it once more, to remove the Hessian from the forms, and they still use the pointwise upper bound on the Hessian, for coercivity.

## How the library is organized

Each module here is a module of an original step that the default proof changed or deleted, or one between such modules, with `Original` added to the names of the modules it imports from this folder. Everything else is imported from the default library.

The modules here keep the declaration names of the original proof, and Lean rejects an import that declares a name a second time. So a module here cannot be imported together with the default module of the same path when the two, or modules they import, declare a common name. The four theorems above can be imported together.

## Navigating the formalization

| Folder or file | Contents |
|---|---|
| [`Correction/`](Correction) | The viscous correction of §3.6 by the route of the paper, with the theorem of the first step in [`Correction/Drift/Global/GevreyCorrection.lean`](Correction/Drift/Global/GevreyCorrection.lean) |
| [`Analysis/`](Analysis) | The analysis that the original steps need, among it heat maximal regularity in [`Analysis/Heat/`](Analysis/Heat) and [`Analysis/Sobolev/Heat/MaximalRegularity.lean`](Analysis/Sobolev/Heat/MaximalRegularity.lean) |
| [`Amplification.lean`](Amplification.lean), [`Amplification/`](Amplification) | Proposition 4.1 with the original scalar estimates of §4.4 and §4.5 |
| [`Mean.lean`](Mean.lean), [`Mean/`](Mean) | The mean inverse of §3.3 and Lemma 3.2(a), over the original budget |
| [`Transverse.lean`](Transverse.lean), [`Transverse/`](Transverse) | The transverse inverse of §3.4 and Lemma 3.2(b), over the original budget |

To build this part of the library:

`lake build EulerOriginal`

It is not part of plain `lake build`.

## Further reading

- [The proof of level 6 that these steps belong to](../README.md)
- [The proof graph, step by step down to the Lean declarations](https://lean-dojo.github.io/BlowupZoo/proofs/openai-euler/notes.html)
- [Level 6 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-6.html)
