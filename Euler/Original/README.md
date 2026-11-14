# The original proofs of three steps of level 6

This folder is the Lake library `EulerOriginal`. It holds the original proofs of the three steps of the unforced
Euler blowup that the default library proves differently. Each step has a theorem under a name in `Euler.Original`.
After the theorem name it has the text of the default theorem:

| Step | Original argument | Theorem here | Default theorem | The two statements |
| --- | --- | --- | --- | --- |
| the viscous correction of Lemma 3.3 | heat maximal regularity | `Euler.Original.exists_global_gevrey_correction` ([`Correction/Drift/Global/GevreyCorrection.lean`](Correction/Drift/Global/GevreyCorrection.lean)) | `Euler.DriftGlobalGevreyCorrection.exists_global_gevrey_correction` | the same proposition |
| the scalar estimates of §4.4 and §4.5 | growth, inversion and the relative propagator, three arguments | `Euler.Original.exists_geometry` ([`Amplification.lean`](Amplification.lean)) | `Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry` | the same proposition |
| Lemma 3.2 | forms that contain the pressure Hessian | `Euler.Original.mean_grade_profile_bounds` ([`Mean.lean`](Mean.lean)), `Euler.Original.transverse_corrector_time_bound` ([`Transverse.lean`](Transverse.lean)) | `Euler.MeanPacketProvider.Budget.grade_profile_bounds`, `Euler.TransversePacketJoin.Budget.corrector_time_bound` | the original statements, over the original budgets |

For the first two steps the statement and every definition under it are the same Lean terms as in the default
library; 137 of the 449 and 65 of the 68 declarations under them are declared a second time, unchanged, in modules
of this folder.

The two theorems of Lemma 3.2 are stated over the original budgets: `Euler.MeanPacketProvider.Budget` with its
`SobolevData`, and `Euler.TransversePacketJoin.Budget`, which here also takes the history data `B` as a parameter.
These also bound the derivatives of every order of the pressure Hessian (`curvature_bound`, `hessian_bound`) and,
for the mean inverse, of the initial velocity gradient (`initial_strain_bound`), and the cost functions
`Euler.MeanFixedSobolevGevrey.operatorBlockAmplitude`, `Euler.MeanTranslatedGevrey.operatorAmplitude`,
`Euler.TransverseFixedSobolev.blockCost` and `Euler.TransverseCoefficientGevrey.formCost` take the constants of
these bounds. The default budgets bound `F` and `F_t` only. The data of both libraries contain the Jacobi equation
(`Euler.MeanPacketProvider.Data.second_equation`, `Euler.TransversePacketProvider.HistoryData.jacobi`); the default
proofs use it once more, to remove the Hessian from the forms, and they still use the pointwise upper bound on the
Hessian, for coercivity.

Each module here is a module of an original step that the default proof changed or deleted, or one between such
modules, with `Original` added to the names of the modules it imports from this folder. Everything else is imported
from the default library. The modules here keep the declaration names of the original proof, and Lean rejects an
import that declares a name a second time. So a module here cannot be imported together with the default module of
the same path when the two, or modules they import, declare a common name: 229 of the 246 modules have a default
module of the same path, 227 of these pairs declare a common public name themselves, one more clashes through its
imports, and one pair, `Mean/Variational/FormGevrey.lean` and its default module, can be imported together. The
four theorems above can be imported together. The library is not a default target:

```sh
lake build EulerOriginal
lake env lean scripts/PrintAxiomsOriginal.lean
```
