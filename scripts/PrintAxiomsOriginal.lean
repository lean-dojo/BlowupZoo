import BoussinesqBlowup.Original.Solution
import Euler.Original.Correction.Drift.Global.GevreyCorrection
import Euler.Original.Amplification
import Euler.Original.Mean
import Euler.Original.Transverse
import NavierStokes.Original.Actual

/-!
The axioms of the theorems that the `Original` libraries prove by the original routes. The
exponential tilt of level 7 is in `scripts/PrintAxiomsOriginalTilt.lean`, because its modules and
the default modules that `NavierStokes.Original.Actual` imports declare the same names.
-/

#print axioms BoussinesqBlowup.Original.boussinesq_smooth_force_blowup
#print axioms Euler.Original.exists_global_gevrey_correction
#print axioms Euler.Original.exists_geometry
#print axioms Euler.Original.mean_grade_profile_bounds
#print axioms Euler.Original.transverse_corrector_time_bound
#print axioms NavierStokes.Original.state_runInvariant
