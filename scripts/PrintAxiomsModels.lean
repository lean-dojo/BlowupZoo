import PowerODE.Blowup
import Burgers.Blowup
import Heat.Blowup
import Wave.Blowup
import Stretching.Blowup
import GeneralizedCLM.Blowup
import HouLuo.Blowup

/-!
The axioms of the main theorems of the model problems, levels 0 to 3.5 and 4.5 of the ladder.
`scripts/PrintAxioms.lean` prints those of levels 4 to 8.
-/

#print axioms PowerODE.blowup
#print axioms Burgers.gradient_blowup
#print axioms Heat.blowup
#print axioms Heat.lifespan_le
#print axioms Wave.levine
#print axioms Wave.lifespan_le
#print axioms Wave.john
#print axioms Wave.levine_maximal
#print axioms Wave.john_maximal
#print axioms Wave.levine_unbounded
#print axioms Wave.john_unbounded
#print axioms Stretching.blowup
#print axioms GeneralizedCLM.blowup
#print axioms HouLuo.blowup
#print axioms HouLuo.lifespan_lt
#print axioms HouLuo.exists_blowup
