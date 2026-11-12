/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Outline

/-!
# The blowup theorem under the name the challenge solution reads

`BoussinesqBlowup.Solution` imports this module and reads the blowup theorem under the name
`BoussinesqBlowup.Num.Cert.gradientBlowup`. The theorem is
`BoussinesqBlowup.gradientBlowup_of_affineCore`, proved in `BoussinesqBlowup.Outline` from the
affine-core theorem and the rescaling of the buoyancy constant. No certificate enters its proof.
-/

public section

namespace BoussinesqBlowup.Num.Cert

/-- The blowup theorem `GradientBlowup`: `gradientBlowup_of_affineCore` under the name that
`BoussinesqBlowup.Solution` and `scripts/PrintAxioms.lean` read. -/
theorem gradientBlowup : GradientBlowup :=
  gradientBlowup_of_affineCore

end BoussinesqBlowup.Num.Cert
