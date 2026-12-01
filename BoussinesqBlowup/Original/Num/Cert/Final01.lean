/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Outline
import BoussinesqBlowup.Original.Num.Cert.All
import BoussinesqBlowup.Original.Num.Cert.DAll

/-!
# The blowup theorem from the certificates

Feeds the table `hTab`, the undressed sub-boxes and the dressed cells to `gradientBlowup_of_certs`,
which proves `GradientBlowup`, the blowup theorem.
-/

public section

open BoussinesqBlowup.Num

namespace BoussinesqBlowup.Num.Cert

/-- The blowup theorem `GradientBlowup`, from the table, the sub-boxes and the cells. -/
theorem gradientBlowup : GradientBlowup :=
  gradientBlowup_of_certs hTab hTab_sound subBoxes subBoxes_ok subBoxes_cover
    dSubBoxes dSubBoxes_ok dSubBoxes_cover

end BoussinesqBlowup.Num.Cert
