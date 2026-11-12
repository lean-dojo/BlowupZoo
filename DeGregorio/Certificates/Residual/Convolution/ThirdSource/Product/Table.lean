/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import CAS.Numerics.SlotBlocks
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.TableInputs
public meta import DeGregorio.Stability.Nonlocal.Canonical.Convolution.TableInputs
public meta import CAS.Numerics.Json
public import CAS.Numerics.Tactic

/-! # The complete third-jet source convolution product -/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product

open DeGregorio.Certificates.Residual

/-- All signed product coefficients, with padding to 32768 entries,
in blocks of 128 slots of 184 bits. -/
def dataBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 184 128 (include_str "candidates.json") "values" 32768

/-- Balanced representation of the proposed coefficients. -/
def data : CoefficientTree 15 :=
  .ofFnBlock (blockSlot 184 128 dataBlocks) 15 0

end DeGregorio.Certificates.Residual.Convolution.ThirdSource.Product
