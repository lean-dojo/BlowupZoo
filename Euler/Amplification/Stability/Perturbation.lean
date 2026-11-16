/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Robert Joseph George
-/
module

public import Euler.Amplification.Stability.ReferencePerturbation
public import Euler.Amplification.Stability.KernelFormulas

/-!
# Compatibility import for scalar perturbation theory

The active stability argument uses the balanced positive-reference estimates
in `ReferencePerturbation`. This import also preserves the original public
kernel definitions and variation-of-constants theorem for existing clients.
-/
