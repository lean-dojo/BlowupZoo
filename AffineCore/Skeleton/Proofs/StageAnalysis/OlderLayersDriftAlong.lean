/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainDriftAlong.AmplitudeDrift

/-!
# The drift of the older layers along a solution under their own boxes

We prove `OlderLayersDriftAlongStatement`, the form of Lemma 4.13 (d) for the older layers that
assumes only their bootstrap boxes. Let `x` solve the stage field of stage `n + 1` with kick `λ` on
`[t_in(n + 1), c]`, start at the planted state, agree with the protocol readout at planting, and let
`c - t_in(n + 1) ≤ 2 CS / σ_{n-1}`. If the older vorticities, gradient ratios and relative tilts
stay in their bootstrap bands, the vorticities, gradient ratios, log amplitudes, `log |ζ|` and
relative tilts of the older layers obey the drift bounds of part (d). The hypotheses form a `RecCtx`
and `main_of` gives the bounds.
-/

public section

noncomputable section

open Set


namespace AffineCore.StageAnalysis

open StageAnalysis.OldStrainDriftAlongStatement in
/-- Along every solution of the stage field that starts at the planted state, satisfies (H) at
planting, lasts at most `2 CS / σ_{n-1}` and keeps the older layers in their bootstrap boxes, the
older layers drift only as part (d) of Lemma 4.13 allows: their vorticities rise at most at the rate
`kOmRate σ_j² s_{j+1}` and stay in their landing band, their gradient ratios stay within
`kAmpHold εs` of `1`, `log |ζ_j|` and the log amplitude move at most at the rates of the letters,
the relative tilts stay above `(2/3 - kVarthetaFloor εs) s_j` and below their planting values, and
the first relative tilt equals `s*`. -/
theorem OlderLayersDriftAlongStatement.proof : OlderLayersDriftAlongStatement := by
  intro W L P ε εs N1 k hW hL hDom hP hPW hε hεle hεs hsmall hk hsched n lam hlam x c S R h1
      hsig htIn htA htOne
    htB hx0 hagree hpsi hx hH htinc hlen hbox
  exact main_of ⟨⟨W, L, P, ε, εs, N1, k, hW, hL, hDom, hP, hPW, hε, hεle, hεs, hsmall, hk, hsched,
      n, lam, hlam, x,
    c, h1, hsig, htIn, htA, htOne, htB, hx0, hagree, hpsi, hx, hH⟩, htinc, hlen, hbox⟩

end AffineCore.StageAnalysis

end
