/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions

/-!
# The weak form of the equations written in the space `X`

For a weak solution `v` on `[a, b]` and a test field `φ`, the weak form of the equations becomes an
identity in `X`: with `u(s) = embedX (v s)`, `⟨u(t), embedX φ⟩ = ⟨u(a), embedX φ⟩ - ∫ₐᵗ (⟨u(s),
embedX (-Δφ)⟩ + T(u(s), u(s), -Δφ)) ds`. This is `Breakdown.Freq.weakInX`, from `PairingEmbed`,
`PairingByParts`, `AdvectionTrilinear` and `TrilinearBound`.
`NavierStokes.Unforced.FreqTr.Realization` closes it as `Breakdown.Freq.weak_holds` and passes it to
`Breakdown.Freq.mildOfWeak`.

## Motivation

A weak solution with decay satisfies the equations against test fields in physical space:
`d/dt ∫ v · φ = -∫ ∇v : ∇φ - ∫ (v·∇)v · φ`. To reach a mild solution in `X` this must first be
rewritten with the inner product of `X` and the trilinear form, and integrated in time. The
module does this step. It serves the realization of the equations on the Fourier side (step 1
of the chain; question `unforced`). Every headline chain reaches it.

## The idea

Apply the weak equation to the test field `-Δφ`. Integration by parts gives
`∫ v · (-Δφ) = ∫ ∇v : ∇φ = ⟨embedX v, embedX φ⟩`, so the time derivative of
`⟨embedX (v t), embedX φ⟩` is `-⟨embedX v, embedX (-Δφ)⟩ - T(embedX v, embedX v, -Δφ)`, where
the advection term is the trilinear form of the symbol. The right side is continuous in time,
because the curve of symbols is continuous and the trilinear form is continuous on the
diagonal. The fundamental theorem of calculus gives the integrated identity.

## Main results

* **all** `Breakdown.Freq.weakInX`: let `v` be a weak solution on `[a, b]` with `a < b`
  (`IsWeakSolution`), `φ` a test field and `t` in `[a, b]`. Then
  `⟨embedX (v t), embedX φ⟩ = ⟨embedX (v a), embedX φ⟩ - ∫ₐᵗ (⟨embedX (v s), embedX (-Δφ)⟩ +
  T(embedX (v s), embedX (v s), -Δφ)) ds`, and the integrand is integrable (`WeakInX`).
  Hypotheses: `PairingEmbed`, `PairingByParts`, `AdvectionTrilinear` and `TrilinearBound`;
  `EmbedLinear` is not used.
* **all** `Breakdown.Freq.Internal.WeakInX.continuous_trilinear_diag`: if `TrilinearBound`
  holds and `w` is in `L²` and in `L⁶`, then `u ↦ T(u, u, w)` is continuous on `X`.
* **all** `Breakdown.Freq.Internal.WeakInX.trilinear_sub_left`,
  `Breakdown.Freq.Internal.WeakInX.trilinear_sub_right`: the trilinear form is subtractive in
  its first and in its second argument.

There are 4 further lemmas on partial derivatives.

## Relations

`NavierStokes.Unforced.FreqTr.PairingEmbed`, `NavierStokes.Unforced.FreqTr.PairingByParts`,
`NavierStokes.Unforced.FreqTr.Advection` and `NavierStokes.Unforced.FreqTr.Trilinear` prove the
hypotheses. `NavierStokes.Unforced.FreqTr.Realization` closes the theorem as
`Breakdown.Freq.weak_holds` and passes it to `Breakdown.Freq.mildOfWeak`. The two lemmas on
test fields are used in eight modules each, most of them in `Cert` and `Weak`.

The module uses the shared lemmas `Breakdown.isDecayField_of_isTestField` of
`NavierStokes.Unforced.Base.Realization`, and `Breakdown.Freq.negSsp_isTestField` of
`NavierStokes.Unforced.FreqTr.Basic`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.WeakInX

end Internal.WeakInX

namespace Internal.WeakInX

theorem trilinear_sub_left (hT : TrilinearBound) (u u' v : X) (w : Space → Space)
    (h2 : MemLp w 2 volume) (h6 : MemLp w 6 volume) :
    trilinear (u - u') v w = trilinear u v w - trilinear u' v w := by
  obtain ⟨C, hC⟩ := hT
  unfold trilinear
  rw [← integral_sub (hC u v w h2 h6).1 (hC u' v w h2 h6).1]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (velocity u) (velocity u')] with x hx
  simp only [map_sub]
  rw [hx]
  simp [sub_mul, Finset.sum_sub_distrib]

theorem trilinear_sub_right (hT : TrilinearBound) (u v v' : X) (w : Space → Space)
    (h2 : MemLp w 2 volume) (h6 : MemLp w 6 volume) :
    trilinear u (v - v') w = trilinear u v w - trilinear u v' w := by
  obtain ⟨C, hC⟩ := hT
  unfold trilinear
  rw [← integral_sub (hC u v w h2 h6).1 (hC u v' w h2 h6).1]
  apply integral_congr_ae
  have hae : ∀ᵐ x ∂volume, ∀ j : Fin 3,
      (partialX j v - partialX j v' : L2R) x = (partialX j v : Space → Space) x - (partialX j v' : Space → Space) x :=
    ae_all_iff.2 fun j => by
      filter_upwards [Lp.coeFn_sub (partialX j v) (partialX j v')] with x hx
      rw [hx]; rfl
  filter_upwards [hae] with x hx
  simp only [map_sub]
  simp only [hx, inner_sub_left, mul_sub, Finset.sum_sub_distrib]

/-- If `TrilinearBound` holds and `w` is in `L²` and in `L⁶`, then `u ↦ trilinear u u w` is
continuous on `X`. `TrilinearBound` gives `C` with
`|trilinear u v w| ≤ C ‖u‖ ‖v‖ (‖w‖_{L²} ‖w‖_{L⁶})^{1/2}` for all `u`, `v` in `X` and all such `w`.
-/
theorem continuous_trilinear_diag (hT : TrilinearBound) (w : Space → Space)
    (h2 : MemLp w 2 volume) (h6 : MemLp w 6 volume) :
    Continuous (fun u : X => trilinear u u w) := by
  obtain ⟨C, hC⟩ := hT
  set K := Real.sqrt ((eLpNorm w 2 volume).toReal * (eLpNorm w 6 volume).toReal)
  rw [continuous_iff_continuousAt]
  intro u0
  have key : ∀ u, |trilinear u u w - trilinear u0 u0 w| ≤
      C * ‖u - u0‖ * ‖u‖ * K + C * ‖u0‖ * ‖u - u0‖ * K := by
    intro u
    have e : trilinear u u w - trilinear u0 u0 w =
        trilinear (u - u0) u w + trilinear u0 (u - u0) w := by
      rw [trilinear_sub_left ⟨C, hC⟩ _ _ _ w h2 h6, trilinear_sub_right ⟨C, hC⟩ _ _ _ w h2 h6]
      ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hC _ _ w h2 h6).2 (hC _ _ w h2 h6).2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (g := fun u => C * ‖u - u0‖ * ‖u‖ * K + C * ‖u0‖ * ‖u - u0‖ * K)
    (fun _ => dist_nonneg) (fun u => ?_) ?_)
  · rw [Real.dist_eq]; exact key u
  · have hc : Continuous (fun u : X => C * ‖u - u0‖ * ‖u‖ * K + C * ‖u0‖ * ‖u - u0‖ * K) := by
      fun_prop
    simpa using hc.tendsto u0

end Internal.WeakInX

open Internal.WeakInX in
/-- If `PairingEmbed`, `PairingByParts`, `AdvectionTrilinear` and `TrilinearBound` hold, the weak
form of the equations becomes an identity in `X` (`WeakInX`). For a weak solution `v` on `[a, b]`
with `a < b` (`IsWeakSolution`), a test field `φ` and `t` in `[a, b]`, `⟨embedX (v t), embedX φ⟩ =
⟨embedX (v a), embedX φ⟩ - ∫ₐᵗ (⟨embedX (v s), embedX (negSsp φ)⟩ + trilinear (embedX (v s)) (embedX
(v s)) (negSsp φ)) ds`, and the integrand is interval integrable. Here `negSsp φ` is `-Δφ`, and the
fifth hypothesis `EmbedLinear` is not used in the proof. -/
theorem weakInX (h1 : PairingEmbed) (h2 : PairingByParts) (h3 : AdvectionTrilinear)
    (h4 : TrilinearBound) (_h5 : EmbedLinear) : WeakInX := by
  intro v a b hab hw φ hφ t ht
  obtain ⟨hdec, hcont, -, -, hder, hpc⟩ := hw
  have hψ := negSsp_isTestField hφ
  have hφd := isDecayField_of_isTestField hφ
  have hψd := isDecayField_of_isTestField hψ
  have hψc : Continuous (negSsp φ) := hψ.1.continuous
  have hGc : ContinuousOn (fun s => inner ℝ (embedX (v s)) (embedX (negSsp φ)) +
      trilinear (embedX (v s)) (embedX (v s)) (negSsp φ)) (Icc a b) := by
    have hq := continuous_trilinear_diag h4 (negSsp φ) (hψc.memLp_of_hasCompactSupport hψ.2.1)
      (hψc.memLp_of_hasCompactSupport hψ.2.1)
    exact (hcont.inner continuousOn_const).add (hq.comp_continuousOn hcont)
  have hta : a ≤ t := ht.1
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hGi := (hGc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hta
  refine ⟨hGi, ?_⟩
  have hF : ∀ s ∈ Icc a b, fieldPairing (v s) (negSsp φ) = inner ℝ (embedX (v s)) (embedX φ) := by
    intro s hs
    rw [h1 _ _ (hdec s hs) hφd, h2 _ _ (hdec s hs) hφ]
  have hd' : ∀ s ∈ Ioo a t, HasDerivAt (fun τ => fieldPairing (v τ) (negSsp φ))
      (-(inner ℝ (embedX (v s)) (embedX (negSsp φ)) +
        trilinear (embedX (v s)) (embedX (v s)) (negSsp φ))) s := by
    intro s hs
    have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hsI : s ∈ Icc a b := Ioo_subset_Icc_self hs'
    refine (hder _ hψ s hs').congr_deriv ?_
    rw [h1 _ _ (hdec s hsI) hψd, h3 _ _ (hdec s hsI) hψ]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hta ((hpc _ hψ).mono hsub)
    hd' hGi.neg
  rw [intervalIntegral.integral_neg, hF t ht, hF a ⟨le_rfl, hab.le⟩] at hftc
  linarith

end Breakdown.Freq
