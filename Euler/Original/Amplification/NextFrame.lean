/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Amplification.Stability.Consequences
import Mathlib.LinearAlgebra.CrossProduct
public import Euler.Original.Amplification.NextFrame.Size
import Euler.Original.Amplification.Frame.OrientedCoordinates

/-!
# The next frame in scaled coordinates

The first step of §4.6 of the paper, the next frame and the size comparisons: the
formulas (4.30) for the next frame. Here `r, w` are the ray and transverse velocity of the parent
gradient `M` (the paper's `m, v` at the central label), and `m, v` are those of the older gradient,
which fix the frame `(p, q, n)` of the scaled coordinates (4.16). At the target time the next frame
is `p₂ = r/|r|`, `q₂ = w/|w|`, `n₂ = p₂ × q₂`, with coupling `a₂ = p₂ · M q₂` and tilt
`β₂ = (n₂ · M q₂)/a₂` (Claim 2 of Proposition 4.1). Normalizing `r` and `w` removes their
amplitudes, and with the velocity divided by its component `V`,
`a₂/a = (J/V)/(√D_a √E_v)` and `β₂ = [(P, εQ, N) × (εu, 1, εw₃)] · T/((J/V) √E_v)`,
where `u = U/V` and `w₃ = W/V` are the velocity ratios (the paper's `r` and `w₃`),
`D_a = P² + ε²Q² + N²`, `E_v = 1 + ε²(u² + w₃²)` and `T = M(w/V)/a`.

The key lemma is `physical_frame_formulas`, the identities (4.30) for `V > 0`. Its inputs are
`physical_pressure_ratio`, which writes the flux `⟪r, M w⟫` as `s₀ a V` times the scaled numerator
`J/V`, and `physical_cross_ratio`, which writes the cross flux `⟪r × w, M w⟫` as `s₀ a V²` times the
scaled cross numerator. With the estimates of §4.5, the substitution in (4.30) gives the two bounds
(4.10) of Claim 2 (`physical_frame_renewal`), which `PhysicalGeometryConclusion.next_frame` states
for a stage. The rest of §4.6, the compression (4.11), the sizes of Claim 3, and the propagator and
the normalization of Claim 4, is in the modules of `NextFrame/`.

## Main results

* `scaling_cross_flux`: the cross flux is `s₀ a V²` times the scaled cross numerator.
* `physical_pressure_ratio`, `physical_cross_ratio`: the flux and the cross flux of the physical
  ray and velocity in scaled components.
* `physical_frame_formulas`: `a₂/a` and `β₂` as ratios of scaled quantities, (4.30).

## Layout

* `Euler.Amplification.NextFrame.Compression`: the compression (4.11) of Claim 2 for the physical
  ray (`physical_target_compression`).
* `Euler.Amplification.NextFrame.PhysicalVectors`: the bounds (4.10) of Claim 2 for the physical
  ray and velocity (`physical_frame_renewal`).
* `Euler.Amplification.NextFrame.Propagator`: the propagator bound of Claim 4,
  `‖w(t)‖ ≤ (560Θ¹⁰/ε)(Z(t)/Z(s))‖w(s)‖` (`physical_tangent_propagator`).
* `Euler.Amplification.NextFrame.Quantitative`: the `Θ⁴⁰` bounds for the two quantities of (4.30)
  (`Euler.PacketFrameQuantitative.frame_renewal_bound`).
* `Euler.Amplification.NextFrame.Renewal`: the ideal values of (4.30) at the target through
  (4.24), the perturbation losses, and the scalar form of the compression (4.11).
* `Euler.Amplification.NextFrame.Size`: `|r|` and `|w|` in the scaled coordinates (4.16), and
  `a₂`, `β₂` written through `r` and `w` (`normalizedCoupling`, `normalizedTilt`).
* `NextFrame/Sizes/` (`BeforeTargetSize`, `HorizonSize`, `IdealSize`, `SizeComparison`): the size
  comparisons of Claim 3, `|r||w| ≍ s₀ √(1 + x⁴) V_λ` and `|r||w| ≤ 64 e⁶ A_tar` for `τ ≥ 1`.
* `Euler.Amplification.NextFrame.TargetCompression`: the scaled compression bound
  `h ε Q P/D_a ≤ -h ε/(10τ)` at the target
  (`Euler.PacketTargetCompression.target_compression_bound`).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.5 and 4.6; Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

section

/-! Exact scaled cross and pressure algebra used by physical frame renewal. -/

noncomputable section


namespace Euler.PacketMovingFrame

open Euler.PacketRay Euler.PacketFrameStability

/-- The scaled flux numerator is homogeneous of degree one in the velocity components. -/
private theorem velocityNumerator_homogeneous (A : Fin 3 → Fin 3 → ℝ)
    (P Q N U V W : ℝ) (hV : V ≠ 0) :
    velocityNumerator A P Q N U V W =
      V*velocityNumerator A P Q N (U/V) 1 (W/V) := by
  unfold velocityNumerator
  field_simp

/-- The cross flux in scaled components equals `s₀ a V²` times the scaled cross numerator evaluated
at the ratios `U/V`, `W/V`. -/
private theorem scaling_cross_flux {a : ℝ} (ha : a ≠ 0) (s₀ ε : ℝ)
    (M : Fin 3 → Fin 3 → ℝ) (R V : Fin 3 → ℝ) (hV : V 1 ≠ 0) :
    (∑ i : Fin 3,
      (_root_.crossProduct (fun j ↦ s₀*rayScale ε j*R j) (fun j ↦ velocityScale ε j*V j)) i *
        (∑ j : Fin 3, M i j*(velocityScale ε j*V j))) =
      s₀*a*(V 1)^2*frameCrossNumerator ε (R 0) (R 1) (R 2) (V 0/V 1) (V 2/V 1)
        (rowAction (scaledVelocityEntry a ε M) 0 (V 0/V 1) (V 2/V 1))
        (rowAction (scaledVelocityEntry a ε M) 1 (V 0/V 1) (V 2/V 1))
        (rowAction (scaledVelocityEntry a ε M) 2 (V 0/V 1) (V 2/V 1)) := by
  norm_num [Fin.sum_univ_three, _root_.cross_apply, velocityScale, rayScale,
    scaledVelocityEntry, frameCrossNumerator, rowAction, Fin.ext_iff,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  field_simp
  ring

end Euler.PacketMovingFrame

end

end

section

/-!
The next-frame scalar formulas are identities for the normalized physical ray and velocity.
Orientation, physical norms and pressure numerators are identified exactly before any
quantitative estimate is used.
-/

noncomputable section


namespace Euler.PacketMovingFrame

open Euler.PacketNormalizedPrimary Euler.PacketCrossProduct Euler.PacketRay
  Euler.PacketFrameStability InnerProductSpace ContinuousLinearMap

/-- The flux `⟪r, Mw⟫` equals `s₀ a V` times the scaled flux numerator at
`(P, Q, N, U/V, 1, W/V)`. -/
theorem physical_pressure_ratio (M : ℝ^3 →L[ℝ] ℝ^3) (m v r w : ℝ → ℝ^3)
    {s₀ t₀ a ε τ : ℝ} (ha : a ≠ 0) (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : scaledVelocity m v w t₀ a ε τ 1 ≠ 0) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    let V := scaledVelocity m v w t₀ a ε τ
    let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
    ⟪r (physicalTime t₀ a ε τ), M (w (physicalTime t₀ a ε τ))⟫_ℝ =
      s₀*a*V 1*velocityNumerator A (R 0) (R 1) (R 2) (V 0/V 1) 1 (V 2/V 1) := by
  rw [← movingFlux_eq M m v r w _ hm hv hmv, movingFlux_scaling M m v r w ha hs₀ hε,
    velocityNumerator_homogeneous _ _ _ _ _ _ _ hV]
  dsimp only
  ring

/-- The cross flux `⟪r × w, Mw⟫` equals `s₀ a V²` times the scaled cross numerator. -/
private theorem physical_cross_ratio (M : ℝ^3 →L[ℝ] ℝ^3) (m v r w : ℝ → ℝ^3)
    {s₀ t₀ a ε τ : ℝ} (ha : a ≠ 0) (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : scaledVelocity m v w t₀ a ε τ 1 ≠ 0) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    let V := scaledVelocity m v w t₀ a ε τ
    let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
    ⟪cross (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)),
        M (w (physicalTime t₀ a ε τ))⟫_ℝ =
      s₀*a*(V 1)^2*frameCrossNumerator ε (R 0) (R 1) (R 2) (V 0/V 1) (V 2/V 1)
        (rowAction A 0 (V 0/V 1) (V 2/V 1)) (rowAction A 1 (V 0/V 1) (V 2/V 1))
        (rowAction A 2 (V 0/V 1) (V 2/V 1)) := by
  let p := unit (m (physicalTime t₀ a ε τ))
  let q := unit (v (physicalTime t₀ a ε τ))
  have hp : ⟪p, p⟫_ℝ = 1 := unit_inner_self hm
  have hq : ⟪q, q⟫_ℝ = 1 := unit_inner_self hv
  have hpq : ⟪p, q⟫_ℝ = 0 := unit_inner_zero hmv
  have hact (i : Fin 3) : frameCoordinates p q (M (w (physicalTime t₀ a ε τ))) i =
      ∑ j : Fin 3, frameMatrix M p q i j*movingVelocity m v w (physicalTime t₀ a ε τ) j :=
    (frame_action M p q (w (physicalTime t₀ a ε τ)) hp hq hpq i).symm
  have hc : ⟪cross (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)),
      M (w (physicalTime t₀ a ε τ))⟫_ℝ =
      ∑ i : Fin 3, (_root_.crossProduct (movingRay m v r (physicalTime t₀ a ε τ))
        (movingVelocity m v w (physicalTime t₀ a ε τ))) i *
          (∑ j : Fin 3, frameMatrix M p q i j*movingVelocity m v w (physicalTime t₀ a ε τ) j) := by
    have h := cross_inner_coordinates p q (r (physicalTime t₀ a ε τ))
      (w (physicalTime t₀ a ε τ)) (M (w (physicalTime t₀ a ε τ))) hp hq hpq
    simp only [hact] at h
    have hR : frameCoordinates p q (r (physicalTime t₀ a ε τ)) =
        movingRay m v r (physicalTime t₀ a ε τ) := rfl
    have hW : frameCoordinates p q (w (physicalTime t₀ a ε τ)) =
        movingVelocity m v w (physicalTime t₀ a ε τ) := rfl
    rw [hR, hW] at h
    simpa only [Fin.sum_univ_three] using h
  rw [hc]
  have hR : movingRay m v r (physicalTime t₀ a ε τ) =
      fun j ↦ s₀*rayScale ε j*scaledRay m v r s₀ t₀ a ε τ j :=
    funext fun j ↦ (scaledRay_restore m v r hs₀ hε j).symm
  have hW : movingVelocity m v w (physicalTime t₀ a ε τ) =
      fun j ↦ velocityScale ε j*scaledVelocity m v w t₀ a ε τ j :=
    funext fun j ↦ (scaledVelocity_restore m v w hε j).symm
  rw [hR, hW]
  exact scaling_cross_flux ha s₀ ε (frameMatrix M p q)
    (scaledRay m v r s₀ t₀ a ε τ) (scaledVelocity m v w t₀ a ε τ) hV

/-- The next-frame formulas (4.30) of §4.6. If the scaled velocity has `V > 0`, the coupling
`a₂ = p₂ · M q₂` and the tilt `β₂ = (n₂ · M q₂)/a₂` of `p₂ = r/|r|`, `q₂ = w/|w|`, `n₂ = p₂ × q₂`
satisfy `a₂/a = J/(√D_a √E_v)` and `β₂ = C/(J √E_v)`. Here `D_a = P² + ε²Q² + N²` is the ray
denominator, `E_v = 1 + ε²(u² + w₃²)` the velocity direction norm, `J` the pressure numerator and
`C` the cross numerator, all in the scaled coordinates (4.16) at the ratios `u = U/V` and
`w₃ = W/V`. -/
theorem physical_frame_formulas (M : ℝ^3 →L[ℝ] ℝ^3) (m v r w : ℝ → ℝ^3)
    {s₀ t₀ a ε τ : ℝ} (ha : a ≠ 0) (hs₀ : 0 < s₀) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hr : r (physicalTime t₀ a ε τ) ≠ 0)
    (hV : 0 < scaledVelocity m v w t₀ a ε τ 1) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    let V := scaledVelocity m v w t₀ a ε τ
    let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
    let D := rayDenominator ε (R 0) (R 1) (R 2)
    let E := velocityDirectionNormSq ε (V 0/V 1) (V 2/V 1)
    let J := velocityNumerator A (R 0) (R 1) (R 2) (V 0/V 1) 1 (V 2/V 1)
    let C := frameCrossNumerator ε (R 0) (R 1) (R 2) (V 0/V 1) (V 2/V 1)
      (rowAction A 0 (V 0/V 1) (V 2/V 1)) (rowAction A 1 (V 0/V 1) (V 2/V 1))
      (rowAction A 2 (V 0/V 1) (V 2/V 1))
    normalizedCoupling M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ))/a =
        J/(Real.sqrt D*Real.sqrt E) ∧
      normalizedTilt M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)) =
        C/(J*Real.sqrt E) := by
  let R := scaledRay m v r s₀ t₀ a ε τ
  let V := scaledVelocity m v w t₀ a ε τ
  let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
  let D := rayDenominator ε (R 0) (R 1) (R 2)
  let E := velocityDirectionNormSq ε (V 0/V 1) (V 2/V 1)
  let J := velocityNumerator A (R 0) (R 1) (R 2) (V 0/V 1) 1 (V 2/V 1)
  let C := frameCrossNumerator ε (R 0) (R 1) (R 2) (V 0/V 1) (V 2/V 1)
    (rowAction A 0 (V 0/V 1) (V 2/V 1)) (rowAction A 1 (V 0/V 1) (V 2/V 1))
    (rowAction A 2 (V 0/V 1) (V 2/V 1))
  change normalizedCoupling M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ))/a =
      J/(Real.sqrt D*Real.sqrt E) ∧
    normalizedTilt M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)) = C/(J*Real.sqrt E)
  have hs₀ne := ne_of_gt hs₀
  have hVne : V 1 ≠ 0 := ne_of_gt hV
  have hEpos : 0 < E := velocityDenominator_pos ε (V 0/V 1) (V 2/V 1)
  have hrootE : Real.sqrt E ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hEpos)
  have hDne : D ≠ 0 := scaled_denominator_ne_zero m v r hs₀ne hε hm hv hmv hr
  have hDpos : 0 < D := by
    have hD0 : 0 ≤ D := by dsimp [D, rayDenominator]; positivity
    exact lt_of_le_of_ne hD0 (Ne.symm hDne)
  have hrootD : Real.sqrt D ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hDpos)
  have hrn : ‖r (physicalTime t₀ a ε τ)‖ = s₀*Real.sqrt D := by
    simpa only [abs_of_pos hs₀] using scaledRay_norm m v r hs₀ne hε hm hv hmv
  have hwn : ‖w (physicalTime t₀ a ε τ)‖ = V 1*Real.sqrt E := by
    simpa only [abs_of_pos hV, E, V, velocityDirectionNormSq, velocityDenominator] using
      scaledVelocity_norm_ratio m v w hε hm hv hmv hVne
  have hw : w (physicalTime t₀ a ε τ) ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hwn
    exact (mul_ne_zero hVne hrootE) hwn.symm
  have hflux : ⟪r (physicalTime t₀ a ε τ), M (w (physicalTime t₀ a ε τ))⟫_ℝ = s₀*a*V 1*J :=
    physical_pressure_ratio M m v r w ha hs₀ne hε hm hv hmv hVne
  have hcross : ⟪cross (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)),
      M (w (physicalTime t₀ a ε τ))⟫_ℝ = s₀*a*(V 1)^2*C :=
    physical_cross_ratio M m v r w ha hs₀ne hε hm hv hmv hVne
  constructor
  · rw [normalizedCoupling_eq, hflux, hrn, hwn]
    field_simp
  · by_cases hJ : J = 0
    · have hz : normalizedCoupling M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)) = 0 :=
        by
        rw [normalizedCoupling_eq, hflux, hJ, mul_zero, zero_div]
      simp only [normalizedTilt, hz, hJ, zero_mul, div_zero]
    · have hfluxne : ⟪r (physicalTime t₀ a ε τ), M (w (physicalTime t₀ a ε τ))⟫_ℝ ≠ 0 := by grind
      rw [normalizedTilt_eq M _ _ hfluxne, hflux, hcross, hwn]
      field_simp

end Euler.PacketMovingFrame

end

end
