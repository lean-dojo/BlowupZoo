/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.MeanValue

import Euler.Original.Amplification.Frame.Scaled.Ray
public import Euler.Original.Amplification.Frame.PhysicalCoefficients
public import Euler.Original.Amplification.Stability.WithinRay

/-!
# The rotating frame and the scaled system

§4.3 of the paper: the rotating frame and the leading equations. The exact ray and velocity
equations, written in the moving frame `(p, q, n)` of (4.2) and in the scaled coordinates (4.16),
form a linear system whose coefficient arrays are entrywise within a multiple of the stage error
`e` of their ideal values, and the ray stays near the ideal ray `(P₀, Q₀, N₀) = (βτ², -2βτ, 1)`:
the estimate (4.18). The right-hand sides of the equations for the two velocity components
`(U, V)` then differ from those of the ideal system (4.20) by at most a multiple of
`e Θ¹² (|U| + |V|)`.

The inputs are the physical equations `ṙ = -Mᵀr` and (4.1) for the parent gradient `M`, which
read (4.15) in the frame, the same equations for the older gradient `B`, the parent shear (4.3)
and the coefficient bounds of `physical_matrix_errors`. The ray `r` and the projected velocity `w`
preserve the tangency `r·w = 0`, so the scaled coordinates are defined along the whole interval
(`rescaled_tangentPairing_zero`). The rescaled frame matrices, their skew parts and the scaled
coefficient entries are continuous in the scaled time.

The key lemma is `physical_scaled_system`. From the physical ODEs alone, with no scaled ODE
assumed, it gives the scaled ray and velocity equations on `[0, T]`, the ray estimate
`|P - P₀| + |Q - Q₀| + |N - 1| ≤ 800 e Θ⁵` with `N ≥ 1/2` of (4.18), and entrywise bounds for three
coefficient arrays: the ray matrix is within `4e` of the matrix of (4.17), the scaled parent
gradient, which enters the pressure numerator `J`, is within `3e` of its ideal entries, and the
first two rows of the scaled transport matrix `M + S_f` are within `5e` of theirs. These arrays are
not the coefficient matrix of `(U, V)`. When `10000 e Θ⁵ ≤ 1`,
`Euler.PacketMovingFrame.velocity_rhs_error_firstTwo` turns them and (4.18) into the bound
`200000 e Θ¹² (|U| + |V|)` for the difference of the velocity right-hand sides from those of
(4.20), the estimate `C e_* Θ¹²` that precedes (4.20) in the paper. For the ideal system (4.20),
`V` solves the flux equation (4.21), `(DV')' = 2(1 - βP₀)V` with `D = 1 + P₀²`. The growth of
(4.21) is §4.4 (`Euler.Amplification.Growth`). The comparison of the exact system
with (4.20) in §4.5 starts from this lemma, both at the labels of the packet
(`Euler.Amplification.Stability.Neighbor.Physical`) and for the tangent propagator of Claim 4
(`Euler.Amplification.NextFrame.Propagator`).

## Main results

* `rescaled_tangentPairing_zero`: the tangency `r·w = 0` holds at every scaled time.
* `rescaledFrame_continuousOn`: the rescaled frame matrix is continuous in the scaled time.
* `physical_scaled_system`: the scaled system, the coefficient closeness and the ray estimate
  (4.18) from the physical ODEs.

## Layout

* `Euler.Amplification.Frame.Bridge`: the velocity system as a forced form of the flux equation
  (4.21), and continuity of its right-hand sides.
* `Euler.Amplification.Frame.CoefficientControl`: the moving coefficients `B_pq/a`, `B_nq/a` and
  `ε²h/a` stay within `e` of their frozen values `1`, `β`, `1` of (4.4); the matrix errors.
* `Frame/Moving/` (`Frame`, `Ray`, `Velocity`): the frame `(p, q, n)` of (4.2), its rotation
  `S_f`, and the ray and velocity equations (4.15) in that frame.
* `Euler.Amplification.Frame.NormBounds`: Euclidean norms against the scaled components (4.16),
  for the size comparisons of Claim 3.
* `Euler.Amplification.Frame.OrientedCoordinates`: cross products in the oriented frame
  `(p, q, p × q)`.
* `Euler.Amplification.Frame.PhysicalCoefficients`: the coefficient errors from the bounds on
  `B`, `Ḃ` and `E` (`physical_matrix_errors`).
* `Euler.Amplification.Frame.RaySystem`: the triangular ray system (4.17), the ray estimate (4.18)
  and the velocity right-hand sides against (4.20).
* `Frame/Scaled/` (`Ray`, `Velocity/Algebra`, `Velocity/Basic`, `Velocity/System`): the scaled
  time `t = t₀ + (ε/a)τ` and the scaled ray and velocity equations in the coordinates (4.16).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.3 to 4.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2, 3.2, 4 and 5.1 to 5.3.
-/

public section

section

/-! Tangency is preserved by the ray and projected velocity ODEs. -/

noncomputable section


namespace Euler.PacketMovingFrame

open Set InnerProductSpace ContinuousLinearMap

/-- Along the ray and projected velocity equations, the pairing `r·w` has zero derivative. -/
private theorem tangentPairing_hasDerivWithinAt (M : ℝ^3 →L[ℝ] ℝ^3)
    {r w : ℝ → ℝ^3} {t : ℝ} {S : Set ℝ}
    (hr : HasDerivWithinAt r (-M.adjoint (r t)) S t)
    (hw : HasDerivWithinAt w (-M (w t) + (2 * ⟪r t, M (w t)⟫_ℝ / ‖r t‖ ^ 2) • r t) S t)
    (hr0 : r t ≠ 0) : HasDerivWithinAt (fun s ↦ ⟪r s, w s⟫_ℝ) 0 S t := by
  apply (hr.inner ℝ hw).congr_deriv
  simp only [inner_add_right, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_neg_left, adjoint_inner_left]
  field_simp
  ring

/-- If `r·w` vanishes at `t₀`, it vanishes at every scaled time in `[0,T]`. -/
private theorem rescaled_tangentPairing_zero (M : ℝ → ℝ^3 →L[ℝ] ℝ^3)
    {r w : ℝ → ℝ^3} {t₀ a ε T : ℝ} {S : Set ℝ}
    (hmap : MapsTo (physicalTime t₀ a ε) (Icc 0 T) S)
    (hr : ∀ t ∈ S, HasDerivWithinAt r (-(M t).adjoint (r t)) S t)
    (hw : ∀ t ∈ S, HasDerivWithinAt w (-(M t) (w t) +
      (2 * ⟪r t, (M t) (w t)⟫_ℝ / ‖r t‖ ^ 2) • r t) S t)
    (hr0 : ∀ τ ∈ Icc 0 T, r (physicalTime t₀ a ε τ) ≠ 0)
    (h0 : ⟪r t₀, w t₀⟫_ℝ = 0) :
    ∀ τ ∈ Icc 0 T, ⟪r (physicalTime t₀ a ε τ), w (physicalTime t₀ a ε τ)⟫_ℝ = 0 := by
  have hderiv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt
      (fun s ↦ ⟪r (physicalTime t₀ a ε s), w (physicalTime t₀ a ε s)⟫_ℝ) 0 (Icc 0 T) τ := by
    intro τ hτ
    have ht := hmap hτ
    simpa only [zero_mul, Function.comp_def] using
      (tangentPairing_hasDerivWithinAt (M (physicalTime t₀ a ε τ)) (hr _ ht)
        (hw _ ht) (hr0 τ hτ)).comp τ
          (physicalTime_hasDerivAt t₀ a ε τ).hasDerivWithinAt hmap
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hderiv
    (fun _ _ ↦ (by simp : ‖(0:ℝ)‖ ≤ 0))
  intro τ hτ
  have h := hh τ hτ
  simpa only [physicalTime, mul_zero, add_zero, h0, sub_zero, zero_mul,
    norm_le_zero_iff] using h

end Euler.PacketMovingFrame

end

end

section

/-! Continuity of the rescaled moving-frame matrices. -/

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketNormalizedPrimary Euler.PacketRay InnerProductSpace

/-- The rescaled frame matrix is continuous in the scaled time. -/
private theorem rescaledFrame_continuousOn (B D : ℝ → ℝ^3 →L[ℝ] ℝ^3)
    {m v : ℝ → ℝ^3} {S U : Set ℝ} {t₀ a ε : ℝ}
    (hmap : MapsTo (physicalTime t₀ a ε) U S)
    (hDc : ContinuousOn D S)
    (hm : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hv : ∀ t ∈ S, HasDerivWithinAt v (-(B t) (v t) +
      (2 * ⟪m t, (B t) (v t)⟫_ℝ / ‖m t‖ ^ 2) • m t) S t)
    (hm0 : ∀ t ∈ S, m t ≠ 0) (hv0 : ∀ t ∈ S, v t ≠ 0)
    (hmv : ∀ t ∈ S, ⟪m t, v t⟫_ℝ = 0) :
    ∀ i j, ContinuousOn (fun τ ↦ rescaledFrame D m v t₀ a ε τ i j) U := by
  have ht : ContinuousOn (physicalTime t₀ a ε) U := by unfold physicalTime; fun_prop
  have hf : ∀ i, ContinuousOn (fun t ↦ normalizedFrame m v t i) S := by
    intro i t hts
    exact (normalizedFrame_hasDerivWithinAt (B t) (hm t hts) (hv t hts)
      (hm0 t hts) (hv0 t hts) (hmv t hts) i).continuousWithinAt
  intro i j
  exact ((hf i).comp ht hmap).inner ((hDc.comp ht hmap).clm_apply ((hf j).comp ht hmap))

/-- The skew part of a continuous matrix family is continuous. -/
private theorem frameSkew_continuousOn {B : ℝ → Fin 3 → Fin 3 → ℝ} {U : Set ℝ}
    (hB : ∀ i j, ContinuousOn (fun τ ↦ B τ i j) U) :
    ∀ i j, ContinuousOn (fun τ ↦ frameSkew (B τ) i j) U := by
  intro i j
  unfold frameSkew
  split_ifs <;> fun_prop

/-- The scaled ray coefficient entries are continuous in the scaled time. -/
private theorem scaledRayEntry_continuousOn {M S : ℝ → Fin 3 → Fin 3 → ℝ} {U : Set ℝ}
    (a ε : ℝ) (hM : ∀ i j, ContinuousOn (fun τ ↦ M τ i j) U)
    (hS : ∀ i j, ContinuousOn (fun τ ↦ S τ i j) U) :
    ∀ i j, ContinuousOn (fun τ ↦ scaledRayEntry a ε (M τ) (S τ) i j) U := by
  intro i j
  unfold scaledRayEntry
  fun_prop

/-- The scaled velocity coefficient entries are continuous in the scaled time. -/
private theorem scaledVelocityEntry_continuousOn {M : ℝ → Fin 3 → Fin 3 → ℝ} {U : Set ℝ}
    (a ε : ℝ) (hM : ∀ i j, ContinuousOn (fun τ ↦ M τ i j) U) :
    ∀ i j, ContinuousOn (fun τ ↦ scaledVelocityEntry a ε (M τ) i j) U := by
  intro i j
  unfold scaledVelocityEntry
  fun_prop

end Euler.PacketMovingFrame

end

end

section

/-!
The physical ray and velocity equations, the parent rank-one decomposition and the physical
coefficient bounds give the scaled system. No scaled ODE, ray lower bound or matrix-error
estimate is assumed.
-/

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketNormalizedPrimary Euler.PacketRay InnerProductSpace ContinuousLinearMap

/-- The scaled system of §4.3 at one label. Let `m, v` be a ray and a transverse velocity (4.1)
for the older gradient `B`, and `r, w` a ray and a transverse velocity for the parent gradient
`M = B + h q pᵀ + E` of (4.3), with the frozen coefficients (4.4) at `t₀`, `β = σ²`, and the
scaled ray within `e = 16 (ε Θ (4G)² + d)` of `(0, 0, 1)` at `τ = 0`. Assume `1600 e Θ⁵ ≤ 1`.
Then `ε ≤ e`, and on `[0, T]` the scaled ray `(P, Q, N)` and velocity `(U, V)` of (4.16) solve
linear equations with continuous coefficient arrays: the ray matrix is within `4e` of the matrix
of (4.17), the scaled parent gradient of the pressure numerator within `3e` of its ideal entries,
and the first two rows of the scaled transport matrix within `5e` of theirs. These arrays are not
the coefficients of the ideal system (4.20) for `(U, V)`; `velocity_rhs_error_firstTwo` compares
the velocity right-hand sides with (4.20). The ray satisfies
(4.18) as `|P - βτ²| + |Q + 2βτ| + |N - 1| ≤ 800 e Θ⁵` with `N ≥ 1/2`, and `r · w = 0`. The
stage, neighbor and propagator estimates of §4.5 and §4.6 start from this system. -/
theorem physical_scaled_system
    {B B₁ M E : ℝ → ℝ^3 →L[ℝ] ℝ^3} {m v r w : ℝ → ℝ^3}
    {c s₀ t₀ a ε σ Θ T G d : ℝ} {S : Set ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hT0 : 0 < T) (hT : T ≤ Θ)
    (ha : 1 / 2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hs₀ : s₀ ≠ 0)
    (hsmall : 1600 * (16 * (ε * Θ * (4 * G) ^ 2 + d)) * Θ ^ 5 ≤ 1)
    (hmap : MapsTo (physicalTime t₀ a ε) (Icc 0 Θ) S)
    (hMc : ContinuousOn M S)
    (hBd : ∀ t ∈ S, HasDerivWithinAt B (B₁ t) S t)
    (hmd : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hvd : ∀ t ∈ S, HasDerivWithinAt v (-(B t) (v t) +
      (2 * ⟪m t, (B t) (v t)⟫_ℝ / ‖m t‖ ^ 2) • m t) S t)
    (hrd : ∀ t ∈ S, HasDerivWithinAt r (-(M t).adjoint (r t)) S t)
    (hwd : ∀ t ∈ S, HasDerivWithinAt w (-(M t) (w t) +
      (2 * ⟪r t, (M t) (w t)⟫_ℝ / ‖r t‖ ^ 2) • r t) S t)
    (hm0 : ∀ t ∈ S, m t ≠ 0) (hv0 : ∀ t ∈ S, v t ≠ 0)
    (hmv : ∀ t ∈ S, ⟪m t, v t⟫_ℝ = 0) (hrw0 : ⟪r t₀, w t₀⟫_ℝ = 0)
    (hB : ∀ t ∈ S, ‖B t‖ ≤ G) (hB₁ : ∀ t ∈ S, ‖B₁ t‖ ≤ G ^ 2)
    (hE : ∀ t ∈ S, ‖E t‖ ≤ d)
    (hparent : ∀ t ∈ S, M t = B t +
      primaryShear c m v t • rankOne ℝ (unit (v t)) (unit (m t)) + E t)
    (hb0 : rescaledFrame B m v t₀ a ε 0 0 1 = a)
    (hk0 : rescaledFrame B m v t₀ a ε 0 2 1 = a * σ ^ 2)
    (hh0 : rescaledShear c m v t₀ a ε 0 = a / ε ^ 2)
    (hrInitial : norm3 (scaledRay m v r s₀ t₀ a ε 0 0) (scaledRay m v r s₀ t₀ a ε 0 1)
      (scaledRay m v r s₀ t₀ a ε 0 2 - 1) ≤ 16 * (ε * Θ * (4 * G) ^ 2 + d)) :
    let e := 16*(ε*Θ*(4*G)^2+d)
    let Rp := scaledRay m v r s₀ t₀ a ε
    let Vp := scaledVelocity m v w t₀ a ε
    let Mf := rescaledFrame M m v t₀ a ε
    let Bf := rescaledFrame B m v t₀ a ε
    let Rmat : ℝ → Fin 3 → Fin 3 → ℝ := fun τ ↦ scaledRayEntry a ε (Mf τ) (frameSkew (Bf τ))
    let Amat : ℝ → Fin 3 → Fin 3 → ℝ := fun τ ↦ scaledVelocityEntry a ε (Mf τ)
    let Cmat : ℝ → Fin 3 → Fin 3 → ℝ := fun τ ↦
      scaledVelocityEntry a ε (fun i j ↦ Mf τ i j+frameSkew (Bf τ) i j)
    ε ≤ e ∧
    (∀ i j, ContinuousOn (fun τ ↦ Rmat τ i j) (Icc 0 T)) ∧
    (∀ i j, ContinuousOn (fun τ ↦ Amat τ i j) (Icc 0 T)) ∧
    (∀ i j, ContinuousOn (fun τ ↦ Cmat τ i j) (Icc 0 T)) ∧
    (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ Rp s 0)
      (Rmat τ 0 0*Rp τ 0+Rmat τ 0 1*Rp τ 1+Rmat τ 0 2*Rp τ 2) (Icc 0 T) τ) ∧
    (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ Rp s 1)
      (Rmat τ 1 0*Rp τ 0+Rmat τ 1 1*Rp τ 1+Rmat τ 1 2*Rp τ 2) (Icc 0 T) τ) ∧
    (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ Rp s 2)
      (Rmat τ 2 0*Rp τ 0+Rmat τ 2 1*Rp τ 1+Rmat τ 2 2*Rp τ 2) (Icc 0 T) τ) ∧
    (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ Vp s 0)
      (velocityFirstRhs (Amat τ) (Cmat τ) ε (Rp τ 0) (Rp τ 1) (Rp τ 2) (Vp τ 0) (Vp τ 1))
      (Icc 0 T) τ) ∧
    (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ Vp s 1)
      (velocitySecondRhs (Amat τ) (Cmat τ) ε (Rp τ 0) (Rp τ 1) (Rp τ 2) (Vp τ 0) (Vp τ 1))
      (Icc 0 T) τ) ∧
    (∀ τ ∈ Icc 0 T, ∀ i j, |Rmat τ i j-idealRayEntry (σ^2) i j| ≤ 4*e) ∧
    (∀ τ ∈ Icc 0 T, ∀ i j, |Amat τ i j-idealVelocityEntry (σ^2) i j| ≤ 3*e) ∧
    (∀ τ ∈ Icc 0 T, ∀ j,
      |Cmat τ 0 j-idealUnprojectedEntry 0 j| ≤ 5*e ∧
      |Cmat τ 1 j-idealUnprojectedEntry 1 j| ≤ 5*e) ∧
    (∀ τ ∈ Icc 0 T,
      norm3 (Rp τ 0-σ^2*τ^2) (Rp τ 1+2*σ^2*τ) (Rp τ 2-1) ≤ 800*e*Θ^5 ∧
      1/2 ≤ Rp τ 2 ∧
      ⟪r (physicalTime t₀ a ε τ), w (physicalTime t₀ a ε τ)⟫_ℝ = 0) := by
  intro e Rp Vp Mf Bf Rmat Amat Cmat
  have he : 0 ≤ e := by dsimp [e]; positivity
  change 1600*e*Θ^5 ≤ 1 at hsmall
  have heΘ : e ≤ e*Θ^5 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hΘ : 1 ≤ Θ^5) he
  have heSmall : e ≤ 1 := by nlinarith only [hsmall, heΘ, he]
  have hsmallRay : 400*(4*e)*Θ^5 ≤ 1 := by linarith only [hsmall]
  have ha0 : 0 < a := by linarith
  have hσsq : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  have herr := physical_matrix_errors ha hε hΘ hG hd heSmall hmap hBd hmd hvd hm0 hv0 hmv
    hB hB₁ hE hparent hb0 hk0 hh0
  have hsub : Icc (0:ℝ) T ⊆ Icc 0 Θ := fun _ ht ↦ ⟨ht.1, ht.2.trans hT⟩
  have hmapT : MapsTo (physicalTime t₀ a ε) (Icc 0 T) S := fun _ ht ↦ hmap (hsub ht)
  have hMf : ∀ i j, ContinuousOn (fun τ ↦ Mf τ i j) (Icc 0 T) :=
    rescaledFrame_continuousOn B M hmapT hMc hmd hvd hm0 hv0 hmv
  have hBf : ∀ i j, ContinuousOn (fun τ ↦ Bf τ i j) (Icc 0 T) :=
    rescaledFrame_continuousOn B B hmapT (fun t ht ↦ (hBd t ht).continuousWithinAt)
      hmd hvd hm0 hv0 hmv
  have hSf := frameSkew_continuousOn hBf
  have hRmc : ∀ i j, ContinuousOn (fun τ ↦ Rmat τ i j) (Icc 0 T) :=
    scaledRayEntry_continuousOn a ε hMf hSf
  have hRode : ∀ i τ, τ ∈ Icc 0 T → HasDerivWithinAt (fun s ↦ Rp s i)
      (∑ j : Fin 3, Rmat τ i j*Rp τ j) (Icc 0 T) τ := by
    intro i τ hτ
    have ht := hmapT hτ
    exact scaledRay_hasDerivWithinAt (B (physicalTime t₀ a ε τ)) (M (physicalTime t₀ a ε τ))
      (ne_of_gt ha0) (ne_of_gt hε) hs₀ hmapT (hmd _ ht) (hvd _ ht) (hrd _ ht)
      (hm0 _ ht) (hv0 _ ht) (hmv _ ht) i
  have hP : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ Rp s 0)
      (Rmat τ 0 0*Rp τ 0+Rmat τ 0 1*Rp τ 1+Rmat τ 0 2*Rp τ 2) (Icc 0 T) τ := by
    intro τ hτ
    simpa only [Fin.sum_univ_three] using hRode 0 τ hτ
  have hQ : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ Rp s 1)
      (Rmat τ 1 0*Rp τ 0+Rmat τ 1 1*Rp τ 1+Rmat τ 1 2*Rp τ 2) (Icc 0 T) τ := by
    intro τ hτ
    simpa only [Fin.sum_univ_three] using hRode 1 τ hτ
  have hN : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ Rp s 2)
      (Rmat τ 2 0*Rp τ 0+Rmat τ 2 1*Rp τ 1+Rmat τ 2 2*Rp τ 2) (Icc 0 T) τ := by
    intro τ hτ
    simpa only [Fin.sum_univ_three] using hRode 2 τ hτ
  have hRclose : ∀ τ ∈ Icc 0 T, ∀ i j, |Rmat τ i j-idealRayEntry (σ^2) i j| ≤ 4*e :=
    fun τ hτ ↦ (herr.2 τ (hsub hτ)).1
  have hnear := ray_closeness_within (sq_nonneg σ) hσsq hΘ hT0 hT
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) he) hsmallRay hRmc hP hQ hN hRclose
    (hrInitial.trans (show e ≤ 4*e by linarith))
  have hrnonzero : ∀ τ ∈ Icc 0 T, r (physicalTime t₀ a ε τ) ≠ 0 := by
    intro τ hτ hzero
    have hNne : Rp τ 2 ≠ 0 := by linarith only [(hnear τ hτ).2]
    apply hNne
    simp only [Rp, scaledRay, movingRay, hzero, inner_zero_right, zero_div]
  have hpair := rescaled_tangentPairing_zero M hmapT hrd hwd hrnonzero hrw0
  have hUV : ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ Vp s 0)
        (velocityFirstRhs (Amat τ) (Cmat τ) ε (Rp τ 0) (Rp τ 1) (Rp τ 2) (Vp τ 0) (Vp τ 1))
        (Icc 0 T) τ ∧
      HasDerivWithinAt (fun s ↦ Vp s 1)
        (velocitySecondRhs (Amat τ) (Cmat τ) ε (Rp τ 0) (Rp τ 1) (Rp τ 2) (Vp τ 0) (Vp τ 1))
        (Icc 0 T) τ := by
    intro τ hτ
    have ht := hmapT hτ
    have hNne : Rp τ 2 ≠ 0 := by linarith only [(hnear τ hτ).2]
    exact scaledVelocity_firstTwo_hasDerivWithinAt (B (physicalTime t₀ a ε τ))
      (M (physicalTime t₀ a ε τ)) (ne_of_gt ha0) (ne_of_gt hε) hs₀ hmapT
      (hmd _ ht) (hvd _ ht) (hwd _ ht) (hm0 _ ht) (hv0 _ ht) (hmv _ ht)
      (hrnonzero τ hτ) (hpair τ hτ) hNne
  refine ⟨herr.1, hRmc, scaledVelocityEntry_continuousOn a ε hMf,
    scaledVelocityEntry_continuousOn a ε (fun i j ↦ (hMf i j).add (hSf i j)),
    hP, hQ, hN, fun τ hτ ↦ (hUV τ hτ).1, fun τ hτ ↦ (hUV τ hτ).2, hRclose,
    fun τ hτ ↦ (herr.2 τ (hsub hτ)).2.1, fun τ hτ ↦ (herr.2 τ (hsub hτ)).2.2, ?_⟩
  intro τ hτ
  exact ⟨by linarith only [(hnear τ hτ).1], (hnear τ hτ).2, hpair τ hτ⟩

end Euler.PacketMovingFrame

end

end
