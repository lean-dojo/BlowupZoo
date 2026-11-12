/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lifted.Smooth.TimeField
public import Euler.Analysis.Smooth.TimeField.Algebra

/-! # Jet bounds for the lifted coefficient of an approximation plus correction

The lifted transport coefficient of `A + B`, with `A` the approximate solution and `B` the
correction, has jets bounded by `|κ|` times the jets of `A`, the jets of the normal component of
`A`, and `(|κ| + ‖m‖)` times the jets of `B`. With Gevrey bounds `C R^n (n!)²` on each piece and
`κ = k⁻¹`, `‖m‖ ≤ 1`, the amplitude is `(C0 + Cn)/k + 2 Ce`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LiftedSmoothTimeField

open Euler.LiftedGradientSpace Euler.PacketCylinderField
open scoped ContDiff BoundedContinuousFunction

variable {K E : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] LiftTangent) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] LiftTangent) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] ℝ^3)) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] ℝ^3)) := inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] LiftTangent)) :=
  inferInstance
/-- Local shortcut for the inferred `ℕ` instance. -/
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] LiftTangent)) := inferInstance

/-- The jets of the lifted coefficient of `A + B` split into the spatial and normal parts of `A` and
the full part of `B`. -/
private theorem lift_add_jet_norm_le (A B : SmoothTimeField K E ℝ^3)
    (κ : ℝ) (m : ℝ^3) (n : ℕ) :
    ‖(lift (A.add B) κ m).jet n‖ ≤
      |κ| * ‖A.jet n‖ + ‖(A.map (normalComponentMap m)).jet n‖ +
        (|κ| + ‖m‖)*‖B.jet n‖ := by
  have he : (lift (A.add B) κ m).jet n = ((lift A κ m).add (lift B κ m)).jet n := by
    apply SmoothTimeField.jet_eq_of_field_eq
    intro t x
    change Euler.LiftedTransportTrace.transportLinear κ m (A.field t x+B.field t x) = _
    exact (Euler.LiftedTransportTrace.transportLinear κ m).map_add _ _
  rw [he]
  exact (((lift A κ m).add_jet_norm_le (lift B κ m) n).trans
    (add_le_add (lift_jet_norm_le A κ m n) (lift_jet_norm_le_full B κ m n)))

/-- Gevrey jet bound for the lifted coefficient of `A + B` from Gevrey bounds on the three parts. -/
private theorem lift_add_jet_bound (A B : SmoothTimeField K E ℝ^3)
    (κ : ℝ) (m : ℝ^3) (R C0 Cn Ce : ℝ)
    (hA : ∀ n, ‖A.jet n‖ ≤ C0 * R ^ n * (n.factorial : ℝ) ^ 2)
    (hN : ∀ n, ‖(A.map (normalComponentMap m)).jet n‖ ≤ Cn * R ^ n * (n.factorial : ℝ) ^ 2)
    (hE : ∀ n, ‖B.jet n‖ ≤ Ce * R ^ n * (n.factorial : ℝ) ^ 2) (n : ℕ) :
    ‖(lift (A.add B) κ m).jet n‖ ≤
      (|κ| * C0+Cn+(|κ| + ‖m‖)*Ce)*R^n*(n.factorial : ℝ)^2 := by
  apply (lift_add_jet_norm_le A B κ m n).trans
  calc
    _ ≤ |κ| * (C0*R^n*(n.factorial : ℝ)^2) + Cn*R^n*(n.factorial : ℝ)^2 +
        (|κ| + ‖m‖)*(Ce*R^n*(n.factorial : ℝ)^2) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hA n) (abs_nonneg κ)) (hN n))
        (mul_le_mul_of_nonneg_left (hE n) (add_nonneg (abs_nonneg κ) (norm_nonneg m)))
    _ = _ := by ring

/-- With `κ = k⁻¹`, `k ≥ 1`, `‖m‖ ≤ 1` and a normal component of size `Cn / k`, the lifted
coefficient has Gevrey amplitude `(C0 + Cn)/k + 2 Ce`. -/
theorem lift_add_inverse_scale_bound (A B : SmoothTimeField K E ℝ^3)
    (k : ℝ) (hk : 1 ≤ k) (m : ℝ^3) (hm : ‖m‖ ≤ 1)
    (R C0 Cn Ce : ℝ) (hR : 0 ≤ R) (hCe : 0 ≤ Ce)
    (hA : ∀ n,
      letI : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] ℝ^3)) := inferInstance
      ‖A.jet n‖ ≤ C0 * R ^ n * (n.factorial : ℝ) ^ 2)
    (hN : ∀ n,
      letI : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] ℝ^3)) := inferInstance
      ‖(A.map (normalComponentMap m)).jet n‖ ≤ (Cn / k) * R ^ n * (n.factorial : ℝ) ^ 2)
    (hE : ∀ n,
      letI : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] ℝ^3)) := inferInstance
      ‖B.jet n‖ ≤ Ce * R ^ n * (n.factorial : ℝ) ^ 2) (n : ℕ) :
    letI : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] ℝ^3)) := inferInstance
    letI : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] ℝ^3)) := inferInstance
    letI : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] LiftTangent)) := inferInstance
    letI : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] LiftTangent)) := inferInstance
    ‖(lift (A.add B) k⁻¹ m).jet n‖ ≤
      ((C0+Cn)/k+2*Ce)*R^n*(n.factorial : ℝ)^2 := by
  have hk0 : 0 < k := by linarith
  have hki : |k⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hk0)]
    exact inv_le_one_of_one_le₀ hk
  have hc : |k⁻¹| * C0+Cn/k+(|k⁻¹| + ‖m‖)*Ce ≤ (C0+Cn)/k+2*Ce := by
    rw [abs_of_pos (inv_pos.mpr hk0)]
    have he := mul_le_mul_of_nonneg_right (add_le_add hki hm) hCe
    rw [abs_of_pos (inv_pos.mpr hk0)] at he
    calc
      _ ≤ k⁻¹*C0+Cn/k+(1+1)*Ce := add_le_add le_rfl he
      _ = _ := by ring
  exact (lift_add_jet_bound A B k⁻¹ m R C0 (Cn/k) Ce hA hN hE n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg hR n))
      (sq_nonneg (n.factorial : ℝ)))

end Euler.LiftedSmoothTimeField
