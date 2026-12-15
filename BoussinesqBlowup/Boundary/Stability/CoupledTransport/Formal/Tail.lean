module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.Cells
public import Upstream.PDEAtlas.Analysis.Integration.QuadrantAngular
public import Upstream.PDEAtlas.Analysis.Integration.QuadrantRadial
import BoussinesqBlowup.Boundary.Stability.StrainForcing
import PDE.FDeriv.Calculus

/-!
# The normalized tail of the uncut transport envelope

## Motivation
How does the finite-radius estimate combine with the same integral on the mesh?

## The idea
Bound the product of the two transport angular factors before taking its full-quadrant maximum.
Multiply by the physical energy factor and divide by the actual component weight before integrating
the tail.

## Main results
* `ForcingBudget.strainTransportBound_le_radial` (all): a radial bound on the fixed envelope.
* `ForcingBudget.uncutTransport_lintegral_le_mesh_add_tail` (all): sum at one finite radius.

* `ForcingBudget.uncutTransport_lintegral_le_radial_caps` (all): integrated angular majorant.

## Relations
Uses `uncut_strain_split_eq_angular` and `PDE.Analysis.lintegral_quadrant_compl_ball_rpow`.

## What stays open
The mesh and normalized exterior bounds have not been verified for the supplied tables.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric PDE
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- In the exterior the angular split of the fixed table is bounded by a radial envelope.
This loses angular information, but does not interchange the two velocity suprema. -/
theorem ForcingBudget.strainTransportBound_le_radial {k : Fin 4} (bf : ForcingBudget)
    (hk : 2 ≤ (k : ℕ)) {y : ℝ^2} (hy : y ∈ quadrant)
    (hR : 0 ≤ bf.transportRatio 0 y) (hT : 0 ≤ bf.transportRatio 1 y)
    (hS : 0 ≤ bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y) :
    bf.strainTransportBound k y ≤ (bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y +
      (bf.transportRatio 0 y + bf.transportRatio 1 y)) / (2 * ‖y‖ ^ 2) := by
  let A := y 0 * ∂[0] strainKernel y
  let B := y 1 * ∂[1] strainKernel y
  let S := bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y
  let D := bf.transportRatio 0 y + bf.transportRatio 1 y
  have hD : 0 ≤ D := add_nonneg hR hT
  have hy₀ := ne_zero_of_mem_quadrant hy
  have ha := uncut_strain_split_eq_angular hy S D
  let c := y 0 / ‖y‖
  let s := y 1 / ‖y‖
  have hunit : c ^ 2 + s ^ 2 = 1 := by
    have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    dsimp [c, s]; field_simp; linarith only [hn]
  have hcs : c * s ≤ 1 / 2 := by nlinarith only [hunit, sq_nonneg (c - s)]
  have hcircle : (2 * c * s) ^ 2 + (2 * c ^ 2 - 1) ^ 2 = 1 := by
    linear_combination 4 * c ^ 2 * hunit
  have hangle : 4 * (c * s) * |2 * c ^ 2 - 1| ≤ 1 := by
    nlinarith only [sq_nonneg (2 * c * s - |2 * c ^ 2 - 1|), sq_abs (2 * c ^ 2 - 1), hcircle]
  have hnum : c * s * (S + 2 * D * |2 * c ^ 2 - 1|) ≤ (S + D) / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hcs hS, mul_le_mul_of_nonneg_right hangle hD]
  calc _ ≤ S * |strainKernel y| + D * |A - B| / 2 :=
          bf.strainTransportBound_le_uncut_split hk hy₀ hR hT hS
       _ = c * s / ‖y‖ ^ 2 * (S + 2 * D * |2 * c ^ 2 - 1|) := ha
       _ = (c * s * (S + 2 * D * |2 * c ^ 2 - 1|)) / ‖y‖ ^ 2 := by ring
       _ ≤ ((S + D) / 2) / ‖y‖ ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
       _ = _ := by dsimp only [S, D]; ring

/-- For either uncut component in (D.17), add a checked compact integral to an explicit
quadrant power tail at the same radius, including the physical factor and the component weight. -/
theorem ForcingBudget.uncutTransport_lintegral_le_mesh_add_tail {k : Fin 4} (bf : ForcingBudget)
    (hk : 2 ≤ (k : ℕ)) {R γ c : ℝ} (hR : 0 < R) (hγ : γ < 1) (hc : 0 ≤ c) {mesh : ℝ≥0∞} :
    let M := fun y ↦ 4 * energyThreshold / (Real.pi * strainWeight (strainComponent k).castSucc y)
    let inner := Metric.ball (0 : ℝ^2) R
    (∫⁻ y in inner ∩ quadrant, ENNReal.ofReal (M y * bf.strainTransportBound k y)) ≤ mesh →
    (∀ y ∈ innerᶜ ∩ quadrant, 0 ≤ bf.transportRatio 0 y ∧ 0 ≤ bf.transportRatio 1 y ∧
      0 ≤ bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y ∧
      M y * ((bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y +
        (bf.transportRatio 0 y + bf.transportRatio 1 y)) / (2 * ‖y‖ ^ 2)) ≤
          c * ‖y‖ ^ (γ - 3)) →
    ∫⁻ y in quadrant, ENNReal.ofReal (M y * bf.strainTransportBound k y) ≤
      mesh + ENNReal.ofReal (c * (Real.pi * R ^ (γ - 1) / (2 * (1 - γ)))) := by
  intro M inner hmesh htail
  let F := fun y ↦ ENNReal.ofReal (M y * bf.strainTransportBound k y)
  have hcover : quadrant ⊆ (inner ∩ quadrant) ∪ (innerᶜ ∩ quadrant) := by
    intro y hy; by_cases hi : y ∈ inner
    · exact Or.inl ⟨hi, hy⟩
    · exact Or.inr ⟨hi, hy⟩
  refine (lintegral_mono_set (f := F) hcover).trans ((lintegral_union_le ..).trans
    (add_le_add hmesh ?_))
  rw [← PDE.Analysis.lintegral_quadrant_compl_ball_rpow hc hR hγ]
  apply lintegral_mono_ae
  have hm : MeasurableSet (innerᶜ ∩ quadrant) := measurableSet_ball.compl.inter
    isOpen_quadrant.measurableSet
  filter_upwards [ae_restrict_mem hm] with y hy
  obtain ⟨hU, hV, hS, h⟩ := htail y hy
  have hM : 0 ≤ M y := div_nonneg (by positivity [energyThreshold_pos])
    (mul_nonneg Real.pi_pos.le (strainWeight_pos _ hy.2).le)
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
    (bf.strainTransportBound_le_radial hk hy.2 hU hV hS) hM).trans h)

open Real in
/-- Integrate the combined uncut transport on a measurable part of the quadrant using two
radial caps. They bound the physically weighted ratios divided by radius, not the velocities
of one particular stream. In the exterior they may be set to zero below the mesh radius. -/
theorem ForcingBudget.uncutTransport_lintegral_le_radial_caps {k : Fin 4} (bf : ForcingBudget)
    (hk : 2 ≤ (k : ℕ)) {cell : Set (ℝ^2)} (hcell : MeasurableSet cell) (hsub : cell ⊆ quadrant)
    (upperSum upperDifference : ℝ → ℝ)
    (hpos : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ upperSum r ∧ 0 ≤ upperDifference r) :
    let M := fun y ↦ 4 * energyThreshold / (π * strainWeight (strainComponent k).castSucc y)
    let S := fun y ↦ bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y
    let D := fun y ↦ bf.transportRatio 0 y + bf.transportRatio 1 y
    (∀ y ∈ cell, 0 ≤ bf.transportRatio 0 y ∧ 0 ≤ bf.transportRatio 1 y ∧ 0 ≤ S y ∧
      M y * S y / ‖y‖ ≤ upperSum ‖y‖ ∧ M y * D y / ‖y‖ ≤ upperDifference ‖y‖) →
    ∫⁻ y in cell, ENNReal.ofReal (M y * bf.strainTransportBound k y) ≤
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((upperSum r + upperDifference r) / 2) := by
  intro M S D hcaps
  rw [← lintegral_indicator hcell]
  apply PDE.Analysis.lintegral_le_radial_half_sum
    (fun y hy ↦ Set.indicator_of_notMem (fun h ↦ hy (hsub h)) _) hpos
  intro r hr θ hθ
  let y : ℝ^2 := !₂[r * cos θ, r * sin θ]
  change ENNReal.ofReal r * cell.indicator _ y ≤ _
  by_cases hy : y ∈ cell
  · rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_mul (le_of_lt hr)]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hR, hT, hS, ha, hb⟩ := hcaps y hy
    have hq := hsub hy
    have hM : 0 ≤ M y := div_nonneg (by positivity [energyThreshold_pos])
      (mul_nonneg pi_pos.le (strainWeight_pos _ hq).le)
    have hrp : 0 < r := hr
    have hn : ‖y‖ = r := PDE.Analysis.norm_polar_vec hrp.le θ
    have hc : 0 ≤ cos θ := (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩).le
    have hs : 0 ≤ sin θ := (sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])).le
    rw [hn] at ha hb
    have hspl := (bf.strainTransportBound_le_uncut_split hk
      (ne_zero_of_mem_quadrant hq) hR hT hS).trans_eq (uncut_strain_split_eq_angular hq (S y) (D y))
    have hcos : y 0 / ‖y‖ = cos θ := by rw [hn]; exact mul_div_cancel_left₀ _ hrp.ne'
    have hsin : y 1 / ‖y‖ = sin θ := by rw [hn]; exact mul_div_cancel_left₀ _ hrp.ne'
    dsimp only at hspl
    rw [hcos, hsin, hn, ← cos_two_mul] at hspl
    calc r * (M y * bf.strainTransportBound k y) ≤ _ :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hspl hM) hrp.le
         _ = cos θ * sin θ * (M y * S y / r + 2 * (M y * D y / r) * |cos (2 * θ)|) := by
            field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add ha
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num))
              (abs_nonneg _)))
            (mul_nonneg hc hs)
  · rw [Set.indicator_of_notMem hy, mul_zero]; exact zero_le

end Boussinesq.BoundaryBlowup
