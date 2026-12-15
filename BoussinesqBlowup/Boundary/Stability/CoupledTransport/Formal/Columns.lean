module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.AngleBins

/-!
# The three velocity columns of the uncut nonlinear budget

## Motivation
Which exterior angular price goes with which physical component weight in (D.17)?

## The idea
The transported component carries both velocity terms. In the thermal row it also carries the
diagonal gradient; shear has the other thermal weight. Price each column on the actual mesh
and its complement. Add measurable column majorants to the separate residual term.

## Main results
* `strainNonlinearIntegrand_eq_uncut_columns` (all): the signed pointwise identity.
* `ForcingBudget.uncutColumn_lintegral_le_angle_bins` (all): the normalized angular-bin price.
* `strainNonlinear_lintegral_le_of_uncut_columns` (all): reassembly for the actual integrand.

## Relations
Uses `normalized_strain_lintegral_le_angle_bins` and
`ForcingBudget.strainTransportBound_le_polar_raw`.

## What stays open
The compact integrals, exterior comparisons, residual and final strain allowance remain open.
-/

@[expose] public noncomputable section

open Real Set MeasureTheory PDE
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- The diagonal and shear table entries, only in the two thermal columns. -/
def ForcingBudget.uncutGradientColumn (bf : ForcingBudget) (k : Fin 4) (b : Fin 3) (y : ℝ^2) : ℝ :=
  if strainComponent k = 0 then 0 else ![0, bf.strainFreeGradient 0 y, bf.strainFreeGradient 1 y] b

/-- The coefficient at one component weight: raw transport where present, plus the
corresponding gradient times the absolute uncut kernel. -/
def ForcingBudget.uncutVelocityColumn (bf : ForcingBudget) (k : Fin 4) (b : Fin 3)
    (y : ℝ^2) : ℝ :=
  (if (strainComponent k).castSucc = b then bf.strainTransportBound k y else 0) +
    |strainKernel y| * bf.uncutGradientColumn k b y

/-- Separate the exact uncut nonlinear density by its three different component weights,
leaving the residual term in its own weight. No sign or numerical premise is used. -/
theorem strainNonlinearIntegrand_eq_uncut_columns (residual : ResidualBudget) (bf : ForcingBudget)
    (k : Fin 4) (hk : 2 ≤ (k : ℕ)) (y : ℝ^2) :
    let b := (strainComponent k).castSucc
    strainNonlinearIntegrand residual bf k y =
      4 / π * |strainKernel y| * ((residual.decay b y + bf.finiteRankNonlinear b y +
        bf.residualOperator b y) / decayWeight b y) +
      ∑ i, 4 * energyThreshold / (π * strainWeight i y) * bf.uncutVelocityColumn k i y := by
  fin_cases k <;> norm_num [strainNonlinearIntegrand, strainCutoff, strainComponent,
    ForcingBudget.uncutVelocityColumn, ForcingBudget.uncutGradientColumn, Fin.sum_univ_three,
    div_eq_mul_inv] at * <;> ring

/-- The absolute uncut kernel in polar coordinates; the factor one half belongs to
the gradient contribution. -/
theorem abs_strainKernel_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    r ^ 2 * |strainKernel !₂[r * cos θ, r * sin θ]| = |sin (2 * θ)| / 2 := by
  have he : r ^ 2 * strainKernel !₂[r * cos θ, r * sin θ] = sin (2 * θ) / 2 := by
    rw [strainKernel, PDE.Analysis.norm_polar_vec hr.le, sin_two_mul]
    change r ^ 2 * (r * cos θ * (r * sin θ) / r ^ 4) = _
    field_simp
  simpa [abs_mul, abs_div] using congrArg abs he

/-- The angular price of a single column on a whole bin. Only the transported column
pays for the two third harmonics; the gradient pays for the second harmonic. -/
def uncutColumnAnglePrice (k : Fin 4) (b : Fin 3) (l u U V G : ℝ) : ℝ :=
  let trig := fun (f : ℝ → ℝ) n ↦ max |f (n * l)| |f (n * u)| + n ^ 2 * (u - l) ^ 2 / 8
  (if (strainComponent k).castSucc = b then U * trig sin 3 + V * trig cos 3 else 0) +
    G * trig sin 2 / 2

/-- For a single bin the applicable velocity and gradient table caps price the whole
column before taking any radial weight bound. -/
theorem ForcingBudget.uncutVelocityColumn_le_bins (bf : ForcingBudget) {k : Fin 4}
    (hk : 2 ≤ (k : ℕ))
    (b : Fin 3) {r θ l u U V G : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 (π / 2))
    (hbin : θ ∈ Icc l u) (hU₀ : 0 ≤ U) (hV₀ : 0 ≤ V) (hG₀ : 0 ≤ G) :
    let y : ℝ^2 := !₂[r * cos θ, r * sin θ]
    ((strainComponent k).castSucc = b → 0 ≤ bf.transportRatio 0 y ∧ 0 ≤ bf.transportRatio 1 y ∧
      0 ≤ bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y ∧
      bf.transportRatio 0 y * cos θ ≤ U ∧ bf.transportRatio 1 y * sin θ ≤ V) →
    bf.uncutGradientColumn k b y ≤ G →
    r ^ 2 * bf.uncutVelocityColumn k b y ≤ uncutColumnAnglePrice k b l u U V G := by
  intro y htransport hgradient
  unfold uncutColumnAnglePrice
  extract_lets trig
  have hsin (n : ℝ) : |sin (n * θ)| ≤ trig sin n := by
    simpa [trig] using PDE.Analysis.abs_sin_affine_le_ends hbin n 0
  have hcos : |cos (3 * θ)| ≤ trig cos 3 := by
    simpa [trig, sin_add_pi_div_two] using PDE.Analysis.abs_sin_affine_le_ends hbin 3 (π / 2)
  rw [ForcingBudget.uncutVelocityColumn, mul_add]
  apply add_le_add
  · split_ifs with hc
    · obtain ⟨hR, hT, hS, hU, hV⟩ := htransport hc
      exact (bf.strainTransportBound_le_polar_raw hk hr hθ hR hT hS hU hV).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hsin _) hU₀) (mul_le_mul_of_nonneg_left hcos hV₀))
    · simp
  · rw [← mul_assoc, show r ^ 2 * |strainKernel y| = _ from abs_strainKernel_polar hr θ]
    calc _ ≤ (|sin (2 * θ)| / 2) * G := mul_le_mul_of_nonneg_left hgradient (by positivity)
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right (hsin 2) hG₀]

/-- The mesh integral and the raw caps on the actual exterior imply this column’s
normalized integral bound, for every eligible radial weight power. -/
theorem ForcingBudget.uncutColumn_lintegral_le_angle_bins {ι : Type*} [Fintype ι]
    (bf : ForcingBudget) {k : Fin 4} (hk : 2 ≤ (k : ℕ)) (b : Fin 3) {Y : ℝ} (hY : 0 < Y)
    (cell : Set (ℝ^2)) (hcell : MeasurableSet cell) (hin : boxRegion Y ⊆ cell)
    (l u U V G : ι → ℝ) (cover : Ioo 0 (π / 2) ⊆ ⋃ i, Icc (l i) (u i))
    (hU : ∀ i, 0 ≤ U i) (hV : ∀ i, 0 ≤ V i) (hG : ∀ i, 0 ≤ G i)
    (j : Fin 5 ⊕ Fin 2) (hax : growTermAxial j = 0) (hq : 0 < growTermCoeff b j)
    (hp : 0 < growTermExponent b j) {mesh : ℝ≥0∞} :
    let p := growTermExponent b j
    let W := 4 * energyThreshold / (π * growScale b * growTermCoeff b j)
    let F := fun y ↦ ENNReal.ofReal (4 * energyThreshold / (π * strainWeight b y) *
      bf.uncutVelocityColumn k b y)
    let H := fun i ↦ uncutColumnAnglePrice k b (l i) (u i) (U i) (V i) (G i)
    (∫⁻ y in cell, F y) ≤ mesh →
    (∀ r ∈ Ioi (0 : ℝ), ∀ i, ∀ θ ∈ Icc (l i) (u i), θ ∈ Ioo 0 (π / 2) →
      let y : ℝ^2 := !₂[r * cos θ, r * sin θ]
      y ∈ quadrant \ cell → bf.uncutGradientColumn k b y ≤ G i ∧
        ((strainComponent k).castSucc = b → 0 ≤ bf.transportRatio 0 y ∧ 0 ≤ bf.transportRatio 1 y ∧
          0 ≤ bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y ∧
          bf.transportRatio 0 y * cos θ ≤ U i ∧ bf.transportRatio 1 y * sin θ ≤ V i)) →
    (∫⁻ y in quadrant, F y) ≤ mesh +
      (∑ i, ENNReal.ofReal (W * H i) * ENNReal.ofReal (u i - l i)) *
        ENNReal.ofReal (Y ^ (-p) / p) := by
  intro p W F H hmesh htail
  apply normalized_strain_lintegral_le_angle_bins b (bf.uncutVelocityColumn k b) hY cell hcell
    hin l u H cover _ j hax hq hp hmesh
  · intro r hr i θ hi hθ y hy
    obtain ⟨hgrad, htrans⟩ := htail r hr i θ hi hθ hy
    exact bf.uncutVelocityColumn_le_bins hk b hr hθ hi (hU i) (hV i) (hG i) htrans hgrad
  · intro i
    dsimp [H, uncutColumnAnglePrice]
    split_ifs <;> positivity [hU i, hV i, hG i]

/-- Reassemble the three normalized majorants and the clipped residual into a bound
on the actual nonlinear integrand. Only the column majorants need to be measurable. -/
theorem strainNonlinear_lintegral_le_of_uncut_columns (residual : ResidualBudget)
    (bf : ForcingBudget) {k : Fin 4} (hk : 2 ≤ (k : ℕ)) (C : Fin 3 → ℝ^2 → ℝ≥0∞)
    (hC : ∀ i, AEMeasurable (C i) (volume.restrict quadrant)) :
    let b := (strainComponent k).castSucc
    let rest := fun y ↦ 4 / π * |strainKernel y| * ((residual.decay b y +
      bf.finiteRankNonlinear b y + bf.residualOperator b y) / decayWeight b y)
    (∀ i, ∀ y ∈ quadrant, ENNReal.ofReal (4 * energyThreshold / (π * strainWeight i y) *
      bf.uncutVelocityColumn k i y) ≤ C i y) →
    (∫⁻ y in quadrant, ENNReal.ofReal (strainNonlinearIntegrand residual bf k y)) ≤
      (∫⁻ y in quadrant, ENNReal.ofReal (rest y)) + ∑ i, ∫⁻ y in quadrant, C i y := by
  intro b rest h
  calc _ ≤ ∫⁻ y in quadrant, ENNReal.ofReal (rest y) + ∑ i, C i y := by
         apply lintegral_mono_ae
         filter_upwards [ae_restrict_mem (μ := volume) isOpen_quadrant.measurableSet] with y hy
         rw [strainNonlinearIntegrand_eq_uncut_columns residual bf k hk y]
         refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
         rw [Fin.sum_univ_three, Fin.sum_univ_three]
         exact ENNReal.ofReal_add_le.trans (add_le_add
           (ENNReal.ofReal_add_le.trans (add_le_add (h 0 y hy) (h 1 y hy))) (h 2 y hy))
       _ = _ := by
         rw [lintegral_add_right' _ (Finset.univ.aemeasurable_fun_sum fun i _ ↦ hC i),
           lintegral_finsetSum' _ fun i _ ↦ hC i]

end Boussinesq.BoundaryBlowup
