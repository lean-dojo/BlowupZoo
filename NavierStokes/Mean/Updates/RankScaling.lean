/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Mean
public import NavierStokes.Mean.Pressure.Stream
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Scaling the five-row moment inverse

The five-dimensional moment correction of Section 8.6 (Lemma 8.7) inverts the power-moment matrix on
a normalized radial interval (`FiveRowRank`). That inverse transports to a physical chart with
length scale `ℓ` and velocity scale `U`.

The debts are rescaled row by row, and the angular and axial increments are the rescaled normalized
solutions. The same construction is carried out for families over a parameter space, lifted to the
slow stream variables, and written as linear maps in the debt.

## Main definitions

* `Debt`: the pressure, angular and axial moment debts.
* `scaleDebt`, `normalizeDebt`: multiplication and division by `U^2`, `ℓ^3 U^2` and `ℓ^2 U^2`.
* `angularIncrement`, `desiredAxialIncrement`: the physical increments.
* `angularFamily`, `desiredAxialFamily`: the increments as parameter families.
* `slowLift`: a slow source lifted to the stream variables.
* `normalizeDebtLinearMap`, `scaleFieldLinearMap`: the linear maps in the debt.

## Main results

* `physical_five_rows`: the five equations (8.25) in physical units.
* `slow_streamGamma_eq_desired`: the stream realizes the desired slow axial field.
* `angularIncrement_eq_sum`, `desiredAxialIncrement_eq_sum`: the increments are fixed linear
  combinations of the constructed profiles.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 8.7, Steps 2 and 3: the rescaled inverse and the five equations (8.25) in
  physical units.
-/

public section

open NavierStokes.FiveRowRank (Debt)

noncomputable section

namespace NavierStokes.MeanRankUpdate

open Set Function MeasureTheory Filter
open scoped BigOperators ContDiff Topology

/-- Rescale a radial profile to length `ell` and amplitude `U`: `r ↦ U f(r / ell)`. -/
@[expose] noncomputable def scaleField (ell U : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun r ↦ U * f (r / ell)

/-- Multiply the pressure, angular and axial debts by their physical scales `U^2`, `ℓ^3 U^2` and
`ℓ^2 U^2`. -/
noncomputable def scaleDebt (ell U : ℝ) (d : Debt) : Debt :=
  ![U ^ 2 * d 0, ell ^ 3 * U ^ 2 * d 1, ell ^ 2 * U ^ 2 * d 2]

/-- Divide each debt row by its physical scale, the inverse of `scaleDebt`. -/
noncomputable def normalizeDebt (ell U : ℝ) (d : Debt) : Debt :=
  ![d 0 / U ^ 2, d 1 / (ell ^ 3 * U ^ 2), d 2 / (ell ^ 2 * U ^ 2)]

/-- For `ell > 0`, `∫ c * f (r / ell) dr = ell * c * ∫ f`. -/
theorem integral_scaled {ell : ℝ} (hell : 0 < ell) (c : ℝ) (f : ℝ → ℝ) :
    (∫ r, c * f (r / ell)) = ell * c * ∫ x, f x := by
  rw [integral_const_mul, MeasureTheory.Measure.integral_comp_div, abs_of_pos hell, smul_eq_mul]
  ring

/-- Rescaling maps support in `(a, b)` to support in `(ell a, ell b)`. -/
private theorem scaleField_tsupport {ell : ℝ} (hell : 0 < ell) (U a b : ℝ) {f : ℝ → ℝ}
    (hs : tsupport f ⊆ Ioo a b) : tsupport (scaleField ell U f) ⊆ Ioo (ell * a) (ell * b) := by
  have hclosed : IsClosed {r : ℝ | r / ell ∈ tsupport f} :=
    (isClosed_tsupport f).preimage (continuous_id.div_const ell)
  have hsup : support (scaleField ell U f) ⊆ {r : ℝ | r / ell ∈ tsupport f} := by
    intro r hr
    apply subset_closure
    intro hf
    exact hr (by simp [scaleField, hf])
  intro r hr
  have hx := hs (closure_minimal hsup hclosed hr)
  exact ⟨by simpa only [mul_comm ell a] using (lt_div_iff₀ hell).1 hx.1,
    by simpa only [mul_comm ell b] using (div_lt_iff₀ hell).1 hx.2⟩

/-- Rescaling a solution of the five rows gives a solution with the rescaled debt. -/
private theorem fiveRows_scaled {ell : ℝ} (hell : 0 < ell) (U : ℝ) {V G f g : ℝ → ℝ}
    {d : Debt} (h : FiveRowRank.FiveRows V G d f g) :
    FiveRowRank.FiveRows (scaleField ell U V) (scaleField ell U G)
      (scaleDebt ell U d) (scaleField ell U f) (scaleField ell U g) := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  have hsc (c : ℝ) (G : ℝ → ℝ) {F : ℝ → ℝ} (hF : ∀ r, F r = c * G (r / ell)) :
      ∫ r, F r = ell * c * ∫ x, G x := by
    simp_rw [hF]
    exact integral_scaled hell c G
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsc (ell ^ 2 * U) (fun x ↦ x ^ (2 : ℕ) * f x), h1, mul_zero]
    intro r
    simp only [scaleField]
    field_simp [hell.ne']
  · rw [hsc (ell * U) (fun x ↦ x * g x), h2, mul_zero]
    intro r
    simp only [scaleField]
    field_simp [hell.ne']
  · rw [hsc (U ^ 2 / ell) (fun x ↦ (2 * V x / x) * f x), h3]
    · simp only [scaleDebt, Matrix.cons_val_zero]
      field_simp [hell.ne']
    · intro r
      by_cases hr : r = 0
      · simp [scaleField, hr]
      · simp only [scaleField]
        field_simp [hell.ne', hr]
  · rw [hsc (ell ^ 2 * U ^ 2) (fun x ↦ x ^ (2 : ℕ) * (G x * f x + V x * g x)), h4]
    · simp only [scaleDebt, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    · intro r
      simp only [scaleField]
      field_simp [hell.ne']
  · rw [hsc (ell * U ^ 2) (fun x ↦ 2 * x * G x * g x - x * V x * f x), h5]
    · rw [show scaleDebt ell U d 2 = ell ^ 2 * U ^ 2 * d 2 from rfl]
      ring
    · intro r
      simp only [scaleField]
      field_simp [hell.ne']

/-- The physical angular increment: the normalized `deltaV` for the normalized debt, rescaled. -/
@[expose] noncomputable def angularIncrement (lam C a b ell U : ℝ) (d : Debt) : ℝ → ℝ :=
  scaleField ell U (FiveRowRank.deltaV lam C a b (normalizeDebt ell U d))

/-- The physical desired axial increment: the normalized `gamma` for the normalized debt,
rescaled. -/
@[expose] noncomputable def desiredAxialIncrement (lam C a b ell U : ℝ) (d : Debt) : ℝ → ℝ :=
  scaleField ell U (FiveRowRank.gamma lam C a b (normalizeDebt ell U d))

/-- The rescaled power-law background of the reserved patch, as in (8.24). -/
noncomputable def background (lam C ell U : ℝ) : ℝ → ℝ :=
  scaleField ell U (FiveRowRank.background lam C)

/-- The five equations (8.25) in physical units, derived from the normalized ones. -/
theorem physical_five_rows {lam C a b ell U : ℝ} (hlam : 0 < lam) (hC : C ≠ 0)
    (ha : 0 < a) (hab : a < b) (hell : 0 < ell) (hU : U ≠ 0) (d : Debt) :
    FiveRowRank.FiveRows (background lam C ell U) (fun _ ↦ 0) d
      (angularIncrement lam C a b ell U d) (desiredAxialIncrement lam C a b ell U d) := by
  have h := fiveRows_scaled hell U
    (FiveRowRank.five_rows lam C a b (normalizeDebt ell U d) hlam hC ha hab)
  have hn : scaleDebt ell U (normalizeDebt ell U d) = d := by
    ext i
    fin_cases i <;> simp [scaleDebt, normalizeDebt] <;> field_simp
  rwa [hn,
    show scaleField ell U (fun _ ↦ 0) = fun _ ↦ 0 from funext fun _ ↦ mul_zero U] at h

/-- The physical axial increment is smooth. -/
theorem desiredAxialIncrement_smooth (lam C a b ell U : ℝ) (d : Debt) :
    ContDiff ℝ ∞ (desiredAxialIncrement lam C a b ell U d) :=
  contDiff_const.mul ((FiveRowRank.gamma_contDiff _ _ _ _ _).comp (contDiff_id.div_const ell))

/-- For `ell > 0` and `a < b`, the physical angular increment is supported in
`(ell * a, ell * b)`. -/
theorem angularIncrement_tsupport (lam C a b U : ℝ) {ell : ℝ} (hell : 0 < ell)
    (hab : a < b) (d : Debt) :
    tsupport (angularIncrement lam C a b ell U d) ⊆ Ioo (ell * a) (ell * b) :=
  scaleField_tsupport hell U a b (FiveRowRank.deltaV_tsupport_subset _ _ _ _ _ hab)

/-- For `ell > 0` and `a < b`, the physical axial increment is supported in
`(ell * a, ell * b)`. -/
theorem desiredAxialIncrement_tsupport (lam C a b U : ℝ) {ell : ℝ} (hell : 0 < ell)
    (hab : a < b) (d : Debt) :
    tsupport (desiredAxialIncrement lam C a b ell U d) ⊆ Ioo (ell * a) (ell * b) :=
  scaleField_tsupport hell U a b (FiveRowRank.gamma_tsupport_subset _ _ _ _ _ hab)

/-- Where the base equals the rescaled background and `G = 0` on the patch, the physical increments
solve the five rows. -/
theorem physical_rows_on_patch {lam C a b ell U : ℝ} (hlam : 0 < lam) (hC : C ≠ 0)
    (ha : 0 < a) (hab : a < b) (hell : 0 < ell) (hU : U ≠ 0) (d : Debt)
    (V G : ℝ → ℝ) (hV : ∀ r ∈ Ioo (ell * a) (ell * b), V r = background lam C ell U r)
    (hG : ∀ r ∈ Ioo (ell * a) (ell * b), G r = 0) :
    FiveRowRank.FiveRows V G d (angularIncrement lam C a b ell U d)
      (desiredAxialIncrement lam C a b ell U d) := by
  have h := physical_five_rows hlam hC ha hab hell hU d
  have key (r : ℝ) : V r = background lam C ell U r ∧ G r = 0 ∨
      angularIncrement lam C a b ell U d r = 0 ∧ desiredAxialIncrement lam C a b ell U d r = 0 := by
    by_cases hr : r ∈ Ioo (ell * a) (ell * b)
    · exact .inl ⟨hV r hr, hG r hr⟩
    · exact .inr ⟨image_eq_zero_of_notMem_tsupport fun h ↦
          hr (angularIncrement_tsupport lam C a b U hell hab d h),
        image_eq_zero_of_notMem_tsupport fun h ↦
          hr (desiredAxialIncrement_tsupport lam C a b U hell hab d h)⟩
  refine ⟨h.1, h.2.1, .trans ?_ h.2.2.1, .trans ?_ h.2.2.2.1, .trans ?_ h.2.2.2.2⟩ <;>
    refine integral_congr_ae (.of_forall fun r ↦ ?_) <;>
    rcases key r with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescaling of a parameter family with length `ell p` and amplitude `U p`. -/
@[expose] noncomputable def scaleFamily (ell U : E → ℝ) (H : E × ℝ → ℝ) : ℝ × E → ℝ :=
  fun p ↦ U p.2 * H (p.2, p.1 / ell p.2)

/-- Rescaled families of smooth families are smooth. -/
private theorem scaleFamily_contDiffOn {S : Set E} {ell U : E → ℝ} {H : E × ℝ → ℝ}
    (hl : ContDiffOn ℝ ∞ ell S) (hU : ContDiffOn ℝ ∞ U S)
    (hln : ∀ p ∈ S, ell p ≠ 0) (hH : ContDiffOn ℝ ∞ H (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (scaleFamily ell U H) (univ ×ˢ S) := by
  have hL : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ ell p.2) (univ ×ˢ S) :=
    hl.comp contDiffOn_snd (fun _ hp ↦ hp.2)
  have hV : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ U p.2) (univ ×ˢ S) :=
    hU.comp contDiffOn_snd (fun _ hp ↦ hp.2)
  have harg : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ (p.2, p.1 / ell p.2)) (univ ×ˢ S) :=
    contDiffOn_snd.prodMk (contDiffOn_fst.div hL (fun _ hp ↦ hln _ hp.2))
  exact hV.mul (hH.comp harg (fun p hp ↦ ⟨hp.2, mem_univ _⟩))

/-- The angular increment as a parameter family. -/
@[expose] noncomputable def angularFamily (lam a b : ℝ) (ell U C : E → ℝ) (d : E → Debt) :
    ℝ × E → ℝ :=
  scaleFamily ell U (fun p ↦ FiveRowRank.deltaV lam (C p.1) a b
    (normalizeDebt (ell p.1) (U p.1) (d p.1)) p.2)

/-- The desired axial increment as a parameter family. -/
@[expose] noncomputable def desiredAxialFamily (lam a b : ℝ) (ell U C : E → ℝ) (d : E → Debt) :
    ℝ × E → ℝ :=
  scaleFamily ell U (fun p ↦ FiveRowRank.gamma lam (C p.1) a b
    (normalizeDebt (ell p.1) (U p.1) (d p.1)) p.2)

/-- The normalized debt of smooth data with nonzero scales is smooth. -/
private theorem normalizeDebt_contDiffOn {S : Set E} {ell U : E → ℝ} {d : E → Debt}
    (hl : ContDiffOn ℝ ∞ ell S) (hU : ContDiffOn ℝ ∞ U S)
    (hd : ContDiffOn ℝ ∞ d S) (hln : ∀ p ∈ S, ell p ≠ 0) (hUn : ∀ p ∈ S, U p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p ↦ normalizeDebt (ell p) (U p) (d p)) S := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (contDiffOn_pi.mp hd 0).div (hU.pow 2) (fun p hp ↦ pow_ne_zero _ (hUn p hp))
  · exact (contDiffOn_pi.mp hd 1).div ((hl.pow 3).mul (hU.pow 2))
      (fun p hp ↦ mul_ne_zero (pow_ne_zero _ (hln p hp)) (pow_ne_zero _ (hUn p hp)))
  · exact (contDiffOn_pi.mp hd 2).div ((hl.pow 2).mul (hU.pow 2))
      (fun p hp ↦ mul_ne_zero (pow_ne_zero _ (hln p hp)) (pow_ne_zero _ (hUn p hp)))

/-- The angular family is smooth on `univ ×ˢ S`. -/
theorem angularFamily_contDiffOn (lam a b : ℝ) {S : Set E} {ell U C : E → ℝ}
    {d : E → Debt} (hl : ContDiffOn ℝ ∞ ell S) (hU : ContDiffOn ℝ ∞ U S)
    (hC : ContDiffOn ℝ ∞ C S) (hd : ContDiffOn ℝ ∞ d S)
    (hln : ∀ p ∈ S, ell p ≠ 0) (hUn : ∀ p ∈ S, U p ≠ 0)
    (hCn : ∀ p ∈ S, C p ≠ 0) :
    ContDiffOn ℝ ∞ (angularFamily lam a b ell U C d) (univ ×ˢ S) := by
  have hN : ContDiffOn ℝ ∞ (fun p ↦ normalizeDebt (ell p) (U p) (d p)) S :=
    normalizeDebt_contDiffOn hl hU hd hln hUn
  have hR := FiveRowRank.deltaV_joint_contDiffOn lam a b (S := S) (C := C)
    (d := fun p ↦ normalizeDebt (ell p) (U p) (d p)) hC hN hCn
  exact scaleFamily_contDiffOn (S := S) (ell := ell) (U := U)
    (H := fun p ↦ FiveRowRank.deltaV lam (C p.1) a b
      (normalizeDebt (ell p.1) (U p.1) (d p.1)) p.2) hl hU hln hR

/-- The desired axial family is smooth on `univ ×ˢ S`. -/
theorem desiredAxialFamily_contDiffOn (lam a b : ℝ) {S : Set E} {ell U C : E → ℝ}
    {d : E → Debt} (hl : ContDiffOn ℝ ∞ ell S) (hU : ContDiffOn ℝ ∞ U S)
    (hC : ContDiffOn ℝ ∞ C S) (hd : ContDiffOn ℝ ∞ d S)
    (hln : ∀ p ∈ S, ell p ≠ 0) (hUn : ∀ p ∈ S, U p ≠ 0)
    (hCn : ∀ p ∈ S, C p ≠ 0) :
    ContDiffOn ℝ ∞ (desiredAxialFamily lam a b ell U C d) (univ ×ˢ S) := by
  have hN : ContDiffOn ℝ ∞ (fun p ↦ normalizeDebt (ell p) (U p) (d p)) S :=
    normalizeDebt_contDiffOn hl hU hd hln hUn
  have hR := FiveRowRank.gamma_joint_contDiffOn lam a b (S := S) (C := C)
    (d := fun p ↦ normalizeDebt (ell p) (U p) (d p)) hC hN hCn
  exact scaleFamily_contDiffOn (S := S) (ell := ell) (U := U)
    (H := fun p ↦ FiveRowRank.gamma lam (C p.1) a b
      (normalizeDebt (ell p.1) (U p.1) (d p.1)) p.2) hl hU hln hR

end Families

section SlowStream

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lift a slow source to the stream variables, independent of both periodic phase variables. -/
@[expose] noncomputable def slowLift (f : ℝ × E → ℝ) : PressureStream.Lift E → ℝ :=
  fun p ↦ f (p.1, p.2.1)

/-- The lift of a smooth slow source is smooth. -/
theorem slowLift_contDiff {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (slowLift f) :=
  hf.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Lifting preserves radial support. -/
theorem slowLift_supported {f : ℝ × E → ℝ} {a b : ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (slowLift f) :=
  fun _ hp ↦ hs hp

omit [NormedSpace ℝ E] in
/-- For a radially supported continuous source, the interval integral over `[a, b]` is the full
radial integral. -/
theorem radial_integral_eq_interval {a b : ℝ} {f : ℝ × E → ℝ}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (s : E) :
    (∫ r in a..b, f (r, s)) = ∫ r, f (r, s) := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  have hc : Continuous (fun r ↦ f (r, s)) := hf.comp (continuous_id.prodMk continuous_const)
  have ho : support (fun r ↦ f (r, s)) ⊆ Ioo a b := by
    simpa only [interior_Icc] using hc.isOpen_support.subset_interior_iff.mpr
      (show support (fun r ↦ f (r, s)) ⊆ Icc a b from fun r hr ↦ hs hr)
  exact ho.trans Ioo_subset_Ioc_self

/-- The stream realizes the desired slow axial field, pointwise, including the axis. -/
theorem slow_streamGamma_eq_desired {a b d M : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (v : Plane) {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) (hm : ∀ s, (∫ r, r * f (r, s)) = 0)
    (p : PressureStream.Lift E) :
    PressureStream.streamGamma (PressureStream.physicalSpeed d M) ((0 : E), v)
      (PressureStream.streamPotential d a b M ((0 : E), v) (slowLift f)) p = slowLift f p := by
  rw [PressureStream.streamGamma_eq_desired_sub_alias_global ha hab hd ((0 : E), v)
    (slowLift_contDiff hf) (slowLift_supported hs)]
  have hw := PressureStream.weightedSource_contDiff hf
  have hws := PressureStream.weightedSource_supported hs
  have halias : RadialPullback.physicalAlias d a b M ((0 : E), v)
      (slowLift (PressureStream.weightedSource f)) p = 0 := by
    by_cases hp : a ≤ p.1
    · rw [RadialPullback.physicalAlias_eq_cutoff_derivative_global ha hab hd]
      change deriv (RadialPullback.physicalCutoff d a b) p.1 •
        PressureStream.physicalTotal d a M ((0 : E), v)
          (slowLift (PressureStream.weightedSource f)) p = 0
      have hm' (s : E) : (∫ r, PressureStream.weightedSource f (r, s)) = 0 := hm s
      rw [PressureStream.physicalTotal_eq_integral ha hab hd ((0 : E), v)
        (slowLift_contDiff hw) (slowLift_supported hws) p hp]
      exact smul_eq_zero_of_right _ (by
        simpa [slowLift, hm'] using radial_integral_eq_interval hw.continuous hws p.2.1)
    · exact TransportPrimitive.radial_zero_of_lt
        (RadialPullback.physicalAlias_supported ha hab hd M ((0 : E), v) _) (lt_of_not_ge hp)
  change _ - RadialPullback.physicalAlias d a b M ((0 : E), v)
    (slowLift (PressureStream.weightedSource f)) p / p.1 = _
  rw [halias, zero_div, sub_zero]

end SlowStream

section LinearConstruction

/-- `normalizeDebt` as a linear map. -/
private noncomputable def normalizeDebtLinearMap (ell U : ℝ) : Debt →ₗ[ℝ] Debt where
  toFun := normalizeDebt ell U
  map_add' d e := by
    ext i
    fin_cases i <;> simp [normalizeDebt, add_div]
  map_smul' c d := by
    ext i
    fin_cases i <;> simp [normalizeDebt, mul_div_assoc]

/-- `scaleField` as a linear map. -/
private noncomputable def scaleFieldLinearMap (ell U : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := scaleField ell U
  map_add' f g := by ext r; simp [scaleField, mul_add]
  map_smul' c f := by ext r; simp [scaleField]; ring

private theorem linearMap_eq_sum {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (L : Debt →ₗ[ℝ] F) (d : Debt) : L d = ∑ i : Fin 3, d i • L (Pi.single i 1) := by
  have hd : d = ∑ i : Fin 3, d i • (Pi.single i (1 : ℝ) : Debt) := by
    classical
    ext j
    simp [Pi.single_apply]
  simpa only [map_sum, map_smul] using congrArg L hd

/-- The update is a fixed finite linear combination of constructed profiles. -/
theorem angularIncrement_eq_sum (lam C a b ell U : ℝ) (d : Debt) (r : ℝ) :
    angularIncrement lam C a b ell U d r =
      ∑ i : Fin 3, d i * angularIncrement lam C a b ell U (Pi.single i 1) r := by
  have h := congrFun (linearMap_eq_sum ((scaleFieldLinearMap ell U).comp
    ((FiveRowRank.deltaVLinearMap lam C a b).comp (normalizeDebtLinearMap ell U))) d) r
  simpa only [LinearMap.comp_apply, scaleFieldLinearMap,
    normalizeDebtLinearMap, LinearMap.coe_mk, AddHom.coe_mk, FiveRowRank.deltaVLinearMap_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, angularIncrement] using h

/-- The desired axial increment is the sum of the unit-debt increments weighted by the debt. -/
theorem desiredAxialIncrement_eq_sum (lam C a b ell U : ℝ) (d : Debt) (r : ℝ) :
    desiredAxialIncrement lam C a b ell U d r =
      ∑ i : Fin 3, d i * desiredAxialIncrement lam C a b ell U (Pi.single i 1) r := by
  have h := congrFun (linearMap_eq_sum ((scaleFieldLinearMap ell U).comp
    ((FiveRowRank.gammaLinearMap lam C a b).comp (normalizeDebtLinearMap ell U))) d) r
  simpa only [LinearMap.comp_apply, scaleFieldLinearMap,
    normalizeDebtLinearMap, LinearMap.coe_mk, AddHom.coe_mk, FiveRowRank.gammaLinearMap_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, desiredAxialIncrement] using h

end LinearConstruction

end NavierStokes.MeanRankUpdate
