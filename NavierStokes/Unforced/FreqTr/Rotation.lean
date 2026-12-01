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
# Linear isometries of space act on symbols and commute with heat flow and dilation

A linear isometry `R` of `ℝ³` acts on symbols by `(rotL2 R g)(ξ) = R_ℂ g(R⁻¹ξ)`, with `R_ℂ` the
complex linear extension of `R`, and this preserves the norm and the subspace `X`. The main result
is `Breakdown.Freq.rotationAlgebra`: if `FieldOpRealized`, `DilationAlgebra` and `HeatSemigroup`
hold, then `rotX R` restricts `rotL2 R` to `X` and commutes with `heatX t` and `dilX μ`.
`NavierStokes.Unforced.FreqTr.Realization` closes it as `Breakdown.Freq.rotation_holds`, which
`Breakdown.Freq.realization` needs for its field `rot_commutes`.

## Motivation

A profile is periodic up to a linear isometry `R` of `ℝ³`. The notion of a realization asks
for an isometric action of `R` on `X` that commutes with the heat flow, the bilinear term and
the dilation (`Breakdown.MildFramework.Commutes`). The model defines the action `rotX R` by
choice. This module proves that the choice is the expected operator and that it commutes with
the heat flow and the dilation. It serves the realization of the equations on the Fourier side
(step 1 of the chain; question `unforced`). Every headline chain reaches it.

## The idea

On `L²` the action is `(rotL2 R g)(ξ) = R_ℂ g(R⁻¹ξ)`, with `R_ℂ` the complex linear extension
of `R`. It preserves the norm, because `R` preserves the Lebesgue measure and `R_ℂ` is
unitary. It keeps the subspace `Sig`: `R_ℂ` commutes with conjugation because `R` is real, and
the projection along `ξ` at the point `ξ` goes over to the projection along `R⁻¹ξ`. Its
inverse is `rotL2 R⁻¹`. So the restriction to `X` is a linear isometric equivalence, and the
definition by choice of `rotX R` gives an operator with this formula. The multipliers of the
heat flow and of the dilation are scalar, and the heat multiplier depends on `|ξ|` only, so
both commute with the action.

## Main results

* **all** `Breakdown.Freq.rotationAlgebra`: if `FieldOpRealized`, `DilationAlgebra` and
  `HeatSemigroup` hold, then for every linear isometry `R`: `rotX R x`, seen in `L²`, is
  `rotL2 R x`; `rotX R (heatX t x) = heatX t (rotX R x)`; and
  `rotX R (dilX μ x) = dilX μ (rotX R x)` (`RotationAlgebra`).
* **all** `Breakdown.Freq.Internal.Rotation.rotX_coe`: the first clause, from
  `FieldOpRealized` alone.
* **all** `Breakdown.Freq.Internal.Rotation.rot_mem_sig`: `rotL2 R` maps `Sig` into `Sig`.
* **all** `Breakdown.Freq.Internal.Rotation.norm_rotL2`: `‖rotL2 R f‖ = ‖f‖`.
* **all** `Breakdown.Freq.Internal.Rotation.rotL2_rotL2_symm`: `rotL2 R (rotL2 R⁻¹ g) = g`.
* **all** `Breakdown.Freq.Internal.Rotation.rotL2_heatL2`,
  `Breakdown.Freq.Internal.Rotation.rotL2_dilL2`: `rotL2 R` commutes with `heatL2 t` and with
  `dilL2 μ` for `μ > 0`.
* **definition** `Breakdown.Freq.Internal.Rotation.rotEquiv`: the restriction of `rotL2 R` to
  `X` as a linear isometric equivalence.

There are 20 further lemmas and definitions on the map `rotC R` and on changes of variable.

* **general lemma** `Breakdown.Freq.rotC_refl`, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

`NavierStokes.Unforced.FreqTr.Heat` and `NavierStokes.Unforced.FreqTr.Dilation` prove the
hypotheses. `NavierStokes.Unforced.FreqTr.Realization` closes the theorem as
`Breakdown.Freq.rotation_holds` and uses it for the field `rot_commutes` of
`Breakdown.Freq.realization`, together with `Breakdown.Freq.bilinRotate`. The lemmas are reused
in `NavierStokes.Unforced.Frac.RRotation`, `NavierStokes.Unforced.Cert.Invariance` and in
modules of `FracCert`.

The module uses the shared lemma `Breakdown.Freq.rotL2_realized` of
`NavierStokes.Unforced.FreqTr.Statements`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
The commutation with the bilinear term is proved in `NavierStokes.Unforced.FreqTr.BilinRotate`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.Rotation

theorem rotC_apply (R : Space ≃ₗᵢ[ℝ] Space) (z : Coef) (i : Fin 3) :
    rotC R z i = ∑ j : Fin 3, ((R (unitVector j) i : ℝ) : ℂ) * z j := rfl

theorem symm_unit (R : Space ≃ₗᵢ[ℝ] Space) (i j : Fin 3) :
    R.symm (unitVector i) j = R (unitVector j) i := by
  have h1 : R.symm (unitVector i) j = inner ℝ (unitVector j) (R.symm (unitVector i)) := by
    simp [unitVector, EuclideanSpace.inner_single_left]
  have h2 : R (unitVector j) i = inner ℝ (unitVector i) (R (unitVector j)) := by
    simp [unitVector, EuclideanSpace.inner_single_left]
  rw [h1, h2, ← R.inner_map_eq_flip, real_inner_comm]

theorem rotC_rotC_symm (R : Space ≃ₗᵢ[ℝ] Space) (z : Coef) : rotC R (rotC R.symm z) = z := by
  ext i
  simp only [rotC_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hk : ∀ k : Fin 3, ∑ j : Fin 3, ((R (unitVector j) i : ℝ) : ℂ) *
      (((R.symm (unitVector k) j : ℝ) : ℂ) * z k) = ((R (R.symm (unitVector k)) i : ℝ) : ℂ) * z k := by
    intro k
    rw [apply_eq_sum R (R.symm (unitVector k)) i]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [hk, LinearIsometryEquiv.apply_symm_apply]
  rw [Finset.sum_eq_single i]
  · simp [unitVector]
  · intro b _ hb
    simp [unitVector, Ne.symm hb]
  · simp

theorem rotC_inner (R : Space ≃ₗᵢ[ℝ] Space) (w z : Coef) :
    inner ℂ (rotC R w) z = inner ℂ w (rotC R.symm z) := by
  simp only [PiLp.inner_apply, rotC_apply, RCLike.inner_apply, map_sum, map_mul, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [symm_unit]
  ring

theorem norm_rotC (R : Space ≃ₗᵢ[ℝ] Space) (z : Coef) : ‖rotC R z‖ = ‖z‖ := by
  have h : ‖rotC R z‖ ^ 2 = ‖z‖ ^ 2 := by
    have := rotC_inner R z (rotC R z)
    have h2 : rotC R.symm (rotC R z) = z := by
      simpa using rotC_rotC_symm R.symm z
    rw [h2] at this
    have h3 := congrArg Complex.re this
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
    exact_mod_cast h3
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem rotC_freqVec (R : Space ≃ₗᵢ[ℝ] Space) (η : Space) : rotC R (freqVec η) = freqVec (R η) := by
  ext i
  rw [rotC_apply]
  have h : (freqVec (R η)) i = ((R η i : ℝ) : ℂ) := rfl
  rw [h, apply_eq_sum R η i]
  push_cast
  rfl

theorem rotC_smul (R : Space ≃ₗᵢ[ℝ] Space) (c : ℂ) (z : Coef) : rotC R (c • z) = c • rotC R z := by
  ext i
  simp only [rotC_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem inner_freqVec_rotC (R : Space ≃ₗᵢ[ℝ] Space) (ξ : Space) (z : Coef) :
    inner ℂ (freqVec ξ) (rotC R z) = inner ℂ (freqVec (R.symm ξ)) z := by
  have := rotC_inner R.symm (freqVec ξ) z
  simp only [LinearIsometryEquiv.symm_symm] at this
  rw [← this, rotC_freqVec]

theorem longitudinal_rotC (R : Space ≃ₗᵢ[ℝ] Space) (ξ : Space) (z : Coef) :
    longitudinal ξ (rotC R z) = rotC R (longitudinal (R.symm ξ) z) := by
  simp only [longitudinal, smul_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul, rotC_smul, rotC_freqVec,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map, inner_freqVec_rotC]

theorem conjVec_rotC (R : Space ≃ₗᵢ[ℝ] Space) (z : Coef) : conjVec (rotC R z) = rotC R (conjVec z) := by
  ext i
  simp [conjVec, rotC_apply, map_sum]

theorem ae_comp {f g : Space → Coef} {A : Space → Space}
    (hA : QuasiMeasurePreserving A volume volume) (h : f =ᵐ[volume] g) :
    (fun ξ => f (A ξ)) =ᵐ[volume] fun ξ => g (A ξ) :=
  h.comp_tendsto hA.tendsto_ae

theorem qmp_liso (S : Space ≃ₗᵢ[ℝ] Space) : QuasiMeasurePreserving (fun ξ => S ξ) volume volume :=
  S.measurePreserving.quasiMeasurePreserving

theorem reflConj_realized (h1 : FieldOpRealized) :
    IsRealizedBy reflConj (fun ξ => -ξ) (fun _ => conjVec) :=
  h1 (ContinuousLinearEquiv.neg ℝ) (fun _ => conjVec) ‖conjVec‖ aestronglyMeasurable_const (fun _ => le_rfl)

/-- If `FieldOpRealized` holds, `‖rotL2 R f‖ = ‖f‖` for every linear isometry `R` of `ℝ³` and every
`f` in `L²`. -/
theorem norm_rotL2 (h1 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) (f : L2C) : ‖rotL2 R f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (rotL2_realized h1 R f)]
  have hm : AEStronglyMeasurable (fun ξ => f (R.symm ξ)) volume :=
    (Lp.aestronglyMeasurable f).comp_measurePreserving R.symm.measurePreserving
  have h : eLpNorm (fun ξ => rotC R (f (R.symm ξ))) 2 volume = eLpNorm (fun ξ => f (R.symm ξ)) 2 volume :=
    eLpNorm_congr_norm_ae ((rotC R).continuous.comp_aestronglyMeasurable hm) hm
      (Filter.Eventually.of_forall (fun ξ => norm_rotC R _))
  rw [h]
  exact congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) R.symm.measurePreserving)

/-- If `FieldOpRealized` holds, `rotL2 R (rotL2 R⁻¹ g) = g` for every linear isometry `R` of `ℝ³`
and every `g` in `L²`. -/
theorem rotL2_rotL2_symm (h1 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) (g : L2C) :
    rotL2 R (rotL2 R.symm g) = g := by
  apply Lp.ext
  filter_upwards [rotL2_realized h1 R (rotL2 R.symm g),
    ae_comp (qmp_liso R.symm) (rotL2_realized h1 R.symm g)] with ξ a b
  rw [a, b]
  simp [rotC_rotC_symm]

/-- If `FieldOpRealized` holds, `rotL2 R` maps `Sig` into `Sig`, for every linear isometry `R` of
`ℝ³`. -/
theorem rot_mem_sig (h1 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) {f : L2C} (hf : f ∈ Sig) :
    rotL2 R f ∈ Sig := by
  simp only [Sig, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hf ⊢
  obtain ⟨hr, hl⟩ := hf
  have hR := rotL2_realized h1 R
  have hC := reflConj_realized h1
  refine ⟨?_, ?_⟩
  · have hf1 := hC f
    rw [hr] at hf1
    apply Lp.ext
    filter_upwards [hC (rotL2 R f), ae_comp (MeasureTheory.quasiMeasurePreserving_neg_of_right_invariant MeasureTheory.volume) (hR f), hR f, ae_comp (qmp_liso R.symm) hf1]
      with ξ a b c d
    rw [a, b, c, d, conjVec_rotC, map_neg]
  · rcases fieldOp_cases id longitudinal with h | h
    · rw [h]; rfl
    · have hl1 := h f
      rw [hl] at hl1
      apply Lp.ext
      filter_upwards [h (rotL2 R f), hR f, ae_comp (qmp_liso R.symm) (hl1.symm.trans (Lp.coeFn_zero _ _ _)),
        Lp.coeFn_zero Coef 2 (volume : Measure Space)] with ξ a b c d
      rw [a, d]
      simp only [id] at c ⊢
      rw [b, longitudinal_rotC, c]
      simp

def rotSig (h1 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) : X →ₗ[ℝ] X :=
  LinearMap.codRestrict Sig ((rotL2 R : L2C →ₗ[ℝ] L2C) ∘ₗ Sig.subtype) (fun x => rot_mem_sig h1 R x.2)

def rotIso (h1 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) : X →ₗᵢ[ℝ] X :=
  { rotSig h1 R with norm_map' := fun x => norm_rotL2 h1 R x }

/-- The restriction of `rotL2 R` to `X` as a linear isometric equivalence, built from a proof of
`FieldOpRealized`. -/
def rotEquiv (h1 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) : X ≃ₗᵢ[ℝ] X :=
  LinearIsometryEquiv.ofSurjective (rotIso h1 R)
    (fun y => ⟨rotSig h1 R.symm y, Subtype.ext (rotL2_rotL2_symm h1 R y)⟩)

theorem rotEquiv_apply (h1 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) (x : X) :
    (rotEquiv h1 R x : L2C) = rotL2 R x := rfl

/-- The rotation `rotX R`, defined by choice, is the restriction of `rotL2 R` to `X`. That is
`(rotX R x : L2C) = rotL2 R x` for every linear isometry `R` of `ℝ³` and every `x` in `X`, under
`FieldOpRealized`. The proof shows that the choice in `rotX` is not empty: `rotEquiv h1 R` is a
linear isometric equivalence of `X` with this formula, by `rotEquiv_apply`. -/
theorem rotX_coe (h1 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) (x : X) :
    (rotX R x : L2C) = rotL2 R x := by
  have h : ∃ E : X ≃ₗᵢ[ℝ] X, ∀ x, (E x : L2C) = rotL2 R x := ⟨rotEquiv h1 R, rotEquiv_apply h1 R⟩
  unfold rotX
  rw [dite_eq_left h]
  exact h.choose_spec x

theorem rotL2_heatL2 (h1 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) (t : ℝ) (y : L2C) :
    rotL2 R (heatL2 t y) = heatL2 t (rotL2 R y) := by
  have hR := rotL2_realized h1 R
  rcases fieldOp_cases id (fun ξ => heatFactor t ξ • ContinuousLinearMap.id ℝ Coef) with h | h
  · simp only [heatL2, h, zero_apply, map_zero]
  · change IsRealizedBy (heatL2 t) _ _ at h
    apply Lp.ext
    filter_upwards [hR (heatL2 t y), ae_comp (qmp_liso R.symm) (h y), h (rotL2 R y), hR y]
      with ξ a b c d
    simp only [id] at b c
    rw [a, b, c, d]
    simp [heatFactor, map_smul]

theorem rotL2_dilL2 (h1 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) {μ : ℝ} (hμ : 0 < μ) (y : L2C) :
    rotL2 R (dilL2 μ y) = dilL2 μ (rotL2 R y) := by
  have hR := rotL2_realized h1 R
  have hc : (Real.sqrt μ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hμ).ne'
  rcases fieldOp_cases (fun ξ => (Real.sqrt μ)⁻¹ • ξ)
      (fun _ => (Real.sqrt μ)⁻¹ • ContinuousLinearMap.id ℝ Coef) with h | h
  · simp only [dilL2, h, zero_apply, map_zero]
  · change IsRealizedBy (dilL2 μ) _ _ at h
    apply Lp.ext
    filter_upwards [hR (dilL2 μ y), ae_comp (qmp_liso R.symm) (h y), h (rotL2 R y),
      ae_comp (MeasureTheory.Measure.quasiMeasurePreserving_smul MeasureTheory.volume hc) (hR y)] with ξ a b c d
    rw [a, b, c, d]
    simp [map_smul]

end Internal.Rotation

open Internal.Rotation in
/-- The rotations `rotX R` restrict `rotL2 R` to `X` and commute with the heat flow and the
dilation. This is `RotationAlgebra`, from `FieldOpRealized`, `DilationAlgebra` and `HeatSemigroup`:
`rotX R (heatX t x) = heatX t (rotX R x)` and `rotX R (dilX μ x) = dilX μ (rotX R x)` for every
linear isometry `R` of `ℝ³`. The proof passes to `L²` with `rotX_coe` and the last clauses of the
two hypotheses, and applies `rotL2_heatL2` and `rotL2_dilL2`; for `μ ≤ 0` both sides are zero
because `dilX μ = 0`. -/
theorem rotationAlgebra (h1 : FieldOpRealized) (h2 : DilationAlgebra) (h3 : HeatSemigroup) :
    RotationAlgebra := by
  intro R
  refine ⟨rotX_coe h1 R, fun t x => ?_, fun μ x => ?_⟩
  · apply Subtype.ext
    rw [rotX_coe h1, h3.2.2.2.2.2, h3.2.2.2.2.2, rotX_coe h1, rotL2_heatL2 h1]
  · by_cases hμ : 0 < μ
    · apply Subtype.ext
      rw [rotX_coe h1, h2.2.2.2.2 μ hμ, h2.2.2.2.2 μ hμ, rotX_coe h1, rotL2_dilL2 h1 R hμ]
    · simp [dilX, hμ]

end Breakdown.Freq

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Freq

open MeasureTheory Real Filter in
open scoped ContDiff ENNReal Topology in
/-- For the identity isometry of `ℝ³`, the map `rotC` is the identity of `ℂ³`:
`rotC (LinearIsometryEquiv.refl ℝ Space) z = z` for every `z`. -/
theorem rotC_refl (z : Coef) : rotC (LinearIsometryEquiv.refl ℝ Space) z = z := by
  ext i
  rw [Internal.Rotation.rotC_apply]
  simp [unitVector, apply_ite (fun r : ℝ => (r : ℂ)), ite_mul]

end Breakdown.Freq
