/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.Amplitude.Kinematics

/-!
# Amplitudes of a layer and the linearised layer equation, Lemma 4.3'

Transfers Lemma 4.3' from the shared kinematics to the planar layer `RecipeKin` through
`RecipeKin.layerKin`. The planar couplings and the operators `LmodeTh` and `LmodeOm` are those of
`RecipeKin.layerKin` (`RecipeKin.coupling_eq_layerKin`, `RecipeKin.lmodeTh_eq_layerKin`), so an
evolved piece solves the linearised layer equation (`solOp_hasDerivWithinAt`, Lemma 4.3'(i)) and a
Duhamel piece solves it with its source as forcing (`duhamel_hasDerivWithinAt`, Lemma 4.3'(ii)).
The kinematics `LayerKin` and its proofs are in `BoussinesqBlowup.Layer.Amplitude.Kinematics`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Layer

/-- For positive `κ`, `Aflat` and `N` the planar coupling coefficients are those of
`RecipeKin.layerKin`. -/
private theorem RecipeKin.coupling_eq_layerKin {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (hκ : 0 < κ)
    (hA : 0 < B.Aflat) {N : ℝ} (hN : 0 < N) (l : ℕ) (t : ℝ) :
    pCoef l (R.xi N t) (B.G t) = B.sigma κ * R.a t / (B.nu κ N * l) ∧
      κ * ((l : ℝ) * (R.xi N t) 0) = B.sigma κ * R.b t * (B.nu κ N * l) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [pCoef, perp]
  · obtain ⟨h1, h2⟩ := harmonic_coupling_eq R hκ hA N hN l hl t
    have hν : B.nu κ N * l ≠ 0 := by
      have h0 : 0 < B.nu κ N := by
        unfold Background.nu
        exact mul_pos hN (Real.sqrt_pos.2 (div_pos hκ hA))
      exact (mul_pos h0 (by exact_mod_cast hl)).ne'
    exact ⟨eq_div_of_mul_eq hν h1, by rw [← h2]; ring⟩

/-- The planar `LmodeTh` is the one of `RecipeKin.layerKin`. -/
private theorem RecipeKin.lmodeTh_eq_layerKin {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (hκ : 0 < κ)
    (hA : 0 < B.Aflat) {N : ℝ} (hN : 0 < N) (l : ℕ) (q : Fin 2) (hθ hω : R2 → ℝ) (t : ℝ) (x : R2) :
    LmodeTh R N l q hθ hω t x = R.layerKin.LmodeTh N l q hθ hω t x := by
  unfold LmodeTh LayerKin.LmodeTh
  rw [(R.coupling_eq_layerKin hκ hA hN l t).1]
  rfl

/-- The planar `LmodeOm` is the one of `RecipeKin.layerKin`. -/
private theorem RecipeKin.lmodeOm_eq_layerKin {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (hκ : 0 < κ)
    (hA : 0 < B.Aflat) {N : ℝ} (hN : 0 < N) (l : ℕ) (q : Fin 2) (hθ hω : R2 → ℝ) (t : ℝ) (x : R2) :
    LmodeOm R N l q hθ hω t x = R.layerKin.LmodeOm N l q hθ hω t x := by
  unfold LmodeOm LayerKin.LmodeOm
  rw [(R.coupling_eq_layerKin hκ hA hN l t).2, show R.layerKin.mu t = 0 from rfl,
      zero_mul, zero_mul, add_zero]
  rfl

/-- For a well formed background the degree 1 Taylor polynomial of the velocity is `x ↦ D t x`. -/
theorem PMU_one_eq_D (B : Background) (hB : B.WellFormed) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2, B.PMU 1 t x = B.D t x :=
  B.PMU_one_apply (continuousOn_D_hasFDerivAt_U B hB).2 (U_apply_zero B hB)

/-- The phase `R.X t` of a planar layer is differentiable. -/
theorem differentiable_X {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (t : ℝ) :
    Differentiable ℝ (R.X t) :=
  R.layerKin.X_differentiable t

/-- The Duhamel integrals of the two envelope amplitudes solve the transport system of the
linearised layer, with the coupling coefficients of the layer and the background strain as velocity.
-/
theorem hasDerivWithinAt_integral_envTh_envOm {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (N : ℝ)
    (h : FirstOrderHyp R N) (l : ℕ) (hl : 1 ≤ l) (hθ hω : ℝ → R2 → ℝ)
    (hhθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ hθ z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    (hhω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ hω z.1 z.2) (Icc B.tIn B.τ ×ˢ univ)) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ ∫ s in B.tIn..τ, envTh R N l (hθ s) (hω s) s τ x)
        (hθ t x + (B.sigma κ * R.a t / (B.nu κ N * l)) *
          (∫ s in B.tIn..t, envOm R N l (hθ s) (hω s) s t x)
          - advect (fun y ↦ B.D t y) (fun y ↦ ∫ s in B.tIn..t, envTh R N l (hθ s) (hω s) s t y) x)
        (Icc B.tIn B.τ) t ∧
      HasDerivWithinAt (fun τ ↦ ∫ s in B.tIn..τ, envOm R N l (hθ s) (hω s) s τ x)
        (hω t x + (B.nu κ N * l * (B.sigma κ * R.b t)) *
          (∫ s in B.tIn..t, envTh R N l (hθ s) (hω s) s t x)
          - advect (fun y ↦ B.D t y) (fun y ↦ ∫ s in B.tIn..t, envOm R N l (hθ s) (hω s) s t y) x)
        (Icc B.tIn B.τ) t := by
  intro t ht x
  obtain ⟨h1, h2⟩ := R.layerKin.hasDerivWithinAt_integral_env N h.toK l hl hθ hω hhθ hhω t ht x
  refine ⟨h1, h2.congr_deriv ?_⟩
  rw [show R.layerKin.mu t = 0 from rfl, zero_mul, add_zero]
  rfl

/-- Lemma 4.3'(i). For coefficients at time `s` that are smooth and vanish on harmonic 0, the
realised temperature and vorticity of the evolved piece `solOp R N s P` solve the linearised layer
equation on the stage: their time derivatives are the sums of `LmodeTh` and `LmodeOm` over the
harmonics. -/
theorem solOp_hasDerivWithinAt {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (N : ℝ)
    (h : FirstOrderHyp R N) (P : Pres2) (s : ℝ) (hs : s ∈ Icc B.tIn B.τ)
    (hsm : ∀ l q, ContDiff ℝ ∞ (P.th.coef l q s) ∧ ContDiff ℝ ∞ (P.om.coef l q s))
    (h0 : ∀ q, P.th.coef 0 q s = 0 ∧ P.om.coef 0 q s = 0) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ Pres2.realTh R.X N (solOp R N s P) τ x)
        (∑ l ∈ Finset.range (max P.th.L P.om.L + 1), ∑ q : Fin 2,
          LmodeTh R N l q ((solOp R N s P).th.g l q t) ((solOp R N s P).om.g l q t) t x)
        (Icc B.tIn B.τ) t ∧
      HasDerivWithinAt (fun τ ↦ Pres2.realOm R.X N (solOp R N s P) τ x)
        (∑ l ∈ Finset.range (max P.th.L P.om.L + 1), ∑ q : Fin 2,
          LmodeOm R N l q ((solOp R N s P).th.g l q t) ((solOp R N s P).om.g l q t) t x)
        (Icc B.tIn B.τ) t := by
  simp only [R.lmodeTh_eq_layerKin h.kappa_pos h.Aflat_pos h.N_pos,
    R.lmodeOm_eq_layerKin h.kappa_pos h.Aflat_pos h.N_pos]
  exact R.layerKin.hasDerivWithinAt_realTh_solOp N h.toK P s hs hsm h0

/-- Lemma 4.3'(ii). For a source `H` jointly smooth on the stage and zero on harmonic 0, the
Duhamel piece `duhamel R N H` solves the linearised layer equation forced by `H`: the time
derivative of its realised temperature is the realised temperature of `H` plus the `LmodeTh` terms,
and likewise for the vorticity. -/
theorem duhamel_hasDerivWithinAt {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (N : ℝ)
    (h : FirstOrderHyp R N) (H : Pres2)
    (hsm : ∀ l q, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.coef l q z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.coef l q z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    (h0 : ∀ q, ∀ s ∈ Icc B.tIn B.τ, H.th.coef 0 q s = 0 ∧ H.om.coef 0 q s = 0) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ Pres2.realTh R.X N (duhamel R N H) τ x)
        (Pres2.realTh R.X N H t x +
          ∑ l ∈ Finset.range (max H.th.L H.om.L + 1), ∑ q : Fin 2,
            LmodeTh R N l q ((duhamel R N H).th.g l q t) ((duhamel R N H).om.g l q t) t x)
        (Icc B.tIn B.τ) t ∧
      HasDerivWithinAt (fun τ ↦ Pres2.realOm R.X N (duhamel R N H) τ x)
        (Pres2.realOm R.X N H t x +
          ∑ l ∈ Finset.range (max H.th.L H.om.L + 1), ∑ q : Fin 2,
            LmodeOm R N l q ((duhamel R N H).th.g l q t) ((duhamel R N H).om.g l q t) t x)
        (Icc B.tIn B.τ) t := by
  simp only [R.lmodeTh_eq_layerKin h.kappa_pos h.Aflat_pos h.N_pos,
    R.lmodeOm_eq_layerKin h.kappa_pos h.Aflat_pos h.N_pos]
  exact R.layerKin.hasDerivWithinAt_realTh_duhamel N h.toK H hsm h0

end Layer
end BoussinesqBlowup
