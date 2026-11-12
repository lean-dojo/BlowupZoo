/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Limits.PathInterpolation

/-!
# Strong convergence below the top order

The vanishing-viscosity limit in §3.6 has uniform bounds in every `L^∞_t H^j` and convergence only
in a weaker norm. That convergence upgrades to strong convergence. If a sequence of Sobolev paths is
uniformly bounded at order `q` and Cauchy in `L²` uniformly in time, then every derivative
coordinate below order `q` is Cauchy, by the interpolation inequality of
`Euler.Analysis.Sobolev.Limits.PathInterpolation`. A Sobolev path is determined by its finitely many
coordinate paths with the same uniform norm, so the sequence is Cauchy at every strictly lower order
and converges by completeness.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevCauchyInterpolation

open Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.SobolevPathInterpolation
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every derivative coordinate below the top uniformly bounded order is a Cauchy path. -/
private theorem wordPath_cauchy_of_value {s : ℕ} (T M : ℝ) (hM : 0 ≤ M)
    (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period s)) (hu : ∀ k, ‖u k‖ ≤ M)
    (h0 :
      CauchySeq (fun k ↦ (valueOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k))) :
    ∀ (n : ℕ) (hn : n < s) (w : Fin n → Fin 4),
      CauchySeq (fun k ↦ wordPathOperator period hn.le w T (u k)) := by
  intro n
  induction n with
  | zero =>
    intro hn w
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    subst w
    exact h0
  | succ n ih =>
    intro hn w
    have h := cauchySeq_wordPathOperator_cons period
        (by omega : n+2 ≤ s) (Fin.tail w) (w 0) T M hM u hu
      (ih (by omega) (Fin.tail w))
    simpa only [Fin.cons_self_tail] using h

/-- The complete Sobolev time path expressed by its finitely many coordinate paths. -/
def pathCoordinates (q : ℕ) (T : ℝ) :
    C(Icc (0 : ℝ) T,SobolevSpace period q) →L[ℝ]
      (SobolevWord q → C(Icc (0 : ℝ) T,LiftL2 period)) :=
  ContinuousLinearMap.pi (fun w ↦ wordPathOperator period (Nat.le_of_lt_succ w.1.isLt) w.2 T)

/-- The finite-coordinate path map preserves the full uniform Sobolev norm. -/
private theorem pathCoordinates_norm (q : ℕ) (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    ‖pathCoordinates period q T u‖ = ‖u‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
    intro w
    apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
    intro t
    exact (word_norm_le period (u t) w).trans (u.norm_coe_le_norm t)
  · apply (ContinuousMap.norm_le u (norm_nonneg (pathCoordinates period q T u))).mpr
    intro t
    change ‖(u t).val‖ ≤ _
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (pathCoordinates period q T u))).mpr
    intro w
    exact ((pathCoordinates period q T u w).norm_coe_le_norm t).trans
      (norm_le_pi_norm (pathCoordinates period q T u) w)

/-- Cauchy control of every coordinate path gives Cauchy control in the complete Sobolev path
space. -/
private theorem path_cauchy_of_coordinates (q : ℕ) (T : ℝ)
    (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period q))
    (hu : ∀ w : SobolevWord q, CauchySeq (fun k ↦ pathCoordinates period q T (u k) w)) :
    CauchySeq u := by
  have hi : Isometry (pathCoordinates period q T) :=
    AddMonoidHomClass.isometry_of_norm _ (pathCoordinates_norm period q T)
  have hc : CauchySeq (fun k ↦ pathCoordinates period q T (u k)) := by
    unfold CauchySeq
    apply (cauchy_pi_iff' (fun _ : SobolevWord q ↦ C(Icc (0 : ℝ) T,LiftL2 period))).mpr
    intro w
    simpa only [CauchySeq,Filter.map_map,Function.comp_def] using hu w
  have h := hi.isUniformInducing.cauchy_map_iff (F := Filter.map u Filter.atTop)
  apply h.mp
  simpa only [CauchySeq,Filter.map_map,Function.comp_def] using hc

/-- A uniformly bounded Sobolev sequence that is Cauchy in `L²` is Cauchy at every strictly
lower Sobolev order, uniformly in time. -/
theorem cauchy_restrict_of_value {s q : ℕ} (hq : q < s) (T M : ℝ) (hM : 0 ≤ M)
    (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period s)) (hu : ∀ k, ‖u k‖ ≤ M)
    (h0 :
      CauchySeq (fun k ↦ (valueOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k))) :
    CauchySeq
      (fun k ↦ (restrictOperator period hq.le).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k)) := by
  apply path_cauchy_of_coordinates period q T
  intro w
  exact wordPath_cauchy_of_value period T M hM u hu h0 w.1.val
    ((Nat.le_of_lt_succ w.1.isLt).trans_lt hq) w.2

/-- Completeness produces the strong lower-order Sobolev limit from those bounds. -/
theorem exists_limit_restrict_of_value {s q : ℕ} (hq : q < s) (T M : ℝ) (hM : 0 ≤ M)
    (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period s)) (hu : ∀ k, ‖u k‖ ≤ M)
    (h0 :
      CauchySeq (fun k ↦ (valueOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k))) :
    ∃ v : C(Icc (0 : ℝ) T,SobolevSpace period q),
      Filter.Tendsto
        (fun k ↦ (restrictOperator period hq.le).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k))
        Filter.atTop (𝓝 v) :=
  cauchySeq_tendsto_of_complete (cauchy_restrict_of_value period hq T M hM u hu h0)

end Euler.SobolevCauchyInterpolation
