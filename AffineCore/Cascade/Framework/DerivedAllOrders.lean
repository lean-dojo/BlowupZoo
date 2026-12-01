/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Framework.Ladder.BoundedAllOrders
public import AffineCore.Cascade.Statement.Hypotheses
public import AffineCore.Skeleton.Framework.StageAnalysis.Facets

/-!
# Derived readings bounded with all derivatives

The derived quantities of a layer that enter the cascade hypotheses, the squared covector length
`kap = ‖ζ‖²` and its inverse, the metric `metric` and `metricP` built from `M⁻¹`, the tilted
gradient `gTil`, the vector `eOneTilde` and the top pair `Ytop`, are bounded with all derivatives on
`[t_in m, T_*)` as soon as `M`, `M⁻¹`, `ζ`, `Gbelow`, `Θ` and `Ω` are, with `‖ζ‖` bounded below
(`dao_sb_derived`). With the Lemma S facts the lower bound on `‖ζ‖` comes from the covector window
(`dao_sb_derived_of_facts`).
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore.TimeRegularity

open BoussinesqBlowup Cascade

/-- Transposition as a continuous linear map of `Mat2`. -/
private def daoTransposeL : Mat2 →L[ℝ] Mat2 :=
  { toFun := Mat2.transpose
    map_add' := fun M N ↦ by unfold Mat2.transpose; exact map_add _ M N
    map_smul' := fun c M ↦ by
      unfold Mat2.transpose
      rw [LinearIsometryEquiv.map_smulₛₗ]
      simp
    cont := by
      unfold Mat2.transpose
      exact (ContinuousLinearMap.adjoint : Mat2 ≃ₗᵢ⋆[ℝ] Mat2).continuous }

/-- Transposes keep the class. -/
private theorem dao_transpose {t₁ T : ℝ} {A : ℝ → Mat2} (hA : IsBoundedAllOrders t₁ T A) :
    IsBoundedAllOrders t₁ T (fun t ↦ Mat2.transpose (A t)) :=
  bao_clm_comp daoTransposeL hA

/-- `‖f‖²` is in the class. -/
private theorem dao_normSq {t₁ T : ℝ} {f : ℝ → R2} (hf : IsBoundedAllOrders t₁ T f) :
    IsBoundedAllOrders t₁ T (fun t ↦ ‖f t‖ ^ 2) :=
  bao_congr (fun t _ ↦ (real_inner_self_eq_norm_sq (f t)).symm) (bao_inner hf hf)

/-- `‖f‖^(-2)` is in the class when `‖f‖ ≥ r > 0`. -/
private theorem dao_normSq_inv {t₁ T : ℝ} {f : ℝ → R2} (hf : IsBoundedAllOrders t₁ T f) {r : ℝ}
    (hr : 0 < r)
    (hfr : ∀ t ∈ Ico t₁ T, r ≤ ‖f t‖) : IsBoundedAllOrders t₁ T (fun t ↦ (‖f t‖ ^ 2)⁻¹) :=
  bao_inv (dao_normSq hf) (pow_pos hr 2) fun t ht ↦
    pow_le_pow_left₀ hr.le (hfr t ht) 2

/-- The metric `metricC (M⁻¹)` is in the class. -/
private theorem dao_metricC {t₁ T : ℝ} {Minv : ℝ → Mat2} (h : IsBoundedAllOrders t₁ T Minv) :
    IsBoundedAllOrders t₁ T (fun t ↦ TwoScale.metricC (Minv t)) := by
  unfold TwoScale.metricC
  exact bao_mat_comp h (dao_transpose h)

/-- The metric applied to a fixed vector is in the class. -/
private theorem dao_metricC_apply {t₁ T : ℝ} {Minv : ℝ → Mat2} (h : IsBoundedAllOrders t₁ T Minv)
    (p : R2) :
    IsBoundedAllOrders t₁ T (fun t ↦ TwoScale.metricC (Minv t) p) :=
  bao_mat_apply (dao_metricC h) (bao_const p t₁ T)

/-- The tilted gradient `gTilde M G` is in the class. -/
private theorem dao_gTilde {t₁ T : ℝ} {M : ℝ → Mat2} {G : ℝ → R2} (hM : IsBoundedAllOrders t₁ T M)
    (hG : IsBoundedAllOrders t₁ T G) :
    IsBoundedAllOrders t₁ T (fun t ↦ TwoScale.gTilde (M t) (G t)) := by
  unfold TwoScale.gTilde
  exact bao_mat_apply (dao_transpose hM) hG

/-- Each `eTilde (M⁻¹) i` is in the class. -/
private theorem dao_eTilde {t₁ T : ℝ} {Minv : ℝ → Mat2} (h : IsBoundedAllOrders t₁ T Minv)
    (i : Fin 2) :
    IsBoundedAllOrders t₁ T (fun t ↦ TwoScale.eTilde (Minv t) i) := by
  unfold TwoScale.eTilde
  exact bao_mat_apply h (bao_const _ t₁ T)

/-- The top pair `Θ e_0 + c Ω e_1` is in the class. -/
private theorem dao_topPair {t₁ T : ℝ} {Θ Ω : ℝ → ℝ} (hΘ : IsBoundedAllOrders t₁ T Θ)
    (hΩ : IsBoundedAllOrders t₁ T Ω) (c : ℝ) :
    IsBoundedAllOrders t₁ T
      (fun t ↦ Θ t • (BoussinesqBlowup.e 0 : R2) + (c * Ω t) • (BoussinesqBlowup.e 1 : R2)) :=
  bao_add (bao_smul hΘ (bao_const _ t₁ T)) (bao_smul (bao_const_mul c hΩ) (bao_const _ t₁ T))

open SkeletonReadout

/-- `kap = ‖ζ_m‖²` is in the class. -/
private theorem dao_kap {S : SkeletonReadout} {m : ℕ}
    (hζ : IsBoundedAllOrders (S.tIn m) S.Tstar (S.zeta m)) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (kap S m) := dao_normSq hζ

/-- `1 / kap` is in the class when `‖ζ_m‖ ≥ r > 0`. -/
private theorem dao_kapInv {S : SkeletonReadout} {m : ℕ}
    (hζ : IsBoundedAllOrders (S.tIn m) S.Tstar (S.zeta m))
    {r : ℝ} (hr : 0 < r) (hζr : ∀ t ∈ S.Iwin m, r ≤ ‖S.zeta m t‖) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (fun t ↦ (kap S m t)⁻¹) := dao_normSq_inv hζ hr hζr

/-- The metric of layer `m` is in the class. -/
private theorem dao_metric {S : SkeletonReadout} {m : ℕ}
    (hMinv : IsBoundedAllOrders (S.tIn m) S.Tstar (S.Minv m)) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (metric S m) := dao_metricC hMinv

/-- The metric of layer `m` applied to `p_m` is in the class. -/
private theorem dao_metricP {S : SkeletonReadout} {m : ℕ}
    (hMinv : IsBoundedAllOrders (S.tIn m) S.Tstar (S.Minv m)) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (metricP S m) := dao_metricC_apply hMinv (S.p m)

/-- The tilted gradient of layer `m` is in the class. -/
private theorem dao_gTil {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (hM : IsBoundedAllOrders (S.tIn m) S.Tstar (S.M m))
    (hG : IsBoundedAllOrders (S.tIn m) S.Tstar (S.Gbelow P N1 k m)) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (gTil P N1 k S m) := dao_gTilde hM hG

/-- `eOneTilde` of layer `m` is in the class. -/
private theorem dao_eOneTilde {S : SkeletonReadout} {m : ℕ}
    (hMinv : IsBoundedAllOrders (S.tIn m) S.Tstar (S.Minv m)) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (eOneTilde S m) := dao_eTilde hMinv 0

/-- The top pair `Ytop` of layer `m` is in the class. -/
private theorem dao_Ytop {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout} {m : ℕ}
    (hΘ : IsBoundedAllOrders (S.tIn m) S.Tstar (S.Theta m))
    (hΩ : IsBoundedAllOrders (S.tIn m) S.Tstar (S.Omega m)) :
    IsBoundedAllOrders (S.tIn m) S.Tstar (S.Ytop P N1 m) := by
  refine bao_congr (fun t _ ↦ ?_) (dao_topPair hΘ hΩ (S.sigma (m - 1) / N P N1 m))
  show S.Ytop P N1 m t = _
  unfold SkeletonReadout.Ytop SkeletonReadout.OmegaHat
  congr 1
  rw [div_mul_eq_mul_div, mul_comm]

/-- All derived quantities of layer `m` are smooth and bounded on its window, from `M`, `M⁻¹`, `ζ`,
`G_below`, `Θ`, `Ω` and a lower bound on `‖ζ‖`. -/
private theorem dao_sb_derived {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (hM : SmoothBoundedOn S m (S.M m)) (hMinv : SmoothBoundedOn S m (S.Minv m))
    (hζ : SmoothBoundedOn S m (S.zeta m)) (hG : SmoothBoundedOn S m (S.Gbelow P N1 k m))
    (hΘ : SmoothBoundedOn S m (S.Theta m)) (hΩ : SmoothBoundedOn S m (S.Omega m))
    {r : ℝ} (hr : 0 < r) (hlow : ∀ t ∈ S.Iwin m, r ≤ ‖S.zeta m t‖) :
    SmoothBoundedOn S m (kap S m) ∧ SmoothBoundedOn S m (fun t ↦ (kap S m t)⁻¹) ∧
      SmoothBoundedOn S m (metric S m) ∧ SmoothBoundedOn S m (metricP S m) ∧
      SmoothBoundedOn S m (gTil P N1 k S m) ∧ SmoothBoundedOn S m (eOneTilde S m) ∧
      SmoothBoundedOn S m (S.Ytop P N1 m) :=
  ⟨dao_kap hζ, dao_kapInv hζ hr hlow, dao_metric hMinv, dao_metricP hMinv, dao_gTil hM hG,
    dao_eOneTilde hMinv, dao_Ytop hΘ hΩ⟩

/-- `dao_sb_derived` with the lower bound on `‖ζ‖` taken from the covector window of the Lemma S
facts. -/
theorem dao_sb_derived_of_facts {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (hm : 1 ≤ m) (hV : W.Valid)
    (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (hM : SmoothBoundedOn S m (S.M m))
    (hMinv : SmoothBoundedOn S m (S.Minv m)) (hζ : SmoothBoundedOn S m (S.zeta m))
    (hG : SmoothBoundedOn S m (S.Gbelow P N1 k m)) (hΘ : SmoothBoundedOn S m (S.Theta m))
    (hΩ : SmoothBoundedOn S m (S.Omega m)) :
    SmoothBoundedOn S m (kap S m) ∧ SmoothBoundedOn S m (fun t ↦ (kap S m t)⁻¹) ∧
      SmoothBoundedOn S m (metric S m) ∧ SmoothBoundedOn S m (metricP S m) ∧
      SmoothBoundedOn S m (gTil P N1 k S m) ∧ SmoothBoundedOn S m (eOneTilde S m) ∧
      SmoothBoundedOn S m (S.Ytop P N1 m) :=
  dao_sb_derived hM hMinv hζ hG hΘ hΩ hV.zetaLo_pos fun _ ht ↦ (hS.zeta_window hm ht).1

end AffineCore.TimeRegularity

end
