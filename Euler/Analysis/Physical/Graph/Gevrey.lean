/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import Euler.Analysis.Cylinder.Graph.Gevrey
public import Euler.Analysis.Physical.L2Scaling
public import Euler.Analysis.Smooth.L2.Gevrey

/-!
# Physical fields from periodic lifted fields

A field `f` on the lifted space `ℝ³ × ℝ`, periodic in the angle with period `P`, becomes a physical
field on `ℝ³` in three steps: restriction to the oscillating graph `x ↦ (x, k m·x)`, a linear
projection `L` with `‖L‖ ≤ 1`, and the dilation `x ↦ ℓ·(·)(x/ℓ)`. So `physicalField` is
`x ↦ ℓ·L(f(x/ℓ, k m·x/ℓ))`. If the jets of `f` have L² bounds `C Rⁿ (n!)²` on one period, the
physical field has Gevrey jet bound with amplitude `√(2/P + 2P)·C·(1+R)` and radius
`ℓ⁻¹·4R·(1 + |k|‖m‖)`, and sup bounds pass in the same way. A contracting linear map and a dilation
with `ℓ ≤ 1` each keep the amplitude and multiply the radius by at most `ℓ⁻¹`. These are the graph
restriction `T_k f(y) = f(y, k m₀ · y)` and the physical rescaling `ℓ g(·/ℓ)` used in §3.8 of the
paper.

## Main definitions

* `scaleField`: the dilation `x ↦ ℓ·A(x/ℓ)` of a smooth L² field
* `Euler.PhysicalGraphGevrey.graphField`: the restriction `f ∘ graphMap k m` of the lifted field to
  the oscillating graph
* `Euler.PhysicalGraphGevrey.physicalField`: the physical field `x ↦ ℓ·L(f(x/ℓ, k m·x/ℓ))`

## Main results

* `HasJetBound.map_contracting`: a linear map with `‖L‖ ≤ 1` keeps a jet bound
* `HasJetBound.scale`: for `ℓ ≤ 1`, dilation turns a jet bound with radius `R` into one with radius
  `ℓ⁻¹R`
* `scale_sup_bound`: for `ℓ ≤ 1`, dilation turns a sup bound `B Rⁿ (n!)²` into `B (ℓ⁻¹R)ⁿ (n!)²`
* `Euler.PhysicalGraphGevrey.physicalField_bound`: for `ℓ ≤ 1` and `‖L‖ ≤ 1`, the physical field has
  jet bound with amplitude `√(2/P + 2P)·C·(1+R)` and radius `ℓ⁻¹·4R(1 + |k|‖m‖)`
* `Euler.PhysicalGraphGevrey.physicalField_sup_bound`: if the derivatives of `f` are at most
  `B Sⁿ (n!)²`, those of the physical field are at most `B (ℓ⁻¹S(1 + |k|‖m‖))ⁿ (n!)²`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory Filter Euler.PhysicalL2Scaling
open scoped ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Applying a linear map `L` multiplies the L² norm of each jet by at most `‖L‖`. -/
theorem norm_jetLp_map_le (L : V →L[ℝ] W) (A : SmoothL2Field V) (n : ℕ) :
    ‖(mapField L A).jetLp n‖ ≤ ‖L‖*‖A.jetLp n‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(mapField L A).jetLp_ae n,A.jetLp_ae n] with x hx hy
  rw [hx,hy]
  exact L.norm_iteratedFDeriv_comp_left A.smooth.contDiffAt (by simp)

/-- A linear map with `‖L‖ ≤ 1` keeps a jet bound. -/
private theorem HasJetBound.map_contracting {A : SmoothL2Field V} {C R : ℝ}
    (h : A.HasJetBound C R) (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) :
    (mapField L A).HasJetBound C R := by
  intro n
  exact (norm_jetLp_map_le L A n).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
    (by simpa only [one_mul] using h n))

/-- The dilation `x ↦ ℓ·A(x/ℓ)` of a smooth L² field. -/
@[expose] def scaleField (ell : ℝ) (hell : 0 < ell) (A : SmoothL2Field V) : SmoothL2Field V where
  field := scale ell A.field
  smooth := scale_contDiff ell A.field A.smooth
  integrable n := scale_jet_memLp ell hell A.field A.smooth n (A.integrable n)

/-- The dilated field at `x` is `ℓ A(x / ℓ)`. -/
@[simp] theorem scaleField_apply (ell : ℝ) (hell : 0 < ell) (A : SmoothL2Field V) (x : ℝ^3) :
    (scaleField ell hell A).field x = ell • A.field (ell⁻¹ • x) := by rfl

/-- For `ℓ ≤ 1`, dilation multiplies the L² norm of the `n`-jet by at most `ℓ⁻ⁿ`. -/
theorem norm_jetLp_scale_le (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (A : SmoothL2Field V) (n : ℕ) :
    ‖(scaleField ell hell A).jetLp n‖ ≤ (ell⁻¹)^n*‖A.jetLp n‖ := by
  simp only [norm_jetLp, toReal_eLpNorm]
  exact lpNorm_scale_jet_le ell hell hell1 A.field A.smooth n (A.integrable n)

/-- For `ℓ ≤ 1`, dilation turns a jet bound with radius `R` into one with radius `ℓ⁻¹R`. -/
theorem HasJetBound.scale {A : SmoothL2Field V} {C R : ℝ}
    (h : A.HasJetBound C R) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1) :
    (scaleField ell hell A).HasJetBound C (ell⁻¹*R) := by
  intro n
  exact (norm_jetLp_scale_le ell hell hell1 A n).trans
    ((mul_le_mul_of_nonneg_left (h n) (pow_nonneg (inv_nonneg.mpr hell.le) n)).trans_eq
      (by rw [mul_pow]; ring))

/-- For `ℓ ≤ 1`, dilation turns a sup bound `B Rⁿ (n!)²` into `B (ℓ⁻¹R)ⁿ (n!)²`. -/
private theorem scale_sup_bound (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (f : ℝ^3 → V) (hf : ContDiff ℝ ∞ f) (B R : ℝ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ B * R ^ n * (n.factorial : ℝ) ^ 2)
    (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (scale ell f) x‖ ≤ B*(ell⁻¹*R)^n*(n.factorial : ℝ)^2 := by
  rw [iteratedFDeriv_scale ell f hf,norm_smul,Real.norm_of_nonneg
      (by positivity : 0 ≤ ell*(ell⁻¹)^n)]
  have hscale : ell*(ell⁻¹)^n ≤ (ell⁻¹)^n := by cas
  calc
    _ ≤ (ell⁻¹)^n*‖iteratedFDeriv ℝ n f (ell⁻¹ • x)‖ :=
      mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
    _ ≤ (ell⁻¹)^n*(B*R^n*(n.factorial : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (hb n _) (pow_nonneg (inv_nonneg.mpr hell.le) n)
    _ = _ := by rw [mul_pow]; ring

end EulerLpTranslation.SmoothL2Field

namespace Euler.PhysicalGraphGevrey

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderCoverDescent
  Euler.GraphPullback Euler.CylinderGraphGevrey EulerLpTranslation EulerLpTranslation.SmoothL2Field
open scoped ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (P : ℝ) [Fact (0 < P)] (f : LiftTangent → V)
  (hperiod : ∀ (c : AddSubgroup.zmultiples P) z, f (z.1, (c : ℝ) + z.2) = f z)
  (hf : ContDiff ℝ ∞ f) (k : ℝ) (m : ℝ^3) (C R : ℝ)
  (hLp : ∀ n, MemLp (fun q ↦ jetSeries P f q n) 2 (liftMeasure P))
  (hn : ∀ n, (eLpNorm (fun q ↦ jetSeries P f q n) 2 (liftMeasure P)).toReal ≤
    C * R ^ n * (n.factorial : ℝ) ^ 2)

/-- The restriction `f ∘ graphMap k m` of the lifted field to the oscillating graph. -/
@[expose] def graphField : SmoothL2Field V where
  field := f ∘ graphMap k m
  smooth := hf.comp (graphMap k m).contDiff
  integrable n := (graph_Lp_bound P f hperiod hf k m C R hLp hn n).1

/-- The graph restriction has jet bound with amplitude `√(2/P + 2P)·C·(1+R)` and radius
`4R(1 + |k|‖m‖)`. -/
private theorem graphField_bound :
    (graphField P f hperiod hf k m C R hLp hn).HasJetBound
      (Real.sqrt (2/P+2*P)*C*(1+R)) (4*R*graphFactor k m) := by
  intro n
  rw [norm_jetLp]
  exact (graph_Lp_bound P f hperiod hf k m C R hLp hn n).2

/-- The physical field `x ↦ ℓ·L(f(x/ℓ, k m·x/ℓ))`. -/
@[expose] def physicalField (ell : ℝ) (hell : 0 < ell) (L : V →L[ℝ] W) : SmoothL2Field W :=
  scaleField ell hell (mapField L (graphField P f hperiod hf k m C R hLp hn))

/-- The physical field at `x` is `ℓ L(f(graphMap k m (x / ℓ)))`. -/
@[simp] theorem physicalField_apply (ell : ℝ) (hell : 0 < ell) (L : V →L[ℝ] W) (x : ℝ^3) :
    (physicalField P f hperiod hf k m C R hLp hn ell hell L).field x =
      ell • L (f (graphMap k m (ell⁻¹ • x))) := by rfl

/-- For `ℓ ≤ 1` and `‖L‖ ≤ 1`, the physical field has jet bound with amplitude
`√(2/P + 2P)·C·(1+R)` and radius `ℓ⁻¹·4R(1 + |k|‖m‖)`. -/
theorem physicalField_bound (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) :
    (physicalField P f hperiod hf k m C R hLp hn ell hell L).HasJetBound
      (Real.sqrt (2/P+2*P)*C*(1+R)) (ell⁻¹*(4*R*graphFactor k m)) :=
  ((graphField_bound P f hperiod hf k m C R hLp hn).map_contracting L hL).scale
    ell hell hell1

/-- If the derivatives of `f` are at most `B Sⁿ (n!)²`, those of the physical field are at most
`B (ℓ⁻¹S(1 + |k|‖m‖))ⁿ (n!)²`. -/
theorem physicalField_sup_bound (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) (B S : ℝ)
    (hb : ∀ n z, ‖iteratedFDeriv ℝ n f z‖ ≤ B * S ^ n * (n.factorial : ℝ) ^ 2)
    (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (physicalField P f hperiod hf k m C R hLp hn ell hell L).field x‖ ≤
      B*(ell⁻¹*(S*graphFactor k m))^n*(n.factorial : ℝ)^2 := by
  apply scale_sup_bound ell hell hell1 (L ∘ (f ∘ graphMap k m))
    (L.contDiff.comp (hf.comp (graphMap k m).contDiff)) B (S*graphFactor k m)
  intro j y
  have hp := L.norm_iteratedFDeriv_comp_left ((hf.comp (graphMap k m).contDiff).contDiffAt (x := y))
    (by simp : (j : WithTop ℕ∞) ≤ ∞)
  exact hp.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
    (by simpa only [one_mul] using graph_sup_bound f hf k m B S hb j y))

end Euler.PhysicalGraphGevrey
