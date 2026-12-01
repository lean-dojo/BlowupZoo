/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Energy.Metric.EnergyEvolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import PDE.Analysis.Evolution.Time.GronwallInterior
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Squared metric stability

For a transport-pressure-heat equation the squared metric energy `⟪K e, e⟫` satisfies a
linear differential inequality with a viscosity-sized source. The bound is proved for the
squared energy, so it holds where the energy vanishes, and it integrates to linear growth on a
finite interval.

## Main results

* `metric_derivative_bound`, `linear_growth_bound`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.SquaredMetricStability

open MeasureTheory Set InnerProductSpace Real Euler.MetricEnergyEvolution
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A transport-pressure-heat equation bounds the derivative of the squared metric energy. -/
theorem metric_derivative_bound (K : ℝ → H →L[ℝ] H) (e : ℝ → H)
    (t ν c β h L ε M : ℝ) (K' : H →L[ℝ] H) (e' transport pressure forcing lap : H)
    (hc : 0 < c) (hν : 0 ≤ ν) (hβ : 0 ≤ β) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hK : HasDerivAt K K' t) (he : HasDerivAt e e' t)
    (hsym : ∀ v w, ⟪K t v, w⟫_ℝ = ⟪v, K t w⟫_ℝ)
    (hcoer : c ^ 2 * ‖e t‖ ^ 2 ≤ ⟪K t (e t), e t⟫_ℝ)
    (heq : e' + transport + pressure = forcing + ν • lap)
    (hp : ⟪K t (e t), pressure⟫_ℝ = 0)
    (ht : |⟪K t (e t), transport⟫_ℝ| ≤ β * ‖e t‖ ^ 2)
    (hlap : ⟪K t (e t), lap⟫_ℝ ≤ h * ‖e t‖ ^ 2)
    (hf : ‖forcing‖ ≤ L * ‖e t‖ + ε * M) :
    deriv (fun s ↦ ⟪K s (e s),e s⟫_ℝ) t ≤
      ((‖K'‖+2*β+2*ν*h+2*‖K t‖*L+1)/c^2)*⟪K t (e t),e t⟫_ℝ+
        (‖K t‖*M)^2*ε^2 := by
  have hd :=
      metric_energy_evolution K e t K' e' transport pressure (forcing + ν • lap) hK he hsym heq hp
  rw [hd.deriv]
  have hb := energy_derivative_bound (K t) K' (e t) transport forcing β ht
  have hheat := mul_le_mul_of_nonneg_left hlap (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν)
  have hforce := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2*‖K t‖*‖e t‖)
  have hy := sq_nonneg (‖e t‖-‖K t‖*M*ε)
  have hraw : ⟪K' (e t),e t⟫_ℝ+2*⟪K t (e t),forcing+ν • lap⟫_ℝ-2*⟪K t (e t),transport⟫_ℝ ≤
      (‖K'‖+2*β+2*ν*h+2*‖K t‖*L+1)*‖e t‖^2+(‖K t‖*M)^2*ε^2 := by
    rw [inner_add_right,real_inner_smul_right]
    nlinarith
  have hn : ‖e t‖ ^ 2 ≤ ⟪K t (e t), e t⟫_ℝ / c ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by nlinarith [hcoer])
  have ha : 0 ≤ ‖K'‖+2*β+2*ν*h+2*‖K t‖*L+1 := by positivity
  calc
    _ ≤ (‖K'‖+2*β+2*ν*h+2*‖K t‖*L+1)*‖e t‖^2+(‖K t‖*M)^2*ε^2 := hraw
    _ ≤ (‖K'‖+2*β+2*ν*h+2*‖K t‖*L+1)*(⟪K t (e t),e t⟫_ℝ/c^2)+(‖K t‖*M)^2*ε^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hn ha) le_rfl
    _ = _ := by ring

/-- A differential inequality `E' ≤ A E + B` on `(0, T)` with `E 0 ≤ 0` gives
`E t ≤ B T exp (A T)` on `[0, T]`. -/
theorem linear_growth_bound (E E' : ℝ → ℝ) (A B T : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hcont : ContinuousOn E (Icc 0 T)) (hzero : E 0 ≤ 0)
    (hder : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, E' t ≤ A * E t + B) :
    ∀ t ∈ Icc 0 T, E t ≤ B*T*exp (A*T) := by
  let F := fun t : ℝ ↦ E t + B * (T - t)
  have hFd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (E' t - B) t := by
    convert! (hder t ht).add (((hasDerivAt_id t).const_sub T).const_mul B) using 1
    simp [sub_eq_add_neg]
  have hbound := PDE.Analysis.Evolution.le_gronwallBound_of_deriv_le_interior
    (e := F) (δ := B * T) (K := A) (ε := 0)
    (hcont.add (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn)
    (fun t ht ↦ (hFd t ht).differentiableAt)
    (by simpa [F] using hzero)
    (fun t ht ↦ by
      rw [(hFd t ht).deriv]
      have hAB := mul_nonneg hA (mul_nonneg hB (sub_nonneg.mpr ht.2.le))
      dsimp [F]
      nlinarith [hineq t ht])
  intro t ht
  have hEF : E t ≤ F t := le_add_of_nonneg_right (mul_nonneg hB (sub_nonneg.mpr ht.2))
  apply hEF.trans ((hbound t ht).trans ?_)
  simp only [gronwallBound_ε0, sub_zero]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hA)) (mul_nonneg hB hT)

end Euler.SquaredMetricStability
