/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.Embedding
import NavierStokes.R3.H3.Approximation.Basic

/-!
# Sobolev embedding for weak H³ fields

The supremum estimate `‖f(x)‖² ≤ 8 E(f)` extends to a field known only through weak jets
`df`, `ddf`, `dddf` with a smooth compactly supported `L²` approximation. Each approximant
satisfies the estimate, its energies converge, and a subsequence converges almost
everywhere; continuity of `f` then gives the bound at every point. No classical
derivatives of the limit are used.

## Main definitions

* `weakH3Energy`, `weakH3Norm`: the `H³` energy and norm computed from weak jets.

## Main results

* `norm_sq_le_weakH3Energy`: `‖f(x)‖² ≤ 8 E(f)` for continuous weak `H³` fields.
* `norm_le_weakH3Norm`: `‖f(x)‖ ≤ 3 ‖f‖_{H³}`.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics
  140, Academic Press, New York, 2003, [Zbl 1098.46001](https://zbmath.org/?q=an:1098.46001).
  The Sobolev imbedding theorem.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators

namespace NavierStokesR3.H3Embedding

open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open H3Comparison

/-- The `H³` energy of a field computed from its weak jets: the mixed energies plus all
second and third order jet energies. -/
def weakH3Energy (f : ℝ^3 → ℝ^3) (df : Fin 3 → ℝ^3 → ℝ^3)
    (ddf : Fin 3 → Fin 3 → ℝ^3 → ℝ^3)
    (dddf : Fin 3 → Fin 3 → Fin 3 → ℝ^3 → ℝ^3) : ℝ :=
  squareEnergy f + squareEnergy (df 0) + squareEnergy (df 1) + squareEnergy (df 2) +
    squareEnergy (ddf 1 0) + squareEnergy (ddf 2 0) + squareEnergy (ddf 2 1) +
    squareEnergy (dddf 2 1 0) + (∑ i, ∑ j, squareEnergy (ddf i j)) +
    (∑ i, ∑ j, ∑ k, squareEnergy (dddf i j k))

/-- The square root of `weakH3Energy`. -/
def weakH3Norm (f : ℝ^3 → ℝ^3) (df : Fin 3 → ℝ^3 → ℝ^3)
    (ddf : Fin 3 → Fin 3 → ℝ^3 → ℝ^3)
    (dddf : Fin 3 → Fin 3 → Fin 3 → ℝ^3 → ℝ^3) : ℝ :=
  Real.sqrt (weakH3Energy f df ddf dddf)

/-- The squared `L²` energy is the squared norm of the `Lp` element. -/
theorem squareEnergy_eq_norm_toLp {f : ℝ^3 → ℝ^3} (hf : MemLp f 2 volume) :
    squareEnergy f = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- The Sobolev bound `‖f(x)‖² ≤ 8 E(f)` for a continuous weak `H³` field. -/
private theorem norm_sq_le_weakH3Energy {f : ℝ^3 → ℝ^3} {df : Fin 3 → ℝ^3 → ℝ^3}
    {ddf : Fin 3 → Fin 3 → ℝ^3 → ℝ^3}
    {dddf : Fin 3 → Fin 3 → Fin 3 → ℝ^3 → ℝ^3}
    (h : H3Approximation f df ddf dddf) (hf : Continuous f) (x : ℝ^3) :
    ‖f x‖ ^ 2 ≤ 8 * weakH3Energy f df ddf dddf := by
  -- Convergence in `L²` gives convergence of the squared energies.
  have hconv {g : ℕ → ℝ^3 → ℝ^3} {g₀ : ℝ^3 → ℝ^3} (hg : ∀ n, MemLp (g n) 2 volume)
      (hg₀ : MemLp g₀ 2 volume)
      (ht : Tendsto (fun n ↦ (hg n).toLp (g n)) atTop (𝓝 (hg₀.toLp g₀))) :
      Tendsto (fun n ↦ squareEnergy (g n)) atTop (𝓝 (squareEnergy g₀)) := by
    simpa only [squareEnergy_eq_norm_toLp hg₀, squareEnergy_eq_norm_toLp (hg _)] using
      ht.norm.pow 2
  -- The `H³` energies of the approximants converge to the weak energy.
  have hen : Tendsto (fun n ↦ derivativeH3Energy (h.approx n)) atTop
      (𝓝 (weakH3Energy f df ddf dddf)) := by
    have h0 := hconv h.approx_memLp h.memLp h.tendsto
    have h1 (i) := hconv (fun n ↦ h.approx_memLp n [i]) (h.derivative_memLp i)
      (h.derivative_tendsto i)
    have h2 (i j) := hconv (fun n ↦ h.approx_memLp n [j, i]) (h.second_memLp i j)
      (h.second_tendsto i j)
    have h3 (i j k) := hconv (fun n ↦ h.approx_memLp n [k, j, i]) (h.third_memLp i j k)
      (h.third_tendsto i j k)
    apply ((((((((h0.add (h1 0)).add (h1 1)).add (h1 2)).add (h2 1 0)).add
      (h2 2 0)).add (h2 2 1)).add (h3 2 1 0)).add ?_).add ?_
    · exact tendsto_finsetSum _ (fun i _ ↦ tendsto_finsetSum _ (fun j _ ↦ h2 i j))
    · exact tendsto_finsetSum _ (fun i _ ↦ tendsto_finsetSum _ (fun j _ ↦
        tendsto_finsetSum _ (fun k _ ↦ h3 i j k)))
  have hsq {g : ℝ^3 → ℝ^3} (hg : MemLp g 2 volume) : Integrable (fun x ↦ ‖g x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hfin (n : ℕ) : HasFiniteH3 (h.approx n) :=
    ⟨hsq (h.approx_memLp n), fun i ↦ hsq (h.approx_memLp n [i]),
      fun i j ↦ hsq (h.approx_memLp n [j, i]), fun i j k ↦ hsq (h.approx_memLp n [k, j, i])⟩
  -- A subsequence converges almost everywhere, so the bound holds almost everywhere.
  have hae : ∀ᵐ x ∂volume, ‖f x‖ ^ 2 ≤ 8 * weakH3Energy f df ddf dddf := by
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h.tendsto).exists_seq_tendsto_ae
    have ha : ∀ᵐ x ∂volume, ∀ n, (h.approx_memLp (ns n)).toLp (h.approx (ns n)) x =
        h.approx (ns n) x :=
      ae_all_iff.2 (fun n ↦ (h.approx_memLp (ns n)).coeFn_toLp)
    filter_upwards [hae, ha, h.memLp.coeFn_toLp] with x hx hax hfx
    have ht : Tendsto (fun n ↦ h.approx (ns n) x) atTop (𝓝 (f x)) := by
      simpa only [hax, hfx] using hx
    exact le_of_tendsto_of_tendsto (ht.norm.pow 2)
      (tendsto_const_nhds.mul (hen.comp hns.tendsto_atTop))
      (Filter.Eventually.of_forall (fun n ↦
        norm_sq_le_eight_derivativeH3Energy (h.smooth (ns n)) (hfin (ns n)) x))
  -- Continuity of `f` upgrades the almost everywhere bound to every point.
  have hc : IsClosed {x | ‖f x‖ ^ 2 ≤ 8 * weakH3Energy f df ddf dddf} :=
    isClosed_le (hf.norm.pow 2) continuous_const
  have heq := hc.ae_eq_univ_iff_eq.mp (show
      {x | ‖f x‖ ^ 2 ≤ 8 * weakH3Energy f df ddf dddf} =ᵐ[volume] univ from by
    filter_upwards [hae] with y hy
    exact propext ⟨fun _ ↦ mem_univ y, fun _ ↦ hy⟩)
  change x ∈ {x | ‖f x‖ ^ 2 ≤ 8 * weakH3Energy f df ddf dddf}
  rw [heq]
  exact mem_univ _

/-- The linear form `‖f(x)‖ ≤ 3 ‖f‖_{H³}` for a continuous weak `H³` field. -/
theorem norm_le_weakH3Norm {f : ℝ^3 → ℝ^3} {df : Fin 3 → ℝ^3 → ℝ^3}
    {ddf : Fin 3 → Fin 3 → ℝ^3 → ℝ^3}
    {dddf : Fin 3 → Fin 3 → Fin 3 → ℝ^3 → ℝ^3}
    (h : H3Approximation f df ddf dddf) (hf : Continuous f) (x : ℝ^3) :
    ‖f x‖ ≤ 3 * weakH3Norm f df ddf dddf := by
  have he := norm_sq_le_weakH3Energy h hf x
  have h0 : 0 ≤ weakH3Energy f df ddf dddf := by nlinarith
  have hn : 0 ≤ weakH3Norm f df ddf dddf := Real.sqrt_nonneg _
  have hs : weakH3Norm f df ddf dddf ^ 2 = weakH3Energy f df ddf dddf := Real.sq_sqrt h0
  nlinarith

end NavierStokesR3.H3Embedding
