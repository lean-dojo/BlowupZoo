/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/OffOriginNearPressure.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.PeriodicLift
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The periodic cutoff away from the lattice, and convergence of cut-off fields

Every compact `K` in the complement of the lattice has a smooth periodic cutoff `χ` with values in
`[0, 1]` that is one near `K` and zero near the lattice.
`TorusEuler.exists_periodic_offOrigin_cutoff` constructs it, with `x - y` off the lattice for
`x ∈ K` and `y` in the support of `1 - χ`. `TorusEuler.tendstoUniformlyOn_cutoff_smul_spatial_jets`
shows that multiplying by such a `χ` turns convergence of derivatives on its support into
convergence on a whole compact set. `Euler.Torus.Limit.OffOriginPressureAssembly` uses both for the
pressure source `u ⊗ u`.

## Motivation

To obtain the limits of `∂ₜu` on a compact set `K` away from the singular point, the proof of
Proposition 8.4 of the paper (Section 8.3) splits the tensor `u ⊗ u` by a smooth cutoff `χ` that
is one near `K` and zero near the origin. The part `χ u ⊗ u` converges in every `C^m` norm on
the torus, because the velocity converges with all derivatives on the support of `χ`. Is there
such a cutoff that is periodic, and does multiplication by it turn convergence of derivatives
away from the lattice into convergence on a whole compact cell? This module constructs the
cutoff and proves that step.

## The idea

The function `ρ(x) = ∑ᵢ sin²(π xᵢ)` is smooth, periodic and nonnegative, and it vanishes exactly
on the lattice `ℤ³`. On the compact set `K` it has a positive minimum `d`. Put `χ = 1 - b ∘ ρ`,
where `b` is a smooth bump on the line that is one on `[-d/4, d/4]` and zero outside
`(-d/2, d/2)`. Then `χ = 1` where `ρ > d/2`, an open set that contains `K`, and `χ = 0` where
`ρ < d/4`, an open set that contains the lattice. A point `y` of the support of `1 - χ` has
`ρ(y) ≤ d/2`. Since `ρ` is periodic, such a point cannot differ from a point of `K` by a lattice
vector: modulo the lattice, the support of `1 - χ` is separated from `K`.

For a product `χ f`, the Leibniz rule bounds the derivatives of order `k` of `χ (fᵢ - g)` at a
point by the derivatives of `χ`, which are bounded on a compact set, times the derivatives of
order at most `k` of `fᵢ - g` at the same point. These are small on the support of `χ`. Near a
point outside the support both products vanish.

## Main results

* **lemma** `TorusEuler.exists_periodic_offOrigin_cutoff`: for every compact `K` in the
  complement of the lattice there are a smooth periodic `χ` with values in `[0, 1]`, an open
  `U ⊇ K` on which `χ = 1` and an open set that contains the lattice on which `χ = 0`. The
  support of `χ` avoids the lattice, and `x - y` is off the lattice for all `x ∈ K` and all `y`
  in the support of `1 - χ`.
* **lemma** `TorusEuler.contDiff_cutoff_smul_of_contDiffOn_offOrigin`: if `χ` is of class `C^m`
  with support off the lattice and `f` is of class `C^m` off the lattice, then `χ f` is of class
  `C^m` on `ℝ³`, whatever the values of `f` on the lattice are.
* **lemma** `TorusEuler.tendstoUniformlyOn_cutoff_smul_spatial_jets`: let `C` be compact and `χ`
  smooth with support off the lattice, and let `f i` and `g` be of class `C^m` off the lattice.
  If the derivatives of every order `k ≤ m` of `f i` converge to those of `g` uniformly on the
  part of `C` in the support of `χ`, then the derivatives of every order `k ≤ m` of `χ (f i)`
  converge to those of `χ g` uniformly on `C`.

## Relations

The module uses the lattice and its complement from `Euler.Torus.Flow.PeriodicLift` and Mathlib's
smooth bump functions. `TorusEuler.exists_tendstoUniformlyOn_pressureGradient_of_velocity_jets`
(`Euler.Torus.Limit.OffOriginPressureAssembly`) takes its cutoff from the first lemma. The same
module applies the other two to the tensor `χ u ⊗ u`, the near part of the pressure source, and
uses the separation of the support of `1 - χ` from `K` for the far part
(`Euler.Torus.Limit.OffOriginMultiplierKernel`).

## What stays open

Convergence of the derivatives on the support of the cutoff is a hypothesis; it comes from the
limits of the velocity away from the lattice. This module does not apply the pressure operator:
the bound for the operator on the near part is in `Euler.Torus.Limit.OffOriginPressureAssembly`.
The cutoff depends on `K`, and no bound for its derivatives is stated.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace TorusEuler

private noncomputable def latticeDetector (x : Vec3) : ℝ :=
  ∑ i : Fin 3, Real.sin (x i * Real.pi) ^ 2

private theorem contDiff_latticeDetector : ContDiff ℝ ∞ latticeDetector := by
  change ContDiff ℝ ∞ (fun x : Vec3 => ∑ i : Fin 3, Real.sin (x i * Real.pi) ^ 2)
  apply ContDiff.sum
  intro i _
  have hi : ContDiff ℝ ∞ (fun x : Vec3 => x i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (Real.contDiff_sin.comp (hi.mul contDiff_const)).pow 2

private theorem latticeDetector_nonneg (x : Vec3) : 0 ≤ latticeDetector x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem latticeDetector_eq_zero_iff (x : Vec3) :
    latticeDetector x = 0 ↔ x ∈ range latticeVector := by
  constructor
  · intro hx
    have hsin (i : Fin 3) : Real.sin (x i * Real.pi) = 0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun (i : Fin 3) _ =>
        sq_nonneg (Real.sin (x i * Real.pi)))).1 hx i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    choose n hn using fun i => Real.sin_eq_zero_iff.mp (hsin i)
    refine ⟨n, PiLp.ext fun i => ?_⟩
    exact mul_right_cancel₀ Real.pi_ne_zero (hn i)
  · rintro ⟨n, rfl⟩
    change (∑ i : Fin 3, Real.sin ((n i : ℝ) * Real.pi) ^ 2) = 0
    simp only [Real.sin_int_mul_pi, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]

private theorem spatiallyPeriodic_latticeDetector : SpatiallyPeriodic latticeDetector := by
  intro n x
  unfold latticeDetector
  apply Finset.sum_congr rfl
  intro i _
  change Real.sin ((x i + (n i : ℝ)) * Real.pi) ^ 2 = Real.sin (x i * Real.pi) ^ 2
  have hcos :
      Real.cos (2 * ((x i + (n i : ℝ)) * Real.pi)) = Real.cos (2 * (x i * Real.pi)) := by
    rw [show 2 * ((x i + (n i : ℝ)) * Real.pi) =
      2 * (x i * Real.pi) + (n i : ℝ) * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  rw [Real.cos_two_mul_eq_one_sub, Real.cos_two_mul_eq_one_sub] at hcos
  linarith only [hcos]

/-- The cutoff in Proposition 8.4. It equals one on a neighborhood of the
compact target and zero on a neighborhood of the singular lattice. Its
complementary support is disjoint from the target modulo the lattice.

For every compact `K ⊆ offOrigin` there are a function `χ` and open sets `U`, `V` such that: `χ`
is smooth, periodic and has values in `[0, 1]`; `K ⊆ U` and `χ = 1` on `U`; the lattice is
contained in `V` and `χ = 0` on `V`; the closed support of `χ` is contained in `offOrigin`; and
for every `x ∈ K` and every `y` in the closed support of `1 - χ`, the difference `x - y` is not a
lattice vector. The last property is the separation that the far kernel estimate needs. The
proof takes `χ = 1 - b ∘ ρ` with `ρ(x) = ∑ᵢ sin²(π xᵢ)`, which vanishes exactly on the lattice,
and a bump `b` adapted to the minimum of `ρ` on `K`. -/
theorem exists_periodic_offOrigin_cutoff
    {K : Set Vec3} (hK : IsCompact K) (hKo : K ⊆ offOrigin) :
    ∃ (χ : Vec3 → ℝ) (U V : Set Vec3),
      ContDiff ℝ ∞ χ ∧ SpatiallyPeriodic χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      IsOpen U ∧ K ⊆ U ∧ EqOn χ (fun _ => 1) U ∧
      IsOpen V ∧ range latticeVector ⊆ V ∧ EqOn χ (fun _ => 0) V ∧
      tsupport χ ⊆ offOrigin ∧
      ∀ x ∈ K, ∀ y ∈ tsupport (fun z => 1 - χ z), x - y ∈ offOrigin := by
  by_cases hne : K.Nonempty
  -- the detector `ρ` of the lattice has a positive minimum `d` on `K`
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne contDiff_latticeDetector.continuous.continuousOn
    let d := latticeDetector x₀
    have hd : 0 < d := lt_of_le_of_ne (latticeDetector_nonneg x₀) fun hz =>
      (hKo hx₀) ((latticeDetector_eq_zero_iff x₀).1 hz.symm)
    -- the cutoff is one minus a bump of `ρ`; `U` and `V` are the sets `ρ > d/2` and `ρ < d/4`
    let b : ContDiffBump (0 : ℝ) := ⟨d / 4, d / 2, by linarith, by linarith⟩
    let χ := fun x : Vec3 => 1 - b (latticeDetector x)
    let U := {x : Vec3 | d / 2 < latticeDetector x}
    let V := {x : Vec3 | latticeDetector x < d / 4}
    have hU : IsOpen U := isOpen_lt continuous_const contDiff_latticeDetector.continuous
    have hV : IsOpen V := isOpen_lt contDiff_latticeDetector.continuous continuous_const
    have hlatV : range latticeVector ⊆ V := by
      intro x hx
      change latticeDetector x < d / 4
      rw [(latticeDetector_eq_zero_iff x).2 hx]
      linarith
    have hKU : K ⊆ U := by
      intro x hx
      change d / 2 < latticeDetector x
      exact (show d / 2 < d by linarith).trans_le (hmin hx)
    have hχU : EqOn χ (fun _ => 1) U := by
      intro x hx
      have hx' : b.rOut ≤ dist (latticeDetector x) 0 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (latticeDetector_nonneg x)]
        exact (show d / 2 < latticeDetector x from hx).le
      simp only [χ, b.zero_of_le_dist hx', sub_zero]
    have hχV : EqOn χ (fun _ => 0) V := by
      intro x hx
      have hx' : latticeDetector x ∈ Metric.closedBall 0 b.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (latticeDetector_nonneg x)]
        exact (show latticeDetector x < d / 4 from hx).le
      simp only [χ, b.one_of_mem_closedBall hx', sub_self]
    -- the support of `χ` avoids `V`, and the support of `1 - χ` avoids `U`
    have hsupp : tsupport χ ⊆ Vᶜ :=
      closure_minimal (fun _ hx hv => hx (hχV hv)) hV.isClosed_compl
    have hfar : tsupport (fun z => 1 - χ z) ⊆ Uᶜ := by
      apply closure_minimal _ hU.isClosed_compl
      intro x hx hxU
      apply hx
      change 1 - χ x = 0
      rw [hχU hxU, sub_self]
    refine ⟨χ, U, V, contDiff_const.sub (b.contDiff.comp contDiff_latticeDetector),
      fun n x => by simp only [χ, spatiallyPeriodic_latticeDetector n x],
      fun x => ⟨sub_nonneg.mpr b.le_one, sub_le_self _ b.nonneg⟩,
      hU, hKU, hχU, hV, hlatV, hχV, fun _ hx hz => hsupp hx (hlatV hz), ?_⟩
    -- separation modulo the lattice: `ρ` is periodic, so `ρ(y) = ρ(x) > d/2` would put `y` in `U`
    intro x hx y hy hxy
    obtain ⟨n, hn⟩ := hxy
    have hshift : y + latticeVector n = x := by rw [hn]; abel
    have hρ : latticeDetector x = latticeDetector y := by
      rw [← hshift, spatiallyPeriodic_latticeDetector n y]
    have hyU : y ∈ U := by
      change d / 2 < latticeDetector y
      rw [← hρ]
      exact hKU hx
    exact hfar hy hyU
  -- for the empty set the zero function serves
  · have hKe : K = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst K
    refine ⟨fun _ => 0, ∅, univ, contDiff_const, fun _ _ => rfl, fun _ => ⟨le_rfl, zero_le_one⟩,
      isOpen_empty, empty_subset _, by simp, isOpen_univ, subset_univ _, fun _ _ => rfl, ?_, by simp⟩
    simp [tsupport]

/-- A cutoff supported away from the singular lattice turns a locally smooth
field into an ambient smooth field, even if the original field is arbitrary
on the lattice: if `χ` is of class `C^m` on `ℝ³` with closed support in `offOrigin` and `f` is of
class `C^m` on `offOrigin`, then `x ↦ χ x • f x` is of class `C^m` on `ℝ³`. The limit of the
velocity at the final time is smooth only off the lattice, and this lemma makes its cut-off
tensor a smooth periodic field. The proof: near a point off the lattice both factors are of
class `C^m`, and near a lattice point the product vanishes identically. -/
theorem contDiff_cutoff_smul_of_contDiffOn_offOrigin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {χ : Vec3 → ℝ} {f : Vec3 → E} (hχ : ContDiff ℝ m χ)
    (hsupp : tsupport χ ⊆ offOrigin) (hf : ContDiffOn ℝ m f offOrigin) :
    ContDiff ℝ m (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ offOrigin
  · exact hχ.contDiffAt.smul ((hf x hx).contDiffAt (isOpen_offOrigin.mem_nhds hx))
  · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    have hxS : x ∉ tsupport χ := fun h => hx (hsupp h)
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxS] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

/-- Multiplying by the fixed cutoff transfers convergence of spatial jets
on the compact part of its support to convergence on the entire compact cell.

Let `C` be compact, let `χ` be smooth with closed support in `offOrigin`, and let the fields
`f i` and `g` be of class `C^m` on `offOrigin`. If for every `k ≤ m` the derivatives of order `k`
of `f i` converge to those of `g` uniformly on `C ∩ tsupport χ`, then for every `k ≤ m` the
derivatives of order `k` of `χ • f i` converge to those of `χ • g` uniformly on `C`. With `C` the
closure of a cell this is convergence in `C^m` on the torus of the near part `χ u ⊗ u` of the
pressure source. The proof uses the Leibniz rule on the support of `χ`, with a bound on `C` for
the derivatives of `χ`; off the support both products vanish near the point. -/
theorem tendstoUniformlyOn_cutoff_smul_spatial_jets
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}
    {C : Set Vec3} (hC : IsCompact C) {m : ℕ} {χ : Vec3 → ℝ} {f : ι → Vec3 → E}
    {g : Vec3 → E} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ offOrigin)
    (hf : ∀ i, ContDiffOn ℝ m (f i) offOrigin) (hg : ContDiffOn ℝ m g offOrigin)
    (hJ : ∀ k ≤ m, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f i))
      (iteratedFDeriv ℝ k g) l (C ∩ tsupport χ)) :
    ∀ k ≤ m, TendstoUniformlyOn
      (fun i => iteratedFDeriv ℝ k (fun x => χ x • f i x))
      (iteratedFDeriv ℝ k (fun x => χ x • g x)) l C := by
  intro k hk
  have hχm : ContDiff ℝ m χ := hχ.of_le (by simp)
  -- the Leibniz weights of the derivatives of `χ`, bounded on the compact set `C`
  let weight (x : Vec3) := ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j χ x‖
  have hweight : Continuous weight := by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (hχ.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hweight.continuousOn
  let B := max M 0
  have hB : 0 < B + 1 := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  let δ := ε / (B + 1)
  have hδ : 0 < δ := div_pos hε hB
  -- eventually the derivatives up to the order `k` of `f i - g` are small on the support of `χ`
  have hsmall : ∀ᶠ i in l, ∀ j ∈ Finset.range (k + 1), ∀ x ∈ C ∩ tsupport χ,
      ‖iteratedFDeriv ℝ (k - j) (f i) x - iteratedFDeriv ℝ (k - j) g x‖ < δ := by
    rw [eventually_all_finset]
    intro j _
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hJ (k - j) ((Nat.sub_le ..).trans hk)) δ hδ]
      with i hi x hx
    rw [← dist_eq_norm, dist_comm]
    exact hi x hx
  filter_upwards [hsmall] with i hi x hx
  by_cases hxS : x ∈ tsupport χ
  -- on the support of `χ`: the Leibniz rule for `χ (f i - g)`
  · have hxO := hsupp hxS
    have hxOn := isOpen_offOrigin.mem_nhds hxO
    have hfk : ContDiffAt ℝ k (fun y => χ y • f i y) x :=
      (contDiff_cutoff_smul_of_contDiffOn_offOrigin hχm hsupp (hf i)).contDiffAt.of_le (by exact_mod_cast hk)
    have hgk : ContDiffAt ℝ k (fun y => χ y • g y) x :=
      (contDiff_cutoff_smul_of_contDiffOn_offOrigin hχm hsupp hg).contDiffAt.of_le (by exact_mod_cast hk)
    have heq : (fun y => χ y • f i y) - (fun y => χ y • g y) = fun y => χ y • (f i y - g y) := by
      funext y
      exact (smul_sub _ _ _).symm
    rw [dist_comm, dist_eq_norm, ← iteratedFDeriv_sub_apply hfk hgk, heq]
    have hprod := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) hχm.contDiffOn
      ((hf i).sub hg) isOpen_offOrigin.uniqueDiffOn hxO (n := k) (by exact_mod_cast hk)
    simp_rw [iteratedFDerivWithin_of_isOpen _ isOpen_offOrigin hxO] at hprod
    refine hprod.trans_lt ?_
    calc
      _ ≤ weight x * δ := by
        dsimp only [weight]
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        have hsub (a : Vec3 → E) (ha : ContDiffOn ℝ m a offOrigin) :
            ContDiffAt ℝ (↑(k - j : ℕ)) a x :=
          ((ha x hxO).contDiffAt hxOn).of_le (by exact_mod_cast (Nat.sub_le k j).trans hk)
        rw [← Pi.sub_def, iteratedFDeriv_sub_apply (hsub (f i) (hf i)) (hsub g hg)]
        exact mul_le_mul_of_nonneg_left (hi j hj x ⟨hx, hxS⟩).le
          (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      _ ≤ B * δ := mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans ((hM x hx).trans (le_max_left _ _))) hδ.le
      _ < (B + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one B) hδ
      _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hB.ne']
  -- off the support both products vanish near `x`
  · have heq : (fun y => χ y • g y) =ᶠ[𝓝 x] (fun y => χ y • f i y) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxS] with y hy
      simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    rw [(heq.iteratedFDeriv ℝ k).self_of_nhds, dist_self]
    exact hε

end TorusEuler
