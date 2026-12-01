/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/OffOriginMultiplierKernel.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.HalfHolderFourierMultiplier
public import Euler.Torus.Endpoint.MultiplierOffSupport
public import Euler.Torus.Fourier.TorusLerayModes
public import Euler.Torus.Limit.OffOriginPressure
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The periodic kernel of the pressure operator away from the lattice

Away from the diagonal, the pressure operator `-Δ⁻¹ div div` has a periodic kernel, smooth off the
lattice. `TorusEuler.exists_norm_iteratedFDeriv_periodicFarPressureGradient_sub_le` deduces: for
tensor fields `P`, `Q` integrable on a compact `S` separated from a compact `K`, each derivative
near `K` of the difference of their far pressure gradients is at most `C_d ∫ ‖P - Q‖`. Here `x - y`
is off the lattice for `x ∈ K`, `y ∈ S`, and the far pressure `TorusEuler.periodicFarPressure`
integrates over `S ∩ multiplierKernelCell`. `Euler.Torus.Limit.OffOriginPressureAssembly` applies it
to `(1 - χ) u ⊗ u`.

## Motivation

The pressure at a point depends on the velocity on the whole torus, also on the region near the
origin where the velocity does not converge in `C¹` at the final time. Why does the pressure
gradient still converge, with all its derivatives, on a compact set `K` away from the origin?
The proof of Proposition 8.4 of the paper (Section 8.3) answers with a kernel estimate: the
operator `-Δ⁻¹ div div` has a kernel that is smooth off the diagonal, so the part of the
pressure that comes from a tensor supported at a positive distance from `K` is bounded in
`C^m(K)` by the `L¹` norm of the tensor. This module proves that estimate on the torus. It is
needed for the limits of `∂ₜu` away from the singular point in Theorem 1.1.

## The idea

The symbol `-ξᵢξⱼ/|ξ|²` of the operator is homogeneous of degree zero and smooth away from
`ξ = 0`. Cut it into dyadic pieces `σ(ξ/2ʲ)`, where `σ` is smooth and supported in an annulus.
The piece `j` is a convolution on `ℝ³` with the kernel `Kⱼ(y) = 2³ʲ K(2ʲ y)`, where `K` is the
inverse Fourier transform of `σ`, a Schwartz function. So for all `d` and `p`,
`|DᵈKⱼ(y)| ≤ C 2^(j(3+d)) (1 + 2ʲ|y|)^(-p)`. Take `p = d + 4`. For `|y| ≥ ρ > 0` the bound is at
most a multiple of `2⁻ʲ`, which is summable over the scales `j`, and it decays like `|y|^(-d-4)`,
which is summable over the translates of `y` by the lattice `ℤ³`. Hence the double sum
`k(x) = ∑ⱼ ∑ₙ Kⱼ(x + n)` converges with all derivatives, uniformly on bounded sets at a positive
distance from the lattice. It is a periodic function that is smooth off the lattice.

If a tensor field `P` is supported in a compact set `S` and `x - y` is not a lattice point for
`y ∈ S`, the operator applied to `P` at `x` is the integral of `k(x - y) P(y)` over the part of
`S` in one cell. For `x` in a neighbourhood of a compact set `K` with this separation from `S`
the derivatives of `k(x - y)` are bounded, so differentiation under the integral gives
`|Dᵈ(far pressure of P - far pressure of Q)(x)| ≤ C_d ∫ |P - Q|`.

## Main results

* **lemma** `TorusEuler.scaledMultiplierKernel_decay_all`: for every Schwartz symbol with
  inverse Fourier transform `K` and all `Λ > 0`, `d`, `p`, `y`:
  `(1 + Λ|y|)^p ‖Dᵈ K_Λ(y)‖ ≤ Λ^(3+d) C`, with `K_Λ(y) = Λ³ K(Λ y)` and the constant
  `C = multiplierJetDecayConstant d p symbol`, a sum of weighted integrals of the symbol.
* **lemma** `TorusEuler.contDiffOn_tsum_of_jet_majorants`: a series of smooth maps whose
  derivatives of every order have summable bounds on an open set is smooth there, and it may be
  differentiated term by term.
* **definition** `TorusEuler.dyadicPeriodicMultiplierKernel`: the sum `∑ⱼ ∑ₙ Kⱼ(x + n)` over the
  dyadic scales and the lattice, for a Schwartz symbol `σ`.
* **lemma** `TorusEuler.contDiffOn_dyadicPeriodicMultiplierKernel`: for every Schwartz symbol with
  values in a complex Banach space, this kernel is smooth on the complement of the lattice, and
  its derivatives there are the sums of the derivatives of the terms.
* **lemma** `TorusEuler.eval_homogeneousHalfHolderMultiplier_eq_periodicFarIntegral`: let `A` be a
  symbol that is smooth away from zero with `A 0 = 0`, let `f` be a `C^(0,1/2)` field on the
  torus, `x` a point and `S` a compact set with `x - y` off the lattice for all `y ∈ S`. If `f`
  vanishes on the cell outside `S`, then the multiplier of `A` applied to `f`, at `x`, equals the
  integral over `S ∩ cell` of the periodic kernel at `x - y` applied to `f(y)`. For the pressure
  symbol this is `TorusEuler.eval_pressureTensorMultiplier_eq_periodicFarPressure`, with the
  integral `TorusEuler.periodicFarPressure S`.
* **definition** `TorusEuler.pressureTensorSymbol` and `TorusEuler.pressureTensorMultiplier`: the
  symbol `A ↦ -∑ᵢⱼ (ξᵢξⱼ/|ξ|²) Aᵢⱼ`, zero at `ξ = 0`, and the real part of its multiplier on
  `C^(0,1/2)` tensor fields on the torus.
* **lemma** `TorusEuler.complexPressureTensorMultiplier_eq_of_fourierPoisson`: a continuous `p`
  on the torus with mean zero whose Fourier coefficients satisfy the Poisson equation
  `Δp = -div div f` is the multiplier applied to `f`.
* **lemma** `TorusEuler.exists_norm_iteratedFDeriv_periodicFarPressureGradient_sub_le`: let `K`
  and `S` be compact with `x - y` off the lattice for `x ∈ K`, `y ∈ S`. Then there is an open
  `U ⊇ K` such that for every `d` there is `C ≥ 0` with
  `‖Dᵈ∇(far pressure of P)(x) - Dᵈ∇(far pressure of Q)(x)‖ ≤ C ∫_{S ∩ cell} ‖P - Q‖` for all
  `x ∈ U` and all tensor fields `P`, `Q` integrable on `S ∩ cell`.

## Relations

The multiplier and its dyadic blocks are `TorusEuler.homogeneousHalfHolderMultiplier` and
`TorusEuler.tendsto_operatorLiftConvolution_compactSymbolDyadicBlocks`
(`Euler.Torus.Endpoint.HalfHolderFourierMultiplier`); the scaled kernel and the convolution are
`TorusEuler.scaledMultiplierKernel` and `TorusEuler.operatorLiftConvolution`
(`Euler.Torus.Endpoint.DyadicMultiplierKernel`). The symbols of the derivatives and of the
inverse Laplacian are from `Euler.Torus.Fourier.TorusFourier` and
`Euler.Torus.Fourier.TorusLerayModes`. Differentiation under the integral and the separation of
`K` from `S` are `TorusEuler.contDiffOn_farKernelIntegral_of_spatial_jets` and
`TorusEuler.exists_periodically_separated_neighborhood` (`Euler.Torus.Limit.OffOriginPressure`).

All results are used in `Euler.Torus.Limit.OffOriginPressureAssembly`, which splits the tensor
`u ⊗ u` of a velocity by a cutoff `χ` and applies the far estimate to the part
`(1 - χ) u ⊗ u`, whose support is separated from the target set. The cell
`TorusEuler.multiplierKernelCell` is used in `Euler.Torus.Limit.InductiveStages`.

## What stays open

The module treats sources that vanish near the target point. The part of the tensor near the
target is handled in `Euler.Torus.Limit.OffOriginNearPressure`, and the two parts are put together
in `Euler.Torus.Limit.OffOriginPressureAssembly`. The constants of the last estimate depend on
`K`, `S` and the order, and they are not computed. The kernel is not given in closed form, and
nothing is said at the lattice points, where it is singular.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace TorusEuler

noncomputable section

section SchwartzDecay

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The symbol moments and derivative integrals needed to estimate a kernel jet: the sum over
`k ≤ d` and `l ≤ p` of the integrals of `‖ξ‖ ^ k * ‖Dˡ symbol(ξ)‖` over `ℝ³`. It is finite for a
Schwartz symbol. -/
def multiplierJetMass (d p : ℕ) (symbol : Vec3 → F) : ℝ :=
  ∑ k ∈ Finset.range (d + 1) ×ˢ Finset.range (p + 1),
    ∫ ξ, ‖ξ‖ ^ k.1 * ‖iteratedFDeriv ℝ k.2 symbol ξ‖

/-- The mass `multiplierJetMass d p symbol` is nonnegative. -/
theorem multiplierJetMass_nonneg (d p : ℕ) (symbol : Vec3 → F) :
    0 ≤ multiplierJetMass d p symbol := by
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

/-- The annular derivative mass with the constants from Fourier integration by parts: the
number `2 ^ p * (2π) ^ d * (2d + 2) ^ p * multiplierJetMass d p symbol`. It is the constant of
the decay estimate `inverseMultiplierKernel_decay_all` for the derivative of order `d` of the
kernel with the weight `(1 + ‖y‖) ^ p`. -/
def multiplierJetDecayConstant (d p : ℕ) (symbol : Vec3 → F) : ℝ :=
  2 ^ p * ((2 * Real.pi) ^ d * (2 * (d : ℝ) + 2) ^ p *
    multiplierJetMass d p symbol)

/-- The constant `multiplierJetDecayConstant d p symbol` is nonnegative. -/
theorem multiplierJetDecayConstant_nonneg (d p : ℕ) (symbol : Vec3 → F) :
    0 ≤ multiplierJetDecayConstant d p symbol := by
  unfold multiplierJetDecayConstant
  have := multiplierJetMass_nonneg d p symbol
  positivity

private theorem inverseMultiplierKernel_pow_mul_le_jetMass (symbol : 𝓢(Vec3, F))
    (d n p : ℕ) (hn : n ≤ p) (y : Vec3) :
    ‖y‖ ^ n * ‖iteratedFDeriv ℝ d (𝓕⁻ symbol : 𝓢(Vec3, F)) y‖ ≤
      (2 * Real.pi) ^ d * (2 * (d : ℝ) + 2) ^ p * multiplierJetMass d p symbol := by
  have hFourier := Real.pow_mul_norm_iteratedFDeriv_fourier_le
    (f := (symbol : Vec3 → F)) (K := ⊤) (k := d) (n := n)
    (symbol.smooth ⊤) (fun k n _ _ => symbol.integrable_pow_mul_iteratedFDeriv volume k n)
    le_top le_top (-y)
  have hneg :
      ‖iteratedFDeriv ℝ d (𝓕⁻ symbol : 𝓢(Vec3, F)) y‖ =
        ‖iteratedFDeriv ℝ d (𝓕 (symbol : Vec3 → F)) (-y)‖ := by
    rw [SchwartzMap.fourierInv_coe]
    simp_rw [show (𝓕⁻ (symbol : Vec3 → F)) =
      (𝓕 (symbol : Vec3 → F)) ∘ LinearIsometryEquiv.neg ℝ (E := Vec3) by
        funext x
        exact Real.fourierInv_eq_fourier_neg symbol x]
    exact (LinearIsometryEquiv.neg ℝ (E := Vec3)).norm_iteratedFDeriv_comp_right _ y d
  rw [hneg, ← norm_neg y]
  refine hFourier.trans ?_
  have hpow : (2 * (d : ℝ) + 2) ^ n ≤ (2 * (d : ℝ) + 2) ^ p :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) hn
  have hmass : multiplierJetMass d n symbol ≤ multiplierJetMass d p symbol := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.product_subset_product (fun _ h => h) (Finset.range_mono (by omega))
    · exact fun _ _ _ => integral_nonneg fun _ => by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hmass
    (multiplierJetMass_nonneg d n symbol) (by positivity)

/-- A Schwartz inverse multiplier kernel has arbitrary polynomial decay,
with an explicit bound from the symbol's weighted derivatives: for every Schwartz symbol with
inverse Fourier transform `K` and all `d`, `p`, `y`,
`(1 + ‖y‖) ^ p * ‖Dᵈ K(y)‖ ≤ multiplierJetDecayConstant d p symbol`. -/
theorem inverseMultiplierKernel_decay_all (symbol : 𝓢(Vec3, F)) (d p : ℕ) (y : Vec3) :
    (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ d (𝓕⁻ symbol : 𝓢(Vec3, F)) y‖ ≤
      multiplierJetDecayConstant d p symbol := by
  unfold multiplierJetDecayConstant
  rcases le_total ‖y‖ 1 with hy | hy
  · have hw : (1 + ‖y‖) ^ p ≤ (2 : ℝ) ^ p :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [pow_zero, one_mul] using
      inverseMultiplierKernel_pow_mul_le_jetMass symbol d 0 p (Nat.zero_le _) y
  · have hw : (1 + ‖y‖) ^ p ≤ (2 : ℝ) ^ p * ‖y‖ ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (inverseMultiplierKernel_pow_mul_le_jetMass symbol d p p le_rfl y) (by positivity)

/-- Scaling contributes a factor of three powers for volume and one further
power for each kernel differentiation.

For every Schwartz symbol with values in a complex normed space, with inverse Fourier transform
`K`, and for all `Λ > 0`, `d`, `p` and `y`, the scaled kernel `K_Λ(y) = Λ³ K(Λ y)` satisfies
`(1 + Λ ‖y‖) ^ p * ‖Dᵈ K_Λ(y)‖ ≤ Λ ^ (3 + d) * multiplierJetDecayConstant d p symbol`. With
`Λ = 2ʲ` this is the decay of the kernel of one dyadic piece of a multiplier, from which the
periodic kernel is summed. The proof applies `inverseMultiplierKernel_decay_all` at the point
`Λ y` and counts the powers of `Λ` that the chain rule produces. -/
theorem scaledMultiplierKernel_decay_all (symbol : 𝓢(Vec3, F))
    {Λ : ℝ} (hΛ : 0 < Λ) (d p : ℕ) (y : Vec3) :
    (1 + Λ * ‖y‖) ^ p *
        ‖iteratedFDeriv ℝ d (scaledMultiplierKernel Λ (𝓕⁻ symbol : 𝓢(Vec3, F))) y‖ ≤
      Λ ^ (3 + d) * multiplierJetDecayConstant d p symbol := by
  let K : 𝓢(Vec3, F) := 𝓕⁻ symbol
  have hcomp : ContDiff ℝ d (fun z : Vec3 => K (Λ • z)) :=
    (K.smooth d).comp (contDiff_id.const_smul Λ)
  change (1 + Λ * ‖y‖) ^ p *
    ‖iteratedFDeriv ℝ d (fun z : Vec3 => Λ ^ 3 • K (Λ • z)) y‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hcomp.contDiffAt,
    iteratedFDeriv_comp_const_smul Λ (K.smooth d), norm_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hΛ.le _), Real.norm_of_nonneg (pow_nonneg hΛ.le _)]
  have hnorm : ‖Λ • y‖ = Λ * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hΛ.le]
  rw [← hnorm]
  calc
    _ = Λ ^ (3 + d) * ((1 + ‖Λ • y‖) ^ p * ‖iteratedFDeriv ℝ d K (Λ • y)‖) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (inverseMultiplierKernel_decay_all symbol d p (Λ • y))
      (pow_nonneg hΛ.le _)

end SchwartzDecay

section SmoothSum

variable {ι X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A locally uniformly summable series of smooth maps is smooth wherever all of
its jets admit uniform summable majorants on an open neighborhood.

Let `U` be an open set of a real normed space and let the maps `f i`, with values in a Banach
space, be smooth. If for every order `d` there is a summable family `b d` with
`‖Dᵈ (f i)(x)‖ ≤ b d i` for all `i` and all `x ∈ U`, then `x ↦ ∑' i, f i x` is smooth on `U`, and
its derivative of every order `d` is `∑' i, Dᵈ (f i)` on `U`. The periodic kernel and its
derivatives are obtained from this lemma. The proof shows that the sums of the derivatives form
a Taylor series of the sum: each is the derivative of the one before, by the theorem on uniform
limits of derivatives applied to the partial sums. -/
theorem contDiffOn_tsum_of_jet_majorants {U : Set X} (hU : IsOpen U)
    {f : ι → X → F} (hf : ∀ i, ContDiff ℝ ∞ (f i)) {b : ℕ → ι → ℝ}
    (hb : ∀ d, Summable (b d))
    (hbound : ∀ d i x, x ∈ U → ‖iteratedFDeriv ℝ d (f i) x‖ ≤ b d i) :
    ContDiffOn ℝ ∞ (fun x => ∑' i, f i x) U ∧
      ∀ d, EqOn (iteratedFDeriv ℝ d (fun x => ∑' i, f i x))
        (fun x => ∑' i, iteratedFDeriv ℝ d (f i) x) U := by
  classical
  -- the candidate Taylor series: the sums of the derivatives of the terms
  let J : X → FormalMultilinearSeries ℝ X F := fun x d => ∑' i, iteratedFDeriv ℝ d (f i) x
  have hs (d : ℕ) (x : X) (hx : x ∈ U) :
      Summable (fun i => iteratedFDeriv ℝ d (f i) x) :=
    Summable.of_norm_bounded (hb d) (fun i => hbound d i x hx)
  have hu (d : ℕ) :=
    tendstoUniformlyOn_tsum (hb d) (fun i x hx => hbound d i x hx)
  -- the sum of order `d` has the sum of order `d + 1` as its derivative, by uniform limits
  have hD (d : ℕ) (x : X) (hx : x ∈ U) :
      HasFDerivAt (fun y => J y d) (J x (d + 1)).curryLeft x := by
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (d + 1) => X) F
    have hlim : TendstoUniformlyOn
        (fun t : Finset ι => fun y => ∑ i ∈ t, L (iteratedFDeriv ℝ (d + 1) (f i) y))
        (fun y => (J y (d + 1)).curryLeft) atTop U := by
      refine (tendstoUniformlyOn_tsum
        (f := fun i y => L (iteratedFDeriv ℝ (d + 1) (f i) y))
        (hb (d + 1)) (fun i y hy => ?_)).congr_right ?_
      · simpa only [L, LinearIsometryEquiv.norm_map] using hbound (d + 1) i y hy
      · intro y hy
        exact L.toContinuousLinearEquiv.toContinuousLinearMap.map_tsum (hs (d + 1) y hy) |>.symm
    refine hasFDerivAt_of_tendstoUniformlyOn hU hlim (fun t y _ => ?_)
      (fun y hy => (hu d).tendsto_at hy) hx
    apply HasFDerivAt.fun_sum
    intro i _
    have hdi := (hf i).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top d)
    have hfi := hdi.differentiableAt (x := y) |>.hasFDerivAt
    rw [fderiv_iteratedFDeriv] at hfi
    exact hfi
  have hzero (x : X) (hx : x ∈ U) : (J x 0).curry0 = ∑' i, f i x := by
    let L := continuousMultilinearCurryFin0 ℝ X F
    calc
      _ = ∑' i, L (iteratedFDeriv ℝ 0 (f i) x) :=
        L.toContinuousLinearEquiv.toContinuousLinearMap.map_tsum (hs 0 x hx)
      _ = _ := by simp [L, iteratedFDeriv_zero_apply]
  -- so `J` is a Taylor series of the sum on `U`, to every order
  have hJ (m : ℕ) : HasFTaylorSeriesUpToOn m (fun x => ∑' i, f i x) J U :=
    ⟨hzero, fun d _ x hx => (hD d x hx).hasFDerivWithinAt,
      fun d _ x hx => (hD d x hx).continuousAt.continuousWithinAt⟩
  refine ⟨contDiffOn_infty.mpr fun m => (hJ m).contDiffOn, fun d x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen d hU hx]
  exact ((hJ d).eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hU.uniqueDiffOn hx).symm

end SmoothSum

section Periodization

local notation "Freq" => (Fin 3 → ℤ)

private theorem summable_latticeVector_norm_pow_inv (p : ℕ) (hp : 3 < p) :
    Summable (fun n : Freq => ‖latticeVector n‖⁻¹ ^ p) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := Submodule.span ℤ (Set.range b)
  let : DiscreteTopology L := inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
  let : IsZLattice ℝ L := inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range b)))
  have hmem (n : Freq) : latticeVector n ∈ L := by
    apply (b.mem_span_iff_repr_mem ℤ _).2
    intro i
    exact ⟨n i, rfl⟩
  let e (n : Freq) : L := ⟨latticeVector n, hmem n⟩
  have he : Function.Injective e := by
    intro n m h
    funext i
    have hi := congrArg (fun v : L => (v : Vec3) i) h
    change (n i : ℝ) = (m i : ℝ) at hi
    exact Int.cast_inj.mp hi
  have hLrank : Module.finrank ℤ L = 3 := by
    rw [ZLattice.rank ℝ]
    exact finrank_euclideanSpace_fin
  have hLp : Module.finrank ℤ L < p := by rw [hLrank]; exact hp
  have hlsum : Summable (fun n : L => ‖n‖⁻¹ ^ p) := ZLattice.summable_norm_pow_inv L p hLp
  have hcomp := hlsum.comp_injective he
  exact hcomp

/-- The series `∑ₙ (1 + ‖n‖) ^ (-p)` over the lattice `ℤ³` converges for every natural number
`p > 3`. -/
theorem summable_inv_one_add_latticeVector_norm_pow (p : ℕ) (hp : 3 < p) :
    Summable (fun n : Freq => ((1 + ‖latticeVector n‖) ^ p)⁻¹) := by
  have hlattice := summable_latticeVector_norm_pow_inv p hp
  refine Summable.of_norm_bounded_eventually hlattice ?_
  filter_upwards [Filter.eventually_cofinite_ne (0 : Freq)] with n hn
  have hnorm : 0 < ‖latticeVector n‖ := by
    refine norm_pos_iff.2 fun hz => hn ?_
    funext i
    have hi := congrArg (fun v : Vec3 => v i) hz
    change (n i : ℝ) = (0 : ℝ) at hi
    change n i = 0
    exact Int.cast_eq_zero.mp hi
  rw [Real.norm_of_nonneg (by positivity), inv_pow]
  exact inv_anti₀ (pow_pos hnorm p)
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) p)

/-- A kernel with the decay `‖K y‖ ≤ C / (1 + Λ ‖y‖) ^ p`, where `p > 3`, `C ≥ 0` and `Λ ≥ 1`,
has summable bounds for its lattice translates on bounded sets: for every `R ≥ 0` there is a
summable `u` on `ℤ³` with `‖K (x + n)‖ ≤ u n` for all `n` and all `‖x‖ ≤ R`. -/
theorem exists_summable_bound_lattice_translates {F : Type*} [NormedAddCommGroup F]
    (K : Vec3 → F) (p : ℕ) (C R Λ : ℝ) (hp : 3 < p)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hΛ : 1 ≤ Λ)
    (hdecay : ∀ y, ‖K y‖ ≤ C / (1 + Λ * ‖y‖) ^ p) :
    ∃ u : Freq → ℝ, Summable u ∧
      ∀ (n : Freq) (x : Vec3), ‖x‖ ≤ R → ‖K (x + latticeVector n)‖ ≤ u n := by
  let u (n : Freq) : ℝ := (C * (1 + R) ^ p) * ((1 + ‖latticeVector n‖) ^ p)⁻¹
  refine ⟨u, (summable_inv_one_add_latticeVector_norm_pow p hp).mul_left _, ?_⟩
  intro n x hx
  let y := x + latticeVector n
  have htriangle : ‖latticeVector n‖ ≤ ‖y‖ + ‖x‖ := by
    rw [← norm_neg x]
    calc
      ‖latticeVector n‖ = ‖y + -x‖ := by congr 1; dsimp [y]; abel
      _ ≤ _ := norm_add_le _ _
  have hbase : 1 + ‖latticeVector n‖ ≤ (1 + R) * (1 + Λ * ‖y‖) := by
    calc
      _ ≤ 1 + (‖y‖ + R) := by linarith
      _ ≤ (1 + R) * (1 + ‖y‖) := by nlinarith [mul_nonneg hR (norm_nonneg y)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add_right (le_mul_of_one_le_left (norm_nonneg y) hΛ) _) (by positivity)
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1 + ‖latticeVector n‖ by positivity) hbase p
  rw [mul_pow] at hpow
  calc
    _ ≤ C / (1 + Λ * ‖y‖) ^ p := hdecay y
    _ ≤ (C * (1 + R) ^ p) / (1 + ‖latticeVector n‖) ^ p := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow hC
    _ = u n := div_eq_mul_inv _ _

/-- Kernels `K j` with the dyadic decay
`‖K j y‖ ≤ C (2ʲ) ^ (3 + m) / (1 + 2ʲ ‖y‖) ^ (m + 4)` have bounds that are summable over the
scales and the lattice together, away from the lattice: for `R ≥ 0` and `ρ > 0` there is a
summable `u` on `ℕ × ℤ³` with `‖K j (x + n)‖ ≤ u (j, n)` for all `x` with `‖x‖ ≤ R` whose
distance to every lattice point is at least `ρ`. The distance `ρ` gives the factor `2⁻ʲ`. -/
theorem exists_summable_bound_dyadic_lattice_translates {F : Type*}
    [NormedAddCommGroup F] (K : ℕ → Vec3 → F) (m : ℕ) (C R ρ : ℝ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hdecay : ∀ j y, ‖K j y‖ ≤ C * ((2 : ℝ) ^ j) ^ (3 + m) /
      (1 + (2 : ℝ) ^ j * ‖y‖) ^ (m + 4)) :
    ∃ u : ℕ × Freq → ℝ, Summable u ∧
      ∀ (i : ℕ × Freq) (x : Vec3), ‖x‖ ≤ R →
        (∀ n : Freq, ρ ≤ ‖x + latticeVector n‖) →
        ‖K i.1 (x + latticeVector i.2)‖ ≤ u i := by
  let B : ℝ := 1 + (1 + R) / ρ
  let a (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j
  let b (n : Freq) : ℝ := ((1 + ‖latticeVector n‖) ^ (m + 4))⁻¹
  have ha : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb : Summable b := summable_inv_one_add_latticeVector_norm_pow _ (by omega)
  have hs : Summable (fun i : ℕ × Freq => a i.1 * b i.2) :=
    summable_mul_of_summable_norm ha.norm hb.norm
  refine ⟨fun i => C * B ^ (m + 4) * (a i.1 * b i.2), hs.mul_left _, ?_⟩
  rintro ⟨j,n⟩ x hx hsep
  let y := x + latticeVector n
  let q : ℝ := 1 + ‖latticeVector n‖
  let L : ℝ := (2 : ℝ) ^ j
  have hL : 0 < L := by positivity
  have hq : 0 < q := by positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hB' : 0 ≤ (1 + R) / ρ := by positivity
  have htriangle : ‖latticeVector n‖ ≤ ‖y‖ + ‖x‖ := by
    rw [← norm_neg x]
    calc
      ‖latticeVector n‖ = ‖y + -x‖ := by congr 1; dsimp [y]; abel
      _ ≤ _ := norm_add_le _ _
  have hrescale : 1 + R ≤ ((1 + R) / ρ) * ‖y‖ := by
    calc
      1 + R = ((1 + R) / ρ) * ρ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsep n) hB'
  have hbase : q ≤ B * ‖y‖ := by
    unfold q B
    rw [add_mul, one_mul]
    linarith
  have hbase' : L * q ≤ B * (1 + L * ‖y‖) := by
    calc
      L * q ≤ L * (B * ‖y‖) := mul_le_mul_of_nonneg_left hbase hL.le
      _ ≤ B * (1 + L * ‖y‖) := by nlinarith
  have hp := pow_le_pow_left₀ (show 0 ≤ L * q by positivity) hbase' (m + 4)
  rw [mul_pow B] at hp
  have hpow : L ^ (3 + m) * L = L ^ (m + 4) := by
    rw [← pow_succ]
    congr 1
    omega
  have hapos : a j = L⁻¹ := by
    simp [a, L, ← inv_pow, one_div]
  calc
    _ ≤ C * L ^ (3 + m) / (1 + L * ‖y‖) ^ (m + 4) := hdecay j y
    _ ≤ C * L ^ (3 + m) * B ^ (m + 4) / (L * q) ^ (m + 4) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp
        (show 0 ≤ C * L ^ (3 + m) by positivity)
    _ = C * B ^ (m + 4) * (a j * b n) := by
      rw [hapos, show b n = (q ^ (m + 4))⁻¹ from rfl, mul_pow L, ← hpow]
      field_simp

end Periodization

section FundamentalCell

local notation "Freq" => (Fin 3 → ℤ)

/-- The standard basis of `ℝ³`. Its integer span is the lattice `ℤ³` of the periods, and its
fundamental domain is the cell `multiplierKernelCell`. -/
noncomputable def kernelLatticeBasis : Module.Basis (Fin 3) ℝ Vec3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private abbrev KernelLattice := Submodule.span ℤ (range kernelLatticeBasis)

/-- A half-open fundamental cell for periodizing the Euclidean multiplier kernel: the points of
`ℝ³` with all coordinates in `[0, 1)`. Every point of `ℝ³` has exactly one lattice translate in
it. -/
def multiplierKernelCell : Set Vec3 :=
  ZSpan.fundamentalDomain kernelLatticeBasis

/-- The half-open cell has compact closure, allowing a uniform kernel bound on
the bounded differences between a target and cell source points. -/
theorem isCompact_closure_multiplierKernelCell : IsCompact (closure multiplierKernelCell) :=
  kernelLatticeBasis.parallelepiped.isCompact.of_isClosed_subset isClosed_closure
    (closure_minimal (ZSpan.fundamentalDomain_subset_parallelepiped kernelLatticeBasis)
      kernelLatticeBasis.parallelepiped.isCompact.isClosed)

private theorem multiplierKernelCell_measurable : MeasurableSet multiplierKernelCell :=
  ZSpan.fundamentalDomain_measurableSet kernelLatticeBasis

private theorem multiplierKernelCell_measure_lt_top :
    (volume : Measure Vec3) multiplierKernelCell < ⊤ :=
  (measure_mono (ZSpan.fundamentalDomain_subset_parallelepiped kernelLatticeBasis)).trans_lt
    kernelLatticeBasis.parallelepiped.isCompact.measure_lt_top

private noncomputable def kernelLatticeEquiv : Freq ≃ KernelLattice := by
  let e (n : Freq) : KernelLattice :=
    ⟨latticeVector n, (kernelLatticeBasis.mem_span_iff_repr_mem ℤ _).2 fun i => ⟨n i, rfl⟩⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro n m h
    funext i
    have hi := congrArg (fun z : KernelLattice => (z : Vec3) i) h
    change (n i : ℝ) = (m i : ℝ) at hi
    exact Int.cast_inj.mp hi
  · intro z
    have hz (i : Fin 3) : ∃ n : ℤ, (n : ℝ) = (z : Vec3) i :=
      (kernelLatticeBasis.mem_span_iff_repr_mem ℤ _).mp z.property i
    choose n hn using hz
    exact ⟨n, Subtype.ext (PiLp.ext hn)⟩

private theorem kernelLatticeEquiv_apply (n : Freq) :
    (kernelLatticeEquiv n : Vec3) = latticeVector n := rfl

/-- An absolutely periodizable Euclidean kernel gives exactly the corresponding
cell convolution on bounded continuous periodic inputs.

Let `K` be an integrable continuous operator-valued kernel on `ℝ³`, `f` a bounded continuous
periodic function and `x` a point. If the lattice translates of `K` have a summable bound
`‖K (x - y + n)‖ ≤ u n` for `y` in the cell, then the convolution `∫ K(y) f(x - y) dy` over `ℝ³`
equals the integral over the cell of `(∑' n, K (x - y + n)) (f y)`. -/
theorem operatorLiftConvolution_eq_integral_periodized
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (K : Vec3 → E →L[ℂ] F) (hK : Integrable K) (hKcont : Continuous K)
    (f : Vec3 → E) (hf : Continuous f) (hfper : SpatiallyPeriodic f)
    (x : Vec3) {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M) {u : Freq → ℝ} (hu : Summable u)
    (hbound : ∀ (n : Freq) (y : Vec3), y ∈ multiplierKernelCell →
      ‖K (x - y + latticeVector n)‖ ≤ u n) :
    operatorLiftConvolution K f x =
      ∫ y in multiplierKernelCell, (∑' n : Freq, K (x - y + latticeVector n)) (f y) := by
  let W (y : Vec3) := K y (f (x - y))
  let W' (y : Vec3) := K (x - y) (f y)
  have hW : Integrable W := integrable_operatorLiftConvolution hK hf hM x
  let e := MeasurableEquiv.subLeft x
  have he : MeasurePreserving e (volume : Measure Vec3) volume := volume.measurePreserving_sub_left x
  have hcomp : W ∘ e = W' := by
    funext y
    change K (x - y) (f (x - (x - y))) = _
    rw [sub_sub_cancel]
  have hW' : Integrable W' := hcomp ▸ (he.integrable_comp_emb e.measurableEmbedding).2 hW
  -- change variables `y ↦ x - y` in the convolution
  have hswitch : operatorLiftConvolution K f x = ∫ y, W' y := by
    rw [← hcomp]
    exact (he.integral_comp' W).symm
  let : DiscreteTopology KernelLattice :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range kernelLatticeBasis)))
  let : VAddInvariantMeasure KernelLattice Vec3 (volume : Measure Vec3) :=
    inferInstanceAs (VAddInvariantMeasure
      (Submodule.span ℤ (range kernelLatticeBasis)).toAddSubgroup Vec3 (volume : Measure Vec3))
  have hcell := ZSpan.isAddFundamentalDomain kernelLatticeBasis (volume : Measure Vec3)
  let V (n : Freq) (y : Vec3) := K (x - y + latticeVector n) (f y)
  -- cut `ℝ³` into the lattice translates of the cell, and use that `f` is periodic
  have hinter : ∫ y, W' y = ∑' n : Freq, ∫ y in multiplierKernelCell, V n y := by
    calc
      _ = ∑' z : KernelLattice, ∫ y in multiplierKernelCell, W' (-z +ᵥ y) :=
        hcell.integral_eq_tsum' W' hW'
      _ = ∑' n : Freq, ∫ y in multiplierKernelCell, W' (-(kernelLatticeEquiv n) +ᵥ y) :=
        (kernelLatticeEquiv.tsum_eq (fun z => ∫ y in multiplierKernelCell, W' (-z +ᵥ y))).symm
      _ = _ := by
        apply tsum_congr
        intro n
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change K (x - (-((kernelLatticeEquiv n : KernelLattice) : Vec3) + y))
          (f (-((kernelLatticeEquiv n : KernelLattice) : Vec3) + y)) = V n y
        rw [kernelLatticeEquiv_apply]
        have hn : latticeVector (-n) = -latticeVector n :=
          PiLp.ext (fun i => Int.cast_neg (n i))
        rw [show x - (-latticeVector n + y) = x - y + latticeVector n by abel,
          show -latticeVector n + y = y + latticeVector (-n) by rw [hn, add_comm],
          hfper]
  let μ := (volume : Measure Vec3).restrict multiplierKernelCell
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 multiplierKernelCell_measure_lt_top.ne
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hVbound (n : Freq) (y : Vec3) (hy : y ∈ multiplierKernelCell) : ‖V n y‖ ≤ u n * M :=
    ((K _).le_opNorm_of_le (hM y)).trans (mul_le_mul_of_nonneg_right (hbound n y hy) hM₀)
  have hV (n : Freq) : Integrable (V n) μ := by
    have hcont : Continuous (V n) :=
      (hKcont.comp ((continuous_const.sub continuous_id).add continuous_const)).clm_apply hf
    exact Integrable.of_bound hcont.aestronglyMeasurable (u n * M)
      ((ae_restrict_iff' multiplierKernelCell_measurable).2
        (Eventually.of_forall fun y hy => hVbound n y hy))
  have hnorm (n : Freq) : (∫ y, ‖V n y‖ ∂μ) ≤
      (u n * M) * (volume : Measure Vec3).real multiplierKernelCell := by
    refine (le_abs_self _).trans ?_
    change ‖∫ y in multiplierKernelCell, ‖V n y‖‖ ≤ _
    apply norm_setIntegral_le_of_norm_le_const multiplierKernelCell_measure_lt_top
    intro y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hVbound n y hy
  -- the summable bound `u` allows the exchange of the sum over the lattice and the integral
  have hsum : Summable (fun n => ∫ y, ‖V n y‖ ∂μ) :=
    ((hu.mul_right M).mul_right ((volume : Measure Vec3).real multiplierKernelCell)).of_nonneg_of_le
      (fun n => integral_nonneg fun y => norm_nonneg (V n y)) hnorm
  rw [hswitch, hinter, integral_tsum_of_summable_integral_norm hV hsum]
  apply setIntegral_congr_fun multiplierKernelCell_measurable
  intro y hy
  have hsumK : Summable (fun n : Freq => K (x - y + latticeVector n)) :=
    Summable.of_norm_bounded hu (fun n => hbound n y hy)
  exact ((ContinuousLinearMap.apply ℂ F (f y)).map_tsum hsumK).symm

end FundamentalCell

section PeriodicKernel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
local notation "Freq" => (Fin 3 → ℤ)

/-- One dyadic Euclidean kernel for the compact symbol before periodization: the function
`y ↦ 2³ʲ K(2ʲ y)`, where `K` is the inverse Fourier transform of the Schwartz symbol `σ`. It is
the kernel on `ℝ³` of the multiplier with the symbol `σ(ξ/2ʲ)`. -/
def dyadicEuclideanMultiplierKernel (σ : 𝓢(Vec3, F)) (j : ℕ) : Vec3 → F :=
  scaledMultiplierKernel ((2 : ℝ) ^ j) (𝓕⁻ σ : 𝓢(Vec3, F))

/-- Each dyadic Euclidean kernel is a smooth function on `ℝ³`. -/
theorem contDiff_dyadicEuclideanMultiplierKernel (σ : 𝓢(Vec3, F)) (j : ℕ) :
    ContDiff ℝ ∞ (dyadicEuclideanMultiplierKernel σ j) := by
  unfold dyadicEuclideanMultiplierKernel scaledMultiplierKernel
  exact ((𝓕⁻ σ : 𝓢(Vec3, F)).smooth ⊤ |>.comp
    (contDiff_id.const_smul ((2 : ℝ) ^ j))).const_smul (((2 : ℝ) ^ j) ^ 3)

/-- The periodic kernel of one dyadic block: the sum over the lattice `ℤ³` of the translates of
the dyadic Euclidean kernel of scale `2ʲ`. -/
def dyadicPeriodicMultiplierBlock (σ : 𝓢(Vec3, F)) (j : ℕ) (x : Vec3) : F :=
  ∑' k : Freq, dyadicEuclideanMultiplierKernel σ j (x + latticeVector k)

/-- The periodic kernel on the complement of the singular lattice is the sum
of the translated Euclidean kernels over dyadic scales and lattice points:
`x ↦ ∑' (j, n), Kⱼ(x + n)` with `Kⱼ(y) = 2³ʲ K(2ʲ y)` and `K` the inverse Fourier transform of
the Schwartz symbol `σ`. For `σ` the annular piece of a symbol, the multiplier acts between
separated points by this kernel
(`eval_homogeneousHalfHolderMultiplier_eq_periodicFarIntegral`). The series converges away from
the lattice. At a lattice point it need not converge, and the value there is not used. -/
def dyadicPeriodicMultiplierKernel (σ : 𝓢(Vec3, F)) (x : Vec3) : F :=
  ∑' i : ℕ × Freq, dyadicEuclideanMultiplierKernel σ i.1 (x + latticeVector i.2)

private theorem norm_iteratedFDeriv_dyadicEuclideanMultiplierKernel_le
    (σ : 𝓢(Vec3, F)) (d p j : ℕ) (x : Vec3) :
    ‖iteratedFDeriv ℝ d (dyadicEuclideanMultiplierKernel σ j) x‖ ≤
      multiplierJetDecayConstant d p σ * ((2 : ℝ) ^ j) ^ (3 + d) /
        (1 + (2 : ℝ) ^ j * ‖x‖) ^ p := by
  apply (le_div_iff₀ (by positivity)).2
  simpa only [dyadicEuclideanMultiplierKernel, mul_comm] using
    scaledMultiplierKernel_decay_all σ (Λ := (2 : ℝ) ^ j) (by positivity) d p x

variable [CompleteSpace F]

/-- The kernel jets of a single periodic block are the sums of the translated
Euclidean kernel jets. The block is globally smooth: for a Schwartz symbol with values in a
complex Banach space and every `j`, the block is smooth on all of `ℝ³`, the lattice included, and
its derivative of every order is the sum over the lattice of the derivatives of the translates. -/
theorem contDiff_dyadicPeriodicMultiplierBlock (σ : 𝓢(Vec3, F)) (j : ℕ) :
    ContDiff ℝ ∞ (dyadicPeriodicMultiplierBlock σ j) ∧
      ∀ d x, iteratedFDeriv ℝ d (dyadicPeriodicMultiplierBlock σ j) x =
        ∑' k : Freq, iteratedFDeriv ℝ d (dyadicEuclideanMultiplierKernel σ j)
          (x + latticeVector k) := by
  have hlocal (x : Vec3) : ContDiffAt ℝ ∞ (dyadicPeriodicMultiplierBlock σ j) x ∧
      ∀ d, iteratedFDeriv ℝ d (dyadicPeriodicMultiplierBlock σ j) x =
        ∑' k : Freq, iteratedFDeriv ℝ d (dyadicEuclideanMultiplierKernel σ j)
          (x + latticeVector k) := by
    let U := Metric.ball x 1
    let R := ‖x‖ + 1
    let K := dyadicEuclideanMultiplierKernel σ j
    have hU : IsOpen U := Metric.isOpen_ball
    have hx : x ∈ U := Metric.mem_ball_self zero_lt_one
    have hbound (y : Vec3) (hy : y ∈ U) : ‖y‖ ≤ R := by
      have hdist : ‖y - x‖ ≤ 1 := by
        rw [← dist_eq_norm]
        exact (show dist y x < 1 from hy).le
      exact (norm_le_norm_add_norm_sub x y).trans (by
        simpa only [norm_sub_rev] using add_le_add_right hdist ‖x‖)
    have hmaj (d : ℕ) :
        ∃ b : Freq → ℝ, Summable b ∧ ∀ (k : Freq) (y : Vec3), y ∈ U →
          ‖iteratedFDeriv ℝ d (fun z => K (z + latticeVector k)) y‖ ≤ b k := by
      let p := d + 4
      let C := multiplierJetDecayConstant d p σ * ((2 : ℝ) ^ j) ^ (3 + d)
      have hC : 0 ≤ C :=
        mul_nonneg (multiplierJetDecayConstant_nonneg d p σ) (by positivity)
      obtain ⟨b, hb, hh⟩ := exists_summable_bound_lattice_translates
        (iteratedFDeriv ℝ d K) p C R ((2 : ℝ) ^ j) (by omega) hC (by positivity)
        (one_le_pow₀ (by norm_num)) (norm_iteratedFDeriv_dyadicEuclideanMultiplierKernel_le σ d p j)
      refine ⟨b, hb, fun k y hy => ?_⟩
      rw [iteratedFDeriv_comp_add_right]
      exact hh k y (hbound y hy)
    choose b hb hb' using hmaj
    have hcd (k : Freq) : ContDiff ℝ ∞ (fun z => K (z + latticeVector k)) :=
      (contDiff_dyadicEuclideanMultiplierKernel σ j).comp (contDiff_id.add contDiff_const)
    have ht := contDiffOn_tsum_of_jet_majorants hU hcd hb hb'
    refine ⟨ht.1.contDiffAt (hU.mem_nhds hx), fun d => ?_⟩
    change iteratedFDeriv ℝ d (fun z => ∑' k : Freq, K (z + latticeVector k)) x = _
    simpa only [iteratedFDeriv_comp_add_right] using ht.2 d hx
  exact ⟨contDiff_iff_contDiffAt.mpr fun x => (hlocal x).1, fun d x => (hlocal x).2 d⟩

omit [CompleteSpace F] in
/-- On a bounded and periodically separated set, the translated derivatives are
uniformly dominated by a summable sequence over scales and lattice translates: for every order
`d`, every `R ≥ 0` and every `ρ > 0` there is a summable `b` on `ℕ × ℤ³` that bounds the norm of
`Dᵈ Kⱼ(x + n)` by `b (j, n)` for all `x` with `‖x‖ ≤ R` at distance at least `ρ` from the
lattice. -/
theorem exists_jet_majorant_dyadicPeriodicMultiplierKernel (σ : 𝓢(Vec3, F))
    (d : ℕ) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ) :
    ∃ b : ℕ × Freq → ℝ, Summable b ∧
      ∀ (i : ℕ × Freq) (x : Vec3), ‖x‖ ≤ R → (∀ k : Freq, ρ ≤ ‖x + latticeVector k‖) →
        ‖iteratedFDeriv ℝ d (dyadicEuclideanMultiplierKernel σ i.1)
          (x + latticeVector i.2)‖ ≤ b i := by
  have h := exists_summable_bound_dyadic_lattice_translates
    (fun j => iteratedFDeriv ℝ d (dyadicEuclideanMultiplierKernel σ j)) d
    (multiplierJetDecayConstant d (d + 4) σ) R ρ
    (multiplierJetDecayConstant_nonneg d (d + 4) σ) hR hρ
    (norm_iteratedFDeriv_dyadicEuclideanMultiplierKernel_le σ d (d + 4))
  exact h

private theorem norm_add_latticeVector_eq_dist_neg (x : Vec3) (k : Freq) :
    ‖x + latticeVector k‖ = dist (latticeVector (-k)) x := by
  have h : latticeVector (-k) = -latticeVector k :=
    PiLp.ext fun i => Int.cast_neg (k i)
  rw [h, dist_comm, dist_eq_norm, sub_neg_eq_add]

/-- Every compact set off the lattice has a bounded open neighborhood with a
single positive separation from all lattice translates of the origin: there are an open `U ⊇ S`
and numbers `R ≥ 0`, `ρ > 0` such that every `x ∈ U` has `‖x‖ ≤ R` and `‖x + n‖ ≥ ρ` for every
lattice vector `n`. -/
theorem exists_bounded_separated_offOrigin_neighborhood {S : Set Vec3}
    (hS : IsCompact S) (hSo : S ⊆ offOrigin) :
    ∃ U : Set Vec3, IsOpen U ∧ S ⊆ U ∧ ∃ R ρ : ℝ, 0 ≤ R ∧ 0 < ρ ∧
      ∀ x ∈ U, ‖x‖ ≤ R ∧ ∀ k : Freq, ρ ≤ ‖x + latticeVector k‖ := by
  obtain ⟨r, hr, hcompact, _, _, _, hdist⟩ := exists_offOrigin_compact_neighborhood hS hSo
  let U := Metric.thickening (r / 2) S
  obtain ⟨R, hR⟩ := hcompact.isBounded.exists_norm_le
  refine ⟨U, Metric.isOpen_thickening, Metric.self_subset_thickening (half_pos hr) S,
    max 0 R, r / 2, le_max_left _ _, half_pos hr, fun x hx => ⟨?_, ?_⟩⟩
  · exact (hR x (Metric.thickening_subset_cthickening r S
      (Metric.thickening_mono (by linarith) S hx))).trans (le_max_right _ _)
  · intro k
    obtain ⟨y, hy, hyx⟩ := Metric.mem_thickening_iff.mp hx
    rw [norm_add_latticeVector_eq_dist_neg]
    linarith only [hdist y hy (-k), hyx, dist_triangle (latticeVector (-k)) x y,
      dist_comm x y]

/-- The summed periodic kernel is smooth away from the lattice and can be
differentiated term by term there.

For every Schwartz symbol `σ` with values in a complex Banach space, the kernel
`dyadicPeriodicMultiplierKernel σ` is smooth on `offOrigin`, and for every `d` its derivative of
order `d` at a point `x` off the lattice is `∑' (j, n), Dᵈ Kⱼ(x + n)`. This is the statement of
the paper that the kernel of the pressure operator is smooth off the diagonal, on the torus. The
proof: near a point off the lattice the derivatives of the terms have a common summable bound
(`exists_jet_majorant_dyadicPeriodicMultiplierKernel`), so
`contDiffOn_tsum_of_jet_majorants` applies. -/
theorem contDiffOn_dyadicPeriodicMultiplierKernel (σ : 𝓢(Vec3, F)) :
    ContDiffOn ℝ ∞ (dyadicPeriodicMultiplierKernel σ) offOrigin ∧
      ∀ d, EqOn (iteratedFDeriv ℝ d (dyadicPeriodicMultiplierKernel σ))
        (fun x => ∑' i : ℕ × Freq, iteratedFDeriv ℝ d (dyadicEuclideanMultiplierKernel σ i.1)
          (x + latticeVector i.2)) offOrigin := by
  have hlocal (x : Vec3) (hx : x ∈ offOrigin) :
      ContDiffAt ℝ ∞ (dyadicPeriodicMultiplierKernel σ) x ∧
      ∀ d, iteratedFDeriv ℝ d (dyadicPeriodicMultiplierKernel σ) x =
        ∑' i : ℕ × Freq, iteratedFDeriv ℝ d (dyadicEuclideanMultiplierKernel σ i.1)
          (x + latticeVector i.2) := by
    obtain ⟨U, hU, hxU, R, ρ, hR, hρ, hsep⟩ :=
      exists_bounded_separated_offOrigin_neighborhood (isCompact_singleton (x := x))
        (singleton_subset_iff.mpr hx)
    have hmaj (d : ℕ) :
        ∃ b : ℕ × Freq → ℝ, Summable b ∧ ∀ (i : ℕ × Freq) (y : Vec3), y ∈ U →
          ‖iteratedFDeriv ℝ d
            (fun z => dyadicEuclideanMultiplierKernel σ i.1 (z + latticeVector i.2)) y‖ ≤ b i := by
      obtain ⟨b, hb, hh⟩ := exists_jet_majorant_dyadicPeriodicMultiplierKernel σ d hR hρ
      refine ⟨b, hb, fun i y hy => ?_⟩
      rw [iteratedFDeriv_comp_add_right]
      exact hh i y (hsep y hy).1 (hsep y hy).2
    choose b hb hb' using hmaj
    have hcd (i : ℕ × Freq) :
        ContDiff ℝ ∞ (fun z => dyadicEuclideanMultiplierKernel σ i.1 (z + latticeVector i.2)) :=
      (contDiff_dyadicEuclideanMultiplierKernel σ i.1).comp (contDiff_id.add contDiff_const)
    have ht := contDiffOn_tsum_of_jet_majorants hU hcd hb hb'
    have hx' : x ∈ U := hxU (mem_singleton x)
    refine ⟨ht.1.contDiffAt (hU.mem_nhds hx'), fun d => ?_⟩
    change iteratedFDeriv ℝ d (fun z => ∑' i : ℕ × Freq,
      dyadicEuclideanMultiplierKernel σ i.1 (z + latticeVector i.2)) x = _
    simpa only [iteratedFDeriv_comp_add_right] using ht.2 d hx'
  exact ⟨isOpen_offOrigin.contDiffOn_iff.mpr (fun x hx => (hlocal x hx).1),
    fun d _ hx => (hlocal _ hx).2 d⟩

/-- Use the fixed annular partition of the half-Hölder multiplier to select
its periodic kernel off the diagonal: for a symbol `A` that is smooth away from zero, the
periodic kernel `dyadicPeriodicMultiplierKernel` of the annular piece of `A`, the piece from
which `homogeneousHalfHolderMultiplier` builds its dyadic blocks. -/
def homogeneousOffOriginMultiplierKernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : Vec3 → E →L[ℂ] F} (hA : ContDiffOn ℝ ∞ A ({0}ᶜ : Set Vec3)) : Vec3 → E →L[ℂ] F :=
  dyadicPeriodicMultiplierKernel
    ((annularLocalize_compact dyadicMultiplierCutoff_zero A).toSchwartzMap
      (annularLocalize_smooth dyadicMultiplierCutoff_smooth dyadicMultiplierCutoff_unit hA))

end PeriodicKernel

section FarKernel

variable {G A B : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The action of a `d`-linear map with values in `G` on a vector of `A` through a bilinear map
`L : G → A → B`: it sends `M` and `a` to the `d`-linear map `w ↦ L (M w) a`. It lets the
derivative of order `d` of an operator-valued kernel act on a tensor. -/
def kernelJetAction (d : ℕ) (L : G →L[ℝ] A →L[ℝ] B) :
    (Vec3 [×d]→L[ℝ] G) →L[ℝ] A →L[ℝ] (Vec3 [×d]→L[ℝ] B) :=
  ((ContinuousLinearMap.flipMultilinearEquiv ℝ (fun _ : Fin d => Vec3) A B).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin d => Vec3) G
        (A →L[ℝ] B) L)

@[simp] private theorem kernelJetAction_apply (d : ℕ) (L : G →L[ℝ] A →L[ℝ] B)
    (M : Vec3 [×d]→L[ℝ] G) (a : A) (w : Fin d → Vec3) :
    kernelJetAction d L M a w = L (M w) a :=
  rfl

/-- The separated kernel for a spatial jet, with an optional real linear
action on its output: the derivative of order `d` of the periodic kernel at `x - y`, acting on
a source vector through `L`. It is the kernel of the derivative of order `d` in `x` of the far
integral. -/
def periodicFarMultiplierJet (σ : 𝓢(Vec3, G)) (L : G →L[ℝ] A →L[ℝ] B)
    (d : ℕ) (x y : Vec3) : A →L[ℝ] (Vec3 [×d]→L[ℝ] B) :=
  kernelJetAction d L (iteratedFDeriv ℝ d (dyadicPeriodicMultiplierKernel σ) (x - y))

variable [CompleteSpace G]

private theorem continuousOn_iteratedFDeriv_dyadicPeriodicMultiplierKernel
    (σ : 𝓢(Vec3, G)) (d : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ d (dyadicPeriodicMultiplierKernel σ)) offOrigin := by
  intro x hx
  exact (((contDiffOn_dyadicPeriodicMultiplierKernel σ).1.contDiffAt
    (isOpen_offOrigin.mem_nhds hx)).continuousAt_iteratedFDeriv (k := d)
      (mod_cast (le_top : (d : ℕ∞) ≤ ⊤))).continuousWithinAt

private theorem hasFDerivAt_periodicFarMultiplierJet
    (σ : 𝓢(Vec3, G)) (L : G →L[ℝ] A →L[ℝ] B) (d : ℕ)
    {x y : Vec3} (hxy : x - y ∈ offOrigin) (a : A) :
    HasFDerivAt (fun z => periodicFarMultiplierJet σ L d z y a)
      (periodicFarMultiplierJet σ L (d + 1) x y a).curryLeft x := by
  let K := dyadicPeriodicMultiplierKernel σ
  let P : (Vec3 [×d]→L[ℝ] G) →L[ℝ] (Vec3 [×d]→L[ℝ] B) :=
    (ContinuousLinearMap.apply ℝ (Vec3 [×d]→L[ℝ] B) a).comp (kernelJetAction d L)
  have hd := ((contDiffOn_dyadicPeriodicMultiplierKernel σ).1.contDiffAt
    (isOpen_offOrigin.mem_nhds hxy)).differentiableAt_iteratedFDeriv
      (mod_cast ENat.natCast_lt_top d)
  have hbase : HasFDerivAt (iteratedFDeriv ℝ d K)
      (iteratedFDeriv ℝ (d + 1) K (x - y)).curryLeft (x - y) := by
    have h := hd.hasFDerivAt
    rw [fderiv_iteratedFDeriv] at h
    exact h
  have h := P.hasFDerivAt.comp x (hbase.comp x ((hasFDerivAt_id x).sub_const y))
  have hclm : P.comp ((iteratedFDeriv ℝ (d + 1) K (x - y)).curryLeft.comp
      (ContinuousLinearMap.id ℝ Vec3)) = (periodicFarMultiplierJet σ L (d + 1) x y a).curryLeft := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousMultilinearMap.ext
    intro w
    rfl
  rw [hclm] at h
  exact h

/-- Actual annular multiplier kernel jets satisfy the hypotheses of the
separated pressure integral on a common open neighborhood of the target.

Let `K` and `S` be compact with `x - y` off the lattice for all `x ∈ K` and `y ∈ S`, and let `μ`
be a measure on `ℝ³`. Then there is an open `U ⊇ K` such that, for the measure `μ` restricted to
`S` and every order `d`: the kernel `periodicFarMultiplierJet σ L d x` is measurable in `y` for
`x ∈ U`; it is bounded uniformly in `x ∈ U` and almost every `y`; and its derivative in `x` is the
kernel of order `d + 1`. These are the three hypotheses of
`contDiffOn_farKernelIntegral_of_spatial_jets`. -/
theorem exists_periodicFarMultiplierJet_bounds
    (σ : 𝓢(Vec3, G)) (L : G →L[ℝ] A →L[ℝ] B) {K S : Set Vec3}
    (hK : IsCompact K) (hS : IsCompact S)
    (hsep : ∀ x ∈ K, ∀ y ∈ S, x - y ∈ offOrigin)
    (μ : Measure Vec3) :
    ∃ U : Set Vec3, IsOpen U ∧ K ⊆ U ∧
      (∀ d x, x ∈ U → AEStronglyMeasurable
        (periodicFarMultiplierJet σ L d x) (μ.restrict S)) ∧
      (∀ d, ∃ M : ℝ, ∀ᵐ y ∂(μ.restrict S), ∀ x ∈ U,
        ‖periodicFarMultiplierJet σ L d x y‖ ≤ M) ∧
      (∀ d, ∀ᵐ y ∂(μ.restrict S), ∀ x ∈ U, ∀ a : A,
        HasFDerivAt (fun z => periodicFarMultiplierJet σ L d z y a)
          (periodicFarMultiplierJet σ L (d + 1) x y a).curryLeft x) := by
  obtain ⟨r, hr, hdist⟩ := exists_periodically_separated_neighborhood hK hS hsep
  let U := Metric.thickening r K
  let V := Metric.cthickening r K
  have hUV : U ⊆ V := Metric.thickening_subset_cthickening r K
  have hV : IsCompact V := hK.cthickening
  have hs : ∀ x ∈ V, ∀ y ∈ S, x - y ∈ offOrigin := by
    intro x hx y hy
    rintro ⟨n, h⟩
    have hn := hdist x hx y hy n
    rw [h, dist_self] at hn
    exact hr.not_gt hn
  have hc (d : ℕ) : ContinuousOn
      (fun p : Vec3 × Vec3 => iteratedFDeriv ℝ d (dyadicPeriodicMultiplierKernel σ) (p.1 - p.2))
      (V ×ˢ S) := (continuousOn_iteratedFDeriv_dyadicPeriodicMultiplierKernel σ d).comp
        (continuous_fst.sub continuous_snd).continuousOn (fun _ hp => hs _ hp.1 _ hp.2)
  refine ⟨U, Metric.isOpen_thickening, Metric.self_subset_thickening hr K, ?_, ?_, ?_⟩
  · intro d x hx
    exact (kernelJetAction d L).continuous.comp_aestronglyMeasurable
      (((hc d).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hy => ⟨hUV hx, hy⟩)).aestronglyMeasurable_of_isCompact hS hS.isClosed.measurableSet)
  · intro d
    obtain ⟨M, hM⟩ := (hV.prod hS).exists_bound_of_continuousOn (hc d)
    refine ⟨‖L‖ * M, ?_⟩
    filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with y hy x hx
    let J := iteratedFDeriv ℝ d (dyadicPeriodicMultiplierKernel σ) (x - y)
    have hJ : ‖J‖ ≤ M := hM (x, y) ⟨hUV hx, hy⟩
    have hM₀ := (norm_nonneg J).trans hJ
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro a
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro z
    change ‖kernelJetAction d L J a z‖ ≤ _
    rw [kernelJetAction_apply]
    calc
      _ ≤ (‖L‖ * (M * ∏ i, ‖z i‖)) * ‖a‖ :=
        (L (J z)).le_of_opNorm_le (L.le_opNorm_of_le (J.le_of_opNorm_le hJ z)) a
      _ = _ := by ring
  · intro d
    filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with y hy x hx a
    exact hasFDerivAt_periodicFarMultiplierJet σ L d (hs x (hUV hx) y hy) a

end FarKernel

section MultiplierAgreement

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] in
private theorem operatorLiftConvolution_dyadic_eq_periodicBlock
    (σ : 𝓢(Vec3, E →L[ℂ] F)) (j : ℕ)
    (f : Vec3 → E) (hf : Continuous f) (hfper : SpatiallyPeriodic f)
    (x : Vec3) (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) :
    operatorLiftConvolution (dyadicEuclideanMultiplierKernel σ j) f x =
      ∫ y in multiplierKernelCell, (dyadicPeriodicMultiplierBlock σ j (x - y)) (f y) := by
  let K := dyadicEuclideanMultiplierKernel σ j
  have hK : Integrable K :=
    integrable_scaledMultiplierKernel (by positivity) (𝓕⁻ σ : 𝓢(Vec3, E →L[ℂ] F)).integrable
  have hC : 0 ≤ multiplierJetDecayConstant 0 4 σ * ((2 : ℝ) ^ j) ^ (3 + 0) :=
    mul_nonneg (multiplierJetDecayConstant_nonneg 0 4 σ) (by positivity)
  have hcompact : IsCompact ((fun y : Vec3 => x - y) '' closure multiplierKernelCell) :=
    isCompact_closure_multiplierKernelCell.image (continuous_const.sub continuous_id)
  obtain ⟨R, hR⟩ := hcompact.isBounded.exists_norm_le
  obtain ⟨u, hu, hub⟩ := exists_summable_bound_lattice_translates K 4
    (multiplierJetDecayConstant 0 4 σ * ((2 : ℝ) ^ j) ^ (3 + 0))
    (max 0 R) ((2 : ℝ) ^ j) (by omega) hC (le_max_left _ _) (one_le_pow₀ (by norm_num)) (fun y => by
      simpa only [norm_iteratedFDeriv_zero] using
        norm_iteratedFDeriv_dyadicEuclideanMultiplierKernel_le σ 0 4 j y)
  refine operatorLiftConvolution_eq_integral_periodized K hK
    (contDiff_dyadicEuclideanMultiplierKernel σ j).continuous f hf hfper x hM hu (fun n y hy => ?_)
  exact hub n (x - y) ((hR _ ⟨y, subset_closure hy, rfl⟩).trans (le_max_right _ _))

/-- On separated data the bounded half-Hölder multiplier with zero constant
mode is exactly the integral of its summed periodic dyadic kernel.

Let `A` be an operator-valued symbol on `ℝ³` that is smooth away from zero, with `A 0 = 0`, and
let `f` be a `C^(0,1/2)` field on the torus. Let `x` be a point and `S` a compact set such that
`x - y` is off the lattice for every `y ∈ S`, and suppose that `f` vanishes at the points of the
cell outside `S`. Then the value at `x` of the multiplier of `A` applied to `f` is the integral
over `S ∩ multiplierKernelCell` of `homogeneousOffOriginMultiplierKernel hA (x - y)` applied to
`f(y)`. This identity turns the Fourier definition of the pressure into an integral with a
smooth kernel, to which the `L¹` estimate applies. The proof: the multiplier is the sum of its
dyadic blocks, each block is a convolution on `ℝ³`, hence an integral over the cell against the
periodized kernel of the block; on `S` the kernels of the blocks are summable, so the sum over
the blocks may be taken inside the integral. -/
theorem eval_homogeneousHalfHolderMultiplier_eq_periodicFarIntegral
    {A : Vec3 → E →L[ℂ] F} (hA : ContDiffOn ℝ ∞ A ({0}ᶜ : Set Vec3)) (hA0 : A 0 = 0)
    (f : HalfHolder (UnitAddTorus (Fin 3)) E) (x : Vec3) {S : Set Vec3} (hS : IsCompact S)
    (hsep : ∀ y ∈ S, x - y ∈ offOrigin)
    (hvanish : ∀ y ∈ multiplierKernelCell, y ∉ S → HalfHolder.eval (toUnitTorus y) f = 0) :
    HalfHolder.eval (toUnitTorus x)
      (homogeneousHalfHolderMultiplier dyadicMultiplierCutoff_smooth
        dyadicMultiplierCutoff_unit dyadicMultiplierCutoff_zero hA f) =
      ∫ y in S ∩ multiplierKernelCell,
        (homogeneousOffOriginMultiplierKernel hA (x - y)) (HalfHolder.eval (toUnitTorus y) f) := by
  -- the periodic lift `g` of `f` to `ℝ³`: continuous, periodic and bounded
  let g := fun y => continuousHalfHolder f (toUnitTorus y)
  have hq : Continuous toUnitTorus := continuous_pi fun i =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)
  have hg : Continuous g := (continuousHalfHolder f).continuous.comp hq
  have hgper : SpatiallyPeriodic g := by
    intro n y
    exact congrArg (continuousHalfHolder f) ((toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩)
  let M := ‖continuousHalfHolder f‖
  have hM : ∀ y, ‖g y‖ ≤ M := fun y => (continuousHalfHolder f).norm_coe_le_norm (toUnitTorus y)
  let hc := annularLocalize_compact dyadicMultiplierCutoff_zero A
  let hs := annularLocalize_smooth dyadicMultiplierCutoff_smooth dyadicMultiplierCutoff_unit hA
  -- a summable bound `b` for the kernels of all blocks and translates at the points `x - y`
  let σ := hc.toSchwartzMap hs
  let T := S ∩ multiplierKernelCell
  let D := (fun y : Vec3 => x - y) '' S
  have hD : IsCompact D := hS.image (continuous_const.sub continuous_id)
  have hDo : D ⊆ offOrigin := by
    rintro z ⟨y, hy, rfl⟩
    exact hsep y hy
  obtain ⟨U, _, hDU, R, ρ, hR, hρ, hloc⟩ := exists_bounded_separated_offOrigin_neighborhood hD hDo
  obtain ⟨b, hb, hb'⟩ := exists_jet_majorant_dyadicPeriodicMultiplierKernel σ 0 hR hρ
  have hbound (y : Vec3) (hy : y ∈ S) (i : ℕ × (Fin 3 → ℤ)) :
      ‖dyadicEuclideanMultiplierKernel σ i.1 (x - y + latticeVector i.2)‖ ≤ b i := by
    have hxy := hloc _ (hDU ⟨y, hy, rfl⟩)
    simpa only [norm_iteratedFDeriv_zero] using hb' i (x - y) hxy.1 hxy.2
  -- the integrand `V j` of the block `j`, with integrals over `T` that are summable in `j`
  let V := fun j (y : Vec3) => (dyadicPeriodicMultiplierBlock σ j (x - y)) (g y)
  have hVcont (j : ℕ) : Continuous (V j) :=
    (((contDiff_dyadicPeriodicMultiplierBlock σ j).1.continuous).comp
      (continuous_const.sub continuous_id)).clm_apply hg
  have hVi (j : ℕ) : IntegrableOn (V j) T :=
    ((hVcont j).continuousOn.integrableOn_compact hS).mono_set inter_subset_left
  have hTfin : (volume : Measure Vec3) T < ⊤ :=
    (measure_mono inter_subset_left).trans_lt hS.measure_lt_top
  have hVb (j : ℕ) (y : Vec3) (hy : y ∈ S) : ‖V j y‖ ≤ (∑' n, b (j, n)) * M := by
    have hpt := fun n : Fin 3 → ℤ => hbound y hy (j, n)
    have hn := (hb.prod_factor j).of_nonneg_of_le (fun _ => norm_nonneg _) hpt
    refine ((dyadicPeriodicMultiplierBlock σ j (x - y)).le_opNorm_of_le (hM y)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hpt (hb.prod_factor j))
  have hNormSum : Summable (fun j => ∫ y in T, ‖V j y‖) := by
    apply ((hb.prod.mul_right M).mul_right (volume.real T)).of_nonneg_of_le
      (fun j => integral_nonneg fun _ => norm_nonneg _)
    intro j
    refine (le_abs_self _).trans ?_
    change ‖∫ y in T, ‖V j y‖‖ ≤ _
    apply norm_setIntegral_le_of_norm_le_const hTfin
    intro y hy
    simpa only [Real.norm_of_nonneg (norm_nonneg (V j y))] using hVb j y hy.1
  have hIntegralSum : Summable (fun j => ∫ y in T, V j y) :=
    Summable.of_norm_bounded hNormSum (fun j => norm_integral_le_integral_norm _)
  -- the sum over the blocks of these integrals is the integral against the summed kernel
  have hsum : (∑' j, ∫ y in T, V j y) =
      ∫ y in T, (dyadicPeriodicMultiplierKernel σ (x - y)) (g y) := by
    rw [integral_tsum_of_summable_integral_norm hVi hNormSum]
    apply setIntegral_congr_fun (hS.isClosed.measurableSet.inter multiplierKernelCell_measurable)
    intro y hy
    have hpair := Summable.of_norm_bounded hb (hbound y hy.1)
    let L := ContinuousLinearMap.apply ℂ F (g y)
    calc
      _ = L (∑' j, dyadicPeriodicMultiplierBlock σ j (x - y)) :=
        (L.map_tsum hpair.prod).symm
      _ = _ := congrArg L (hpair.tsum_prod' hpair.prod_factor).symm
  -- the block `j` at `x` is the integral of `V j` over `T`: `g` vanishes on the cell off `S`
  have hcell (j : ℕ) : operatorLiftConvolution (dyadicEuclideanMultiplierKernel σ j) g x =
      ∫ y in T, V j y := by
    rw [operatorLiftConvolution_dyadic_eq_periodicBlock σ j g hg hgper x M hM]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero multiplierKernelCell_measurable inter_subset_right
    intro y hy
    have hzero : g y = 0 := hvanish y hy.1 (fun hyS => hy.2 ⟨hyS, hy.1⟩)
    rw [hzero, map_zero]
  -- the partial sums of the blocks converge both to the multiplier at `x` and to the integral
  have hVlimit := hIntegralSum.hasSum.tendsto_sum_nat
  rw [hsum] at hVlimit
  have hblocks := tendsto_operatorLiftConvolution_compactSymbolDyadicBlocks
    (fun z hz => dyadicMultiplierCutoff_zero z hz.le) dyadicMultiplierCutoff_smooth
    dyadicMultiplierCutoff_unit hc hs
    (annularLocalize_zero_of_small dyadicMultiplierCutoff_unit A 0 (by norm_num))
    (fun z hz => annularLocalize_zero_of_large dyadicMultiplierCutoff_zero A z (by linarith)) f x
  change Tendsto (fun N => ∑ j ∈ Finset.range N,
    operatorLiftConvolution (dyadicEuclideanMultiplierKernel σ j) g x) atTop
    (𝓝 (HalfHolder.eval (toUnitTorus x)
      ((homogeneousDyadicBlocks dyadicMultiplierCutoff_smooth dyadicMultiplierCutoff_unit
        dyadicMultiplierCutoff_zero hA).toMultiplier f))) at hblocks
  simp_rw [hcell] at hblocks
  have hzero : HalfHolder.eval (toUnitTorus x)
      (homogeneousHalfHolderMultiplier dyadicMultiplierCutoff_smooth
        dyadicMultiplierCutoff_unit dyadicMultiplierCutoff_zero hA f) =
      HalfHolder.eval (toUnitTorus x)
        ((homogeneousDyadicBlocks dyadicMultiplierCutoff_smooth dyadicMultiplierCutoff_unit
          dyadicMultiplierCutoff_zero hA).toMultiplier f) := by
    simp [homogeneousHalfHolderMultiplier, hA0]
  rw [hzero]
  exact tendsto_nhds_unique hblocks hVlimit

end MultiplierAgreement

section PressureTensor

open ContinuousLinearMap UnitAddTorus

/-- Complex coordinates of a spatial tensor: the `3 × 3` arrays of complex numbers, with the sup
norm of the entries. The tensor `u ⊗ u` of a real velocity is written in these coordinates, so
that the complex Fourier multipliers apply to it. -/
abbrev ComplexPressureTensor := Fin 3 → Fin 3 → ℂ

/-- Take the real part of the output of an operator on complex tensor coordinates: the real
linear map that sends a complex linear form `K` on tensors to the real linear form
`A ↦ Re (K A)`. -/
def pressureTensorRealOutput :
    (ComplexPressureTensor →L[ℂ] ℂ) →L[ℝ] (ComplexPressureTensor →L[ℝ] ℝ) :=
  ((compL ℝ ComplexPressureTensor ℂ ℝ) Complex.reCLM).comp
    (restrictScalarsL ℂ ComplexPressureTensor ℂ ℝ ℝ)

/-- The real output of a form `K` on a tensor `A` is the real part of `K A`. -/
@[simp] theorem pressureTensorRealOutput_apply
    (K : ComplexPressureTensor →L[ℂ] ℂ) (A : ComplexPressureTensor) :
    pressureTensorRealOutput K A = (K A).re := rfl

/-- The entry `A ↦ A i j` of a complex tensor, as a continuous linear form. -/
def complexPressureTensorEntry (i j : Fin 3) : ComplexPressureTensor →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
    (ContinuousLinearMap.proj i : ComplexPressureTensor →L[ℂ] (Fin 3 → ℂ))

/-- The number `ξᵢ ξⱼ / ‖ξ‖²`, the entry `(i, j)` of the orthogonal projection on the direction
of `ξ`. Up to the sign it is the symbol of `Δ⁻¹ ∂ᵢ∂ⱼ`. At `ξ = 0` it is zero. -/
def pressureTensorWeight (ξ : Vec3) (i j : Fin 3) : ℝ :=
  (ξ i * ξ j) / ‖ξ‖ ^ 2

private theorem contDiffOn_pressureTensorWeight (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun ξ => pressureTensorWeight ξ i j) ({0}ᶜ : Set Vec3) := by
  have hcoord (a : Fin 3) : ContDiff ℝ ∞ (fun ξ : Vec3 => ξ a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff
  have hsquared : ContDiff ℝ ∞ (fun ξ : Vec3 => ‖ξ‖ ^ 2) := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    exact ContDiff.sum fun a _ => (hcoord a).pow 2
  refine ((hcoord i).mul (hcoord j)).contDiffOn.div hsquared.contDiffOn ?_
  intro ξ hξ
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (by simpa using hξ))

private theorem pressureTensorWeight_pos_smul {c : ℝ} (hc : 0 < c) (ξ : Vec3) (i j : Fin 3) :
    pressureTensorWeight (c • ξ) i j = pressureTensorWeight ξ i j := by
  simp only [pressureTensorWeight, PiLp.smul_apply, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc, mul_pow]
  rw [show c * ξ i * (c * ξ j) = c ^ 2 * (ξ i * ξ j) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]

/-- The pressure symbol −Δ⁻¹ div div, with zero value at frequency zero: the linear form
`A ↦ -∑ᵢⱼ (ξᵢ ξⱼ / ‖ξ‖²) Aᵢⱼ` on complex tensors. If `Δp = -div div A` and `p` has mean zero on
the torus, the Fourier coefficient of `p` at a frequency `k` is this form at `ξ = k` applied to
the coefficient of `A`. The symbol is smooth away from `ξ = 0` and homogeneous of degree zero, so
it has a bounded multiplier on `C^(0,1/2)` (`complexPressureTensorMultiplier`). -/
def pressureTensorSymbol (ξ : Vec3) : ComplexPressureTensor →L[ℂ] ℂ :=
  -∑ i : Fin 3, ∑ j : Fin 3, (pressureTensorWeight ξ i j : ℂ) • complexPressureTensorEntry i j

/-- The pressure symbol at `ξ` applied to a tensor `A` is `-∑ᵢⱼ (ξᵢ ξⱼ / ‖ξ‖²) Aᵢⱼ`. -/
theorem pressureTensorSymbol_apply (ξ : Vec3) (A : ComplexPressureTensor) :
    pressureTensorSymbol ξ A = -∑ i : Fin 3, ∑ j : Fin 3,
      ((ξ i * ξ j / ‖ξ‖ ^ 2 : ℝ) : ℂ) * A i j := by
  simp [pressureTensorSymbol, pressureTensorWeight, complexPressureTensorEntry, _root_.sum_apply]

/-- The pressure symbol vanishes at the zero frequency: the pressure has mean zero. -/
@[simp] theorem pressureTensorSymbol_zero : pressureTensorSymbol 0 = 0 := by
  ext A
  simp [pressureTensorSymbol_apply]

/-- The pressure symbol is an even function of the frequency. -/
@[simp] theorem pressureTensorSymbol_neg (ξ : Vec3) : pressureTensorSymbol (-ξ) = pressureTensorSymbol ξ := by
  ext A
  simp [pressureTensorSymbol_apply]

/-- The pressure symbol is homogeneous of degree zero: it does not change when the frequency
is multiplied by a positive number. -/
theorem pressureTensorSymbol_pos_smul (c : ℝ) (hc : 0 < c) (ξ : Vec3) :
    pressureTensorSymbol (c • ξ) = pressureTensorSymbol ξ := by
  simp only [pressureTensorSymbol, pressureTensorWeight_pos_smul hc]

/-- The pressure symbol is a smooth function of the frequency away from zero. -/
theorem contDiffOn_pressureTensorSymbol :
    ContDiffOn ℝ ∞ pressureTensorSymbol ({0}ᶜ : Set Vec3) := by
  unfold pressureTensorSymbol
  refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_).neg
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_pressureTensorWeight i j)).smul contDiffOn_const

private theorem pressureTensorWeight_lattice (k : Fin 3 → ℤ) (i j : Fin 3) :
    (pressureTensorWeight (latticeVector k) i j : ℂ) =
      fourierDerivativeSymbol k i * fourierDerivativeSymbol k j * inverseLaplacianMode k := by
  have hnorm : ‖latticeVector k‖ ^ 2 = frequencyNormSq k := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [pressureTensorWeight, hnorm]
  have hcoords (a : Fin 3) : latticeVector k a = (k a : ℝ) := rfl
  simp only [hcoords, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast]
  by_cases hk : k = 0
  · subst k
    simp [fourierDerivativeSymbol]
  · let c : ℂ := 2 * (Real.pi : ℂ)
    have hc : c ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    have hN : (frequencyNormSq k : ℂ) ≠ 0 := by
      exact_mod_cast (frequencyNormSq_pos hk).ne'
    have hprod : (c * Complex.I * (k i : ℂ)) * (c * Complex.I * (k j : ℂ)) =
        -(c ^ 2) * ((k i : ℂ) * (k j : ℂ)) := by
      calc
        _ = c ^ 2 * Complex.I ^ 2 * ((k i : ℂ) * (k j : ℂ)) := by ring
        _ = _ := by rw [Complex.I_sq, mul_neg_one]
    change _ = ((c * Complex.I * (k i : ℂ)) * (c * Complex.I * (k j : ℂ))) *
        (-(c ^ 2 * (frequencyNormSq k : ℂ)))⁻¹
    rw [hprod]
    field_simp

/-- The lattice action is exactly the negative mean-zero Poisson inverse
of the two tensor divergences: at an integer frequency `k` the pressure symbol applied to `A` is
`-m(k) ∑ᵢⱼ (2πi kᵢ)(2πi kⱼ) Aᵢⱼ`, where `m(k) = inverseLaplacianMode k` is the symbol of the
inverse Laplacian, which is zero at `k = 0`. -/
theorem pressureTensorSymbol_lattice_apply (k : Fin 3 → ℤ) (A : ComplexPressureTensor) :
    pressureTensorSymbol (latticeVector k) A =
      -inverseLaplacianMode k * ∑ i : Fin 3, ∑ j : Fin 3,
        fourierDerivativeSymbol k i * fourierDerivativeSymbol k j * A i j := by
  rw [pressureTensorSymbol_apply]
  change (-∑ i : Fin 3, ∑ j : Fin 3,
    (pressureTensorWeight (latticeVector k) i j : ℂ) * A i j) = _
  simp only [pressureTensorWeight_lattice, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The periodic multiplier maps the velocity tensor to its normalized pressure: the bounded
operator on `C^(0,1/2)` fields on the torus with the symbol `pressureTensorSymbol`. It sends a
tensor field `A` to the solution `p` of mean zero of `Δp = -div div A`, with complex values. -/
def complexPressureTensorMultiplier :
    HalfHolder (UnitAddTorus (Fin 3)) ComplexPressureTensor →L[ℝ]
      HalfHolder (UnitAddTorus (Fin 3)) ℂ :=
  homogeneousHalfHolderMultiplier dyadicMultiplierCutoff_smooth dyadicMultiplierCutoff_unit
    dyadicMultiplierCutoff_zero contDiffOn_pressureTensorSymbol

/-- The real pressure obtained from complex coordinates of a real tensor: the real part of
`complexPressureTensorMultiplier`. For `A = u ⊗ u` with a divergence-free velocity `u` it gives
the pressure of mean zero of the Euler equations. -/
def pressureTensorMultiplier :
    HalfHolder (UnitAddTorus (Fin 3)) ComplexPressureTensor →L[ℝ]
      HalfHolder (UnitAddTorus (Fin 3)) ℝ :=
  (HalfHolder.map Complex.reCLM).comp complexPressureTensorMultiplier

/-- The Fourier coefficients of the pressure multiplier applied to a tensor field `f`: at the
frequency `k` the coefficient is `-m(k) ∑ᵢⱼ (2πi kᵢ)(2πi kⱼ) cᵢⱼ(k)`, where `c(k)` is the
coefficient of `f` and `m(k) = inverseLaplacianMode k` the symbol of the inverse Laplacian. So
the multiplier solves the Poisson equation mode by mode. -/
theorem mFourierCoeff_complexPressureTensorMultiplier
    (f : HalfHolder (UnitAddTorus (Fin 3)) ComplexPressureTensor) (k : Fin 3 → ℤ) :
    mFourierCoeff (continuousHalfHolder (complexPressureTensorMultiplier f)) k =
      -inverseLaplacianMode k * ∑ i : Fin 3, ∑ j : Fin 3,
        fourierDerivativeSymbol k i * fourierDerivativeSymbol k j *
          mFourierCoeff (continuousHalfHolder f) k i j := by
  rw [← pressureTensorSymbol_lattice_apply]
  exact mFourierCoeff_homogeneousHalfHolderMultiplier dyadicMultiplierCutoff_smooth
    dyadicMultiplierCutoff_unit dyadicMultiplierCutoff_zero contDiffOn_pressureTensorSymbol
    (fun c hc ξ _ => pressureTensorSymbol_pos_smul c hc ξ) f k

/-- A continuous pressure whose coefficients solve the normalized Poisson equation
is the pressure multiplier applied to the tensor.

Let `f` be a `C^(0,1/2)` tensor field on the torus and `p` a continuous complex function on the
torus, with Fourier coefficients `b(k)` and `c(k)`. If `c(0) = 0` and, for every frequency `k`,
`laplacianMode k * c(k) = -∑ᵢⱼ (2πi kᵢ)(2πi kⱼ) bᵢⱼ(k)`, then the multiplier applied to `f` is
`p`. This identifies the pressure of an Euler solution with the multiplier applied to `u ⊗ u`, so
that the kernel estimates apply to it. The proof compares Fourier coefficients, which determine
a continuous function on the torus. -/
theorem complexPressureTensorMultiplier_eq_of_fourierPoisson
    (f : HalfHolder (UnitAddTorus (Fin 3)) ComplexPressureTensor)
    (p : C(UnitAddTorus (Fin 3), ℂ)) (hmean : mFourierCoeff p 0 = 0)
    (hPoisson : ∀ k : Fin 3 → ℤ, laplacianMode k * mFourierCoeff p k =
      -∑ i : Fin 3, ∑ j : Fin 3, fourierDerivativeSymbol k i * fourierDerivativeSymbol k j *
        mFourierCoeff (continuousHalfHolder f) k i j) :
    continuousHalfHolder (complexPressureTensorMultiplier f) = p := by
  apply eq_of_mFourierCoeff_eq
  intro k
  rw [mFourierCoeff_complexPressureTensorMultiplier]
  by_cases hk : k = 0
  · subst k
    simp [hmean]
  · rw [neg_mul, ← mul_neg, ← hPoisson k, ← mul_assoc, inverseLaplacianMode,
      inv_mul_cancel₀ (laplacianMode_ne_zero hk), one_mul]

/-- The tensor product of real velocities in the complex coordinate space of the symbol: the
bounded bilinear map that sends `u` and `v` to the tensor with the entries `uᵢ vⱼ`. -/
def velocityPressureTensor : Vec3 →L[ℝ] Vec3 →L[ℝ] ComplexPressureTensor := by
  let L : Vec3 →ₗ[ℝ] Vec3 →ₗ[ℝ] ComplexPressureTensor := by
    apply LinearMap.mk₂ ℝ (fun (u v : Vec3) i j => (↑(u i * v j) : ℂ))
    · intro u u' v
      funext i j
      simp [PiLp.add_apply, Pi.add_apply, add_mul]
    · intro c u v
      funext i j
      simp [PiLp.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, mul_assoc]
    · intro u v v'
      funext i j
      simp [PiLp.add_apply, Pi.add_apply, mul_add]
    · intro c u v
      funext i j
      simp [PiLp.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, mul_left_comm]
  refine L.mkContinuous₂ 1 fun u v => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  change ‖((u i * v j : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, norm_mul]
  exact mul_le_mul (PiLp.norm_apply_le u i) (PiLp.norm_apply_le v j)
    (norm_nonneg _) (norm_nonneg _)

/-- The entry `(i, j)` of the tensor of `u` and `v` is `uᵢ vⱼ`. -/
@[simp] theorem velocityPressureTensor_apply (u v : Vec3) (i j : Fin 3) :
    velocityPressureTensor u v i j = (↑(u i * v j) : ℂ) := rfl


/-- Uniform convergence of a scalar derivative controls the corresponding
derivative of its gradient, with one extra scalar derivative. -/
theorem tendstoUniformlyOn_iteratedFDeriv_gradient
    {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {l : Filter ι} {U : Set X} {f : ι → X → ℝ} {g : X → ℝ} (d : ℕ)
    (h : TendstoUniformlyOn (fun i => iteratedFDeriv ℝ (d + 1) (f i))
      (iteratedFDeriv ℝ (d + 1) g) l U) :
    TendstoUniformlyOn (fun i => iteratedFDeriv ℝ d (gradient (f i)))
      (iteratedFDeriv ℝ d (gradient g)) l U := by
  let R : (X →L[ℝ] ℝ) ≃L[ℝ] X := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv
  let C := (continuousMultilinearCurryRightEquiv' ℝ d X ℝ).toContinuousLinearEquiv
  let L := C.trans (R.continuousMultilinearMapCongrRight (fun _ : Fin d => X))
  have hjet (q : X → ℝ) :
      iteratedFDeriv ℝ d (gradient q) = L ∘ iteratedFDeriv ℝ (d + 1) q := by
    funext x
    change iteratedFDeriv ℝ d (R ∘ fderiv ℝ q) x = _
    rw [R.iteratedFDeriv_comp_left]
    have hC : C (iteratedFDeriv ℝ (d + 1) q x) = iteratedFDeriv ℝ d (fderiv ℝ q) x := by
      rw [iteratedFDeriv_succ_eq_comp_right]
      exact C.apply_symm_apply _
    change _ = R.toContinuousLinearMap.compContinuousMultilinearMap
      (C (iteratedFDeriv ℝ (d + 1) q x))
    rw [hC]
  simp only [hjet]
  exact L.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn h


/-- The annular symbol for the nonlocal pressure part of the projected tensor divergence: the
pressure symbol multiplied by a smooth function supported in an annulus, as a Schwartz function.
The pressure multiplier is the sum of the multipliers with the symbols `σ(ξ/2ʲ)`, `σ` being this
function. -/
def pressureTensorAnnularSymbol : 𝓢(Vec3, ComplexPressureTensor →L[ℂ] ℂ) :=
  (annularLocalize_compact dyadicMultiplierCutoff_zero pressureTensorSymbol).toSchwartzMap
    (annularLocalize_smooth dyadicMultiplierCutoff_smooth dyadicMultiplierCutoff_unit
      contDiffOn_pressureTensorSymbol)

/-- Restrict the actual periodic pressure kernel to the separated source set: the function
`x ↦ ∫ Re (k(x - y) P(y)) dy` over the part of `S` in the cell, where `k` is the periodic kernel
of the pressure symbol and `P` a tensor field. For a tensor field supported in `S` and a point
`x` separated from `S` it is the pressure that `P` produces at `x`
(`eval_pressureTensorMultiplier_eq_periodicFarPressure`). -/
def periodicFarPressure (S : Set Vec3) (P : Vec3 → ComplexPressureTensor) (x : Vec3) : ℝ :=
  ∫ y in S ∩ multiplierKernelCell,
    pressureTensorRealOutput (dyadicPeriodicMultiplierKernel pressureTensorAnnularSymbol (x - y)) (P y)

/-- The Fourier-defined real pressure multiplier is the separated far integral
on sources supported away from the target.

Let `f` be a `C^(0,1/2)` tensor field on the torus, `x` a point and `S` a compact set such that
`x - y` is off the lattice for every `y ∈ S`. If `f` vanishes at the points of the cell outside
`S`, then the value at `x` of `pressureTensorMultiplier f` is `periodicFarPressure S f x`. It is
the form of `eval_homogeneousHalfHolderMultiplier_eq_periodicFarIntegral` for the pressure symbol,
after taking real parts, and it is how the far part of the pressure of a solution enters the
`L¹` estimate. -/
theorem eval_pressureTensorMultiplier_eq_periodicFarPressure
    (f : HalfHolder (UnitAddTorus (Fin 3)) ComplexPressureTensor) (x : Vec3)
    {S : Set Vec3} (hS : IsCompact S) (hsep : ∀ y ∈ S, x - y ∈ offOrigin)
    (hvanish : ∀ y ∈ multiplierKernelCell, y ∉ S → HalfHolder.eval (toUnitTorus y) f = 0) :
    HalfHolder.eval (toUnitTorus x) (pressureTensorMultiplier f) =
      periodicFarPressure S (fun y => HalfHolder.eval (toUnitTorus y) f) x := by
  let g := fun y => HalfHolder.eval (toUnitTorus y) f
  have hq : Continuous toUnitTorus := continuous_pi fun i =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)
  have hg : Continuous g := (continuousHalfHolder f).continuous.comp hq
  have hK : ContinuousOn (fun y =>
      dyadicPeriodicMultiplierKernel pressureTensorAnnularSymbol (x - y)) S :=
    ((contDiffOn_dyadicPeriodicMultiplierKernel pressureTensorAnnularSymbol).1.continuousOn).comp
      (continuous_const.sub continuous_id).continuousOn hsep
  have hi : IntegrableOn (fun y => dyadicPeriodicMultiplierKernel pressureTensorAnnularSymbol
      (x - y) (g y)) (S ∩ multiplierKernelCell) :=
    (hK.clm_apply hg.continuousOn |>.integrableOn_compact hS).mono_set inter_subset_left
  unfold pressureTensorMultiplier
  rw [ContinuousLinearMap.comp_apply, HalfHolder.eval_map]
  change Complex.reCLM (HalfHolder.eval (toUnitTorus x)
    (homogeneousHalfHolderMultiplier dyadicMultiplierCutoff_smooth dyadicMultiplierCutoff_unit
      dyadicMultiplierCutoff_zero contDiffOn_pressureTensorSymbol f)) = _
  rw [eval_homogeneousHalfHolderMultiplier_eq_periodicFarIntegral contDiffOn_pressureTensorSymbol
    pressureTensorSymbol_zero f x hS hsep hvanish]
  exact (Complex.reCLM.integral_comp_comm hi).symm

set_option maxHeartbeats 800000 in
/-- Each spatial derivative of the separated pressure kernel is bounded by the
(L^1) tensor difference on the source portion of the fundamental cell.

This is the statement of `exists_norm_iteratedFDeriv_periodicFarPressureGradient_sub_le` below
with the far pressure in the place of its gradient. The proof differentiates under the integral
(`contDiffOn_farKernelIntegral_of_spatial_jets`) with the bounds of
`exists_periodicFarMultiplierJet_bounds` for the derivatives of the kernel. -/
theorem exists_norm_iteratedFDeriv_periodicFarPressure_sub_le
    {K S : Set Vec3} (hK : IsCompact K) (hS : IsCompact S)
    (hsep : ∀ x ∈ K, ∀ y ∈ S, x - y ∈ offOrigin) :
    ∃ U : Set Vec3, IsOpen U ∧ K ⊆ U ∧ ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ P Q : Vec3 → ComplexPressureTensor,
        IntegrableOn P (S ∩ multiplierKernelCell) →
        IntegrableOn Q (S ∩ multiplierKernelCell) →
        ∀ x ∈ U,
          ‖iteratedFDeriv ℝ d (periodicFarPressure S P) x -
            iteratedFDeriv ℝ d (periodicFarPressure S Q) x‖ ≤
          C * ∫ y in S ∩ multiplierKernelCell, ‖P y - Q y‖ := by
  let μ := (volume : Measure Vec3).restrict multiplierKernelCell
  let ν := μ.restrict S
  have hν : ν = (volume : Measure Vec3).restrict (S ∩ multiplierKernelCell) :=
    Measure.restrict_restrict hS.isClosed.measurableSet
  -- the kernels `J d` of the derivatives, with their bounds on a neighbourhood `U` of `K`
  let J := periodicFarMultiplierJet pressureTensorAnnularSymbol pressureTensorRealOutput
  obtain ⟨U, hU, hKU, hMeas, hNorm, hDeriv⟩ :=
    exists_periodicFarMultiplierJet_bounds pressureTensorAnnularSymbol pressureTensorRealOutput
      hK hS hsep μ
  have hfar (P : Vec3 → ComplexPressureTensor) :
      periodicFarPressure S P = (fun x => (farKernelIntegral ν (J 0) P x).curry0) := by
    funext x
    let C := continuousMultilinearCurryFin0 ℝ Vec3 ℝ
    change (∫ y in S ∩ multiplierKernelCell,
      pressureTensorRealOutput (dyadicPeriodicMultiplierKernel pressureTensorAnnularSymbol
        (x - y)) (P y)) = C (∫ y, J 0 x y (P y) ∂ν)
    rw [← hν]
    calc
      _ = ∫ y, C (J 0 x y (P y)) ∂ν := rfl
      _ = _ := LinearIsometry.integral_comp_comm (μ := ν) C.toLinearIsometry _
  -- on `U` the derivative of order `d` of the far pressure is the integral against `J d`
  have hjet (P : Vec3 → ComplexPressureTensor) (hP : Integrable P ν)
      (d : ℕ) (x : Vec3) (hx : x ∈ U) :
      iteratedFDeriv ℝ d (periodicFarPressure S P) x = farKernelIntegral ν (J d) P x := by
    rw [hfar]
    exact (contDiffOn_farKernelIntegral_of_spatial_jets hU hP hMeas hNorm hDeriv d).2 d le_rfl hx
  have hPm (P : Vec3 → ComplexPressureTensor) (hP : Integrable P ν)
      (d : ℕ) (x : Vec3) (hx : x ∈ U) :
      AEStronglyMeasurable (fun y => J d x y (P y)) ν := by
    have hEval : Continuous (fun z : (ComplexPressureTensor →L[ℝ] (Vec3 [×d]→L[ℝ] ℝ)) ×
        ComplexPressureTensor => z.1 z.2) := continuous_fst.clm_apply continuous_snd
    exact hEval.comp_aestronglyMeasurable ((hMeas d x hx).prodMk hP.aestronglyMeasurable)
  -- the bound `C` of the kernel `J d` gives the `L¹` estimate
  refine ⟨U, hU, hKU, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hNorm d
  refine ⟨max 0 C, le_max_left _ _, fun P Q hP hQ x hx => ?_⟩
  have hPi : Integrable P ν := by rw [hν]; exact hP
  have hQi : Integrable Q ν := by rw [hν]; exact hQ
  rw [hjet P hPi d x hx, hjet Q hQi d x hx, ← hν]
  exact norm_farKernelIntegral_sub_le (hC.mono fun y hy => (hy x hx).trans (le_max_right _ _)) hPi hQi
    (hPm P hPi d x hx) (hPm Q hQi d x hx)

/-- Taking the gradient loses exactly one scalar derivative in the operator
norm of the spatial jets. -/
theorem norm_iteratedFDeriv_gradient_sub_eq
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (d : ℕ) (f g : X → ℝ) (x : X) :
    ‖iteratedFDeriv ℝ d (gradient f) x - iteratedFDeriv ℝ d (gradient g) x‖ =
      ‖iteratedFDeriv ℝ (d + 1) f x - iteratedFDeriv ℝ (d + 1) g x‖ := by
  let R := (InnerProductSpace.toDual ℝ X).symm
  let C := continuousMultilinearCurryRightEquiv' ℝ d X ℝ
  let L := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin d => X)
    (X →L[ℝ] ℝ) X R.toLinearIsometry.toContinuousLinearMap
  have hjet (q : X → ℝ) : iteratedFDeriv ℝ d (gradient q) x =
      L (C (iteratedFDeriv ℝ (d + 1) q x)) := by
    change iteratedFDeriv ℝ d (R.toContinuousLinearEquiv ∘ fderiv ℝ q) x = _
    rw [R.toContinuousLinearEquiv.iteratedFDeriv_comp_left]
    have hC : C (iteratedFDeriv ℝ (d + 1) q x) = iteratedFDeriv ℝ d (fderiv ℝ q) x := by
      rw [iteratedFDeriv_succ_eq_comp_right]
      exact C.apply_symm_apply _
    rw [hC]
    rfl
  rw [hjet f, hjet g]
  let a := iteratedFDeriv ℝ (d + 1) f x
  let b := iteratedFDeriv ℝ (d + 1) g x
  change ‖L (C a) - L (C b)‖ = ‖a - b‖
  have hlinear : L (C (a - b)) = L (C a) - L (C b) := by
    calc
      _ = L (C a - C b) := congrArg (fun z => L z) (C.toLinearEquiv.map_sub a b)
      _ = _ := ContinuousLinearMap.map_sub L (C a) (C b)
  rw [← hlinear]
  exact (R.toLinearIsometry.norm_compContinuousMultilinearMap _).trans (C.norm_map _)

/-- The nonlocal pressure gradient obeys the far-field estimate of
Proposition 8.4 on each spatial derivative.

Let `K` and `S` be compact with `x - y` off the lattice for all `x ∈ K`, `y ∈ S`. Then there is an
open `U ⊇ K` such that for every order `d` there is a constant `C ≥ 0` with
`‖Dᵈ ∇(periodicFarPressure S P)(x) - Dᵈ ∇(periodicFarPressure S Q)(x)‖ ≤ C ∫ ‖P - Q‖`, the
integral taken over `S ∩ multiplierKernelCell`, for all `x ∈ U` and all tensor fields `P`, `Q`
integrable there. This is the estimate
`‖ℙ div((1 - χ) A)‖_{C^m(K)} ≤ C ‖A‖_{L¹}` of the paper, for the pressure part of the projection;
`exists_tendstoUniformlyOn_cutoffFarPressureGradient_spatial_derivatives` applies it to the
tensors `u(t) ⊗ u(t)` as `t ↑ T`. The proof is the estimate for the far pressure at the order
`d + 1`, since a derivative of order `d` of the gradient is a derivative of order `d + 1` of the
function (`norm_iteratedFDeriv_gradient_sub_eq`). -/
theorem exists_norm_iteratedFDeriv_periodicFarPressureGradient_sub_le
    {K S : Set Vec3} (hK : IsCompact K) (hS : IsCompact S)
    (hsep : ∀ x ∈ K, ∀ y ∈ S, x - y ∈ offOrigin) :
    ∃ U : Set Vec3, IsOpen U ∧ K ⊆ U ∧ ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ P Q : Vec3 → ComplexPressureTensor,
        IntegrableOn P (S ∩ multiplierKernelCell) →
        IntegrableOn Q (S ∩ multiplierKernelCell) →
        ∀ x ∈ U,
          ‖iteratedFDeriv ℝ d (gradient (periodicFarPressure S P)) x -
            iteratedFDeriv ℝ d (gradient (periodicFarPressure S Q)) x‖ ≤
          C * ∫ y in S ∩ multiplierKernelCell, ‖P y - Q y‖ := by
  obtain ⟨U, hU, hKU, hbd⟩ := exists_norm_iteratedFDeriv_periodicFarPressure_sub_le hK hS hsep
  refine ⟨U, hU, hKU, fun d => ?_⟩
  obtain ⟨C, hC₀, hC⟩ := hbd (d + 1)
  refine ⟨C, hC₀, fun P Q hP hQ x hx => ?_⟩
  rw [norm_iteratedFDeriv_gradient_sub_eq]
  exact hC P Q hP hQ x hx

end PressureTensor

end
end TorusEuler
