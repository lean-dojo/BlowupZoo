import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.SlabSamples
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.EllipticPairing
import BoussinesqBlowup.Boundary.Interfaces.LocalEvolution
import BoussinesqBlowup.Boundary.FiniteRank.Bounds
import Mathlib.Analysis.Normed.Module.HahnBanach
import Upstream.PDEAtlas.Analysis.Approximation.SlabIntegral
import PDE.Fluid.Boussinesq.VorticityStream.OriginJetUniqueness

/-!
# What the time-integrated error buys at an interior sample

## Motivation
Does the computed time row say anything about an error sampled at one prescribed time?

## The idea
At each spatial point the corrected error is polynomial on the slab. Pay for its point
value with the time integral, then take the elliptic supremum. Its weight forces a
little-o quadratic bound, enough to identify the first two orders of derivatives at zero.

## Main results
* `PolynomialSlab.exists_jet_price` (family): a common price for orders zero and one.
* `LocalEvolutionBudget.weightedNorm_le_of_mode_price` (family): isolate an active mode.
* `tendsto_jets_of_ellipticWeight` (all): the value, gradient and Hessian vanish at the corner.
* `PolynomialSlab.tendsto_sample_jets` (family): these limits for the physical sampled error.

## Relations
Uses `PolynomialSlab.reconstruct`, `abs_eval_le_of_slab_integral` and
`IsSmoothToBoundary.tendsto_jets_of_isLittleO_quadrant`.

## What stays open
The first spatial spline cell and the exterior still have to supply the full energy norm.
-/

open MeasureTheory Set Polynomial intervalIntegral PDE
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup.FiniteRankData

/-- At any prescribed time of an interior interval of positive length, the two time
tables bound the sampled error and its first derivative, with one spatially uniform price. -/
theorem PolynomialSlab.exists_jet_price {P : FrozenProfile} {D : FiniteRankData}
    {m : D.Mode} {n : ℕ} (S : D.PolynomialSlab m n) (R : D.SeparatedSolution)
    (hw : ∀ k, ContDiff ℝ 2 (R.field m k).omega) (hp : ∀ k, ContDiff ℝ 4 (R.numericalStream m k))
    {budget : LocalEvolutionBudget D} (hbudget : LocalEvolutionBounds P D budget) {a b : ℝ}
    (hab : a < b) (hslab : Icc a b ⊆ S.times) : ∃ K ≥ (0 : ℝ), ∀ k : Fin 2,
      ∀ u ∈ Icc a b, ∀ x ∈ upperHalfPlane, ‖iteratedFDeriv ℝ k (D.modeErrorRemainder m u) x‖ ≤
        K * max (budget.modeError m k x) 0 := by
  classical
  obtain ⟨K, hK, hpoly⟩ := PDE.Analysis.Approximation.exists_slab_inverse_bound n hab
  refine ⟨K, hK, fun k u hu x hx ↦ ?_⟩
  let jet := fun s ↦ iteratedFDeriv ℝ k (D.modeErrorRemainder m s) x
  obtain ⟨obs, hobs, heq⟩ := exists_dual_vector'' ℝ (jet u)
  let val := fun i ↦ obs (jet (S.node i))
  let p := Lagrange.interpolate Finset.univ S.node val
  have hdeg : p.degree < n := by
    simpa only [p, Finset.card_univ, Fintype.card_fin] using Lagrange.degree_interpolate_lt
      (s := Finset.univ) val S.distinct.injOn
  have hn (i) : ContDiff ℝ (k : ℕ) (D.modeErrorRemainder m (S.node i)) := by
    have h2 := (R.firstSlice hw hp (S.active (S.inside i)).2).1
    exact (h2.sub (contDiff_const.mul contDiff_laplacian_modeErrorCorrector)).of_le
      (by exact_mod_cast k.isLt.le)
  have heval (s) (hs : s ∈ Icc a b) : p.eval s = obs (jet s) := by
    dsimp only [jet]
    rw [S.reconstruct R hw hp (hslab hs), iteratedFDeriv_sum_apply
      (f := fun i ↦ (Lagrange.basis Finset.univ S.node i).eval s •
        D.modeErrorRemainder m (S.node i))
      fun i _ ↦ ((hn i).const_smul ((Lagrange.basis Finset.univ S.node i).eval s)).contDiffAt]
    simp only [p, val, jet, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
      iteratedFDeriv_const_smul_apply (hn _).contDiffAt, map_sum, map_smul, smul_eq_mul, mul_comm]
  have hint : IntegrableOn (fun s ↦ |p.eval s|) (Ioc a b) :=
    (p.continuous.abs.intervalIntegrable ..).1
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun s hs ↦ (S.active (hslab ⟨hs.1.le, hs.2⟩)).1
  have hprice : (∫ s in a..b, |p.eval s|) ≤ max (budget.modeError m k x) 0 := by
    apply (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1
    rw [integral_of_le hab.le, ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun s ↦ abs_nonneg (p.eval s))]
    refine (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_).trans
      ((lintegral_mono_set hsub).trans ((hbudget.modeError_le m k x hx).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
    rw [heval s ⟨hs.1.le, hs.2⟩, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    exact (obs.le_opNorm (jet s)).trans (mul_le_of_le_one_left (norm_nonneg _) hobs)
  change ‖jet u‖ ≤ _
  have hnorm : p.eval u = ‖jet u‖ := (heval u hu).trans heq
  rw [← abs_of_nonneg (norm_nonneg (jet u)), ← hnorm]
  exact (hpoly p hdeg u hu).trans (mul_le_mul_of_nonneg_left hprice hK)

end Boussinesq.BoundaryBlowup.FiniteRankData

open PDE Set
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- The elliptic sample price is paid by one nonnegative summand of the assembled row.
Only modes with a positive coefficient cap require division. -/
theorem LocalEvolutionBudget.weightedNorm_le_of_mode_price {D : FiniteRankData}
    (b : LocalEvolutionBudget D) {m : D.Mode} (γ : Fin 2 → ℝ) (C : D.Mode → ℝ)
    (hm : 0 < C m) {K : ℝ} (hK : 0 ≤ K) {f : ℝ^2 → ℝ}
    (hf : ∀ x ∈ quadrant, |f x| ≤ K * max (b.modeError m 0 x) 0) :
    weightedNorm f ellipticWeight ≤ ENNReal.ofReal (K / C m) * b.modeErrorControl γ C := by
  apply weightedNorm_le_iff.2
  intro x hx
  have hcost : ENNReal.ofReal (C m) * ENNReal.ofReal (b.modeError m 0 x) ≤
      b.modeErrorEnvelope C 0 x := by
    unfold modeErrorEnvelope
    exact Finset.single_le_sum
      (f := fun i ↦ ENNReal.ofReal (C i) * ENNReal.ofReal (b.modeError i 0 x))
      (fun _ _ ↦ bot_le) (Finset.mem_univ m)
  have hrow : ‖ellipticWeight x‖ₑ * b.modeErrorEnvelope C 0 x ≤ b.modeErrorControl γ C := by
    apply le_trans _ (le_max_left _ _)
    exact le_iSup_of_le x (le_iSup (fun _ : x ∈ quadrant ↦
      ‖ellipticWeight x‖ₑ * b.modeErrorEnvelope C 0 x) hx)
  have hprice : ‖f x‖ₑ ≤ ENNReal.ofReal K * ENNReal.ofReal (b.modeError m 0 x) := by
    simpa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul hK, ENNReal.ofReal_max] using
      ENNReal.ofReal_le_ofReal (hf x hx)
  rw [eNorm_mul]
  calc _ ≤ (ENNReal.ofReal K * ENNReal.ofReal (b.modeError m 0 x)) * ‖ellipticWeight x‖ₑ := by
           gcongr
       _ = ENNReal.ofReal (K / C m) * (‖ellipticWeight x‖ₑ *
           (ENNReal.ofReal (C m) * ENNReal.ofReal (b.modeError m 0 x))) := by
           conv_lhs => rw [← div_mul_cancel₀ K hm.ne', ENNReal.ofReal_mul (div_nonneg hK hm.le)]
           ac_rfl
       _ ≤ _ := mul_le_mul' le_rfl ((mul_le_mul' le_rfl hcost).trans hrow)

end Boussinesq.BoundaryBlowup

open Filter Topology Set PDE Asymptotics IncompressibleFlow

namespace Boussinesq.BoundaryBlowup

/-- The elliptic norm forces a little-o quadratic bound in the quadrant. The
three-ray uniqueness theorem then kills every corner jet through order two. -/
theorem tendsto_jets_of_ellipticWeight {f : ℝ^2 → ℝ} (hf : IsSmoothToBoundary 2 f)
    (hfin : weightedNorm f ellipticWeight < ⊤) :
    Tendsto f (𝓝[upperHalfPlane] 0) (𝓝 0) ∧
      (∀ i, Tendsto (∂[i] f) (𝓝[upperHalfPlane] 0) (𝓝 0)) ∧
      ∀ i j, Tendsto (∂[j] (∂[i] f)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  apply hf.tendsto_jets_of_isLittleO_quadrant
  let M := (weightedNorm f ellipticWeight).toReal
  have hsmall : ContinuousAt (fun x : ℝ^2 ↦ M * ‖x‖ ^ (1/2 : ℝ)) 0 := by fun_prop
  apply isLittleO_iff.mpr
  intro c hc
  have he : ∀ᶠ x in 𝓝 (0 : ℝ^2), M * ‖x‖ ^ (1/2 : ℝ) < c :=
    hsmall.eventually_lt continuousAt_const (by simpa using hc)
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with x hsmall hx
  have h := (abs_le_elliptic_radial_bounds hfin hx).1
  change ‖f x‖ ≤ c * ‖‖x‖ ^ 2‖
  rw [Real.norm_eq_abs (f x), Real.norm_eq_abs (‖x‖ ^ 2), abs_of_nonneg (sq_nonneg ‖x‖)]
  apply h.trans
  rw [show (5/2 : ℝ) = 1/2 + (2 : ℕ) by norm_num, Real.rpow_add (norm_pos_of_mem_quadrant hx),
    Real.rpow_natCast, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg _)

/-- For a positive-cap mode with finite assembled control, every corrected error on this
interior interval has vanishing jets through order two at the corner. No spatial spline
identification is needed for these limits. -/
theorem FiniteRankData.PolynomialSlab.tendsto_sample_jets {P : FrozenProfile} {D : FiniteRankData}
    {m : D.Mode} {n : ℕ} (S : D.PolynomialSlab m n) (R : D.SeparatedSolution)
    (hw : ∀ k, ContDiff ℝ 2 (R.field m k).omega) (hp : ∀ k, ContDiff ℝ 4 (R.numericalStream m k))
    {b : LocalEvolutionBudget D} (hb : LocalEvolutionBounds P D b) {a z : ℝ} (haz : a < z)
    (hslab : Icc a z ⊆ S.times) {γ : Fin 2 → ℝ} {C : D.Mode → ℝ} (hm : 0 < C m)
    (hfin : b.modeErrorControl γ C < ⊤) {u : ℝ} (hu : u ∈ Icc a z) :
    Tendsto (D.modeErrorRemainder m u) (𝓝[upperHalfPlane] 0) (𝓝 0) ∧
      (∀ i, Tendsto (∂[i] (D.modeErrorRemainder m u)) (𝓝[upperHalfPlane] 0) (𝓝 0)) ∧
      ∀ i j, Tendsto (∂[j] (∂[i] (D.modeErrorRemainder m u))) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  have hs := (R.firstSlice hw hp (S.active (hslab hu)).2).1
  apply tendsto_jets_of_ellipticWeight (.of_contDiff
    (hs.sub (contDiff_const.mul contDiff_laplacian_modeErrorCorrector)))
  obtain ⟨K, hK, hprice⟩ := S.exists_jet_price R hw hp hb haz hslab
  apply lt_of_le_of_lt (b.weightedNorm_le_of_mode_price γ C hm hK (fun x hx ↦ ?_))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  simpa only [Fin.val_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
    FiniteRankData.modeErrorRemainder] using hprice 0 u hu x hx.2

end Boussinesq.BoundaryBlowup
