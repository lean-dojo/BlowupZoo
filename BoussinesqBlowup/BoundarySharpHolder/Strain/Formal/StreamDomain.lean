import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.AssembledDomain
import Upstream.PDEAtlas.Analysis.Calculus.Taylor.BranchSpace

/-!
# The energy domain from the numerical stream grid alone

## Motivation
Does the actual convolved Poisson error need a separate vorticity grid or time-node tests?

## The idea
The physical vorticity already has four derivatives and bounded support. A stream grid on the
open quadrant gives a smooth branch at the corner and zero on the exterior. The same two sets
work for every mode, so their algebraic branch space contains the separated convolution. Apply
the elliptic bound to this convolution to remove its corner two-jet, not to its time samples.

## Main results
* `energy₃_modeErrorSum_lt_top_of_stream_grid` (construction): finite energy of the integral.

## Relations
Uses `SpaceTimeSpec.regular`, `SeparatedSolution.map_modeErrorSum_eq_of_slices` and
`IsTangentiallyOdd.energy₃_lt_top_of_branch` for the error in Part I (5.85)–(5.88).

## What stays open
Abstract H2 does not tie its raw stream to a grid on the quadrant. No table price follows.
-/

open CAS.Numerics.TensorSpline PDE PDE.Analysis Set
open scoped ContDiff ENNReal

namespace Boussinesq.BoundaryBlowup.FiniteRankData

private theorem remainder_mem_branch {P : FrozenProfile} {D : FiniteRankData}
    {bs : SpaceTimeBudget D} (hS : SpaceTimeSpec P D bs) {m : D.Mode} {t : ℝ}
    (ht : 0 ≤ t) (hs : t < D.stoppingTime m) {U V : Set (ℝ^2)} (hU : IsOpen U) (hV : IsOpen V)
    (hout : ∀ x ∈ V, x ∈ quadrant ∧ (bs.support < |x 0| ∨ bs.support < x 1))
    (hcut : EqOn modeErrorCutoff 0 V)
    (hq : D.computedNumericalStream m t ∈ smoothBranchSpace 5 U V) :
    D.modeErrorRemainder m t ∈ smoothBranchSpace 3 U V := by
  let S := smoothBranchSpace (F := ℝ) 5 U V
  let E := smoothBranchSpace (F := ℝ) 3 U V
  have hχ : streamCorrector ∈ S := ⟨⟨_, contDiff_streamCorrector.of_le (by simp), fun _ _ ↦ rfl⟩,
    fun x hx ↦ by simp [streamCorrector, hcut hx]⟩
  have hκ : modeErrorCorrector ∈ S := ⟨⟨_, contDiff_modeErrorCorrector.of_le (by simp),
    fun _ _ ↦ rfl⟩, fun x hx ↦ by simp [modeErrorCorrector, hcut hx]⟩
  have hφ : D.numericalStream m t ∈ S := by
    let b := xDerivAtOrigin (laplacian (D.computedNumericalStream m t))
    convert S.add_mem (S.sub_mem hq (S.smul_mem b hχ)) (S.smul_mem (-D.amplitude m t 0) hκ) using 1
    ext x
    simp [numericalStream, hs, tailStream, b]
  have hw : (D.solution m t).omega ∈ E := ⟨⟨_, ((hS.regular m t 0 ht).1).of_le (by norm_num),
    fun _ _ ↦ rfl⟩, fun x hx ↦ hS.support.2 m t 0 x ht (hout x hx).1.2.le (hout x hx).2⟩
  exact E.sub_mem (E.add_mem hw (laplacian_mem_smoothBranchSpace hU hV (by norm_num) hφ))
    (E.smul_mem _ (laplacian_mem_smoothBranchSpace hU hV (by norm_num) hκ))

/-- For a raw stream given on the open quadrant by finite spatial grids, the corrected
convolution has finite energy. No prescribed price, temporal interpolation, raw vorticity
grid or identification on the other three quadrants is required. -/
theorem energy₃_modeErrorSum_lt_top_of_stream_grid {P : FrozenProfile} {D : FiniteRankData}
    (grid : D.Mode → Reconstruction ℝ)
    (hknots : ∀ m, (grid m).checkTerms (fun n K t ↦ t.reflectedKnotsOK n K) = true)
    (hweight : ∀ m i, ContDiff ℝ ∞ ((grid m).weight i))
    (hgrid : ∀ m, ∀ u ∈ Ioo 0 (D.stoppingTime m), ∀ x ∈ quadrant,
      D.computedNumericalStream m u x = (grid m).eval u (x 0) (x 1))
    (R : D.SeparatedSolution) (hreg : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hnum : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    {bs : SpaceTimeBudget D} (hS : SpaceTimeSpec P D bs)
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) {b : LocalEvolutionBudget D} (hb : LocalEvolutionBounds P D b)
    {γ : Fin 2 → ℝ} {C : D.Mode → ℝ} (hfin : b.modeErrorControl γ C < ⊤)
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) : energy₃ ⟨D.modeErrorSum a t, 0, 0⟩ < ⊤ := by
  classical
  let ds := (Finset.univ : Finset D.Mode).toList.map grid
  have hall : ∀ m, grid m ∈ ds := fun m ↦ List.mem_map.mpr ⟨m, by simp, rfl⟩
  obtain ⟨r, Y, hr, hcut, hwin⟩ := Reconstruction.exists_family_window ds (modeErrorCutoffScale 1)
    (by rintro d hd; obtain ⟨m, _, rfl⟩ := List.mem_map.mp hd; exact hknots m)
  let Z := max (Y : ℝ) bs.support
  let U := {x : ℝ^2 | x 0 ∈ Ioo 0 (r : ℝ) ∧ x 1 ∈ Ioo 0 (r : ℝ)}
  let V := quadrant ∩ {x : ℝ^2 | Z < x 0 ∨ Z < x 1}
  have hU : IsOpen U := (isOpen_Ioo.preimage (EuclideanSpace.proj 0 : ℝ^2 →L[ℝ] ℝ).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1 : ℝ^2 →L[ℝ] ℝ).continuous)
  have hV : IsOpen V := isOpen_quadrant.inter ((isOpen_lt continuous_const
    (EuclideanSpace.proj 0 : ℝ^2 →L[ℝ] ℝ).continuous).union (isOpen_lt continuous_const
    (EuclideanSpace.proj 1 : ℝ^2 →L[ℝ] ℝ).continuous))
  let E := smoothBranchSpace (F := ℝ) 3 U V
  have hslices (m : D.Mode) (u : ℝ) (hu : u ∈ Ioo 0 t) : D.modeErrorRemainder m u ∈ E := by
    by_cases hs : u < D.stoppingTime m
    · apply remainder_mem_branch hS hu.1.le hs hU hV
      · exact fun x hx ↦ ⟨hx.1, hx.2.imp (fun h ↦ (le_max_right ..).trans_lt
          (h.trans_le (le_abs_self _))) (fun h ↦ (le_max_right ..).trans_lt h)⟩
      · intro x hx
        apply modeErrorCutoff_eq_zero_of_exterior (Y := Z)
          ((by exact_mod_cast hcut : (modeErrorCutoffScale 1 : ℝ) ≤ Y).trans (le_max_left ..)) hx.2
      · obtain ⟨hsep, hfar⟩ := hwin _ (hall m)
        have hr' : (0 : ℝ) < r := by exact_mod_cast hr
        refine ⟨⟨_, ((grid m).contDiff_piece (hweight m)
          (EuclideanSpace.proj 0 : ℝ^2 →L[ℝ] ℝ).contDiff
          (EuclideanSpace.proj 1 : ℝ^2 →L[ℝ] ℝ).contDiff 0 r 0 r u).of_le (by simp), ?_⟩, ?_⟩
        · intro x hx
          exact (hgrid m u ⟨hu.1, hs⟩ x ⟨hx.1.1, hx.2.1⟩).trans ((grid m).eval_eq_piece
            (fun i ↦ (hweight m i).of_le (by simp)) hsep hr' hr'
            (Ioo_subset_Icc_self hx.1) (Ioo_subset_Icc_self hx.2) u)
        · intro x hx
          exact (hgrid m u ⟨hu.1, hs⟩ x hx.1).trans (hfar u _ _
            (hx.2.imp ((le_max_left ..).trans ·.le) ((le_max_left ..).trans ·.le)))
    · rw [D.modeErrorRemainder_eq_zero_after_stop m (le_of_not_gt hs)]; exact E.zero_mem
  have hsum : D.modeErrorSum a t ∈ E := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff E _).1
    intro L hL
    exact R.map_modeErrorSum_eq_of_slices hreg hnum ht hc L 0
      (fun m u hu ↦ (E.mem_dualAnnihilator L).1 hL _ (hslices m u hu))
  obtain ⟨⟨g, hg, he⟩, hz⟩ := hsum
  have hf := R.contDiff_modeErrorSum hreg hnum ht hc
  have hprice := (R.velocityControl_modeErrorSum_le hb hreg hnum ht hC hc γ (s := 0) zero_le_one)
    |>.trans_lt hfin
  have ⟨hv, hD, hDD⟩ := tendsto_jets_of_ellipticWeight (.of_contDiff hf)
    ((le_max_left ..).trans_lt hprice)
  exact (isTangentiallyOdd_modeErrorSum hS R hnum hN a ht).energy₃_lt_top_of_branch hf hg
    (by exact_mod_cast hr) he (fun x hx hout ↦ hz ⟨hx, hout⟩) hv hD hDD

end Boussinesq.BoundaryBlowup.FiniteRankData
