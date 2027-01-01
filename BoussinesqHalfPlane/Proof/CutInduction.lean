/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.PrincipalRepair

/-!
# Shorter time intervals and induction on the depth

The endpoint condition of the mixed projected Jacobi problem depends on the terminal time, so the
projected inverse on a shorter interval is not the restriction of the inverse on the longer one.
This module therefore restricts the coefficients and the classes to a shorter interval and solves
again there. `folds_between` compares the coefficient classes built from two terminal stages,
`absorb_left` and `absorb_right` place the packets of the next pair of angles in the restricted
class, and `stableCuts` gives bounds for the mixed inverse on every admissible interval, with radii
and constants controlled along the horizon.

The predicate `RegularOld s k` says that at depth `k`, on every admissible interval, the exact
coefficients lie in the class of that depth and their projected inverse preserves it. `baseOld` is
the case `k = 0`, where the class consists of all families of order zero; `PrincipalData.next`
passes from depth `k` to depth `k + 1`; and `propagate` deduces all depths, together with `Windows`,
from the hypothesis `SingleStep`, which is proved later as `Start.singleStep`.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Phase Scales Filter

variable (s : Start) (k : ℕ) {T U : ℕ → ℝ} (ht : ∀ i, 0 < T i)
    (le : ∀ i, T i ≤ (s.old k i).endTime) (hu : ∀ i, 0 < U i) (l : ∀ i, U i ≤ T i)

/-- For positive times `U i ≤ T i`, the choice of the shorter intervals `[0, U i]` on the depth-`j`
deck `s.atDepth j`, whose time intervals are `[0, T i]`. -/
def timeCut (j : ℕ) : Prefix (s.atDepth j ht) := ⟨U,hu,l⟩

/-- For `0 < U i ≤ T i` with `T i` at most the end time of the stage `s.old k i`, the depth-`j` time
envelope of `s.weights k` on `[0, T i]`, restricted to `[0, U i]`, is the depth-`j` envelope of
`s.weights k` built directly on `[0, U i]`. -/
lemma weights_trim (j i : ℕ) :
    trimClock (l i) ((s.weights k ht le).clock j i) =
      (s.weights k hu (fun n => (l n).trans (le n))).clock j i :=
  (s.old (min j k) i).add.weight_cut _ _ _ _

/-- Let `0 < U i ≤ T i`, let `T i` be at most the end time of `s.old k i`, and let `j + 1 ≤ k`. Then
each of the two covers of depth `j + 1` on `[0, T i]` satisfies `IntoPrevious` relative to the
corresponding cover of depth `j` on `[0, U i]`: eventually along the horizon its support lies over
the support of depth `j`, with no restriction on the two new angles, and its envelope restricted to
`[0, U i]` is at most the nonnegative constant `(s.old j i).compareCost` times the envelope of depth
`j`. The first part concerns the left covers, the second the right covers. -/
theorem nested_weights (j : ℕ) (h : j+1 ≤ k) :
    let e := s.weights k ht le
    let f := s.weights k hu (fun n => (l n).trans (le n))
    IntoPrevious (D:=s.atDepth j ht) (φ:=s.leftRay j) (ψ:=s.rightRay j) (e.branches ht (j+1)).left
        (s.timeCut ht hu l j) (f.branches hu j).left (fun i => (s.old j i).compareCost) ∧
    IntoPrevious (D:=s.atDepth j ht) (φ:=s.leftRay j) (ψ:=s.rightRay j) (e.branches ht (j+1)).right
        (s.timeCut ht hu l j) (f.branches hu j).right (fun i => (s.old j i).compareCost) := by
  intro e f
  apply eventually_and.mp
  filter_upwards [s.weights_compare k hu (fun n => (l n).trans (le n)) j h] with i v
  have w : domin (trimClock (l i) (e.clock (j+1) i)) (f.clock j i) (s.old j i).compareCost := by
    rw [show trimClock (l i) (e.clock (j+1) i) = f.clock (j+1) i from
      s.weights_trim k ht le hu l (j+1) i]
    exact v.1
  exact ⟨⟨(e.below ht j i).1,w,v.2⟩,(e.below ht j i).2,w,v.2⟩

/-- Let `0 < U i ≤ T i`, let `T i` be at most the end time of `s.old k i`, and let `j + 1 ≤ k`. If a
family `y` on the deck of depth `j + 1` is local for the left cover of that depth, and its trace
under the erasure `keepA (j+1)` of the inactive angles is rapidly small, then the restriction of `y`
to the intervals `[0, U i]` belongs, in the energy version, to the coefficient class of depth `j +
1` built from the envelopes on `[0, U i]`. -/
theorem absorb_left (j : ℕ) (h : j+1 ≤ k) {y : (s.atDepth (j+1) ht).Fn}
    (b : Local ((s.weights k ht le).branches ht (j+1)).left y)
    (t : RapidTrace ((s.weights k ht le).branches ht (j+1)).left
      (((s.weights k ht le).branches ht (j+1)).keepA (j+1)) y) :
    InSpace ((s.weights k hu (fun n => (l n).trans (le n))).coefficients hu (j+1))
      true ((s.timeCut ht hu l (j+1)).trim y) := by
  let e := s.weights k ht le
  let f := s.weights k hu (fun n => (l n).trans (le n))
  exact Local.absorbLeft (φ:=s.leftRay j) (ψ:=s.rightRay j) (B:=s.timeCut ht hu l j)
    (H:=(e.branches ht (j+1)).left) (S:=(f.branches hu j).left) (R:=(f.branches hu j).right)
    (L:=(e.branches ht j).keepA j) (M:=(e.branches ht j).keepB j)
    b (e.saturation ht (j+1)).1 t (s.price j) (s.nested_weights k ht le hu l j h).1
    (f.coefficients hu j) (f.saturation hu j).1 (f.saturation hu j).2
    (Eventually.of_forall (f.branches hu j).disjoint)

/-- The statement of `absorb_left` for the right cover, which consists of the two mirror patches
near `(1,-1)` and `(-1,1)`. For `0 < U i ≤ T i`, `T i` at most the end time of `s.old k i` and `j +
1 ≤ k`, a family on the deck of depth `j + 1` that is local for the right cover and has a rapidly
small trace under the erasure `keepB (j+1)` restricts on `[0, U i]` to a member of the energy
version of the coefficient class of depth `j + 1` built from the envelopes on `[0, U i]`. -/
theorem absorb_right (j : ℕ) (h : j+1 ≤ k) {y : (s.atDepth (j+1) ht).Fn}
    (b : Local ((s.weights k ht le).branches ht (j+1)).right y)
    (t : RapidTrace ((s.weights k ht le).branches ht (j+1)).right
      (((s.weights k ht le).branches ht (j+1)).keepB (j+1)) y) :
    InSpace ((s.weights k hu (fun n => (l n).trans (le n))).coefficients hu (j+1))
      true ((s.timeCut ht hu l (j+1)).trim y) := by
  let e := s.weights k ht le
  let f := s.weights k hu (fun n => (l n).trans (le n))
  have r : (e.branches ht (j+1)).keepB (j+1) =
      omitFirst ((e.branches ht j).keepB j) (s.leftRay j) (s.rightRay j) := by
    funext i
    let a := s.old j i
    exact a.groupAct.other_extend a.dir a.wave (a.deck.erase j)
  have c := (e.saturation ht (j+1)).2
  change RapidTrace (e.branches ht (j+1)).right ((e.branches ht (j+1)).keepB (j+1)) y at t
  rw [r] at c t
  exact Local.absorbRight (φ:=s.leftRay j) (ψ:=s.rightRay j) (B:=s.timeCut ht hu l j)
    (H:=(e.branches ht (j+1)).right) (S:=(f.branches hu j).left) (R:=(f.branches hu j).right)
    (L:=(e.branches ht j).keepA j) (M:=(e.branches ht j).keepB j)
    b c t (s.price j) (s.nested_weights k ht le hu l j h).2
    (f.coefficients hu j) (f.saturation hu j).1 (f.saturation hu j).2
    (Eventually.of_forall (f.branches hu j).disjoint)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Phase Scales Filter

variable (s : Start) (k m : ℕ) {T U : ℕ → ℝ} (ht : ∀ i, 0 < T i)
    (le : ∀ i, T i ≤ (s.old k i).endTime) (hu : ∀ i, 0 < U i)
    (v : ∀ i, U i ≤ (s.old m i).endTime) (l : ∀ i, U i ≤ T i)

/-- Comparison of the coefficient classes built from two terminal stages. Let `0 < U i ≤ T i`, with
`T i` at most the end time of `s.old k i` and `U i` at most the end time of `s.old m i`. For every
depth `j ≤ min k m + 1`, restriction in time from `[0, T i]` to `[0, U i]` maps the depth-`j` class
built from the envelopes `s.weights k` into the depth-`j` class built from `s.weights m`, in both
the multiplier and the energy version. No order between `k` and `m` is assumed. -/
theorem folds_between (j : ℕ) (r : j ≤ k+1) (t : j ≤ m+1) :
    Folds (s.timeCut ht hu l j)
      ((s.weights k ht le).coefficients ht j)
      ((s.weights m hu v).coefficients hu j) := by
  induction j with
  | zero => exact Folds.whole _
  | succ j h =>
    let e := s.weights k ht le
    let f := s.weights m hu v
    have q : ∀ i, trimClock (l i) (e.clock j i) = f.clock j i := by
      intro i
      unfold e f
      rw [s.weights_eq k ht le j (Nat.le_of_succ_le_succ r),
        s.weights_eq m hu v j (Nat.le_of_succ_le_succ t)]
      exact (s.old j i).add.weight_cut _ _ _ _
    exact Folds.paired (B:=s.timeCut ht hu l j)
      (U:=(f.branches hu j).left) (V:=(f.branches hu j).right)
      (h (Nat.le_of_succ_le r) (Nat.le_of_succ_le t))
      (e.saturation ht j).1 (e.saturation ht j).2
      (f.saturation hu j).1 (f.saturation hu j).2 (fun _ => rfl) (fun _ => rfl)
      q q (s.leftRay j) (s.rightRay j)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.Phase.Coupling

noncomputable section

open Endpoint Scales Filter

variable {m : Horizon ℕ} {D : Deck m} [D.Anchored] {p : Coupling D} {B : Prefix D}
    {C : Space B.deck} {J : D.J4} {G : D.F4}

/-- The restriction of a coupling `p` to the shorter time intervals of `B`, with a given class `C`
on the shortened deck. The leading deformation tensors and stress matrices are restricted in time;
the wavelength `δ` and the relative size `μ` are unchanged. -/
def trim (p : Coupling D) (B : Prefix D) (C : Space B.deck) : Coupling B.deck where
  next := C
  leading i := cutT (B.le i) (p.leading i)
  stress i := cutM (B.le i) (p.stress i)
  δ := p.δ
  μ := p.μ

/-- If the coefficients `(J, G)` are near the leading ones of the coupling `p`, and restriction in
time maps the class of `p` into the class `C` on the shortened deck, then the restricted
coefficients are near the leading ones of `p.trim B C`. -/
theorem Near.trim (q : p.Near J G) (f : Folds B p.next C) :
    (p.trim B C).Near (fun i => cutT (B.le i) (J i)) (fun i => cutM (B.le i) (G i)) := by
  obtain ⟨L,H,l,h,r⟩ := q
  refine ⟨_,_,l.cut f,h.cut f,?_⟩
  filter_upwards [r] with i e
  exact ⟨congrArg (cutT (B.le i)) e.1,congrArg (cutM (B.le i)) e.2⟩

end

end BoussinesqWholePlane.Fiber.Phase.Coupling

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint MeasureTheory Set Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P}
    {T r K m : ℝ} {ht : 0<T} {θ : Field P T} {X : Body P T}

/-- The hypotheses of the mixed projected Jacobi inverse for a displacement triple `X` and a
temperature `θ` on an interval of length `T ≤ 1/8`. Assume the conditions `Base` at radius `r ≤ 1`
with constant `K`, the exterior support information `History` with constant `m ≤ 1/1024`, smoothness
of `X` and `θ` in the label, that the slots of `X` are successive time derivatives, and `r *
kernelCost ≤ 8 K`. Then the coefficients `(1 + D X, D X_t, D X_tt)` and `D (X_tt - (0, θ))` satisfy
`Stable` for the cutoff operators of the anchor `π`, at radius `entryRadius r K` with constant `K`,
coefficient smallness `2 margin K` and cutoff smallness `allowance K = 128 margin K`. -/
theorem stableExact (a : Base ι r K θ X) (old : History ι Γ π ht m θ X)
    (x : Nice X) (t : Reg θ) (y : Motion ht X)
    (short : T ≤ 1/8) (small : m ≤ 1/1024) (u : r ≤ 1) (late : r*kernelCost ≤ 8*K) :
    Stable ι (cutoff π) (entryRadius r K) K (margin K+margin K) (allowance K)
      (frames ι X) (D ι (net θ X)) := by
  have c := shield old.anchor a.rad u a.one late
  have meas (p : P) : MeasurableSet {y : Plane | p+ι y ∈ far π} :=
    (isClosed_le continuous_const (π.continuous.comp (continuous_const.add ι.continuous)).norm
      ).measurableSet
  have mask : Mask ι (far π) (cutoff π) (fun p => CompactRepair.cut (meas p)) := by
    refine ⟨c.norm,c.van,?_,fun p => cut_restrict (meas p),fun p => cut_symm (meas p)⟩
    intro p u
    filter_upwards [cut_ae (meas p) u] with y i
    rw [i]
    by_cases j : p+ι y ∈ (far π) <;> simp [indicator,j]
  have g : Gain ι (entryRadius r K) (margin K) (0:Body P T) :=
    (Gain.zero (entryRadius_pos a.rad a.one)).mono (margin_pos a.one).le
  have w := a.prepare le_rfl x t g (ht:=ht) (by rw [add_zero];exact y)
  rw [add_zero] at w
  have o := a.one
  have k := zero_lt_one.trans_le o
  have hp : 0 < allowance K := mul_pos (by norm_num) (margin_pos o)
  have hs : 6000*K^15*allowance K ≤ 1 := by
    unfold allowance margin
    apply le_of_eq
    field_simp
    ring
  have star : (fun p => adjoint (cutoff π p)) = cutoff π := funext c.sh
  exact ⟨w,short,hp,hs,by unfold allowance;exact le_of_eq (by ring),
    c.high,by rw [star];exact c.high,c.move,old.calm.exterior small mask (by linarith only [short])⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Scales Phase Filter

variable {s : Start} {T : ℝ}

namespace State

variable (a : State s)

/-- For a stage `a`, at every label `p` and every time in `[0, a.T]`, the matrix `Q` of the scene of
its solution satisfies `v · Q v ≥ -(1 - 2^(-i)) |v|²` for all plane vectors `v`, where `i` is the
index of the stage. The stage records this bound for the solution translated by the label of
`(1,1)`; the lemma removes the translation. -/
lemma unshiftLower (p : a.P) (t : Time a.T) :
    Lower (allotted a.i) (atPath a.ι a.θ a.X p t).Q := by
  have e : atPath a.ι (offset (a.ι core) a.θ) (on3 (slide (a.ι core)) a.X)
      (p-a.ι core) t = atPath a.ι a.θ a.X (p-a.ι core+a.ι core) t :=
    sceneShift a.ι (a.ι core) ⟨a.θ,a.X,0,0⟩ _ t
  rw [sub_add_cancel] at e
  rw [← e]
  exact a.station.pressure _ _

/-- Let `a` be a stage with index `i`, let `0 < T` be at most its end time, and let `K` satisfy `8
H_13(i) ≤ K` and `1 ≤ K T`. Then the temperature and the displacement of the stage, restricted to
`[0, T]`, satisfy the conditions `Base` at the radius `H_18(i)⁻¹` with constant `K`. -/
lemma exactBase (ht : 0<T) (l : T ≤ a.endTime) (K : ℝ)
    (k : 8 * Scales.scale 13 a.i ≤ K) (y : 1 ≤ K*T) :
    Base a.ι (previous a.i) K (Fiber.cut (l.trans a.valid) a.θ)
      (cutB (l.trans a.valid) a.X) := by
  have w := a.mat.cut ht (l.trans a.valid)
  have d : T ≤ 1/8 := l.trans a.slot.short
  have z : 1 ≤ Scales.scale 13 a.i := scale_ge _ _
  have u : Scales.scale 13 a.i ≤ K/8 := by linarith
  have h : 8*(Scales.scale 13 a.i)^2 ≤ (K/2)^2 := by
    nlinarith [sq_nonneg (Scales.scale 13 a.i),mul_nonneg (sub_nonneg.mpr k)
      (show 0≤K+8*Scales.scale 13 a.i by linarith)]
  refine ⟨ht,by linarith,by linarith,y,w.stored.flow.mono u,w.stored.net.mono u,?_,?_⟩
  · exact fun p t => lower_of_norm (w.stored.flow.a.entries p t) (w.trueAt p t).det h
  intro p t
  have b : Lower (allotted a.i)
      (atPath a.ι (Fiber.cut (l.trans a.valid) a.θ) (cutB (l.trans a.valid) a.X) p t).Q := by
    rw [cut_atPath _ a.mat.energy.nice a.mat.heat.smooth]
    exact a.unshiftLower _ _
  exact b.cushion (w.trueAt p t).det (by
    apply le_trans (mul_le_mul_of_nonneg_left (allotted_le _) (by positivity))
    nlinarith)

end State

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Phase Scales Endpoint Filter

variable (s : Start) (k : ℕ) {T : ℕ → ℝ} (ht : ∀ i, 0 < T i)
    (l : ∀ i, T i ≤ (s.old k i).endTime) (e : ∀ i, s.stamp (i+1) ≤ T i)

/-- The displacement of the stage `s.old k i`, with its first two time derivatives, restricted to
the interval `[0, T i]`, where `T i` is at most the end time of that stage. -/
def onCut (i : ℕ) := cutB ((l i).trans (s.old k i).valid) (s.old k i).X

/-- The temperature of the stage `s.old k i`, restricted to the interval `[0, T i]`, where `T i` is
at most the end time of that stage. -/
def heatCut (i : ℕ) := Fiber.cut ((l i).trans (s.old k i).valid) (s.old k i).θ

/-- The deformation tensors of depth `k` on the intervals `[0, T i]`: at the index `i` the triple
`(1 + D X, D X_t, D X_tt)` for the displacement `X` of the stage `s.old k i` restricted to `[0, T
i]`. It is the first coefficient of the Jacobi operator at this depth. -/
def jac : (s.atDepth k ht).J4 := fun i =>
  frames (P:=(s.old k i).P) (T:=T i) (s.old k i).ι (s.onCut k l i)

/-- The stress matrices of depth `k` on the intervals `[0, T i]`: at the index `i` the label
derivative `D (X_tt - (0, θ))` of acceleration minus buoyancy, for the displacement `X` and the
temperature `θ` of the stage `s.old k i` restricted to `[0, T i]`. It is the second coefficient of
the Jacobi operator at this depth. -/
def stressCut : (s.atDepth k ht).F4 := fun i =>
  D (P:=(s.old k i).P) (T:=T i) (s.old k i).ι (net (s.heatCut k l i) (s.onCut k l i))

/-- The scale `H_13` at the index of the stage `s.old k i`. It is the size bound carried by the
exact solution of that stage. -/
def initialScale (i : ℕ) := Scales.scale 13 (s.old k i).i

/-- The Gevrey radius `H_18⁻¹` at the index of the stage `s.old k i`, at which the exact solution of
that stage is controlled. -/
def initialRad (i : ℕ) := previous (s.old k i).i

/-- The constant `8 H_13 + |kernelCost| + 1 / s.stamp 1`, where `H_13` is taken at the index of the
stage `s.old k i`. It is used as the constant `K` of the mixed Jacobi inverse at depth `k`: the
three terms account for the size of the coefficients, the cost of the endpoint cutoff and the lower
bound for the length of the interval. -/
def tariff (i : ℕ) := 8*s.initialScale k i + |kernelCost| + (s.stamp 1)⁻¹

/-- At every depth `k` the radii `s.initialRad k` are admissible: they are positive and their
reciprocals have a finite growth rate at index 18. -/
lemma broad_initial : Broad s.horizon (s.initialRad k) := by
  refine ⟨Eventually.of_forall fun _ => previous_pos _,_,(s.oldLevel k 18 1).transfer ?_⟩
  filter_upwards with i
  unfold initialRad previous
  rw [level_neg,inv_inv]

/-- At every depth `k` the constants `s.tariff k` have growth rate at most zero at index 18. -/
lemma light : Growth s.horizon 18 0 (s.tariff k) :=
  (((Growth.num _ _ 8).mul ((s.oldLevel k 13 1).up (by decide : 13<18))).plus
    (Growth.num _ _ |kernelCost|)).plus (Growth.num _ _ _)

/-- The constant `s.tariff k i` is at least eight times the scale `s.initialScale k i`. -/
lemma tariff_ge (i : ℕ) : 8*s.initialScale k i ≤ s.tariff k i := by
  have b : 0 < s.stamp 1 := s.stamp_pos 0
  unfold tariff
  linarith [inv_pos.mpr b, abs_nonneg kernelCost]

/-- The product of the radius `s.initialRad k i` and `kernelCost` is at most `8 * s.tariff k i`.
This is the condition under which the endpoint cutoff satisfies its Gevrey bounds. -/
lemma tariff_late (i : ℕ) : s.initialRad k i * kernelCost ≤ 8*s.tariff k i := by
  have h : 0 < s.stamp 1 := s.stamp_pos 0
  have b : 0 ≤ s.initialScale k i := zero_le_one.trans (scale_ge _ _)
  apply (mul_le_mul_of_nonneg_left (le_abs_self _) (previous_pos _).le).trans
  apply (mul_le_of_le_one_left (abs_nonneg _) (previous_le _)).trans
  unfold tariff
  linarith [inv_pos.mpr h, abs_nonneg kernelCost]

include e in
/-- If `s.stamp (i+1) ≤ T i` for every `i`, then `1 ≤ s.tariff k i * T i`, that is, the reciprocal
of the length of the interval is at most the constant of the inverse. -/
lemma coverCost (i : ℕ) : 1 ≤ s.tariff k i * T i := by
  have b : 0 < s.stamp 1 := s.stamp_pos 0
  have a : 0 ≤ s.initialScale k i := zero_le_one.trans (scale_ge _ _)
  have g : (s.stamp 1)⁻¹ ≤ s.tariff k i := by
    unfold tariff
    linarith [abs_nonneg kernelCost]
  have v : s.stamp 1 ≤ T i := (s.rising.monotone (by omega : 1 ≤ i+1)).trans (e i)
  exact (inv_mul_cancel₀ b.ne').symm.le.trans
    (mul_le_mul g v b.le ((inv_pos.mpr b).le.trans g))

include e in
/-- The mixed projected Jacobi inverse on every admissible interval. Let `0 < T i`, let `T i` be at
most the end time of the stage `s.old k i`, and let `s.stamp (i+1) ≤ T i` for every `i`. Then the
exact coefficients `s.jac k` and `s.stressCut k` of depth `k` satisfy `MixedInvertible`: there are
admissible radii and constants of rate at most zero for which eventually the coefficients are
periodic and satisfy the hypotheses `Stable` of the inverse with the compactly supported endpoint
cutoff. The proof applies `stableExact` to the solution restricted to `[0, T i]`; nothing is
asserted here about finer classes. -/
theorem stableCuts :
    Phase.MixedInvertible (s.atDepth k ht) (s.jac k ht l) (s.stressCut k ht l) := by
  obtain ⟨_,a,r⟩ := s.broad_initial k
  have b i := (s.old k i).exactBase (ht i) (l i) _ (s.tariff_ge k i) (s.coverCost k e i)
  refine ⟨fun i => entryRadius (s.initialRad k i) (s.tariff k i),s.tariff k,
    ⟨Eventually.of_forall fun i => entryRadius_pos (previous_pos _) (b i).one,
      a,r.entryInv (s.light k)⟩,(s.light k).up (by decide : 18<19),?_⟩
  filter_upwards with i
  let u := s.old k i
  have w := u.mat.cut (ht i) ((l i).trans u.valid)
  have f := u.hist.shorten u.mat.energy.nice u.mat.heat.smooth (ht i) ((l i).trans u.valid)
  exact ⟨w.sheet.rep,w.sheet.repC,_,_,stableExact (b i) f w.energy.nice w.heat.smooth
    w.exactPath.path ((l i).trans u.slot.short) (Start.room u.funded)
    (previous_le _) (s.tariff_late k i)⟩

include e in
/-- For every depth `k` and every choice of times with `0 < T i`, `T i` at most the end time of
`s.old k i`, and `s.stamp (i+1) ≤ T i`, the exact deformation tensors and stress matrices of depth
`k` belong to the class of all families of order zero, and the mixed projected inverse preserves
that class. For `k = 0` this is the start of the induction in `baseOld`. -/
theorem startInverse :
    Phase.Flow (whole (s.atDepth k ht)) (s.jac k ht l) ∧
    Coef (whole (s.atDepth k ht)) (s.stressCut k ht l) ∧
    MixedPreserves (whole (s.atDepth k ht)) (s.jac k ht l) (s.stressCut k ht l) := by
  have b := (s.oldLevel k 13 1).up (by decide : 13<19)
  have w i := (s.old k i).mat.cut (ht i) ((l i).trans (s.old k i).valid)
  exact ⟨Flow.ofRegular (s.broad_initial k) b
      (Eventually.of_forall fun i => ⟨(w i).sheet.rep,(w i).stored.flow⟩),
    Coef.ofRegular (s.broad_initial k) b
      (Eventually.of_forall fun i => ⟨(w i).sheet.repC,(w i).stored.net⟩),
    MixedPreserves.whole (s.stableCuts k ht l e)⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Phase Scales Filter Endpoint

variable (s : Start) (k : ℕ) {T : ℕ → ℝ} (ht : ∀ i, 0 < T i)
    (l : ∀ i, T i ≤ (s.old k i).endTime) (e : ∀ i, s.stamp (i+1) ≤ T i)

/-- The coefficient class of depth `k` on the intervals `[0, T i]`, built from the time envelopes of
the stages up to `s.old k i` restricted to these intervals. For `k = 0` it is the class of all
families of order zero. -/
def oldSpace : Space (s.atDepth k ht) := (s.weights k ht l).coefficients ht k

/-- The induction hypothesis at depth `k`. For every choice of times with `0 < T i`, `T i` at most
the end time of `s.old k i`, and `s.stamp (i+1) ≤ T i` for all `i`, the exact deformation tensors
and the exact stress matrices on `[0, T i]` belong to the multiplier version of the class
`s.oldSpace k`, and the mixed projected Jacobi inverse with these coefficients preserves the
class. -/
def RegularOld (s : Start) (k : ℕ) : Prop :=
  ∀ {T : ℕ → ℝ} (ht : ∀ i, 0 < T i) (l : ∀ i, T i ≤ (s.old k i).endTime),
    (∀ i, s.stamp (i+1) ≤ T i) →
    Phase.Flow (s.oldSpace k ht l) (s.jac k ht l) ∧
    Coef (s.oldSpace k ht l) (s.stressCut k ht l) ∧
    MixedPreserves (s.oldSpace k ht l) (s.jac k ht l) (s.stressCut k ht l)

/-- The induction hypothesis `RegularOld` holds at depth zero, where the class consists of all
families of order zero. -/
theorem baseOld : s.RegularOld 0 :=
  fun {_} ht l e => s.startInverse 0 ht l e

variable (v : ∀ i, T i ≤ (s.old (k+1) i).endTime)

/-- For positive times `T i` at most the end time of `s.old (k+1) i`, the intervals `[0, T i]` as a
choice of shorter intervals on the deck `s.stages k`, which carries the two angles inserted at the
stage `s.old k i`. -/
def prefixChild : Prefix (s.stages k) :=
  ⟨T,ht,fun i => (v i).trans (s.old (k+1) i).valid⟩

/-- For positive times `T i` at most the end time of `s.old (k+1) i`, restriction to `[0, T i]` maps
the class `s.regularSpace k` on the deck `s.stages k` into the class `s.oldSpace (k+1)` of the next
depth, in both versions. -/
theorem nextFolds :
    Folds (s.prefixChild k ht v) (s.regularSpace k) (s.oldSpace (k+1) ht v) :=
  s.folds_between k (k+1) (fun i => (s.old k i).pos) (fun _ => le_rfl) ht v
    (fun i => (v i).trans (s.old (k+1) i).valid) (k+1) le_rfl (Nat.le_succ _)

/-- The coupling `p` on the deck `s.stages k` restricted to the intervals `[0, T i]`, where `T i` is
at most the end time of `s.old (k+1) i`: its leading tensors are restricted in time, its class is
`s.oldSpace (k+1)`, and its wavelength and relative size are unchanged. -/
def shortened (p : Coupling (s.stages k)) :=
  p.trim (s.prefixChild k ht v) (s.oldSpace (k+1) ht v)

/-- The separated loads at depth `k + 1` on the intervals `[0, T i]`: scalar families that are the
sum of a member of the energy version of the class of depth `k`, a local family for the left cover
that is constant in the second new angle, and a local family for the right cover that is constant in
the first new angle. The two local terms are eventually unchanged when their inactive angles are
erased. -/
def loads : (s.atDepth (k+1) ht).Fn → Prop :=
  let a := s.weights (k+1) ht v
  let b := a.branches ht k
  PairRep (a.coefficients ht k) b.left b.right (b.keepA k) (b.keepB k)
    (s.leftRay k) (s.rightRay k) true

/-- For positive times `T i` at most the end time of `s.old (k+1) i`, every member of the energy
version of the class `s.oldSpace (k+1)` is approximated to every order, in the energy version, by
the separated loads `s.loads k`. -/
theorem loads_approx {x : (s.atDepth (k+1) ht).Fn}
    (f : InSpace (s.oldSpace (k+1) ht v) true x) :
    Approx (s.atDepth (k+1) ht) true (s.loads k ht v) x := by
  let a := s.weights (k+1) ht v
  exact (a.traced ht k).approx (φ:=s.leftRay k) (ψ:=s.rightRay k)
    (p:=(a.saturation ht k).1) (q:=(a.saturation ht k).2)
    (Eventually.of_forall (a.branches ht k).disjoint) f

variable {s k} {p : Coupling (s.stages k)}

/-- Let `p` be a coupling with `PrincipalData` at depth `k`, and let `T i` be positive and at most
the end time of `s.old (k+1) i`. Then the exact coefficients of depth `k + 1` on `[0, T i]` are near
the leading coefficients of the shortened coupling: they differ from them by the relative size `p.μ`
times families in the multiplier version of `s.oldSpace (k+1)`. -/
theorem PrincipalData.onShorter (h : s.PrincipalData k p) :
    (s.shortened k ht v p).Near (s.jac (k+1) ht v) (s.stressCut (k+1) ht v) := by
  have f := s.nextFolds k ht v
  rw [← h.space] at f
  have a := (h.input.control.endpoint (s.produces k p)).trim f
  have t : s.jac (k+1) ht v = (fun i => cutT ((s.prefixChild k ht v).le i)
      (p.framesOf ((s.engine k p).X + (show p.deck.J2 from fun j => (s.old k j).add.Z)) i)) := by
    funext i
    exact cut_frames (s.old (k+1) i).mat.energy.nice _ _
  have u : s.stressCut (k+1) ht v = (fun i => cutM ((s.prefixChild k ht v).le i)
      (p.netOf (s.engine k p).θ ((s.engine k p).X + (show p.deck.J2 from fun j =>
        (s.old k j).add.Z)) i)) := by
    funext i
    exact cut_net (s.old (k+1) i).mat.energy.nice (s.old (k+1) i).mat.heat.smooth _ _
  rw [t,u]
  exact a

/-- The requirement that the leading problem can be repaired on every admissible interval: for all
times with `0 < T i`, `T i` at most the end time of `s.old (k+1) i`, and `s.stamp (i+1) ≤ T i`,
every vector load whose two components are separated loads is `Repairable` for the coupling `p`
shortened to `[0, T i]`. The definition depends on `p` only; the proof of `PrincipalData` in its
argument is not used. -/
def PrincipalData.OnCuts (_h : s.PrincipalData k p) : Prop :=
  ∀ {T : ℕ → ℝ} (ht : ∀ i, 0 < T i) (v : ∀ i, T i ≤ (s.old (k+1) i).endTime),
    (∀ i, s.stamp (i+1) ≤ T i) →
    ∀ ⦃x⦄, Two (s.loads k ht v) x → (s.shortened k ht v p).Repairable x

/-- The inductive step. If a coupling `p` satisfies `PrincipalData` at depth `k` and separated loads
are repairable on every admissible interval (`OnCuts`), then `RegularOld` holds at depth `k + 1`.
The coefficients are controlled because they are the leading ones plus a small multiple of members
of the class, and preservation of the class follows from `Coupling.Repairable.preserves`, the
approximation of loads by separated ones and the bounds of `stableCuts`. -/
theorem PrincipalData.next (h : s.PrincipalData k p) (r : h.OnCuts) : s.RegularOld (k+1) := by
  intro U hu b e
  let d := s.shortened k hu b p
  have f := s.nextFolds k hu b
  rw [← h.space] at f
  have t : Flow d.next d.leading := h.leading.cut f
  have u : Coef d.next d.stress := h.stress.cut f
  obtain ⟨a,l,j⟩ := s.ratioBound k
  have g : Cost s.horizon a d.μ := by
    change Cost _ _ p.μ
    rw [h.gain]
    exact j
  have n : d.Near (s.jac (k+1) hu b) (s.stressCut (k+1) hu b) := h.onShorter hu b
  refine ⟨?_,?_,?_⟩
  · obtain ⟨L,M,i,m,y⟩ := n
    exact (t.add (i.scale (g.weaken l.le))).congr (y.mono fun _ z => z.1.symm)
  · obtain ⟨L,M,i,m,y⟩ := n
    exact (u.add (m.scale (g.weaken l.le))).congr (y.mono fun _ z => z.2.symm)
  apply Coupling.Repairable.preserves _ t u g l n (s.stableCuts (k+1) hu b e)
  intro x w c
  obtain ⟨y,i,m⟩ := s.loads_approx k hu b w.x c
  obtain ⟨z,o,l⟩ := s.loads_approx k hu b w.y c
  exact ⟨fun a => (y a,z a),⟨m,l⟩,r hu b e ⟨i,o⟩⟩

/-- The statement about one insertion that drives the induction: for every depth `k` at which
`RegularOld` holds there is a coupling on the deck `s.stages k` that satisfies `PrincipalData` and
whose separated loads are repairable on every admissible interval. It is a hypothesis in this module
and is proved for every `s` in `Start.singleStep`. -/
def SingleStep (s : Start) : Prop :=
  ∀ k, s.RegularOld k → ∃ p : Coupling (s.stages k), ∃ h : s.PrincipalData k p, h.OnCuts

/-- If `SingleStep` holds for `s`, then `RegularOld` holds at every depth, and `s.Windows` holds: at
each depth there is a class, with a packet approximation at each extension, that contains all the
normalized increments. -/
theorem propagate (g : s.SingleStep) : (∀ k, s.RegularOld k) ∧ s.Windows := by
  have y (k : ℕ) : s.RegularOld k := by
    induction k with
    | zero => exact s.baseOld
    | succ k ih =>
      obtain ⟨_,h,r⟩ := g k ih
      exact h.next r
  refine ⟨y,principal_windows fun k => ?_⟩
  obtain ⟨p,h,_⟩ := g k (y k)
  exact ⟨p,h⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start
