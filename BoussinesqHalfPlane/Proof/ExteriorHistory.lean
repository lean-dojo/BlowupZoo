/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.ExteriorCutoff

/-!
# The exterior invariant carried from stage to stage

The information about the exterior region that is carried along the stages. `History` consists of a
map `π` giving the physical coordinates of a label, smallness of the coefficients and vanishing of
the temperature gradient where `‖π p‖ ≥ 2`, and zero initial curl where `‖π p‖ > 4`. It holds for
the fluid at rest (`rest`) and is preserved by shortening the time interval (`History.shorten`). The
module `Quadrants` proves that it also holds, with a larger smallness constant, after the insertion
of four reflected packets and the Newton correction.

`Slice.Controlled.zero` deduces that the curl of a stage vanishes at every time at labels of norm
larger than four. This gives the compact support of the vorticity in labels. `terminal_core` and
`local_trace` relate the mixed endpoint condition to the Dirichlet condition in the core.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open Endpoint Signal MeasureTheory Set Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r R M δ ε : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {Γ S : Set P} {d : ℕ} {π : Hom P Plane}
  {X : Body P T} {θ : Field P T} {n : Plane}
  {σ : Signal P T} {ρ : Clock T}

/-- The extension of `π` to the label space `P × ℝ` with one more angle: `(p,z) ↦ π p`. -/
def liftAnchor (π : Hom P Plane) := π.comp (fst ℝ P ℝ)

/-- If `π` satisfies `Anchor` for `ι` and `Γ`, then `liftAnchor π` satisfies it for the embedding
`tower ι n δ` with one more angle and the periods `Γ × ℤ`. -/
lemma Anchor.more (a : Anchor ι Γ π) (n : Plane) (δ : ℝ) :
    Anchor (tower ι n δ) (nextPeriods Γ) (liftAnchor π) :=
  ⟨a.right,fun _ e => a.zero _ e.1,(opNorm_comp_le _ _).trans
    ((mul_le_mul a.norm (norm_fst_le _ _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open Endpoint Signal MeasureTheory Set Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r R M δ ε : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {Γ S : Set P} {d : ℕ} {π : Hom P Plane}
  {X : Body P T} {θ : Field P T} {n : Plane}
  {σ : Signal P T} {ρ : Clock T}

variable {b' : Signal P T}

/-- If `Calm` holds on `far π` for `X` and `θ`, both smooth, then at every label `p` with `‖π p‖ ≥
2` the two derivatives `∂₁θ` and `∂₂θ` along `ι` vanish at all times. -/
lemma calm_grad (h : Calm ι (far π) ht B θ X)
    (x : Nice X) (heat : Reg θ) (p : P) (i : p ∈ far π) :
    dx ι θ p = 0 ∧ dy ι θ p = 0 := by
  have f : Good (forcing θ) := ⟨contDiff_const,heat⟩
  have k (t : Time T) : entries (D ι (forcing θ)) p t = 0 := by
    have g := h.flat p i t
    rw [net,D_sub ι x.c f] at g
    change entries (D ι X.2.2) p t =
      entries (D ι X.2.2) p t - entries (D ι (forcing θ)) p t at g
    exact (sub_eq_self.mp g.symm)
  exact ⟨ContinuousMap.ext fun t => congrArg (fun v => v.2.1) (k t),
    ContinuousMap.ext fun t => congrArg (fun v => v.2.2) (k t)⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair

namespace BoussinesqWholePlane.Fiber.CompactRepair

noncomputable section

open Endpoint Signal MeasureTheory Set Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T T' K A B N r s R M δ ε m : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {Γ S : Set P} {π : Hom P Plane}
  {X : Body P T} {θ : Field P T} {n : Plane}
  {u' : Signal P T} {ρ : Clock T} {i' : ℕ}
  {Q : Body (P × ℝ) T}
  {a' : u'.Flight ι Γ ht θ X n S ρ r A R K i'} {q' : Fit r A R K i' δ M ε}

/-- The information about the exterior region that is carried from stage to stage, for a stage with
temperature `θ` and displacement triple `X` on the label space `P`. It is the input for the
vanishing of the curl at far labels (`Slice.Controlled.zero`). -/
structure History (ι : Hom Plane P) (Γ : Set P) (π : Hom P Plane)
    (ht : 0<T) (m : ℝ) (θ : Field P T) (X : Body P T) : Prop where
  /-- The map `π` recovers the physical coordinates of a label (`Anchor`). -/
  anchor : Anchor ι Γ π
  /-- At labels with `‖π p‖ ≥ 2` the matrices `D X`, `D X_t` and `D (X_tt - (0,θ))` are bounded by
  `m` and the label gradient of the temperature vanishes; at time `0` the deformation gradient is
  the identity everywhere. -/
  calm : Calm ι (far π) ht m θ X
  /-- At labels with `‖π p‖ > 4` the label curl of the initial velocity vanishes. -/
  zero : ∀ p, 4 < ‖π p‖ → rot ι X.2.1 p (start ht) = 0

/-- The fluid at rest, with zero temperature and zero displacement on the label space `ℝ²`,
satisfies `History` on every interval `[0,T]`, with `ι` and `π` the identity, period set `{0}` and
bound `m = 0`. -/
theorem rest (ht : 0<T) : History Rest.base {0} Rest.base ht 0 0 0 := by
  refine ⟨⟨fun _ => rfl,fun _ i => i,by unfold Rest.base;rw [norm_id]⟩,?_,?_⟩
  · change Quiet (far Rest.base) ht 0 (frame Rest.base 0) (D Rest.base 0)
      (D Rest.base 0) (D Rest.base (net 0 0))
    rw [Rest.net_eq,Rest.frame_eq,Rest.matrix]
    constructor
    · intro p;rfl
    · intro p h t;rfl
    · intro p h t
      change ‖(unit : Quad ℝ) - unit‖ ≤ 0
      simp
    · intro p h t;exact (norm_zero (E:=Quad ℝ)).le
    · intro p h t;exact (norm_zero (E:=Quad ℝ)).le
  · intro p h
    change rot Rest.base (0 : Vec Plane T) p (start ht) = 0
    simp [rot,dx,dy,col_zero]

/-- If `X` and `θ` are smooth and satisfy `History` on `[0,T]`, then their restrictions to a shorter
interval `[0,T']`, `0 < T' ≤ T`, satisfy it with the same bound `m`. -/
theorem History.shorten (a : History ι Γ π ht m θ X)
    (x : Nice X) (h : Reg θ) (ht' : 0<T') (k : T' ≤ T) :
    History ι Γ π ht' m (Fiber.cut k θ) (cutB k X) := by
  refine ⟨a.anchor,?_,?_⟩
  · change Quiet (far π) ht' m (frame ι (cutV k X.1)) (D ι (cutV k X.2.1))
      (D ι (cutV k X.2.2)) (D ι (net (Fiber.cut k θ) (cutB k X)))
    rw [cut_frame x.a,cut_D x.b,cut_D x.c,cut_net x h]
    exact ⟨a.calm.init,fun p i t => a.calm.flat p i (toTime k t),
      fun p i t => a.calm.near p i (toTime k t),fun p i t => a.calm.slow p i (toTime k t),
      fun p i t => a.calm.press p i (toTime k t)⟩
  · intro p i
    change (column (ι ex) (Fiber.cut k X.2.1.2) - column (ι ey) (Fiber.cut k X.2.1.1)) p
      (start ht') = 0
    rw [cut_col x.b.y,cut_col x.b.x]
    exact a.zero p i

/-- Let `(x,y,z)` solve the mixed Jacobi problem with the endpoint operators `cutoff π`, with `x`
smooth. Then the position `x` vanishes at the final time `T` at every label `p` with `‖π p‖ < 2`. So
in the core the solution satisfies the Dirichlet condition. -/
theorem terminal_core {F G L C : Mat P T} {u x y z : Vec P T}
    (h : Jacobi ι (cutoff π) ht F G L C u x y z)
    (sm : Good x) (p : P) (i : ‖π p‖ < 2) : spot x p (finish ht) = 0 := by
  obtain ⟨V,W,A,v,_,_,k⟩ := h.traces
  let t := finish ht
  let U := {y : Plane | ‖y + π p‖ < 2}
  have o : IsOpen U := isOpen_lt (continuous_id.add continuous_const).norm continuous_const
  have j : (0 : Plane) ∈ U := by simpa [U] using i
  have support : ∀ᵐ y ∂volume, y ∈ U → pos (V p t).val y = 0 := by
    unfold t
    rw [(k p).end_eq]
    exact weights_fit.vanish _ _
  let f := fun y => spot x (p+ι y) t
  have c : Continuous f := by
    have d {g : Field P T} (s : Reg g) : Continuous (fun y => g (p+ι y) t) :=
      ((timeEval t).continuous.comp s.continuous).comp (continuous_const.add ι.continuous)
    exact (d sm.x).prodMk (d sm.y)
  have e : f =ᵐ[volume.restrict U] fun _ => (0 : Plane) := by
    apply (ae_restrict_iff' o.measurableSet).mpr
    filter_upwards [support,v p t] with y b r l
    exact r.symm.trans (b l)
  have r := Measure.eqOn_of_ae_eq e c.continuousOn continuousOn_const
    (by rw [o.interior_eq]; exact subset_closure) j
  simpa [f,t] using r

/-- If a solenoidal field `w` vanishes at almost every `y` with `‖y + a‖ ≥ 2`, then `b b* w = 0` for
the operator `b = band weights a`. -/
lemma kill_local (a : Plane) (w : Sol)
    (i : ∀ᵐ y ∂volume, 2 ≤ ‖y+a‖ → pos w.val y = 0) :
    band weights a (adjoint (band weights a) w) = 0 := by
  have k (v : Sol) : ⟪w,band weights a v⟫ = 0 := by
    change ⟪w.val,(band weights a v).val⟫ = 0
    rw [(inner_plane _ _).2]
    apply integral_eq_zero_of_ae
    filter_upwards [i,weights_fit.vanish a v] with y e j
    rcases lt_or_ge ‖y+a‖ 2 with l|l
    · simp [j l,pair]
    · simp [e l,pair]
  have u : adjoint (band weights a) w = 0 := by
    apply ext_inner_right ℝ
    intro y
    rw [adjoint_inner_left,k,inner_zero_left]
  rw [u,map_zero]

/-- Let `w = v'` and `z = w'` be paths of solenoidal fields with `v(0) = v(T) = 0`. If the initial
velocity `w(0)` vanishes at almost every `y` with `‖y + a‖ ≥ 2`, then `(v,w,z)` satisfies the mixed
endpoint conditions for the operator `band weights a`. -/
theorem local_trace {v w z : Path T Sol} (a : Plane)
    (u : Rate ht v w) (b : Rate ht w z) (j : v (start ht)=0) (e : v (finish ht)=0)
    (i : ∀ᵐ y ∂volume, 2 ≤ ‖y+a‖ → pos (w (start ht)).val y = 0) :
    Mixed.Trace ht (band weights a) v w z :=
  Mixed.Trace.of_local u b j e (kill_local _ _ i)

namespace Slice

/-- The set of matrix fields on the plane that occur as physical velocity gradients of a stage: `G`
is `Controlled` if there are a material solution `(θ, X)` (`Material`) satisfying `History` and a
time `t` in its interval such that `G(y)` is the matrix `M = F_t · adj F` at the label `ι y` and
time `t`. The label space, the time interval and all constants may be different for different
`G`. -/
inductive Controlled : (Plane → Quad ℝ) → Prop where
  | stage {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {T r m A : ℝ} {ι : Hom Plane P} {Γ : Set P} {π : Hom P Plane} {ht : 0<T}
      {d : ℕ} {θ : Field P T} {X : Body P T}
      (a : Material ι Γ ht d r A θ X) (h : History ι Γ π ht m θ X) (t : Time T) :
      Controlled (fun y => (atPath ι θ X (ι y) t).M)

/-- Vanishing of the curl at far labels: if `G` is `Controlled`, then `G(a)₂₁ - G(a)₁₂ = 0` at every
label `a` of the plane with `‖a‖ > 4` in the maximum norm. The curl is constant in time there
because the temperature gradient vanishes, and it is zero initially by `History`. -/
theorem Controlled.zero {G : Plane → Quad ℝ} (c : Controlled G) (a : Plane) (i : 4 < ‖a‖) :
    Vortex.spin (G a) = 0 := by
  cases c with
  | @stage P _ _ T r m A ι Γ π ht d θ X q h t =>
    have j : 4 < ‖π (ι a)‖ := by rw [h.anchor.right];exact i
    obtain ⟨u,v⟩ := calm_grad h.calm q.energy.nice q.heat.smooth (ι a)
      (show ι a ∈ far π from (by norm_num : (2:ℝ) ≤ 4).trans j.le)
    exact (transported q.exactPath q.stored q.energy q.heat u v t).trans (h.zero _ j)

end Slice

end

end BoussinesqWholePlane.Fiber.CompactRepair
