/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Angle

/-!
# The Newton iteration with a frequency-independent count of the derivative loss

This module runs the Newton scheme of `Proof/Newton.lean` for an approximate Lagrangian solution
(`Trial`) in a parameter space `P` carrying additional periodic angles, in such a way that the
constants do not depend on the frequencies of the angles: they are linear in a bound `M ≥ ‖ι‖` for
the embedding `ι : ℝ² → P` of the physical plane, and the defects decay geometrically at any
prescribed rate `0 < δ ≤ 1/2` allowed by the size of the input.

* `Mesh.dense` is the uniform evaluation lemma with an arbitrary relative gap: a continuous
  `Γ`-periodic representative `f` of a family `u` with Gevrey bound of radius `r` and size `A`
  satisfies a Gevrey bound of radius `s ≤ (1 - 1/W) r` and size `3 (64 (d+1)² W² / s)^(d+1) A`.
* `coarse`, `sharp`, `stride`, `rateCost`, `outlay` are the constants `B_d`, `J_d`, `D_d`, `𝒞` of
  the companion; `Trial.dense` is one Newton step between the radii `radius r n > radius r (n+1)`
  with all losses counted by `rateCost r K M d * stride d ^ n`.
* `Dense` packages the hypotheses of the iteration, `Dense.rounds` is the resulting sequence of
  trial solutions with defects at most `debt e δ d n = e (δ / stride d)^n`. `Dense.converge` sums
  the corrections of any such sequence of states to an exact Lagrangian solution `X + Z`
  (`Dense.Limit`) with the tail bound `2 zCost K e δ^n` for `Z` minus the `n`-th partial
  correction, and `Dense.endpoint` is the case of `Dense.rounds` (`Dense.Output`).
* `Dense.Limit.sup`, `der`, `tail_sup`, `tail_der` convert the energy bounds on the limit and on
  its tails into uniform (multiplier) bounds on `Z` and on its plane derivatives.
* `Stable`, `Resolves`, `TraceStep`, `Hop` record each Newton step as the solution of a projected
  Jacobi problem; `Stable.unicity`, `Stable.bound`, `Stable.cyclic`, `Stable.error` are uniqueness
  and stability of that solution among bodies with some finite energy bound.

Conventions. `Field P T` is `P → C([0,T], ℝ)`, `Vec` a pair of fields, `Mat` a 2×2 matrix of
fields; a `Body` is a triple of `Vec` (a vector field with its first two time derivatives when it
is a `Motion`) and a `Tensor` a triple of `Mat`. `Energy ι r A f` says that `f` is continuous and
represents on every plane `p + ι ℝ²` a family `P → C([0,T], L²(ℝ²))` with Gevrey-2 bound
`Bound r A` (weights `rⁿ/(n!)²`); `Mult ι r A f` says that `f` itself satisfies `Bound r A`
(and has bounded continuous restrictions to these planes). `VectorBound`, `BodyEnergy` ask for
`Energy` of every entry, `Uniform`, `BodySup`, `TensorSup` for `Mult` of every entry.

This formalizes the lemma on uniform evaluation and the subsections "Counting the derivative
loss" and "The infinite correction and its remainder" of the companion (pages 15, 23, 24).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Gevrey
variable {r s W : ℝ} {d : ℕ}

/-- For real `W ≥ 1`, an integer `d ≥ 1` and every `n`,
`((n+1)²)^d (1 - 1/W)^n ≤ (16 d² W²)^d`: a geometric factor of ratio `1 - 1/W` absorbs the
polynomial growth `(n+1)^(2d)`. -/
lemma mesh_factor (w : 1 ≤ W) (hd : 0 < d) (n : ℕ) :
    (((n:ℝ)+1)^2)^d * (1-1/W)^n ≤ (16*(d:ℝ)^2*W^2)^d := by
  have y := zero_lt_one.trans_le w
  have x : (1:ℝ) ≤ d := by exact_mod_cast hd
  let q := 1-1/(W*(d:ℝ))
  have j : 0 ≤ 1-1/W := sub_nonneg.mpr ((div_le_iff₀ y).mpr (by simpa))
  have a : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
    (by rw [one_mul];exact one_le_mul_of_one_le_of_one_le w x))
  have b : q ≤ 1 := sub_le_self _ (by positivity)
  have e : 1-1/W ≤ q^d := by
    unfold q
    rw [sub_eq_add_neg 1 (1/(W*(d:ℝ)))]
    apply le_trans _ (one_add_mul_le_pow (by unfold q at a;linarith) d)
    field_simp
    linarith
  have h := geom_sq a b n
  rw [show 1-q=1/(W*(d:ℝ)) by unfold q;ring] at h
  have z : ((n:ℝ)+1)^2 * q^n ≤ 16*(d:ℝ)^2*W^2 := by
    field_simp at h
    linarith [show 0 ≤ (d:ℝ)^2*W^2 by positivity]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j e n) (by positivity)).trans
  rw [←pow_mul q,Nat.mul_comm d n,pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) z _

/-- With the Gevrey weights `weight r n = rⁿ/(n!)²` and the mesh widths
`cell s n = s/(2(n+1)²)`: if `0 < s`, `0 < r`, `W ≥ 1`, `s ≤ (1 - 1/W) r` and `d ≥ 1`, then
`weight s n * (2/cell s n)^d ≤ price (s/W²) d * weight r n`, where
`price (s/W²) d = (64 d² W²/s)^d`. The cost of a mesh of width `cell s n` in order `n` is paid by
passing from radius `r` to radius `s`. -/
lemma stretch_cell (hs : 0<s) (w : 1≤W) (hr : 0<r) (h : s ≤ (1-1/W)*r)
    (hd : 0<d) (n : ℕ) :
    weight s n * (2/cell s n)^d ≤ price (s/W^2) d * weight r n := by
  have wp := zero_lt_one.trans_le w
  have e : s^n ≤ (1-1/W)^n*r^n := by
    rw [← mul_pow];exact pow_le_pow_left₀ hs.le h _
  have c : 2/cell s n = (4/s)*((n:ℝ)+1)^2 := by unfold cell; field_simp;norm_num
  have k : price (s/W^2) d = (4/s)^d*(16*(d:ℝ)^2*W^2)^d := by
    rw [price,← mul_pow]
    congr 1
    field_simp
    ring
  rw [c,mul_pow,k,weight,weight]
  have y := mul_le_mul_of_nonneg_left (mesh_factor w hd n)
    (show 0 ≤ (4/s)^d*r^n / (n.factorial:ℝ)^2 by positivity)
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right e (by positivity))
    (by positivity)).trans
  convert y using 1 <;> ring

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ι : Hom Plane P} {Γ : Set P} {d n : ℕ}
  {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {u : P → C(I,H)} {f : P → C(I,ℝ)} {r h A B : ℝ}
open Gevrey Finset
variable {s W : ℝ}

/-- Summed form of `stretch_cell`. Let `0 < s`, `0 < r`, `W ≥ 1`, `s ≤ (1 - 1/W) r`, and let
`a`, `b` be nonnegative sequences whose weighted partial sums satisfy `size r i a ≤ A` and
`size s i b ≤ B` for all `i`. Then for every `N` the sequence
`i ↦ (2/cell s i)^(d+1) a i + cell s i * b (i+1)` has `size s N` at most
`price (s/W²) (d+1) * A + B/2`. -/
lemma absorb_stretched (hs : 0 < s) (hr : 0<r) (w : 1≤W) (h : s ≤ (1-1/W)*r)
    {a b : ℕ → ℝ} (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i)
    (ha : ∀ i, size r i a ≤ A) (hb : ∀ i, size s i b ≤ B) (N : ℕ) :
    size s N (fun i => (2/cell s i)^(d+1)*a i + cell s i*b (i+1))
      ≤ price (s/W^2) (d+1)*A + B/2 := by
  have wp := zero_lt_one.trans_le w
  have pd := Nat.zero_lt_succ d
  unfold size
  simp only [mul_add,Finset.sum_add_distrib]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha N) (cost_pos (by positivity) pd).le)
    rw [size,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (stretch_cell hs w hr h pd i) (na i)
  · simp_rw [← mul_assoc,cell_weight,div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have w := hb (N+1)
    rw [size,sum_range_succ'] at w
    exact (le_add_of_nonneg_right (mul_nonneg (weight_nonneg hs.le 0) (nb 0))).trans w

/-- One improvement step for the Gevrey bound of a representative. Assume `Mesh ι Γ d`, that
`f : P → C(I,ℝ)` is `Γ`-periodic and represents `u : P → C(I, L²(ℝ²))` at every time
(`Graph ι u f`), `Bound r A u`, `Bound s B f`, `s ≤ 1`, `W ≥ 1` and `s ≤ (1 - 1/W) r`. Then
`Bound s (price (s/W²) (d+1) * A + B/2) f`: the previous size `B` of `f` enters only with the
factor `1/2`. -/
lemma Mesh.tighten (D : Mesh ι Γ d) (c : Repeats Γ f) (g : Graph ι u f)
    (hu : Bound r A u) (hf : Bound s B f) (hb : s ≤ 1) (w : 1≤W) (h : s ≤ (1-1/W)*r) :
    Bound s (price (s/W^2) (d+1)*A + B/2) f := by
  obtain ⟨a,l,e⟩ := hu.jets
  obtain ⟨b,k,t⟩ := hf.jets
  exact ⟨hf.rad,hf.smooth,_,fun p i => D.jet_bound c g hu.smooth hf.smooth
    (cell_pos hf.rad i) (cell_small hb i) (fun q => l q i) (fun q => k q (i+1)) p,
    absorb_stretched hf.rad hu.rad w h (envelope_nn' l) (envelope_nn' k) e t⟩

/-- Uniform evaluation with an arbitrary relative gap (the companion's lemma on uniform
evaluation). Assume `Mesh ι Γ d`, that `f : P → C(I,ℝ)` is continuous, `Γ`-periodic and represents
`u : P → C(I, L²(ℝ²))` at every time, `Bound r A u`, `0 < s ≤ 1`, `W ≥ 1` and `s ≤ (1 - 1/W) r`.
Then `Bound s (3 * price (s/W²) (d+1) * A) f`, i.e. the Gevrey size of `f` at radius `s` is at
most `3 (64 (d+1)² W²/s)^(d+1) A`, independently of `ι`. Compared with `Mesh.embed` the
requirement `2s ≤ r` is replaced by the gap `1/W`. -/
lemma Mesh.dense (D : Mesh ι Γ d) (c : Repeats Γ f) (g : Graph ι u f)
    (hu : Bound r A u) (sf : Continuous f) (hs : 0 < s) (hb : s ≤ 1) (w : 1≤W) (h : s ≤ (1-1/W)*r) :
    Bound s (3*price (s/W^2) (d+1)*A) f := by
  have wp := zero_lt_one.trans_le w
  have i : s<r := h.trans_lt (mul_lt_of_lt_one_left hu.rad (sub_lt_self _ (by positivity)))
  have e : Bound s (embedCost r s ‖ι‖ * A) f := by
    rw [g.eq_lift hu.smooth sf]
    exact hu.readout ι hs i le_rfl
  let C := price (s/W^2) (d+1)
  have pc : 0 < C := cost_pos (by positivity) (Nat.zero_lt_succ d)
  let B := embedCost r s ‖ι‖
  have j (n : ℕ) : Bound s ((2*C + B*(1/2)^n)*A) f := by
    induction n with
    | zero => simpa only [pow_zero,mul_one] using
        e.mono (mul_le_mul_of_nonneg_right (show B ≤ 2*C + B by linarith) hu.nn)
    | succ m ih =>
      apply (D.tighten c g hu ih hb w h).mono
      change C*A + _ ≤ _
      exact le_of_eq (by rw [pow_succ];ring)
  have t : Tendsto (fun n : ℕ => B*(1/2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul B
  obtain ⟨n,y⟩ := (t.eventually (gt_mem_nhds pc)).exists
  apply (j n).mono
  apply mul_le_mul_of_nonneg_right _ hu.nn
  change 2*C + _ ≤ 3*C
  change B*(1/2)^n < C at y
  linarith

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {d n : ℕ}

/-- The constant `coarse r d = 3 (8192 (d+1)²/r)^(d+1)` (`B_d` in the companion, with base
radius `r`): the factor, up to `(4^(d+1))^n`, by which the uniform evaluation at the midpoint
between `radius r n` and `radius r (n+1)` increases a Gevrey size (`midpoint_cost`). -/
def coarse (r : ℝ) (d : ℕ) := 3 * (8192*((d:ℝ)+1)^2/r)^(d+1)
/-- The constant `stride d = 4^(d+2)` (`D_d` in the companion): the ratio by which the cost of
one Newton step grows from one step to the next. -/
def stride (d : ℕ) := (4:ℝ)^(d+2)
/-- The midpoint `(radius r n + radius r (n+1))/2` of two consecutive radii of the sequence
`radius r n = r/2 + (r/2) 2⁻ⁿ`. -/
def midpointR (r : ℝ) (n : ℕ) := (radius r n+radius r (n+1))/2

/-- For `r > 0` the constant `coarse r d` is positive. -/
lemma coarse_pos (h : 0<r) (d : ℕ) : 0 < coarse r d := by unfold coarse; positivity
/-- `1 ≤ stride d = 4^(d+2)`. -/
lemma stride_one (d : ℕ) : 1≤ stride d := one_le_pow₀ (by norm_num)
/-- `0 < stride d`. -/
lemma stride_pos (d : ℕ) : 0< stride d := zero_lt_one.trans_le (stride_one d)

/-- For `r > 0` the midpoint lies strictly between the two radii:
`radius r (n+1) < midpointR r n < radius r n`. -/
lemma midpoint_gap (h : 0<r) (n : ℕ) :
    radius r (n+1) < midpointR r n ∧ midpointR r n < radius r n := by
  unfold midpointR
  constructor <;> linarith [radius_decreases h n]

/-- For `r > 0` the midpoint `midpointR r n` is positive. -/
lemma midpoint_pos (h : 0<r) (n : ℕ) : 0 < midpointR r n :=
  (radius_pos h _).trans (midpoint_gap h n).1

/-- For `r > 0`, `midpointR r n ≤ (1 - 1/(8·2ⁿ)) * radius r n`: the midpoint has relative gap
at least `1/W` to `radius r n` with `W = 8·2ⁿ`, as required by `Mesh.dense`. -/
lemma midpoint_budget (h : 0<r) (n : ℕ) :
    midpointR r n ≤ (1-1/(8*2^n))*radius r n := by
  have q := radius_le h n
  have i : 1/(8*2^n)*radius r n ≤ (radius r n - radius r (n+1))/2 := by
    rw [radius_gap,div_pow]
    exact (mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ 1/(8*2^n))).trans
      (le_of_eq (by field_simp;ring))
  unfold midpointR
  linarith

/-- For `r > 0`, the constant of `Mesh.dense` at radius `midpointR r n` with `W = 8·2ⁿ` satisfies
`3 * price (midpointR r n/(8·2ⁿ)²) (d+1) ≤ coarse r d * (4^(d+1))^n`. -/
lemma midpoint_cost (h : 0<r) (n d : ℕ) :
    3*price (midpointR r n / (8*2^n)^2) (d+1) ≤
      coarse r d*((4:ℝ)^(d+1))^n := by
  have g := midpoint_pos h n
  have k : r/2 ≤ midpointR r n := (radius_half h _).trans (midpoint_gap h n).1.le
  rw [coarse,mul_assoc,←pow_mul (4:ℝ),Nat.mul_comm (d+1) n,pow_mul,←mul_pow,price]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_pow,←pow_mul (2:ℝ),Nat.mul_comm n, pow_mul]
  push_cast
  rw [show (2:ℝ)^2=4 by norm_num]
  field_simp
  linarith

/-- For `r > 0`, the loss factor for one derivative between the midpoint and the next radius
satisfies `tax (midpointR r n) (radius r (n+1)) ≤ taxMax r * 4ⁿ = (1024/r) 4ⁿ`. -/
lemma midpoint_tax (h : 0<r) (n : ℕ) :
    tax (midpointR r n) (radius r (n+1)) ≤ taxMax r * 4^n := by
  have j := midpoint_gap h n
  exact tax_le h (j.2.le.trans (radius_le h n))
    (by unfold midpointR;linarith [radius_decreases h n])

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {d n : ℕ}

/-- From energy bounds to uniform bounds, for one scalar field. If `Energy ι r A f`,
`Mesh ι Γ d`, `f` is `Γ`-periodic, `0 < s ≤ 1` and `2s ≤ r`, then
`Mult ι s (3 * price s (d+1) * A) f`. -/
lemma Energy.mesh (h : Energy ι r A f) (D : Mesh ι Γ d) (a : Repeats Γ f)
    (hs : 0<s) (le : s≤1) (m : 2*s ≤ r) :
    Mult ι s (3*price s (d+1)*A) f := by
  obtain ⟨w,c,g⟩ := h.rep
  exact ⟨D.embed a g c h.cont hs le m,(h.embed hs (by linarith) le_rfl).path⟩

/-- `Energy.mesh` for both components of a vector field: if `VectorBound ι r A x`,
`Mesh ι Γ d`, `x` is `Γ`-periodic, `0 < s ≤ 1` and `2s ≤ r`, then
`Uniform ι s (3 * price s (d+1) * A) x`. -/
lemma VectorBound.mesh (h : VectorBound ι r A x) (D : Mesh ι Γ d) (a : Periods Γ x)
    (hs : 0<s) (le : s≤1) (m : 2*s ≤ r) :
    Uniform ι s (3*price s (d+1)*A) x :=
  ⟨h.x.mesh D a.x hs le m,h.y.mesh D a.y hs le m⟩

/-- `Energy.mesh` for all entries of a body: if `BodyEnergy ι r A X`, `Mesh ι Γ d`, `X` is
`Γ`-periodic, `0 < s ≤ 1` and `2s ≤ r`, then `BodySup ι s (3 * price s (d+1) * A) X`. -/
lemma BodyEnergy.mesh (h : BodyEnergy ι r A X) (D : Mesh ι Γ d) (a : Cyclic Γ X)
    (hs : 0<s) (le : s≤1) (m : 2*s ≤ r) :
    BodySup ι s (3*price s (d+1)*A) X :=
  ⟨h.a.mesh D a.a hs le m,h.b.mesh D a.b hs le m,h.c.mesh D a.c hs le m⟩

/-- From energy bounds to uniform bounds along the radii `radius r n`. If
`Energy ι (radius r n) A f`, `Mesh ι Γ d`, `f` is `Γ`-periodic and `0 < r ≤ 1`, then
`Mult ι (midpointR r n) (coarse r d * (4^(d+1))^n * A) f`. This is `Mesh.dense` with
`W = 8·2ⁿ`. -/
lemma Energy.dense (h : Energy ι (radius r n) A f) (D : Mesh ι Γ d) (a : Repeats Γ f)
    (hr : 0<r) (l : r≤1) :
    Mult ι (midpointR r n) (coarse r d*((4:ℝ)^(d+1))^n*A) f := by
  obtain ⟨w,c,g⟩ := h.rep
  have m := (midpoint_gap hr n).2
  have e := midpoint_pos hr n
  have y := m.le.trans ((radius_le hr n).trans l)
  have j : 1≤8*(2:ℝ)^n := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  exact ⟨(D.dense a g c h.cont e y j (midpoint_budget hr n)).mono
    (mul_le_mul_of_nonneg_right (midpoint_cost hr n d) h.nn),(h.embed e m le_rfl).path⟩

/-- `Energy.dense` for both components of a vector field: if
`VectorBound ι (radius r n) A x`, `Mesh ι Γ d`, `x` is `Γ`-periodic and `0 < r ≤ 1`, then
`Uniform ι (midpointR r n) (coarse r d * (4^(d+1))^n * A) x`. -/
lemma VectorBound.dense (h : VectorBound ι (radius r n) A x) (D : Mesh ι Γ d)
    (a : Periods Γ x) (hr : 0<r) (l : r≤1) :
    Uniform ι (midpointR r n) (coarse r d*((4:ℝ)^(d+1))^n*A) x :=
  ⟨h.x.dense D a.x hr l,h.y.dense D a.y hr l⟩

/-- `Energy.dense` for all entries of a body: if `BodyEnergy ι (radius r n) A X`,
`Mesh ι Γ d`, `X` is `Γ`-periodic and `0 < r ≤ 1`, then
`BodySup ι (midpointR r n) (coarse r d * (4^(d+1))^n * A) X`. -/
lemma BodyEnergy.dense (h : BodyEnergy ι (radius r n) A X) (D : Mesh ι Γ d)
    (a : Cyclic Γ X) (hr : 0<r) (l : r≤1) :
    BodySup ι (midpointR r n) (coarse r d*((4:ℝ)^(d+1))^n*A) X :=
  ⟨h.a.dense D a.a hr l,h.b.dense D a.b hr l,h.c.dense D a.c hr l⟩

/-- Uniform bound for the plane derivatives of a body: if `BodySup ι r A X`, `0 < s < r` and
`‖ι‖ ≤ B`, then the three matrices `jetD ι X` of derivatives of the components of `X` along the
plane `ι ℝ²` satisfy `TensorSup ι s (B * (tax r s * A))`, with `tax r s = 4r/(r-s)²`. -/
lemma BodySup.jet (a : BodySup ι r A X) (hs : 0<s) (m : s<r) (k : ‖ι‖ ≤ B) :
    TensorSup ι s (B*(tax r s*A)) (jetD ι X) :=
  ⟨a.a.der hs m k,a.b.der hs m k,a.c.der hs m k⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {d n : ℕ}

/-- The constant `sharp r M d = M * taxMax r * coarse r d = (1024 M/r) * coarse r d` (`J_d` in
the companion): the factor, up to `stride d ^ n`, between an energy bound at `radius r n` and
the uniform bound on one plane derivative at `radius r (n+1)` when `‖ι‖ ≤ M`
(`BodyEnergy.dense_jet`). It is linear in `M`. -/
def sharp (r M : ℝ) (d : ℕ) := M*taxMax r*coarse r d
/-- The constant of one Newton step (`𝒞` in the companion, with base radius `r`):
`rateCost r K M d` is the sum of `zCost K * (1 + coarse r d + sharp r M d)` and
`8 * sharp r M d * wCost K + 4 * sharp r M d * zCost K ^ 2`. The first group bounds the
energy, uniform and derivative norms of the correction, the second the new defects (`Gain.dense`,
`Errors.dense`). -/
def rateCost (r K M : ℝ) (d : ℕ) :=
  zCost K+coarse r d*zCost K+sharp r M d*zCost K+
  (8*sharp r M d*wCost K+4*sharp r M d*zCost K^2)

/-- For `r > 0` and `M ≥ 0` the constant `sharp r M d` is nonnegative. -/
lemma sharp_nn (hr : 0<r) (k : 0≤M) (d : ℕ) : 0 ≤ sharp r M d := by
  have := coarse_pos hr d
  have := taxMax_pos hr
  unfold sharp
  positivity

/-- From energy bounds to uniform bounds on one plane derivative, with a loss of radius. If
`BodyEnergy ι (radius r n) A X`, `Mesh ι Γ d`, `X` is `Γ`-periodic, `0 < r ≤ 1` and `‖ι‖ ≤ M`,
then `TensorSup ι (radius r (n+1)) (sharp r M d * stride d ^ n * A) (jetD ι X)`. The uniform
bound is taken at the midpoint radius (`BodyEnergy.dense`) and differentiated down to
`radius r (n+1)` (`BodySup.jet`). -/
lemma BodyEnergy.dense_jet (h : BodyEnergy ι (radius r n) A X) (D : Mesh ι Γ d)
    (a : Cyclic Γ X) (hr : 0<r) (l : r≤1) (k : ‖ι‖ ≤ M) :
    TensorSup ι (radius r (n+1)) (sharp r M d * stride d^n * A) (jetD ι X) := by
  have p := (norm_nonneg _).trans k
  have q := h.nn
  have w := coarse_pos hr d
  apply ((h.dense D a hr l).jet (radius_pos hr _) (midpoint_gap hr n).1 k).mono
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (midpoint_tax hr n)
    (by positivity : 0 ≤ coarse r d * ((4:ℝ)^(d+1))^n * A)) p).trans
  rw [sharp,stride,pow_succ (4:ℝ) (d+1),mul_pow]
  exact le_of_eq (by ring)

/-- For `K ≥ 1`, `r > 0` and `M ≥ 0`, each of the four groups of terms of `rateCost r K M d`,
namely `zCost K`, `coarse r d * zCost K`, `sharp r M d * zCost K` and
`8 * sharp r M d * wCost K + 4 * sharp r M d * zCost K ^ 2`, is at most `rateCost r K M d`. -/
lemma rate_bounds (o : 1≤K) (hr : 0<r) (k : 0≤M) (d : ℕ) :
    zCost K ≤ rateCost r K M d ∧
    coarse r d*zCost K ≤ rateCost r K M d ∧
    sharp r M d*zCost K ≤ rateCost r K M d ∧
    8*sharp r M d*wCost K + 4*sharp r M d*zCost K^2 ≤ rateCost r K M d := by
  have y := sharp_nn hr k d
  have v := wCost_nn K
  have u := zero_le_one.trans (zCost_one o)
  have p := coarse_pos hr d
  have a : 0≤coarse r d*zCost K := by positivity
  have b : 0 ≤ sharp r M d*zCost K := by positivity
  have c : 0≤8*sharp r M d*wCost K + 4*sharp r M d*zCost K^2 := by positivity
  unfold rateCost
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- For `K ≥ 1`, `r > 0` and `M ≥ 0`, `1 ≤ rateCost r K M d`. -/
lemma rate_one (o : 1≤K) (hr : 0<r) (k : 0≤M) (d : ℕ) :
    1 ≤ rateCost r K M d := (zCost_one o).trans (rate_bounds o hr k d).1

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {d n : ℕ}

/-- All norms of a correction after one loss of radius. Assume `K ≥ 1`, `0 < r ≤ 1`, `‖ι‖ ≤ M`,
`Mesh ι Γ d`, `Z` is `Γ`-periodic, `e ≥ 0` and `BodyEnergy ι (radius r n) (zCost K * e) Z`. Then
`Gain ι (radius r (n+1)) (rateCost r K M d * stride d ^ n * e) Z`: the energy bound, the uniform
bound and the uniform bound on the plane derivatives of `Z` all hold at `radius r (n+1)` with
this size. -/
lemma Gain.dense (o : 1≤K) (hr : 0<r) (l : r≤1) (k : ‖ι‖ ≤ M)
    (D : Mesh ι Γ d) (a : Cyclic Γ Z)
    (b : BodyEnergy ι (radius r n) (zCost K*e) Z) (he : 0≤e) :
    Gain ι (radius r (n+1)) (rateCost r K M d * stride d^n * e) Z := by
  obtain ⟨v,g,m,_⟩ := rate_bounds o hr ((norm_nonneg _).trans k) d
  have s := radius_pos hr (n+1)
  have h := (radius_decreases hr n).le
  have t := zero_le_one.trans (stride_one d)
  have q := v.trans (le_mul_of_one_le_right ((zero_le_one.trans (zCost_one o)).trans v)
    (one_le_pow₀ (stride_one d) (n:=n)))
  refine ⟨(b.shrink s h).mono (mul_le_mul_of_nonneg_right q he),?_,?_⟩
  · apply ((b.dense D a hr l).shrink s (midpoint_gap hr n).1.le).mono
    rw [show ∀ z : ℝ, coarse r d*z*(zCost K*e)=coarse r d*zCost K*z*e from
      fun z => by ring]
    have x : (4:ℝ)^(d+1) ≤ stride d := pow_le_pow_right₀ (by norm_num) (by omega)
    have y := zero_le_one.trans (zCost_one o)
    have z := coarse_pos hr d
    exact mul_le_mul_of_nonneg_right (mul_le_mul g (pow_le_pow_left₀ (by positivity) x n)
      (by positivity) (by exact (by positivity : 0 ≤ coarse r d*zCost K).trans g)) he
  apply (b.dense_jet D a hr l k).mono
  rw [show sharp r M d*stride d^n*(zCost K*e) =
    sharp r M d*zCost K*stride d^n*e by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m (by positivity)) he

/-- The defects after one Newton step are quadratic. Assume `K ≥ 1`, `0 < r ≤ 1`, `‖ι‖ ≤ M`,
`Mesh ι Γ d`, `U` and `Z` are `Γ`-periodic, the old defects satisfy
`Errors ι (radius r n) e U E`, and `W`, `Z` have energy bounds of sizes `wCost K * e` and
`zCost K * e` at `radius r n`. Then the new defects `newFlux ι U W Z` and `newError ι Z` satisfy
`Errors ι (radius r (n+1))` with size `rateCost r K M d * stride d ^ n * e²`. -/
lemma Errors.dense (o : 1≤K) (hr : 0<r) (l : r≤1) (k : ‖ι‖ ≤ M)
    (D : Mesh ι Γ d) (u : Cyclic Γ U) (z : Cyclic Γ Z)
    (i : Errors ι (radius r n) e U E)
    (a : BodyEnergy ι (radius r n) (wCost K*e) W)
    (b : BodyEnergy ι (radius r n) (zCost K*e) Z) :
    Errors ι (radius r (n+1)) (rateCost r K M d * stride d^n * e^2)
      (newFlux ι U W Z) (newError ι Z) := by
  have q := (norm_nonneg _).trans k
  have c := (rate_bounds o hr q d).2.2.2
  have t := zero_le_one.trans (stride_one d)
  have h := radius_pos hr (n+1)
  have j := (radius_decreases hr n).le
  have m := i.flux.dense_jet D u hr l k
  have v := b.dense_jet D z hr l k
  have g := b.shrink h j
  have y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c
    (by positivity : 0≤ stride d^n)) (sq_nonneg e)
  constructor
  · exact (((a.shrink h j).byJet m.div).sub (g.flux v)).mono
      ((le_of_eq (by ring)).trans y)
  · apply (g.c.times v.a.turn).mono
    apply le_trans _ y
    have s := sharp_nn hr q d
    have w := wCost_nn K
    linarith only [show 0 ≤ sharp r M d*stride d^n*zCost K^2*e^2 by positivity,
      show 0 ≤ sharp r M d*stride d^n*wCost K*e^2 by positivity]

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {d n : ℕ}

/-- `Resolves ι ht J C E V` is the projected Jacobi problem `Jacobi` with the coefficients
`J = (F, G, L)` and the unknown `V = (x, y, z)` grouped as triples: `y` and `z` are the first and
second time derivatives of `x`, `x` vanishes at the times `0` and `T`, the three components
restrict to elements of `free` on every plane `p + ι ℝ²`, and `linear J C V - E` restricts to an
element of `freeᗮ` on every such plane. -/
abbrev Resolves (ι : Hom Plane P) (ht : 0<T) (J : Tensor P T) (C : Mat P T)
    (E : Vec P T) (V : Body P T) :=
  Jacobi ι ht J.1 J.2.1 J.2.2 C E V.1 V.2.1 V.2.2

/-- `FiniteBody ι X` says that `X` has an energy bound `BodyEnergy ι r A X` for some radius `r`
and some size `A`. -/
def FiniteBody (ι : Hom Plane P) (X : Body P T) := ∃ r A, BodyEnergy ι r A X

/-- The linear solve of one Newton step for the trial `X` with flux `U` and momentum error
`E`: `W = U + V`, where `V` solves the projected Jacobi problem (`Resolves`) with coefficients
`frames ι X` and `D ι (net θ X)` and right side `rhs ι θ X U E`, and `V` has some finite energy
bound. -/
def TraceStep (ι : Hom Plane P) (ht : 0<T) (θ : Field P T) (X U : Body P T)
    (E : Vec P T) (W : Body P T) :=
  ∃ V, W=U+V ∧
    Resolves ι ht (frames ι X) (D ι (net θ X)) (rhs ι θ X U E) V ∧ FiniteBody ι V

/-- One Newton step in terms of the data alone: there is `W` with `TraceStep ι ht θ X U E W`
such that the correction is `Z = actOn (frames ι X) W` and the new defects are
`U' = newFlux ι U W Z` and `E' = newError ι Z`. -/
def Hop (ι : Hom Plane P) (ht : 0<T) (θ : Field P T) (X U : Body P T)
    (E : Vec P T) (Z U' : Body P T) (E' : Vec P T) :=
  ∃ W, TraceStep ι ht θ X U E W ∧ Z=actOn (frames ι X) W ∧
    U' = newFlux ι U W Z ∧ E' = newError ι Z

/-- The linear solve of the Newton step with its bounds. If `Trial ι Γ ht θ X U E`, the
coefficients are prepared at radius `r` with constant `K` (`Prepared ι r K B θ X`) and
`Errors ι r e U E`, then there are `W` and `Z` forming a `Correction` of the trial with
`BodyEnergy ι r (wCost K * e) W`, `BodyEnergy ι r (zCost K * e) Z` and
`TraceStep ι ht θ X U E W`. There is no loss of radius in this step. -/
theorem Trial.resolve (h : Trial ι Γ ht θ X U E) (d : Prepared ι r K B θ X)
    (k : Errors ι r e U E) :
    ∃ W Z, Correction ι Γ ht θ X U E W Z ∧
      BodyEnergy ι r (wCost K*e) W ∧ BodyEnergy ι r (zCost K*e) Z ∧
      TraceStep ι ht θ X U E W := by
  have b := k.rhs d
  obtain ⟨v,w,a,j,l,m,n⟩ := d.inverse b
  obtain ⟨pv,pw,pa⟩ := d.periods (h.repeatX.a.frame ι) (h.repeatX.b.D ι) (h.repeatX.c.D ι)
    ((h.repeatX.net h.repeatT).D ι) h.rhs b j l m n
  let V : Body P T := (v,w,a)
  let W := U+V
  let Z := actOn (frames ι X) W
  have mv : Motion ht V := ⟨j.first,j.second⟩
  have mw : Motion ht W := h.fluxPath.add mv
  have pw' : Cyclic Γ W := h.repeatU.add ⟨pv,pw,pa⟩
  have bv : BodyEnergy ι r (factor K*((1+20*(K/4)^2)*e)) V := ⟨l,m,n⟩
  have bw : BodyEnergy ι r (wCost K*e) W :=
    (k.flux.add bv).mono (le_of_eq (by unfold wCost;ring))
  have bz : BodyEnergy ι r (zCost K*e) Z :=
    (bw.act d.coeff).mono (le_of_eq (by unfold zCost;ring))
  exact ⟨W,Z,⟨⟨rfl,mw,mw.act (d.changes ht),pw',pw'.act (h.repeatX.frames ι),
    h.fluxInit.add j.initial,div_solve ι k.flux.a.good l j.one,jac_solve j.pressure⟩,
    fun e => e.add j.terminal⟩,bw,bz,V,rfl,j,r,_,bv⟩


/-- One Newton step with the derivative loss counted. Assume `Trial ι Γ ht θ X U E`, the
coefficients are prepared at `radius r n` with constant `K`, `0 < r ≤ 1`, `Mesh ι Γ d`,
`‖ι‖ ≤ M`, `X` and `θ` have energy bounds at `radius r n` (of any sizes `A`, `N`) and
`Errors ι (radius r n) e U E`. Then there are a correction `Z` and new defects `V`, `F` such
that `X + Z` is a trial with defects `V`, `F`, and with `c = rateCost r K M d * stride d ^ n`:
`Gain ι (radius r (n+1)) (c * e) Z`, `Errors ι (radius r (n+1)) (c * e²) V F`,
`BodyEnergy ι (radius r n) (zCost K * e) Z`, and `Hop ι ht θ X U E Z V F`. -/
theorem Trial.dense (h : Trial ι Γ ht θ X U E)
    (a : Prepared ι (radius r n) K B θ X) (hr : 0<r) (l : r≤1)
    (D : Mesh ι Γ d) (k : ‖ι‖ ≤ M)
    (y : BodyEnergy ι (radius r n) A X) (v : Energy ι (radius r n) N θ)
    (b : Errors ι (radius r n) e U E) :
    ∃ Z V F, Trial ι Γ ht θ (X+Z) V F ∧
      Gain ι (radius r (n+1)) (rateCost r K M d * stride d^n * e) Z ∧
      Errors ι (radius r (n+1)) (rateCost r K M d * stride d^n * e^2) V F ∧
      BodyEnergy ι (radius r n) (zCost K*e) Z ∧ Hop ι ht θ X U E Z V F := by
  obtain ⟨W,Z,c,f,g,p⟩ := h.resolve a b
  exact ⟨Z,_,_,c.update h y v b.flux.nice f.nice g,
    Gain.dense a.one hr l k D c.repeatZ g b.nn,
    Errors.dense a.one hr l k D h.repeatU c.repeatZ b f g,
    g,W,p,c.change,rfl,rfl⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {d n : ℕ}
variable {δ : ℝ}

/-- The prescribed defect bound after `n` Newton steps, `debt e δ d n = e (δ/stride d)ⁿ`
(`e_j = e (κ/D_d)^j` in the companion, with `δ = κ`). -/
def debt (e δ : ℝ) (d n : ℕ) := e*(δ/stride d)^n

/-- For `e ≥ 0` and `δ ≥ 0`, `debt e δ d n ≤ e δⁿ`. -/
lemma debt_le (he : 0 ≤ e) (u : 0 ≤ δ) (d n : ℕ) : debt e δ d n ≤ e*δ^n :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg u (stride_pos d).le)
    (div_le_self u (stride_one d)) n) he

/-- For `e ≥ 0` and `0 ≤ δ ≤ 1/2`, `debt e δ d n ≤ e (1/2)ⁿ`. -/
lemma debt_half (he : 0≤e) (u : 0≤δ) (v : δ≤1/2) (d n : ℕ) :
    debt e δ d n ≤ e*(1/2)^n :=
  (debt_le he u d n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u v n) he)

/-- For `e ≥ 0` and `0 ≤ δ ≤ 1/2`, `debt e δ d n → 0` as `n → ∞`. -/
lemma debt_zero (he : 0≤e) (u : 0≤δ) (v : δ≤1/2) (d : ℕ) :
    Tendsto (debt e δ d) atTop (𝓝 0) :=
  squeeze_zero (fun _ => mul_nonneg he (pow_nonneg (div_nonneg u (stride_pos d).le) _))
    (debt_half he u v d) (half_zero e)

/-- For `A ≥ 0`, `e ≥ 0` and `0 ≤ δ ≤ 1/2`, `A * stride d ^ n * debt e δ d n ≤ A e (1/2)ⁿ`:
the growth `stride d ^ n` of the step constant is cancelled by the decay of the defect. -/
lemma debt_pay (c : 0≤A) (he : 0≤e) (u : 0≤δ) (v : δ≤1/2) (d n : ℕ) :
    A * stride d^n * debt e δ d n ≤ A*e*(1/2)^n := by
  unfold debt
  rw [div_pow]
  have p := stride_pos d
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u v n)
    (mul_nonneg c he))
  exact le_of_eq (by field_simp)

/-- The induction step for the defects: for `A ≥ 0`, `e ≥ 0`, `0 ≤ δ ≤ 1/2` and
`stride d * A * e ≤ δ`, `A * stride d ^ n * (debt e δ d n)² ≤ debt e δ d (n+1)`. -/
lemma debt_next (c : 0≤A) (he : 0≤e) (u : 0≤δ) (v : δ≤1/2)
    (h : stride d * A * e ≤ δ) (n : ℕ) :
    A * stride d^n * debt e δ d n ^ 2 ≤ debt e δ d (n+1) := by
  have p := stride_pos d
  have q := (debt_pay c he u v d n).trans
    (mul_le_of_le_one_right (mul_nonneg c he) (pow_le_one₀ (by norm_num) (by norm_num)))
  have m : A*e ≤ δ/stride d := by rw [le_div_iff₀ p];linarith only [h]
  rw [pow_two,← mul_assoc]
  have j : 0 ≤ debt e δ d n := by unfold debt;positivity
  apply (mul_le_mul_of_nonneg_right (q.trans m) j).trans
  rw [debt,debt,pow_succ]
  exact le_of_eq (by ring)

/-- The Newton step constant at the entry radius:
`outlay r K M d = rateCost (entryRadius r K) K M d`, where `entryRadius r K = r * margin K / K`
is the radius at which the iteration starts. -/
def outlay (r K M : ℝ) (d : ℕ) := rateCost (entryRadius r K) K M d

/-- The hypotheses of the Newton iteration with prescribed rate `δ`: a trial solution `X` with
defects `U`, `E` of size `e` at radius `r ≤ 1`, in a parameter space with `Mesh ι Γ d` and
`‖ι‖ ≤ M`, whose coefficients satisfy the base bounds `Base` with constant `K`, such that `X` and
`θ` have energy bounds of some sizes at radius `r`, and such that `0 < δ ≤ 1/2`,
`stride d * outlay r K M d * e ≤ δ` and `2 * outlay r K M d * e ≤ margin K`. -/
structure Dense (ι : Hom Plane P) (Γ : Set P) (ht : 0<T) (r K M e δ : ℝ)
    (d : ℕ) (θ : Field P T) (X U : Body P T) (E : Vec P T) : Prop where
  /-- The base hypotheses `Base` at radius `r` with constant `K`: `K ≥ 1`, `0 < T ≤ K`,
  `1 ≤ K T`, multiplier bounds `K/8` on the coefficients `frames ι X` and `D ι (net θ X)`, the
  pointwise lower bound `lowerAt (K/2)` on the frame `F = 1 + D X` and the pointwise pressure
  condition `cushion T` for `F` and `D ι (net θ X)`. -/
  base : Base ι r K θ X
  /-- `X` is a trial solution with area-defect flux `U` and momentum error `E`, all
  `Γ`-periodic. -/
  trial : Trial ι Γ ht θ X U E
  /-- The plane `ι ℝ²` is covered modulo the periods `Γ` at polynomial cost of exponent
  `d`. -/
  mesh : Mesh ι Γ d
  /-- The defects `U` and `E` have energy bounds of size `e` at radius `r`. -/
  errors : Errors ι r e U E
  /-- `X` has an energy bound at radius `r`, of some size. -/
  energy : ∃ A, BodyEnergy ι r A X
  /-- The temperature field `θ` has an energy bound at radius `r`, of some size. -/
  heat : ∃ N, Energy ι r N θ
  /-- The embedding of the physical plane has norm at most `M`. -/
  size : ‖ι‖ ≤ M
  /-- The radius is at most `1`. -/
  rad : r ≤ 1
  /-- The rate `δ` is positive. -/
  speed : 0<δ
  /-- The rate `δ` is at most `1/2`. -/
  fast : δ ≤ 1/2
  /-- Smallness of the initial defect relative to the rate:
  `stride d * outlay r K M d * e ≤ δ`. -/
  small : stride d * outlay r K M d * e ≤ δ
  /-- `2 * (outlay r K M d * e) ≤ margin K`. The left side bounds the `Gain` size of every
  cumulative correction, so that the coefficients stay prepared for the linear inverse at every
  step (`Dense.prepared`). -/
  limit : 2*(outlay r K M d*e) ≤ margin K

/-- The state of the iteration after `n` Newton steps from `X`: the cumulative correction `z`
and the current defects `u`, `err`, such that `X + z` is a trial solution with these defects,
`z` satisfies `Gain` at the radius `sliceR r K n = radius (entryRadius r K) n` with size
`spent (outlay r K M d * e) n = 2 * outlay r K M d * e * (1 - 2⁻ⁿ)`, and the defects satisfy
`Errors` at that radius with size `debt e δ d n`. -/
structure FrameStep (ι : Hom Plane P) (Γ : Set P) (ht : 0<T) (r K M e δ : ℝ)
    (d : ℕ) (θ : Field P T) (X : Body P T) (n : ℕ) where
  /-- The cumulative correction after `n` steps. -/
  z : Body P T
  /-- The area-defect flux of `X + z`. -/
  u : Body P T
  /-- The momentum error of `X + z`. -/
  err : Vec P T
  /-- `X + z` is a trial solution with defects `u` and `err`. -/
  trial : Trial ι Γ ht θ (X+z) u err
  /-- Energy, uniform and derivative bounds on `z` at radius `sliceR r K n`, of size
  `spent (outlay r K M d * e) n`. -/
  gain : Gain ι (sliceR r K n) (spent (outlay r K M d*e) n) z
  /-- The defects have energy bounds of size `debt e δ d n` at radius `sliceR r K n`. -/
  errors : Errors ι (sliceR r K n) (debt e δ d n) u err

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {d n : ℕ}
variable {δ : ℝ}

namespace Dense
variable (a : Dense ι Γ ht r K M e δ d θ X U E)
include a

/-- Under `Dense`, the constant `outlay r K M d` is nonnegative (in fact at least `1`). -/
lemma nn : 0 ≤ outlay r K M d := zero_le_one.trans
  (rate_one a.base.one (entryRadius_pos a.base.rad a.base.one) ((norm_nonneg _).trans a.size) d)

/-- Under `Dense`, `0 ≤ outlay r K M d * e`. -/
lemma charge_nn : 0 ≤ outlay r K M d*e := mul_nonneg a.nn a.errors.nn

/-- The initial state of the iteration: no correction, `z = 0`, with the given defects `U`,
`E`, restricted to the radius `sliceR r K 0 = entryRadius r K ≤ r`. -/
def first : FrameStep ι Γ ht r K M e δ d θ X 0 where
  z := 0
  u := U
  err := E
  trial := by rw [add_zero]; exact a.trial
  gain := by
    rw [show spent (outlay r K M d*e) 0 = 0 by simp [spent]]
    exact Gain.zero (sliceR_pos a.base.rad a.base.one _)
  errors := by
    rw [show debt e δ d 0 = e by simp [debt]]
    exact a.errors.shrink (sliceR_pos a.base.rad a.base.one _)
      (sliceR_le a.base.rad a.base.one _)

/-- Under `Dense`, at every state `b` of the iteration after `n` steps the coefficients of
`X + b.z` are prepared for the linear inverse at radius `sliceR r K n`, with constant `K` and
smallness parameter `margin K + margin K`. -/
lemma prepared (b : FrameStep ι Γ ht r K M e δ d θ X n) :
    Prepared ι (sliceR r K n) K (margin K+margin K) θ (X+b.z) :=
  a.base.prepare (radius_le (entryRadius_pos a.base.rad a.base.one) n)
    a.energy.choose_spec.nice a.heat.choose_spec.smooth
    (b.gain.mono ((spent_le a.charge_nn n).trans a.limit)) b.trial.path

/-- The induction step of the iteration. Under `Dense`, every state `b` after `n` steps
extends to a state `b'` after `n+1` steps such that the increment `b'.z - b.z` has
`BodyEnergy` of size `zCost K * debt e δ d n` at radius `sliceR r K n` and is obtained from
`X + b.z` and the defects of `b` by one Newton step (`Hop`), with the defects of `b'` as the new
defects. -/
theorem step (n : ℕ) (b : FrameStep ι Γ ht r K M e δ d θ X n) :
    ∃ b' : FrameStep ι Γ ht r K M e δ d θ X (n+1),
      BodyEnergy ι (sliceR r K n) (zCost K*debt e δ d n) (b'.z-b.z) ∧
      Hop ι ht θ (X+b.z) b.u b.err (b'.z-b.z) b'.u b'.err := by
  have o := a.base.one
  have hr := a.base.rad
  have k := entryRadius_pos hr o
  have s := sliceR_pos hr o (n+1)
  have i := sliceR_pos hr o n
  have v : sliceR r K (n+1) < sliceR r K n := radius_decreases k n
  have q := sliceR_le hr o n
  obtain ⟨A,u⟩ := a.energy
  obtain ⟨N,f⟩ := a.heat
  have l := (u.shrink i q).add b.gain.energy
  obtain ⟨Z,V,F,j,g,t,y,z⟩ := b.trial.dense (a.prepared b) k
    ((entryRadius_le hr o).trans a.rad) a.mesh a.size l (f.shrink i q) b.errors
  have m := g.mono (debt_pay a.nn a.errors.nn a.speed.le a.fast d n)
  have w := (b.gain.shrink s v.le).add m
  rw [spent_next] at w
  refine ⟨⟨b.z+Z,V,F,?_,w,t.mono (debt_next a.nn a.errors.nn a.speed.le a.fast a.small n)⟩,?_⟩
  · rw [← add_assoc];exact j
  · change BodyEnergy ι _ _ (b.z+Z-b.z) ∧ Hop ι ht θ (X+b.z) b.u b.err (b.z+Z-b.z) V F
    rw [add_sub_cancel_left]
    exact ⟨y,z⟩

/-- The sequence of states of the Newton iteration under `Dense`: `rounds 0 = first` and
`rounds (n+1)` is a state chosen by `Dense.step` from `rounds n`. -/
def rounds : ∀ n, FrameStep ι Γ ht r K M e δ d θ X n :=
  Nat.rec a.first (fun n b => (a.step n b).choose)

/-- The iteration starts with zero correction: `(a.rounds 0).z = 0`. -/
lemma rounds_zero : (a.rounds 0).z = 0 := rfl
/-- The iteration starts with the given flux: `(a.rounds 0).u = U`. -/
lemma rounds_flux : (a.rounds 0).u = U := rfl
/-- The iteration starts with the given momentum error: `(a.rounds 0).err = E`. -/
lemma rounds_error : (a.rounds 0).err = E := rfl

/-- Under `Dense`, the `n`-th increment `(a.rounds (n+1)).z - (a.rounds n).z` has `BodyEnergy`
of size `zCost K * debt e δ d n` at radius `sliceR r K n`. -/
lemma rounds_step (n : ℕ) : BodyEnergy ι (sliceR r K n) (zCost K*debt e δ d n)
    ((a.rounds (n+1)).z - (a.rounds n).z) := (a.step n (a.rounds n)).choose_spec.1

/-- Under `Dense`, consecutive states are related by one Newton step: `Hop` holds from the
trial `X + (a.rounds n).z` with the defects of `a.rounds n` to the increment of `z` and the
defects of `a.rounds (n+1)`. -/
lemma rounds_hop (n : ℕ) :
    Hop ι ht θ (X+(a.rounds n).z) (a.rounds n).u (a.rounds n).err
      ((a.rounds (n+1)).z-(a.rounds n).z) (a.rounds (n+1)).u (a.rounds (n+1)).err :=
  (a.step n (a.rounds n)).choose_spec.2

end Dense

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {δ : ℝ}
variable {a : ℕ → ℝ} {u : ℕ → P → Path T H} {f g : ℕ → Field P T} {x y : Field P T}

/-- Summation of geometrically small increments in the energy class. Let `A ≥ 0`,
`0 ≤ δ ≤ 1/2` and let `f n` be scalar fields with `Energy ι r (A δⁿ) (f (n+1) - f n)` for all
`n`. Then there is a field `x` with `Energy ι r (2 A δⁿ) (x - f n)` for all `n`. -/
lemma Energy.rapid (a : 0≤A) (b₀ : 0≤δ) (b₁ : δ≤1/2) (h : ∀ n, Energy ι r (A*δ^n) (f (n+1)-f n)) :
    ∃ x, ∀ n : ℕ, Energy ι r (2*A*δ^n) (x-f n) := by
  let g := fun n => f (n+1)-f n
  let x := fun p => ∑' n, g n p
  refine ⟨x+f 0,fun n => ?_⟩
  have e : x + f 0 - f n = fun p => ∑' i, g (i+n) p := by
    funext p
    have k : Summable (fun n => g n p) := Energy.summable (half_sum A).summable
      (fun i => (h i).mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b₀ b₁ i) a)) p
    have w := ((hasSum_nat_add_iff' n).mpr k.hasSum).tsum_eq
    have v : ∑ i ∈ Finset.range n, g i p = f n p - f 0 p :=
      Finset.sum_range_sub (fun i => f i p) n
    rw [w,v]
    change x p + f 0 p - f n p = x p - (f n p-f 0 p)
    abel
  rw [e]
  rw [mul_assoc 2]
  apply Energy.sum (half_sum (A*δ^n))
  intro i
  apply (h (i+n)).mono
  rw [add_comm i n,pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b₀ b₁ i) (by positivity)

variable {X : ℕ → Vec P T} {Y : ℕ → Body P T}

/-- `Energy.rapid` for vector fields: if `A ≥ 0`, `0 ≤ δ ≤ 1/2` and
`VectorBound ι r (A δⁿ) (X (n+1) - X n)` for all `n`, then there is `x` with
`VectorBound ι r (2 A δⁿ) (x - X n)` for all `n`. -/
lemma VectorBound.rapid (a : 0≤A) (b₀ : 0≤δ) (b₁ : δ≤1/2)
    (h : ∀ n, VectorBound ι r (A*δ^n) (X (n+1)-X n)) :
    ∃ x, ∀ n : ℕ, VectorBound ι r (2*A*δ^n) (x-X n) := by
  obtain ⟨x,b⟩ := Energy.rapid (f:=fun n => (X n).1) a b₀ b₁ (fun n => (h n).x)
  obtain ⟨y,c⟩ := Energy.rapid (f:=fun n => (X n).2) a b₀ b₁ (fun n => (h n).y)
  exact ⟨(x,y),fun n => ⟨b n,c n⟩⟩

/-- `Energy.rapid` for bodies: if `A ≥ 0`, `0 ≤ δ ≤ 1/2` and
`BodyEnergy ι r (A δⁿ) (Y (n+1) - Y n)` for all `n`, then there is `y` with
`BodyEnergy ι r (2 A δⁿ) (y - Y n)` for all `n`. -/
lemma BodyEnergy.rapid (a : 0≤A) (b₀ : 0≤δ) (b₁ : δ≤1/2)
    (h : ∀ n, BodyEnergy ι r (A*δ^n) (Y (n+1)-Y n)) :
    ∃ y, ∀ n : ℕ, BodyEnergy ι r (2*A*δ^n) (y-Y n) := by
  obtain ⟨x,b⟩ := VectorBound.rapid (X:=fun n => (Y n).1) a b₀ b₁ (fun n => (h n).a)
  obtain ⟨y,c⟩ := VectorBound.rapid (X:=fun n => (Y n).2.1) a b₀ b₁ (fun n => (h n).b)
  obtain ⟨z,d⟩ := VectorBound.rapid (X:=fun n => (Y n).2.2) a b₀ b₁ (fun n => (h n).c)
  exact ⟨(x,y,z),fun n => ⟨b n,c n,d n⟩⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {d n : ℕ}
variable {δ : ℝ}

namespace Dense
variable (a : Dense ι Γ ht r K M e δ d θ X U E)
include a

/-- Under `Dense` (so that `0 < δ ≤ 1/2`), `A δⁿ → 0` as `n → ∞` for every real `A`. -/
lemma speed_zero (A : ℝ) : Tendsto (fun n : ℕ => A*δ^n) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one a.speed.le (by linarith [a.fast])).const_mul A

/-- Under `Dense`, all radii of the iteration stay above the limit radius:
`limitRadius r K = entryRadius r K / 2 ≤ sliceR r K n`. -/
lemma at_limit (n : ℕ) : limitRadius r K ≤ sliceR r K n :=
  radius_half (entryRadius_pos a.base.rad a.base.one) n

/-- `a.Limit R Z` says that `Z` is a limit of the sequence `R` of Newton states over the data `a`:
`X + Z` is an exact Lagrangian solution, and `Z` and its distance to the partial corrections
`(R n).z` are controlled in energy at radius `limitRadius r K`. The definition does not refer to the
linear solve that produced the states. -/
structure Limit (a : Dense ι Γ ht r K M e δ d θ X U E)
    (R : ∀ n, FrameStep ι Γ ht r K M e δ d θ X n) (Z : Body P T) : Prop where
  /-- `X + Z` is an exact solution (`Exact`): a `Γ`-periodic motion whose first component
  vanishes at time `0`, with `area ι (X + Z).1 = 1` and with pulled-back momentum residual in
  `freeᗮ` on every plane. -/
  exactPath : Exact ι Γ ht θ (X+Z)
  /-- `Z` has `BodyEnergy` of size `2 (zCost K * e)` at radius `limitRadius r K`. -/
  energy : BodyEnergy ι (limitRadius r K) (2*(zCost K*e)) Z
  /-- Tail bound: `Z - (R n).z` has `BodyEnergy` of size `2 (zCost K * e) δⁿ` at radius
  `limitRadius r K`, for every `n`. -/
  tail : ∀ n : ℕ, BodyEnergy ι (limitRadius r K) (2*(zCost K*e)*δ^n) (Z-(R n).z)

omit a in
/-- The infinite correction for any sequence of Newton states. Let `R n` be states over the data
`Dense` such that the cumulative correction `(R 0).z` is zero and the `n`-th increment
`(R (n+1)).z - (R n).z` has `BodyEnergy` of size `zCost K * debt e δ d n` at radius `sliceR r K n`.
Then there is a body `Z` with `a.Limit R Z`. The increments have size `zCost K * e * δⁿ` at the
common radius `limitRadius r K`, so the corrections converge, and the exact equations follow from
`Trial.limit`, the defects `debt e δ d n` tending to zero. -/
theorem converge (a : Dense ι Γ ht r K M e δ d θ X U E)
    (R : ∀ n, FrameStep ι Γ ht r K M e δ d θ X n) (zero : (R 0).z = 0)
    (inc : ∀ n, BodyEnergy ι (sliceR r K n) (zCost K*debt e δ d n) ((R (n+1)).z-(R n).z)) :
    ∃ Z, a.Limit R Z := by
  have s := limitRadius_pos a.base.rad a.base.one
  have i := limitRadius_le a.base.rad a.base.one
  have c := zero_le_one.trans (zCost_one a.base.one)
  have close (n : ℕ) : BodyEnergy ι (limitRadius r K) (zCost K*e*δ^n) ((R (n+1)).z-(R n).z) := by
    apply ((inc n).shrink s (a.at_limit n)).mono
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (debt_le a.errors.nn a.speed.le d n) c
  obtain ⟨Z,t⟩ := BodyEnergy.rapid (Y:=fun n => (R n).z) (mul_nonneg c a.errors.nn) a.speed.le
    a.fast close
  have h := t 0
  rw [zero,sub_zero,pow_zero,mul_one] at h
  obtain ⟨A,u⟩ := a.energy
  obtain ⟨B,v⟩ := a.heat
  have q : Near ι (limitRadius r K) (fun n : ℕ => 2*(zCost K*e)*δ^n)
      (fun n => X+(R n).z) (X+Z) := by
    refine ⟨a.speed_zero _,?_,_,(u.shrink s i).add h⟩
    intro n
    rw [add_sub_add_left_eq_sub]
    exact t n
  exact ⟨Z,Trial.limit (fun n => (R n).trial) q (v.shrink s i)
    (debt_zero a.errors.nn a.speed.le a.fast d)
    (fun n => (R n).errors.shrink s (a.at_limit n)),h,t⟩

/-- `a.Output Z` says that `Z` is a limit, in the sense of `Dense.Limit`, of the Newton iteration
`a.rounds`. -/
abbrev Output (a : Dense ι Γ ht r K M e δ d θ X U E) (Z : Body P T) : Prop := a.Limit a.rounds Z

/-- The infinite correction. Under the hypotheses `Dense` there is a body `Z` with
`a.Output Z`: `X + Z` is an exact Lagrangian solution, `Z` has `BodyEnergy` at most
`2 (zCost K * e)` at radius `limitRadius r K`, and `Z` differs from the correction after `n`
Newton steps by at most `2 (zCost K * e) δⁿ` in the same norm. This is `Dense.converge` for the
states `a.rounds`. -/
theorem endpoint : ∃ Z, a.Output Z :=
  a.converge a.rounds a.rounds_zero a.rounds_step


end Dense

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {d n : ℕ}
variable {δ : ℝ}

/-- The constant `cover r K d = 3 * price (exitRadius r K) (d+1) * (2 * zCost K)`, with
`exitRadius r K = limitRadius r K / 2`: the uniform bound of `Dense.Limit.sup` per unit of the
initial defect `e`. -/
def cover (r K : ℝ) (d : ℕ) := 3*price (exitRadius r K) (d+1) * (2*zCost K)
/-- The constant `stretch r K M d = M * (tax ρ (ρ/2) * cover r K d)` with `ρ = exitRadius r K`:
the uniform bound of `Dense.Limit.der` on the plane derivatives per unit of the initial defect
`e`. It is linear in `M`. -/
def stretch (r K M : ℝ) (d : ℕ) :=
  M * (tax (exitRadius r K) (exitRadius r K/2) * cover r K d)

namespace Dense.Limit
variable {a : Dense ι Γ ht r K M e δ d θ X U E}
  {R : ∀ n, FrameStep ι Γ ht r K M e δ d θ X n} (b : a.Limit R Z)
include b

/-- The limiting correction `Z` of a `Dense.Limit` is `Γ`-periodic. -/
lemma cyclic : Cyclic Γ Z := by
  simpa only [add_sub_cancel_left] using b.exactPath.repeatX.sub a.trial.repeatX

/-- Uniform bound on the limiting correction: if `a.Limit R Z` then
`BodySup ι (exitRadius r K) (cover r K d * e) Z`. -/
lemma sup : BodySup ι (exitRadius r K) (cover r K d * e) Z := by
  have p := exitRadius_pos a.base.rad a.base.one
  have i := (exitRadius_le a.base.rad a.base.one).trans a.rad
  have l : 2*exitRadius r K ≤ limitRadius r K := by unfold exitRadius;linarith
  exact (b.energy.mesh a.mesh b.cyclic p i l).mono (le_of_eq (by unfold cover;ring))

/-- Uniform bound on the plane derivatives of the limiting correction: if `a.Limit R Z` then
`TensorSup ι (exitRadius r K / 2) (stretch r K M d * e) (jetD ι Z)`. -/
lemma der : TensorSup ι (exitRadius r K/2) (stretch r K M d * e) (jetD ι Z) := by
  have p := exitRadius_pos a.base.rad a.base.one
  exact (b.sup.jet (half_pos p) (half_lt_self p) a.size).mono
    (le_of_eq (by unfold stretch;ring))

/-- Uniform tail bound: if `a.Limit R Z` then for every `n`,
`BodySup ι (exitRadius r K) (cover r K d * e * δⁿ) (Z - (R n).z)`. -/
lemma tail_sup (n : ℕ) :
    BodySup ι (exitRadius r K) (cover r K d * e * δ^n) (Z-(R n).z) := by
  have p := exitRadius_pos a.base.rad a.base.one
  have i := (exitRadius_le a.base.rad a.base.one).trans a.rad
  have l : 2*exitRadius r K ≤ limitRadius r K := by unfold exitRadius;linarith
  have c := b.exactPath.repeatX.sub (R n).trial.repeatX
  rw [add_sub_add_left_eq_sub] at c
  exact ((b.tail n).mesh a.mesh c p i l).mono (le_of_eq (by unfold cover;ring))

/-- Uniform tail bound for the plane derivatives: if `a.Limit R Z` then for every `n`, the
tensor `jetD ι (Z - (R n).z)` satisfies
`TensorSup ι (exitRadius r K / 2) (stretch r K M d * e * δⁿ)`. -/
lemma tail_der (n : ℕ) :
    TensorSup ι (exitRadius r K/2) (stretch r K M d * e * δ^n) (jetD ι (Z-(R n).z)) := by
  have p := exitRadius_pos a.base.rad a.base.one
  exact ((b.tail_sup n).jet (half_pos p) (half_lt_self p) a.size).mono
    (le_of_eq (by unfold stretch;ring))

end Dense.Limit

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {d n : ℕ}

/-- `Stable ι r K B J C` is the hypothesis `Ready` of the projected Jacobi inverse
(`Ready.inverse`) for the coefficient tensor `J = (F, G, L)` and the matrix `C`, at Gevrey
radius `r`, with constant `K` and smallness parameter `B`. -/
abbrev Stable (ι : Hom Plane P) (r K B : ℝ) (J : Tensor P T) (C : Mat P T) :=
  Ready ι r K B J.1 J.2.1 J.2.2 C

/-- The radius in `Allows` may be decreased: `Allows ι r A B F` and `0 < s ≤ r` give
`Allows ι s A B F`. -/
lemma Allows.shrink (h : Allows ι r A B F) (i : 0<s) (j : s≤r) :
    Allows ι s A B F :=
  (h.base.shrink i j).allow (h.high.pass (fun x => x.pass (fun m => m.keep i j)))

/-- The radius in `Ready` may be decreased: `Ready ι r K B F G L C` and `0 < s ≤ r` give
`Ready ι s K B F G L C`. -/
lemma Ready.shrink (h : Ready ι r K B F G L C) (i : 0<s) (j : s≤r) :
    Ready ι s K B F G L C :=
  { h with f := h.f.shrink i j, g := h.g.shrink i j, l := h.l.shrink i j, c := h.c.shrink i j }

/-- The radius in `Stable` may be decreased: `Stable ι r K B J C` and `0 < s ≤ r` give
`Stable ι s K B J C`. -/
lemma Stable.shrink (h : Stable ι r K B J C) (i : 0<s) (j : s≤r) :
    Stable ι s K B J C := Ready.shrink h i j

/-- Under `Stable ι r K B J C` the three matrices of `J` have uniform bounds
`TensorSup ι r (K/4) J`. -/
lemma Stable.coeff (h : Stable ι r K B J C) : TensorSup ι r (K/4) J :=
  ⟨h.f.base,h.g.base,h.l.base⟩

/-- Existence for the projected Jacobi problem: under `Stable ι r K B J C`, for every right
side `x` with `VectorBound ι r A x` there is a solution `V` of `Resolves ι ht J C x V` (with
`ht : 0 < T` taken from `Stable`) such that `BodyEnergy ι r (factor K * A) V`, where
`factor K = 1184 K¹⁴`. -/
lemma Stable.invert (h : Stable ι r K B J C) (v : VectorBound ι r A x) :
    ∃ V, Resolves ι h.time J C x V ∧ BodyEnergy ι r (factor K*A) V := by
  obtain ⟨y,z,w,e,u,g,b⟩ := h.inverse v
  exact ⟨(y,z,w),e,u,g,b⟩

/-- Uniqueness for the projected Jacobi problem: under `Stable ι r K B J C`, if `X` and `Y`
both solve `Resolves ι ht J C x` for a right side with `VectorBound ι r A x`, `X` has an energy
bound at radius `r` and `Y` has an energy bound at some radius (`FiniteBody`), then `X = Y`. -/
lemma Stable.unicity (h : Stable ι r K B J C) (v : VectorBound ι r A x)
    (i : Resolves ι ht J C x X) (j : Resolves ι ht J C x Y)
    (a : BodyEnergy ι r e X) (b : FiniteBody ι Y) : X = Y := by
  obtain ⟨s,t,c⟩ := b
  obtain ⟨m,n,l⟩ := h.unique v i j a.a a.b a.c c.a c.b c.c
  exact Prod.ext m (Prod.ext n l)

/-- A priori bound for the projected Jacobi problem: under `Stable ι r K B J C`, every
solution `X` of `Resolves ι ht J C x` with some finite energy bound satisfies
`BodyEnergy ι r (factor K * A) X` whenever `VectorBound ι r A x`. -/
lemma Stable.bound (h : Stable ι r K B J C) (v : VectorBound ι r A x)
    (i : Resolves ι ht J C x X) (b : FiniteBody ι X) :
    BodyEnergy ι r (factor K*A) X := by
  obtain ⟨V,j,f⟩ := h.invert v
  rwa [h.unicity v j i f b] at f

/-- Periodicity of the solution: under `Stable ι r K B J C`, if the right side satisfies
`VectorBound ι r A x`, the coefficients `J`, `C` and `x` are `Γ`-periodic and `X` solves
`Resolves ι ht J C x` with some finite energy bound, then `X` is `Γ`-periodic. -/
lemma Stable.cyclic (h : Stable ι r K B J C) (v : VectorBound ι r A x)
    (i : Resolves ι ht J C x X) (b : FiniteBody ι X)
    (a : CyclicMat Γ J) (c : PeriodicMat Γ C) (k : Periods Γ x) : Cyclic Γ X := by
  have y := h.bound v i b
  obtain ⟨u,m,n⟩ := h.periods a.a a.b a.c c k v i y.a y.b y.c
  exact ⟨u,m,n⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {d n : ℕ}

section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The matrix-vector product of fields commutes with real scalars:
`times F (s • x) = s • times F x`. -/
lemma times_scale (F : Mat P T) (x : Vec P T) (s : ℝ) :
    times F (s • x) = s • times F x := by
  apply Prod.ext <;> simp only [times,pair,Prod.smul_fst,Prod.smul_snd,mul_smul_comm,smul_add]

/-- `actOn J` commutes with real scalars: `actOn J (s • X) = s • actOn J X`. -/
lemma act_scale (J : Tensor P T) (X : Body P T) (s : ℝ) :
    actOn J (s • X) = s • actOn J X := by
  apply Prod.ext
  · exact times_scale _ _ _
  apply Prod.ext <;> simp only [actOn,acc,Prod.smul_fst,Prod.smul_snd,times_scale,smul_add]

/-- The Jacobi operator `linear J C` commutes with real scalars:
`linear J C (s • X) = s • linear J C X`. -/
lemma linear_scale (J : Tensor P T) (C : Mat P T) (X : Body P T) (s : ℝ) :
    linear J C (s • X) = s • linear J C X := by
  simp only [linear,jac,acc,Prod.smul_fst,Prod.smul_snd,times_scale,← smul_add,smul_sub]

/-- The Jacobi operator commutes with subtraction:
`linear J C (X - Y) = linear J C X - linear J C Y`. -/
lemma linear_sub (J : Tensor P T) (C : Mat P T) (X Y : Body P T) :
    linear J C (X-Y) = linear J C X - linear J C Y := jac_sub _ _ _ _ _ _ _ _ _ _

/-- The Jacobi operator is additive: `linear J C (X + Y) = linear J C X + linear J C Y`. -/
lemma linear_add (J : Tensor P T) (C : Mat P T) (X Y : Body P T) :
    linear J C (X+Y) = linear J C X + linear J C Y := jac_add _ _ _ _ _ _ _ _ _ _

end

/-- The equation in `Resolves ι ht J C x X`: `linear J C X - x` restricts to an element of
`freeᗮ` on every plane `p + ι ℝ²` at every time. -/
lemma Resolves.eq (a : Resolves ι ht J C x X) :
    Located ι freeᗮ (linear J C X - x) := a.pressure

/-- A solution `X` of `Resolves` is a motion: its second and third components are the time
derivatives of the first and second. -/
lemma Resolves.motion (a : Resolves ι ht J C x X) : Motion ht X :=
  ⟨a.first,a.second⟩

/-- Linearity of the projected Jacobi problem: if `X` solves it with right side `x` and `Y`
with right side `y` (same coefficients `J`, `C`), then `X - Y` solves it with right side
`x - y`. -/
lemma Resolves.sub (a : Resolves ι ht J C x X) (b : Resolves ι ht J C y Y) :
    Resolves ι ht J C (x-y) (X-Y) := by
  refine ⟨a.first.sub b.first,a.second.sub b.second,a.initial.sub b.initial,
    a.terminal.sub b.terminal,a.one.sub b.one,a.two.sub b.two,a.three.sub b.three,?_⟩
  change Located ι freeᗮ (linear J C (X-Y) - (x-y))
  rw [linear_sub,sub_sub_sub_comm]
  exact a.eq.sub b.eq

/-- Linearity of the projected Jacobi problem: if `X` solves it with right side `x`, then
`s • X` solves it with right side `s • x`, for every real `s`. -/
lemma Resolves.scale (a : Resolves ι ht J C x X) (s : ℝ) :
    Resolves ι ht J C (s • x) (s • X) := by
  refine ⟨a.first.scale s,a.second.scale s,a.initial.scale s,
    a.terminal.scale s,a.one.smul s,a.two.smul s,a.three.smul s,?_⟩
  change Located ι freeᗮ (linear J C (s • X) - s • x)
  rw [linear_scale,← smul_sub]
  exact a.eq.smul s

/-- If `X` has some finite energy bound, so does `s • X` for every real `s`. -/
lemma FiniteBody.scale (b : FiniteBody ι X) (s : ℝ) : FiniteBody ι (s • X) := by
  obtain ⟨r,A,h⟩ := b
  exact ⟨r,_,h.scale s⟩

/-- If `X` and `Y` have finite energy bounds (possibly at different radii), so does `X - Y`,
at the smaller radius. -/
lemma FiniteBody.sub (a : FiniteBody ι X) (b : FiniteBody ι Y) : FiniteBody ι (X-Y) := by
  obtain ⟨r,A,h⟩ := a
  obtain ⟨s,B,g⟩ := b
  have i := lt_min h.rad g.rad
  exact ⟨_,_,(h.shrink i (min_le_left _ _)).sub (g.shrink i (min_le_right _ _))⟩

/-- Stability of the projected Jacobi problem: under `Stable ι r K B J C`, if `X` and `Y`
solve `Resolves ι ht J C` with right sides `x` and `y`, both have some finite energy bound and
`VectorBound ι r A (x - y)`, then `BodyEnergy ι r (factor K * A) (X - Y)`. -/
lemma Stable.error (h : Stable ι r K B J C)
    (a : Resolves ι ht J C x X) (b : Resolves ι ht J C y Y)
    (m : FiniteBody ι X) (p : FiniteBody ι Y) (v : VectorBound ι r A (x-y)) :
    BodyEnergy ι r (factor K*A) (X-Y) := h.bound v (a.sub b) (m.sub p)

end
end BoussinesqWholePlane.Fiber
