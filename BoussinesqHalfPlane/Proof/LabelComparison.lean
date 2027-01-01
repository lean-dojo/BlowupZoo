/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Increments
import PDE.Analysis.Scalar.ElementaryBounds

/-!
# Comparing the wave at two labels

Estimates for the localized wave at two labels in terms of the difference of the underlying
gradients, with no assumption on the distance of the labels. `ClockCompare.estimate` compares the
solutions of two scalar problems, in the weight of one of them, when the coefficients and the forces
are close. `amp_difference`, `hit_difference` and `BeamGap.torque` apply it to the amplitude, to the
displacement coefficient and to the pressure coefficient of a beam.

`Twin` and `ScenePair` keep track of two bounded quantities and of their difference;
`WideTests.zone` deduces the conditions `Zone` on a set of labels from bounds on pairs of scenes.
`starGap` compares the principal scenes after the insertion of a wave at two labels with the same
cutoff and the same slope, with an error linear in the difference of the old scenes, and
`correctedGap` adds the error of the Newton correction at each of the two labels.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint

namespace ClockCompare

open Transverse

variable {T K D B L : ℝ} {bc : Bool}

/-- The constant `2 P (L + 3 P L B)` with `P = Transverse.price T K`, the norm bound of the scalar
solution operator in the weighted norm. It multiplies the coefficient and force differences in
`ClockCompare.estimate`. -/
def rate (T K L B : ℝ) := 2*Transverse.price T K*(L+3*(Transverse.price T K*(L*B)))

/-- Size of one scalar solution. If the reciprocal of the weight `w` of the datum `a` has sup norm
at most `L` and the force `g` has sup norm at most `B`, then the solution jet `(y, y', y'')` with
force `g`, divided by `w`, has norm at most `P L B` with `P = Transverse.price T K`. -/
lemma amount (a : Datum T K bc) (g : Transverse.Line T)
    (i : ‖a.gauge.inv‖ ≤ L) (h : ‖g‖ ≤ B) :
    ‖a.gauge.output (a.solve g)‖ ≤ Transverse.price T K*(L*B) := by
  have pos := price_nn a.m.time.le a.weight.pos.le
  apply (a.spec g).2.2.trans
  exact mul_le_mul_of_nonneg_left ((norm_mul_le a.gauge.inv g).trans
    (mul_le_mul i h (norm_nonneg _) ((norm_nonneg _).trans i))) pos

/-- Comparison of two scalar problems in the weight of the second. Let `a` and `b` be data on
`[0,T]` with the same constant `K` and the same type of boundary condition, and let `w` be the
weight of `b`. Assume `‖1/w‖ ≤ L`, `‖g‖ ≤ B`, that the coefficient triples of `a` and `b` differ by
at most `D`, that `‖f - g‖ ≤ D`, and `3 P D ≤ 1/2` with `P = Transverse.price T K`. Then the
solution jet of `a` with force `f` minus that of `b` with force `g`, divided by `w`, has norm at
most `rate T K L B * D`. All norms are sup norms over `[0,T]`, and the maximum over the three
entries for a jet.

No comparison between the weights of `a` and `b` is assumed. The proof writes the difference as the
solution of the problem `b` with an additional force and absorbs the resulting term by the smallness
of `D`. -/
lemma estimate (a b : Datum T K bc) (f g : Transverse.Line T)
    (i : ‖b.gauge.inv‖ ≤ L) (h : ‖g‖ ≤ B) (c : ‖a.a-b.a‖ ≤ D) (j : ‖f-g‖ ≤ D)
    (s : 3*Transverse.price T K*D ≤ 1/2) :
    ‖b.gauge.output (a.solve f - b.solve g)‖ ≤ rate T K L B * D := by
  let x := a.solve f
  let y := b.solve g
  let Δ := ‖b.gauge.output (x-y)‖
  let z := f-g-scalar (a.a-b.a) x
  have l : 0 ≤ L := (norm_nonneg _).trans i
  have k : 0 ≤ D := (norm_nonneg _).trans c
  have r := price_nn b.m.time.le b.weight.pos.le
  have en : Domain bc (x-y) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using (a.spec f).1.add ((b.spec g).1.smul (-1))
  have ode : scalar b.a (x-y) = z := by
    unfold z x y
    rw [map_sub,(b.spec g).2.1,map_sub,_root_.sub_apply,(a.spec f).2.1]
    abel
  have a₀ : Δ ≤ Transverse.price T K * ‖b.gauge.input z‖ := by
    unfold Δ
    rw [←b.inverse_on_domain _ en,ode]
    exact b.inverse.le_of_opNorm_le b.inverse_le _
  have diff : ‖b.gauge.input (f-g)‖ ≤ L*D :=
    (norm_mul_le b.gauge.inv (f-g)).trans (mul_le_mul i j (norm_nonneg _) l)
  have size : ‖b.gauge.output x‖ ≤ Δ + Transverse.price T K*(L*B) := by
    rw [show x = (x-y)+y by abel,map_add]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (amount b g i h))
  have ax : ‖b.gauge.input (scalar (a.a-b.a) x)‖ ≤
      3*D*(Δ + Transverse.price T K*(L*B)) := by
    change ‖b.gauge.inv * scalar (a.a-b.a) x‖ ≤ _
    rw [← Transverse.commute]
    exact (scalarLin_le (a.a-b.a) (b.gauge.output x)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left c (by norm_num)) size
        (norm_nonneg _) (by positivity))
  have hz : ‖b.gauge.input z‖ ≤ L*D + 3*D*(Δ + Transverse.price T K*(L*B)) := by
    unfold z
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add diff ax)
  have big := a₀.trans (mul_le_mul_of_nonneg_left hz r)
  have small := mul_le_mul_of_nonneg_right s (show 0 ≤ Δ from norm_nonneg _)
  change Δ ≤ rate T K L B * D
  unfold rate
  linarith only [big,small]

/-- If a jet `x` divided by the weight `w` has norm at most `B`, then each of its three entries
satisfies `|x i t| ≤ B w(t)` at every time `t`. -/
lemma value (g : Transverse.Gauge T) (x : Transverse.Jet T) (i : Fin 3) (t : Time T)
    (h : ‖g.output x‖ ≤ B) : |x i t| ≤ B * g.w t :=
  (g.upper (x i) t).trans (mul_le_mul_of_nonneg_right
    ((norm_le_pi_norm (g.output x) i).trans h) (g.pos t).le)

end ClockCompare

open Transverse.Positive

variable {P : Type} {T H m l A D e K : ℝ} {ht : 0<T} {β : P → ℝ}
    (beam : Beam ht m H l β) {p q : P} {t : Time T}

/-- The constant `ClockCompare.rate T (3 l⁴) l A` for the scalar problems of a beam: `l` is the size
constant of the rays, which also bounds the reciprocal of the amplitude, `3 l⁴ = constant l` is the
constant of the scalar data, and `A` bounds the force at the reference label. -/
def responseRate (T l A : ℝ) := ClockCompare.rate T (constant l) l A

/-- Comparison of the amplitudes `B` of a beam at two labels `p` and `q`. Assume that the potential
at `q` has sup norm at most `A`, that the coefficient triples `(-βx, (|k|²)', |k|²)` at `p` and `q`
differ by at most `D`, and that `3 P D ≤ 1/2`, where `P = Transverse.price T (3 l⁴)`. Then `|B(p,t)
- B(q,t)| ≤ responseRate T l A * D * B(q,t)` at every time `t`.

The norm of a triple is the maximum of three suprema over `[0,T]`; it does not involve derivatives
in the label, and the distance of `p` and `q` does not enter. -/
lemma amp_difference
    (h : ‖beam.source q‖ ≤ A) (j : ‖encode beam.coeff p - encode beam.coeff q‖ ≤ D)
    (s : 3*Transverse.price T (constant l)*D ≤ 1/2) (t : Time T) :
    |beam.amp p t - beam.amp q t| ≤ responseRate T l A*D * beam.amp q t := by
  let a := beam.first zero_lt_one
  have coeff : ‖(a p).a-(a q).a‖ ≤ D := by
    rw [show (a p).a = _ from beam.first_coeff zero_lt_one p,
      show (a q).a = _ from beam.first_coeff zero_lt_one q]
    exact j
  have force : ‖beam.source p-beam.source q‖ ≤ D := by
    have k := (norm_le_pi_norm (encode beam.coeff p - encode beam.coeff q) 0).trans j
    change ‖-beam.source p - -beam.source q‖ ≤ D at k
    rwa [←neg_sub',norm_neg] at k
  have z := ClockCompare.estimate (a p) (a q) (beam.source p) (beam.source q)
    (beam.inv_one q) h coeff force s
  have y := ClockCompare.value (a q).gauge _ 0 t z
  change |(answer (beam.first zero_lt_one) beam.source).1 p t -
      (answer (beam.first zero_lt_one) beam.source).1 q t| ≤
    responseRate T l A * D * (gauges (beam.first zero_lt_one) q).w t at y
  rw [beam.answer_eq,beam.gauge_one] at y
  simpa only [Pi.sub_apply,sub_apply,Pi.one_apply,one_apply,sub_sub_sub_cancel_right] using y

/-- Under the hypotheses of `amp_difference` and `responseRate T l A * D ≤ 1/2`, the amplitudes of
the beam at the labels `p` and `q` are within a factor two of each other at every time. -/
lemma comparable
    (h : ‖beam.source q‖ ≤ A) (j : ‖encode beam.coeff p - encode beam.coeff q‖ ≤ D)
    (s : 3*Transverse.price T (constant l)*D ≤ 1/2)
    (w : responseRate T l A*D ≤ 1/2) (t : Time T) :
    beam.amp p t ≤ 2*beam.amp q t ∧ beam.amp q t ≤ 2*beam.amp p t := by
  have i := beam.amp_pos q t
  have v := (amp_difference beam h j s t).trans (mul_le_mul_of_nonneg_right w i.le)
  constructor <;> linarith only [i,(abs_le.mp v).1,(abs_le.mp v).2]

/-- Comparison of the response jets `(c, c', c'')` of a beam for the constant cutoff one at two
labels `p` and `q`. Assume that the first covector component at `q` has sup norm at most `A`, that
the coefficient triples and the first covector components at `p` and `q` differ by at most `D`, and
that `3 P D ≤ 1/2` with `P = Transverse.price T (3 l⁴)`. Then each of the three entries differs at
time `t` by at most `responseRate T l A * D * B(q,t)`, with `B` the amplitude of the beam. -/
lemma hit_difference
    (h : ‖beam.horizontal q‖ ≤ A) (j : ‖encode beam.coeff p - encode beam.coeff q‖ ≤ D)
    (a : ‖beam.horizontal p - beam.horizontal q‖ ≤ D)
    (s : 3*Transverse.price T (constant l)*D ≤ 1/2) (i : Fin 3) (t : Time T) :
    |encode beam.baseHit p i t - encode beam.baseHit q i t| ≤
       responseRate T l A * D * beam.amp q t := by
  let u := beam.first zero_lt_one
  have coeff : ‖(u p).a-(u q).a‖ ≤ D := by
    rw [show (u p).a = _ from beam.first_coeff zero_lt_one p,
      show (u q).a = _ from beam.first_coeff zero_lt_one q]
    exact j
  have z := ClockCompare.estimate (u p) (u q) (beam.horizontal p) (beam.horizontal q)
    (beam.inv_one q) h coeff a s
  rw [Beam.baseHit,Beam.hit,mul_one,answer,encode_decode,←beam.gauge_one q]
  exact ClockCompare.value (u q).gauge _ i t z

/-- If the first covector component of the beam at the label `q` has sup norm at most `A`, then each
entry of the response jet `(c, c', c'')` for the constant cutoff one is at most `P l A * B(q,t)` in
absolute value, with `P = Transverse.price T (3 l⁴)` and `B` the amplitude of the beam. -/
lemma hit_bound (h : ‖beam.horizontal q‖ ≤ A) (i : Fin 3) (t : Time T) :
    |encode beam.baseHit q i t| ≤ Transverse.price T (constant l)*(l*A)*beam.amp q t := by
  rw [Beam.baseHit,Beam.hit,mul_one,answer,encode_decode,←beam.gauge_one q]
  exact ClockCompare.value (beam.first zero_lt_one q).gauge _ i t
    (ClockCompare.amount _ _ (beam.inv_one q) h)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Transverse.Positive Set

/-- For `e > 0` and `x > 0`: if `|u-v| ≤ a x` and `e x ≤ b`, then `|e u - e v| ≤ a b`. -/
private lemma scaledGap {u v x a b e : ℝ} (he : 0 < e) (ha : |u-v| ≤ a*x)
    (hx : 0 < x) (hb : e*x ≤ b) : |e*u-e*v| ≤ a*b := by
  have i := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ha) hx
  rw [←mul_sub,abs_mul,abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left ha he.le).trans
    ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left hb i))

/-- The bound for the difference of the pressure coefficient at two labels in `BeamGap.torque`. With
`ρ = responseRate T l A` and `P = Transverse.price T (3 l⁴)` it is `ρ D K A + K D + 2 (ρ D K A + P l
A K D)`; every term contains the factor `D`. -/
def torqueError (T l A K D : ℝ) : ℝ :=
  responseRate T l A*D*K*A + K*D +
    2*(responseRate T l A*D*K*A + Transverse.price T (constant l)*(l*A)*K*D)

variable {P : Type} {T H m l A D e K σ : ℝ} {ht : 0<T} {β : P → ℝ}
    {beam : Beam ht m H l β} {p q : P} {J : Tensor P T} {x : Vec P T} {n : Plane} {S : Set P}

/-- Bounds of size `A` and differences of size `D` for a beam at two labels `p` and `q`, in sup norm
over the time interval. They concern the covector `k = (x, y)`, the potential, the coefficient
triple of the scalar equation and the rotation coefficient `Beam.spin J n`. The sizes are required
only at the label where `BeamGap.torque` uses them. -/
structure BeamGap (beam : Beam ht m H l β) (J : Tensor P T) (n : Plane)
    (p q : P) (A D : ℝ) : Prop where
  /-- The potential `β x`, the force of the amplitude equation, has sup norm at most `A` at the
  label `q`. -/
  source : ‖beam.source q‖ ≤ A
  /-- The first covector component has sup norm at most `A` at the label `q`. -/
  horizontal : ‖beam.horizontal q‖ ≤ A
  /-- The second covector component has sup norm at most `A` at the label `p`. -/
  vertical : ‖beam.vertical p‖ ≤ A
  /-- The rotation coefficient `Beam.spin J n` has sup norm at most `A` at the label `p`. -/
  spin : ‖Beam.spin J n p‖ ≤ A
  /-- The coefficient triples `(-βx, (|k|²)', |k|²)` at `p` and `q` differ by at most `D`, in the
  maximum of the three sup norms. -/
  coeff : ‖encode beam.coeff p - encode beam.coeff q‖ ≤ D
  /-- The first covector components at `p` and `q` differ by at most `D` in sup norm. -/
  dx : ‖beam.horizontal p - beam.horizontal q‖ ≤ D
  /-- The second covector components at `p` and `q` differ by at most `D` in sup norm. -/
  dy : ‖beam.vertical p - beam.vertical q‖ ≤ D
  /-- The rotation coefficients at `p` and `q` differ by at most `D` in sup norm. -/
  turn : ‖Beam.spin J n p - Beam.spin J n q‖ ≤ D

/-- Difference of the pressure coefficient at two labels. Under `BeamGap beam J n p q A D`, let `3 P
D ≤ 1/2` with `P = Transverse.price T (3 l⁴)`, let `e > 0`, and let `e` times the amplitude at `q`
be at most `K` on `[0,T]`. Then `|q⁰(p,t) - q⁰(q,t)| ≤ torqueError T l A K D` for every `t`, where
`q⁰ = beam.torque J n e` is the pressure coefficient of the wave for the constant cutoff `e`. -/
lemma BeamGap.torque (h : BeamGap beam J n p q A D)
    (s : 3*Transverse.price T (constant l)*D ≤ 1/2) (u : 0<e)
    (k : ‖(gauges (beam.first u) q).w‖ ≤ K) (t : Time T) :
    |beam.torque J n e p t - beam.torque J n e q t| ≤ torqueError T l A K D := by
  have eval {v : Line T} {a : ℝ} (i : ‖v‖ ≤ a) : |v t| ≤ a := by
    simpa only [Real.norm_eq_abs] using (v.norm_coe_le_norm t).trans i
  have z := beam.amp_pos q t
  have k' := eval k
  rw [beam.gauge_eq,abs_of_pos (mul_pos u z)] at k'
  have m := PDE.Analysis.abs_mul_sub_mul_le_of_le (d:=beam.vertical q t)
    (scaledGap u (amp_difference beam h.source h.coeff s t) z k') (eval h.dy)
    (show |e * beam.amp q t| ≤ K by rwa [abs_of_pos (mul_pos u z)]) (eval h.vertical)
  have a := scaledGap u (hit_difference beam h.horizontal h.coeff h.dx s 1 t) z k'
  have i : |e*encode beam.baseHit q 1 t| ≤ Transverse.price T (constant l)*(l*A)*K := by
    simpa only [mul_zero,sub_zero] using scaledGap (u:=encode beam.baseHit q 1 t) (v:=0)
      (a:=Transverse.price T (constant l)*(l*A))
      u (by simpa only [sub_zero] using hit_bound beam h.horizontal 1 t) z k'
  have b := PDE.Analysis.abs_mul_sub_mul_le_of_le (d:=Beam.spin J n q t) a (eval h.turn) i
    (eval h.spin)
  change |e*beam.amp p t * beam.vertical p t - 2*(e*encode beam.baseHit p 1 t * Beam.spin J n p t)
    - (e*beam.amp q t*beam.vertical q t - 2*(e*encode beam.baseHit q 1 t * Beam.spin J n q t))| ≤ _
  unfold torqueError
  rw [sub_sub_sub_comm,←mul_sub]
  refine (abs_sub _ _).trans (add_le_add m ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left b (by norm_num)

/-- The conditions `Zone` on a set `S` of labels follow from closeness of the coefficients to those
at the label `0`. Assume `BeamGap beam J n p 0 A D` for every `p ∈ S`, that the pitch on `S` differs
from its value at `0` by at most `1`, the smallness conditions `3 P D ≤ 1/2` with `P =
Transverse.price T (3 l⁴)`, `responseRate T l A * D ≤ 1/2` and `l D ≤ 1`, that `torqueError T l A K
D ≤ σ`, and that `e > 0` times the amplitude at `0` is at most `K`. Then `Zone beam J x n e σ S`
holds. No bound on the distance of the labels in `S` from `0` is needed. -/
theorem zoneOfGap [NormedAddCommGroup P] [NormedSpace ℝ P]
    (h : ∀ p ∈ S, BeamGap beam J n p 0 A D)
    (pitch : ∀ p ∈ S, ∀ t, |Fiber.pitch x n p t - Fiber.pitch x n 0 t| ≤ 1)
    (s : 3*Transverse.price T (constant l)*D ≤ 1/2) (w : responseRate T l A*D ≤ 1/2)
    (mass : l*D ≤ 1) (cost : torqueError T l A K D ≤ σ)
    (u : 0<e) (k : ‖(gauges (beam.first u) 0).w‖ ≤ K) :
    Zone beam J x n e σ S := by
  have near : Beam.Control.Local beam S := fun p a =>
    comparable beam (h p a).source (h p a).coeff s w
  refine ⟨near,pitch,?_,fun p a t => ((h p a).torque s u k t).trans cost⟩
  intro p a t
  apply Beam.gain_le u (near p a t).1
  have z := (norm_le_pi_norm (encode beam.coeff p - encode beam.coeff 0) 2).trans (h p a).coeff
  have b := ((encode beam.coeff p - encode beam.coeff 0) 2).norm_coe_le_norm t
  rw [Real.norm_eq_abs] at b
  exact (mul_le_mul_of_nonneg_left (b.trans z) (beam.data 0).lp.le).trans mass

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Set Transverse.Positive

/-- Two elements `x` and `y` of a normed group, both of norm at most `A`, whose difference has norm
at most `D`. -/
structure Twin {E : Type} [NormedAddCommGroup E] (A D : ℝ) (x y : E) : Prop where
  /-- The first element has norm at most `A`. -/
  left : ‖x‖ ≤ A
  /-- The second element has norm at most `A`. -/
  right : ‖y‖ ≤ A
  /-- The difference has norm at most `D`. -/
  diff : ‖x-y‖ ≤ D

namespace Twin

variable {A B C D : ℝ}

section

variable {E : Type} [NormedAddCommGroup E] {x y v w : E}

/-- The two constants in `Twin` may be increased. -/
lemma mono (h : Twin A D x y) (a : A ≤ B) (d : D ≤ C) : Twin B C x y :=
  ⟨h.left.trans a,h.right.trans a,h.diff.trans d⟩

/-- If `x`, `y` satisfy `Twin A D`, then so do `-x`, `-y`. -/
lemma neg (h : Twin A D x y) : Twin A D (-x) (-y) := by
  exact ⟨by rw [norm_neg]; exact h.left,
      by rw [norm_neg]; exact h.right,by rw [←neg_sub',norm_neg]; exact h.diff⟩

/-- Sums: if `x`, `y` satisfy `Twin A D` and `v`, `w` satisfy `Twin B C`, then `x+v`, `y+w` satisfy
`Twin (A+B) (D+C)`. -/
lemma add (h : Twin A D x y) (k : Twin B C v w) : Twin (A+B) (D+C) (x+v) (y+w) :=
  ⟨(norm_add_le _ _).trans (add_le_add h.left k.left),
   (norm_add_le _ _).trans (add_le_add h.right k.right),
   by rw [add_sub_add_comm]; exact (norm_add_le _ _).trans (add_le_add h.diff k.diff)⟩

end

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x y : E × F} {u v : E} {p q : F}

/-- The first components of two pairs that satisfy `Twin A D` satisfy `Twin A D`; the norm of a pair
is the maximum norm. -/
lemma fst (h : Twin A D x y) : Twin A D x.1 y.1 :=
  ⟨(le_max_left _ _).trans h.left,(le_max_left _ _).trans h.right,(le_max_left _ _).trans h.diff⟩

/-- The second components of two pairs that satisfy `Twin A D` satisfy `Twin A D`; the norm of a
pair is the maximum norm. -/
lemma snd (h : Twin A D x y) : Twin A D x.2 y.2 :=
  ⟨(le_max_right _ _).trans h.left,(le_max_right _ _).trans h.right,(le_max_right _ _).trans h.diff⟩

/-- If `u`, `v` and `p`, `q` both satisfy `Twin A D`, then so do the pairs `(u,p)`, `(v,q)` in the
maximum norm. -/
lemma prod (a : Twin A D u v) (b : Twin A D p q) : Twin A D (u,p) (v,q) :=
  ⟨max_le a.left b.left,max_le a.right b.right,max_le a.diff b.diff⟩

end

/-- Products of real numbers: if `x`, `y` satisfy `Twin A D` and `v`, `w` satisfy `Twin B C`, then
`x v`, `y w` satisfy `Twin (A B) (D B + A C)`. -/
lemma mul {x y v w : ℝ} (h : Twin A D x y) (k : Twin B C v w) :
    Twin (A*B) (D*B+A*C) (x*v) (y*w) := by
  have a := (norm_nonneg _).trans h.left
  have d := (norm_nonneg _).trans h.diff
  refine ⟨(norm_mul_le _ _).trans (mul_le_mul h.left k.left (norm_nonneg _) a),
    (norm_mul_le _ _).trans (mul_le_mul h.right k.right (norm_nonneg _) a),?_⟩
  rw [show x*v-y*w=(x-y)*v+y*(v-w) by ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul h.diff k.left (norm_nonneg _) d))
    ((norm_mul_le _ _).trans (mul_le_mul h.right k.diff (norm_nonneg _) a)))

/-- Dot products in the plane: if `x`, `y` and `v`, `w` both satisfy `Twin A D`, then `x · v`, `y ·
w` satisfy `Twin (2 A²) (4 A D)`. The norm of the plane is the maximum norm. -/
lemma pair {x y v w : Plane} (h : Twin A D x y) (k : Twin A D v w) :
    Twin (2*A*A) (4*A*D) (Fiber.pair x v) (Fiber.pair y w) :=
  ((h.fst.mul k.fst).add (h.snd.mul k.snd)).mono (le_of_eq (by ring)) (le_of_eq (by ring))

/-- Dot products with one fixed vector: if `x`, `y` satisfy `Twin A D` and `‖n‖ ≤ A`, then `x · n`,
`y · n` satisfy `Twin (2 A²) (2 D A)`. -/
lemma dot {x y n : Plane} (h : Twin A D x y) (j : ‖n‖ ≤ A) :
    Twin (2*A*A) (2*D*A) (Fiber.pair x n) (Fiber.pair y n) := by
  have k : Twin A 0 n n := ⟨j,j,by simp⟩
  exact ((h.fst.mul k.fst).add (h.snd.mul k.snd)).mono (le_of_eq (by ring)) (le_of_eq (by ring))

/-- Matrices applied to one fixed vector: if the 2×2 matrices `F`, `G` satisfy `Twin A D` in the
maximum norm of the entries and `‖n‖ ≤ A`, then `F n`, `G n` satisfy `Twin (2 A²) (2 D A)`. -/
lemma arm {F G : Quad ℝ} {n : Plane} (h : Twin A D F G) (j : ‖n‖ ≤ A) :
    Twin (2*A*A) (2*D*A) (times F n) (times G n) :=
  (h.fst.dot j).prod (h.snd.dot j)

end Twin

/-- The size `A + 4 A²`, which bounds the covector, the rotation coefficient and the scalar
coefficients of a wave when its direction, velocity and pitch are bounded by `A`. -/
def beamBound (A : ℝ) := A + 4*A*A

/-- The difference `D + 8 A D` for the same quantities as in `beamBound`, when the direction,
velocity and pitch at two labels are bounded by `A` and differ by at most `D`. -/
def beamError (A D : ℝ) := D + 8*A*D

/-- The direction `u`, its time derivative `x` and the pitch `a` of a wave at one label, together
with the corresponding quantities `v`, `y`, `b` at a second label: all are bounded by `A`, and the
corresponding ones differ by at most `D`. In the application `u = F n^⊥` and `x = F_t n^⊥`, with `F`
the deformation gradient and `n` the carrier. -/
structure PolarPair (A D : ℝ) (u v x y : Plane) (a b : ℝ) : Prop where
  /-- The directions `u`, `v` are bounded by `A` and differ by at most `D`. -/
  dir : Twin A D u v
  /-- The velocities `x`, `y` are bounded by `A` and differ by at most `D`. -/
  vel : Twin A D x y
  /-- The pitches `a`, `b` are bounded by `A` and differ by at most `D`. -/
  pitch : Twin A D a b

namespace PolarPair

variable {A D : ℝ} {u v x y : Plane} {a b : ℝ} (h : PolarPair A D u v x y a b)

include h

/-- The directions `u`, `v` of a `PolarPair A D` satisfy `Twin (beamBound A) (beamError A D)`. -/
lemma dir' : Twin (beamBound A) (beamError A D) u v := by
  have l := (norm_nonneg _).trans h.dir.left
  have i := (norm_nonneg _).trans h.dir.diff
  exact h.dir.mono (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

/-- For a `PolarPair A D` with directions `u`, `v` and velocities `x`, `y`, the numbers `(u₂, -u₁) ·
x` and `(v₂, -v₁) · y` satisfy `Twin (beamBound A) (beamError A D)`. These are the values of the
rotation coefficient `Beam.spin`. -/
lemma spin' : Twin (beamBound A) (beamError A D)
    (pair (u.2,-u.1) x) (pair (v.2,-v.1) y) := by
  have l := (norm_nonneg _).trans h.dir.left
  have i := (norm_nonneg _).trans h.dir.diff
  refine ((h.dir.snd.prod h.dir.fst.neg).pair h.vel).mono ?_ ?_
  · unfold beamBound
    nlinarith [sq_nonneg A]
  unfold beamError
  nlinarith [mul_nonneg l i]

/-- For a `PolarPair A D` the coefficient triples `(-a u₂, 2 u · x, u · u)` and `(-b v₂, 2 v · y, v
· v)` of the scalar amplitude equation satisfy `Twin (beamBound A) (beamError A D)` in the maximum
norm. -/
lemma coeff : Twin (beamBound A) (beamError A D)
    (polar (u,x,0) a) (polar (v,y,0) b) := by
  have l := (norm_nonneg _).trans h.dir.left
  have i := (norm_nonneg _).trans h.dir.diff
  unfold beamBound beamError
  refine Twin.prod ((h.pitch.mul h.dir.snd).neg.mono ?_ ?_)
    (Twin.prod (((h.vel.pair h.dir).add (h.dir.pair h.vel)).mono ?_ ?_)
      ((h.dir.pair h.dir).mono ?_ ?_)) <;> nlinarith [sq_nonneg A,mul_nonneg l i]

end PolarPair

variable {P : Type} {T H m l A D e K σ : ℝ} {ht : 0<T} {β : P → ℝ}
    {beam : Beam ht m H l β} {p q : P} {J : Tensor P T} {C : Mat P T}
    {x : Vec P T} {n : Plane} {S : Set P}

/-- The scenes of the coefficients `(J, C, x)` at the labels `p` and `q` have size at most `A` at
every time, and their five entries differ by at most `D` at every time. Here `J = (F, F_t, F_tt)` is
a matrix jet, `C` a matrix field and `x` a vector field; for a material solution they are the
deformation gradient with its time derivatives, the gradient of the net acceleration and the
temperature gradient. -/
structure ScenePair (J : Tensor P T) (C : Mat P T) (x : Vec P T)
    (p q : P) (A D : ℝ) : Prop where
  /-- At every time the scene at the label `p` has size at most `A`. -/
  left : ∀ t, (scene J C x p t).Size A
  /-- At every time the scene at the label `q` has size at most `A`. -/
  right : ∀ t, (scene J C x q t).Size A
  /-- At every time each of the five entries of the scenes at `p` and `q` differs by at most `D`. -/
  diff : ∀ t, (scene J C x q t).Gap (scene J C x p t) D

namespace ScenePair

variable (h : ScenePair J C x p q A D) (j : ‖n‖ ≤ A)

include h j

/-- If two scenes satisfy `ScenePair J C x p q A D` and the carrier `n` has norm at most `A`, then
at every time the directions `F n^⊥`, the velocities `F_t n^⊥` and the pitches `-x · n^⊥` at the two
labels satisfy `PolarPair (2 A²) (2 D A)`. -/
lemma pair (t : Time T) :
    PolarPair (2*A*A) (2*D*A)
      (spot (branch J n).1 p t) (spot (branch J n).1 q t)
      (spot (branch J n).2.1 p t) (spot (branch J n).2.1 q t)
      (pitch x n p t) (pitch x n q t) := by
  have k := (perp_norm n).trans_le j
  have a : Twin A D (entries J.1 p t) (entries J.1 q t) :=
    ⟨(h.left t).flow,(h.right t).flow,(h.diff t).flow⟩
  have b : Twin A D (entries J.2.1 p t) (entries J.2.1 q t) :=
    ⟨(h.left t).vel,(h.right t).vel,(h.diff t).vel⟩
  have c : Twin A D (spot x p t) (spot x q t) :=
    ⟨(h.left t).heat,(h.right t).heat,(h.diff t).heat⟩
  exact ⟨a.arm k,b.arm k,(c.dot k).neg⟩

/-- If two scenes satisfy `ScenePair J C x p q A D`, the carrier `n` has norm at most `A` and the
beam is resonant with `(J, x, n)`, then the beam satisfies `BeamGap` at `p` and `q` with size
`beamBound (2 A²)` and difference `beamError (2 A²) (2 D A)`. -/
lemma beamGap (a : Resonance beam J x n) :
    BeamGap beam J n p q (beamBound (2*A*A)) (beamError (2*A*A) (2*D*A)) := by
  have w := h.pair j
  have v := (norm_nonneg _).trans j
  have z := (norm_nonneg _).trans (h.diff (start ht)).flow
  have s : 0 ≤ beamBound (2*A*A) := by unfold beamBound; positivity
  have d : 0 ≤ beamError (2*A*A) (2*D*A) := by unfold beamError; positivity
  constructor
  · rw [a.source]
    exact (ContinuousMap.norm_le _ s).mpr (fun t => (w t).coeff.fst.neg.right)
  · rw [a.x]
    exact (ContinuousMap.norm_le _ s).mpr (fun t => (w t).dir'.snd.right)
  · rw [a.y]
    exact (ContinuousMap.norm_le _ s).mpr (fun t => (w t).dir'.fst.neg.left)
  · exact (ContinuousMap.norm_le _ s).mpr (fun t => (w t).spin'.left)
  · rw [a.pitchJet]
    apply (pi_norm_le_iff_of_nonneg d).mpr
    intro i
    apply (ContinuousMap.norm_le _ d).mpr
    intro t
    fin_cases i
    · exact (w t).coeff.fst.diff
    · exact (w t).coeff.snd.fst.diff
    exact (w t).coeff.snd.snd.diff
  · rw [a.x]
    exact (ContinuousMap.norm_le _ d).mpr (fun t => (w t).dir'.snd.diff)
  · rw [a.y]
    exact (ContinuousMap.norm_le _ d).mpr (fun t => (w t).dir'.fst.neg.diff)
  exact (ContinuousMap.norm_le _ d).mpr (fun t => (w t).spin'.diff)

end ScenePair

/-- The size `beamBound (2 A²)` of the beam quantities when the scenes and the carrier are bounded
by `A`. -/
def coefficientCost (A : ℝ) := beamBound (2*A*A)

/-- The difference `beamError (2 A²) (2 D A)` of the beam quantities at two labels when the scenes
and the carrier are bounded by `A` and the scenes differ by at most `D`. It is linear in `D`. -/
def coefficientGap (A D : ℝ) := beamError (2*A*A) (2*D*A)

/-- The numerical conditions under which scenes of size `A` that differ by at most `D` from the
scene at the label `0` satisfy the conditions `Zone` with tolerance `σ`. Here `T` is the length of
the time interval, `l` the size constant of the rays, `K` the bound on the weight at the label `0`;
write `A' = coefficientCost A` and `D' = coefficientGap A D`. -/
structure WideTests (T l A D K σ : ℝ) : Prop where
  /-- The bound `2 D A ≤ 1`, which keeps the pitch within `1` of its value at the label `0`. -/
  pitch : 2*D*A ≤ 1
  /-- The smallness condition `3 P D' ≤ 1/2` with `P = Transverse.price T (3 l⁴)`, needed to compare
  the scalar problems at two labels. -/
  small : 3*Transverse.price T (constant l)*coefficientGap A D ≤ 1/2
  /-- The bound `responseRate T l A' * D' ≤ 1/2`, which makes the amplitudes comparable within a
  factor two. -/
  clock : responseRate T l (coefficientCost A)*coefficientGap A D ≤ 1/2
  /-- The bound `l D' ≤ 1`, which controls the squared covector length `|k|²` in the bound for the
  gain. -/
  mass : l*coefficientGap A D ≤ 1
  /-- The bound `torqueError T l A' K D' ≤ σ` for the difference of the pressure coefficients. -/
  torque : torqueError T l (coefficientCost A) K (coefficientGap A D) ≤ σ

/-- Let `WideTests T l A D K σ` hold, let the carrier `n` have norm at most `A`, let the beam be
resonant with `(J, x, n)`, and let `e > 0` times the amplitude at the label `0` be at most `K` on
`[0,T]`. If for every label `p ∈ S` the scenes at `p` and at `0` have size at most `A` and differ by
at most `D` at every time, then `Zone beam J x n e σ S` holds: the amplitude, pitch, gain and
pressure coefficient on `S` are comparable to those at `0`. -/
theorem WideTests.zone [NormedAddCommGroup P] [NormedSpace ℝ P]
    (tests : WideTests T l A D K σ) (j : ‖n‖ ≤ A) (a : Resonance beam J x n)
    (h : ∀ p ∈ S, ScenePair J C x p 0 A D)
    (u : 0<e) (k : ‖(gauges (beam.first u) 0).w‖ ≤ K) : Zone beam J x n e σ S :=
  zoneOfGap (fun p i => (h p i).beamGap j a)
    (fun p i t => by simpa only [Real.norm_eq_abs] using
      (((h p i).pair j t).pitch.diff.trans tests.pitch))
    tests.small tests.clock tests.mass tests.torque u k

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Set Transverse.Positive

/-- Scalar multiples of plane vectors: if the real numbers `x`, `y` satisfy `Twin A D` and the
vectors `u`, `v` satisfy `Twin B E`, then `x u`, `y v` satisfy `Twin (A B) (D B + A E)`. -/
lemma Twin.scale {A B D E x y : ℝ} {u v : Plane} (a : Twin A D x y)
    (b : Twin B E u v) : Twin (A*B) (D*B+A*E) (byScalar x u) (byScalar y v) :=
  (a.mul b.fst).prod (a.mul b.snd)

/-- The number `D + 4 (E · 2 A² + B · 2 D A) A`, the difference of two principal scenes in
`principalGap`. -/
def motionError (A D B E : ℝ) := D + (4*(E*(2*A*A)+B*(2*D*A)))*A

/-- Difference of the principal scenes after one wave. Let `s` and `y` be scenes of size at most `A`
whose entries differ by at most `D`, let `‖n‖ ≤ A`, and let the scalar jets `a`, `b` have size at
most `B` and difference at most `E`. For one common slope `z` with `|z| ≤ 1` and one common
temperature amplitude `h`, the scenes `Kick.main s n z h a` and `Kick.main y n z h b` differ by at
most `motionError A D B E`. The size of `h` does not enter. -/
lemma principalGap {s y : Scene} {A D B E z : ℝ} {a b : Triple ℝ} {n : Plane}
    (sa : s.Size A) (ya : y.Size A) (u : y.Gap s D) (j : ‖n‖ ≤ A)
    (coef : Twin B E a b) (slope : |z| ≤ 1) (h : ℝ) :
    (Kick.main y n z h b).Gap (Kick.main s n z h a) (motionError A D B E) := by
  have k := (perp_norm n).trans_le j
  have i := (norm_nonneg _).trans j
  have f := (Twin.mk sa.flow ya.flow u.flow).arm k
  have v := (Twin.mk sa.vel ya.vel u.vel).arm k
  have c := (Twin.mk sa.acc ya.acc u.acc).arm k
  have a₁ := coef.fst.scale f
  have a₂ := (coef.snd.fst.scale f).add (coef.fst.scale v)
  have a₃ := ((coef.snd.snd.scale f).add (coef.snd.fst.scale v)).add
    ((coef.snd.fst.scale v).add (coef.fst.scale c))
  let δ := E*(2*A*A)+B*(2*D*A)
  have d : 0 ≤ δ := (norm_nonneg _).trans a₁.diff
  have applyKick {F G : Quad ℝ} {p q : Plane} (g : ‖F-G‖ ≤ D) (l : ‖p-q‖ ≤ 4*δ) :
      ‖(F + outer (byScalar z p) n) - (G + outer (byScalar z q) n)‖ ≤ motionError A D B E := by
    have w : outer (byScalar z p) n - outer (byScalar z q) n =
        outer (byScalar z (p-q)) n := by
      apply Prod.ext <;> apply Prod.ext <;>
        simp only [outer,byScalar,Prod.fst_sub,Prod.snd_sub] <;> ring
    rw [add_sub_add_comm,w]
    refine (norm_add_le _ _).trans (add_le_add g ((outer_norm _ _).trans ?_))
    rw [scalar_norm]
    exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) slope).trans l) j
      (norm_nonneg _) (by positivity)
  have l₁ := a₁.diff.trans (show δ ≤ 4*δ by linarith)
  have l₂ := a₂.diff.trans (show δ+δ ≤ 4*δ by linarith)
  have l₃ := a₃.diff.trans (show δ+δ+(δ+δ) ≤ 4*δ by linarith)
  refine ⟨applyKick u.flow l₁,applyKick u.vel l₂,applyKick u.acc l₃,applyKick u.net ?_,?_⟩
  · rw [sub_sub_sub_cancel_right]
    exact l₃
  change ‖(s.x+byScalar (z*h) n) - (y.x+byScalar (z*h) n)‖ ≤ _
  rw [add_sub_add_right_eq_sub]
  exact u.heat.trans (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 4*δ) i))

variable {P : Type} {T H m l A D e K σ : ℝ} {ht : 0<T} {β : P → ℝ}
    {beam : Beam ht m H l β} {p q : P} {J : Tensor P T} {C : Mat P T}
    {x : Vec P T} {n : Plane} {S : Set P}

/-- The bound `P l A · 2K` for the response jet of a beam with a cutoff, where `P = Transverse.price
T (3 l⁴)`, the first covector component is bounded by `A`, and the amplitude times `e` is at most
`2K`. -/
def jetSize (T l A K : ℝ) := Transverse.price T (constant l)*(l*A)*(2*K)

/-- The bound `responseRate T l A * D * 2K` for the difference of the response jets of a beam at two
labels with the same cutoff value. -/
def jetGap (T l A K D : ℝ) := responseRate T l A*D*(2*K)

/-- Two weighted numbers with a common factor. Let `e, w, v > 0`, `|f| ≤ 1`, `|x| ≤ A w`, `|y| ≤ A
v`, `|x-y| ≤ B v`, `e w ≤ K` and `e v ≤ K`. Then `e f x` and `e f y` satisfy `Twin (A K) (B K)`. -/
private lemma weight {e f x y A B K w v : ℝ}
    (z : 0 < e) (j : |f| ≤ 1) (a : |x| ≤ A*w) (b : |y| ≤ A*v)
    (d : |x-y| ≤ B*v) (pw : 0 < w) (pv : 0 < v)
    (i : e*w ≤ K) (k : e*v ≤ K) :
    Twin (A*K) (B*K) (e*f*x) (e*f*y) := by
  have aux {x A w : ℝ} (a : |x| ≤ A*w) (pw : 0 < w) (i : e*w ≤ K) : ‖e*f*x‖ ≤ A*K := by
    have non := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans a) pw
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos z]
    calc
      _ ≤ e*(A*w) := mul_le_mul (mul_le_of_le_one_right z.le j) a (abs_nonneg _) z.le
      _ = A*(e*w) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left i non
  exact ⟨aux a pw i,aux b pv k,by rw [←mul_sub]; exact aux d pv k⟩

/-- Comparison of the response of a beam to a cutoff at two labels. Assume `BeamGap beam J n p q A
D`, that the first covector component at `p` is also at most `A`, and `3 P D ≤ 1/2` with `P =
Transverse.price T (3 l⁴)`. Let `e > 0` and let `f` be a time-independent field with `f(p,t) =
f(q,t)` and `|f(p,t)| ≤ 1` at the time `t` under consideration, where `e` times the amplitude is at
most `2K` at both labels. Then the values at time `t` of the response jets to the cutoff `e f` at
`p` and `q` are at most `jetSize T l A K` and differ by at most `jetGap T l A K D`. -/
lemma twoHits {f : Field P T} {t : Time T}
    (h : BeamGap beam J n p q A D) (r : ‖beam.horizontal p‖ ≤ A)
    (s : 3*Transverse.price T (constant l)*D ≤ 1/2)
    (u : 0 < e) (z : Step ht f 0) (same : f p t = f q t) (j : |f p t| ≤ 1)
    (i : e*beam.amp p t ≤ 2*K) (k : e*beam.amp q t ≤ 2*K) :
    Twin (jetSize T l A K) (jetGap T l A K D)
      (takeJet (beam.hit u (e • f)) p t) (takeJet (beam.hit u (e • f)) q t) := by
  have aux (w : Fin 3) := weight u j (hit_bound beam r w t) (hit_bound beam h.horizontal w t)
    (hit_difference beam h.horizontal h.coeff h.dx s w t) (beam.amp_pos p t) (beam.amp_pos q t) i k
  rw [beam.hit_mark (z.scaled e) u]
  simp only [takeJet,mark,on3,Pi.mul_apply,mul_apply,
    Pi.smul_apply,smul_apply,smul_eq_mul,←same]
  exact (aux 0).prod ((aux 1).prod (aux 2))

/-- The difference of the principal scenes at two labels in terms of the size `A` and the difference
`D` of the old scenes: `motionError A D` applied to the jet size `jetSize T l A' A` and the jet
difference `jetGap T l A' A D'`, where `A' = coefficientCost A` and `D' = coefficientGap A D`. -/
def starError (T l A D : ℝ) := motionError A D
  (jetSize T l (coefficientCost A) A) (jetGap T l (coefficientCost A) A (coefficientGap A D))

/-- The value of `starError T l A D` at `D = 1`, which is the factor of proportionality in
`starError_linear`. -/
def starRate (T l A : ℝ) := starError T l A 1

/-- The number `starError T l A D` is linear in `D`: it equals `starRate T l A * D`. -/
lemma starError_linear (T l A D : ℝ) : starError T l A D = starRate T l A*D := by
  unfold starRate starError motionError jetGap coefficientGap beamError
  ring

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Hom Plane P} {Γ : Set P} {θ f : Field P T} {X : Body P T}
    {r N L : ℝ} {d : ℕ} {b : 0<e} {u v : Field (P × ℝ) T}

/-- Difference of the principal scenes after one wave at two labels with the same cutoff and slope.
Let the data of an insertion step satisfy `Sprout`, with old solution of size `A`, and let `a`, `c`
be labels in `P × ℝ`. Assume that the old scenes at the `P`-components of `a` and `c` differ by at
most `D` at every time and that `3 P · coefficientGap A D ≤ 1/2` with `P = Transverse.price T (3
l⁴)`. At a time `t` at which the cutoff `f` has the same value at both `P`-components and the
profile slope `dz u` has the same value at `a` and `c`, the principal scenes of the wave at `a` and
`c` differ by at most `starRate T l A * D`.

The labels need not lie in the support of the cutoff, and their distance does not enter. -/
lemma starGap (sh : Sprout beam ι Γ θ X n b f u v S r A N d σ L)
    {a c : P × ℝ} (g : ∀ t, (atPath ι θ X c.1 t).Gap (atPath ι θ X a.1 t) D)
    (i : 3*Transverse.price T (constant l)*coefficientGap A D ≤ 1/2)
    (t : Time T) (mask : f a.1 t = f c.1 t) (slope : dz u a t = dz u c t) :
    let z := (sound beam ι θ X n b f u v).atStar ι θ X n
    (z c t).Gap (z a t) (starRate T l A * D) := by
  have m : ScenePair (frames ι X) (Fiber.D ι (net θ X)) (grad ι θ) a.1 c.1 A D :=
    ⟨sh.base.stored.scene _,sh.base.stored.scene _,g⟩
  have h := m.beamGap sh.ing.dir sh.ing.res
  have j := sh.ing.dir
  have a₀ := (norm_nonneg _).trans j
  have d₀ := (norm_nonneg _).trans (g t).flow
  have l₀ := (beam.data 0).lp
  have r₀ := Transverse.price_nn ht.le (l₀.le.trans (beam.data 0).large)
  have y : Twin (jetSize T l (coefficientCost A) A)
      (jetGap T l (coefficientCost A) A (coefficientGap A D))
      (takeJet (beam.hit b (e • f)) a.1 t) (takeJet (beam.hit b (e • f)) c.1 t) := by
    by_cases o : f a.1 t = 0
    · have z : f c.1 t = 0 := mask.symm.trans o
      have s : 0 ≤ jetSize T l (coefficientCost A) A := by
        unfold jetSize coefficientCost beamBound
        positivity
      have w : 0 ≤ jetGap T l (coefficientCost A) A (coefficientGap A D) := by
        unfold jetGap responseRate ClockCompare.rate coefficientCost coefficientGap beamError
          beamBound
        positivity
      rw [beam.hit_mark (sh.ing.steady.scaled e) b]
      simp only [takeJet,mark,on3,Pi.mul_apply,mul_apply,Pi.smul_apply,
        smul_apply,smul_eq_mul,o,z,mul_zero,zero_mul]
      exact ⟨by simpa [Prod.norm_def] using s, by simpa [Prod.norm_def] using s,
        by simpa [Prod.norm_def] using w⟩
    have val (p : P) (nz : f p t ≠ 0) : e*beam.amp p t ≤ 2*A := by
      have y : p ∈ S := by
        by_contra no
        apply nz
        rw [sh.mask.support p no]
        rfl
      have k := ((gauges (beam.first b) 0).w.norm_coe_le_norm t).trans sh.ing.gauge
      rw [beam.gauge_eq,Real.norm_eq_abs,abs_of_pos (mul_pos b (beam.amp_pos _ _))] at k
      linarith only [k,mul_le_mul_of_nonneg_left (sh.ing.nearby p y t).1 b.le]
    have left : ‖beam.horizontal a.1‖ ≤ coefficientCost A := by
      rw [sh.ing.res.x]
      exact (ContinuousMap.norm_le _ (by unfold coefficientCost beamBound; positivity)).mpr
        (fun t => (m.pair j t).dir'.snd.left)
    exact twoHits h left i b sh.ing.steady mask (sh.mask.abs_le _ _)
      (val _ o) (val _ (mask ▸ o))
  dsimp only [sound,tone]
  rw [star_main _ _ _ _ _ _ _ _ (sh.ing.size sh.base.stored) sh.ing.profile.shape.smooth,
    star_main _ _ _ _ _ _ _ _ (sh.ing.size sh.base.stored) sh.ing.profile.shape.smooth,
    ←slope,show (e • f) c.1 t = (e • f) a.1 t by
      simp only [Pi.smul_apply,smul_apply,mask],
    ←starError_linear]
  exact principalGap (m.left t) (m.right t) (g t) j y (sh.slope a t).abs _

/-- The relation `Scene.Gap`, that all five entries of two scenes differ by at most `δ`, is
symmetric in the two scenes. -/
lemma gapFlip {s y : Scene} {δ : ℝ} (g : s.Gap y δ) : y.Gap s δ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [norm_sub_rev]; exact g.flow
  · rw [norm_sub_rev]; exact g.vel
  · rw [norm_sub_rev]; exact g.acc
  · rw [norm_sub_rev]; exact g.net
  rw [norm_sub_rev]; exact g.heat

/-- If `‖x-r‖ ≤ ε`, `‖r-s‖ ≤ M` and `‖s-y‖ ≤ ε`, then `‖x-y‖ ≤ M + 2ε`. -/
private lemma sumBound {E : Type} [NormedAddCommGroup E] {x y r s : E} {ε M : ℝ}
    (a : ‖x-r‖ ≤ ε) (i : ‖r-s‖ ≤ M) (c : ‖s-y‖ ≤ ε) : ‖x-y‖ ≤ M+2*ε := by
  exact (shift_cost (shift_cost c i) a).trans (le_of_eq (by ring))

/-- One step of the recurrence for the dependence on ignored angles. Under the hypotheses of
`starGap` let `y` and `z` be scenes that differ by at most `ε` from the principal scenes at the
labels `a` and `c` at the time `t`. Then `y` and `z` differ by at most `starRate T l A * D + 2ε`.

In `Insertion.propagate` the scenes `y` and `z` are those of the corrected solution, so that the
error of the Newton correction enters once at each of the two labels. -/
lemma correctedGap (sh : Sprout beam ι Γ θ X n b f u v S r A N d σ L)
    {a c : P × ℝ} (g : ∀ t, (atPath ι θ X c.1 t).Gap (atPath ι θ X a.1 t) D)
    (i : 3*Transverse.price T (constant l)*coefficientGap A D ≤ 1/2)
    (t : Time T) (mask : f a.1 t = f c.1 t) (slope : dz u a t = dz u c t)
    {ε : ℝ} {y z : Scene}
    (j : ((sound beam ι θ X n b f u v).atStar ι θ X n a t).Gap y ε)
    (k : ((sound beam ι θ X n b f u v).atStar ι θ X n c t).Gap z ε) :
    z.Gap y (starRate T l A * D + 2*ε) := by
  have h := starGap sh g i t mask slope
  have l := gapFlip k
  exact ⟨sumBound j.flow h.flow l.flow,sumBound j.vel h.vel l.vel,
    sumBound j.acc h.acc l.acc,sumBound j.net h.net l.net,sumBound j.heat h.heat l.heat⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired
