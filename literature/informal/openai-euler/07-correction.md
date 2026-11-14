# The correction to an exact solution

## What it does and why it is needed

The truncated expansion $(W^a, q^a)$ solves the lifted equation up to the residual $r^a$, of size
$R_k = \exp(-0.7 \, k^\vartheta \log k)$. The iteration needs exact Euler solutions, because each
child is the parent of the next stage and an error would be amplified there. So the residual has to
be removed, by one more correction $e$. Two requirements shape the argument. The correction must
vanish at time zero, so that the initial velocity is exactly the one the expansion prescribes and
its support is kept. And it must be estimated without ever differentiating along the phase graph,
where each derivative costs a factor $k$.

## The equation on the cylinder

Work on $\mathbb{R}^3_y \times \mathbb{T}_\theta$ with the constant-coefficient derivatives
$D_i = \kappa \, \partial_{y_i} + (m_0)_i \, \partial_\theta$ and the metrics $G = F^{-1} F^{-T}$ and
$K = G^{-1} = F^T F$
[(3.46), p. 24](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=24).
They are related to the derivative of Section 3 by $\tilde d = \kappa^{-1} F^{-T} D$. In the lifted
velocity $z = \kappa^{-1} F^{-1} W$ incompressibility reads $\operatorname{div}_D z = \sum_i D_i z_i = 0$,
with constant coefficients, and the lifted equation becomes
[(3.50), p. 25](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=25)

$$
z_t + 2 F^{-1} F_t \, z + z \cdot D z + \kappa \, F^{-1} (z \cdot \nabla_y F) z + G \, \mathsf{p} = 0, \qquad \operatorname{div}_D z = 0 ,
$$

with a vector pressure $\mathsf{p} = \kappa^{-2} D q$. Writing $z = z^a + e$ and subtracting the
approximate equation gives a transport equation for $e$:

$$
e_t + b \cdot \nabla_{y, \theta} e + Z(e) + G \, \mathsf{p}_e = - r^a, \qquad \operatorname{div}_D e = 0, \qquad e(0) = 0 ,
$$

where $b = (\kappa (z^a + e), \, m_0 \cdot (z^a + e))$ is a divergence-free transport field on the
cylinder and $Z(e)$ contains no derivative of $e$
[(3.51), p. 26](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=26).
The pressure is recovered by projection. Let $\mathcal{G}$ be the closure in $L^2$ of the fields
$D \phi$. Its orthogonal complement is the space of fields with $\operatorname{div}_D = 0$, and since
$G$ is symmetric with $G \ge P^{-c} I$ the operator $P_{\mathcal{G}} G$ is invertible on $\mathcal{G}$.
So $\mathsf{p}_e$ is determined by $e$.

## The key estimate: a Gevrey energy with a shrinking radius

Everything rests on one differential inequality. For a word $I$ of $n$ derivatives in
$(y, \theta)$, taken on top of the base order $s = 6$, define an energy weighted by the metric $K$,
and sum with factorial weights:

$$
E_I^2 = \sum_{|\lambda| \le s} \int \langle K \, \partial^\lambda \partial^I e, \, \partial^\lambda \partial^I e \rangle, \qquad
E_n = \sum_{|I| = n} E_I, \qquad w_n = \frac{\rho^n}{(n!)^2} ,
$$

$$
X_m = \sum_{n = 0}^{m} w_n E_n, \qquad Y_m = \sum_{n = 0}^{m} n \, w_n E_n .
$$

So $X_m$ is a Gevrey norm of radius $\rho$, cut off at $m$ derivatives, and $Y_m$ is the same sum
with each order counted $n$ times. Write $|f|_{n, r} = \sum_{|I| = n} \| \partial^I f \|_{H^r}$; then
$E_n$ is comparable to $|e|_{n, s}$, with constants $P^{\pm c}$.

*What cancels.* Apply $\partial^\lambda \partial^I$ to the equation and pair with
$K \partial^\lambda \partial^I e$. Two terms of highest order drop out: the pressure term vanishes,
and the transport term reduces to a term without derivatives. In the pressure term with all
derivatives on $\mathsf{p}_e$,

$$
\langle K \partial^\lambda \partial^I e, \, G \, \partial^\lambda \partial^I \mathsf{p}_e \rangle
= \langle \partial^\lambda \partial^I e, \, \partial^\lambda \partial^I \mathsf{p}_e \rangle = 0 ,
$$

because $K G = I$, the differentiated velocity is $D$-divergence free and the differentiated
pressure lies in $\mathcal{G}$. In the transport term with all derivatives on $e$, an integration by
parts gives $\langle K h, b \cdot \nabla h \rangle = - \tfrac12 \int \langle (b \cdot \nabla K) h, h \rangle$
for $h = \partial^\lambda \partial^I e$, because $b$ is divergence free; no derivative of $h$ is left.

*One commutator in detail.* What remains are commutators: terms in which $l \ge 1$ of the $n$
derivatives of the word fall on a coefficient, $G$ or $b$, and the other $n - l$ on the unknown.
Take the pressure as the example. It is given by the pressure inverse,
$\mathsf{p}_e = - \mathcal{T} ( b \cdot \nabla e + Z(e) + r^a )$, where $\mathsf{p} = \mathcal{T} f$ is the
element of $\mathcal{G}$ with $P_{\mathcal{G}} ( G \mathsf{p} ) = P_{\mathcal{G}} f$. Differentiate this
identity by a word of length $n$. Every commutator puts at least one derivative on $G$, and the
derivatives of $G$ grow like $P^c R_0^l (l!)^2$, with the growth constant $R_0 = P^c$ of the
coefficients. So, for $r = s - 1$ and $r = s$,
[(3.49), p. 25](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=25)

$$
| \mathsf{p} |_{n, r} \le P^c \Big( | f |_{n, r} + \sum_{l = 1}^{n} \binom{n}{l} R_0^l \, (l!)^2 \, | \mathsf{p} |_{n - l, r} \Big) .
$$

Multiply by $w_n$ and sum over $n \le m$. The term $(n, l)$ contains the pressure at the order
$n - l$, whose own weight is $w_{n - l}$, and the ratio is

$$
\frac{w_n \binom{n}{l} R_0^l \, (l!)^2}{w_{n - l}} = \frac{(\rho R_0)^l}{\binom{n}{l}} \le (\rho R_0)^l .
$$

This identity is the reason for the weights $\rho^n / (n!)^2$. The square of the factorial cancels
the binomial coefficient of the Leibniz rule and the factorial growth of the coefficient at once,
and what is left is bounded independently of $n$. So the commutators add up to at most
$P^c \sum_{l \ge 1} (\rho R_0)^l$ times the weighted pressure norm itself, and for
$\rho \le (P^c R_0)^{-1}$ they are absorbed into the left side:

$$
\sum_{n = 0}^{m} w_n \, | \mathsf{p} |_{n, r} \le P^c \sum_{n = 0}^{m} w_n \, | f |_{n, r} .
$$

The constant does not depend on the cutoff $m$, for two reasons that recur in every term: the
ratio of weights is bounded uniformly in $n$, and no derivative beyond the cutoff appears on the
right. With the multiplication estimates this bounds the part of the pressure that comes from
$Z(e) + r^a$ by $P^c ( X_m + X_m^2 + R_k )$
[(3.52), p. 26](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=26).

*The loss of one derivative.* One kind of term cannot be closed in $X_m$. The transport
$b \cdot \nabla e$ contains a derivative of $e$, and so does the part
$\mathsf{p}_1 = - \mathcal{T} ( b \cdot \nabla e )$ of the pressure. When $l \ge 1$ derivatives of a word
of length $n = j + l$ fall on $b$, the term contains $|b|_{l, s} \, |e|_{j + 1, s}$: the unknown
carries $j + 1$ derivatives, one more than the $j$ derivatives of the word that fell on it. The ratio of weights is now

$$
\frac{w_{j + l} \binom{j + l}{l}}{w_l \, (j + 1) \, w_{j + 1}} = \rho^{-1} \, \frac{j + 1}{\binom{j + l}{l}} \le \rho^{-1} ,
$$

so these terms add up to at most
$\rho^{-1} \big( \sum_l w_l |b|_{l, s} \big) \big( \sum_j (j + 1) \, w_{j + 1} |e|_{j + 1, s} \big) \le P^c \rho^{-1} ( B_0 + X_m ) \, Y_m$.
The extra derivative is paid by the factor $j + 1$ in the weight, which is what $Y_m$ counts, and
again no derivative beyond the cutoff is used. Here $B_0 \le k^{-1/2}$ bounds the weighted norm of
the transport field $b^a$ of the expansion, so $B_0 + X_m$ bounds that of $b$. The pressure
$\mathsf{p}_1$ is treated in the same way, with the sum shifted by one order,
[(3.54), p. 26](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=26)

$$
\sum_{j = 0}^{m - 1} (j + 1) \, w_{j + 1} \, | \mathsf{p}_1 |_{j, s} \le P^c ( B_0 + X_m ) \, Y_m ,
$$

and contributes $P^c R_0 ( B_0 + X_m ) \, Y_m$ to the energy identity.

*The inequality.* If the radius $\rho = \rho(t)$ decreases, differentiating the weights contributes
$\sum_n w_n' E_n = (\rho' / \rho) \, Y_m$, which is at most zero. Collecting everything,
[(3.55), p. 27](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=27)

$$
X_m' \le P^c ( X_m + X_m^2 + R_k ) + \Big[ \frac{\rho'}{\rho} + P^c ( \rho^{-1} + R_0 ) ( B_0 + X_m ) \Big] Y_m .
$$

All constants are independent of the cutoff $m$.

*The radius absorbs the loss.* The bracket is the point. The sum $Y_m$ is not controlled by $X_m$,
so its coefficient must not be positive. Choose $\rho(0) = (P^c R_0)^{-1}$ and
$\rho' = - C P^c ( B_0 + \Delta_k )$ with $\Delta_k = \exp(-k^{\vartheta / 2})$. Under the bootstrap
assumption $X_m \le \Delta_k$, and since $\rho R_0 \le 1$,

$$
\frac{\rho'}{\rho} = - \frac{C P^c ( B_0 + \Delta_k )}{\rho} \le - P^c ( \rho^{-1} + R_0 ) ( B_0 + X_m ) ,
$$

so the bracket is nonpositive and the terms with one derivative too many are dropped. The
derivative that the transport loses is paid for by shrinking the radius, at a speed proportional
to the size of the transport field. That field is small. On $[0, S]$ the radius loses at most
$C P^c ( k^{-1/2} + \Delta_k ) S \le \rho(0) / 2$, by the frequency condition, so it stays positive; a
transport field of size one would use up the radius $\rho(0) = P^{-c}$ in a time $P^{-c}$. With the
bracket gone, Gronwall's inequality and $X_m(0) = 0$ give

$$
X_m(t) \le P^c S \, e^{P^c S} \, R_k < \tfrac12 \Delta_k .
$$

The last inequality is where the size of the residual is used: $\log R_k = -0.7 \, k^\vartheta \log k$
beats both $P^c S$ and $k^{\vartheta / 2}$, by the frequency condition $P^Q \le k^{\vartheta/100}$. A
continuity argument closes the bootstrap, uniformly in $m$.

## Existence, and the return to physical space

To have a solution to which the estimate applies, the paper adds an artificial viscosity
$\nu \Delta_{y, \theta} e$, which commutes with $D$ and so preserves the constraint, solves the
parabolic problem by a heat contraction, and lets $\nu \to 0$ using that no constant above depends
on $\nu$. The limit $e$ is smooth, odd under $(y, \theta) \mapsto (-y, -\theta)$, and satisfies
$\| e \|_{\rho_*} + \| e_t \|_{\rho_*} + \| \mathsf{p}_e \|_{\rho_*} \le P^c \Delta_k$ at a slightly smaller
radius $\rho_* = P^{-c}$.

Finally one restricts to the phase graph $\theta = k \, m_0 \cdot y$. The identity
$D \times \mathsf{p}_e = 0$ becomes $\nabla_y \times ( \mathsf{p}_e |_{\text{graph}} ) = 0$, so there is a scalar
$q_e(t, y)$ with $\nabla_y q_e = \kappa \, \mathsf{p}_e (t, y, k m_0 \cdot y)$, and
[(3.47), p. 25](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=25)

$$
u_{\mathrm{new}} (t, X(t, \ell y)) = u (t, X(t, \ell y)) + \ell \, [ W^a + \kappa F e ] (t, y, k m_0 \cdot y) ,
$$

with the pressure $p_{\mathrm{new}} = p + \ell^2 [ q^a + q_e ]$ at the same points, is an exact, smooth,
odd Euler solution on $[0, S]$. Since $e(0) = 0$, its initial increment is $\ell \, W^a (0, y, k m_0 \cdot y)$.
This is [§](lemmas.json#lemma-3-3).

## The Lean route

The Lean proof keeps the energy estimate and changes how the solution is produced. The two
weighted estimates displayed above are theorems with explicit constants that do not depend on the
cutoff: the shifted pressure estimate (3.54) holds with the constant $2 M C$, for a bound $M$ of
the pressure inverse at the base order and a product constant $C$, under $4 M \rho R_0 \le 1$; and
the transport commutators are bounded with the factor $C \rho^{-1}$. In both, the loss is the
function `weightedLoss`, the sum $\sum_n n \, w_n |e|_{n, 6}$ with Sobolev norms; it is at most a
fixed multiple of $Y_m$, which is the function `energyLoss`. The proof establishes the lemma at each finite Sobolev order $q \ge 6$,
where it bounds $X_m$ for the cutoffs $m \le q - 5$, and assembles the orders by uniqueness. It does not use
heat maximal regularity to justify the energy identity for the viscous solution. Instead the viscous
equation is solved one Sobolev order above the energy estimate, which is possible because the
quadratic part of the source is bounded by the lower norm of one factor; a Grönwall inequality with
a singular kernel then bounds the higher norm. And instead of a compactness argument along a
subsequence $\nu_l \to 0$, it bounds the distance between two viscous corrections by the difference
of their viscosities, so the corrections converge along every sequence.
[The differences](15-differences.md) has the theorem of the original route.

**Lean.** [`Euler.DriftGlobalInviscidGevrey.exists_inviscid_correction`](../../../Euler/Correction.lean#L184),
Lemma 3.3 at one Sobolev order;
[`Euler.AllOrderDriftCorrection.finite_exists`](../../../Euler/Correction/AllOrder/Drift/Finite.lean#L46),
the corrections at every order from one budget;
[`Euler.DriftPreservingTransport.transportPressure_shifted_drift_smooth`](../../../Euler/Correction/Drift/PreservingTransport.lean#L82),
the shifted pressure estimate (3.54);
[`Euler.DriftPreservingTransport.weightedCommutator_drift_smooth`](../../../Euler/Correction/Drift/PreservingTransport.lean#L46),
the transport commutators with the factor $\rho^{-1}$;
[`Euler.GevreyMetricEstimate.weightedLoss_le_energy`](../../../Euler/Analysis/Gevrey/Transport/Metric/Estimate.lean#L91),
the loss of these two estimates is at most a multiple of $Y_m$;
[`Euler.DriftCorrectionBootstrap.correction_mild_bootstrap`](../../../Euler/Correction/Drift/Correction/Bootstrap.lean#L315),
the bootstrap for (3.55);
[`Euler.DriftGlobalGevreyCorrection.exists_global_gevrey_correction`](../../../Euler/Correction/Drift/Global/GevreyCorrection.lean#L148),
the viscous correction on $[0, S]$;
[`Euler.CorrectionContinuation.exists_global_correction_of_truncate_bound`](../../../Euler/Correction/Limit/Continuation.lean#L66),
continuation from a bound one order lower;
[`Euler.DriftGevreyInviscidEnergyCompactness.exists_gevrey_inviscid_energy_limit`](../../../Euler/Correction/Drift/GevreyInviscidEnergyCompactness.lean#L125),
the limit $\nu \to 0$ with the energy bounds;
[`Euler.AllOrderDriftCorrection.Budget.commonPath`](../../../Euler/Correction/AllOrder/Drift/Correction.lean#L56),
the correction $e$, with
[`Euler.AllOrderDriftCorrection.Budget.commonPath_initial`](../../../Euler/Correction/AllOrder/Drift/Correction.lean#L66),
[`Euler.AllOrderDriftCorrection.Budget.commonPath_divergence`](../../../Euler/Correction/AllOrder/Drift/Correction.lean#L71),
[`Euler.AllOrderDriftCorrection.Budget.pointField_smooth`](../../../Euler/Correction/AllOrder/Drift/Correction.lean#L175)
and
[`Euler.AllOrderDriftCorrection.Budget.commonPath_odd`](../../../Euler/Correction/AllOrder/Drift/Correction.lean#L181);
[`Euler.AllOrderDriftCorrection.Budget.normalizedGraphPotential_gradient`](../../../Euler/Correction/AllOrder/Drift/Pressure/Basic.lean#L99),
the scalar pressure $q_e$ on the graph;
[`Euler.AllOrderDriftCorrection.Budget.pressureTower_reducedNorm_delta`](../../../Euler/Correction/AllOrder/Drift/Pressure/Bounds.lean#L176)
and
[`Euler.AllOrderDriftCorrection.Budget.timeDerivativeTower_reducedNorm_delta`](../../../Euler/Correction/AllOrder/Drift/Pressure/Bounds.lean#L188),
the bounds for $\mathsf{p}_e$ and $e_t$ at the radius $\rho_*$;
[`Euler.AllOrderDriftCorrection.Budget.correctedFieldTower_hasDerivAt`](../../../Euler/Correction/AllOrder/Drift/Equation.lean#L143),
$z^a + e$ solves (3.50);
[`Euler.PacketPhysicalTransform.exact_source_euler`](../../../Euler/Packets/Exact/Physical/Euler.lean#L234),
the fields (3.47) and (3.48) solve Euler's equations.

**Code.** [`Euler/Correction/`](../../../Euler/Correction),
[`Euler/Correction.lean`](../../../Euler/Correction.lean),
[`Euler/Packets/Correction/`](../../../Euler/Packets/Correction),
[`Euler/Packets/Flow/`](../../../Euler/Packets/Flow),
[`Euler/Packets/Exact/`](../../../Euler/Packets/Exact),
[`Euler/Packets/Physical/`](../../../Euler/Packets/Physical).

**Paper.** [§3.6, pp. 24–30](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=24);
[Lemma 3.3, p. 24](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=24).
