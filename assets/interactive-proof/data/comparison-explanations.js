window.proofComparisonExplanations = {
  "openai-navier-stokes": {
    "The loop of Lemma C.1": {
      "change": "The paper tunes an exponential tilt to match the shear variance. Lean takes $K_q(\\theta)=(1-q^2)/(1-2q\\cos\\theta+q^2)$ and computes the moments of this explicit weight.",
      "why": "The moments prescribe the averaged stress. The formula also gives smooth dependence on the parameter without a separate inversion argument."
    },
    "The parameters of Theorem 4.6": {
      "change": "The paper allows $0<h<1/100$. The Lean construction uses $h\\le 1/1000$, axis bias at most $1/1000$, and $h\\le\\lambda/4$.",
      "why": "These restrictions narrow the intermediate profile theorem. The breakdown result selects a profile at admissible parameters, so it does not need the full parameter range."
    },
    "The form of Theorem 4.6": {
      "change": "The paper gives six conclusions in one theorem about the profile. Lean has construction records and separate results for stress support, positivity, collars, and weighted bounds. The waves use a uniform margin for the cone in (7.1).",
      "why": "The downstream wave construction gets the stress condition it needs. Some profile properties are proved at intermediate stages, so the record is not a theorem asserting all six paper clauses about the final profile."
    },
    "The blowup of the local field": {
      "change": "The paper measures swirl along $x_\\tau=(\\sqrt{2X_{\\rm in}\\tau},0,0)$. Lean reads the axial velocity at $x=0$ as $(1-t)^{-(1/2+h)}j$, where the corrections vanish near the axis.",
      "why": "The pointwise identity gives unbounded speed directly for the assembled field. The final breakdown proof can use it without extracting a leading asymptotic term along a moving ray."
    },
    "The supports of Lemma 6.1": {
      "change": "A finite coloring and centers satisfying open conditions are chosen in the paper. Lean constructs a coloring with 2250 colors and places the centers explicitly along the first axis.",
      "why": "The waves need disjoint supports where their interactions would interfere. The explicit coloring supplies the separation directly."
    },
    "The constants of the pulse": {
      "change": "An error $O(S_*^{-1})$ with implicit constants becomes an ODE estimate with constants expressed in terms of bounds on the coefficients.",
      "why": "The cycle can consume the estimate uniformly over the allowed parameter family. The explicit bound specifies which coefficient assumptions suffice for that use."
    },
    "The charts of a state": {
      "change": "The paper argues agreement of the normalized fields across charts. The default Lean invariant records overlap equalities for the mean velocity, mean pressure, and oscillating velocity. The earlier Lean implementation carries a seven-field comparison.",
      "why": "The next cycle needs a well-defined physical field where two charts describe the same region. Making the overlap equalities part of the invariant lets Lean check they are transported by the cycle."
    },
    "The cycle": {
      "change": "Proposition 9.6 is stated for the constructed fields with loss $\\kappa_s=10^{-5}$. Lean proves a cycle for general states at order $\\sigma\\ge 1/5$, with parameter $\\kappa\\le 1/200$, then checks its hypotheses for the candidate.",
      "why": "The generic cycle can be iterated once the construction supplies the estimates. A numerical bound in the generic statement is separate from the loss chosen for a concrete run."
    },
    "The limits of the force at time one": {
      "change": "The paper proves uniform limits of $\\partial_x^\\alpha\\partial_t^j f$ on $\\mathbb R^3$ using a three-region argument. Lean cuts each term and obtains the derivative limits in a periodic auxiliary model before extending the cut fields by zero.",
      "why": "The derivative limits are the data for extending the force smoothly past $t=1$. Compact support permits the auxiliary periodic estimates to be transferred back to the whole space."
    },
    "The support of the force": {
      "change": "The paper places the support in $K\\times[0,2]$ and the force vanishes near zero. Lean uses a time cutoff equal to one on $[3/8,1]$ and supported in $[1/16,21/16]$, with the space support in $2K$.",
      "why": "The cutoff is one through the relevant late-time evolution and the force still has compact support. This supplies the derivative decay needed in the whole-space statement."
    },
    "The energy": {
      "change": "The paper uses (10.13), which includes the time integral of viscous dissipation. The main Lean path reads a uniform bound for $\\|u(t)\\|_2^2$ from the energy identity and an integrating factor.",
      "why": "Uniform energy control is the input needed by the comparison with a putative global solution. The stronger dissipation inequality is also formalized separately."
    },
    "The pressure of Lemma 10.5": {
      "change": "The paper represents the pressure difference by $\\pi_* = \\sum_{i,j}R_iR_jg_{ij}$. Lean pairs $g_{ij}$ against $R_iR_j$ of test functions and obtains the spatial kernel estimate from the heat semigroup.",
      "why": "The relative energy estimate must bound the pressure flux as the spatial cutoff expands. The pairing and kernel bound supply that control in the formal comparison."
    },
    "Lemma 10.5, the statement": {
      "change": "The paper compares its constructed flow with a competitor from rest. Lean compares a compactly supported smooth flow with a bounded-energy smooth competitor with the same datum, allowing data beyond zero.",
      "why": "The uniqueness argument depends on equality of the data and the comparison estimates. This form exposes those hypotheses and can be applied to the chosen candidate."
    },
    "The compressed flow": {
      "change": "The paper passes from the compressed fields to the lattice sum directly. Lean first checks the compressed whole-space candidate, then extends velocity and pressure by zero from time one for the periodization construction.",
      "why": "The intermediate check separates the support, scaling and blowup obligations. Keeping the translated supports disjoint lets the nonlinear term descend to the torus on the interval of the candidate solution."
    },
    "Uniqueness on the torus": {
      "change": "The paper estimates the difference at viscosity $\\nu$. Lean proves the comparison at viscosity one and transfers it by a time and amplitude change.",
      "why": "One normalized comparison theorem covers all $\\nu>0$. The scaling sends both candidates to the same viscosity and preserves their matching data and force."
    },
    "The Clay statements": {
      "change": "Theorem 1.1 and Corollary 10.6 imply the forced alternatives (C) and (D). Both Lean adapters use $u_0=0$ and the force at the same prescribed viscosity. For (C), Lean excludes a global smooth velocity–pressure pair with $u(t)\\in L^2$ and $\\sup_{t\\ge0}\\int |u(x,t)|^2\\,dx<\\infty$. For (D), it excludes a global smooth pair with $u(x+e_j,t)=u(x,t)$ and $p(x+e_j,t)=p(x,t)$, with pressure periodicity from the errata.",
      "why": "Compact support gives (C)'s rapid derivative decay in space and time. The periodic construction gives (D)'s spatial periodicity and rapid time decay, with no whole-space energy requirement. The adapters turn each hypothetical Clay solution into a competitor already ruled out by the paper theorem.",
      "label": "Paper-to-Clay bridge for (C) and (D)",
      "bridge": true,
      "links": [
        [
          "Fefferman’s Clay statement and errata",
          "https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf"
        ],
        [
          "OpenAI paper, Theorem 1.1 and Corollary 10.6",
          "https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf"
        ],
        [
          "Lean statements for (C) and (D)",
          "https://github.com/lean-dojo/BlowupZoo/blob/main/NavierStokes/Comparator/Solution.lean#L45-L63"
        ]
      ]
    }
  },
  "openai-euler": {
    "The label bound (3.15) and (3.16)": {
      "change": "The paper sums time suprema over label words with $X-\\mathrm{id}$, $X_t$, and $X_{tt}$ in one norm. Lean bounds the sum at each time separately for the three fields. On paper, counting the $3^n$ words of length $n$ and the three fields gives the original estimate with $3K$.",
      "why": "A packet stage consumes the parent estimate and returns the child estimate in this separated form. The three field bounds track exactly what the next stage uses."
    },
    "The shifts of Lemma 3.2": {
      "change": "The paper permits ten shifts per inverse to absorb constants. Lean spends two to four shifts and retains explicit amplitude factors in a fixed budget.",
      "why": "The expansion keeps its required shifts while accounting for amplitude loss separately. A spare shift can absorb those amplitudes where the expansion needs it."
    },
    "Lemma 3.3, existence of the viscous correction": {
      "change": "The paper adds spatial regularity using heat maximal regularity in $L^2_t$ and passes to $\\nu\\to0$ along a subsequence. Lean solves one Sobolev order higher and shows the viscous corrections are Cauchy in $\\nu$.",
      "why": "The higher-order bound justifies the energy identity, and the Cauchy estimate supplies a limit at each finite order. Uniqueness identifies those limits across orders."
    },
    "The curl formula (3.18)": {
      "change": "The paper writes the initial oscillatory increment as a curl when $t_0=0$ and $L=0$. The Lean iteration uses the support bounds (3.17) and zero mean increment.",
      "why": "The curl representation is outside the formal statement used by the iteration. The proof tracks the particular properties consumed by later packets."
    },
    "The scalar estimates of §4.4 and §4.5": {
      "change": "The paper splits growth at $x=1$, uses a reciprocal variable beyond it, and controls the relative propagator by reduction of order. Lean uses $w_{\\theta\\theta}=\\kappa w$ with $2\\le\\kappa\\le2+\\beta/2$ and a maximum-norm estimate for the forced equation.",
      "why": "A single bounded clock and Sturm comparison control the growing mode and forced error over the same interval. These are the estimates used by the amplification stage."
    },
    "The smallness condition of Proposition 4.1": {
      "change": "The paper assumes $e_*\\Theta^{60}\\le x_{\\rm prev}^{-10}$ and an overrun of at most $\\Theta^{-60}$. Lean checks $10^6 K e\\Theta^{40}\\le1$, with $b_0=1/4$ and an interval extending at most one clock unit past the target.",
      "why": "The two estimates use different budgets. The explicit coefficients and time range state the conditions the Lean scale-selection lemma must supply."
    },
    "The choice of scales": {
      "change": "The paper chooses $D_0,D_k,J,x_0$ in order. Lean proves existence of a scale record containing the inequalities each stage needs.",
      "why": "The iteration consumes inequalities about the scales. This records them as hypotheses of later stages without needing to evaluate a huge concrete sequence."
    },
    "The base flow and T_* > 0": {
      "label": "The base flow and $T_*>0$",
      "change": "The paper gets the base flow and $T_*>0$ from local existence. Lean obtains the base by rescaling the small-data correction theorem and gets a positive lifespan from a common interval for the stage limit.",
      "why": "The base and later packets are then constructed in compatible solution classes. A common interval supplies the solution from which the maximal lifespan starts."
    },
    "Non-persistence": {
      "change": "The paper excludes $T_*>T_\\infty$ by comparing on $[0,t_j]$. Lean first excludes persistence on $[0,S_{\\rm base}]$ and also obtains $T_*\\le S_{j-1}$ on the individual stage horizons.",
      "why": "The stage bounds are available for the final theorem, which needs an upper bound on the lifespan and control on the horizons used by the comparison."
    },
    "The step at the end time": {
      "change": "The paper restarts before $T_*$ using a uniform local time. Lean constructs a flow on $[0,T_*]$ as a limit of $c\\,u(ct,x)$ and restarts at the endpoint itself.",
      "why": "The gradient integral bound now supplies an actual endpoint datum in the stated space. Local existence at that datum gives the desired extension."
    },
    "Local existence": {
      "change": "The paper uses frequency truncations $|\\xi|\\le N$. Lean uses smoothing operators that preserve divergence-free fields.",
      "why": "Preserving incompressibility at every regularization step makes the energy bounds and passage to the local solution compatible with the projected Euler equation."
    },
    "The logarithmic bound (6.7)": {
      "change": "The paper splits the Biot–Savart kernel into three spatial regions. Lean splits the heat-semigroup representation in time to obtain the logarithmic estimate.",
      "why": "This estimate links the vorticity bound to velocity-gradient control in the continuation argument. The heat representation provides the small- and large-scale estimates in the formal library."
    },
    "The statement": {
      "change": "The paper states Theorem 1.1 for the maximal smooth solution. Lean separates the finite Sobolev lifespan and unbounded $C^1$ behavior from the exclusion of a global solution in the wider class.",
      "why": "The finite lifespan is a claim in a specific Sobolev class. The wider exclusion needs the later comparison argument and is independently visible in the formal statement."
    },
    "Lemma 3.2, both inverses": {
      "change": "The paper estimates forms containing the pressure Hessian $H$ using Gevrey bounds on $F,F_t,F_{tt},M,H$. Lean substitutes $F_{tt}=-HF$ and integrates by parts in time so only Gevrey bounds for $F,F_t$ enter the estimates.",
      "why": "The Jacobi identity removes the expensive Hessian derivative estimates from these inverses. The separate pointwise upper bound $H\\le K_+ I$ still supplies coercivity."
    }
  },
  "de-gregorio": {
    "The profile": {
      "change": "The paper bounds the double-precision spline made by its scripts. Lean uses the same published samples, replays the 30 smoothing sweeps with binary64 rounding, and solves the spline system on $x_i=i/800$ exactly. Stored rational slopes are within $5/2^{55}$ of that solution.",
      "why": "Every later estimate is about this exact reconstruction $f_0$. The slope bound relates the stored data to $f_0$, and no identification with the authors’ computed spline is needed."
    },
    "Signs of the profile and of the weights": {
      "change": "The paper uses signs of the computed profile and weights. Lean proves the panelwise signs with Bernstein coefficients.",
      "why": "Bernstein basis polynomials are nonnegative on a panel. A coefficient certificate therefore proves the sign between knots, where it is needed for the weighted energy."
    },
    "The class of perturbations": {
      "change": "The paper uses the normalized origin behavior, including $\\omega_x(0)=0$. Lean derives $q=O(x^2)$ and $q_x=O(x)$ from the conserved slope and proves the endpoint terms at $0$ and $10$ vanish.",
      "why": "The linear estimate is obtained by integrating by parts with singular weights. These endpoint estimates justify both the integrals and the discarded boundary terms in the formal solution class."
    },
    "The initial datum": {
      "change": "The paper asserts the existence of a suitable perturbation. Lean flattens the reference profile near $\\pm 10$ and mollifies away from the origin.",
      "why": "This gives an actual smooth compactly supported initial datum while preserving the origin normalization and the small initial energy needed to enter the bootstrap."
    },
    "The velocity of the profile": {
      "change": "The paper uses closed formulas within eight mesh intervals and Gauss quadrature farther away. Lean integrates the spline panels in closed form and evaluates midpoint sums by integer convolution with log-integral enclosures. The total rounding bound is below $10^{-15}$.",
      "why": "The same treatment applies to every panel. This supplies uniform enclosures of the velocity inputs to the residual estimates, including interactions near the singular kernel."
    },
    "The integrals": {
      "change": "The paper uses a fine grid with mesh $2.5\\cdot10^{-5}$. Lean bounds the matrix integrands by panel or cell ranges, with 1026 cells for the derivative matrix, and uses midpoint values with proved remainders in the residual integrals.",
      "why": "The finite sums then bound the continuous integrals. The endpoint collars and quadrature remainders enter as explicit terms in the certified budget."
    },
    "The residual in the energy inequality": {
      "change": "The paper balances the residual with Young's inequality using $\\rho_1,\\rho_2,\\tau$. Lean bounds its entire pairing by $\\varepsilon E$ with weighted Cauchy–Schwarz.",
      "why": "A single norm bound for the residual enters the scalar energy inequality. The numerical proof has to make $\\varepsilon$ small enough for that simpler inequality to close."
    },
    "The use of the damping": {
      "change": "The paper splits the damping into $-E^2/20$, $-\\langle\\omega^2,\\varphi\\rangle/10$, and $-\\mu\\langle\\omega_x^2,\\psi\\rangle/5$. Lean keeps the full $-3E^2/20$ against the cubic term and $\\varepsilon E$.",
      "why": "The damping and the uniform bounds now enter one scalar comparison. This replaces the pointwise balancing of separate weights in the paper's bootstrap."
    },
    "The nonlinear constants": {
      "change": "The paper keeps the $x$-dependent $Z_i$ with Young parameter 10. Lean uses Young parameter 18 and $Z_1\\le100$, $Z_2\\le63$, $Z_3\\le37$, with $\\gamma_1\\le3.301$ and $\\gamma_2\\le6.621$.",
      "why": "Uniform constants make the bootstrap a numerical inequality in $E$. They lose some pointwise precision, so the residual certificate has to leave sufficient slack."
    },
    "The closing of the bootstrap": {
      "change": "The paper checks three inequalities at $E=E_*$, two depending on $x$. Lean uses $\\varepsilon^2\\le 29663/(12\\cdot10^{12})<2.5\\cdot10^{-9}$ to prove $E(t)^2\\le E_*^2$.",
      "why": "The strict inequality makes the energy estimate point inward at the bootstrap threshold. Together with the initial bound it keeps the rescaled trajectory in the allowed region."
    },
    "Existence of the solution": {
      "change": "The paper invokes local well-posedness and evolves while the rescaled solution stays smooth. Lean constructs the local solution by Picard iteration in $H^2$ and continues it using an $H^1$ bound.",
      "why": "The energy estimate must control a solution that exists for every rescaled time. The continuation theorem is the step that turns the a priori bound into that global rescaled solution."
    },
    "The decay of the time derivative": {
      "change": "Writing $Y=\\langle\\omega_t^2,\\varphi\\rangle$, the paper uses $Y'/2\\le-0.15Y$. The Lean estimate corresponds to $Y'/2\\le-Y/250$ and is stated as $Y(t)\\le Y(a)e^{-(t-a)/125}$.",
      "why": "The slower positive rate still gives an integrable norm of the time derivative and exponential convergence to a steady profile."
    },
    "The convergence": {
      "change": "The paper has convergence in $L^2(\\varphi)$ and weak convergence of derivatives on a subsequence. Lean also obtains $L^2(\\mathbb R)$ and pointwise convergence, weak convergence of derivatives along the whole time variable, and the steady equation almost everywhere.",
      "why": "The convergent velocity and vorticity terms must pass to the rescaled steady equation. The stated topologies tell the reader exactly which limit identities Lean provides."
    },
    "The limit is not zero": {
      "change": "The paper uses proximity to the reference profile. Lean proves the explicit witness $\\Omega(1/800)\\le-1/1000$.",
      "why": "A nonzero limit is part of the self-similar blowup conclusion. The bound at one spline knot shows directly that the limiting profile cannot be identically zero."
    },
    "The order of the construction": {
      "change": "The paper starts with a physical solution and rescales it. Lean constructs the rescaled solution first and then reconstructs the physical solution.",
      "why": "The global rescaled existence theorem and the bound on the physical clock give a physical solution up to a finite endpoint. This makes the passage from the bounded rescaled profile to singular physical time an explicit construction."
    },
    "The norm of the convergence": {
      "change": "The paper's definition asks for a weighted $L^2$ limit and its proof uses (4.6). Lean gives an $L^2(\\mathbb R)$ limit, a weighted $L^2(\\varphi)$ difference on $(0,10)$, and a statement with weight $1+x^{-4}$.",
      "why": "These are the specific norms in which the asymptotic profile is certified. Stating them prevents reading the result as convergence in an arbitrary weight."
    },
    "Uniqueness, smoothness, the form (1.5), Remarks 1.3 and 1.4": {
      "change": "The paper gives local smoothness and discusses the self-similar form and further conclusions. The library proves uniqueness in its normalized classical solution class and convergence to the form (1.5) in separate results outside the displayed theorem's dependency closure.",
      "why": "The proof graph shows the declarations each displayed theorem uses. A separately formalized conclusion belongs to its own theorem and should not be inferred from the closure of the main declaration alone."
    },
    "The quadratic form of rank at most six": {
      "change": "The paper picks coordinates in a five-dimensional span. Lean bounds the operator directly by $|\\langle Tv,v\\rangle|\\le (\\operatorname{tr}T^4)^{1/4}\\|v\\|^2$ on the relevant finite-dimensional span and computes the trace from the six vectors' inner products.",
      "why": "The certificate only needs the Gram data. The operator estimate avoids a separate rank or linear-independence calculation for the numerically defined vectors."
    },
    "The comparison function of the derivative estimate": {
      "change": "The paper checks monotonicity at grid nodes and estimates interpolation error. Lean proves $(u_0''\\psi)'\\ge0$ inside each of 7200 panels of $[1/2,19/2]$ and checks the remainder panel by panel.",
      "why": "The energy inequality needs the comparison on each whole panel. The derivative-sign certificate supplies that directly, with no inference from sampled values alone."
    },
    "The method of verification": {
      "change": "The paper runs MATLAB/INTLAB floating-point interval computations. Lean evaluates integer and rational certificate inequalities in the kernel. Binary64 rounding appears when defining the input data.",
      "why": "This gives the analytic proof a theorem for each numerical bound, with the input reconstruction, enclosures, and remainders accounted for in Lean."
    },
    "The identities for the Hilbert transform": {
      "change": "The paper starts from the Tricomi identity on rapidly decaying smooth functions and extends by approximation. Lean uses $L^2$ skew-adjointness and the commutator with multiplication by $x$, in the compactly supported Lipschitz class needed here.",
      "why": "The arguments justify the weighted identities in the regularity class actually used in the energy proof. No extra smoothness of the spline is required for those applications."
    }
  },
  "hou-luo": {
    "The velocity": {
      "change": "The paper starts with the periodic principal-value formula for $H$. Lean defines the potential (4.1) and proves $u_x=H\\omega$ by Fourier coefficients, with the $L^2$ bounds.",
      "why": "The energy and uniqueness arguments require the derivative relation and the norm estimates. The principal-value representation is outside this proof's formal scope."
    },
    "The class of solutions": {
      "change": "The paper excludes smooth global solutions. Lean works on closed time slabs with $\\omega\\in C^1$ and $\\theta\\in C^2$.",
      "why": "Smooth solutions lie in that class. The formal lifespan bound therefore applies also to solutions with the stated weaker regularity."
    },
    "Symmetry and signs": {
      "change": "The paper invokes preservation by transport. Lean estimates the differences $\\omega_1-\\omega_2$ and $\\partial_x(\\theta_1-\\theta_2)$ for uniqueness, uses reflection for symmetry, and proves the signs by a minimum principle on the half period.",
      "why": "The sign and symmetry restrictions are used in the velocity and functional inequalities. Lean has to carry them from the initial data to each time on the slab."
    },
    "The normalization of θ": {
      "change": "The paper assumes $\\theta_0(0)=0$ after a constant shift. Lean defines the functionals using $\\theta(x,t)-\\theta(0,t)$ and proves $\\theta(0,t)$ is constant in time.",
      "why": "The same estimates then apply to every admissible datum without an extra normalization hypothesis. Subtracting a spatial constant leaves the derivative terms in the model unchanged."
    },
    "Lemma 4.1": {
      "change": "The paper bounds the two-variable kernel $K(x,y)$ with logarithmic series. Lean reduces to a one-variable kernel and uses $2s\\le\\log((1+s)/(1-s))\\le2s/(1-s^2)$ for $0<s<1$.",
      "why": "The elementary inequalities give the sign and comparison estimates used for the periodic velocity. Lean states the representation in the open half period for continuous vorticity."
    },
    "Lemma 4.2": {
      "change": "The paper splits the periodic integral at $a$ and symmetrizes a double integral. Lean changes coordinates to $\\xi=\\log\\tan(\\mu x)$, uses a convolution, and obtains the sign by integrating a correlation inequality.",
      "why": "One bound for nonnegative, nondecreasing bounded weights covers both (4.5) and (4.8). This supplies the sign needed in the functional inequality without differentiating the periodic kernel in that proof."
    },
    "Differentiating I and J": {
      "change": "The paper differentiates the functionals directly for smooth solutions. Lean uses Jordan's inequality for an integrable bound and dominated convergence to differentiate on the half period.",
      "why": "The weighted integrals can be singular at an endpoint. The domination proof justifies differentiation at the regularity used in the formal lifespan theorem."
    },
    "The scalar step": {
      "change": "The paper compares from $I'\\ge c_0\\int_0^t I(s)^2\\,ds$. Lean retains $I'\\ge J$, $J'\\ge cI^2$, $J(0)\\ge0$ and uses the cubic energy and an arctangent clock to obtain $T<\\pi L/\\sqrt{2I_0}$.",
      "why": "The coupled inequalities yield a finite bound for the length of any admissible closed slab. The explicit clock gives a reusable comparison theorem."
    },
    "The conclusion": {
      "change": "The paper argues against a smooth global solution using a continuation criterion and a bound involving $\\int\\|u_x\\|_\\infty$. Lean assumes a solution on $[0,T]$ and rules out $T\\ge\\pi L/\\sqrt{2I_0}$.",
      "why": "This proves a lifespan obstruction in the specified class. It does not identify a norm that diverges at the endpoint of an existing maximal solution."
    },
    "The data": {
      "change": "The paper specifies a smooth class by symmetry and signs. Lean applies the bound to admissible $C^1\\times C^2$ data and supplies $\\omega_0=A\\sin(2\\mu x)$, $\\theta_0=B(1-\\cos(2\\mu x))$, with $I_0=BL/\\pi$.",
      "why": "The explicit example witnesses admissibility and gives a concrete positive $I_0$. The theorem then rules out long solutions for those data."
    }
  },
  "hou-wang-yang": {
    "The splitting of the linearized flow": {
      "change": "The paper splits the generator $L_{\\tilde U}$ using a projection for each unstable eigenvalue. Lean makes one Riesz projection for the time-one map $S(1)$ on the circle $|z|=e^\\eta$.",
      "why": "The free time-one map is a contraction and the perturbation is compact. These facts give the growth bounds for the correction argument from a single real growing mode."
    },
    "The unstable data": {
      "change": "The paper allows small data in all unstable directions at similarity time zero ($t=1$). Lean takes $s c_0 e$ for one growing eigenvector $e$ and $0\\le s\\le1$.",
      "why": "One parameter gives infinitely many distinct solutions with the same initial trace."
    },
    "The localized datum": {
      "change": "The paper uses a Bogovskiĭ correction. With $\\nabla\\chi_R=k_Rx$, Lean sets $u_{\\mathrm{loc}}=\\chi_Ra+k_R(|x|^2a-\\langle a,x\\rangle x)$. The remainder has $\\|a-u_{\\mathrm{loc}}\\|_{L^4}=C_A R^{-1/4}$.",
      "why": "The added term cancels the divergence of the cutoff. The exact scaling of the remainder makes the far-field terms small by choosing $R$ large."
    },
    "The fixed point for the correction": {
      "change": "In place of a unit ball with an $R$-dependent norm, Lean uses $\\sup_{\\tau\\le0} e^{-\\eta\\tau}\\|U_{\\mathrm{cor}}(\\tau)\\|_{H^3}\\le\\rho$ with $\\rho$ independent of $R$.",
      "why": "A large cutoff radius controls the tail. A small unstable amplitude controls the growing mode. The weighted estimate makes the correction vanish toward the initial time in similarity variables."
    },
    "Regularity of the correction": {
      "change": "The paper gains half derivatives in similarity variables. Lean gains a full derivative by solving the forward linear equation with frozen coefficients one order higher and identifying that solution by uniqueness.",
      "why": "Iteration gives arbitrary spatial regularity. The equation then gives time regularity in physical variables for $t>0$."
    },
    "The energy inequalities": {
      "change": "The paper invokes the smooth-solution argument it cites. Lean proves the global energy identity and the local identity tested against compactly supported functions, and passes to the initial trace where needed.",
      "why": "The global inequality gives the Leray–Hopf energy condition. The local inequality with the constructed pressure gives suitability."
    },
    "The candidate": {
      "change": "The paper's $300\\times150$ profile ($301\\times150$ for $u_\\theta$) is replaced by a $1200\\times150$ profile obtained by refinement and a Gauss–Newton step. The compensation field $Q$ is retained.",
      "why": "The residual bounds and finite-rank fields have to be certified for the profile actually used. Its far field supplies the datum shared by the nonunique solutions."
    },
    "Integrals": {
      "change": "The paper uses a composite seven-point rule with an eighth-derivative bound. Lean integrates the trigonometric expressions exactly and uses angular formulas with a $32$-node radial rule and a $64$th-derivative bound for the ball.",
      "why": "These are two distinct integration problems. The formulas and remainder bounds control the residual norms and matrix entries needed by the proof."
    },
    "The constants": {
      "change": "Lean recomputes the bounds for the refined profile and its fields in the physical Lebesgue norms $L^p(\\mathbb R^3)$. The corresponding constants in the paper refer to its own candidate.",
      "why": "The coercivity and correction estimates need bounds for the exact functions in the verified calculation."
    },
    "Positivity of Q": {
      "change": "The paper uses $Q\\succeq0$ from its Fejér construction. Lean proves $Q+\\tfrac{1}{5000} I\\succeq0$ directly from the coefficients, and carries the shift through the capture estimate.",
      "why": "The small negative allowance is paid for in the coercivity estimate, so the proof can use the coefficient data to certify the bound."
    },
    "Pointwise bounds": {
      "change": "Lean checks vertex values in integer arithmetic and bounds the interpolation error by second-derivative bounds from coefficient moments. The paper uses Bernstein bounds on the grid and interpolation.",
      "why": "The second-derivative estimates extend the bounds off the grid. For the compensation field a second chart covers infinity."
    },
    "The modes of the ball": {
      "change": "Lean uses the same separated eigenmodes, proves completeness via vector harmonics, and isolates roots below $100$ by certified signs for each relevant degree. The paper isolates the roots using two conditions in its root lemma.",
      "why": "The capture estimate requires knowing which eigenmodes lie in the low part of the spectrum and controlling the complement."
    },
    "The captured modes": {
      "change": "The paper uses numerical eigenvalues near a $0.46$ threshold to select its modes. Lean recomputes $19$ even and $25$ odd directions in the same basis and checks four matrix inequalities for the resulting arrays.",
      "why": "The inequalities give the needed finite-rank estimate even though the stored vectors came from a numerical eigensolver."
    },
    "The capture constants": {
      "change": "The denominator in $M_1=K_5+K_6/(1-\\varepsilon_4)^2$ becomes $1-\\varepsilon_4^2$. Lean uses $M_2=\\eta_2 M_1+\\varepsilon_3 p_0/(1-\\varepsilon_3)$ and subtracts $K_7$ separately. The $LDL^{\\mathsf T}$ residual and rational perturbation bound certify $K_6$.",
      "why": "These bounds control what the finite-rank operator misses. The remaining coercivity must be positive for the profile correction."
    },
    "The finite-rank fields": {
      "change": "The paper estimates the projected residuals of fields for its candidate. Lean uses the full residuals for the refined candidate with stored pressures.",
      "why": "The pressure gradient vanishes in divergence-free tests. A bound on the full residual therefore controls the defect needed in the correction."
    },
    "The constants of the fields": {
      "change": "The paper uses $K_7=\\sqrt{\\operatorname{tr}(G_{Q^2}G_r)}$ and sums separate field bounds. Lean controls the combined maps through operator bounds on the Gram matrices of the $q_j$ and of the residuals, and also bounds $U_2$ pointwise.",
      "why": "The terms occur as linear combinations of the stored fields. Bounding these maps gives the norm estimates used for the correction."
    },
    "The radii": {
      "change": "The paper chooses a smaller quadratic root. Lean sets $r_0=3.32\\cdot10^{-5}$ and $r_1=1.07\\cdot10^{-5}$, and checks $\\varepsilon_U+M_3r_0^2\\le ar_0$ and $ar_0^2\\le4br_1^2$.",
      "why": "The two inequalities keep both the velocity and gradient inside the fixed-point set on every ball. The same radii survive the limit to the whole space."
    },
    "The symmetry": {
      "change": "The paper writes the analysis on all divergence-free fields and uses symmetry for the computation. Lean constructs the fixed point in the even sector and averages a general test field into that sector.",
      "why": "Symmetry reduces the construction. Averaging recovers the equation against every divergence-free test field."
    },
    "Schauder's theorem": {
      "change": "The paper applies Schauder's fixed-point theorem. Lean derives the compact-map statement from finite-dimensional Brouwer fixed points and a limit.",
      "why": "This supplies the fixed point on each ball, where the profile proof needs an existence theorem for a compact map."
    },
    "The limit of the nonlinear term": {
      "change": "The paper passes to the limit in a product with one strong and one weak factor. Lean integrates by parts to write $-\\int (u\\otimes u):\\nabla\\varphi$ and uses local strong $L^2$ convergence.",
      "why": "With the derivative on the test function, the quadratic term converges using only the strong local bound on velocity."
    },
    "The decay of the profile": {
      "change": "The paper proves pointwise asymptotics and an $O(|\\xi|^{-3/2})$ near-field bound. Lean proves that the near field is in $L^2$, that the profile and its derivatives lie in $L^4$ and tend to zero, and that positive-order derivatives lie in $L^2$.",
      "why": "These are the hypotheses the instability-to-nonuniqueness theorem consumes. The sharper pointwise rates are additional conclusions of the paper."
    },
    "The smoothness of the profile": {
      "change": "The paper uses mollified energy estimates and a Poisson construction of the far field. Lean bootstraps the linear self-similar Stokes system one integer order at a time and uses a local formula for the far field.",
      "why": "The bootstrap upgrades the weak fixed point to the smooth exact profile required to define its linearized flow."
    },
    "The pressure": {
      "change": "Both proofs use $p=\\sum_{i,j} R_iR_j(\\tilde U_i\\tilde U_j)$. Lean identifies it as the pressure by ruling out a harmonic defect with Liouville's theorem.",
      "why": "This recovers the pointwise momentum equation with pressure from the equation tested against divergence-free fields."
    },
    "The eigenvalue": {
      "change": "The paper finds a corrected eigenpair near its numerical one with $|\\lambda-\\bar\\lambda|\\le0.0045$. Lean proves existence of a real positive eigenvalue using opposite signs of a $25\\times25$ determinant, and separately locates an eigenvalue in $(0.105,0.12)$.",
      "why": "One real growing mode starts the family of solutions. An approximation bound on its eigenvector is unnecessary for this argument."
    },
    "The arithmetic": {
      "change": "The paper encloses floating-point roundoff with interval arithmetic. Lean checks the supplied inequalities in exact integer and rational arithmetic.",
      "why": "Programs can propose coefficient tables and factors. The verified inequalities are the inputs to the analytic proof."
    }
  },
  "alpoge-buckmaster-navier-stokes": {
    "The conclusion": {
      "change": "Theorem 1.1 gives, for viscosity one, solutions that are smooth before a finite time and blow up there, with the rate $(T-t)^{-1/4}$ and convergence to the profile in self-similar variables. Lean states, for every viscosity, a datum from which no smooth solution exists for all time: of bounded energy in the whole space, with periodic velocity on the torus.",
      "why": "Nonexistence for all time is what the alternatives (C) and (D) ask. The Lean proof uses the convergence to the profile to exclude a continuation. Its statements name no solution, no blowup time and no rate, so in this they say less than Theorem 1.1."
    },
    "What Theorem 1.1 asks of the profile": {
      "change": "The paper asks the bounds (1.3) for $W$ and $\\nabla W$, and gets higher derivatives by an interior estimate. Lean asks bounds for $W$, $\\nabla W$, $\\nabla^2 W$ and $\\nabla q$.",
      "why": "The two additional bounds are used to show that differences of time slices are square integrable. The library proves all four for the profile that comes from a weak profile, so the chain from a certificate proves them on the way. It does not prove them for a profile of the paper."
    },
    "From the blowup to nonexistence": {
      "change": "The paper does not write this step out. Lean proves the scaling in the viscosity, uniqueness among smooth solutions of bounded energy when one of the two has bounded velocity and gradient, and on the torus the change of frame with uniqueness of mild solutions.",
      "why": "The Lean conclusion is the absence of a global smooth solution for every viscosity. So the passage from one solution that breaks down to all solutions from the same datum has to be a theorem."
    },
    "The setting": {
      "change": "The paper works in the space $X$ of fields in $L^6$ with gradient in $L^2$, with the bilinear term by estimates of Kato. Lean works in a Hilbert space on the Fourier side, gets the bilinear term by duality from a trilinear estimate, and states the properties it needs once, as a structure with a dilation.",
      "why": "The transfer theorem is proved once, for every instance of the structure. The space of divergence-free fields with square integrable gradient is then shown to be an instance."
    },
    "The profile as a mild solution": {
      "change": "Both pass through the weak identity. The paper cites a lemma that rests on a theorem of Dubois. Lean proves the passage from a weak to a mild solution in the library.",
      "why": "The integral equation in self-similar variables is the form in which the profile enters the transfer theorem."
    },
    "The linearized equation": {
      "change": "The paper treats whole periods by a contraction in a weighted norm (Lemma 3.4), takes the essential spectrum from the literature and fixes $\\kappa\\in(0,\\tfrac14)$ with $\\lambda^\\kappa=\\Theta$. Lean cuts each period into $k$ short steps, inverts the linearization on each by a Neumann series, and uses the spectral dichotomy for some $\\kappa>0$. The dichotomy is a theorem of the library PDEAtlas, proved there from the resolvent.",
      "why": "The spectral result is checked by Lean and not taken from the literature. The two ranges of $\\kappa$ state the same thing: a bound with one exponent holds with every smaller one."
    },
    "Stability in finite codimension": {
      "change": "Proposition 2.1 gives a fixed space $E$ of finite dimension and a number $\\varepsilon_0$: every datum within $\\varepsilon_0$ of the profile, after the addition of an element of $E$, gives a solution with the bounds (2.5), with the same constants. The Lean transfer theorem gives one datum in each dense subspace, as close to the orbit as one likes, with constants that may depend on it.",
      "why": "The breakdown theorems need one smooth datum of compact support, and a dense subspace of test fields supplies it. The correction for every small change of the datum is constructed inside the Lean proof. The statement does not keep it and names no space $E$, so it says less than Proposition 2.1."
    },
    "The datum in the whole space": {
      "change": "The paper cuts the profile off at a large radius through a vector potential (Lemma 5.1). Lean uses no cutoff: the embedded test fields are dense in $X$, and the transfer theorem gives a datum among them.",
      "why": "A test field is smooth, compactly supported and divergence-free, which is what the conclusion asks of the datum."
    },
    "The mild solution is smooth": {
      "change": "The paper uses Lemma 2.3, from the local theory in $H^1$ of Tao. Lean builds a local theory on the Fourier side in weighted $L^2$ spaces: existence, an a priori bound from the norm of $X$, continuation and persistence of regularity.",
      "why": "Uniqueness in the whole space compares smooth solutions of bounded energy. So the solution of the integral equation has to be shown smooth, of bounded energy and with bounded velocity and gradient up to every time before one."
    },
    "The contradiction": {
      "change": "The paper concludes from the bounds (1.6): the norm of the gradient grows like $(1-t)^{-1/4}$. Lean argues that a field which is continuous up to the time one cannot converge to a nonzero orbit in self-similar variables.",
      "why": "The argument needs the convergence and that the orbit is not zero. It needs no rate, and in the whole space Lean states no norm that is unbounded."
    },
    "The torus": {
      "change": "The paper takes a torus of large period $L$ and a dilation at the end, compares the heat flows with a bound in powers of $L$, and gets smoothness by Lemma 2.3. Lean takes period one and a small blowup time, compares the heat flows qualitatively at small scale, perturbs the right inverse of the whole space three times, and shows that the norm of the solution is unbounded.",
      "why": "A smooth periodic solution is a mild solution, and mild solutions are unique. So the unbounded norm excludes a global smooth solution with periodic velocity. Lean does not show that the constructed solution is smooth, and the argument does not need it."
    },
    "A weak profile is a profile": {
      "change": "In the paper this is Proposition 7.11, inside the proof of Theorem 7.1, for the identity as the isometry, with regularity and decay theorems from the literature. In Lean it is a separate theorem for every isometry: Picard's iteration with a calculus of derivatives, an integral equation for the profile, a bootstrap of weights, and the pressure by its Newtonian potential.",
      "why": "As a separate theorem it joins the certificate to the breakdown theorems, which start from a profile. It is an implication between two existence statements: it does not say that the profile equals the weak profile almost everywhere."
    },
    "The free equation": {
      "change": "The paper shows that $T_S$ is a bijection from a domain $D_S$ onto the divergence-free fields of $H$ (Proposition 7.5), with the energy identity from a lemma of Lions and Magenes. Lean defines no domain and proves no bijection: it gives a right inverse by an explicit formula with the free flow, with the same energy identity.",
      "why": "The Lean proof of the fixed point works with this right inverse. Lean proves no bijection, so no step uses one."
    },
    "The fixed point": {
      "change": "The paper applies the Schauder–Tychonoff theorem to the parameter and the quadratic term together, in a weak topology (Proposition 7.10), and has no uniqueness at a fixed parameter. Lean solves the equation by a contraction for each value of the parameter, proves that the coefficients of the force are continuous in the parameter, and applies Brouwer's theorem on a compact convex set.",
      "why": "With a unique solution at each parameter, the choice of the parameter is a problem in finitely many dimensions. Brouwer's theorem on a compact convex set is a theorem of the library PDEAtlas."
    },
    "The conclusion of Theorem 7.1": {
      "change": "The paper concludes a smooth profile with the identity as its isometry, the bounds (7.38) for its distance from the approximate profile, and the symmetries (7.39). Lean concludes that a weak profile exists.",
      "why": "The chain needs the existence of a weak profile and nothing more; the next step makes it a profile. The Lean statement records neither the closeness, nor the identity, nor the symmetries, so it says less than Theorem 7.1."
    },
    "The definition of a certificate": {
      "change": "The paper defines a certificate in Subsections 7.1 to 7.3. The Lean definition asks at least as much. The README of the package counts thirteen differences and names three. A reading for this site adds two: the weight is invariant under the symmetries, and the adjoint fields are bounded in $L^2$ of space at every time, with one constant for all parameters.",
      "why": "A stronger definition makes the Lean theorem say less: a certificate of the paper has to meet the Lean conditions before the theorem applies to it. Which Lean condition stands for which display of the paper is a reading of the two texts, which Lean does not check. The library also has an earlier definition, and Lean proves no relation between the two."
    },
    "Appendix B": {
      "change": "The paper proves Proposition B.14 except for Propositions B.1 and B.4, whose proofs it leaves to the formalization. In Lean both are theorems of the library. Lean takes the integrals in $[0,\\infty]$, of positive and negative parts apart, derives the bound for one cell from conditions on the cell, and supplies the decay constant of the certificate in the proof.",
      "why": "The cell system is the form in which the paper says that its certificate is given. So the theorem from a cell system to a certificate is the one that a check of released data would use."
    },
    "The certificate": {
      "change": "The paper reports a certificate that was computed numerically, with its conditions verified by interval arithmetic outside Lean. Their profile and its certificate have not been released yet; the paper gives the hash of the certificate. Lean has no data and no computation.",
      "why": "So the fifteen conditions can't be checked in Lean yet. Until the certificate is released and checked, the result is a claim."
    },
    "The Clay form": {
      "change": "The paper says that its result disproves the statements (A) and (B) of the problem statement and proves (C) and (D). Lean states one proposition for a viscosity $\\nu$: a datum on $\\mathbb{R}^3$ and a periodic datum from which the equations with the force zero have no solution in the sense of level 7. The proposition is a definition, which Lean does not prove. The theorems that conclude it start from a certificate, a cell system or the two breakdown statements.",
      "why": "Level 7 proves (C) and (D) with a force that is not zero, which does not give the statement with the force zero. The Lean conclusions are sufficient for the zero-force alternatives with stronger requirements: a datum of compact support, the equation asked only at positive times, and on the torus no periodic pressure. The converse is not proved, and without a checked certificate neither alternative is established.",
      "label": "Bridge to (C) and (D) with zero force, from a certificate",
      "bridge": true,
      "links": [
        [
          "Fefferman’s Clay statement and errata",
          "https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf"
        ],
        [
          "Alpöge and Buckmaster, version of 20 November 2026",
          "https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf"
        ],
        [
          "Lean statements with the force zero",
          "https://github.com/lean-dojo/BlowupZoo/blob/main/NavierStokes/Unforced/Outline.lean#L220-L271"
        ]
      ]
    },
    "Whether such a profile exists": {
      "change": "The paper recalls the results that exclude self-similar profiles and some discretely self-similar ones, and claims a certificate. Lean does not address the question.",
      "why": "A reading of the statements found no result that excludes every profile that the Lean theorems start from. That such a profile exists is not established in Lean: their profile and its certificate have not been released yet."
    },
    "Fractional dissipation": {
      "change": "The paper has no theorem on it: one sentence says that a blowup for the dissipation with the exponent $\\tfrac{501}{500}$ was produced first. The library has analogues of the chain for a fractional Laplacian.",
      "why": "These theorems start from data of their own, for the fractional equations, and the main theorems do not use them."
    }
  },
  "torus-euler": {
    "The torus and the norms": {
      "change": "The paper works with fields on $\\mathbb{T}^3$. Lean has no torus: a field is a function on $\\mathbb{R}^3$ that is invariant under the translations by $\\mathbb{Z}^3$. A supremum is an essential supremum over the cube $[-1/2, 1/2]^3$, and the time derivative is taken within $[0, T)$, so it is one-sided at $t = 0$.",
      "why": "The clauses say the same as in the paper, in another form. A periodic function on $\\mathbb{R}^3$ is a function on the torus, and for a continuous periodic field the essential supremum over the cube is the supremum. The origin of the torus becomes the lattice $\\mathbb{Z}^3$, so away from the origin means on $\\mathbb{R}^3 \\smallsetminus \\mathbb{Z}^3$."
    },
    "The maximal solution": {
      "change": "Theorem 1.1 is about the maximal classical solution of $u_0$. The Lean statement gives one smooth solution on $[0, T)$ and says that no smooth solution on a longer interval has the same velocity on $[0, T)$. Uniqueness is not a clause of it.",
      "why": "Lean does not define the solution of a datum, so the statement names a solution and excludes its continuation. The library proves uniqueness of smooth periodic solutions as a separate theorem, which the main theorem does not use. With it a corollary says that no smooth periodic solution from $u_0$ exists on a longer interval, as in the paper."
    },
    "Existence of the solution": {
      "change": "The paper takes the maximal solution $u$ of $u_0$ from the local theory, shows that the limit $w$ of the approximate solutions solves the projected equation, and identifies $w$ with $u$ by uniqueness. Lean shows that the limit is smooth on $[0, T_\\infty)$, constructs a smooth pressure of mean zero for it, and takes this pair as the solution.",
      "why": "Lean needs no local existence theorem for the Euler equations. That the solution cannot be continued follows from the blowup of the vorticity at the origin, without uniqueness."
    },
    "The integral of the vorticity": {
      "change": "Corollary 8.3 quotes the Beale–Kato–Majda criterion for the integral of the vorticity. Lean proves the divergence from the construction: for large $j$ the vorticity at the origin is at least a multiple of $\\lambda_{j - 1}^{1/8}$ between the switching times $t_j$ and $t_{j + 1}$, and this interval contributes at least a multiple of $L_j$, which tends to infinity.",
      "why": "The bounds that the induction records are enough, so the criterion does not have to be formalized. The conclusion is the same as in the paper."
    },
    "The exact wave, Lemma 2.1": {
      "change": "The paper takes a smooth $D$ and a smooth odd profile $F$ of period one with $F'(0) = 1$, and says that nonzero perpendicular data stay so at later times. Lean asks only that $D$ be differentiable on an interval and that $F$ be differentiable with a primitive. Its statement on nonzero perpendicular data holds in both directions of time.",
      "why": "Lean assumes less and proves more here, and the lemma of the paper is a special case. Lean also proves that the pair $(k, \\mathbf{a})$ exists for a continuous $D$. The main theorem uses the two wave equations and not the exact solution on $\\mathbb{R}^3$."
    },
    "The constants of the amplification": {
      "change": "The paper has a large absolute constant $C_0$ in the smallness condition and unnamed constants $C$ in Lemmas 2.3 and 2.5 and in Proposition 2.6. In Lean the conclusions hold for every natural number $C_0 \\ge N$, with an absolute $N \\ge 240$. Several constants are numbers: $120 \\, \\delta T^6$ bounds the error of the wave vector, $C$ is $252 \\, e$ in the propagator bound and $18 e^3$ in the strength bounds.",
      "why": "These are the statements of the paper with numbers in the place of some constants. The threshold $N$ and the constant and the power in the bound for the error matrix of Lemma 2.3 are only shown to exist."
    },
    "The profile, Lemma 3.1": {
      "change": "Lemma 3.1 gives $-C h \\le F_h' \\le 1$ and $\\lVert F_h \\rVert_\\infty \\le C h$ with an unnamed constant $C$. Lean proves both with $C = 1/2$, for the profile that it builds from a bump supported in $[-1/8, 1/8]$.",
      "why": "The same statement with a number in the place of the constant. The Lean profile is one explicit choice of the profile of the lemma."
    },
    "The flow and the phase": {
      "change": "The paper uses the flow $X(t, a)$ from time zero and the phase $k_* \\cdot a$ modulo one, and it extends the oscillatory profiles periodically from the label cell, where they vanish near the boundary. Lean uses a flow $X_{s, t}$ between two times and a real phase. Its profiles are functions on $[0, T] \\times \\mathbb{R}^3 \\times \\mathbb{R}$ that are invariant under $(a, s) \\mapsto (a + n, s + k_* \\cdot n)$ for $n \\in \\mathbb{Z}^3$.",
      "why": "The vector $k_*$ need not be in the lattice, so the phase modulo one is not periodic in the label. The invariance takes the place of the extension from the cell: a profile is a periodic object from the start. The mathematics is the same."
    },
    "The endpoint inverse, Theorem 4.2 and Appendix A": {
      "change": "In the paper the parent is a smooth divergence-free velocity with its flow, and the bound is an unnamed power of a sum that measures the coefficients $K$ and $\\Omega$ in $C^{1,1/2}$. In Lean the parent is a record of the coefficient fields with their equations. The coefficients are measured by the suprema of $K$, $\\Omega$ and of their first label derivatives, and the power is $1164$.",
      "why": "The record holds no velocity and no flow, so the Lean theorem covers more parents; a separate theorem builds the record from a velocity with its flow. The suprema are at most the Hölder norms, so the Lean bound implies the bound of the paper."
    },
    "The coefficients, Proposition 5.1": {
      "change": "The paper assumes that the parent has frequencies at most $2 \\mathsf{D}$ and gets $\\lvert c \\rvert_m \\le C_m \\mathsf{D}^{C (m + 1)}$ with an unnamed exponent $C$. The Lean statements assume a consequence of the frequency bound, $\\lvert D^j U \\rvert \\le R_n \\mathsf{D}^j$ for $1 \\le j \\le n$, and a separate theorem derives it. The exponents are numbers, for example $\\mathsf{D}^{16 m + 16}$ for the coefficients.",
      "why": "The two Lean theorems together give the proposition of the paper. The hypothesis shows what the estimates use: the frequency support of the parent enters only through the bounds for its derivatives."
    },
    "The expansion, Proposition 5.4 and Theorem 5.6": {
      "change": "The paper defines the profiles of the expansion level by level with its two inverses. Lean defines the recursion once, for abstract linear operators and two abstract solvers, and then applies it to the two inverses. The envelope radius is $\\mathsf{D}^{-a}$ for any $a \\ge a_0$, and the smallness condition is $L^6 \\lambda^{-1/12} \\le 1$ with $L = \\mathsf{D}^{2 a + b_0}$, where the paper has $\\mathsf{D}^C \\lambda^{-1/12} \\le 1$.",
      "why": "The algebra of the expansion is then proved once, apart from the estimates. The absolute exponents of the paper become two natural numbers $a_0 \\ge 30$ and $b_0 \\ge 32$ and the parameter $a$. The content is the same."
    },
    "The switch in Theorem 5.6 and Lemmas 5.8 to 5.10": {
      "change": "The paper states these estimates for any smooth switch $\\widetilde\\chi$ with values in $[0, 1]$ that vanishes before $t_0$, and §6.2 selects one for a later wave. The paper-facing Lean statements are for the same class of switches. The main theorems do not go through them: they prove the same bounds for the expansion that the induction selects, term by term.",
      "why": "The general statements show that Lean proves the lemmas as the paper states them. The main theorems need the selected expansion only, so its bounds are proved directly, from the same working lemmas. One of them is the bound $C \\mathsf{D}^{2 a + 74} \\lambda^{-1/4}$ for the Hessian of the leading pressure."
    },
    "The truncation, Proposition 5.11 and Lemma B.1": {
      "change": "In the paper the symbol $\\psi$ of the cutoff is radial with values in $[0, 1]$, and the proposition is about the approximate solution of the expansion. In Lean $\\psi$ is any smooth even function that is one on the unit ball and zero outside the ball of radius two, and the field is any smooth, periodic, odd, divergence-free field with a pressure and a residual. The bound of Lemma 5.9 for the pressure Hessian is a hypothesis, with an arbitrary constant.",
      "why": "Lean assumes less about the symbol and about the field, so the truncation of the paper is one case. In the last bound the Lean statement says less: the constant of Lemma 5.9 is not in it. With that lemma, which Lean proves for the expansion, it gives the bound (5.57) of the paper."
    },
    "The later wave, (6.6)": {
      "change": "The bound (6.6) for the error of the comparison has an unnamed constant $C$ in the paper. In Lean the constant is $8$.",
      "why": "The same bound with a number. From it the induction gets the smallness condition of the amplification for each later wave."
    },
    "The function $B$ and the schedule": {
      "change": "In the paper $B$ is a nondecreasing function that bounds the constants of the estimates at orders and depths up to $7 K(s)$ and satisfies (1.13). In Lean $B(s)$ is a formula: the maximum of $\\exp ( 4 K(s + 1)^3 )$ and of the sum of the absolute values of finitely many tables of constants over these orders and depths. The schedule is a list of hypotheses on sequences, with a theorem that such sequences exist.",
      "why": "The formula makes the order of the choices explicit: the estimates produce their tables of constants first, and $B$ is built from them. It is nondecreasing, satisfies (1.13) and bounds the tables. The Lean form of Lemma 1.3 needs less than the paper assumes: a positive $B$ with (1.13)."
    },
    "The induction, Theorem 7.1": {
      "change": "The paper runs an induction on $j$ that uses the four properties at the steps $j - 1$ and $j - 2$, and for $\\pi \\le \\nu \\le 4 \\pi$ it sums the changes of the first coupling over all earlier crossings. Lean runs the same induction over finite sequences of steps, so that a step may use everything before it. The constant in (7.3) is $18 e^3$, where the paper has an absolute $C \\ge 2$.",
      "why": "The bound for the first coupling needs all earlier crossings, and an induction over finite sequences has them at hand. The Lean record of a stage also holds the Poisson equation for the pressure and the identity that makes the residual a Leray projection, which the paper has by definition."
    },
    "The limit, Section 8": {
      "change": "The paper takes the limit of the sequence of Theorem 7.1. The Lean limit theorem is about any sequences of stages and waves with the properties that the argument uses: the regularity, the bounds for the velocity and the residual, the Leray identity of the residuals, the splitting of the gradient at the origin, (7.3) and (7.4), and for each later wave its amplification data, its crossing and the two smallness conditions.",
      "why": "The limit argument is then separate from the construction, and the induction applies it to the sequence that it builds. The hypotheses show what the limit uses: the pressure bound of the induction and the bounds for the flows are not among them."
    },
    "The auxiliary theorem": {
      "change": "The note extends the solution to a neighborhood of the final time away from the origin, by Seeley's extension theorem. The Lean extension is defined for all times, on $\\mathbb{R} \\times ( \\mathbb{R}^3 \\smallsetminus \\mathbb{Z}^3 )$, and is periodic; it is built from a form of Borel's lemma with parameters, a gluing along the final slice and a partition of unity. The statement also contains the two lemmas of the note for the stages of the construction.",
      "why": "The restriction of the Lean extension to a neighborhood of the final time is the extension of the note, so nothing is lost. Borel's lemma with parameters is what the Lean proof needs in the place of Seeley's theorem. The two lemmas are in the statement because it is about the construction, not only about the solution."
    },
    "The paper-facing statements": {
      "change": "The paper has its numbered results. The Lean library has a folder that states them in the form of the paper and proves them from the declarations of the proof. The two main theorems do not use this folder.",
      "why": "A reader can set a result of the paper against one Lean statement, clause by clause. The proof itself uses working statements in other forms, so the folder is a check of the reading and not a part of the proof."
    }
  }
};
