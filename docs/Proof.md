# Proof Architecture and Specification Audit

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module inventory](Modules.md) ·
[Verification](Verification.md)

This guide summarizes the mathematical proof architecture behind all 43
comparison targets in namespace `Cycles` and records how every totalized
definition, limit, eigenbasis choice, and infinite series in
[`Challenge.lean`](../Challenge.lean) is justified by concrete theorems in
[`Solution.lean`](../Solution.lean).

## 1. Conventions and specification alignment

| Mathematical object | Lean declaration | Convention and scope |
| --- | --- | --- |
| Physical period and area | `period L`, `volume L` | $`L_{\mathrm{phys}} = L + 5 \ge 5`$, $`V = L_{\mathrm{phys}}^2`$, covering all odd and even periods $\ge 5$ |
| Cooling schedule | `beta L` | $`\beta = L_{\mathrm{phys}}^3`$; arbitrary $t \ge 0$ is used in finite-box theorems |
| Chemical potential | `r`, `mu` | Open interval $1/2 < r < 2/3$; representative point $\mu = 3/5$ |
| Grand Hamiltonian | `K L r` | Real symmetric matrix at $J = 1$, row = source, column = target; cutoff $`n_x \in \mathrm{Fin}\, 22`$ |
| Peierls Hamiltonian | `peierls L r φ` | Complex matrix acting on column vectors (row = target); forward hop carries $`e^{\mathrm{i} \phi_e (1 - 2 g_e)}`$ |
| Polarization & sources | `pol a`, `source a v` | $`a = \mathrm{false}`$ east, $`a = \mathrm{true}`$ north; uniform phase $v$ per bond along axis $a$; $`K'(0) = -j_a`$, $`K''(0) = T_a`$ |
| Defect penalty | `penalty`, `residue`, `mismatch` | All neutral-field assignments ($`\mathcal{W} \ge 0`$) and the vacuum ($N = 0$) are included in $`Z_L(t, r)`$ |
| Permutations & cycles | `Rank.Perm`, `Rank.cycles` | Closure condition $`Y_i = X_{\pi(i)}`$; `cycles π` is the set of distinct orbits including singletons |
| Ranked fractions | `Rank.fraction`, `Rank.fractions` | Empty box ($N = 0$) has fraction $0$ and zero sequence; sorted lengths divided by $N$, padded by zeros in $`\ell^1`$ |
| Cycle windings | `Path.wind`, `Path.I`, `Path.J` | Signed displacement along axis $a$ divided by $`L_{\mathrm{phys}}`$; `J` sums over **ordered** distinct pairs $C \ne D$ |
| Path averages & law | `Path.average`, `Path.law` | Normalized by the **full** grand canonical trace $`Z_L(t, r)`$ |
| Matsubara optical response | `Probe.finite`, `Probe.F`, `Probe.Drude` | Fixed $\nu > 0$ before $L \to \infty$ ($`\beta = L_{\mathrm{phys}}^3`$), then $\nu \downarrow 0$ |

## 2. Mathematical proof architecture

### 2.1 Local charge conservation and real-space density selection

Each single-bit flip $b = (e, c)$ reverses the four-spin parity $`g_e \in \lbrace 0, 1 \rbrace`$
by $`\Delta g_e = 1 - 2 g_e`$ and transfers one physical boson across $e$, leaving
$`q_x = n_x + (\partial g)_x - 4`$ conserved at every site and total particle
number $`N = 4 V + \sum_x q_x`$ conserved ([`Cycles/Move.lean`](../Cycles/Move.lean),
[`Cycles/Sector.lean`](../Cycles/Sector.lean)). On any zero-penalty sector
($`\mathcal{W} = 0`$), $`0 \le f_x = A_x + B_x + A_x B_x \le 15`$ and
$`\lvert (\partial g)_x \rvert \le 2`$ force $`2 \le n_x \le 21`$ for every spin
word, so no hop hits the $0$ or $21$ occupancy boundary and the sector block of
$`K_L(r)`$ equals $`B_r + H_s`$, where $`H_s = \mathrm{spinK}\, L`$ acts on all
$`2^{8 V}`$ spin words. On every defective sector ($`\mathcal{W} > 0`$), the spin
projection is injective and entrywise comparison of $`(8 V - K)^k`$ against
$`(8 V - H_s)^k`$ yields the upper heat-kernel bound
$`(e^{-t K})_{ss} \le e^{-t B_r(s)} Z_s(t)`$
([`Cycles/Compression.lean`](../Cycles/Compression.lean),
[`Cycles/Heat.lean`](../Cycles/Heat.lean)).

To bound $`B_r(s)`$ from below on every state without Fourier analysis or
Green-function estimates, [`Cycles/Box.lean`](../Cycles/Box.lean),
[`Cycles/Variation.lean`](../Cycles/Variation.lean), and
[`Cycles/Compensate.lean`](../Cycles/Compensate.lean) prove a finite-sum
compensated-product inequality on any finite abelian group: for
$`T = \lVert D_1 B \rVert_1 + \lVert D_2 A \rVert_1`$ and
$`J(A, B, R) = \sum_x [(A_x - h)(B_x - h) + R_x^2 / 4]`$, dyadic double box
averaging of width $`m = 2^j`$ satisfies
$`\lvert A_m - B_m - R_m \rvert \le 12 / m^2`$ and the telescoping inequality
$`J_{2 m} + 24 T / (2 m) \le J_m + 24 T / m`$, while every site contributes at
least $`-36 / m^2`$ to $`J_m`$. Letting $j \to \infty$ gives $J \ge -24 T$.
Setting $h = r / (1 - r)$ and $`b(r) = -4 r - r^2 / (1 - r)`$ on
$1/2 < r < 2/3$ yields the all-state bound
$`B_r(s) \ge V b(r) + 52\,\mathcal{W}(s)`$ ([`Cycles/Lower.lean`](../Cycles/Lower.lean)).

For the matching upper bound, [`Cycles/Tile.lean`](../Cycles/Tile.lean) and
[`Cycles/Saturation.lean`](../Cycles/Saturation.lean) choose $`k \in \mathbb{Z}`$
nearest to $`h L_{\mathrm{phys}} / 2`$ (giving $`L_{\mathrm{phys}} \le 2 k \le 2 L_{\mathrm{phys}}`$)
and construct exact periodic integer fields $`A, B, C_0, C_1, C_2`$ from modular
representatives in $`[-L_{\mathrm{phys}}/2, L_{\mathrm{phys}}/2)`$ of
$-k x (x - 1)$ and $y (-k x (x - 1))$ without dividing by $2$, achieving
$`\mathcal{W} = 0`$ and $`B_r \le V b(r) + 1`$ for every odd and even period
$`L_{\mathrm{phys}} \ge 5`$. Combining both bounds yields
$`e^{-t(V b(r) + 1)} Z_s(t) \le Z_L(t, r) \le d_{\mathrm{cell}}^V e^{-t V b(r)} Z_s(t)`$
and $`\Pr(\mathcal{W} > 0) \le d_{\mathrm{cell}}^V e^{-51 t}`$
([`Cycles/Weight.lean`](../Cycles/Weight.lean),
[`Cycles/Pressure.lean`](../Cycles/Pressure.lean)).

### 2.2 Critical Ising chains, exact pressure, and empirical particle density

The spin Hamiltonian $`H_s`$ decomposes into $`8 L_{\mathrm{phys}}`$ disjoint
critical periodic transverse-field Ising rings of length $`n = L_{\mathrm{phys}}`$.
A finite stoquastic Perron argument gives a unique strictly positive ground
vector of parity $+1$ with single-flip ratios bounded in $[1/5, 5]$
([`Cycles/Perron.lean`](../Cycles/Perron.lean),
[`Cycles/Ratio.lean`](../Cycles/Ratio.lean)). In real Jordan–Wigner generators,
[`Cycles/Orthogonal.lean`](../Cycles/Orthogonal.lean),
[`Cycles/Block.lean`](../Cycles/Block.lean),
[`Cycles/Dominance.lean`](../Cycles/Dominance.lean),
[`Cycles/Vacuum.lean`](../Cycles/Vacuum.lean), and
[`Cycles/Square.lean`](../Cycles/Square.lean) construct explicit real polar
orthogonal transforms $`U^-_{ij} = \csc(\theta_{i-j}) / n`$ and
$`U^+_{ij} = (1 + \cot(\theta_{i-j})) / n`$ with $`\theta_r = (r + 1/2)\pi / n`$,
proving exact antiperiodic and periodic ground energies $-2 \csc(\pi / (2 n))$
and $-2 \cot(\pi / (2 n))$ and an antiperiodic gap $\ge 4 / n$. A tensor Walsh
transform in [`Cycles/Walsh.lean`](../Cycles/Walsh.lean) and
[`Cycles/Dual.lean`](../Cycles/Dual.lean) identifies the spin ground state with
the antiperiodic fermion vacuum, proving a physical spectral gap $\ge 1 / n$ on
each ring and across the $`8 L_{\mathrm{phys}}`$-ring tensor product
([`Cycles/RingGap.lean`](../Cycles/RingGap.lean),
[`Cycles/Chain.lean`](../Cycles/Chain.lean),
[`Cycles/SpinLow.lean`](../Cycles/SpinLow.lean),
[`Cycles/SpinGap.lean`](../Cycles/SpinGap.lean)).

Consequently, at any fixed $a > 0$,
$`1 \le e^{a \beta E_s} Z_s(a \beta) \le (1 + 2^{L_{\mathrm{phys}}} e^{-a L_{\mathrm{phys}}^2})^{8 L_{\mathrm{phys}}}`$,
whose excess vanishes faster than any power of $`L_{\mathrm{phys}}`$, yielding
the exact limiting pressure $p(r) = 32 / \pi - b(r)$, first derivative
$`\rho(r) = 3 + (1 - r)^{-2}`$, and centered compressibility
$`\kappa(r) = 2 / (1 - r)^3`$ ([`Cycles/Absolute.lean`](../Cycles/Absolute.lean),
[`Cycles/Bare.lean`](../Cycles/Bare.lean)). Exponential tilting of the diagonal
heat kernel with small $\pm d$ chemical-potential increments then gives
$`\mathbb{E}\lvert N / V - \rho(r) \rvert \le \varepsilon + 2 / (\beta V d) \to 0`$
([`Cycles/Filling.lean`](../Cycles/Filling.lean)).

### 2.3 Static gauge invariance, charge selection, and bare $q$-body non-condensation

For any static edge phase $`\phi_e`$, conjugation by the diagonal phase
$`\exp(\mathrm{i} \sum_e \phi_e g_e)`$ intertwines `peierls L r φ` with `K L r`,
so every diagonal power-series entry is independent of $\phi$, giving
$`Z_L(t, r; \phi) = Z_L(t, r)`$ and $`\Upsilon_{L, a} = 0`$ identically
([`Cycles/Gauge.lean`](../Cycles/Gauge.lean)). Because the heat kernel
preserves every local charge $`q_x`$, any operator satisfying `LocalCharge D k O`
can alter $q$ only on `halo D`; if `halo D` and `halo E` are disjoint and
$k \ne 0$, no intermediate state can cancel the net charge change, so
$\langle O P \rangle = 0$ ([`Cycles/Selection.lean`](../Cycles/Selection.lean)).
For bare $q$-particle annihilators with falling-factorial amplitudes,
conservation of $`q_x`$ forces the site multisets of $I$ and $J$ to agree; each
diagonal entry is bounded by $`21^q`$, each multiset block has at most $q!$
ordered tuples, and Schur's test gives the uniform operator bound $`q!\, 21^q`$
([`Cycles/Fock.lean`](../Cycles/Fock.lean),
[`Cycles/Lowering.lean`](../Cycles/Lowering.lean),
[`Cycles/Reduced.lean`](../Cycles/Reduced.lean),
[`Cycles/Bare.lean`](../Cycles/Bare.lean)).

### 2.4 Uniformized positive named paths and $`\mathrm{PD}(1)`$ seam mixing

With shift $S = 8 V$, the nonnegative operator $`D = S + \mathrm{zz} + \sum_b T_b`$
has row sums at most $3 S$ and preserves $`B_r`$. Expanding $`e^{-t K}`$ in powers
of $t D$ assigns to each initial state $s$ (including defective states and
$N = 0$), each name placement $`X \in \mathrm{Seats}\, s\, N`$, each closing seam
permutation $`\pi \in S_N`$, and each $k$-step trail of holding or single-boson
hop tickets a nonnegative weight; summing over outgoing name choices and seam
bijections recovers $`(e^{-t K})_{ss}`$ identically, and because each step
changes $`g_e`$ by $`1 - 2 g_e`$, every closed trajectory has integer cycle
windings summing to $0$ ([`Cycles/Seats.lean`](../Cycles/Seats.lean),
[`Cycles/Route.lean`](../Cycles/Route.lean),
[`Cycles/Ticket.lean`](../Cycles/Ticket.lean),
[`Cycles/Bose.lean`](../Cycles/Bose.lean),
[`Cycles/Walk.lean`](../Cycles/Walk.lean),
[`Cycles/Series.lean`](../Cycles/Series.lean),
[`Cycles/Travel.lean`](../Cycles/Travel.lean),
[`Cycles/Winding.lean`](../Cycles/Winding.lean),
[`Cycles/Moment.lean`](../Cycles/Moment.lean),
[`Cycles/Average.lean`](../Cycles/Average.lean),
[`Cycles/Paths.lean`](../Cycles/Paths.lean)). A geometric tail estimate past
$`k \ge e^3 (3 S t)`$ bounds all conditional displacement moments per initial
state, establishing integrability and exact agreement between Lebesgue integrals
under the discrete probability measure `Path.law L t r` and the layer series
`Path.average` ([`Cycles/Outcome.lean`](../Cycles/Outcome.lean),
[`Cycles/Sampling.lean`](../Cycles/Sampling.lean),
[`Cycles/SampleLaw.lean`](../Cycles/SampleLaw.lean)).

To mix the seam permutation on regular sectors without adding direct swaps,
[`Cycles/Coset.lean`](../Cycles/Coset.lean),
[`Cycles/Restrict.lean`](../Cycles/Restrict.lean),
[`Cycles/Meter.lean`](../Cycles/Meter.lean),
[`Cycles/Count.lean`](../Cycles/Count.lean),
[`Cycles/Shell.lean`](../Cycles/Shell.lean),
[`Cycles/Action.lean`](../Cycles/Action.lean), and
[`Cycles/Transfer.lean`](../Cycles/Transfer.lean) bound the low-energy
subspace dimensions of the complete transposition Laplacian
$`Q_N = \sum_{i, j} (1 - T_{ij})`$ on the regular representation of $`S_N`$
(subspace of energy $\le N(k + 1)/8$ has dimension $`\le N^{2 k}`$), giving
pointwise heat-kernel convergence to uniform at rate
$`1 + 2 N^2 e^{-t N / 8}`$. Using two-hop exchanges of adjacent seated bosons
and spatial path comparison across the torus
([`Cycles/Distance.lean`](../Cycles/Distance.lean),
[`Cycles/TwoHop.lean`](../Cycles/TwoHop.lean),
[`Cycles/Grid.lean`](../Cycles/Grid.lean),
[`Cycles/Placement.lean`](../Cycles/Placement.lean),
[`Cycles/Flow.lean`](../Cycles/Flow.lean),
[`Cycles/Dirichlet.lean`](../Cycles/Dirichlet.lean),
[`Cycles/Dominates.lean`](../Cycles/Dominates.lean)), the named-particle
Dirichlet form $G$ on each regular sector dominates $`Q_N / (10^9 V^2)`$,
yielding a spectral gap $`\ge 1 / (10^{10} V)`$ and superpolynomial seam
uniformization at $`\beta = L_{\mathrm{phys}}^3`$
([`Cycles/MixGap.lean`](../Cycles/MixGap.lean),
[`Cycles/Mixing.lean`](../Cycles/Mixing.lean),
[`Cycles/Wave.lean`](../Cycles/Wave.lean),
[`Cycles/BlockMean.lean`](../Cycles/BlockMean.lean),
[`Cycles/Pool.lean`](../Cycles/Pool.lean),
[`Cycles/Totals.lean`](../Cycles/Totals.lean),
[`Cycles/SeamLaw.lean`](../Cycles/SeamLaw.lean),
[`Cycles/Thermal.lean`](../Cycles/Thermal.lean)). Combining this with the
model-independent uniform-permutation convergence to $`\mathrm{PD}(1)`$ in
$`\ell^1`$ ([`Cycles/Classes.lean`](../Cycles/Classes.lean),
[`Cycles/Sticks.lean`](../Cycles/Sticks.lean),
[`Cycles/Uniform.lean`](../Cycles/Uniform.lean),
[`Cycles/Census.lean`](../Cycles/Census.lean),
[`Cycles/Window.lean`](../Cycles/Window.lean)) proves
`thermal_fraction`, `thermal_ranks`, and `pd_convergence`.

### 2.5 Diffusive cycle windings, cross-winding ratios, and simultaneous opposite windings

On each regular sector, a tagged particle has positive variational mobility
$`m(w, N, a) \ge 1 / 3{,}889{,}620`$ from a local circulation test across
multiply occupied orbitals, while the sum of all tag mobilities is bounded by
$40 V$, so the sector diffusivity $d(w, N, a) = m N / V$ lies in
$`[1 / 2{,}000{,}000,\; 40]`$ ([`Cycles/Flow.lean`](../Cycles/Flow.lean),
[`Cycles/Minimum.lean`](../Cycles/Minimum.lean),
[`Cycles/Relabel.lean`](../Cycles/Relabel.lean),
[`Cycles/Cov.lean`](../Cycles/Cov.lean)). Because the sum of all tags equals
the conserved total polarization, the off-diagonal pair covariance between
distinct tags is identically $-m / (N - 1)$, giving the exact pair quadratic
form $-d \cdot \lvert C \rvert \lvert D \rvert / [N(N - 1)]$ for disjoint
cycles $C, D$ ([`Cycles/Mark.lean`](../Cycles/Mark.lean)).

Instead of analytic continuation of complex characteristic functions, the
formalization tilts the named-particle generator by a **real** phase
$`s = z / (L_{\mathrm{phys}} \sqrt{\beta})`$
([`Cycles/CFrame.lean`](../Cycles/CFrame.lean),
[`Cycles/CHeat.lean`](../Cycles/CHeat.lean),
[`Cycles/Magnetic.lean`](../Cycles/Magnetic.lean),
[`Cycles/Linear.lean`](../Cycles/Linear.lean),
[`Cycles/Trial.lean`](../Cycles/Trial.lean),
[`Cycles/Expand.lean`](../Cycles/Expand.lean)) and bounds the fourth ticket
moment at shifted time $\beta + 1/V$ ([`Cycles/Tilt.lean`](../Cycles/Tilt.lean),
[`Cycles/Taylor.lean`](../Cycles/Taylor.lean),
[`Cycles/Thin.lean`](../Cycles/Thin.lean)). Applying the nonnegative remainder
$`T_z(X) = \cos(z X) - 1 + z^2 X^2 / 2`$ yields both the exact second-moment
limits for $`I_L(x) / \beta`$ and $`J_L(x, y) / \beta`$
([`Cycles/Product.lean`](../Cycles/Product.lean),
[`Cycles/Cross.lean`](../Cycles/Cross.lean),
[`Cycles/Law.lean`](../Cycles/Law.lean),
[`Cycles/RatioLaw.lean`](../Cycles/RatioLaw.lean)) and a pointwise truncation
inequality controlling the tail $\lvert z X \rvert \ge 4$ by $`4 T_z(X)`$
([`Cycles/Opposite.lean`](../Cycles/Opposite.lean),
[`Cycles/Macro.lean`](../Cycles/Macro.lean),
[`Cycles/Probability.lean`](../Cycles/Probability.lean),
[`Cycles/WindingLaw.lean`](../Cycles/WindingLaw.lean)). Choosing
$`z = x^2 / (2 \times 10^{11})`$ and threshold $`c = z^2`$ proves that whenever
$0 < x < 1/2$, the probability of simultaneously observing two distinct cycles
of length $\ge x N$ with windings $`\ge +c \sqrt{\beta}`$ and $`\le -c \sqrt{\beta}`$
is eventually at least $`z^3 (1 - 2 x)^2 / 32 > 0`$.

### 2.6 Four-chain optical kernel, Matsubara identity, and infrared bounds

In every real orthonormal eigenbasis of `K L r`, `j_a` is purely imaginary
skew-symmetric and the Kubo contact-minus-current formula reduces to a positive
Lehmann sum over energy differences, matching the exact imaginary-time
current-current plus contact integral at positive Matsubara frequencies
$\nu t = 2 \pi n$ ([`Cycles/Probe.lean`](../Cycles/Probe.lean),
[`Cycles/Velocity.lean`](../Cycles/Velocity.lean),
[`Cycles/Contact.lean`](../Cycles/Contact.lean),
[`Cycles/Lehmann.lean`](../Cycles/Lehmann.lean),
[`Cycles/Injectivity.lean`](../Cycles/Injectivity.lean),
[`Cycles/AnyBasis.lean`](../Cycles/AnyBasis.lean),
[`Cycles/Matsubara.lean`](../Cycles/Matsubara.lean)).

For a single critical Ising ring, Wick contractions and Schur-complement
pivoting on half-integer trigonometric Cauchy matrices yield exact two-sided
equal-time bounds $`e^{-133} / (k + 1) \le G(k, 0)^4 \le e / (k + 1)`$
([`Cycles/Car.lean`](../Cycles/Car.lean),
[`Cycles/Wick.lean`](../Cycles/Wick.lean),
[`Cycles/Equal.lean`](../Cycles/Equal.lean),
[`Cycles/Schur.lean`](../Cycles/Schur.lean),
[`Cycles/Cauchy.lean`](../Cycles/Cauchy.lean),
[`Cycles/Temporal.lean`](../Cycles/Temporal.lean),
[`Cycles/Middle.lean`](../Cycles/Middle.lean),
[`Cycles/Power.lean`](../Cycles/Power.lean)). Spatial reflection positivity
on even rings controls odd-distance spacetime bending
$`0 \le G(k, 0)^4 - G(k, t)^4 \le 64 e t^2 / k^3`$
([`Cycles/Duo.lean`](../Cycles/Duo.lean),
[`Cycles/Generator.lean`](../Cycles/Generator.lean),
[`Cycles/Cuts.lean`](../Cycles/Cuts.lean),
[`Cycles/Reflection.lean`](../Cycles/Reflection.lean),
[`Cycles/SpaceTime.lean`](../Cycles/SpaceTime.lean)), while real two-step
translation dispersion on the odd-parity sector bounds the equal-site time
decay $`G(k, t)^4 \le 4096 e^2 / t`$
([`Cycles/Rotate.lean`](../Cycles/Rotate.lean),
[`Cycles/Kinetic.lean`](../Cycles/Kinetic.lean),
[`Cycles/Null.lean`](../Cycles/Null.lean),
[`Cycles/Descent.lean`](../Cycles/Descent.lean),
[`Cycles/Dispersion.lean`](../Cycles/Dispersion.lean),
[`Cycles/TimeMean.lean`](../Cycles/TimeMean.lean),
[`Cycles/Decay.lean`](../Cycles/Decay.lean)). Summing over odd distances on
lengths divisible by $4$ gives uniform positive lower and finite upper bounds
on the four-chain optical kernel $F(\nu)/\nu$
([`Cycles/Quad.lean`](../Cycles/Quad.lean),
[`Cycles/Stagger.lean`](../Cycles/Stagger.lean),
[`Cycles/Fold.lean`](../Cycles/Fold.lean),
[`Cycles/Growth.lean`](../Cycles/Growth.lean),
[`Cycles/Increments.lean`](../Cycles/Increments.lean),
[`Cycles/Peak.lean`](../Cycles/Peak.lean),
[`Cycles/KernelBounds.lean`](../Cycles/KernelBounds.lean)).

To pass to **all** integer sizes $`L_{\mathrm{phys}} \ge 5`$ at fixed $\nu > 0$,
[`Cycles/LocalWord.lean`](../Cycles/LocalWord.lean) through
[`Cycles/Reference.lean`](../Cycles/Reference.lean) prove convergence of all
fixed-order nested commutator moments of the four-chain polarization and
propagate Cauchy convergence of the cosine transform in steps of width $1/1024$
via finite-order Taylor remainder bounds, then apply dominated convergence.
Finally, embedding the spin ground state on every zero-penalty sector and using
a weighted Bessel inequality in [`Cycles/Bessel.lean`](../Cycles/Bessel.lean),
[`Cycles/Excess.lean`](../Cycles/Excess.lean),
[`Cycles/SpectralTransfer.lean`](../Cycles/SpectralTransfer.lean), and
[`Cycles/Dynamic.lean`](../Cycles/Dynamic.lean) controls the residual from
excited spin states and defective sectors by $`2 V (1 - \mathcal{T}_L)`$ (which
decays faster than any power of $`L_{\mathrm{phys}}`$ at $`\beta = L_{\mathrm{phys}}^3`$),
yielding `optical_limit` and `bm34`.

## 3. Audit of totalized definitions and edge cases

Every totalized construct in [`Challenge.lean`](../Challenge.lean) is backed by
explicit existence, convergence, or uniqueness theorems in `Solution`:

| Construct in `Challenge.lean` | Potential totalization subtlety | Theorem justifying the value |
| --- | --- | --- |
| `Path.average` (`tsum` divided by `Z`) | Series divergence or $Z = 0$ | `positive_paths` proves $`0 < Z_L(t, r)`$ and `HasSum` to every $`(e^{-t K})_{ss}`$ and to $Z$; `winding_trace` proves `Summable` for $I, J$; `history_measure` proves `Integrable` and equality with Lebesgue integral under `Path.law` |
| `Rank.pack`, `Rank.fractions` | Zero fallback off $`\ell^1`$ or empty $N = 0$ | `Sticks.lean` proves `Memℓp` and unit $`\ell^1`$ norm for $N > 0$; $N = 0$ maps by convention to the zero sequence and fraction $0$ |
| `Rank.pd` (`Filter.limUnder`) | Non-existence of limit | `pd_convergence` proves `Tendsto (fun k => gem k u) atTop (𝓝 (pd u))` for **every** $u$, and almost-sure $`\lVert \mathrm{pd}(u) \rVert_1 = 1`$, nonnegativity, and monotonicity |
| `Probe.chosen` (`Classical.epsilon`) | Choice of invalid or arbitrary eigenbasis | `kubo_formula` proves `Probe.Valid r (Probe.chosen L r)` and exact equality across **every** valid real orthonormal eigenbasis |
| `Probe.F`, `Probe.Drude` (`Filter.limUnder`) | Non-existence of thermodynamic or $\nu \downarrow 0$ limit | `optical_limit` proves `Tendsto` to `Probe.F r a ν` for every $\nu > 0$; `bm34` proves `Tendsto (Probe.F r a) (𝓝[>] 0) (𝓝 0)` (yielding `Drude = 0`) and explicit finite upper/lower envelopes |
| `helicity` (`deriv` of `deriv`, division by `t`) | Non-differentiability or $t = 0$ | `gauge_trace` proves `twistZ L t r φ = Z L t r` identically, so the function of $v$ is constant and genuinely infinitely differentiable; for $t > 0$ `helicity` is the physical free-energy curvature per site (and at $t = 0$ formal division by $0$ gives $0$) |
| `Path.I L (beta L) mu a 0` in denominator of `winding_ratio` | Division by $0$ | `coexistence` and `RatioLaw.denominator` prove `∀ᶠ L, 1/16000000 ≤ I_L(0) / β`, so $`I_L(0) > 0`$ eventually |
