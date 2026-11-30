# Proof map for the deterministic reduction

The theorem `DeterministicGame.fullReduction` proves
`DeterministicGame.FullReduction`. It compares three universal assertions
about the same public-history stochastic-game model. Restricting to a
smaller class gives two of the four implications directly. Each assertion
requires one payoff vector, and for each accuracy one profile and one
threshold for all initial states, players, longer horizons, and unilateral
behavioral deviations. [Lean statement](DeterministicGame/Target.lean) ·
[Main theorem](DeterministicGame/DeterministicReduction.lean)

## Deterministic transitions from one prize per date

Fix an original deterministic game. First shift and scale each player's
rewards so that they are nonnegative and have sum at most one at every joint
action. A common positive scale exists by finiteness. This preserves the
uniform payoff quantifiers and scales regret by that same factor. For block
length $D$, round each normalized reward $r_i$ down to $\lfloor Dr_i\rfloor$
tickets and give the unassigned tickets to a passive player. The approximate
normalized reward differs by less than $1/D$ in every state and action. The
total ticket count is exactly $D$.

The encoded game pays one prize on every date. The first date of each block
uses the original action sets and records the selected joint action. On the
remaining dates every player has a unique action. The state records the
original joint action and the date within the block, then follows the original
deterministic successor at the end of that block.

Lean verifies the state construction, history correspondence, and lift of
every unilateral deviation. It proves that the encoded marginal at date
$kD+j$ is the pushforward of the source marginal at date $k$ under the
phase-$j$ turn map. The block sum of the expected prize rewards therefore
agrees with the expected rounded source reward. This applies to full blocks
in the encoded game and every sufficiently large integer horizon in the
source game. The uniform error is at most $1/D$ in normalized units for
every profile and deviation. Compactness fixes one limiting payoff vector
before selecting an approximation tolerance. The resulting theorem is
`DeterministicGame.deterministic_iff_unit_prize`.

## Arbitrary stochastic transitions from deterministic transitions

The simulator has one extra strategic player. After observing an original
joint action, that player names a legal successor. The original players
simultaneously choose whether to challenge a signed coordinate of the
nominal transition law. Truthful randomization has zero expected score.
Against a biased row, the original player chooses the sign before seeing
the successor and obtains a uniformly favorable challenge for high enough
stakes. All modeled transitions themselves are deterministic given the
augmented action tuple.

Lean constructs the actual finite deterministic game and its independent
behavioral laws. Every feasible physical history embeds in the simulator,
including histories a unilateral deviator can reach with positive probability
when the honest profile never reaches them. A two-date block has the same
average reward as its physical decision stage, until an audit settles.
Settlement changes only the rounds remaining after the audit.

The proof weights each first test and first inadmissible row by the fraction
of those remaining rounds. Truthful selection and abstention bound the
first-test weight. A signed challenge at the first inadmissible row, even
when simultaneous with a test by another player, bounds that row's weight.
The honest comparison couples the two processes up to the first test or bad
row. A lifted deviator independently follows its requested physical strategy
and uses a signed test at a bad row. Its expected continuation is at least
the corrected-game continuation, including after histories that the deviator
alone reaches. The result holds at each even horizon with a constant
independent of the horizon and profile.

`TransitionSimulation.adaptiveWitnesses_of_all_simulators` obtains the exact
adaptive hypothesis. The row rules and independent strategy prescriptions
are fixed before the unbounded horizon sequence. Adaptive extraction
concludes nominal uniform payoff existence using the positive certificate
argument below. `ReductionAssembly.lean` assembles statewise witnesses
with a common threshold over the finite set of starts. The contrapositive
gives a failing simulator of the original game with player type `Option I`.
[Actual finite comparison](DeterministicGame/AuditSimulation.lean) ·
[Counterexample transfer](DeterministicGame/DeterministicReduction.lean)

### Off-path floor

The adaptive row model starts from any feasible physical public history.
The finite table catalog combines admissible rows into a game with one
additional table chooser. Its canonical mixed action induces exactly the
given physical row, even when the physical player being tested remembers
all preceding table labels.

Lean evaluates the actual adaptive expected average by Bellman recursion.
It re-roots the continuation at the current state and transports a
response back by stripping the fixed public prefix. Against fixed
physical rivals, a pure response chosen by backward induction dominates
every augmented behavioral response. These steps prove
`DeterministicGame.finiteUpper_le_offpath` without any probability
restriction on the starting history. The threshold in
`uniform_offpath_from_augmented_limits` is common to all histories,
players, row rules, and opponent profiles, given the augmented minmax
limits and their lower comparison to the nominal floor.

Lean identifies the finite-horizon upper minmax with a statewise Bellman
recursion. The tested player can use pure backward induction. The opponents
choose independent products and can implement statewise approximate
minimizers using the remaining horizon. The approximation error is at most
$N\varepsilon$ in total payoff and tends to zero at each fixed $N$.
The normalized recursion gives the discounted contraction. Its fixed point
equals the infimum over stationary independent opponents of the supremum
over stationary pure responses.

The discounted perturbation proof eliminates states from the normalized
linear equations for fixed stationary choices. Under a symmetric relative
factor $\rho$, each elimination gives factor $\rho^3$ for the retained
system. The resulting additive bound is uniform in the discount. Setting
each table entry to its nominal row makes table labels payoff-irrelevant
and recovers the nominal Bellman recursion. The perturbed table game
therefore has a discounted upper minmax within a bound that tends to zero
with the relative row tolerance. The bound uses the physical reward bound
and state count, even when the number of table actions changes.

`robust_offpath_of_variation` derives the one-threshold lower bound and
the nominal finite-horizon limit from summable variation of the actual
sampled discounted values in both games. Lean proves the variation
condition from eventual monotonicity of each coordinate. Lean encodes
the graph of the discounted Bellman value
through equality of strict upper cuts. Each cut uses an existential
quantifier over independent real simplex vectors and a finite test over
pure own moves. The graph then defines the set of right-local minima
with just one free real variable. A unary polynomial sign description
makes membership in this set constant on a right neighborhood of zero.
Continuity and a linear tilt then give monotonicity or antitonicity there.
Sampling the decreasing discounts proves eventual monotonicity of each
coordinate. `robust_offpath_of_elimination` joins this implication to
the table-game proof for both the original and augmented games.

The input to `unaryPolynomialElimination` may contain nested real
quantifiers and arbitrary real payoff and transition parameters. The root-witness lemma reduces testing an
existential sign vector in one variable to a zero of a carrier polynomial
or its derivative, or a tail sign vector. Lean recovers the exact count of each sign vector on a given finite
root set from the Tarski queries of products with exponents zero, one,
or two. A symbolic pseudo-remainder step cancels the scheduled coefficient using
the square of the actual leading coefficient of the specialized divisor.
Lean checks specialization, strict degree decrease, and positive scaling.
A finite set of parameter-polynomial tests covers every possible divisor
degree at each step. Agreement on those signs forces agreement on the
complete chain's two tail sign lists.
The scalar adapter realizes those coefficients as a signed remainder chain
with positive recurrence multipliers, the correct seed, and terminal
divisibility. TauCeti's whole-line identity then determines each Tarski
query. To transfer a sign profile at a parameter point, take the product
of the specialized nonzero polynomials. Its roots, the roots of its
derivative when the derivative is nonzero, and the simultaneous tails
cover every possible sign vector. Agreement on the finite parameter tests
preserves the set of nonzero factors, the carrier degree and all root
queries. Boolean operations and iterated one-variable projection give
elimination of arbitrary finite real blocks. With one free variable the
resulting tests are ordinary polynomial signs.
[Sign profiles](DeterministicGame/ParametricProfiles.lean) · [Projection](DeterministicGame/PolynomialProjection.lean) · [Unary result](DeterministicGame/UnaryElimination.lean) · [Upstream provenance](SturmTarskiBackport/README.md)

### Adaptive extraction

The exact adaptive witness fixes the row rule and the behavioral profile
before choosing any horizons. A common subsequence produces honest and
best-response continuation accounts at every feasible history. Each
history uses the same absolute cutoff and its own remaining duration.
Lean proves the honest Bellman equality, the upper bound on every pure
current override, and the root regret inequality. Any established
eventual off-path floor passes to the limiting deviation account.
The discounted limit also gives the one-step floor in the adaptive game.

At a good leaf the honest value may lie below its deviation ceiling.
The finite stopping theorem bounds the cost with these values kept
separate. If the terminal slack is at most $e$, the root regret is at
most $r$, and the timeout charge enters the honest bound with
coefficient $C$, the stopping cost is at most
$q+|I|(r+2e+Cq)$, where $q$ is the honest fold of the supplied timeout
indicator. The bound does not depend on tree depth.

Lean identifies the conditional law of the next observed turn given the
prefix through the current turn. Before the current action, the
successor law is the mean of the adaptive rows under the prescribed
independent joint action. Successive records are coherent almost surely,
so the latest record and the entire pre-action record prefix give the
same conditional expectations under the original law.

Lévy's conditional Borel–Cantelli theorem gives summable outward hazard
from the recurrent set and divergent total crossing hazard across every
nontrivial internal cut. Choose arbitrarily late dates with positive
crossing and vanishing leakage-to-crossing ratio, then select a constant
state and joint tuple along a subsequence. A maximal crossing contribution
bounds the ratio of leakage to that tuple's product weight. If a tuple in
the rectangle spanned by the limiting support and the crossing tuple had
positive outward nominal mass, its weight would produce leakage bounded
below by a fixed multiple of the crossing tuple's weight. This contradicts
the ratio limit. Adding small positive probability to each coordinate of
the crossing tuple therefore yields exact closure, positive crossing, and
all cap comparisons up to arbitrarily small slack.

Cylinder approximation proves empirical state flow balance and identifies
conditional rewards on every measurable event along the shared horizons.
The conditional means always use the independent action law and adaptive
rows of the original measure. Recording flow differences, rewards and
nonnegative excess in a finite feature vector gives a compact convex
hull. The excess counts times outside the region, leakage and violations
of the cap comparisons. It tends to zero in expectation on the cell. A
finite convex representation at zero excess gives positive weights only
to exactly closed admissible modes that meet every cap. The resulting
weighted rewards equal the conditional honest payoff.

Use countably many rational bins for the limiting honest and deviation
accounts, indexed also by the recurrent state set. Almost every path lies
in a positive-probability bin. The balanced modes produce the honest
cell payoff, and the cut witnesses with arbitrarily small slack put that
pair in the closed regional menu. On almost every path the current record
eventually has its state in the recurrent region, and its accounts are close
to those bin values. Existence of a nearby good menu option is a test of the
current record alone. Thus at a sufficiently late fixed date the honest
probability of failing the test is small. Each unselected feasible history
gets a timeout. A history that passes the test gets separate honest and
deviation values, including at a record of zero honest probability. The canonical honest
fold gives exactly the expectation of the terminal variable and hence the
probability of timeout. The adaptive witness yields arbitrarily small
nonnegative finite-tree costs at each fixed positive tolerance, conditional
on the common augmented minmax limits. [Adaptive small-cost trees](DeterministicGame/AdaptiveSmallTrees.lean)

### Menu stability and the final certificate

Lean checks the convergence of both components of nearby regional options
after allowing a strictly larger nominal payoff box. Carathéodory bounds
the number of occupied modes uniformly. Compactness then preserves balance,
rewards and cap comparisons in the limit. A limiting crossing probability
can vanish. To transfer a cut, keep a late finite-index product and replace
its table by the nominal rows. The relative bounds preserve exact closure
and positive crossing. Compactness and continuity give the cap slack.
The menu closures and finite number of regions yield uniform approximation
across regions. [Regional stability](DeterministicGame/RegionalStability.lean)

The certificate uses the larger menus directly, with an honest payoff $b$
and an upper deviation bound $d$ at a good leaf. The charge at ceiling $w$
is $\sum_i(w_i-b_i)$ with $w\ge d$. This also accommodates nominal
implementation by a regional controller that targets $b$ and bounds replies
by $d$. The correction and telescoping use the same terminal inequality.

Lean checks that the likelihood-ratio transport keeps each legal child
ceiling in the enlarged nominal box and above its nominal floor. It checks
the shifted leaf inequalities from floor and menu proximity and the exact
quadratic drift in the adaptive successor law. Given the class comparisons
and local Taylor bounds, the price error is at most $e(CH+2LB)$ throughout
a positive relative row band of width $e$. Here $H$ is the nominal probability
of a class change averaged over the patch weights, and $B$ is the perturbed
mean squared ceiling displacement. The retained rank drift is at least
$H/4-C\ell-(L+4C^2|\mathcal P|)B$, where $\ell$ is the one-step incentive
charge and $\mathcal P$ is the finite patch set. A single band works after
the rank and derivative constants are fixed. A compact convex box
gives uniform bounds on the first derivatives and their Lipschitz
constants for each finite family of smooth prices. The derivative of
a squared smooth weight carries the needed square-root factor.
[Derivative bounds](DeterministicGame/SmoothTransportBounds.lean) ·
[Transport estimates](DeterministicGame/RegionalAnalytic.lean) ·
[Rank and Taylor estimates](DeterministicGame/PatchTaylor.lean)

Lean verifies that a regional certificate bounds the adaptive cost at
the canonical ceilings. It combines the transport error, rank and
quadratic estimates using one set of coefficients at all nodes. Given a
positive margin from a single initial state at one strictly positive
row tolerance, this contradicts adaptive witnesses.

The nominal price is the infimum of costs of finite trees in the upper
orthant above each statewise floor. Lean proves nonnegativity of each
tree's cost. Concatenating finite approximants at each successor proves
its Bellman inequality. A common upward shift preserves every pure
deviation comparison and the running charge, and subtracting the sum of
the shifts preserves the two terminal inequalities. These facts supply
the pointwise input for the smoothing step. [Nominal tree price](DeterministicGame/NominalTreePrice.lean)

### Nominal implementation

A public stopping tree branches over every legal joint action and every
successor with positive physical probability. The one-step weight is
the original product action probability times its actual transition
probability. Lean proves normalization and the pointwise product identity
between single- and double-override masses, including leaves whose
honest mass is zero. A backward-induction maximizer on this tree
dominates any behavioral response for a given terminal score. Applying
the finite overlap theorem to the pure plans therefore gives one
deterministic timeout label against the entire behavioral class.
[Public tree model](DeterministicGame/PublicStoppingTree.lean) ·
[History-law identity](DeterministicGame/PublicTreePayoff.lean) ·
[Timeout theorem](DeterministicGame/PublicTimeout.lean)

Lean realizes each nominal cost derivation on actual histories. The cost
equals the honest timeout probability plus the sum of the root price
gaps relative to the honest terminal values. The root ceiling bounds
the expected terminal cap under every behavioral deviation. Pasting
supplied controllers preserves the prescribed prefix and agrees with
each controller on every feasible descendant of its leaf. At deadline
$N$, the omitted prefix changes the average payoff by at most twice the
reward bound times the maximum tree depth divided by the horizon. The
profile and one threshold are fixed before the deadline and deviation.
Together with compact target extraction, this proves that arbitrarily
cheap nominal trees give a uniform payoff, given the controller inputs.
[Profile pasting](DeterministicGame/PublicTreePaste.lean) ·
[Horizon comparison](DeterministicGame/PublicTreeHorizon.lean) ·
[Cost correspondence](DeterministicGame/NominalTreeMeaning.lean) ·
[Uniform payoff](DeterministicGame/NominalTreeUniform.lean)

### Uniform punishments and regional continuations

The nominal punishment starts from the common limit of the sampled
discounted and finite-horizon upper minmax. After normalizing rewards to
lie in $[-1,1]$ and reversing signs, use the variation of the continuous
discount curve as an account. Near zero each coordinate is monotone.
Continuity selects a decreasing sequence of positive discounts with
an exact decrement in the variation account proportional to the current
discount. The accumulated discount reserve is arbitrarily small.

The public credit is updated with the observed reward and next state,
reflected at zero and rounded upward. A one-step discounted comparison
makes the reserve-adjusted value drift upward in expectation. This drift
pays for reflection and variation in the remaining account. The credit
and adjusted value telescope to a bounded endpoint error for every
finite horizon. The opponents use independent products, and the
threshold works at every feasible history for the chosen player and
accuracy. [Discount schedule](DeterministicGame/ActualDiscountSchedule.lean) ·
[Reflected buffer](DeterministicGame/DiscountBuffer.lean) ·
[Uniform punishment](DeterministicGame/NominalPunishment.lean)

For a regional menu pair, first choose a finite balanced occupation and
one admissible crossing mode for each proper cut of the region. Add a
small positive stationary exploratory occupation constructed from these
crossings and closed fallback rows. Its average kernel is irreducible.
At each state, a deterministic visit schedule selects modes so their
counts differ from their real target frequencies by a bounded amount.
The Poisson equation for the average kernel and this bounded count
discrepancy give a bounded public continuation potential. Each selected
mode uses the prescribed independent action marginals and respects the
pure-action caps.
For the potential-adjusted reward, a player's score increment depends
only on that player's own action and the prescribed rivals' marginals.
Under a unilateral deviation it accounts for the change in conditional
mean reward. Each honest player's score has conditional mean zero.
A squared score divided by the square of the time scale, plus a
variance reserve that vanishes with the time scale gives the uniform
alarm bound. An unsupported action triggers the alarm before the next
state is observed. The monitor records the actual successor for the
subsequent minmax punishment and freezes the score at the first alarm.
The stopped prefix and tail inequalities handle every deadline. The
successor minmax bound is averaged before conditioning on the successor.
Arbitrarily accurate menu witnesses give the claimed controller at every
pair in the closed menu.
[Markov potential](DeterministicGame/FiniteMarkovPotential.lean) ·
[Visit schedule](DeterministicGame/WeightedVisit.lean) ·
[Occupation construction](DeterministicGame/RegionalMenuSchedule.lean) ·
[Public alarm](DeterministicGame/RegionalAlarm.lean) ·
[Behavioral implementation](DeterministicGame/NominalRegionalController.lean)

### Smooth nominal certificates and finite patch ranks

Under the same inputs, failure of a uniform payoff gives one positive
lower bound over all feasible root ceilings. Subtracting the sum of the
price coordinates makes the tree price antitone. Taking a common upward
right limit yields a lower-semicontinuous version with the same bounded
root margin and all three exact nominal inequalities. Lean convolves
that version with a normalized smooth kernel supported on upward shifts
of size between $\delta$ and $3\delta$ in each coordinate. The margin
loses at most $3\delta|I|$. The smooth price also inherits equality
between states wherever their right-limit prices agree on the support
of the translated kernel. [Right-limit price](DeterministicGame/NominalPriceEnvelope.lean) ·
[Smooth certificate](DeterministicGame/SmoothNominalPrice.lean)

On a closed communicating class, Lean assigns the common ceiling to
supported outcomes and the successor floor to other outcomes. The
pure-action caps make each of these zero-charge steps feasible. A
mixture of the resulting price comparisons gives the finite-state
maximum principle, hence equality of the right-limit prices on that
class. The mixture is used in the inequality. The physical prescriptions
in each step remain independent products.
[Class equality](DeterministicGame/NominalClassEquality.lean)

Fix a patch center and radius $\rho$. Keep a finite grid of independent
products whose pure caps are at most the center plus $2\rho$ and whose
state floors are at most the center plus $4\rho$. The grid is chosen
fine enough that every product capped by the center plus $\rho$ admits
a barycentric representation by retained products. The coefficients
come from separate simplex decompositions for each player's marginal.
Their product reproduces the complete joint-action law, hence the
successor law, for the rank inequality.

In the finite controlled kernel, merge intersecting closed end
components. Charge one each time the state leaves its class. For every
stationary pure selector a finite positive-probability path leads from
each active state to a sink class. A discounted path inequality bounds
expected discounted total charges uniformly in the discount, using
finiteness of the selectors. Passing to a limit gives a nonnegative
rank which decreases in expectation by at least the class-change
probability for every allowed decision. It is constant inside each
closed class. The finite grid transfers the rank inequality to all
products covered by the patch. The nominal prices agree on each class
at price vectors above the center plus $4\rho$.
[Product grid](DeterministicGame/ProductGrid.lean) ·
[Controlled rank](DeterministicGame/FiniteControlRank.lean) ·
[Patch rank and equality](DeterministicGame/NominalPatchRank.lean)

### Adaptive transport and the fixed tolerance

Cover a compact convex price box by finitely many patches of radius
$\rho$. Use smooth weights $\chi_j=f_j^2$ with sum one on the box and
support in those patches. If the smoothing shifts are between
$5\rho$ and $15\rho$ in every coordinate, an active patch's class
equality holds over the entire smoothing support. Blend the patch ranks
as $K_s(x)=\sum_j\chi_j(x)K_{j,s}$.

At a public history, let $w$ be the parent ceiling, let $z$ be the
adaptive child ceiling, and let $r$ be the adaptive-to-nominal row
likelihood ratio for the realized action and successor. If $\delta$ is
the common upward shift, the nominal comparison evaluates the child
at $w+\delta\mathbf{1}+r(z-w)$. Its nominal expectation equals the
adaptive continuation expectation plus $\delta$ under every pure
unilateral action. At a zero nominal transition assign the nominal
successor floor. Both laws put zero mass there. Nearby augmented floors
and a small enough row tolerance keep the shifted ceilings above the
nominal floor.

Let $l$ be the total honest continuation slack, $H$ the nominal expected
class-change probability weighted by the active patches, and $B$ the
adaptive expected sum of squared coordinate displacements. If $E$ is the
adaptive honest expectation, the shifted smooth price $U$, blended rank
$K$, and quadratic potential $V$ satisfy

$$
\begin{aligned}
U_s-EU &\le l+C\theta(H+B),\\
K_s-EK &\ge H/4-C(l+B),\\
V_s-EV &\le 2Ml-B.
\end{aligned}
$$

The price error follows from the radial second-order bound and from
the equality of base prices on active classes. In the rank comparison,
the common gradient term is bounded by the slack since each honest
mean coordinate displacement is nonpositive. Derivative differences
contain the factor $\sqrt{\chi_j}$ on a cut. Young's inequality absorbs
these terms into a fraction of the class-change drift and a fixed
multiple of the variance. All derivative bounds are fixed on the
compact box, before choosing a tolerance or seeing a history.
[Actual row comparison](DeterministicGame/TransportedRow.lean) ·
[Smooth partition](DeterministicGame/SquaredPatchPartition.lean) ·
[Local drift estimates](DeterministicGame/LocalPatchTransport.lean)

Use the corrected price $(1-a)U-bK+kV-c$. Choose $a,b,k$ proportional
to the row tolerance so the cut, variance, and slack terms are each
absorbed. The common leaf adjustment $c$ pays for the upward shift and
menu approximation error. Choose both small compared to the nominal
root margin. The corrected price retains at least one quarter of that
margin for every feasible root ceiling.

The augmented floor converges to the nominal floor as the tolerance
tends to zero. Uniform menu approximation on a strictly larger nominal
box lets one positive tolerance meet all the floor, menu, and drift
bounds at once. Uniqueness of the sampled discounted limits identifies
the floor in the certificate with the floor used in the adaptive tree.
The corrected Bellman inequality telescopes for any finite depth.
Arbitrarily cheap adaptive trees would contradict its positive root
margin, so any adaptive witness gives a nominal uniform payoff.
[Positive certificate](DeterministicGame/TransportCertificate.lean) ·
[Finite-tree telescoping](DeterministicGame/RegionalCertificates.lean) ·
[Adaptive extraction and main theorem](DeterministicGame/DeterministicReduction.lean)

The punishment target is Neyman's uniform upper minmax for independently
mixed opponents with perfect monitoring. The relevant timeout result in
the literature is finite-action identification. [Neyman, Corollary 1(a)](https://ratio.huji.ac.il/files/dp295.pdf) ·
[Alon et al., Theorem 2.6 and Remark 2.10](https://web.math.princeton.edu/~nalon/PDFS/blamej.pdf)
