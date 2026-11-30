# Proof map for the deterministic reduction

The target is `DeterministicGame.FullReduction`. The target compares three
universal assertions about the same public-history stochastic-game model.
Restricting to a smaller class gives two of the four implications directly.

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

The finite-tree audit checks the signed scores, one-step deviation
domination and weighted incidence estimate. The missing assembly is the
expected-payoff comparison in the simulator over all sufficiently long
horizons, together with the adaptive transition extraction theorem. The
extraction statement must allow the rows to change at every public history
while preserving the original transition support and a fixed relative-error
bound. The row rules and actual independent strategies are fixed before
quantifying over the relevant unbounded horizons. The nominal conclusion
must satisfy the full uniform Nash payoff definition.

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

The remaining algebraic obligation is `UnaryPolynomialElimination`.
The input may contain nested real quantifiers and arbitrary real payoff
and transition parameters. The root-witness lemma reduces testing an
existential sign vector in one variable to a zero of a carrier polynomial
or its derivative, or a tail sign vector. Determining which sign
patterns occur at parameter-dependent roots still needs a uniform
algebraic proof. [Neyman, *Stochastic Games: Existence of the MinMax*](https://ratio.huji.ac.il/files/dp295.pdf) · [Cohen and Mahboubi, *Formal Proofs in Real Algebraic Geometry*](https://doi.org/10.2168/LMCS-8(1:2)2012)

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

Lévy's conditional Borel–Cantelli theorem gives the pre-action crossing
criterion simultaneously on the finitely many cuts. Outward hazard from
the recurrent state set is summable. Total crossing hazard diverges
across every nontrivial internal cut. At arbitrarily late dates the
crossing probability is positive and the leakage-to-crossing ratio is
arbitrarily small. This provides the required dates for the closed
support rectangle argument. The limit prescriptions and the associated
continuation caps still need to be constructed in Lean.

The cylinder approximation also proves flow balance on any measurable
trajectory event. Given a fixed event, the integrated empirical
frequency of each state and the integrated empirical probability of
entering it under the actual rows on realized joint actions differ by a
quantity tending to zero. The result is in expectation on the event.
It uses the conditional means under the original law, and dividing by a
positive event probability gives the corresponding conditional mean.
It remains to identify the product occupations and reward and cap
limits on recurrent cells, then use posteriors to select good leaves.

The likelihood-ratio proof transports one-step ceiling comparisons.
The old potential's common value cancels by normalization of the two
rows. Under local Taylor and cut estimates, the remaining error is
controlled by cut mass and squared continuation displacement.
`CertificateTree.corrected_root_le_cost` telescopes a common rank and
quadratic correction through a tree of arbitrary depth. The regional
payoff sets, terminal implementation, uniform local estimates, and
application of the nominal certificate remain proof obligations.
