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
condition from eventual monotonicity of each coordinate. Establishing
that eventual monotonicity for the independent-opponent Bellman fixed
points is the outstanding regularity step. The paper route uses
semialgebraicity of the discounted values. [Neyman, *Stochastic Games:
Existence of the MinMax*](https://ratio.huji.ac.il/files/dp295.pdf)

### Adaptive extraction

The likelihood-ratio module verifies exact transport of all one-step
ceiling comparisons. The old potential's common value cancels by
normalization of the two rows. Under local Taylor and cut estimates, the
remaining error is controlled by cut mass and squared continuation
displacement. `CertificateTree.corrected_root_le_cost` then proves that
one rank and quadratic correction works on a finite tree of arbitrary
depth with a different row rule at each node.

To apply the certificate to the game, the proof still needs conditional
occupation extraction, feasible regional payoff sets and cut witnesses,
the construction and implementation of good and timeout leaves, and the
uniform local estimates for the actual smoothed potential and cut ranks.
The final theorem must turn adaptive subsequence regret into one nominal
payoff target with a fixed policy per tolerance and a common
large-horizon guarantee.
