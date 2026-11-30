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

The adaptive row model now has a compiled transition-support theorem and a
fresh-start law at every feasible public history. A finite convex catalog
of admissible rows gives a single table action space at a physical state.
Independent choices across its entries recover every admissible array in
expectation. The augmented game is now an actual instance of the public-history model.
Erasing table choices preserves feasible histories and commutes with extending
the record. Lean also checks the lift of a unilateral physical deviation.
At a fixed history, the exact table mixture preserves the real-valued
continuation expectation against each candidate own action. The remaining
off-path task is to obtain the lower comparison from the actual augmented
upper minmax and carry it through finite and long horizons. This includes
the projection of deviators whose actions depend on past table labels.

The tree weight comparison checks the effect of a common
relative row perturbation once stationary probabilities are expressed in
normalized tree weights.

The likelihood-ratio module verifies the exact one-step ceiling transport.
It preserves the honest charge and every unilateral comparison, even for a
joint action that has zero honest mass. The remaining global proof needs the
robust off-path upper minmax theorem, conditional occupation and finite-tree
extraction, the physical implementation of good and timeout leaves, and the
Bellman correction that controls accumulated transition perturbations over
arbitrarily deep trees.

The key transfer step is to derive a nominal uniform payoff from a sequence
of games with fixed history-dependent rows at each prescribed accuracy.
Finite-horizon continuity alone supplies estimates that can grow with the
horizon and does not furnish that step.
