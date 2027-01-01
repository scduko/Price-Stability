# Posted prices and learning

`PostedPrices` defines the market model and the learning problem faced by a pricing firm in
[*Stability of an Equilibrium for a Competitive Economy*](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7893558).
The tables below link to declarations in the `PostedPrices` namespace.

## From individual asks to posted prices

A seller is a pricing firm. For each good `j`, sellers are indexed by the unit interval with
Lebesgue measure. An individual ask `a_i` is the price chosen by seller `i`. The posted price
`P_j(x)` is the least price at which at least `x` units are on offer, for `0 < x ≤ 1`.
Changing one seller's ask leaves this schedule unchanged.

| Quantity | Meaning | Lean |
| --- | --- | --- |
| `k_j`, `ā_j` | Value of an unsold unit and upper bound on asks in the competitive model | [`Good`](Market/Basic.lean#L69), [`Good.bounds`](Market/Basic.lean#L89), [`PriceBounds`](Market/Basic.lean#L41) |
| `a`, `P` | Individual ask profile and the posted prices it induces | [`AskProfile`](Market/Asks.lean#L37), [`AskProfile.posted`](Market/Asks.lean#L127), [`PostedPrice`](Market/Basic.lean#L121) |
| `v_j`, `D_j` | Inverse demand at a quantity and demand at a price | [`DemandCurve`](Market/Basic.lean#L140), [`Economy.D`](Market/Economy.lean#L197) |
| `c_j`, `m_j` | Value at quantity one and right limit of inverse demand at actual sales | [`Economy.c`](Market/Economy.lean#L191), [`Economy.m`](Market/Economy.lean#L203) |
| `x_j`, `σ_j(y)` | Total sales and the fraction sold by a seller asking `y` | [`Economy.x`](Market/Economy.lean#L200), [`Economy.σ`](Market/Economy.lean#L206) |
| `q_j(y)` | Volume of turnaways, the positive part of demand less supply at or below `y` | [`Economy.q`](Market/Economy.lean#L209), [`turnedAway`](Market/Basic.lean#L376) |
| `W(θ)` | Competitive price vectors, each equal to the clearing prices at its own uniform schedule | [`Economy.W`](Market/Economy.lean#L216), [`Market.uni`](Market/Economy.lean#L126) |

[Market](Market) constructs these objects and proves compactness of the posted price space.

**Pricing error** `Γ(P, θ)` sums the mean absolute deviations of posted prices from each
good's current clearing price. It vanishes exactly on uniform competitive schedules.
Convergence to the set of competitive schedules is stated separately.

## Information and optimality

At the start of period `t` a pricing rule chooses an ask from the history of the previous
`t` asks and observations, stored newest first. At the end of the period each seller observes
all posted prices and the information specified in [Information.lean](Equilibrium/Information.lean).

| Assumption | Own trades | Extra signal |
| --- | --- | --- |
| (S) | Sales `σ` via [`ownS`](Equilibrium/Information.lean#L49) | [`noSignal`](Equilibrium/Information.lean#L152) |
| (S⁺) | Sales `σ` via [`ownS`](Equilibrium/Information.lean#L49) | Total sales of each good via [`Economy.totalSales`](Equilibrium/Information.lean#L155) |
| (C) | Sales and turnaways `(σ, q)` via [`ownC`](Equilibrium/Information.lean#L52) | [`noSignal`](Equilibrium/Information.lean#L152) |
| (C⁻) | Sales and whether turnaways are positive via [`ownCminus`](Equilibrium/Information.lean#L55) | [`noSignal`](Equilibrium/Information.lean#L152) |

In [Learning](Learning), `RepeatedProblem` holds the state fixed when comparing actions.
`View.problem` specialises this to pricing. Under `Market.view`, a belief assigns probabilities to paths of market conditions. `IsOptimal` maximises expected discounted profit
after every history of positive probability under the original rule. `IsNearOptimal` permits
a tolerance `δ t` at each date. [Posterior.lean](Equilibrium/Posterior.lean) also treats
optimality under regular conditional distributions after almost every history.

In [Equilibrium](Equilibrium), the Nash conditions require play to follow the rules on
almost every path and the rules to be optimal for the induced beliefs. `Economy.IsNash`
applies these conditions to every seller and `Economy.IsAENash` to almost every seller of
each good. `Economy.IsMarketNash` includes a probability law, `0 ≤ β < 1` and `PriceInvariant`.
At a fixed economy, this last condition rules out signals that distinguish ask profiles
with the same posted prices. [Boundaries.lean](../PostedPricesTest/Boundaries.lean) and
[Diffuse.lean](../PostedPricesTest/Diffuse.lean) test these distinctions.

## From surprise to convergence

The code uses `doubt` for `e_i^t`, the probability assigned before trade to a different observation.
Surprise at horizon `T` is the negative log probability of the realised history of length
`T`, infinite if that history has probability zero. Cumulative doubt is bounded by surprise.

| Result | Where to look |
| --- | --- |
| A bound on the expected gain in current profit from a deviation, including the optimality tolerance | [Problem.lean](Learning/Problem.lean), [`RepeatedProblem.deviation_general`](Learning/Problem.lean#L517) |
| Bounded surprise exactly when states giving the same histories at every horizon have positive total probability | [Surprise.lean](Learning/Surprise.lean), [`RepeatedProblem.surprise_bounded_iff`](Learning/Surprise.lean#L250) |
| Aggregate bounds obtained by integrating over sellers | [Population.lean](Learning/Population.lean), [`RepeatedProblem.sum_integral_le`](Learning/Population.lean#L111) |
| The cumulative gap between an optimal seller's ask and marginal value under (C) | [Errors.lean](Learning/Errors.lean), [`View.sum_abs_ask_sub_le`](Learning/Errors.lean#L587) |
| A bound on cumulative pricing error under (C) by a constant times aggregate surprise | [Convergence.lean](Equilibrium/Convergence.lean), [`Economy.sum_Γ_le`](Equilibrium/Convergence.lean#L347) |
| Convergence of the time average of pricing error under sublinear growth of aggregate surprise | [GrainOfTruth.lean](Equilibrium/GrainOfTruth.lean), [`Economy.tendsto_average_Γ`](Equilibrium/GrainOfTruth.lean#L311) |
| Expected average pricing error under rare Markov shocks | [Bound.lean](Shocks/Bound.lean), [`Economy.average_Γ_le`](Shocks/Bound.lean#L134) |

Under (C), if almost every seller of each good follows an optimal rule and assigns positive
probability to the realised sequence of market conditions, pricing error tends to zero.
The weaker condition of positive mass on the entire realised history also suffices
(`Economy.tendsto_Γ_of_alike`). This history can arise on several market paths.
If the state is eventually fixed and its clearing map is continuous, vanishing pricing error
implies convergence to the set of competitive schedules (`Economy.tendsto_W_of_tendsto_Γ`).
Uniqueness then gives convergence to one price vector.

[History.lean](Equilibrium/History.lean) handles permanent changes of economy.
[Models](Models) supplies examples with linear inverse demand and demand depending on
mean asks. [ForMathlib](ForMathlib) contains auxiliary results on independent draws
and convergence to zero sets.
