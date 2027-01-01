# Scope of the Lean statements

The [paper-to-Lean guide](../CompetitiveEquilibriumStability/README.md) identifies the declarations
for the numbered results and explains differences in scope. Three distinctions matter when choosing a declaration.

| Question | Lean entry point |
| --- | --- |
| Does pricing error vanish on a given path, or in expectation under a prior? | [Pathwise bounds](../PostedPrices/Equilibrium/Convergence.lean) and [bounds in expectation](../CompetitiveEquilibriumStability/Prediction/AverageErrors.lean) |
| Does the price profile approach the competitive set of a fixed economy? | [Convergence to the competitive set](../PostedPrices/Equilibrium/GrainOfTruth.lean) |
| At which histories is a seller's continuation optimal? | [Optimal rules](../PostedPrices/Learning/OptimalRules.lean) and [regular posteriors](../CompetitiveEquilibriumStability/DiffusePriors/Posterior.lean) |

## The role of histories

The rule being evaluated determines the history on which a firm conditions. Alternative
continuations face the same path of market conditions. They can change future observations.
The [deviation comparison](../PostedPrices/Learning/Deviations.lean) expresses optimality and
its version with a tolerance in terms of those continuations.

For diffuse histories, [continuation comparisons](../CompetitiveEquilibriumStability/DiffusePriors/Continuation.lean)
integrate both payoffs over each measurable event in the seller's history. Optimality under
regular posteriors implies these inequalities. With a positive discount factor, a seller can
also plan a switch on any such event at the initial date. For a myopic seller the initial
payoff does not depend on later choices, so the proof needs the inequalities at later dates.
