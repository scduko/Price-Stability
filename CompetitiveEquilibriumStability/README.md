# Stability of an Equilibrium for a Competitive Economy

This library formalizes [*Stability of an Equilibrium for a Competitive Economy*](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7893558) by
Joshua S. Gans ⓡ Scott Duke Kominers, including the Online Appendix. The model and the main learning
argument are in [PostedPrices](../PostedPrices/README.md).

Import `CompetitiveEquilibriumStability` for the numbered statements of the
[main text](MainResults.lean) and [Online Appendix](OnlineAppendix.lean). For example,
`CompetitiveEquilibriumStability.MainResults.theorem3_ii` is the market bound in Theorem 3(ii),
and `CompetitiveEquilibriumStability.OnlineAppendix.theorem1_i` is Theorem OA.1(i).
The numbering follows the first circulating version of the paper, dated 1 January 2027.

The tables link to the underlying declarations, usually in the `PostedPrices` namespace.
The [worked example with two permanent states](../CompetitiveEquilibriumStabilityExamples/Examples/TwoStateEconomy.lean)
applies the existence and pricing-error results in a one-good economy.

## Numbered results

| Paper | Lean |
| --- | --- |
| Assumption 1 | [`DemandCurve`](../PostedPrices/Market/Basic.lean#L140), [`Market`](../PostedPrices/Market/Economy.lean#L49), [`Economy`](../PostedPrices/Market/Economy.lean#L181) |
| Definition 1 and the pricing error (7) | [`Economy.W`](../PostedPrices/Market/Economy.lean#L216), [`Economy.Γ`](../PostedPrices/Market/Economy.lean#L306) |
| Lemma 1(i) | [`clearing_le_marginalValue`](../PostedPrices/Market/Basic.lean#L788), [`le_marginalValue_sub_clearing`](../PostedPrices/Market/Basic.lean#L808), [`marginalValue_sub_clearing_le`](../PostedPrices/Market/Basic.lean#L822), [`supplyBelow_marginalValue_le`](../PostedPrices/Market/Basic.lean#L667), [`sales_le_supply_marginalValue`](../PostedPrices/Market/Basic.lean#L675), [`tieShare_mem`](../PostedPrices/Market/Basic.lean#L686) |
| Lemma 1(ii)–(iv) | [`turnedAway_pos_iff`](../PostedPrices/Market/Basic.lean#L836), [`Economy.uniform_outcome`](../PostedPrices/Market/Economy.lean#L250), [`Economy.clears_iff`](../PostedPrices/Market/Economy.lean#L342) |
| Definition 2 | [`Economy.IsRegular`](Recovery/Rules.lean#L105) |
| Theorem 1 | [`Economy.stays_of_settled`](Recovery/Rules.lean#L139), [`Economy.IsRegularOrUnique.exists_excessDemand`](Recovery/Rules.lean#L314) |
| Corollary 1 | [`Economy.not_guaranteesRecovery_of_denseWithin`](Recovery/Rules.lean#L341), [`Economy.not_guaranteesRecovery`](Recovery/Rules.lean#L357) |
| Lemmas 2 and 3 | [`View.deviation`](../PostedPrices/Learning/Errors.lean#L258), [`View.unsold`](../PostedPrices/Learning/Errors.lean#L304) |
| Theorem 2(i) | [`Economy.sum_unsold_le`](../PostedPrices/Equilibrium/Convergence.lean#L150), [`Economy.sum_highAsks_le`](../PostedPrices/Equilibrium/Convergence.lean#L232) |
| Theorem 2(ii), (iii) | [`Economy.isNash_const_iff`](../PostedPrices/Equilibrium/ConstantAsks.lean#L329), [`Economy.IsRegularOrUnique.exists_rest`](Recovery/HiddenDemand.lean#L41) |
| Lemma 4 | [`safeIncrease`](Reports/SafeIncrease.lean#L49), [`mul_sub_le_safeIncrease`](Reports/SafeIncrease.lean#L117), [`safeIncrease_le`](Reports/SafeIncrease.lean#L113), [`share_add_eq_one`](Reports/SafeIncrease.lean#L139) |
| Lemma 5 | [`View.turned`](../PostedPrices/Learning/Errors.lean#L495) |
| Theorem 3 | [`View.sum_abs_ask_sub_le`](../PostedPrices/Learning/Errors.lean#L587), [`Economy.sum_Γ_le`](../PostedPrices/Equilibrium/Convergence.lean#L347), [`Economy.sum_Γ_le_of_nearOptimal`](../PostedPrices/Equilibrium/Convergence.lean#L319) |
| Corollary 2(i) | [`Economy.tendsto_Γ`](../PostedPrices/Equilibrium/Convergence.lean#L366), [`Economy.tsum_Γ_le`](../PostedPrices/Equilibrium/Convergence.lean#L391), [`Economy.card_periods_le`](../PostedPrices/Equilibrium/Convergence.lean#L407), and in the general form [`Economy.tendsto_Γ_of_alike`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L221), [`Economy.tsum_Γ_le_of_alike`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L233), [`Economy.card_periods_le_of_alike`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L251) |
| Corollary 2(ii), (iii) | [`Economy.tendsto_W`](../PostedPrices/Equilibrium/Convergence.lean#L422), [`Economy.tendsto_unique`](../PostedPrices/Equilibrium/Convergence.lean#L436), [`Economy.tsum_Γ_le_of_prior`](../PostedPrices/Equilibrium/Convergence.lean#L462), [`Economy.tendsto_W_of_foresees`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L268) |
| Proposition 1 | [`Economy.exists_belief_path`](Learning/Path.lean#L432), [`Economy.exists_belief_uniform_path`](Learning/Path.lean#L635) |
| Theorem 4(i) | [`View.bad_periods_le`](Learning/FinitelyMany.lean#L155), [`Economy.tsum_Γ_le_of_finite`](Learning/FinitelyMany.lean#L200) |
| Theorem 4(ii) | [`Economy.exists_belief_stuck`](Reports/Bit.lean#L825), [`Economy.exists_prior_stuck`](Reports/Bit.lean#L753) |
| Corollary 3 | [`Economy.exists_date_of_finite`](Learning/FiniteSupport.lean#L223) |
| Proposition 2(i), (ii) | [`TwoGoods.exists_diffuse_prior`](DiffusePriors/DiffusePrior.lean#L151), [`TwoGoods.exists_finite_prior`](DiffusePriors/FiniteDigits.lean#L483) |
| Proposition 2(iii) | [`ThreeGoods.exists_three_goods`](DiffusePriors/ThreeGoods.lean#L752), [`ThreeGoods.exists_finite_prior`](DiffusePriors/ThreeGoods.lean#L801) |
| Lemma 6 | [`lower_ask_no_gain`](DiffusePriors/Recurrence.lean#L385), [`ae_sold_zero_or_one`](DiffusePriors/Recurrence.lean#L307), [`sold_chance`](DiffusePriors/Recurrence.lean#L399), [`demand_chance`](DiffusePriors/Recurrence.lean#L491) |
| Proposition 3 | [`Economy.UniformPricing.tendsto_two_goods`](DiffusePriors/IntervalResult.lean#L487) and, for the last claim, [`Economy.UniformPricing.ae_le_clearing`](DiffusePriors/IntervalResult.lean#L596), [`Economy.demand_pos_of_narrow`](DiffusePriors/IntervalResult.lean#L653), with [`Economy.IsNashAlong.uniformPricing`](DiffusePriors/DispersedPrices.lean#L310) |
| Theorem 5 | [`Economy.DispersedPricing.tendsto_of_boxes`](DiffusePriors/DispersedPrices.lean#L630) with [`Economy.IsNashAlong.dispersedPricing`](DiffusePriors/DispersedPrices.lean#L294), [`Economy.UniformPricing.tendsto_of_boxes`](DiffusePriors/IntervalResult.lean#L342) with [`Economy.IsNashAlong.uniformPricing`](DiffusePriors/DispersedPrices.lean#L310) |
| Corollary 4 | [`Economy.IsRoot.boxes_eq_of_monotone`](DiffusePriors/Boxes.lean#L55), [`Economy.dispersedComparison_of_monotone`](DiffusePriors/DispersedPrices.lean#L697), [`Economy.boxes_of_monotone`](DiffusePriors/IntervalResult.lean#L205) |
| Theorem 6 | [`Economy.average_Γ_le`](../PostedPrices/Shocks/Bound.lean#L134), [`Economy.eventually_average_Γ_lt`](../PostedPrices/Shocks/Bound.lean#L169), [`Economy.shocks_unnoticed`](Existence/Unnoticed.lean#L570) |
| Proposition 4 | [`Economy.IsAdjustmentPath.ae_eq`](Textbook/Adjustment.lean#L193), [`Economy.IsAdjustmentPath.posted_eq`](Textbook/Adjustment.lean#L203), [`Economy.sign_adjustment`](Textbook/Adjustment.lean#L228), [`Economy.isAsymptoticallyStableAt_adjustment`](Textbook/Adjustment.lean#L244), [`Economy.not_isStableAt_adjustment`](Textbook/Adjustment.lean#L252), [`Economy.IsAdjustmentPath.tendsto_of_monotone`](Textbook/Adjustment.lean#L262) |
| Corollary 5 | [`Scarf.W_eq`](Textbook/Scarf.lean#L529), [`Scarf.not_isStableAt`](Textbook/Scarf.lean#L653), [`Scarf.tendsto`](Textbook/Scarf.lean#L662), [`OneGood.one_step_and_no_recovery`](Textbook/Scarf.lean#L690) |
| Proposition OA.1 | [`AskProfile.testStep`](Recovery/TestingRule.lean#L97), [`Testing.bounds`](Recovery/TestingRule.lean#L420), [`Testing.tendsto`](Recovery/TestingRule.lean#L456); for several goods [`Testing.tendsto_of_boxes`](Recovery/TestingRule.lean#L517) |
| Proposition OA.2 | [`Variety.isMaxOn_of_settled`](Recovery/Varieties.lean#L354) |
| Theorem OA.1(i), (iii), (iv) | [`Economy.tendsto_Γ_of_questions`](Reports/Questions.lean#L481), [`KeepsRefining.tendsto_card`](Reports/Questions.lean#L229), [`keepsRefining_twoPow`](Reports/Questions.lean#L260), [`Economy.sum_Γat_le_of_questions`](Reports/Questions.lean#L425) |
| Theorem OA.1(ii) | [`exists_isNashFor_of_not_keepsRefining`](Reports/QuestionsFail.lean#L563), with [`RepeatedProblem.RareChanges.isOptimal`](Reports/RareChanges.lean#L137) |
| Proposition OA.3 | [`QueueInformation.isSequentiallyOptimal_rule`](OnlineAppendix/QueueEquilibrium.lean#L205), [`exists_summable_forecast_errors_with_posteriors`](OnlineAppendix/QueueInformation.lean#L325), [`exists_summable_forecast_errors`](OnlineAppendix/QueueInformation.lean#L346) |
| Lemma OA.1 | [`CommonBelief.ae_liminf_limsup_state_first`](DiffusePriors/AskBounds.lean#L549), [`CommonBelief.ae_liminf_limsup`](DiffusePriors/AskBounds.lean#L560) |
| Proposition OA.4 | [`Economy.HasIndex.ae_Γat_eq_zero_iff`](OnlineAppendix/PriceIndex.lean#L190), [`Economy.HasIndex.nonempty_fixedPoints`](OnlineAppendix/PriceIndex.lean#L285), [`Economy.HasIndex.isCompact_fixedPoints`](OnlineAppendix/PriceIndex.lean#L298), [`Economy.HasIndex.mem_W_iff`](OnlineAppendix/PriceIndex.lean#L159), [`Economy.HasIndex.tendsto_infDist₁`](OnlineAppendix/PriceIndex.lean#L431), [`Economy.HasIndex.existsUnique_of_contraction`](OnlineAppendix/PriceIndex.lean#L317), [`Economy.HasIndex.dist₁_le_of_contraction`](OnlineAppendix/PriceIndex.lean#L466) |
| Proposition OA.5 | [`Economy.IsNashOver.ae_tendsto_of_contraction`](OnlineAppendix/IndexConvergence.lean#L198), [`Economy.IsNashOver.ae_tendsto_of_indexRange`](OnlineAppendix/IndexConvergence.lean#L226), [`Economy.HasIndex.tendsto_iterate_of_monotone`](OnlineAppendix/IndexLimits.lean#L638) |
| Lemma OA.2 | [`Economy.exists_isNash_myopic`](Existence/Main.lean#L172), [`Economy.exists_isNash_myopic_sales`](Existence/Main.lean#L243), [`Economy.exists_isNash_demandCurve`](Existence/Main.lean#L259) |
| Proposition OA.6 | [`LinkedGoods.not_isAENash_customers`](Existence/NoEquilibriumCustomers.lean#L243), [`LinkedGoods.not_isAENash_sales`](Existence/NoEquilibrium.lean#L254) |
| Proposition OA.7 | [`PublicSales.always_ask_one`](Existence/SalesHide.lean#L57), [`PublicSales.isNash_one`](Existence/SalesHide.lean#L297), [`PublicSales.exists_nash_own_sales`](Existence/OwnSales.lean#L482), [`PublicSales.exists_nash_customers`](Existence/PublicSales.lean#L242) |
| Proposition OA.8 | [`PrivateSales.exists_measurable_gain`](Existence/NoPrivateEquilibrium.lean#L815), [`PrivateSales.exists_gain`](Existence/NoPrivateEquilibrium.lean#L733), [`PrivateSales.not_isAENash_ownS`](Existence/NoPrivateEquilibrium.lean#L852), [`PrivateSales.not_isAENash_ownCminus`](Existence/NoPrivateEquilibrium.lean#L859), [`PrivateSales.exists_nash_customers`](Existence/PrivateSales.lean#L289) |

## Results in the text of Section 4 and of the Online Appendix

| Paper | Lean |
| --- | --- |
| Extension of (16) to a group of nearly optimal sellers | [`Economy.Γat_le_of_group`](Learning/MarketBound.lean#L83), [`Economy.eventually_Γat_lt_of_group`](Learning/MarketBound.lean#L115) |
| Surprise that grows more slowly than time | [`Economy.tendsto_average_Γ`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L311), [`Economy.tendsto_density`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L343), [`Economy.sum_Γ_le_of_power`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L357) |
| Equation (17), and the order of the bound in Theorem 3 | [`Economy.exists_belief_uniform_path`](Learning/Path.lean#L635), [`Economy.surprise_order`](Learning/Path.lean#L699) |
| One demand curve and three paths; tosses of a coin | [`ThreePaths.slow`](../CompetitiveEquilibriumStabilityExamples/Examples/ThreePaths.lean#L270), [`ThreePaths.rare`](../CompetitiveEquilibriumStabilityExamples/Examples/ThreePaths.lean#L312), [`ThreePaths.always`](../CompetitiveEquilibriumStabilityExamples/Examples/ThreePaths.lean#L363), [`Economy.exists_belief_coin`](../CompetitiveEquilibriumStabilityExamples/Examples/ThreePaths.lean#L407) |
| Recovery under a permanent shock and examples where prices keep changing | [`Economy.exists_prior_recovers`](Learning/PriorsOnPaths.lean#L109), [`Economy.isNash_of_competitive`](Learning/PriorsOnPaths.lean#L147), [`Alternating.exists_nash`](Learning/PriorsOnPaths.lean#L300) |
| Section 4.3: independent draws. OA.2.2: finite reports and interval partitions | [`IndependentDraws.isNash`](Reports/FiniteReports.lean#L149), [`FixedCode.exists_isNash_stuck`](Reports/FiniteReports.lean#L518), [`exists_isNash_stuck_of_intervals`](Reports/FiniteReports.lean#L215) |
| OA.2.1: telling sellers a price increase | [`View.sum_abs_ask_sub_le_of_seesReport`](Reports/PriceReports.lean#L337), [`Economy.sum_Γat_le_of_report`](Reports/PriceReports.lean#L449), [`Economy.sum_Γat_le_of_list`](Reports/PriceReports.lean#L465) |
| Section 4.3: telling sellers the marginal value | [`Economy.sum_Γ_le_of_marginal`](Reports/OtherReports.lean#L172) |
| Section 4.3: (C) and (C⁻) compared with `Y = 1 + d r^N` | [`ManySteps.isNash_stay_cminus`](Reports/LearnOnce.lean#L351), [`ManySteps.exists_nash_learn_c`](Reports/LearnOnce.lean#L403), [`ManySteps.tendsto_of_isNash`](Reports/LearnOnce.lean#L458) |
| Equation (18): expected errors and entropy | [`Economy.IsNashAlong.lintegral_sum_Γ_le_entropy`](Prediction/Entropy.lean#L441), [`Economy.IsNashAlong.lintegral_tsum_Γ_le_of_permanent`](Prediction/Entropy.lean#L516) |
| Section 4.4: at most `N_T` histories, and convergence almost surely | [`Economy.IsNashAlong.ae_tendsto_average_Γ`](Prediction/AverageErrors.lean#L182), [`Economy.IsNashAlong.ae_tendsto_Γ_of_countable_histories`](Prediction/AverageErrors.lean#L286), [`Economy.IsNashAlong.lintegral_sum_Γ_le`](Prediction/CoarseInformation.lean#L312) |
| Equations (OA.5) and (OA.6): pricing errors and forecasts of a statistic | [`reading`](Prediction/Statistic.lean#L41), [`Economy.IsNashAlong.ae_Γat_le_forecast`](Prediction/ForecastErrors.lean#L771) |
| Equation (OA.7): the size of forecast errors | [`Economy.IsNashAlong.lintegral_Γat_sq_le`](Prediction/ForecastSize.lean#L438), [`Economy.IsNashAlong.ae_tendsto_Γat_of_summable`](Prediction/ForecastSize.lean#L459) |
| Equation (20): the limit points of prices | [`Economy.UniformPricing.contacts`](DiffusePriors/Boxes.lean#L100), [`Economy.UniformPricing.selfJustifiedAt`](DiffusePriors/SelfJustified.lean#L370) |
| OA.1.1: failure with symmetric steps | [`EqualSteps.half_unsold`](../CompetitiveEquilibriumStabilityExamples/Recovery/EqualSteps.lean#L213) |
| OA.2.3: constant prices do not help if the questions miss some errors | [`exists_isNashFor_constant_of_not_keepsRefining`](Reports/QuestionsFail.lean#L619) |
| OA.5.1: prices are uniform if all stock sells from the outset | [`Economy.IsNashAlong.uniform_of_fullSales`](DiffusePriors/UniformAsks.lean#L358) |
| OA.5.2: complete loss of sales at high asks in a two-good economy | [`WideRange.exists_two_goods`](DiffusePriors/WideRange.lean#L687) |
| OA.6: a convergence criterion and a Nash equilibrium with price dispersion | [`Economy.DispersedPricing.tendsto_of_ranges`](DiffusePriors/DispersedPrices.lean#L600), [`DispersedEquilibrium.exists_dispersed_equilibrium`](../CompetitiveEquilibriumStabilityExamples/DiffusePriors/DispersedEquilibrium.lean#L517) |

## Other examples and remarks

| Paper | Lean |
| --- | --- |
| Introduction and after Theorem 2: the baker | [`Baker.isNash_stay_iff`](Reports/LearnOnce.lean#L228), [`Baker.exists_nash_learn`](Reports/LearnOnce.lean#L258) |
| Section 2.3: asks of `1.20` and `1.30`. After Lemma 5: many customers turned away, but a small error | [`TwoAsks.half_half`](../CompetitiveEquilibriumStabilityExamples/Examples/DispersedAsks.lean#L127), [`TwoAsks.many_turned_away`](../CompetitiveEquilibriumStabilityExamples/Examples/DispersedAsks.lean#L172) |
| Section 2.3: `Γ` is not the distance to equilibrium | [`CubicGood.Γ_eq`](../CompetitiveEquilibriumStabilityExamples/Examples/PricingErrors.lean#L94), [`CubicGood.summable_Γ_not_summable_dist`](../CompetitiveEquilibriumStabilityExamples/Examples/PricingErrors.lean#L103), [`Economy.exists_dist_le_Γ_of_contDiffAt`](../CompetitiveEquilibriumStabilityExamples/Examples/PricingErrors.lean#L299) |
| Footnote in Section 2.5: sellers observe posted prices only for their own good | [`Economy.sum_Γ_le_ownPrices`](Reports/OtherReports.lean#L43), [`Economy.tendsto_Γ_ownPrices`](Reports/OtherReports.lean#L59) |
| Definition 2: examples and derivatives; any clearing prices belong to some economy; shifts of demand | [`KinkedGood.isRegular`](../CompetitiveEquilibriumStabilityExamples/Examples/RegularExamples.lean#L102), [`Economy.fderiv_residual`](../CompetitiveEquilibriumStabilityExamples/Examples/RegularExamples.lean#L134), [`clearingEconomy`](../CompetitiveEquilibriumStabilityExamples/Examples/RegularExamples.lean#L51), [`Economy.exists_shift`](../CompetitiveEquilibriumStabilityExamples/Examples/RegularExamples.lean#L234) |
| Figure 1: two substitutes | [`TwoSubstitutes.W_eq`](DiffusePriors/TwoSubstitutes.lean#L85), [`TwoSubstitutes.excessDemand_iff`](DiffusePriors/TwoSubstitutes.lean#L100), [`TwoSubstitutes.stays`](DiffusePriors/TwoSubstitutes.lean#L115), [`TwoSubstitutes.tendsto_of_ode`](DiffusePriors/TwoSubstitutes.lean#L232) |
| Footnotes to Corollary 1 | [`Economy.not_guaranteesRecovery_of_frequently`](Recovery/Rules.lean#L324), [`RuleExamples.guaranteesRecovery_minRule`](../CompetitiveEquilibriumStabilityExamples/Examples/RuleExamples.lean#L210), [`RuleExamples.not_settled_testRule`](../CompetitiveEquilibriumStabilityExamples/Examples/RuleExamples.lean#L307) |
| Sections 4.2 and OA.8, existence of nearly optimal rules | [`View.exists_isNearOptimal`](Learning/NearlyOptimalRules.lean#L39) |
| OA.10: the factor `1/(1-β)` is needed | [`Patience.isOptimal_rule`](Reports/Patience.lean#L422), [`Patience.exists_lt_sum_Γ`](Reports/Patience.lean#L543) |
| Proposition 2: how fast surprise grows, and why `ln (1/μ)` is the right order | [`TwoGoods.surprise_first`](DiffusePriors/DigitSurprise.lean#L136), [`TwoGoods.surprise_second`](DiffusePriors/DigitSurprise.lean#L163), [`TwoGoods.exists_finite_prior_sharp`](DiffusePriors/DigitSurprise.lean#L235) |
| Footnote after Theorem 6: prices far from equilibrium | [`Economy.exists_le_Γ_of_far`](ChangingEconomies/LongRun.lean#L82), [`Economy.eventually_average_far_lt`](ChangingEconomies/LongRun.lean#L107) |
| Section 6: moves by excess demand | [`Economy.move_eq`](../CompetitiveEquilibriumStabilityExamples/Examples/RegularExamples.lean#L263), [`DemandCurve.excess_and_move`](../CompetitiveEquilibriumStabilityExamples/Examples/RegularExamples.lean#L288) |
| Footnote in Section 6: prices that alternate if firms hold demand fixed, but converge under (C) | [`HoldingDemandFixed.posted_eq`](Textbook/HoldingDemandFixed.lean#L107), [`HoldingDemandFixed.tendsto_of_isNash`](Textbook/HoldingDemandFixed.lean#L211), [`HoldingDemandFixed.exists_equilibrium`](Textbook/HoldingDemandFixed.lean#L314) |
| Section 6: Scarf's example under continuous adjustment | [`Scarf.isLyapunovStable`](Textbook/ScarfCycles.lean#L282), [`Scarf.cycles`](Textbook/ScarfCycles.lean#L416), [`Scarf.bounds_needed`](Textbook/ScarfCycles.lean#L49) |
| Section 6: the equilibrium of Proposition 2 is stable under the textbook process | [`TwoGoods.isAsymptoticallyStableAt`](DiffusePriors/LocalStability.lean#L209) |
| After Proposition OA.7, and its footnote | [`PublicSales.ae_average_distance`](Existence/PublicSalesRemarks.lean#L93), [`PublicSales.exists_near_equilibrium`](Existence/PublicSalesRemarks.lean#L331), [`PublicSales.isNash_one_ownSales`](Existence/SalesHide.lean#L309) |
| Footnote to Proposition OA.8: the firms that can gain may be few | [`PrivateSales.others_gain_le`](Existence/SmallGroup.lean#L300), [`PrivateSales.gainers_subset`](Existence/SmallGroup.lean#L349) |
| OA.4: sharpness of the exponent in (OA.7) | [`SquaredError.isNash`](OnlineAppendix/SquaredError.lean#L369), [`SquaredError.exists_lt`](OnlineAppendix/SquaredError.lean#L176) |
| OA.7.3: index convergence for a map that is not a contraction | [`IndexExample.ae_tendsto`](OnlineAppendix/IndexExample.lean#L255), [`IndexExample.isNashOver`](OnlineAppendix/IndexExample.lean#L490) |

## Related results and extensions

The [extension index](../docs/extensions.md) lists these results by economic topic.
The [scope notes](../docs/model-and-scope.md) distinguish pathwise and probabilistic results.

* `Extensions/PermanentShortage` shows that sellers can optimally keep asking `p` even if they give positive
  probability to every finite prefix of the realised conditions. This applies when no good is in excess supply
  at `p` and each price exceeds cost by at least `κ` (`Economy.exists_permanent_shortage`).
* `Extensions/CommonPriorShortage` constructs Nash equilibria under a common prior. In
  `Economy.exists_commonPrior_shortage`, the economy almost surely switches to a state in which `p` clears
  every market. A path with a perpetual strict shortage has probability zero. In
  `Economy.exists_commonPrior_recurring_shortage`, independent draws can make strict shortages recur almost
  surely, for instance when one branch always selects a fixed state with a strict shortage at `p`.
* `Prediction/CoarseInformation`: convergence for countably many histories under absolute continuity,
  and an expected error bound for finitely many histories under uniform domination (`Economy.ae_tendsto_Γ_of_countable`, `Economy.lintegral_sum_Γ_le`).
* `ChangingEconomies/LongRun`: a pathwise version of Theorem 6(i) for an irreducible chain. The entropy rate
  bounds the long-run average pricing error almost surely up to a constant factor
  (`Economy.ae_limsup_average_Γ_le`).
* `Extensions/ContinuumGoods` allows any set of goods (`Economy.nonempty_W_of_continuous`, `Economy.tendsto_Γat`,
  `Economy.sum_lintegral_Γat_le`).
* `Extensions/ContinuumLearning` treats a continuum of goods and economies under weaker belief assumptions
  (`Economy.tsum_lintegral_Γat_le_of_alike`, `Economy.IsNashOver.ae_tendsto_of_countable`).

## Scope and differences in the proofs

* **Theorem 2.** Part (iii) gives nearby prices satisfying the incentive inequalities and strict
  excess demand in every market. To apply part (ii), those prices must also clear in an old state.
* **Theorem 3 and Corollary 2.** The individual estimate uses the marginal value. The market
  estimate uses the clearing price. The probability in Corollary 2(i) is the mass of all paths
  giving the same observations under the rule (`View.alike`). Positive mass on the true path
  suffices. Convergence to the competitive set additionally uses eventual constancy and continuity.

* **Joint measurability.** Proposition 3, Theorem 5, equations (18), (OA.6) and (OA.7), and Lemma OA.1
  use pricing rules jointly measurable in the seller and history (`JointlyMeasurable`).
  For (OA.6) and (OA.7), `exists_isForecast` supplies jointly measurable conditional laws when
  the extra signal space has a countably generated σ-algebra. This includes the case without extra signals.
  For Proposition OA.5, `Economy.MeasurablePlay` lists the measurability hypotheses.
* **Continuation optimality in Lemma 6, Proposition 3 and Theorem 5.** At `β = 0`, checking only histories of positive probability can miss
  every continuation when the history distribution has no atoms. A regular posterior and sequential
  optimality imply the continuation payoff comparisons on measurable sets of histories for all `0 ≤ β < 1`.
  See `View.IsSequentiallyOptimal.isOptimalAE` and `View.IsSequentiallyOptimal.isOptimalAE_map`
  in `DiffusePriors/Posterior`. The latter transports the result from a state space to beliefs
  about market conditions. `Economy.IsSequentiallyOptimal.isOptimalAE` specialises this to the
  permanent state in Proposition 2. At `0 < β < 1`, the comparison at the initial date
  already implies the eventwise inequalities by `View.IsOptimal.isOptimalAE`.
* **Full sales in OA.5.1.** With full sales at every date, induction gives almost all sellers
  of a good a common history. They can evaluate other sellers’ rules there and detect a
  profitable increase below the highest posted price. `IsNashAlong.uniform_of_fullSales`
  needs identification of demand only for `β > 0`. At `β = 0`, continuation optimality
  at each date suffices for the profit comparison.
* **Corollary 4.** Monotonicity of conditional clearing prices and uniqueness suffice for the
  boxes to shrink. For dispersed asks the separate comparison in (22) is still needed to
  apply Theorem 5. Monotonicity of the clearing map on schedules implies that comparison.
* **Finite reports.** `Market.IsReport` in `Reports/Equilibrium` requires reports to preserve
  the actual market conditions used to compute profits. Given a date and ask, only that period's
  conditions affect the message. `Economy.isNashFor_view_iff` recovers the usual Nash definition.
* **Proposition 1.** In the alternative market conditions, the proof replaces the paper's slanted
  schedule with uniform offers at `a`. Along with posted prices, sellers may observe any measurable
  function of their own sales and turnaways and any extra signal allowed by the model.
* **Theorem 6(ii).** In Step 4, for each of the next `n` periods the proof bounds the probability that
  the state is `θ₁` and all stock has been sold. The paper uses the probability of the first change.
* **Theorem OA.1(ii).** The prior puts mass `2 ρ_n` on state `n` directly. Conditioning on
  `N ≥ n` can only raise this probability, so the lower bound used in the incentive calculation
  still holds. The numbered states start at zero.
* **Proposition OA.3.** A diffuse prior gives each individual state probability zero. In the example,
  the sum of the markets’ mean conditional absolute differences is `β / 9` over all dates
  for `0 < β < 1`. The posterior construction in `OnlineAppendix/QueuePosterior` proves invariance
  under resampling each unobserved future draw. This gives optimality even inside a block.
* **Proposition OA.4.** The feasibility bounds on `C_j` and the bounds on `G_j` hold for every good.
  The contraction argument requires the Lipschitz bound on `C_j` only for almost every good.
  The index can take values in any finite-dimensional real normed space.
* **Proposition OA.5.** The proof compares units at the same quantile at two dates. In condition (ii)
  the initial interval need not contain its own image. On a given path, the convergence results in
  `OnlineAppendix/IndexLimits` use integrability of `V_j` only to obtain convergence in `Economy.dist₁`.
  The index and almost every seller's ask converge under the other assumptions.
* **Proposition OA.8.** The three initial draws determine the path almost surely. This yields
  a measurable version of expected payoff across firms directly from observed asks. The set
  of firms able to gain at least `3 / 1000` contains a measurable subset of positive volume.

## Outside the formalisation

* The drawing in Figure 1. The two-good example and its price dynamics are formalised.
* Remarks that interpret a result or compare it with the literature.
* The footnote to Theorem 1 on rules with random draws. It says to apply the theorem draw by draw.
* In OA.2.3 Lean constructs the constant-price counterexample for questions fixed by date.
  The paper extends it to questions chosen from past posted prices. The public history consists
  entirely of ones in every state, even after a single seller deviates.
