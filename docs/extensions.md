# Extensions of the competitive model

The table gives Lean entry points for the extensions. Names are in the `PostedPrices` namespace.

| Topic | Declarations |
| --- | --- |
| Bounded surprise | [`View.surprise_bounded_iff`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L95) · [`Economy.tsum_Γ_le_of_alike`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L233) |
| Learning to forecast observations | [`Economy.tendsto_Γ_of_foresees`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L204) · [`Economy.tendsto_W_of_foresees`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L268) |
| Learning by a subset of sellers | [`Economy.eventually_Γ_lt`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L127) |
| Time averages of pricing error | [`Economy.average_Γ_le_surprise`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L298) · [`Economy.tendsto_density`](../PostedPrices/Equilibrium/GrainOfTruth.lean#L343) |
| A permanent shortage | [`Economy.exists_permanent_shortage`](../CompetitiveEquilibriumStability/Extensions/PermanentShortage.lean#L252) |
| Shortages under a common prior | [`Economy.exists_commonPrior_shortage`](../CompetitiveEquilibriumStability/Extensions/CommonPriorShortage.lean#L205) · [`Economy.exists_commonPrior_recurring_shortage`](../CompetitiveEquilibriumStability/Extensions/CommonPriorShortage.lean#L296) |
| Countable observation histories | [`Economy.ae_tendsto_Γ_of_countable`](../CompetitiveEquilibriumStability/Prediction/CoarseInformation.lean#L173) · [`Economy.IsNashAlong.ae_tendsto_Γ_of_countable`](../CompetitiveEquilibriumStability/Prediction/CoarseInformation.lean#L297) |
| Expected error with finite reports | [`Economy.lintegral_sum_Γ_le`](../CompetitiveEquilibriumStability/Prediction/CoarseInformation.lean#L200) · [`Economy.IsNashAlong.tendsto_average_lintegral_Γ`](../CompetitiveEquilibriumStability/Prediction/CoarseInformation.lean#L330) |
| Entropy bounds | [`Economy.IsNashAlong.lintegral_sum_Γ_le_entropy`](../CompetitiveEquilibriumStability/Prediction/Entropy.lean#L441) · [`Economy.IsNashAlong.lintegral_tsum_Γ_le_of_permanent`](../CompetitiveEquilibriumStability/Prediction/Entropy.lean#L516) |
| Good-specific pricing errors | [`Economy.sum_Γat_le`](../CompetitiveEquilibriumStability/Extensions/ContinuumGoods.lean#L221) · [`Economy.tendsto_Γat`](../CompetitiveEquilibriumStability/Extensions/ContinuumGoods.lean#L237) |
| Integration over goods | [`Economy.sum_lintegral_Γat_le_lintegral`](../CompetitiveEquilibriumStability/Extensions/ContinuumGoods.lean#L275) · [`Economy.tendsto_lintegral_Γat_of_integrable`](../CompetitiveEquilibriumStability/Extensions/ContinuumGoods.lean#L310) · [`Economy.IsNashOver.tsum_lintegral_Γat_le_lintegral`](../CompetitiveEquilibriumStability/Extensions/ContinuumGoods.lean#L383) |
| The product topology on prices | [`Economy.nonempty_W_of_continuous`](../CompetitiveEquilibriumStability/Extensions/ContinuumGoods.lean#L89) · [`Economy.tendsto_W_of_Γat`](../CompetitiveEquilibriumStability/Extensions/ContinuumGoods.lean#L144) · [`Economy.tendsto_uni_of_Γat`](../CompetitiveEquilibriumStability/Extensions/ContinuumGoods.lean#L161) |
| A price index | [`Economy.HasIndex.tendsto_prices`](../CompetitiveEquilibriumStability/OnlineAppendix/PriceIndex.lean#L449) · [`Economy.HasIndex.existsUnique_of_contraction`](../CompetitiveEquilibriumStability/OnlineAppendix/PriceIndex.lean#L317) |
| Continua of goods and states | [`Economy.tsum_lintegral_Γat_le_of_alike`](../CompetitiveEquilibriumStability/Extensions/ContinuumLearning.lean#L100) · [`Economy.IsNashOver.tendsto_average`](../CompetitiveEquilibriumStability/Extensions/ContinuumLearning.lean#L400) |
