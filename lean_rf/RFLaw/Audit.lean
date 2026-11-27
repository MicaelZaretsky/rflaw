/-
  RFLaw.Audit — Полный машинный аудит аксиом (`#print axioms`) для всех содержательных
  универсальных теорем и конструктивных опровержений проекта RFLaw v2.
  Единичные числовые проверки и `#guard` вынесены в `RFLaw/Tests.lean`.
-/

import RFLaw

-- 1. Core.Date (зависимый тип валидной календарной даты и перенос сроков)
#print axioms RFLaw.Core.Date.ValidDate.toYMD_injective
#print axioms RFLaw.Core.Date.toYMD_lt_nextDay
#print axioms RFLaw.Core.Date.toYMD_le_addDays
#print axioms RFLaw.Core.Date.toYMD_lt_addOneMonth
#print axioms RFLaw.Core.Date.le_periodStartOnOrAfter
#print axioms RFLaw.Core.Date.isPeriodStart_periodStartOnOrAfter
#print axioms RFLaw.Core.Date.toYMD_le_shiftToNextWorkingDay

-- 2. Core.Temporal (5 темпоральных шлюзов РФ и ст. 10 УК РФ)
#print axioms RFLaw.Core.Temporal.taxWorsening_entryIsPeriodBoundary
#print axioms RFLaw.Core.Temporal.notEffectiveBeforePublication
#print axioms RFLaw.Core.Temporal.foivWithoutMinyustVoid
#print axioms RFLaw.Core.Temporal.notEffectiveOnOrAfterRepeal
#print axioms RFLaw.Core.Temporal.taxNotEffectiveBeforeArt5Floor
#print axioms RFLaw.Core.Temporal.mandatory247OnlyAfterWindow
#print axioms RFLaw.Core.Temporal.selectArt10Sanction_neverWorsens

-- 3. Core.Hierarchy (конституционная решётка, антисимметричность и ПКС № 13-П)
#print axioms RFLaw.Core.Hierarchy.resolveConflict_antisymm
#print axioms RFLaw.Core.Hierarchy.resolveConflict_self_unresolved
#print axioms RFLaw.Core.Hierarchy.resolveConflictOnDate_antisymm
#print axioms RFLaw.Core.Hierarchy.ks13P_specialFzBeatsCode
#print axioms RFLaw.Core.Hierarchy.subjectArt73BeatsFz
#print axioms RFLaw.Core.Hierarchy.presDecreeBeatsSubjectOutsideArt73
#print axioms RFLaw.Core.Hierarchy.sameDayResolvedByEoOrder

-- 4. Blanket.Amendments (омнибусы и бланкетные отсылки)
#print axioms RFLaw.Blanket.Amendments.disjointTargetPatchesCommute
#print axioms RFLaw.Blanket.Amendments.nonCommutativeSameArticle
#print axioms RFLaw.Blanket.Amendments.sameDateUnresolvableWithoutEo
#print axioms RFLaw.Blanket.Amendments.eoOrderResolvesSameDayConflict
#print axioms RFLaw.Blanket.Amendments.deadBlanketNeverValid
#print axioms RFLaw.Blanket.Amendments.repealNoteNeverBroken

-- 5. NormLogic.Semantics (сильная 3-значная логика Клини, NNF, упрощение и оценка норм)
#print axioms RFLaw.NormLogic.evalCmp_negate
#print axioms RFLaw.NormLogic.toNNF_preserves_truth
#print axioms RFLaw.NormLogic.toNNF_idempotent
#print axioms RFLaw.NormLogic.simplifyFormula_preserves_truth
#print axioms RFLaw.NormLogic.evalNorm_inactive_notEffective
#print axioms RFLaw.NormLogic.evalNorm_hartPremise_blocksAuto
#print axioms RFLaw.NormLogic.evalNorm_falsePremise_notTriggered
#print axioms RFLaw.NormLogic.evalNorm_exceptionBlocks

-- 6. NormLogic.Consistency (непротиворечивость корпуса, бланкеты во времени и ПП № 96 v2)
#print axioms RFLaw.NormLogic.effectsConflict_symm
#print axioms RFLaw.NormLogic.conflictWitness_refutes_consistency
#print axioms RFLaw.NormLogic.conflictWitness_has_active_pair
#print axioms RFLaw.NormLogic.brokenTemporalBlanket_sound
#print axioms RFLaw.NormLogic.substantiveCalc_noTermFalsePositive
#print axioms RFLaw.NormLogic.citizenRight_noDiscretionFlag

-- 7. Semantic.FamilySec39 (аксиоматическая невозможность п. 2 ст. 39 СК РФ)
#print axioms RFLaw.Semantic.FamilySec39.art39p2_axioms_inconsistent
#print axioms RFLaw.Semantic.FamilySec39.art39p1_equalSplit_valid

-- 8. NKRF v2 (округление, монотонность шкалы, взносы МСП, УСН-6, НДС, гистерезис)
#print axioms RFLaw.NKRF.roundArt52_49Down
#print axioms RFLaw.NKRF.roundArt52_50Up
#print axioms RFLaw.NKRF.calcVatIncludedKop_le_gross
#print axioms RFLaw.NKRF.steppedTax_zeroOnZero
#print axioms RFLaw.NKRF.steppedTax_monotone_in_income
#print axioms RFLaw.NKRF.ndfl_appliedDed_le_salary
#print axioms RFLaw.NKRF.Theorems.usn6_employer_deduction_capped_50pct
#print axioms RFLaw.NKRF.Theorems.usn6_soleProp_deduction_bounded
#print axioms RFLaw.NKRF.Theorems.mspMonthMil_le_generalMonthMil
#print axioms RFLaw.NKRF.Theorems.vatIncluded_netBase_le_gross
#print axioms RFLaw.NKRF.Theorems.hyst12Q_blocksUntil12AndOpensAfter

-- 9. Core.Bitemporal (двумерная применимость (tFact, tEval), ПКС exTunc/proFuturo, ППВС)
#print axioms RFLaw.Core.Bitemporal.worseningTax_neverRetroactive
#print axioms RFLaw.Core.Bitemporal.ksExTunc_blocksAfterDecision
#print axioms RFLaw.Core.Bitemporal.ksProFuturo_blocksAfterGrace
#print axioms RFLaw.Core.Bitemporal.ksProFuturo_preservesDuringGrace
#print axioms RFLaw.Core.Bitemporal.vsPlenum_noRetroWithoutClause
#print axioms RFLaw.Core.Bitemporal.bitemporal_diagonal_eq_unitemporal

-- 10. NormLogic.CompleteProver (клеточное разбиение порогов и полный ядровый решатель)
#print axioms RFLaw.NormLogic.snapInt_preserves_cmp
#print axioms RFLaw.NormLogic.evalNorm_snapEnvFor
#print axioms RFLaw.NormLogic.proveCorpusConsistent_sound
#print axioms RFLaw.NormLogic.proveCorpusConsistent_witness_refutes
#print axioms RFLaw.NormLogic.isNormDeadDec_sound

-- 11. NormLogic.BillRepair (синтезатор минимальных поправок и гарантия непротиворечивости)
#print axioms RFLaw.NormLogic.carveOut_blocks_when_guard_true
#print axioms RFLaw.NormLogic.isCleanCorpus_sound
#print axioms RFLaw.NormLogic.synthesizeRepairPlan_sound

-- 12. VerifiedBills (прямые ядровые теоремы на корпусах законопроектов без Z3)
#print axioms RFLaw.VerifiedBills.nkrfBase2026_kernelConsistent
#print axioms RFLaw.VerifiedBills.nkrfDraft2026_kernelRefuted
#print axioms RFLaw.VerifiedBills.nkrfRepaired2026_kernelConsistent
#print axioms RFLaw.VerifiedBills.deadSubsidyNorm_kernelUnreachable

-- 13. Mechanism.TaxTrilemma (трилемма налогового механизма и бесшовные маржинальные шкалы)
#print axioms RFLaw.Mechanism.tax_trilemma_impossibility
#print axioms RFLaw.Mechanism.flatPlusFixed_splitProof
#print axioms RFLaw.Mechanism.cliffVat_violates_netMonotone
#print axioms RFLaw.Mechanism.cliffVat_massive_splitting_gain
#print axioms RFLaw.Mechanism.marginalScale_netMonotone
#print axioms RFLaw.Mechanism.marginalScale_splitProofWithCost
#print axioms RFLaw.Mechanism.seamlessVat2026_netMonotone
#print axioms RFLaw.Mechanism.seamlessVat2026_splitBound

-- 14. ProofCarrying.Certificate (доказательные сертификаты Карри–Ховарда и защита от фальсификации)
#print axioms RFLaw.ProofCarrying.checkFormulaTrue_sound
#print axioms RFLaw.ProofCarrying.checkFormulaFalse_sound
#print axioms RFLaw.ProofCarrying.checkDefeaterRefutation_sound
#print axioms RFLaw.ProofCarrying.verifyCert_sound
#print axioms RFLaw.ProofCarrying.tampered_date_rejected

-- 15. Social.UniversalBenefit (ловушка бедности ПП № 2330 и бесшовное единое пособие)
#print axioms RFLaw.Social.universalBenefit_povertyTrap
#print axioms RFLaw.Social.universalBenefit_depositCliff
#print axioms RFLaw.Social.universalBenefit_violates_familyMonotone
#print axioms RFLaw.Social.seamlessBenefit_familyMonotone
#print axioms RFLaw.Social.seamlessBenefit_preserves_poorest
#print axioms RFLaw.Social.seamlessBenefit_default2026_monotone

-- 16. Mechanism.JointTaxBenefit (композиционная стабильность НДФЛ + ПП № 2330 + ПП № 761 ЖКХ)
#print axioms RFLaw.Mechanism.individual_monotone_not_joint_monotone
#print axioms RFLaw.Mechanism.portfolioWithdrawNum_inc
#print axioms RFLaw.Mechanism.joint_tax_benefit_monotone
#print axioms RFLaw.Mechanism.joint_work_incentive_floor
#print axioms RFLaw.Mechanism.seamless_extra_cost_bounded
#print axioms RFLaw.Mechanism.seamless_benefit_zero_above_exit
#print axioms RFLaw.Mechanism.russian_triple_trap_2026
#print axioms RFLaw.Mechanism.joint_russian_reform_2026_monotone

-- 17. NormLogic.AmendmentImpact (полный семантический дифф и верифицированный рефакторинг)
#print axioms RFLaw.NormLogic.winningNorms_snapEnvFor_sub
#print axioms RFLaw.NormLogic.proveNonWorsening_sound
#print axioms RFLaw.NormLogic.proveNonWorsening_witness_refutes
#print axioms RFLaw.NormLogic.proveCorpusEquiv_sound
#print axioms RFLaw.NormLogic.proveCorpusEquiv_witness_refutes
#print axioms RFLaw.NormLogic.nkrf_hike_proven_worsening

-- 18. Social.HousingSubsidy761 (точная квадратичная модель ПП РФ № 761: K = Y/ПМ, имущество, долги ЖКУ)
#print axioms RFLaw.Social.exactOwnShare761_le_linear_below_pm
#print axioms RFLaw.Social.exactOwnShare761_continuous_at_pm
#print axioms RFLaw.Social.exactOwnShare761_inc_bound
#print axioms RFLaw.Social.housing761_quadratic_marginal_double_witness
#print axioms RFLaw.Social.exact761_breaks_naive_50_taper_reform
#print axioms RFLaw.Social.jointExact761_monotone_sharp_bound
#print axioms RFLaw.Social.housing761_court_debt_cliff

-- 19. Blanket.CrossGraph (межотраслевой граф бланкетных зависимостей и транзитивное заражение)
#print axioms RFLaw.Blanket.canReach_refl
#print axioms RFLaw.Blanket.canReach_mono_fuel
#print axioms RFLaw.Blanket.canReach_step_left
#print axioms RFLaw.Blanket.selfLoop_implies_hasCycle
#print axioms RFLaw.Blanket.dangling_in_cascadeAffected
#print axioms RFLaw.Blanket.cascadeAffected_closed_backward
#print axioms RFLaw.Blanket.omnibus_split_preserves_dangling

-- 20. NormLogic.TemporalAmendmentImpact (вечный битемпоральный дифф поправок на всей оси времени ∀ d ≥ d₀)
#print axioms RFLaw.NormLogic.snapDate_props
#print axioms RFLaw.NormLogic.isActEffectiveOn_snapDate
#print axioms RFLaw.NormLogic.winningNorms_snapDate_sub
#print axioms RFLaw.NormLogic.proveForeverNonWorsening_sound
#print axioms RFLaw.NormLogic.proveForeverNonWorsening_witness_refutes
#print axioms RFLaw.NormLogic.proveForeverEquiv_sound
#print axioms RFLaw.NormLogic.timeBomb_amendment_caught_forever

-- 21. Исправления по итогам независимого аудита (5-ФЗ, 247-ФЗ, циклы, сертификаты, 81-ФЗ, ПП 761)
#print axioms RFLaw.Core.Temporal.mandatory247_effectiveIsWindow
#print axioms RFLaw.NormLogic.priorityCycle_refutes_consistency
#print axioms RFLaw.NormLogic.worsensOutcome_self
#print axioms RFLaw.ProofCarrying.verifyCert_no_conflicting_winner
#print axioms RFLaw.Social.universalBenefit_equality_steps
#print axioms RFLaw.Social.housing761_area_exceed_not_disqualifying
