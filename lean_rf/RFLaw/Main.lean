/-
  RFLaw.Main — Нативный CLI (`rf_cli.exe`) для пакетной сертификации коллизий и бланкетов
  на корпусах `.rflaw`, верификации темпоральных барьеров и налоговых расчётов v2.
-/

import RFLaw

namespace RFLaw.Main
open RFLaw.Core.Date
open RFLaw.Core.Temporal
open RFLaw.Core.Bitemporal
open RFLaw.Core.Hierarchy
open RFLaw.Blanket
open RFLaw.NormLogic
open RFLaw.NormLogic.DSL
open RFLaw.NKRF
open RFLaw.Mechanism
open RFLaw.ProofCarrying
open RFLaw.Social

private def b01 (b : Bool) : String := if b then "1" else "0"

private def denialCode : BenefitDenialReason → String
  | .none             => "NONE"
  | .noChildren       => "NO_CHILDREN"
  | .incomeAbovePM    => "INCOME_ABOVE_PM"
  | .depositAbovePM   => "DEPOSIT_ABOVE_PM"
  | .belowMinMrotRule => "BELOW_MIN_MROT"

private def conflictKindCode : ConflictKind → String
  | .deonticDeadlock    => "DEONTIC_DEADLOCK"
  | .rateCollision      => "RATE_COLLISION"
  | .validityCollision  => "VALIDITY_COLLISION"
  | .rightVsProhibition => "RIGHT_VS_PROHIBITION"
  | .priorityCycle      => "PRIORITY_CYCLE"

private def pp96Code : PP96Factor → String
  | .wideDiscretionNoTerm => "PP96_NO_TERM"
  | .competenceByVprave   => "PP96_VPRAVE"
  | .openFoivBlanket      => "PP96_OPEN_FOIV"
  | .linguisticVagueness  => "PP96_LINGUISTIC"

private def parseBoolPairs (s : String) : List (String × Bool) :=
  let t := s.trim
  if t == "NONE" || t.isEmpty then []
  else
    (t.splitOn ";").filterMap (fun item =>
      match item.splitOn "=" with
      | [k, v] => some (k.trim, v.trim == "1" || v.trim == "true")
      | _ => none)

private def parseIntPairs (s : String) : List (String × Int) :=
  let t := s.trim
  if t == "NONE" || t.isEmpty then []
  else
    (t.splitOn ";").filterMap (fun item =>
      match item.splitOn "=" with
      | [k, v] => v.trim.toInt?.map (fun iv => (k.trim, iv))
      | _ => none)

private def parseNatListCsv (s : String) : Option (List Nat) :=
  let parts := s.trim.splitOn ","
  parts.mapM (fun x => x.trim.toNat?)

private def parseMonthsSpec (s : String) : Option (List MonthlyBizInput) :=
  let t := s.trim
  if t.startsWith "UNIFORM:" then
    match (t.drop 8).splitOn ":" with
    | [gS, eS, vS, oS] =>
        match gS.toNat?, eS.toNat?, vS.toNat?, oS.toNat? with
        | some g, some e, some v, some o => some (uniformYearMonths g e v o)
        | _, _, _, _ => none
    | _ => none
  else
    (t.splitOn ";").mapM (fun mStr =>
      match mStr.splitOn "," with
      | [gS, eS, vS, oS] =>
          match gS.trim.toNat?, eS.trim.toNat?, vS.trim.toNat?, oS.trim.toNat? with
          | some g, some e, some v, some o =>
              some { grossRevenueKop := g, nonWageExpenseKop := e, inputVatKop := v, osValueKop := o }
          | _, _, _, _ => none
      | _ => none)

private def parseReceiptsSpec (s : String) : Option (List NpdReceipt) :=
  let t := s.trim
  if t.isEmpty || t == "NONE" then some []
  else
    (t.splitOn ";").mapM (fun item =>
      match item.splitOn ":" with
      | [kS, aS] =>
          match aS.trim.toNat? with
          | some amt =>
              let kind := if kS.trim == "F" then NpdClientKind.individual else NpdClientKind.legalEntity
              some { clientKind := kind, amountKop := amt }
          | none => none
      | _ => none)

private def formatWitness (wit : PartialEnv) : String × String :=
  let bKeys := dedupStr (wit.bVals.map (·.1))
  let iKeys := dedupStr (wit.iVals.map (·.1))
  let bItems := bKeys.filterMap (fun k => (wit.lookupBool k).map (fun b => s!"{k}={b01 b}"))
  let iItems := iKeys.filterMap (fun v => (wit.lookupInt v).map (fun x => s!"{v}={x}"))
  let bStr := if bItems.isEmpty then "NONE" else String.intercalate ";" bItems
  let iStr := if iItems.isEmpty then "NONE" else String.intercalate ";" iItems
  (bStr, iStr)

private def formatRepairAction : RepairAction → String
  | .addLexSpecialis s g       => s!"LEX_SPECIALIS({s}>{g})"
  | .addCarveOutException t f  => s!"CARVE_OUT({t},{printFormula f})"
  | .alignEntryDate nid dt     => s!"ALIGN_ENTRY({nid},{dt})"
  | .removeDeadNorm nid        => s!"REMOVE_DEAD({nid})"

private def parseRetroSpec (s : String) : Option RetroClause :=
  let t := s.trim
  if t == "NONE" then some .none
  else if t == "CRIM_ART10" then some .criminalMitigating
  else if t.startsWith "TAX_SINCE:" then
    (ValidDate.parseIso? (t.drop 10)).map RetroClause.taxImprovingSince
  else none

private def parseKsSpec (s : String) : Option (Option KsOverride) :=
  let t := s.trim
  if t == "NONE" then some none
  else if t.startsWith "EX_TUNC:" then
    (ValidDate.parseIso? (t.drop 8)).map (fun d => some (.exTunc d))
  else if t.startsWith "PRO_FUTURO:" then
    match (t.drop 11).splitOn ":" with
    | [d1, d2] =>
        match ValidDate.parseIso? d1, ValidDate.parseIso? d2 with
        | some kd, some gr => some (some (.proFuturo kd gr))
        | _, _ => none
    | _ => none
  else none

private def parseVsSpec (s : String) : Option (Option VsPlenumOverride) :=
  let t := s.trim
  if t == "NONE" then some none
  else if t.startsWith "PLENUM:" then
    match (t.drop 7).splitOn ":" with
    | [dS, flagS] =>
        match ValidDate.parseIso? dS with
        | some pd =>
            let hasRetro := flagS == "RETRO"
            some (some { plenumDate := pd, hasRetroReviewClause := hasRetro, overridesAct := true })
        | none => none
    | _ => none
  else none

private def handleFileCmd (corpusPath dateStr : String) (fn : List LegalNorm → ValidDate → String) :
    IO String := do
  match ValidDate.parseIso? dateStr with
  | none => return s!"ERR\tBAD_DATE\t{dateStr}"
  | some dt =>
      try
        let txt ← IO.FS.readFile corpusPath
        match parseCorpusDsl txt with
        | .error msg => return s!"ERR\tPARSE_DSL\t{msg}"
        | .ok corpus => return fn corpus dt
      catch e =>
        return s!"ERR\tREAD_FILE\t{e}"

private def processLineIO (line : String) : IO String := do
  let cols := line.splitOn "\t"
  match cols with
  | ["VERIFY_CONFLICT", corpusPath, dateStr, boolsStr, intsStr] =>
      handleFileCmd corpusPath dateStr (fun corpus dt =>
        let env := FactEnv.ofLists (parseBoolPairs boolsStr) (parseIntPairs intsStr)
        let conflicts := findConflictsAt corpus dt env
        let trigIds := (triggeredNorms corpus dt env).map (·.normId)
        let winIds := (winningNorms corpus dt env).map (·.normId)
        let cItems := conflicts.map (fun c => s!"{c.norm1Id}:{c.norm2Id}:{conflictKindCode c.kind}")
        let cStr := if cItems.isEmpty then "NONE" else String.intercalate ";" cItems
        let tStr := if trigIds.isEmpty then "NONE" else String.intercalate "," trigIds
        let wStr := if winIds.isEmpty then "NONE" else String.intercalate "," winIds
        s!"CONFLICTS\t{conflicts.length}\t{cStr}\t{tStr}\t{wStr}")
  | ["CHECK_BLANKETS", corpusPath, dateStr] =>
      handleFileCmd corpusPath dateStr (fun corpus dt =>
        let broken := checkTemporalBlankets corpus dt
        let bItems := broken.map (fun b => s!"{b.srcNormId}->{b.tgtNormId}")
        let bStr := if bItems.isEmpty then "NONE" else String.intercalate ";" bItems
        let ppItems := corpus.map (fun n =>
          let fs := (auditPP96v2 n).map pp96Code
          let fStr := if fs.isEmpty then "NONE" else String.intercalate "," fs
          s!"{n.normId}:{printNormClass n.normClass}:{fStr}")
        let ppStr := if ppItems.isEmpty then "NONE" else String.intercalate ";" ppItems
        s!"CORPUS_AUDIT\t{corpus.length}\t{broken.length}\t{bStr}\t{ppStr}")
  | ["CHECK_ENTRY", kindS, regS, pubS, declS, minyS] =>
      match parseKind kindS, parseRegime regS, ValidDate.parseIso? pubS with
      | .ok k, .ok r, some pub =>
          let decl? := if declS == "NONE" then none else ValidDate.parseIso? declS
          let miny? := if minyS == "NONE" then none else some minyS
          let metaAct : ActMetadata := {
            actId := "CLI", kind := k, regime := r,
            adoptedDate := pub, publishedDate := some pub,
            minyustRegNo := miny?, declaredEffective := decl? }
          let effStr := match effectiveFrom? metaAct with | some d => toString d | none => "NONE"
          let floorStr := toString (minLegalEntry pub r)
          return s!"ENTRY_OK\t{effStr}\t{b01 (violatesEntryFloor metaAct)}\t{floorStr}"
      | _, _, _ => return "ERR\tPARSE_ENTRY"
  | ["BIZ_V2", yrS, objS, vatChoiceS, pmS, prevS, monthsS, empS, wageS, fixedIpS, mspS, prioS, shareS] =>
      match prevS.toNat?, parseMonthsSpec monthsS, empS.toNat?, wageS.toNat?, fixedIpS.toNat?, shareS.toNat? with
      | some prev, some ms, some emp, some wage, some fip, some share =>
          let yr := if yrS == "2026" then TaxYear.y2026 else TaxYear.y2025
          let obj := if objS == "15" then UsnObject.incomeMinusExp15 else UsnObject.income6
          let vc := if vatChoiceS == "22" || vatChoiceS == "20" then VatChoice.standardWithDed else VatChoice.reduced5_7
          let pm := if pmS == "INC" then PriceMode.vatIncluded else PriceMode.vatExcluded
          let res := calcBusinessMonthly {
            year := yr, usnObj := obj, vatChoice := vc, priceMode := pm,
            prevYearIncomeKop := prev, months := ms,
            employeesCount := emp, monthlyWageKop := wage,
            fixedIpInsuranceKop := fip, isMsp := (mspS == "1"),
            priorityOkved := (prioS == "1"), prioRevShareBps := share }
          let lossM := res.usnLossMonth.getD 0
          return s!"BIZ_V2\t{b01 res.keptUsnFullYear}\t{lossM}\t{res.finalVatBps}\t{res.usnNetRevKop}\t{res.osnoNetRevKop}\t{res.usnTaxRub}\t{res.profitTaxRub}\t{b01 res.minTaxTriggered}\t{res.vatPayableKop}\t{res.vatPayableRub}\t{res.insuranceYearKop}\t{res.insuranceYearRub}\t{res.totalBurdenRub}\t{res.netProfitKop}"
      | _, _, _, _, _, _ => return "ERR\tPARSE_BIZ_V2"
  | ["NPD_V2", receiptsS] =>
      match parseReceiptsSpec receiptsS with
      | some rs =>
          let res := calcNpdChrono rs
          let over := match res.status with | .withinNpd => false | .overLimit2400k => true
          return s!"NPD_V2\t{b01 over}\t{res.npdBaseKop}\t{res.excessNdflKop}\t{res.npdTaxRub}\t{res.ndflTaxRub}\t{res.totalTaxRub}"
      | none => return "ERR\tPARSE_NPD_V2"
  | ["NDFL", salS, b6S, divS, kidsS, singleS] =>
      match salS.toNat?, b6S.toNat?, divS.toNat?, kidsS.toNat? with
      | some sal, some b6, some div, some kids =>
          let res := calcNdfl {
            monthlySalaryKop := sal, month6BonusKop := b6,
            dividendsKop := div, numChildren := kids, singleParent := (singleS == "1") }
          return s!"NDFL\t{res.annualSalaryKop}\t{res.appliedDedKop}\t{res.taxSalaryRub}\t{res.taxDividendsRub}\t{res.totalNdflRub}\t{res.netIncomeKop}"
      | _, _, _, _ => return "ERR\tPARSE_NDFL"
  | ["NDFL_M", paysS, divS, kidsS, singleS] =>
      match parseNatListCsv paysS, divS.toNat?, kidsS.toNat? with
      | some pays, some div, some kids =>
          let res := calcNdflMonthly pays div kids (singleS == "1")
          return s!"NDFL\t{res.annualSalaryKop}\t{res.appliedDedKop}\t{res.taxSalaryRub}\t{res.taxDividendsRub}\t{res.totalNdflRub}\t{res.netIncomeKop}"
      | _, _, _ => return "ERR\tPARSE_NDFL_M"
  | ["PROVE_CONSISTENT", corpusPath, dateStr] =>
      handleFileCmd corpusPath dateStr (fun corpus dt =>
        match proveCorpusConsistent corpus dt with
        | .consistent => s!"KERNEL_CONSISTENT\t{corpus.length}"
        | .conflict wit c =>
            let (bStr, iStr) := formatWitness wit
            s!"KERNEL_CONFLICT\t{c.norm1Id}:{c.norm2Id}:{conflictKindCode c.kind}\t{bStr}\t{iStr}")
  | ["PROVE_DEAD", corpusPath, dateStr] =>
      handleFileCmd corpusPath dateStr (fun corpus dt =>
        let deadIds := (corpus.filter (fun n =>
          isActEffectiveOn n.actMeta dt && !normHasOpenTexture n && isNormDeadDec n dt)).map (·.normId)
        let dStr := if deadIds.isEmpty then "NONE" else String.intercalate "," deadIds
        s!"DEAD_NORMS\t{deadIds.length}\t{dStr}")
  | ["SYNTH_REPAIR", modeS, corpusPath, dateStr, outPath] =>
      match ValidDate.parseIso? dateStr with
      | none => return s!"ERR\tBAD_DATE\t{dateStr}"
      | some dt =>
          try
            let txt ← IO.FS.readFile corpusPath
            match parseCorpusDsl txt with
            | .error msg => return s!"ERR\tPARSE_DSL\t{msg}"
            | .ok corpus =>
                let mode := if modeS == "CARVEOUT" then RepairStrategyMode.preferCarveOut else RepairStrategyMode.preferLexSpecialis
                match synthesizeRepairPlan mode corpus dt 16 with
                | none => return "REPAIR_FAIL"
                | some (plan, rep) =>
                    let rendered := (String.intercalate "\n---\n" (rep.map printNormCard)) ++ "\n"
                    IO.FS.writeFile outPath rendered
                    let actsStr := if plan.isEmpty then "NONE" else String.intercalate ";" (plan.map formatRepairAction)
                    return s!"REPAIR_OK\t{plan.length}\t{actsStr}"
          catch e =>
            return s!"ERR\tIO_REPAIR\t{e}"
  | ["CHECK_BITEMPORAL", kindS, regS, pubS, declS, retroS, ksS, vsS, tFactS, tEvalS] =>
      match parseKind kindS, parseRegime regS, ValidDate.parseIso? pubS,
            ValidDate.parseIso? tFactS, ValidDate.parseIso? tEvalS,
            parseRetroSpec retroS, parseKsSpec ksS, parseVsSpec vsS with
      | .ok k, .ok r, some pub, some tF, some tE, some retro, some ks, some vs =>
          let decl? := if declS == "NONE" then none else ValidDate.parseIso? declS
          let metaAct : ActMetadata := {
            actId := "BITEMP", kind := k, regime := r,
            adoptedDate := pub, publishedDate := some pub,
            declaredEffective := decl?, eoOrder := 1 }
          let ba : BitemporalAct := {
            actMeta := metaAct, retro := retro, ksOverride := ks, vsOverride := vs }
          return s!"BITEMPORAL\t{b01 (isApplicableAt ba tF tE)}"
      | _, _, _, _, _, _, _, _ => return "ERR\tPARSE_BITEMPORAL"
  | ["HYST", actS, qS, reqS, relS] =>
      match qS.toNat? with
      | some q =>
          let (st, v) := stepHystQuarter
            { reducedActive := (actS == "1"), quartersElapsed := q }
            (reqS == "1") (relS == "1")
          let (blk, rem) := match v with
            | .allowedStandardVat => (false, 0)
            | .blockedByHyst12Q r => (true, r)
          return s!"HYST\t{b01 st.reducedActive}\t{st.quartersElapsed}\t{b01 blk}\t{rem}"
      | none => return "ERR\tPARSE_HYST"
  | ["PRODUCE_CERT", corpusPath, dateStr, boolsStr, intsStr, targetS] =>
      handleFileCmd corpusPath dateStr (fun corpus dt =>
        let bPairs := parseBoolPairs boolsStr
        let iPairs := parseIntPairs intsStr
        let tgt? := if targetS.trim == "NONE" || targetS.trim.isEmpty then none else some targetS.trim
        match produceDecisionFor corpus dt bPairs iPairs tgt? with
        | .certified cert =>
            s!"CERT_VERIFIED\t{cert.winnerId}\t{certProofSteps cert}\t{printEffect cert.declaredEffect}\t{renderRussianMotivation corpus cert}"
        | .hartEscalation nids cs =>
            s!"CERT_HART_ESCALATION\t{String.intercalate "," nids}\t{String.intercalate ";" cs}"
        | .incompleteFacts nids miss =>
            s!"CERT_INCOMPLETE_FACTS\t{String.intercalate "," nids}\t{String.intercalate ";" miss}"
        | .noApplicableNorm rsn =>
            s!"CERT_NONE\t{rsn}"
        | .unresolvedConflict nids =>
            s!"CERT_CONFLICT\t{String.intercalate "," nids}")
  | ["TAMPER_CERT_TEST", corpusPath, dateStr, boolsStr, intsStr, tamperKind, tamperDateStr, tamperBoolS, targetS] =>
      handleFileCmd corpusPath dateStr (fun corpus dt =>
        let bPairs := parseBoolPairs boolsStr
        let iPairs := parseIntPairs intsStr
        let tgt? := if targetS.trim == "NONE" || targetS.trim.isEmpty then none else some targetS.trim
        match produceDecisionFor corpus dt bPairs iPairs tgt? with
        | .certified cert =>
            let origOk := verifyCert corpus cert
            let tampered : Option LegalProofCert :=
              if tamperKind == "DATE" then
                (ValidDate.parseIso? tamperDateStr).map (fun td => { cert with date := td })
              else if tamperKind == "BOOL" then
                some { cert with factBools := parseBoolPairs tamperBoolS }
              else if tamperKind == "IDX" then
                some { cert with winnerIdx := cert.winnerIdx + 1 }
              else if tamperKind == "PROOF" then
                some { cert with premiseProof := .ffFalse }
              else none
            match tampered with
            | none => "ERR\tBAD_TAMPER_SPEC"
            | some tc =>
                let tamOk := verifyCert corpus tc
                s!"TAMPER_TEST\t{b01 origOk}\t{b01 tamOk}\t{cert.winnerId}\t{cert.date}\t{tc.date}"
        | .hartEscalation nids _ => s!"ERR\tCERT_NOT_PRODUCED\tHART:{String.intercalate "," nids}"
        | .incompleteFacts nids miss => s!"ERR\tCERT_NOT_PRODUCED\tMISSING:{String.intercalate "," nids}:{String.intercalate ";" miss}"
        | .noApplicableNorm rsn => s!"ERR\tCERT_NOT_PRODUCED\t{rsn}"
        | .unresolvedConflict nids => s!"ERR\tCERT_NOT_PRODUCED\tCONFLICT:{String.intercalate "," nids}")
  | ["SEAMLESS_VS_CLIFF", revKopS] =>
      match revKopS.trim.toNat? with
      | some rk =>
          let cVat := cliffVatKop rk
          let sVat := seamlessVatKop rk
          return s!"SEAMLESS_VS_CLIFF\t{rk}\t{cVat}\t{sVat}\t{rk - cVat}\t{rk - sVat}"
      | none => return "ERR\tPARSE_REV_KOP"
  | ["SOCIAL_CHECK", adultsS, kidsS, incKopS, depKopS, pmKopS, pmChildKopS, mrotKopS, multS, zeroReasonS, taperBpsS] =>
      match adultsS.trim.toNat?, kidsS.trim.toNat?, incKopS.trim.toNat?, depKopS.trim.toNat?,
            pmKopS.trim.toNat?, pmChildKopS.trim.toNat?, mrotKopS.trim.toNat?,
            multS.trim.toNat?, taperBpsS.trim.toNat? with
      | some a, some k, some inc, some dep, some pm, some pmC, some mrot, some mult, some taper =>
          let prof : FamilyProfile := {
            adults := a, children := k, monthlyIncomeKop := inc, annualDepositInterestKop := dep,
            pmPerCapitaKop := pm, pmChildKop := pmC, mrotKop := mrot, minMrotMult := mult,
            hasValidZeroIncomeReason := (zeroReasonS.trim == "1")
          }
          let cur := calcCurrentUniversalBenefit prof
          let profPlus := { prof with monthlyIncomeKop := inc + 100_000 }
          let totCur := totalCurrentMonthlyKop prof
          let totCurPlus := totalCurrentMonthlyKop profPlus
          let th := (a + k) * pm
          let baseMon :=
            if k > 0 && cur.denial != .depositAbovePM && cur.denial != .belowMinMrotRule then
              Nat.max cur.monthlyBenefitKop ((k * pmC * 5000) / 10000)
            else 0
          let seamMon := seamlessBenefitKop baseMon th taper inc
          let totSeam := totalSeamlessMonthlyKop baseMon th taper inc
          let totSeamPlus := totalSeamlessMonthlyKop baseMon th taper (inc + 100_000)
          return s!"SOCIAL_CHECK\t{b01 cur.eligible}\t{cur.ratePct}\t{denialCode cur.denial}\t{cur.monthlyBenefitKop}\t{cur.annualBenefitKop}\t{cur.monthlyMarginToPmCliffKop}\t{totCur}\t{totCurPlus}\t{seamMon}\t{totSeam}\t{totSeamPlus}"
      | _, _, _, _, _, _, _, _, _ => return "ERR\tPARSE_SOCIAL"
  | ["JOINT_CHECK", adultsS, kidsS, incKopS, depKopS, pmKopS, pmChildKopS, mrotKopS, multS, zeroReasonS, jkuKopS, mddBpsS] =>
      match adultsS.trim.toNat?, kidsS.trim.toNat?, incKopS.trim.toNat?, depKopS.trim.toNat?,
            pmKopS.trim.toNat?, pmChildKopS.trim.toNat?, mrotKopS.trim.toNat?,
            multS.trim.toNat?, jkuKopS.trim.toNat?, mddBpsS.trim.toNat? with
      | some a, some k, some inc, some dep, some pm, some pmC, some mrot, some mult, some jkuKop, some mddBps =>
          let prof : FamilyProfile := {
            adults := a, children := k, monthlyIncomeKop := inc, annualDepositInterestKop := dep,
            pmPerCapitaKop := pm, pmChildKop := pmC, mrotKop := mrot, minMrotMult := mult,
            hasValidZeroIncomeReason := (zeroReasonS.trim == "1")
          }
          let cur := calcCurrentUniversalBenefit prof
          let th := (a + k) * pm
          let mddSafe := Nat.min mddBps 4700
          let taxCur := (inc * 1300) / 10000
          let hsgCur := housingSubsidy761Kop jkuKop mddSafe th inc
          let totCur := (inc - taxCur) + cur.monthlyBenefitKop + hsgCur
          let incPlus := inc + 100_000
          let profPlus := { prof with monthlyIncomeKop := incPlus }
          let curPlus := calcCurrentUniversalBenefit profPlus
          let taxPlus := (incPlus * 1300) / 10000
          let hsgPlus := housingSubsidy761Kop jkuKop mddSafe th incPlus
          let totCurPlus := (incPlus - taxPlus) + curPlus.monthlyBenefitKop + hsgPlus
          let baseBen :=
            if k > 0 && cur.denial != .depositAbovePM && cur.denial != .belowMinMrotRule then
              Nat.max cur.monthlyBenefitKop ((k * pmC * 5000) / 10000)
            else 0
          let jointSpecs : List SeamlessBenefitSpec :=
            [ { baseKop := baseBen, thresholdKop := th, taperBps := 4000 }
            , { baseKop := jkuKop, thresholdKop := 0, taperBps := mddSafe } ]
          let seamTot := jointNetIncomeKop russianReformTax2026 jointSpecs inc
          let seamTotPlus := jointNetIncomeKop russianReformTax2026 jointSpecs incPlus
          let benSeam := baseBen - ((inc - th) * 4000) / 10000
          let hsgSeam := jkuKop - (inc * mddSafe) / 10000
          return s!"JOINT_CHECK\t{taxCur}\t{cur.monthlyBenefitKop}\t{hsgCur}\t{totCur}\t{totCurPlus}\t{seamTot}\t{seamTotPlus}\t{benSeam}\t{hsgSeam}\t{10000 - (1300 + 4000 + mddSafe)}"
      | _, _, _, _, _, _, _, _, _, _ => return "ERR\tPARSE_JOINT"
  | ["SEMANTIC_DIFF", oldPath, newPath, dateStr] =>
      match ValidDate.parseIso? dateStr with
      | none => return s!"ERR\tBAD_DATE\t{dateStr}"
      | some dt =>
          try
            let t1 ← IO.FS.readFile oldPath
            let t2 ← IO.FS.readFile newPath
            match parseCorpusDsl t1, parseCorpusDsl t2 with
            | .error msg, _ => return s!"ERR\tPARSE_DSL_OLD\t{msg}"
            | _, .error msg => return s!"ERR\tPARSE_DSL_NEW\t{msg}"
            | .ok cOld, .ok cNew =>
                let (nwCode, nwB, nwI) :=
                  match proveNonWorsening cOld cNew dt with
                  | .nonWorsening => ("NON_WORSENING", "NONE", "NONE")
                  | .worsening wit =>
                      let (bs, is) := formatWitness wit
                      ("WORSENING", bs, is)
                let (eqCode, eqB, eqI) :=
                  match proveCorpusEquiv cOld cNew dt with
                  | .equivalent => ("EQUIVALENT", "NONE", "NONE")
                  | .diverges wit =>
                      let (bs, is) := formatWitness wit
                      ("DIVERGES", bs, is)
                return s!"SEMANTIC_DIFF\t{nwCode}\t{nwB}\t{nwI}\t{eqCode}\t{eqB}\t{eqI}"
          catch e =>
            return s!"ERR\tIO_SEMANTIC_DIFF\t{e}"
  | ["HOUSING761_EXACT", jkuKopS, mddBpsS, pmFamKopS, incKopS, hasDebtS] =>
      match jkuKopS.trim.toNat?, mddBpsS.trim.toNat?, pmFamKopS.trim.toNat?, incKopS.trim.toNat? with
      | some jkuKop, some mddBps, some pmFamKop, some incKop =>
          let debt := hasDebtS.trim == "1"
          let prop : PropertyProfile761 := { standardProp761 with hasConfirmedCourtUtilityDebt3Y := debt }
          let hExact := exactHousing761Kop jkuKop mddBps pmFamKop incKop prop
          let hLinear := if debt then 0 else jkuKop - (incKop * mddBps) / 10000
          let incAtPm := pmFamKop
          let incBelow := pmFamKop - 100_000
          let hBelow := exactHousing761Kop jkuKop mddBps pmFamKop incBelow standardProp761
          let hAtPm := exactHousing761Kop jkuKop mddBps pmFamKop incAtPm standardProp761
          let margDrop := hBelow - hAtPm
          let socTh := (pmFamKop * 85) / 100
          let net50 := jointExact761NetKop [(0, 1300)] [{ baseKop := 1_837_100, thresholdKop := socTh, taperBps := 5000 }] jkuKop mddBps pmFamKop
          let safeTaper := if 1300 + 2 * mddBps ≤ 10000 then 10000 - (1300 + 2 * mddBps) else 0
          let netSafe := jointExact761NetKop [(0, 1300)] [{ baseKop := 1_837_100, thresholdKop := socTh, taperBps := safeTaper }] jkuKop mddBps pmFamKop
          let drops50 := if net50 incAtPm < net50 incBelow then 1 else 0
          let okSafe := if netSafe incBelow ≤ netSafe incAtPm then 1 else 0
          return s!"HOUSING761_EXACT\t{hExact}\t{hLinear}\t{margDrop}\t{safeTaper}\t{drops50}\t{okSafe}"
      | _, _, _, _ => return "ERR\tPARSE_HOUSING761"
  | ["CHECK_CROSS_GRAPH", edgesSpec] =>
      let entries := (edgesSpec.splitOn ";").filter (fun s => !s.trim.isEmpty)
      let edges : List BlanketEdge := entries.filterMap fun item =>
        match item.splitOn "|" with
        | [src, tgt, act, br, actS] =>
            some { srcNorm := src.trim, targetNorm := tgt.trim, targetAct := act.trim, branch := br.trim, isTargetActive := (actS.trim == "1") }
        | _ => none
      let cyc := hasCycleIn edges
      let dang := danglingNodes edges
      let casc := cascadeAffectedAt (edges.length + 2) edges
      let cyc01 := if cyc then 1 else 0
      let dangStr := if dang.isEmpty then "NONE" else String.intercalate "," dang
      let cascStr := if casc.isEmpty then "NONE" else String.intercalate "," casc
      return s!"CROSS_GRAPH\t{edges.length}\t{cyc01}\t{dang.length}\t{casc.length}\t{dangStr}\t{cascStr}"
  | ["TEMPORAL_SEMANTIC_DIFF", oldPath, newPath, dateStr] =>
      match ValidDate.parseIso? dateStr with
      | none => return s!"ERR\tBAD_DATE\t{dateStr}"
      | some d0 =>
          try
            let t1 ← IO.FS.readFile oldPath
            let t2 ← IO.FS.readFile newPath
            match parseCorpusDsl t1, parseCorpusDsl t2 with
            | .error msg, _ => return s!"ERR\tPARSE_DSL_OLD\t{msg}"
            | _, .error msg => return s!"ERR\tPARSE_DSL_NEW\t{msg}"
            | .ok cOld, .ok cNew =>
                let (nwCode, nwDt, nwB, nwI) :=
                  match proveForeverNonWorsening cOld cNew d0 with
                  | .nonWorseningForever => ("NON_WORSENING_FOREVER", "NONE", "NONE", "NONE")
                  | .worseningAt dt wit =>
                      let (bs, is) := formatWitness wit
                      ("WORSENING_AT", dt.toIsoString, bs, is)
                let (eqCode, eqDt, eqB, eqI) :=
                  match proveForeverEquiv cOld cNew d0 with
                  | .equivForever => ("EQUIV_FOREVER", "NONE", "NONE", "NONE")
                  | .divergesAt dt wit =>
                      let (bs, is) := formatWitness wit
                      ("DIVERGES_AT", dt.toIsoString, bs, is)
                return s!"TEMPORAL_SEMANTIC_DIFF\t{nwCode}\t{nwDt}\t{nwB}\t{nwI}\t{eqCode}\t{eqDt}\t{eqB}\t{eqI}"
          catch e =>
            return s!"ERR\tIO_TEMP_DIFF\t{e}"
  | _ => return "ERR\tUNKNOWN_CMD"

partial def runLoop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trimRight
  if !trimmed.isEmpty then
    let out ← processLineIO trimmed
    stdout.putStrLn out
  runLoop stdin stdout

def main (args : List String) : IO UInt32 := do
  match args with
  | ["batch"] =>
      let stdin ← IO.getStdin
      let stdout ← IO.getStdout
      runLoop stdin stdout
      stdout.flush
      return 0
  | ["check-corpus", corpusPath, dateStr] =>
      let r1 ← processLineIO s!"CHECK_BLANKETS\t{corpusPath}\t{dateStr}"
      let r2 ← processLineIO s!"VERIFY_CONFLICT\t{corpusPath}\t{dateStr}\tNONE\tNONE"
      IO.println r1
      IO.println r2
      return 0
  | ["pr-gate", corpusPath, dateStr, outRepairedPath] =>
      let r1 ← processLineIO s!"CHECK_BLANKETS\t{corpusPath}\t{dateStr}"
      let r2 ← processLineIO s!"PROVE_DEAD\t{corpusPath}\t{dateStr}"
      let r3 ← processLineIO s!"PROVE_CONSISTENT\t{corpusPath}\t{dateStr}"
      let r4 ← processLineIO s!"SYNTH_REPAIR\tSPEC\t{corpusPath}\t{dateStr}\t{outRepairedPath}"
      IO.println r1
      IO.println r2
      IO.println r3
      IO.println r4
      return 0
  | _ =>
      IO.println "rf_cli v5: RFLaw Citizen Shield MVP, verified mechanism design, proof-carrying certificates & bill repair gate. Use: rf_cli batch | rf_cli check-corpus <file.rflaw> <YYYY-MM-DD> | rf_cli pr-gate <file.rflaw> <YYYY-MM-DD> <out.rflaw>"
      return 0

end RFLaw.Main

def main (args : List String) : IO UInt32 := RFLaw.Main.main args
