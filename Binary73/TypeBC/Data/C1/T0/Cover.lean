import Binary73.TypeBC.Data.C1.T0.K0
import Binary73.TypeBC.Data.C1.T0.K1
import Binary73.TypeBC.Data.C1.T0.K2
import Binary73.TypeBC.Data.C1.T0.K3
import Binary73.TypeBC.Data.C1.T0.K4

namespace Binary73.TypeBC.Data.C1.T0
open Model Refine Vec RowTab

theorem chk : enumF p T ms 16 0 5 0 = true := by
  apply enumF_of; intro c hc; interval_cases c
  · show enumF p T ms 15 1 5 0 = true
    apply enumF_of; intro c hc; interval_cases c
    · show enumF p T ms 14 2 5 0 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 5 0 = true
        apply enumF_of; intro c hc; interval_cases c
        · show enumF p T ms 12 4 5 0 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 5 0 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 0 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 0 = true
                exact c0
              · show enumF p T ms 9 7 4 22306191045953872495525431897239029811253248 = true
                exact c1
              · show enumF p T ms 9 7 3 44612382091907744991050863794478059622506496 = true
                exact c2
              · show enumF p T ms 9 7 2 66918573137861617486576295691717089433759744 = true
                exact c3
              · show enumF p T ms 9 7 1 89224764183815489982101727588956119245012992 = true
                exact c4
              · show enumF p T ms 9 7 0 111530955229769362477627159486195149056266240 = true
                exact c5
            · show enumF p T ms 10 6 4 91343857779028531197758795847082473863954563073 = true
              exact c6
            · show enumF p T ms 10 6 3 182687715558057062395517591694164947727909126146 = true
              exact c7
            · show enumF p T ms 10 6 2 274031573337085593593276387541247421591863689219 = true
              exact c8
            · show enumF p T ms 10 6 1 365375431116114124791035183388329895455818252292 = true
              exact c9
            · show enumF p T ms 10 6 0 456719288895142655988793979235412369319772815365 = true
              exact c10
          · show enumF p T ms 11 5 4 374235785315234044893889204433269006773834972397568 = true
            exact c11
          · show enumF p T ms 11 5 3 748471570630468089787778408866538013547669944795136 = true
            exact c12
          · show enumF p T ms 11 5 2 1122707355945702134681667613299807020321504917192704 = true
            exact c13
          · show enumF p T ms 11 5 1 1496943141260936179575556817733076027095339889590272 = true
            exact c14
          · show enumF p T ms 11 5 0 1871178926576170224469446022166345033869174861987840 = true
            exact c15
        · show enumF p T ms 12 4 4 91366153078380287608653658705184660819149852673 = true
          exact c16
        · show enumF p T ms 12 4 3 182732306156760575217307317410369321638299705346 = true
          exact c17
        · show enumF p T ms 12 4 2 274098459235140862825960976115553982457449558019 = true
          exact c18
        · show enumF p T ms 12 4 1 365464612313521150434614634820738643276599410692 = true
          exact c19
        · show enumF p T ms 12 4 0 456830765391901438043268293525923304095749263365 = true
          exact c20
      · show enumF p T ms 13 3 4 374235763009045658045045386056436370715237796548608 = true
        exact c21
      · show enumF p T ms 13 3 3 748471526018091316090090772112872741430475593097216 = true
        exact c22
      · show enumF p T ms 13 3 2 1122707289027136974135136158169309112145713389645824 = true
        exact c23
      · show enumF p T ms 13 3 1 1496943052036182632180181544225745482860951186194432 = true
        exact c24
      · show enumF p T ms 13 3 0 1871178815045228290225226930282181853576188982743040 = true
        exact c25
    · show enumF p T ms 14 2 4 374144441457457674818841471794196260589278699978753 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 4 374144441457457674818841471794196260589278699978753 = true
        exact c26
      · show enumF p T ms 13 3 3 748380204466503332863886857850632631304516496527361 = true
        exact c27
      · show enumF p T ms 13 3 2 1122615967475548990908932243907069002019754293075969 = true
        exact c28
      · show enumF p T ms 13 3 1 1496851730484594648953977629963505372734992089624577 = true
        exact c29
      · show enumF p T ms 13 3 0 1871087493493640306999023016019941743450229886173185 = true
        exact c30
    · show enumF p T ms 14 2 3 748288882914915349637682943588392521178557399957506 = true
      exact c31
    · show enumF p T ms 14 2 2 1122433324372373024456524415382588781767836099936259 = true
      exact c32
    · show enumF p T ms 14 2 1 1496577765829830699275365887176785042357114799915012 = true
      exact c33
    · show enumF p T ms 14 2 0 1870722207287288374094207358970981302946393499893765 = true
      exact c34
  · show enumF p T ms 15 1 4 0 = true
    apply enumF_of; intro c hc; interval_cases c
    · show enumF p T ms 14 2 4 0 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 4 0 = true
        exact c35
      · show enumF p T ms 13 3 3 374235763009045658045045386056436370715237796548608 = true
        exact c36
      · show enumF p T ms 13 3 2 748471526018091316090090772112872741430475593097216 = true
        exact c37
      · show enumF p T ms 13 3 1 1122707289027136974135136158169309112145713389645824 = true
        exact c38
      · show enumF p T ms 13 3 0 1496943052036182632180181544225745482860951186194432 = true
        exact c39
    · show enumF p T ms 14 2 3 374144441457457674818841471794196260589278699978753 = true
      exact c40
    · show enumF p T ms 14 2 2 748288882914915349637682943588392521178557399957506 = true
      exact c41
    · show enumF p T ms 14 2 1 1122433324372373024456524415382588781767836099936259 = true
      exact c42
    · show enumF p T ms 14 2 0 1496577765829830699275365887176785042357114799915012 = true
      exact c43
  · show enumF p T ms 15 1 3 0 = true
    exact c44
  · show enumF p T ms 15 1 2 0 = true
    exact c45
  · show enumF p T ms 15 1 1 0 = true
    exact c46
  · show enumF p T ms 15 1 0 0 = true
    exact c47

end Binary73.TypeBC.Data.C1.T0
