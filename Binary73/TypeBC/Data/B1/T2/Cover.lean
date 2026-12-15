import Binary73.TypeBC.Data.B1.T2.K0
import Binary73.TypeBC.Data.B1.T2.K1
import Binary73.TypeBC.Data.B1.T2.K2
import Binary73.TypeBC.Data.B1.T2.K3
import Binary73.TypeBC.Data.B1.T2.K4
import Binary73.TypeBC.Data.B1.T2.K5
import Binary73.TypeBC.Data.B1.T2.K6
import Binary73.TypeBC.Data.B1.T2.K7
import Binary73.TypeBC.Data.B1.T2.K8
import Binary73.TypeBC.Data.B1.T2.K9
import Binary73.TypeBC.Data.B1.T2.K10
import Binary73.TypeBC.Data.B1.T2.K11
import Binary73.TypeBC.Data.B1.T2.K12
import Binary73.TypeBC.Data.B1.T2.K13
import Binary73.TypeBC.Data.B1.T2.K14
import Binary73.TypeBC.Data.B1.T2.K15
import Binary73.TypeBC.Data.B1.T2.K16

namespace Binary73.TypeBC.Data.B1.T2
open Model Refine Vec RowTab

theorem chk : enumF p T ms 16 0 6 0 = true := by
  apply enumF_of; intro c hc; interval_cases c
  · show enumF p T ms 15 1 6 0 = true
    apply enumF_of; intro c hc; interval_cases c
    · show enumF p T ms 14 2 6 0 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 6 0 = true
        apply enumF_of; intro c hc; interval_cases c
        · show enumF p T ms 12 4 6 0 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 6 0 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 6 0 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 6 0 = true
                apply enumF_of; intro c hc; interval_cases c
                · show enumF p T ms 8 8 6 0 = true
                  exact c0
                · show enumF p T ms 8 8 5 374144419162155665255476114416445804354514951606273 = true
                  exact c1
                · show enumF p T ms 8 8 4 748288838324311330510952228832891608709029903212546 = true
                  exact c2
                · show enumF p T ms 8 8 3 1122433257486466995766428343249337413063544854818819 = true
                  exact c3
                · show enumF p T ms 8 8 2 1496577676648622661021904457665783217418059806425092 = true
                  exact c4
                · show enumF p T ms 8 8 1 1870722095810778326277380572082229021772574758031365 = true
                  exact c5
                · show enumF p T ms 8 8 0 2244866514972933991532856686498674826127089709637638 = true
                  exact c6
              · show enumF p T ms 9 7 5 22306191045953872495525431897239029811253248 = true
                exact c7
              · show enumF p T ms 9 7 4 44612382091907744991050863794478059622506496 = true
                exact c8
              · show enumF p T ms 9 7 3 66918573137861617486576295691717089433759744 = true
                exact c9
              · show enumF p T ms 9 7 2 89224764183815489982101727588956119245012992 = true
                exact c10
              · show enumF p T ms 9 7 1 111530955229769362477627159486195149056266240 = true
                exact c11
              · show enumF p T ms 9 7 0 133837146275723234973152591383434178867519488 = true
                exact c12
            · show enumF p T ms 10 6 5 91343857779028531197758795847082473863954563073 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 91343857779028531197758795847082473863954563073 = true
                exact c13
              · show enumF p T ms 9 7 4 91366163970074485070254321278979712893765816321 = true
                exact c14
              · show enumF p T ms 9 7 3 91388470161120438942749846710876951923577069569 = true
                exact c15
              · show enumF p T ms 9 7 2 91410776352166392815245372142774190953388322817 = true
                exact c16
              · show enumF p T ms 9 7 1 91433082543212346687740897574671429983199576065 = true
                exact c17
              · show enumF p T ms 9 7 0 91455388734258300560236423006568669013010829313 = true
                exact c18
            · show enumF p T ms 10 6 4 182687715558057062395517591694164947727909126146 = true
              exact c19
            · show enumF p T ms 10 6 3 274031573337085593593276387541247421591863689219 = true
              exact c20
            · show enumF p T ms 10 6 2 365375431116114124791035183388329895455818252292 = true
              exact c21
            · show enumF p T ms 10 6 1 456719288895142655988793979235412369319772815365 = true
              exact c22
            · show enumF p T ms 10 6 0 548063146674171187186552775082494843183727378438 = true
              exact c23
          · show enumF p T ms 11 5 5 374235785315234044893889204433269006773834972397568 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 374235785315234044893889204433269006773834972397568 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 374235785315234044893889204433269006773834972397568 = true
                exact c24
              · show enumF p T ms 9 7 4 374235807621425090847761699958700904012864783650816 = true
                exact c25
              · show enumF p T ms 9 7 3 374235829927616136801634195484132801251894594904064 = true
                exact c26
              · show enumF p T ms 9 7 2 374235852233807182755506691009564698490924406157312 = true
                exact c27
              · show enumF p T ms 9 7 1 374235874539998228709379186534996595729954217410560 = true
                exact c28
              · show enumF p T ms 9 7 0 374235896846189274663251682060428492968984028663808 = true
                exact c29
            · show enumF p T ms 10 6 4 374327129173013073425086963229116089247698926960641 = true
              exact c30
            · show enumF p T ms 10 6 3 374418473030792101956284722024963171721562881523714 = true
              exact c31
            · show enumF p T ms 10 6 2 374509816888571130487482480820810254195426836086787 = true
              exact c32
            · show enumF p T ms 10 6 1 374601160746350159018680239616657336669290790649860 = true
              exact c33
            · show enumF p T ms 10 6 0 374692504604129187549877998412504419143154745212933 = true
              exact c34
          · show enumF p T ms 11 5 4 748471570630468089787778408866538013547669944795136 = true
            exact c35
          · show enumF p T ms 11 5 3 1122707355945702134681667613299807020321504917192704 = true
            exact c36
          · show enumF p T ms 11 5 2 1496943141260936179575556817733076027095339889590272 = true
            exact c37
          · show enumF p T ms 11 5 1 1871178926576170224469446022166345033869174861987840 = true
            exact c38
          · show enumF p T ms 11 5 0 2245414711891404269363335226599614040643009834385408 = true
            exact c39
        · show enumF p T ms 12 4 5 91366153078380287608653658705184660819149852673 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 5 91366153078380287608653658705184660819149852673 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 91366153078380287608653658705184660819149852673 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 91366153078380287608653658705184660819149852673 = true
                exact c40
              · show enumF p T ms 9 7 4 91388459269426241481149184137081899848961105921 = true
                exact c41
              · show enumF p T ms 9 7 3 91410765460472195353644709568979138878772359169 = true
                exact c42
              · show enumF p T ms 9 7 2 91433071651518149226140235000876377908583612417 = true
                exact c43
              · show enumF p T ms 9 7 1 91455377842564103098635760432773616938394865665 = true
                exact c44
              · show enumF p T ms 9 7 0 91477684033610056971131285864670855968206118913 = true
                exact c45
            · show enumF p T ms 10 6 4 182710010857408818806412454552267134683104415746 = true
              exact c46
            · show enumF p T ms 10 6 3 274053868636437350004171250399349608547058978819 = true
              exact c47
            · show enumF p T ms 10 6 2 365397726415465881201930046246432082411013541892 = true
              exact c48
            · show enumF p T ms 10 6 1 456741584194494412399688842093514556274968104965 = true
              exact c49
            · show enumF p T ms 10 6 0 548085441973522943597447637940597030138922668038 = true
              exact c50
          · show enumF p T ms 11 5 4 374327151468312425181497858091974191434654122250241 = true
            exact c51
          · show enumF p T ms 11 5 3 748562936783546470075387062525243198208489094647809 = true
            exact c52
          · show enumF p T ms 11 5 2 1122798722098780514969276266958512204982324067045377 = true
            exact c53
          · show enumF p T ms 11 5 1 1497034507414014559863165471391781211756159039442945 = true
            exact c54
          · show enumF p T ms 11 5 0 1871270292729248604757054675825050218529994011840513 = true
            exact c55
        · show enumF p T ms 12 4 4 182732306156760575217307317410369321638299705346 = true
          exact c56
        · show enumF p T ms 12 4 3 274098459235140862825960976115553982457449558019 = true
          exact c57
        · show enumF p T ms 12 4 2 365464612313521150434614634820738643276599410692 = true
          exact c58
        · show enumF p T ms 12 4 1 456830765391901438043268293525923304095749263365 = true
          exact c59
        · show enumF p T ms 12 4 0 548196918470281725651921952231107964914899116038 = true
          exact c60
      · show enumF p T ms 13 3 5 374235763009045658045045386056436370715237796548608 = true
        apply enumF_of; intro c hc; interval_cases c
        · show enumF p T ms 12 4 5 374235763009045658045045386056436370715237796548608 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 5 374235763009045658045045386056436370715237796548608 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 374235763009045658045045386056436370715237796548608 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 374235763009045658045045386056436370715237796548608 = true
                exact c61
              · show enumF p T ms 9 7 4 374235785315236703998917881581868267954267607801856 = true
                exact c62
              · show enumF p T ms 9 7 3 374235807621427749952790377107300165193297419055104 = true
                exact c63
              · show enumF p T ms 9 7 2 374235829927618795906662872632732062432327230308352 = true
                exact c64
              · show enumF p T ms 9 7 1 374235852233809841860535368158163959671357041561600 = true
                exact c65
              · show enumF p T ms 9 7 0 374235874540000887814407863683595856910386852814848 = true
                exact c66
            · show enumF p T ms 10 6 4 374327106866824686576243144852283453189101751111681 = true
              exact c67
            · show enumF p T ms 10 6 3 374418450724603715107440903648130535662965705674754 = true
              exact c68
            · show enumF p T ms 10 6 2 374509794582382743638638662443977618136829660237827 = true
              exact c69
            · show enumF p T ms 10 6 1 374601138440161772169836421239824700610693614800900 = true
              exact c70
            · show enumF p T ms 10 6 0 374692482297940800701034180035671783084557569363973 = true
              exact c71
          · show enumF p T ms 11 5 4 748471548324279702938934590489705377489072768946176 = true
            exact c72
          · show enumF p T ms 11 5 3 1122707333639513747832823794922974384262907741343744 = true
            exact c73
          · show enumF p T ms 11 5 2 1496943118954747792726712999356243391036742713741312 = true
            exact c74
          · show enumF p T ms 11 5 1 1871178904269981837620602203789512397810577686138880 = true
            exact c75
          · show enumF p T ms 11 5 0 2245414689585215882514491408222781404584412658536448 = true
            exact c76
        · show enumF p T ms 12 4 4 374327129162124038332654039715141555376056946401281 = true
          exact c77
        · show enumF p T ms 12 4 3 374418495315202418620262693373846740036876096253954 = true
          exact c78
        · show enumF p T ms 12 4 2 374509861468280798907871347032551924697695246106627 = true
          exact c79
        · show enumF p T ms 12 4 1 374601227621359179195480000691257109358514395959300 = true
          exact c80
        · show enumF p T ms 12 4 0 374692593774437559483088654349962294019333545811973 = true
          exact c81
      · show enumF p T ms 13 3 4 748471526018091316090090772112872741430475593097216 = true
        exact c82
      · show enumF p T ms 13 3 3 1122707289027136974135136158169309112145713389645824 = true
        exact c83
      · show enumF p T ms 13 3 2 1496943052036182632180181544225745482860951186194432 = true
        exact c84
      · show enumF p T ms 13 3 1 1871178815045228290225226930282181853576188982743040 = true
        exact c85
      · show enumF p T ms 13 3 0 2245414578054273948270272316338618224291426779291648 = true
        exact c86
    · show enumF p T ms 14 2 5 374144441457457674818841471794196260589278699978753 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 5 374144441457457674818841471794196260589278699978753 = true
        apply enumF_of; intro c hc; interval_cases c
        · show enumF p T ms 12 4 5 374144441457457674818841471794196260589278699978753 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 5 374144441457457674818841471794196260589278699978753 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 374144441457457674818841471794196260589278699978753 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 374144441457457674818841471794196260589278699978753 = true
                exact c87
              · show enumF p T ms 9 7 4 374144463763648720772713967319628157828308511232001 = true
                exact c88
              · show enumF p T ms 9 7 3 374144486069839766726586462845060055067338322485249 = true
                exact c89
              · show enumF p T ms 9 7 2 374144508376030812680458958370491952306368133738497 = true
                exact c90
              · show enumF p T ms 9 7 1 374144530682221858634331453895923849545397944991745 = true
                exact c91
              · show enumF p T ms 9 7 0 374144552988412904588203949421355746784427756244993 = true
                exact c92
            · show enumF p T ms 10 6 4 374235785315236703350039230590043343063142654541826 = true
              exact c93
            · show enumF p T ms 10 6 3 374327129173015731881236989385890425537006609104899 = true
              exact c94
            · show enumF p T ms 10 6 2 374418473030794760412434748181737508010870563667972 = true
              exact c95
            · show enumF p T ms 10 6 1 374509816888573788943632506977584590484734518231045 = true
              exact c96
            · show enumF p T ms 10 6 0 374601160746352817474830265773431672958598472794118 = true
              exact c97
          · show enumF p T ms 11 5 4 748380226772691719712730676227465267363113672376321 = true
            exact c98
          · show enumF p T ms 11 5 3 1122616012087925764606619880660734274136948644773889 = true
            exact c99
          · show enumF p T ms 11 5 2 1496851797403159809500509085094003280910783617171457 = true
            exact c100
          · show enumF p T ms 11 5 1 1871087582718393854394398289527272287684618589569025 = true
            exact c101
          · show enumF p T ms 11 5 0 2245323368033627899288287493960541294458453561966593 = true
            exact c102
        · show enumF p T ms 12 4 4 374235807610536055106450125452901445250097849831426 = true
          exact c103
        · show enumF p T ms 12 4 3 374327173763614435394058779111606629910916999684099 = true
          exact c104
        · show enumF p T ms 12 4 2 374418539916692815681667432770311814571736149536772 = true
          exact c105
        · show enumF p T ms 12 4 1 374509906069771195969276086429016999232555299389445 = true
          exact c106
        · show enumF p T ms 12 4 0 374601272222849576256884740087722183893374449242118 = true
          exact c107
      · show enumF p T ms 13 3 4 748380204466503332863886857850632631304516496527361 = true
        exact c108
      · show enumF p T ms 13 3 3 1122615967475548990908932243907069002019754293075969 = true
        exact c109
      · show enumF p T ms 13 3 2 1496851730484594648953977629963505372734992089624577 = true
        exact c110
      · show enumF p T ms 13 3 1 1871087493493640306999023016019941743450229886173185 = true
        exact c111
      · show enumF p T ms 13 3 0 2245323256502685965044068402076378114165467682721793 = true
        exact c112
    · show enumF p T ms 14 2 4 748288882914915349637682943588392521178557399957506 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 4 748288882914915349637682943588392521178557399957506 = true
        exact c113
      · show enumF p T ms 13 3 3 1122524645923961007682728329644828891893795196506114 = true
        exact c114
      · show enumF p T ms 13 3 2 1496760408933006665727773715701265262609032993054722 = true
        exact c115
      · show enumF p T ms 13 3 1 1870996171942052323772819101757701633324270789603330 = true
        exact c116
      · show enumF p T ms 13 3 0 2245231934951097981817864487814138004039508586151938 = true
        exact c117
    · show enumF p T ms 14 2 3 1122433324372373024456524415382588781767836099936259 = true
      exact c118
    · show enumF p T ms 14 2 2 1496577765829830699275365887176785042357114799915012 = true
      exact c119
    · show enumF p T ms 14 2 1 1870722207287288374094207358970981302946393499893765 = true
      exact c120
    · show enumF p T ms 14 2 0 2244866648744746048913048830765177563535672199872518 = true
      exact c121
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
                exact c122
              · show enumF p T ms 9 7 4 22306191045953872495525431897239029811253248 = true
                exact c123
              · show enumF p T ms 9 7 3 44612382091907744991050863794478059622506496 = true
                exact c124
              · show enumF p T ms 9 7 2 66918573137861617486576295691717089433759744 = true
                exact c125
              · show enumF p T ms 9 7 1 89224764183815489982101727588956119245012992 = true
                exact c126
              · show enumF p T ms 9 7 0 111530955229769362477627159486195149056266240 = true
                exact c127
            · show enumF p T ms 10 6 4 91343857779028531197758795847082473863954563073 = true
              exact c128
            · show enumF p T ms 10 6 3 182687715558057062395517591694164947727909126146 = true
              exact c129
            · show enumF p T ms 10 6 2 274031573337085593593276387541247421591863689219 = true
              exact c130
            · show enumF p T ms 10 6 1 365375431116114124791035183388329895455818252292 = true
              exact c131
            · show enumF p T ms 10 6 0 456719288895142655988793979235412369319772815365 = true
              exact c132
          · show enumF p T ms 11 5 4 374235785315234044893889204433269006773834972397568 = true
            exact c133
          · show enumF p T ms 11 5 3 748471570630468089787778408866538013547669944795136 = true
            exact c134
          · show enumF p T ms 11 5 2 1122707355945702134681667613299807020321504917192704 = true
            exact c135
          · show enumF p T ms 11 5 1 1496943141260936179575556817733076027095339889590272 = true
            exact c136
          · show enumF p T ms 11 5 0 1871178926576170224469446022166345033869174861987840 = true
            exact c137
        · show enumF p T ms 12 4 4 91366153078380287608653658705184660819149852673 = true
          exact c138
        · show enumF p T ms 12 4 3 182732306156760575217307317410369321638299705346 = true
          exact c139
        · show enumF p T ms 12 4 2 274098459235140862825960976115553982457449558019 = true
          exact c140
        · show enumF p T ms 12 4 1 365464612313521150434614634820738643276599410692 = true
          exact c141
        · show enumF p T ms 12 4 0 456830765391901438043268293525923304095749263365 = true
          exact c142
      · show enumF p T ms 13 3 4 374235763009045658045045386056436370715237796548608 = true
        exact c143
      · show enumF p T ms 13 3 3 748471526018091316090090772112872741430475593097216 = true
        exact c144
      · show enumF p T ms 13 3 2 1122707289027136974135136158169309112145713389645824 = true
        exact c145
      · show enumF p T ms 13 3 1 1496943052036182632180181544225745482860951186194432 = true
        exact c146
      · show enumF p T ms 13 3 0 1871178815045228290225226930282181853576188982743040 = true
        exact c147
    · show enumF p T ms 14 2 4 374144441457457674818841471794196260589278699978753 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 4 374144441457457674818841471794196260589278699978753 = true
        exact c148
      · show enumF p T ms 13 3 3 748380204466503332863886857850632631304516496527361 = true
        exact c149
      · show enumF p T ms 13 3 2 1122615967475548990908932243907069002019754293075969 = true
        exact c150
      · show enumF p T ms 13 3 1 1496851730484594648953977629963505372734992089624577 = true
        exact c151
      · show enumF p T ms 13 3 0 1871087493493640306999023016019941743450229886173185 = true
        exact c152
    · show enumF p T ms 14 2 3 748288882914915349637682943588392521178557399957506 = true
      exact c153
    · show enumF p T ms 14 2 2 1122433324372373024456524415382588781767836099936259 = true
      exact c154
    · show enumF p T ms 14 2 1 1496577765829830699275365887176785042357114799915012 = true
      exact c155
    · show enumF p T ms 14 2 0 1870722207287288374094207358970981302946393499893765 = true
      exact c156
  · show enumF p T ms 15 1 4 0 = true
    apply enumF_of; intro c hc; interval_cases c
    · show enumF p T ms 14 2 4 0 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 4 0 = true
        exact c157
      · show enumF p T ms 13 3 3 374235763009045658045045386056436370715237796548608 = true
        exact c158
      · show enumF p T ms 13 3 2 748471526018091316090090772112872741430475593097216 = true
        exact c159
      · show enumF p T ms 13 3 1 1122707289027136974135136158169309112145713389645824 = true
        exact c160
      · show enumF p T ms 13 3 0 1496943052036182632180181544225745482860951186194432 = true
        exact c161
    · show enumF p T ms 14 2 3 374144441457457674818841471794196260589278699978753 = true
      exact c162
    · show enumF p T ms 14 2 2 748288882914915349637682943588392521178557399957506 = true
      exact c163
    · show enumF p T ms 14 2 1 1122433324372373024456524415382588781767836099936259 = true
      exact c164
    · show enumF p T ms 14 2 0 1496577765829830699275365887176785042357114799915012 = true
      exact c165
  · show enumF p T ms 15 1 3 0 = true
    exact c166
  · show enumF p T ms 15 1 2 0 = true
    exact c167
  · show enumF p T ms 15 1 1 0 = true
    exact c168
  · show enumF p T ms 15 1 0 0 = true
    exact c169

end Binary73.TypeBC.Data.B1.T2
