import Binary73.TypeBC.Data.C2.T1.K0
import Binary73.TypeBC.Data.C2.T1.K1
import Binary73.TypeBC.Data.C2.T1.K2
import Binary73.TypeBC.Data.C2.T1.K3
import Binary73.TypeBC.Data.C2.T1.K4
import Binary73.TypeBC.Data.C2.T1.K5
import Binary73.TypeBC.Data.C2.T1.K6
import Binary73.TypeBC.Data.C2.T1.K7
import Binary73.TypeBC.Data.C2.T1.K8
import Binary73.TypeBC.Data.C2.T1.K9
import Binary73.TypeBC.Data.C2.T1.K10
import Binary73.TypeBC.Data.C2.T1.K11
import Binary73.TypeBC.Data.C2.T1.K12
import Binary73.TypeBC.Data.C2.T1.K13
import Binary73.TypeBC.Data.C2.T1.K14
import Binary73.TypeBC.Data.C2.T1.K15
import Binary73.TypeBC.Data.C2.T1.K16
import Binary73.TypeBC.Data.C2.T1.K17
import Binary73.TypeBC.Data.C2.T1.K18
import Binary73.TypeBC.Data.C2.T1.K19
import Binary73.TypeBC.Data.C2.T1.K20
import Binary73.TypeBC.Data.C2.T1.K21
import Binary73.TypeBC.Data.C2.T1.K22
import Binary73.TypeBC.Data.C2.T1.K23
import Binary73.TypeBC.Data.C2.T1.K24
import Binary73.TypeBC.Data.C2.T1.K25
import Binary73.TypeBC.Data.C2.T1.K26
import Binary73.TypeBC.Data.C2.T1.K27
import Binary73.TypeBC.Data.C2.T1.K28
import Binary73.TypeBC.Data.C2.T1.K29
import Binary73.TypeBC.Data.C2.T1.K30
import Binary73.TypeBC.Data.C2.T1.K31
import Binary73.TypeBC.Data.C2.T1.K32
import Binary73.TypeBC.Data.C2.T1.K33
import Binary73.TypeBC.Data.C2.T1.K34
import Binary73.TypeBC.Data.C2.T1.K35
import Binary73.TypeBC.Data.C2.T1.K36
import Binary73.TypeBC.Data.C2.T1.K37
import Binary73.TypeBC.Data.C2.T1.K38
import Binary73.TypeBC.Data.C2.T1.K39
import Binary73.TypeBC.Data.C2.T1.K40
import Binary73.TypeBC.Data.C2.T1.K41
import Binary73.TypeBC.Data.C2.T1.K42
import Binary73.TypeBC.Data.C2.T1.K43
import Binary73.TypeBC.Data.C2.T1.K44
import Binary73.TypeBC.Data.C2.T1.K45
import Binary73.TypeBC.Data.C2.T1.K46
import Binary73.TypeBC.Data.C2.T1.K47
import Binary73.TypeBC.Data.C2.T1.K48
import Binary73.TypeBC.Data.C2.T1.K49
import Binary73.TypeBC.Data.C2.T1.K50
import Binary73.TypeBC.Data.C2.T1.K51
import Binary73.TypeBC.Data.C2.T1.K52
import Binary73.TypeBC.Data.C2.T1.K53

namespace Binary73.TypeBC.Data.C2.T1
open Model Refine Vec RowTab

theorem chk : enumF p T ms 16 0 7 0 = true := by
  apply enumF_of; intro c hc; interval_cases c
  · show enumF p T ms 15 1 7 0 = true
    apply enumF_of; intro c hc; interval_cases c
    · show enumF p T ms 14 2 7 0 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 7 0 = true
        apply enumF_of; intro c hc; interval_cases c
        · show enumF p T ms 12 4 7 0 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 7 0 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 7 0 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 7 0 = true
                apply enumF_of; intro c hc; interval_cases c
                · show enumF p T ms 8 8 7 0 = true
                  apply enumF_of; intro c hc; interval_cases c
                  · show enumF p T ms 7 9 7 0 = true
                    exact c0
                  · show enumF p T ms 7 9 6 374235785315235374446482790508172495849793664319488 = true
                    exact c1
                  · show enumF p T ms 7 9 5 748471570630470748892965581016344991699587328638976 = true
                    exact c2
                  · show enumF p T ms 7 9 4 1122707355945706123339448371524517487549380992958464 = true
                    exact c3
                  · show enumF p T ms 7 9 3 1496943141260941497785931162032689983399174657277952 = true
                    exact c4
                  · show enumF p T ms 7 9 2 1871178926576176872232413952540862479248968321597440 = true
                    exact c5
                  · show enumF p T ms 7 9 1 2245414711891412246678896743049034975098761985916928 = true
                    exact c6
                  · show enumF p T ms 7 9 0 2619650497206647621125379533557207470948555650236416 = true
                    exact c7
                · show enumF p T ms 8 8 6 374144419162155665255476114416445804354514951606273 = true
                  exact c8
                · show enumF p T ms 8 8 5 748288838324311330510952228832891608709029903212546 = true
                  exact c9
                · show enumF p T ms 8 8 4 1122433257486466995766428343249337413063544854818819 = true
                  exact c10
                · show enumF p T ms 8 8 3 1496577676648622661021904457665783217418059806425092 = true
                  exact c11
                · show enumF p T ms 8 8 2 1870722095810778326277380572082229021772574758031365 = true
                  exact c12
                · show enumF p T ms 8 8 1 2244866514972933991532856686498674826127089709637638 = true
                  exact c13
                · show enumF p T ms 8 8 0 2619010934135089656788332800915120630481604661243911 = true
                  exact c14
              · show enumF p T ms 9 7 6 22306191045953872495525431897239029811253248 = true
                apply enumF_of; intro c hc; interval_cases c
                · show enumF p T ms 8 8 6 22306191045953872495525431897239029811253248 = true
                  exact c15
                · show enumF p T ms 8 8 5 374144441468346711209348609941877701593544762859521 = true
                  exact c16
                · show enumF p T ms 8 8 4 748288860630502376464824724358323505948059714465794 = true
                  exact c17
                · show enumF p T ms 8 8 3 1122433279792658041720300838774769310302574666072067 = true
                  exact c18
                · show enumF p T ms 8 8 2 1496577698954813706975776953191215114657089617678340 = true
                  exact c19
                · show enumF p T ms 8 8 1 1870722118116969372231253067607660919011604569284613 = true
                  exact c20
                · show enumF p T ms 8 8 0 2244866537279125037486729182024106723366119520890886 = true
                  exact c21
              · show enumF p T ms 9 7 5 44612382091907744991050863794478059622506496 = true
                exact c22
              · show enumF p T ms 9 7 4 66918573137861617486576295691717089433759744 = true
                exact c23
              · show enumF p T ms 9 7 3 89224764183815489982101727588956119245012992 = true
                exact c24
              · show enumF p T ms 9 7 2 111530955229769362477627159486195149056266240 = true
                exact c25
              · show enumF p T ms 9 7 1 133837146275723234973152591383434178867519488 = true
                exact c26
              · show enumF p T ms 9 7 0 156143337321677107468678023280673208678772736 = true
                exact c27
            · show enumF p T ms 10 6 6 91343857779028531197758795847082473863954563073 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 6 91343857779028531197758795847082473863954563073 = true
                apply enumF_of; intro c hc; interval_cases c
                · show enumF p T ms 8 8 6 91343857779028531197758795847082473863954563073 = true
                  exact c28
                · show enumF p T ms 8 8 5 374235763019934693786673873212292886828378906169346 = true
                  exact c29
                · show enumF p T ms 8 8 4 748380182182090359042149987628738691182893857775619 = true
                  exact c30
                · show enumF p T ms 8 8 3 1122524601344246024297626102045184495537408809381892 = true
                  exact c31
                · show enumF p T ms 8 8 2 1496669020506401689553102216461630299891923760988165 = true
                  exact c32
                · show enumF p T ms 8 8 1 1870813439668557354808578330878076104246438712594438 = true
                  exact c33
                · show enumF p T ms 8 8 0 2244957858830713020064054445294521908600953664200711 = true
                  exact c34
              · show enumF p T ms 9 7 5 91366163970074485070254321278979712893765816321 = true
                exact c35
              · show enumF p T ms 9 7 4 91388470161120438942749846710876951923577069569 = true
                exact c36
              · show enumF p T ms 9 7 3 91410776352166392815245372142774190953388322817 = true
                exact c37
              · show enumF p T ms 9 7 2 91433082543212346687740897574671429983199576065 = true
                exact c38
              · show enumF p T ms 9 7 1 91455388734258300560236423006568669013010829313 = true
                exact c39
              · show enumF p T ms 9 7 0 91477694925304254432731948438465908042822082561 = true
                exact c40
            · show enumF p T ms 10 6 5 182687715558057062395517591694164947727909126146 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 182687715558057062395517591694164947727909126146 = true
                exact c41
              · show enumF p T ms 9 7 4 182710021749103016268013117126062186757720379394 = true
                exact c42
              · show enumF p T ms 9 7 3 182732327940148970140508642557959425787531632642 = true
                exact c43
              · show enumF p T ms 9 7 2 182754634131194924013004167989856664817342885890 = true
                exact c44
              · show enumF p T ms 9 7 1 182776940322240877885499693421753903847154139138 = true
                exact c45
              · show enumF p T ms 9 7 0 182799246513286831757995218853651142876965392386 = true
                exact c46
            · show enumF p T ms 10 6 4 274031573337085593593276387541247421591863689219 = true
              exact c47
            · show enumF p T ms 10 6 3 365375431116114124791035183388329895455818252292 = true
              exact c48
            · show enumF p T ms 10 6 2 456719288895142655988793979235412369319772815365 = true
              exact c49
            · show enumF p T ms 10 6 1 548063146674171187186552775082494843183727378438 = true
              exact c50
            · show enumF p T ms 10 6 0 639407004453199718384311570929577317047681941511 = true
              exact c51
          · show enumF p T ms 11 5 6 374235785315234044893889204433269006773834972397568 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 6 374235785315234044893889204433269006773834972397568 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 6 374235785315234044893889204433269006773834972397568 = true
                apply enumF_of; intro c hc; interval_cases c
                · show enumF p T ms 8 8 6 374235785315234044893889204433269006773834972397568 = true
                  exact c52
                · show enumF p T ms 8 8 5 748380204477389710149365318849714811128349924003841 = true
                  exact c53
                · show enumF p T ms 8 8 4 1122524623639545375404841433266160615482864875610114 = true
                  exact c54
                · show enumF p T ms 8 8 3 1496669042801701040660317547682606419837379827216387 = true
                  exact c55
                · show enumF p T ms 8 8 2 1870813461963856705915793662099052224191894778822660 = true
                  exact c56
                · show enumF p T ms 8 8 1 2244957881126012371171269776515498028546409730428933 = true
                  exact c57
                · show enumF p T ms 8 8 0 2619102300288168036426745890931943832900924682035206 = true
                  exact c58
              · show enumF p T ms 9 7 5 374235807621425090847761699958700904012864783650816 = true
                exact c59
              · show enumF p T ms 9 7 4 374235829927616136801634195484132801251894594904064 = true
                exact c60
              · show enumF p T ms 9 7 3 374235852233807182755506691009564698490924406157312 = true
                exact c61
              · show enumF p T ms 9 7 2 374235874539998228709379186534996595729954217410560 = true
                exact c62
              · show enumF p T ms 9 7 1 374235896846189274663251682060428492968984028663808 = true
                exact c63
              · show enumF p T ms 9 7 0 374235919152380320617124177585860390208013839917056 = true
                exact c64
            · show enumF p T ms 10 6 5 374327129173013073425086963229116089247698926960641 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 374327129173013073425086963229116089247698926960641 = true
                exact c65
              · show enumF p T ms 9 7 4 374327151479204119378959458754547986486728738213889 = true
                exact c66
              · show enumF p T ms 9 7 3 374327173785395165332831954279979883725758549467137 = true
                exact c67
              · show enumF p T ms 9 7 2 374327196091586211286704449805411780964788360720385 = true
                exact c68
              · show enumF p T ms 9 7 1 374327218397777257240576945330843678203818171973633 = true
                exact c69
              · show enumF p T ms 9 7 0 374327240703968303194449440856275575442847983226881 = true
                exact c70
            · show enumF p T ms 10 6 4 374418473030792101956284722024963171721562881523714 = true
              exact c71
            · show enumF p T ms 10 6 3 374509816888571130487482480820810254195426836086787 = true
              exact c72
            · show enumF p T ms 10 6 2 374601160746350159018680239616657336669290790649860 = true
              exact c73
            · show enumF p T ms 10 6 1 374692504604129187549877998412504419143154745212933 = true
              exact c74
            · show enumF p T ms 10 6 0 374783848461908216081075757208351501617018699776006 = true
              exact c75
          · show enumF p T ms 11 5 5 748471570630468089787778408866538013547669944795136 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 748471570630468089787778408866538013547669944795136 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 748471570630468089787778408866538013547669944795136 = true
                exact c76
              · show enumF p T ms 9 7 4 748471592936659135741650904391969910786699756048384 = true
                exact c77
              · show enumF p T ms 9 7 3 748471615242850181695523399917401808025729567301632 = true
                exact c78
              · show enumF p T ms 9 7 2 748471637549041227649395895442833705264759378554880 = true
                exact c79
              · show enumF p T ms 9 7 1 748471659855232273603268390968265602503789189808128 = true
                exact c80
              · show enumF p T ms 9 7 0 748471682161423319557140886493697499742819001061376 = true
                exact c81
            · show enumF p T ms 10 6 4 748562914488247118318976167662385096021533899358209 = true
              exact c82
            · show enumF p T ms 10 6 3 748654258346026146850173926458232178495397853921282 = true
              exact c83
            · show enumF p T ms 10 6 2 748745602203805175381371685254079260969261808484355 = true
              exact c84
            · show enumF p T ms 10 6 1 748836946061584203912569444049926343443125763047428 = true
              exact c85
            · show enumF p T ms 10 6 0 748928289919363232443767202845773425916989717610501 = true
              exact c86
          · show enumF p T ms 11 5 4 1122707355945702134681667613299807020321504917192704 = true
            exact c87
          · show enumF p T ms 11 5 3 1496943141260936179575556817733076027095339889590272 = true
            exact c88
          · show enumF p T ms 11 5 2 1871178926576170224469446022166345033869174861987840 = true
            exact c89
          · show enumF p T ms 11 5 1 2245414711891404269363335226599614040643009834385408 = true
            exact c90
          · show enumF p T ms 11 5 0 2619650497206638314257224431032883047416844806782976 = true
            exact c91
        · show enumF p T ms 12 4 6 91366153078380287608653658705184660819149852673 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 6 91366153078380287608653658705184660819149852673 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 6 91366153078380287608653658705184660819149852673 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 6 91366153078380287608653658705184660819149852673 = true
                apply enumF_of; intro c hc; interval_cases c
                · show enumF p T ms 8 8 6 91366153078380287608653658705184660819149852673 = true
                  exact c92
                · show enumF p T ms 8 8 5 374235785315234045543084768075150989015334101458946 = true
                  exact c93
                · show enumF p T ms 8 8 4 748380204477389710798560882491596793369849053065219 = true
                  exact c94
                · show enumF p T ms 8 8 3 1122524623639545376054036996908042597724364004671492 = true
                  exact c95
                · show enumF p T ms 8 8 2 1496669042801701041309513111324488402078878956277765 = true
                  exact c96
                · show enumF p T ms 8 8 1 1870813461963856706564989225740934206433393907884038 = true
                  exact c97
                · show enumF p T ms 8 8 0 2244957881126012371820465340157380010787908859490311 = true
                  exact c98
              · show enumF p T ms 9 7 5 91388459269426241481149184137081899848961105921 = true
                exact c99
              · show enumF p T ms 9 7 4 91410765460472195353644709568979138878772359169 = true
                exact c100
              · show enumF p T ms 9 7 3 91433071651518149226140235000876377908583612417 = true
                exact c101
              · show enumF p T ms 9 7 2 91455377842564103098635760432773616938394865665 = true
                exact c102
              · show enumF p T ms 9 7 1 91477684033610056971131285864670855968206118913 = true
                exact c103
              · show enumF p T ms 9 7 0 91499990224656010843626811296568094998017372161 = true
                exact c104
            · show enumF p T ms 10 6 5 182710010857408818806412454552267134683104415746 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 182710010857408818806412454552267134683104415746 = true
                exact c105
              · show enumF p T ms 9 7 4 182732317048454772678907979984164373712915668994 = true
                exact c106
              · show enumF p T ms 9 7 3 182754623239500726551403505416061612742726922242 = true
                exact c107
              · show enumF p T ms 9 7 2 182776929430546680423899030847958851772538175490 = true
                exact c108
              · show enumF p T ms 9 7 1 182799235621592634296394556279856090802349428738 = true
                exact c109
              · show enumF p T ms 9 7 0 182821541812638588168890081711753329832160681986 = true
                exact c110
            · show enumF p T ms 10 6 4 274053868636437350004171250399349608547058978819 = true
              exact c111
            · show enumF p T ms 10 6 3 365397726415465881201930046246432082411013541892 = true
              exact c112
            · show enumF p T ms 10 6 2 456741584194494412399688842093514556274968104965 = true
              exact c113
            · show enumF p T ms 10 6 1 548085441973522943597447637940597030138922668038 = true
              exact c114
            · show enumF p T ms 10 6 0 639429299752551474795206433787679504002877231111 = true
              exact c115
          · show enumF p T ms 11 5 5 374327151468312425181497858091974191434654122250241 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 374327151468312425181497858091974191434654122250241 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 374327151468312425181497858091974191434654122250241 = true
                exact c116
              · show enumF p T ms 9 7 4 374327173774503471135370353617406088673683933503489 = true
                exact c117
              · show enumF p T ms 9 7 3 374327196080694517089242849142837985912713744756737 = true
                exact c118
              · show enumF p T ms 9 7 2 374327218386885563043115344668269883151743556009985 = true
                exact c119
              · show enumF p T ms 9 7 1 374327240693076608996987840193701780390773367263233 = true
                exact c120
              · show enumF p T ms 9 7 0 374327262999267654950860335719133677629803178516481 = true
                exact c121
            · show enumF p T ms 10 6 4 374418495326091453712695616887821273908518076813314 = true
              exact c122
            · show enumF p T ms 10 6 3 374509839183870482243893375683668356382382031376387 = true
              exact c123
            · show enumF p T ms 10 6 2 374601183041649510775091134479515438856245985939460 = true
              exact c124
            · show enumF p T ms 10 6 1 374692526899428539306288893275362521330109940502533 = true
              exact c125
            · show enumF p T ms 10 6 0 374783870757207567837486652071209603803973895065606 = true
              exact c126
          · show enumF p T ms 11 5 4 748562936783546470075387062525243198208489094647809 = true
            exact c127
          · show enumF p T ms 11 5 3 1122798722098780514969276266958512204982324067045377 = true
            exact c128
          · show enumF p T ms 11 5 2 1497034507414014559863165471391781211756159039442945 = true
            exact c129
          · show enumF p T ms 11 5 1 1871270292729248604757054675825050218529994011840513 = true
            exact c130
          · show enumF p T ms 11 5 0 2245506078044482649650943880258319225303828984238081 = true
            exact c131
        · show enumF p T ms 12 4 5 182732306156760575217307317410369321638299705346 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 5 182732306156760575217307317410369321638299705346 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 182732306156760575217307317410369321638299705346 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 182732306156760575217307317410369321638299705346 = true
                exact c132
              · show enumF p T ms 9 7 4 182754612347806529089802842842266560668110958594 = true
                exact c133
              · show enumF p T ms 9 7 3 182776918538852482962298368274163799697922211842 = true
                exact c134
              · show enumF p T ms 9 7 2 182799224729898436834793893706061038727733465090 = true
                exact c135
              · show enumF p T ms 9 7 1 182821530920944390707289419137958277757544718338 = true
                exact c136
              · show enumF p T ms 9 7 0 182843837111990344579784944569855516787355971586 = true
                exact c137
            · show enumF p T ms 10 6 4 274076163935789106415066113257451795502254268419 = true
              exact c138
            · show enumF p T ms 10 6 3 365420021714817637612824909104534269366208831492 = true
              exact c139
            · show enumF p T ms 10 6 2 456763879493846168810583704951616743230163394565 = true
              exact c140
            · show enumF p T ms 10 6 1 548107737272874700008342500798699217094117957638 = true
              exact c141
            · show enumF p T ms 10 6 0 639451595051903231206101296645781690958072520711 = true
              exact c142
          · show enumF p T ms 11 5 4 374418517621390805469106511750679376095473272102914 = true
            exact c143
          · show enumF p T ms 11 5 3 748654302936624850362995716183948382869308244500482 = true
            exact c144
          · show enumF p T ms 11 5 2 1122890088251858895256884920617217389643143216898050 = true
            exact c145
          · show enumF p T ms 11 5 1 1497125873567092940150774125050486396416978189295618 = true
            exact c146
          · show enumF p T ms 11 5 0 1871361658882326985044663329483755403190813161693186 = true
            exact c147
        · show enumF p T ms 12 4 4 274098459235140862825960976115553982457449558019 = true
          exact c148
        · show enumF p T ms 12 4 3 365464612313521150434614634820738643276599410692 = true
          exact c149
        · show enumF p T ms 12 4 2 456830765391901438043268293525923304095749263365 = true
          exact c150
        · show enumF p T ms 12 4 1 548196918470281725651921952231107964914899116038 = true
          exact c151
        · show enumF p T ms 12 4 0 639563071548662013260575610936292625734048968711 = true
          exact c152
      · show enumF p T ms 13 3 6 374235763009045658045045386056436370715237796548608 = true
        apply enumF_of; intro c hc; interval_cases c
        · show enumF p T ms 12 4 6 374235763009045658045045386056436370715237796548608 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 6 374235763009045658045045386056436370715237796548608 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 6 374235763009045658045045386056436370715237796548608 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 6 374235763009045658045045386056436370715237796548608 = true
                apply enumF_of; intro c hc; interval_cases c
                · show enumF p T ms 8 8 6 374235763009045658045045386056436370715237796548608 = true
                  exact c153
                · show enumF p T ms 8 8 5 748380182171201323300521500472882175069752748154881 = true
                  exact c154
                · show enumF p T ms 8 8 4 1122524601333356988555997614889327979424267699761154 = true
                  exact c155
                · show enumF p T ms 8 8 3 1496669020495512653811473729305773783778782651367427 = true
                  exact c156
                · show enumF p T ms 8 8 2 1870813439657668319066949843722219588133297602973700 = true
                  exact c157
                · show enumF p T ms 8 8 1 2244957858819823984322425958138665392487812554579973 = true
                  exact c158
                · show enumF p T ms 8 8 0 2619102277981979649577902072555111196842327506186246 = true
                  exact c159
              · show enumF p T ms 9 7 5 374235785315236703998917881581868267954267607801856 = true
                exact c160
              · show enumF p T ms 9 7 4 374235807621427749952790377107300165193297419055104 = true
                exact c161
              · show enumF p T ms 9 7 3 374235829927618795906662872632732062432327230308352 = true
                exact c162
              · show enumF p T ms 9 7 2 374235852233809841860535368158163959671357041561600 = true
                exact c163
              · show enumF p T ms 9 7 1 374235874540000887814407863683595856910386852814848 = true
                exact c164
              · show enumF p T ms 9 7 0 374235896846191933768280359209027754149416664068096 = true
                exact c165
            · show enumF p T ms 10 6 5 374327106866824686576243144852283453189101751111681 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 374327106866824686576243144852283453189101751111681 = true
                exact c166
              · show enumF p T ms 9 7 4 374327129173015732530115640377715350428131562364929 = true
                exact c167
              · show enumF p T ms 9 7 3 374327151479206778483988135903147247667161373618177 = true
                exact c168
              · show enumF p T ms 9 7 2 374327173785397824437860631428579144906191184871425 = true
                exact c169
              · show enumF p T ms 9 7 1 374327196091588870391733126954011042145220996124673 = true
                exact c170
              · show enumF p T ms 9 7 0 374327218397779916345605622479442939384250807377921 = true
                exact c171
            · show enumF p T ms 10 6 4 374418450724603715107440903648130535662965705674754 = true
              exact c172
            · show enumF p T ms 10 6 3 374509794582382743638638662443977618136829660237827 = true
              exact c173
            · show enumF p T ms 10 6 2 374601138440161772169836421239824700610693614800900 = true
              exact c174
            · show enumF p T ms 10 6 1 374692482297940800701034180035671783084557569363973 = true
              exact c175
            · show enumF p T ms 10 6 0 374783826155719829232231938831518865558421523927046 = true
              exact c176
          · show enumF p T ms 11 5 5 748471548324279702938934590489705377489072768946176 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 748471548324279702938934590489705377489072768946176 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 748471548324279702938934590489705377489072768946176 = true
                exact c177
              · show enumF p T ms 9 7 4 748471570630470748892807086015137274728102580199424 = true
                exact c178
              · show enumF p T ms 9 7 3 748471592936661794846679581540569171967132391452672 = true
                exact c179
              · show enumF p T ms 9 7 2 748471615242852840800552077066001069206162202705920 = true
                exact c180
              · show enumF p T ms 9 7 1 748471637549043886754424572591432966445192013959168 = true
                exact c181
              · show enumF p T ms 9 7 0 748471659855234932708297068116864863684221825212416 = true
                exact c182
            · show enumF p T ms 10 6 4 748562892182058731470132349285552459962936723509249 = true
              exact c183
            · show enumF p T ms 10 6 3 748654236039837760001330108081399542436800678072322 = true
              exact c184
            · show enumF p T ms 10 6 2 748745579897616788532527866877246624910664632635395 = true
              exact c185
            · show enumF p T ms 10 6 1 748836923755395817063725625673093707384528587198468 = true
              exact c186
            · show enumF p T ms 10 6 0 748928267613174845594923384468940789858392541761541 = true
              exact c187
          · show enumF p T ms 11 5 4 1122707333639513747832823794922974384262907741343744 = true
            exact c188
          · show enumF p T ms 11 5 3 1496943118954747792726712999356243391036742713741312 = true
            exact c189
          · show enumF p T ms 11 5 2 1871178904269981837620602203789512397810577686138880 = true
            exact c190
          · show enumF p T ms 11 5 1 2245414689585215882514491408222781404584412658536448 = true
            exact c191
          · show enumF p T ms 11 5 0 2619650474900449927408380612656050411358247630934016 = true
            exact c192
        · show enumF p T ms 12 4 5 374327129162124038332654039715141555376056946401281 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 5 374327129162124038332654039715141555376056946401281 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 374327129162124038332654039715141555376056946401281 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 374327129162124038332654039715141555376056946401281 = true
                exact c193
              · show enumF p T ms 9 7 4 374327151468315084286526535240573452615086757654529 = true
                exact c194
              · show enumF p T ms 9 7 3 374327173774506130240399030766005349854116568907777 = true
                exact c195
              · show enumF p T ms 9 7 2 374327196080697176194271526291437247093146380161025 = true
                exact c196
              · show enumF p T ms 9 7 1 374327218386888222148144021816869144332176191414273 = true
                exact c197
              · show enumF p T ms 9 7 0 374327240693079268102016517342301041571206002667521 = true
                exact c198
            · show enumF p T ms 10 6 4 374418473019903066863851798510988637849920900964354 = true
              exact c199
            · show enumF p T ms 10 6 3 374509816877682095395049557306835720323784855527427 = true
              exact c200
            · show enumF p T ms 10 6 2 374601160735461123926247316102682802797648810090500 = true
              exact c201
            · show enumF p T ms 10 6 1 374692504593240152457445074898529885271512764653573 = true
              exact c202
            · show enumF p T ms 10 6 0 374783848451019180988642833694376967745376719216646 = true
              exact c203
          · show enumF p T ms 11 5 4 748562914477358083226543244148410562149891918798849 = true
            exact c204
          · show enumF p T ms 11 5 3 1122798699792592128120432448581679568923726891196417 = true
            exact c205
          · show enumF p T ms 11 5 2 1497034485107826173014321653014948575697561863593985 = true
            exact c206
          · show enumF p T ms 11 5 1 1871270270423060217908210857448217582471396835991553 = true
            exact c207
          · show enumF p T ms 11 5 0 2245506055738294262802100061881486589245231808389121 = true
            exact c208
        · show enumF p T ms 12 4 4 374418495315202418620262693373846740036876096253954 = true
          exact c209
        · show enumF p T ms 12 4 3 374509861468280798907871347032551924697695246106627 = true
          exact c210
        · show enumF p T ms 12 4 2 374601227621359179195480000691257109358514395959300 = true
          exact c211
        · show enumF p T ms 12 4 1 374692593774437559483088654349962294019333545811973 = true
          exact c212
        · show enumF p T ms 12 4 0 374783959927515939770697308008667478680152695664646 = true
          exact c213
      · show enumF p T ms 13 3 5 748471526018091316090090772112872741430475593097216 = true
        apply enumF_of; intro c hc; interval_cases c
        · show enumF p T ms 12 4 5 748471526018091316090090772112872741430475593097216 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 5 748471526018091316090090772112872741430475593097216 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 748471526018091316090090772112872741430475593097216 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 748471526018091316090090772112872741430475593097216 = true
                exact c214
              · show enumF p T ms 9 7 4 748471548324282362043963267638304638669505404350464 = true
                exact c215
              · show enumF p T ms 9 7 3 748471570630473407997835763163736535908535215603712 = true
                exact c216
              · show enumF p T ms 9 7 2 748471592936664453951708258689168433147565026856960 = true
                exact c217
              · show enumF p T ms 9 7 1 748471615242855499905580754214600330386594838110208 = true
                exact c218
              · show enumF p T ms 9 7 0 748471637549046545859453249740032227625624649363456 = true
                exact c219
            · show enumF p T ms 10 6 4 748562869875870344621288530908719823904339547660289 = true
              exact c220
            · show enumF p T ms 10 6 3 748654213733649373152486289704566906378203502223362 = true
              exact c221
            · show enumF p T ms 10 6 2 748745557591428401683684048500413988852067456786435 = true
              exact c222
            · show enumF p T ms 10 6 1 748836901449207430214881807296261071325931411349508 = true
              exact c223
            · show enumF p T ms 10 6 0 748928245306986458746079566092108153799795365912581 = true
              exact c224
          · show enumF p T ms 11 5 4 1122707311333325360983979976546141748204310565494784 = true
            exact c225
          · show enumF p T ms 11 5 3 1496943096648559405877869180979410754978145537892352 = true
            exact c226
          · show enumF p T ms 11 5 2 1871178881963793450771758385412679761751980510289920 = true
            exact c227
          · show enumF p T ms 11 5 1 2245414667279027495665647589845948768525815482687488 = true
            exact c228
          · show enumF p T ms 11 5 0 2619650452594261540559536794279217775299650455085056 = true
            exact c229
        · show enumF p T ms 12 4 4 748562892171169696377699425771577926091294742949889 = true
          exact c230
        · show enumF p T ms 12 4 3 748654258324248076665308079430283110752113892802562 = true
          exact c231
        · show enumF p T ms 12 4 2 748745624477326456952916733088988295412933042655235 = true
          exact c232
        · show enumF p T ms 12 4 1 748836990630404837240525386747693480073752192507908 = true
          exact c233
        · show enumF p T ms 12 4 0 748928356783483217528134040406398664734571342360581 = true
          exact c234
      · show enumF p T ms 13 3 4 1122707289027136974135136158169309112145713389645824 = true
        exact c235
      · show enumF p T ms 13 3 3 1496943052036182632180181544225745482860951186194432 = true
        exact c236
      · show enumF p T ms 13 3 2 1871178815045228290225226930282181853576188982743040 = true
        exact c237
      · show enumF p T ms 13 3 1 2245414578054273948270272316338618224291426779291648 = true
        exact c238
      · show enumF p T ms 13 3 0 2619650341063319606315317702395054595006664575840256 = true
        exact c239
    · show enumF p T ms 14 2 6 374144441457457674818841471794196260589278699978753 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 6 374144441457457674818841471794196260589278699978753 = true
        apply enumF_of; intro c hc; interval_cases c
        · show enumF p T ms 12 4 6 374144441457457674818841471794196260589278699978753 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 6 374144441457457674818841471794196260589278699978753 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 6 374144441457457674818841471794196260589278699978753 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 6 374144441457457674818841471794196260589278699978753 = true
                apply enumF_of; intro c hc; interval_cases c
                · show enumF p T ms 8 8 6 374144441457457674818841471794196260589278699978753 = true
                  exact c240
                · show enumF p T ms 8 8 5 748288860619613340074317586210642064943793651585026 = true
                  exact c241
                · show enumF p T ms 8 8 4 1122433279781769005329793700627087869298308603191299 = true
                  exact c242
                · show enumF p T ms 8 8 3 1496577698943924670585269815043533673652823554797572 = true
                  exact c243
                · show enumF p T ms 8 8 2 1870722118106080335840745929459979478007338506403845 = true
                  exact c244
                · show enumF p T ms 8 8 1 2244866537268236001096222043876425282361853458010118 = true
                  exact c245
                · show enumF p T ms 8 8 0 2619010956430391666351698158292871086716368409616391 = true
                  exact c246
              · show enumF p T ms 9 7 5 374144463763648720772713967319628157828308511232001 = true
                exact c247
              · show enumF p T ms 9 7 4 374144486069839766726586462845060055067338322485249 = true
                exact c248
              · show enumF p T ms 9 7 3 374144508376030812680458958370491952306368133738497 = true
                exact c249
              · show enumF p T ms 9 7 2 374144530682221858634331453895923849545397944991745 = true
                exact c250
              · show enumF p T ms 9 7 1 374144552988412904588203949421355746784427756244993 = true
                exact c251
              · show enumF p T ms 9 7 0 374144575294603950542076444946787644023457567498241 = true
                exact c252
            · show enumF p T ms 10 6 5 374235785315236703350039230590043343063142654541826 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 374235785315236703350039230590043343063142654541826 = true
                exact c253
              · show enumF p T ms 9 7 4 374235807621427749303911726115475240302172465795074 = true
                exact c254
              · show enumF p T ms 9 7 3 374235829927618795257784221640907137541202277048322 = true
                exact c255
              · show enumF p T ms 9 7 2 374235852233809841211656717166339034780232088301570 = true
                exact c256
              · show enumF p T ms 9 7 1 374235874540000887165529212691770932019261899554818 = true
                exact c257
              · show enumF p T ms 9 7 0 374235896846191933119401708217202829258291710808066 = true
                exact c258
            · show enumF p T ms 10 6 4 374327129173015731881236989385890425537006609104899 = true
              exact c259
            · show enumF p T ms 10 6 3 374418473030794760412434748181737508010870563667972 = true
              exact c260
            · show enumF p T ms 10 6 2 374509816888573788943632506977584590484734518231045 = true
              exact c261
            · show enumF p T ms 10 6 1 374601160746352817474830265773431672958598472794118 = true
              exact c262
            · show enumF p T ms 10 6 0 374692504604131846006028024569278755432462427357191 = true
              exact c263
          · show enumF p T ms 11 5 5 748380226772691719712730676227465267363113672376321 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 748380226772691719712730676227465267363113672376321 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 748380226772691719712730676227465267363113672376321 = true
                exact c264
              · show enumF p T ms 9 7 4 748380249078882765666603171752897164602143483629569 = true
                exact c265
              · show enumF p T ms 9 7 3 748380271385073811620475667278329061841173294882817 = true
                exact c266
              · show enumF p T ms 9 7 2 748380293691264857574348162803760959080203106136065 = true
                exact c267
              · show enumF p T ms 9 7 1 748380315997455903528220658329192856319232917389313 = true
                exact c268
              · show enumF p T ms 9 7 0 748380338303646949482093153854624753558262728642561 = true
                exact c269
            · show enumF p T ms 10 6 4 748471570630470748243928435023312349836977626939394 = true
              exact c270
            · show enumF p T ms 10 6 3 748562914488249776775126193819159432310841581502467 = true
              exact c271
            · show enumF p T ms 10 6 2 748654258346028805306323952615006514784705536065540 = true
              exact c272
            · show enumF p T ms 10 6 1 748745602203807833837521711410853597258569490628613 = true
              exact c273
            · show enumF p T ms 10 6 0 748836946061586862368719470206700679732433445191686 = true
              exact c274
          · show enumF p T ms 11 5 4 1122616012087925764606619880660734274136948644773889 = true
            exact c275
          · show enumF p T ms 11 5 3 1496851797403159809500509085094003280910783617171457 = true
            exact c276
          · show enumF p T ms 11 5 2 1871087582718393854394398289527272287684618589569025 = true
            exact c277
          · show enumF p T ms 11 5 1 2245323368033627899288287493960541294458453561966593 = true
            exact c278
          · show enumF p T ms 11 5 0 2619559153348861944182176698393810301232288534364161 = true
            exact c279
        · show enumF p T ms 12 4 5 374235807610536055106450125452901445250097849831426 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 5 374235807610536055106450125452901445250097849831426 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 374235807610536055106450125452901445250097849831426 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 374235807610536055106450125452901445250097849831426 = true
                exact c280
              · show enumF p T ms 9 7 4 374235829916727101060322620978333342489127661084674 = true
                exact c281
              · show enumF p T ms 9 7 3 374235852222918147014195116503765239728157472337922 = true
                exact c282
              · show enumF p T ms 9 7 2 374235874529109192968067612029197136967187283591170 = true
                exact c283
              · show enumF p T ms 9 7 1 374235896835300238921940107554629034206217094844418 = true
                exact c284
              · show enumF p T ms 9 7 0 374235919141491284875812603080060931445246906097666 = true
                exact c285
            · show enumF p T ms 10 6 4 374327151468315083637647884248748527723961804394499 = true
              exact c286
            · show enumF p T ms 10 6 3 374418495326094112168845643044595610197825758957572 = true
              exact c287
            · show enumF p T ms 10 6 2 374509839183873140700043401840442692671689713520645 = true
              exact c288
            · show enumF p T ms 10 6 1 374601183041652169231241160636289775145553668083718 = true
              exact c289
            · show enumF p T ms 10 6 0 374692526899431197762438919432136857619417622646791 = true
              exact c290
          · show enumF p T ms 11 5 4 748471592925770100000339329886170452023932822228994 = true
            exact c291
          · show enumF p T ms 11 5 3 1122707378241004144894228534319439458797767794626562 = true
            exact c292
          · show enumF p T ms 11 5 2 1496943163556238189788117738752708465571602767024130 = true
            exact c293
          · show enumF p T ms 11 5 1 1871178948871472234682006943185977472345437739421698 = true
            exact c294
          · show enumF p T ms 11 5 0 2245414734186706279575896147619246479119272711819266 = true
            exact c295
        · show enumF p T ms 12 4 4 374327173763614435394058779111606629910916999684099 = true
          exact c296
        · show enumF p T ms 12 4 3 374418539916692815681667432770311814571736149536772 = true
          exact c297
        · show enumF p T ms 12 4 2 374509906069771195969276086429016999232555299389445 = true
          exact c298
        · show enumF p T ms 12 4 1 374601272222849576256884740087722183893374449242118 = true
          exact c299
        · show enumF p T ms 12 4 0 374692638375927956544493393746427368554193599094791 = true
          exact c300
      · show enumF p T ms 13 3 5 748380204466503332863886857850632631304516496527361 = true
        apply enumF_of; intro c hc; interval_cases c
        · show enumF p T ms 12 4 5 748380204466503332863886857850632631304516496527361 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 5 748380204466503332863886857850632631304516496527361 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 748380204466503332863886857850632631304516496527361 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 748380204466503332863886857850632631304516496527361 = true
                exact c301
              · show enumF p T ms 9 7 4 748380226772694378817759353376064528543546307780609 = true
                exact c302
              · show enumF p T ms 9 7 3 748380249078885424771631848901496425782576119033857 = true
                exact c303
              · show enumF p T ms 9 7 2 748380271385076470725504344426928323021605930287105 = true
                exact c304
              · show enumF p T ms 9 7 1 748380293691267516679376839952360220260635741540353 = true
                exact c305
              · show enumF p T ms 9 7 0 748380315997458562633249335477792117499665552793601 = true
                exact c306
            · show enumF p T ms 10 6 4 748471548324282361395084616646479713778380451090434 = true
              exact c307
            · show enumF p T ms 10 6 3 748562892182061389926282375442326796252244405653507 = true
              exact c308
            · show enumF p T ms 10 6 2 748654236039840418457480134238173878726108360216580 = true
              exact c309
            · show enumF p T ms 10 6 1 748745579897619446988677893034020961199972314779653 = true
              exact c310
            · show enumF p T ms 10 6 0 748836923755398475519875651829868043673836269342726 = true
              exact c311
          · show enumF p T ms 11 5 4 1122615989781737377757776062283901638078351468924929 = true
            exact c312
          · show enumF p T ms 11 5 3 1496851775096971422651665266717170644852186441322497 = true
            exact c313
          · show enumF p T ms 11 5 2 1871087560412205467545554471150439651626021413720065 = true
            exact c314
          · show enumF p T ms 11 5 1 2245323345727439512439443675583708658399856386117633 = true
            exact c315
          · show enumF p T ms 11 5 0 2619559131042673557333332880016977665173691358515201 = true
            exact c316
        · show enumF p T ms 12 4 4 748471570619581713151495511509337815965335646380034 = true
          exact c317
        · show enumF p T ms 12 4 3 748562936772660093439104165168043000626154796232707 = true
          exact c318
        · show enumF p T ms 12 4 2 748654302925738473726712818826748185286973946085380 = true
          exact c319
        · show enumF p T ms 12 4 1 748745669078816854014321472485453369947793095938053 = true
          exact c320
        · show enumF p T ms 12 4 0 748837035231895234301930126144158554608612245790726 = true
          exact c321
      · show enumF p T ms 13 3 4 1122615967475548990908932243907069002019754293075969 = true
        exact c322
      · show enumF p T ms 13 3 3 1496851730484594648953977629963505372734992089624577 = true
        exact c323
      · show enumF p T ms 13 3 2 1871087493493640306999023016019941743450229886173185 = true
        exact c324
      · show enumF p T ms 13 3 1 2245323256502685965044068402076378114165467682721793 = true
        exact c325
      · show enumF p T ms 13 3 0 2619559019511731623089113788132814484880705479270401 = true
        exact c326
    · show enumF p T ms 14 2 5 748288882914915349637682943588392521178557399957506 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 5 748288882914915349637682943588392521178557399957506 = true
        apply enumF_of; intro c hc; interval_cases c
        · show enumF p T ms 12 4 5 748288882914915349637682943588392521178557399957506 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 5 748288882914915349637682943588392521178557399957506 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 748288882914915349637682943588392521178557399957506 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 748288882914915349637682943588392521178557399957506 = true
                exact c327
              · show enumF p T ms 9 7 4 748288905221106395591555439113824418417587211210754 = true
                exact c328
              · show enumF p T ms 9 7 3 748288927527297441545427934639256315656617022464002 = true
                exact c329
              · show enumF p T ms 9 7 2 748288949833488487499300430164688212895646833717250 = true
                exact c330
              · show enumF p T ms 9 7 1 748288972139679533453172925690120110134676644970498 = true
                exact c331
              · show enumF p T ms 9 7 0 748288994445870579407045421215552007373706456223746 = true
                exact c332
            · show enumF p T ms 10 6 4 748380226772694378168880702384239603652421354520579 = true
              exact c333
            · show enumF p T ms 10 6 3 748471570630473406700078461180086686126285309083652 = true
              exact c334
            · show enumF p T ms 10 6 2 748562914488252435231276219975933768600149263646725 = true
              exact c335
            · show enumF p T ms 10 6 1 748654258346031463762473978771780851074013218209798 = true
              exact c336
            · show enumF p T ms 10 6 0 748745602203810492293671737567627933547877172772871 = true
              exact c337
          · show enumF p T ms 11 5 4 1122524668230149394531572148021661527952392372355074 = true
            exact c338
          · show enumF p T ms 11 5 3 1496760453545383439425461352454930534726227344752642 = true
            exact c339
          · show enumF p T ms 11 5 2 1870996238860617484319350556888199541500062317150210 = true
            exact c340
          · show enumF p T ms 11 5 1 2245232024175851529213239761321468548273897289547778 = true
            exact c341
          · show enumF p T ms 11 5 0 2619467809491085574107128965754737555047732261945346 = true
            exact c342
        · show enumF p T ms 12 4 4 748380249067993729925291597247097705839376549810179 = true
          exact c343
        · show enumF p T ms 12 4 3 748471615221072110212900250905802890500195699662852 = true
          exact c344
        · show enumF p T ms 12 4 2 748562981374150490500508904564508075161014849515525 = true
          exact c345
        · show enumF p T ms 12 4 1 748654347527228870788117558223213259821833999368198 = true
          exact c346
        · show enumF p T ms 12 4 0 748745713680307251075726211881918444482653149220871 = true
          exact c347
      · show enumF p T ms 13 3 4 1122524645923961007682728329644828891893795196506114 = true
        exact c348
      · show enumF p T ms 13 3 3 1496760408933006665727773715701265262609032993054722 = true
        exact c349
      · show enumF p T ms 13 3 2 1870996171942052323772819101757701633324270789603330 = true
        exact c350
      · show enumF p T ms 13 3 1 2245231934951097981817864487814138004039508586151938 = true
        exact c351
      · show enumF p T ms 13 3 0 2619467697960143639862909873870574374754746382700546 = true
        exact c352
    · show enumF p T ms 14 2 4 1122433324372373024456524415382588781767836099936259 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 4 1122433324372373024456524415382588781767836099936259 = true
        exact c353
      · show enumF p T ms 13 3 3 1496669087381418682501569801439025152483073896484867 = true
        exact c354
      · show enumF p T ms 13 3 2 1870904850390464340546615187495461523198311693033475 = true
        exact c355
      · show enumF p T ms 13 3 1 2245140613399509998591660573551897893913549489582083 = true
        exact c356
      · show enumF p T ms 13 3 0 2619376376408555656636705959608334264628787286130691 = true
        exact c357
    · show enumF p T ms 14 2 3 1496577765829830699275365887176785042357114799915012 = true
      exact c358
    · show enumF p T ms 14 2 2 1870722207287288374094207358970981302946393499893765 = true
      exact c359
    · show enumF p T ms 14 2 1 2244866648744746048913048830765177563535672199872518 = true
      exact c360
    · show enumF p T ms 14 2 0 2619011090202203723731890302559373824124950899851271 = true
      exact c361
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
                  exact c362
                · show enumF p T ms 8 8 5 374144419162155665255476114416445804354514951606273 = true
                  exact c363
                · show enumF p T ms 8 8 4 748288838324311330510952228832891608709029903212546 = true
                  exact c364
                · show enumF p T ms 8 8 3 1122433257486466995766428343249337413063544854818819 = true
                  exact c365
                · show enumF p T ms 8 8 2 1496577676648622661021904457665783217418059806425092 = true
                  exact c366
                · show enumF p T ms 8 8 1 1870722095810778326277380572082229021772574758031365 = true
                  exact c367
                · show enumF p T ms 8 8 0 2244866514972933991532856686498674826127089709637638 = true
                  exact c368
              · show enumF p T ms 9 7 5 22306191045953872495525431897239029811253248 = true
                exact c369
              · show enumF p T ms 9 7 4 44612382091907744991050863794478059622506496 = true
                exact c370
              · show enumF p T ms 9 7 3 66918573137861617486576295691717089433759744 = true
                exact c371
              · show enumF p T ms 9 7 2 89224764183815489982101727588956119245012992 = true
                exact c372
              · show enumF p T ms 9 7 1 111530955229769362477627159486195149056266240 = true
                exact c373
              · show enumF p T ms 9 7 0 133837146275723234973152591383434178867519488 = true
                exact c374
            · show enumF p T ms 10 6 5 91343857779028531197758795847082473863954563073 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 91343857779028531197758795847082473863954563073 = true
                exact c375
              · show enumF p T ms 9 7 4 91366163970074485070254321278979712893765816321 = true
                exact c376
              · show enumF p T ms 9 7 3 91388470161120438942749846710876951923577069569 = true
                exact c377
              · show enumF p T ms 9 7 2 91410776352166392815245372142774190953388322817 = true
                exact c378
              · show enumF p T ms 9 7 1 91433082543212346687740897574671429983199576065 = true
                exact c379
              · show enumF p T ms 9 7 0 91455388734258300560236423006568669013010829313 = true
                exact c380
            · show enumF p T ms 10 6 4 182687715558057062395517591694164947727909126146 = true
              exact c381
            · show enumF p T ms 10 6 3 274031573337085593593276387541247421591863689219 = true
              exact c382
            · show enumF p T ms 10 6 2 365375431116114124791035183388329895455818252292 = true
              exact c383
            · show enumF p T ms 10 6 1 456719288895142655988793979235412369319772815365 = true
              exact c384
            · show enumF p T ms 10 6 0 548063146674171187186552775082494843183727378438 = true
              exact c385
          · show enumF p T ms 11 5 5 374235785315234044893889204433269006773834972397568 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 374235785315234044893889204433269006773834972397568 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 374235785315234044893889204433269006773834972397568 = true
                exact c386
              · show enumF p T ms 9 7 4 374235807621425090847761699958700904012864783650816 = true
                exact c387
              · show enumF p T ms 9 7 3 374235829927616136801634195484132801251894594904064 = true
                exact c388
              · show enumF p T ms 9 7 2 374235852233807182755506691009564698490924406157312 = true
                exact c389
              · show enumF p T ms 9 7 1 374235874539998228709379186534996595729954217410560 = true
                exact c390
              · show enumF p T ms 9 7 0 374235896846189274663251682060428492968984028663808 = true
                exact c391
            · show enumF p T ms 10 6 4 374327129173013073425086963229116089247698926960641 = true
              exact c392
            · show enumF p T ms 10 6 3 374418473030792101956284722024963171721562881523714 = true
              exact c393
            · show enumF p T ms 10 6 2 374509816888571130487482480820810254195426836086787 = true
              exact c394
            · show enumF p T ms 10 6 1 374601160746350159018680239616657336669290790649860 = true
              exact c395
            · show enumF p T ms 10 6 0 374692504604129187549877998412504419143154745212933 = true
              exact c396
          · show enumF p T ms 11 5 4 748471570630468089787778408866538013547669944795136 = true
            exact c397
          · show enumF p T ms 11 5 3 1122707355945702134681667613299807020321504917192704 = true
            exact c398
          · show enumF p T ms 11 5 2 1496943141260936179575556817733076027095339889590272 = true
            exact c399
          · show enumF p T ms 11 5 1 1871178926576170224469446022166345033869174861987840 = true
            exact c400
          · show enumF p T ms 11 5 0 2245414711891404269363335226599614040643009834385408 = true
            exact c401
        · show enumF p T ms 12 4 5 91366153078380287608653658705184660819149852673 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 5 91366153078380287608653658705184660819149852673 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 91366153078380287608653658705184660819149852673 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 91366153078380287608653658705184660819149852673 = true
                exact c402
              · show enumF p T ms 9 7 4 91388459269426241481149184137081899848961105921 = true
                exact c403
              · show enumF p T ms 9 7 3 91410765460472195353644709568979138878772359169 = true
                exact c404
              · show enumF p T ms 9 7 2 91433071651518149226140235000876377908583612417 = true
                exact c405
              · show enumF p T ms 9 7 1 91455377842564103098635760432773616938394865665 = true
                exact c406
              · show enumF p T ms 9 7 0 91477684033610056971131285864670855968206118913 = true
                exact c407
            · show enumF p T ms 10 6 4 182710010857408818806412454552267134683104415746 = true
              exact c408
            · show enumF p T ms 10 6 3 274053868636437350004171250399349608547058978819 = true
              exact c409
            · show enumF p T ms 10 6 2 365397726415465881201930046246432082411013541892 = true
              exact c410
            · show enumF p T ms 10 6 1 456741584194494412399688842093514556274968104965 = true
              exact c411
            · show enumF p T ms 10 6 0 548085441973522943597447637940597030138922668038 = true
              exact c412
          · show enumF p T ms 11 5 4 374327151468312425181497858091974191434654122250241 = true
            exact c413
          · show enumF p T ms 11 5 3 748562936783546470075387062525243198208489094647809 = true
            exact c414
          · show enumF p T ms 11 5 2 1122798722098780514969276266958512204982324067045377 = true
            exact c415
          · show enumF p T ms 11 5 1 1497034507414014559863165471391781211756159039442945 = true
            exact c416
          · show enumF p T ms 11 5 0 1871270292729248604757054675825050218529994011840513 = true
            exact c417
        · show enumF p T ms 12 4 4 182732306156760575217307317410369321638299705346 = true
          exact c418
        · show enumF p T ms 12 4 3 274098459235140862825960976115553982457449558019 = true
          exact c419
        · show enumF p T ms 12 4 2 365464612313521150434614634820738643276599410692 = true
          exact c420
        · show enumF p T ms 12 4 1 456830765391901438043268293525923304095749263365 = true
          exact c421
        · show enumF p T ms 12 4 0 548196918470281725651921952231107964914899116038 = true
          exact c422
      · show enumF p T ms 13 3 5 374235763009045658045045386056436370715237796548608 = true
        apply enumF_of; intro c hc; interval_cases c
        · show enumF p T ms 12 4 5 374235763009045658045045386056436370715237796548608 = true
          apply enumF_of; intro c hc; interval_cases c
          · show enumF p T ms 11 5 5 374235763009045658045045386056436370715237796548608 = true
            apply enumF_of; intro c hc; interval_cases c
            · show enumF p T ms 10 6 5 374235763009045658045045386056436370715237796548608 = true
              apply enumF_of; intro c hc; interval_cases c
              · show enumF p T ms 9 7 5 374235763009045658045045386056436370715237796548608 = true
                exact c423
              · show enumF p T ms 9 7 4 374235785315236703998917881581868267954267607801856 = true
                exact c424
              · show enumF p T ms 9 7 3 374235807621427749952790377107300165193297419055104 = true
                exact c425
              · show enumF p T ms 9 7 2 374235829927618795906662872632732062432327230308352 = true
                exact c426
              · show enumF p T ms 9 7 1 374235852233809841860535368158163959671357041561600 = true
                exact c427
              · show enumF p T ms 9 7 0 374235874540000887814407863683595856910386852814848 = true
                exact c428
            · show enumF p T ms 10 6 4 374327106866824686576243144852283453189101751111681 = true
              exact c429
            · show enumF p T ms 10 6 3 374418450724603715107440903648130535662965705674754 = true
              exact c430
            · show enumF p T ms 10 6 2 374509794582382743638638662443977618136829660237827 = true
              exact c431
            · show enumF p T ms 10 6 1 374601138440161772169836421239824700610693614800900 = true
              exact c432
            · show enumF p T ms 10 6 0 374692482297940800701034180035671783084557569363973 = true
              exact c433
          · show enumF p T ms 11 5 4 748471548324279702938934590489705377489072768946176 = true
            exact c434
          · show enumF p T ms 11 5 3 1122707333639513747832823794922974384262907741343744 = true
            exact c435
          · show enumF p T ms 11 5 2 1496943118954747792726712999356243391036742713741312 = true
            exact c436
          · show enumF p T ms 11 5 1 1871178904269981837620602203789512397810577686138880 = true
            exact c437
          · show enumF p T ms 11 5 0 2245414689585215882514491408222781404584412658536448 = true
            exact c438
        · show enumF p T ms 12 4 4 374327129162124038332654039715141555376056946401281 = true
          exact c439
        · show enumF p T ms 12 4 3 374418495315202418620262693373846740036876096253954 = true
          exact c440
        · show enumF p T ms 12 4 2 374509861468280798907871347032551924697695246106627 = true
          exact c441
        · show enumF p T ms 12 4 1 374601227621359179195480000691257109358514395959300 = true
          exact c442
        · show enumF p T ms 12 4 0 374692593774437559483088654349962294019333545811973 = true
          exact c443
      · show enumF p T ms 13 3 4 748471526018091316090090772112872741430475593097216 = true
        exact c444
      · show enumF p T ms 13 3 3 1122707289027136974135136158169309112145713389645824 = true
        exact c445
      · show enumF p T ms 13 3 2 1496943052036182632180181544225745482860951186194432 = true
        exact c446
      · show enumF p T ms 13 3 1 1871178815045228290225226930282181853576188982743040 = true
        exact c447
      · show enumF p T ms 13 3 0 2245414578054273948270272316338618224291426779291648 = true
        exact c448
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
                exact c449
              · show enumF p T ms 9 7 4 374144463763648720772713967319628157828308511232001 = true
                exact c450
              · show enumF p T ms 9 7 3 374144486069839766726586462845060055067338322485249 = true
                exact c451
              · show enumF p T ms 9 7 2 374144508376030812680458958370491952306368133738497 = true
                exact c452
              · show enumF p T ms 9 7 1 374144530682221858634331453895923849545397944991745 = true
                exact c453
              · show enumF p T ms 9 7 0 374144552988412904588203949421355746784427756244993 = true
                exact c454
            · show enumF p T ms 10 6 4 374235785315236703350039230590043343063142654541826 = true
              exact c455
            · show enumF p T ms 10 6 3 374327129173015731881236989385890425537006609104899 = true
              exact c456
            · show enumF p T ms 10 6 2 374418473030794760412434748181737508010870563667972 = true
              exact c457
            · show enumF p T ms 10 6 1 374509816888573788943632506977584590484734518231045 = true
              exact c458
            · show enumF p T ms 10 6 0 374601160746352817474830265773431672958598472794118 = true
              exact c459
          · show enumF p T ms 11 5 4 748380226772691719712730676227465267363113672376321 = true
            exact c460
          · show enumF p T ms 11 5 3 1122616012087925764606619880660734274136948644773889 = true
            exact c461
          · show enumF p T ms 11 5 2 1496851797403159809500509085094003280910783617171457 = true
            exact c462
          · show enumF p T ms 11 5 1 1871087582718393854394398289527272287684618589569025 = true
            exact c463
          · show enumF p T ms 11 5 0 2245323368033627899288287493960541294458453561966593 = true
            exact c464
        · show enumF p T ms 12 4 4 374235807610536055106450125452901445250097849831426 = true
          exact c465
        · show enumF p T ms 12 4 3 374327173763614435394058779111606629910916999684099 = true
          exact c466
        · show enumF p T ms 12 4 2 374418539916692815681667432770311814571736149536772 = true
          exact c467
        · show enumF p T ms 12 4 1 374509906069771195969276086429016999232555299389445 = true
          exact c468
        · show enumF p T ms 12 4 0 374601272222849576256884740087722183893374449242118 = true
          exact c469
      · show enumF p T ms 13 3 4 748380204466503332863886857850632631304516496527361 = true
        exact c470
      · show enumF p T ms 13 3 3 1122615967475548990908932243907069002019754293075969 = true
        exact c471
      · show enumF p T ms 13 3 2 1496851730484594648953977629963505372734992089624577 = true
        exact c472
      · show enumF p T ms 13 3 1 1871087493493640306999023016019941743450229886173185 = true
        exact c473
      · show enumF p T ms 13 3 0 2245323256502685965044068402076378114165467682721793 = true
        exact c474
    · show enumF p T ms 14 2 4 748288882914915349637682943588392521178557399957506 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 4 748288882914915349637682943588392521178557399957506 = true
        exact c475
      · show enumF p T ms 13 3 3 1122524645923961007682728329644828891893795196506114 = true
        exact c476
      · show enumF p T ms 13 3 2 1496760408933006665727773715701265262609032993054722 = true
        exact c477
      · show enumF p T ms 13 3 1 1870996171942052323772819101757701633324270789603330 = true
        exact c478
      · show enumF p T ms 13 3 0 2245231934951097981817864487814138004039508586151938 = true
        exact c479
    · show enumF p T ms 14 2 3 1122433324372373024456524415382588781767836099936259 = true
      exact c480
    · show enumF p T ms 14 2 2 1496577765829830699275365887176785042357114799915012 = true
      exact c481
    · show enumF p T ms 14 2 1 1870722207287288374094207358970981302946393499893765 = true
      exact c482
    · show enumF p T ms 14 2 0 2244866648744746048913048830765177563535672199872518 = true
      exact c483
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
                exact c484
              · show enumF p T ms 9 7 4 22306191045953872495525431897239029811253248 = true
                exact c485
              · show enumF p T ms 9 7 3 44612382091907744991050863794478059622506496 = true
                exact c486
              · show enumF p T ms 9 7 2 66918573137861617486576295691717089433759744 = true
                exact c487
              · show enumF p T ms 9 7 1 89224764183815489982101727588956119245012992 = true
                exact c488
              · show enumF p T ms 9 7 0 111530955229769362477627159486195149056266240 = true
                exact c489
            · show enumF p T ms 10 6 4 91343857779028531197758795847082473863954563073 = true
              exact c490
            · show enumF p T ms 10 6 3 182687715558057062395517591694164947727909126146 = true
              exact c491
            · show enumF p T ms 10 6 2 274031573337085593593276387541247421591863689219 = true
              exact c492
            · show enumF p T ms 10 6 1 365375431116114124791035183388329895455818252292 = true
              exact c493
            · show enumF p T ms 10 6 0 456719288895142655988793979235412369319772815365 = true
              exact c494
          · show enumF p T ms 11 5 4 374235785315234044893889204433269006773834972397568 = true
            exact c495
          · show enumF p T ms 11 5 3 748471570630468089787778408866538013547669944795136 = true
            exact c496
          · show enumF p T ms 11 5 2 1122707355945702134681667613299807020321504917192704 = true
            exact c497
          · show enumF p T ms 11 5 1 1496943141260936179575556817733076027095339889590272 = true
            exact c498
          · show enumF p T ms 11 5 0 1871178926576170224469446022166345033869174861987840 = true
            exact c499
        · show enumF p T ms 12 4 4 91366153078380287608653658705184660819149852673 = true
          exact c500
        · show enumF p T ms 12 4 3 182732306156760575217307317410369321638299705346 = true
          exact c501
        · show enumF p T ms 12 4 2 274098459235140862825960976115553982457449558019 = true
          exact c502
        · show enumF p T ms 12 4 1 365464612313521150434614634820738643276599410692 = true
          exact c503
        · show enumF p T ms 12 4 0 456830765391901438043268293525923304095749263365 = true
          exact c504
      · show enumF p T ms 13 3 4 374235763009045658045045386056436370715237796548608 = true
        exact c505
      · show enumF p T ms 13 3 3 748471526018091316090090772112872741430475593097216 = true
        exact c506
      · show enumF p T ms 13 3 2 1122707289027136974135136158169309112145713389645824 = true
        exact c507
      · show enumF p T ms 13 3 1 1496943052036182632180181544225745482860951186194432 = true
        exact c508
      · show enumF p T ms 13 3 0 1871178815045228290225226930282181853576188982743040 = true
        exact c509
    · show enumF p T ms 14 2 4 374144441457457674818841471794196260589278699978753 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 4 374144441457457674818841471794196260589278699978753 = true
        exact c510
      · show enumF p T ms 13 3 3 748380204466503332863886857850632631304516496527361 = true
        exact c511
      · show enumF p T ms 13 3 2 1122615967475548990908932243907069002019754293075969 = true
        exact c512
      · show enumF p T ms 13 3 1 1496851730484594648953977629963505372734992089624577 = true
        exact c513
      · show enumF p T ms 13 3 0 1871087493493640306999023016019941743450229886173185 = true
        exact c514
    · show enumF p T ms 14 2 3 748288882914915349637682943588392521178557399957506 = true
      exact c515
    · show enumF p T ms 14 2 2 1122433324372373024456524415382588781767836099936259 = true
      exact c516
    · show enumF p T ms 14 2 1 1496577765829830699275365887176785042357114799915012 = true
      exact c517
    · show enumF p T ms 14 2 0 1870722207287288374094207358970981302946393499893765 = true
      exact c518
  · show enumF p T ms 15 1 4 0 = true
    apply enumF_of; intro c hc; interval_cases c
    · show enumF p T ms 14 2 4 0 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 4 0 = true
        exact c519
      · show enumF p T ms 13 3 3 374235763009045658045045386056436370715237796548608 = true
        exact c520
      · show enumF p T ms 13 3 2 748471526018091316090090772112872741430475593097216 = true
        exact c521
      · show enumF p T ms 13 3 1 1122707289027136974135136158169309112145713389645824 = true
        exact c522
      · show enumF p T ms 13 3 0 1496943052036182632180181544225745482860951186194432 = true
        exact c523
    · show enumF p T ms 14 2 3 374144441457457674818841471794196260589278699978753 = true
      exact c524
    · show enumF p T ms 14 2 2 748288882914915349637682943588392521178557399957506 = true
      exact c525
    · show enumF p T ms 14 2 1 1122433324372373024456524415382588781767836099936259 = true
      exact c526
    · show enumF p T ms 14 2 0 1496577765829830699275365887176785042357114799915012 = true
      exact c527
  · show enumF p T ms 15 1 3 0 = true
    exact c528
  · show enumF p T ms 15 1 2 0 = true
    exact c529
  · show enumF p T ms 15 1 1 0 = true
    exact c530
  · show enumF p T ms 15 1 0 0 = true
    exact c531

end Binary73.TypeBC.Data.C2.T1
