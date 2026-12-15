import Binary73.TypeBC.Data.B2.T0.K0
import Binary73.TypeBC.Data.B2.T0.K1

namespace Binary73.TypeBC.Data.B2.T0
open Model Refine Vec RowTab

theorem chk : enumF p T ms 16 0 4 0 = true := by
  apply enumF_of; intro c hc; interval_cases c
  · show enumF p T ms 15 1 4 0 = true
    apply enumF_of; intro c hc; interval_cases c
    · show enumF p T ms 14 2 4 0 = true
      apply enumF_of; intro c hc; interval_cases c
      · show enumF p T ms 13 3 4 0 = true
        exact c0
      · show enumF p T ms 13 3 3 374235763009045658045045386056436370715237796548608 = true
        exact c1
      · show enumF p T ms 13 3 2 748471526018091316090090772112872741430475593097216 = true
        exact c2
      · show enumF p T ms 13 3 1 1122707289027136974135136158169309112145713389645824 = true
        exact c3
      · show enumF p T ms 13 3 0 1496943052036182632180181544225745482860951186194432 = true
        exact c4
    · show enumF p T ms 14 2 3 374144441457457674818841471794196260589278699978753 = true
      exact c5
    · show enumF p T ms 14 2 2 748288882914915349637682943588392521178557399957506 = true
      exact c6
    · show enumF p T ms 14 2 1 1122433324372373024456524415382588781767836099936259 = true
      exact c7
    · show enumF p T ms 14 2 0 1496577765829830699275365887176785042357114799915012 = true
      exact c8
  · show enumF p T ms 15 1 3 0 = true
    exact c9
  · show enumF p T ms 15 1 2 0 = true
    exact c10
  · show enumF p T ms 15 1 1 0 = true
    exact c11
  · show enumF p T ms 15 1 0 0 = true
    exact c12

end Binary73.TypeBC.Data.B2.T0
