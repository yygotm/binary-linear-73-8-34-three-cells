import Binary73.TypeBC.BridgeFinB2_0
import Binary73.TypeBC.BridgeFinB2_1
import Binary73.TypeBC.BridgeFinB2_2
import Binary73.TypeBC.BridgeFinB2_3
import Binary73.TypeBC.BridgeFinB2_4
import Binary73.TypeBC.BridgeFinB2_5
import Binary73.TypeBC.BridgeFinB2_6
import Binary73.TypeBC.BridgeFinB2_7

namespace Binary73.TypeBC.Bridge

theorem flB2_all (i g : Nat) (hi : i < 3) (hg : g < 1024) : chkB2 i g = true := by
  obtain ⟨r, q, hr, hq, rfl⟩ : ∃ r q, r < 128 ∧ q < 8 ∧ g = r + 128 * q :=
    ⟨g % 128, g / 128, Nat.mod_lt _ (by decide), by omega, by omega⟩
  interval_cases q
  · exact flB2_0 r hr i hi
  · exact flB2_1 r hr i hi
  · exact flB2_2 r hr i hi
  · exact flB2_3 r hr i hi
  · exact flB2_4 r hr i hi
  · exact flB2_5 r hr i hi
  · exact flB2_6 r hr i hi
  · exact flB2_7 r hr i hi

end Binary73.TypeBC.Bridge
