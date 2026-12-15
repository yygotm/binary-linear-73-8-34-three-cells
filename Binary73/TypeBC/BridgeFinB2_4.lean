import Binary73.TypeBC.BridgeFinB



namespace Binary73.TypeBC.Bridge

set_option maxRecDepth 100000

theorem flB2_4 : ∀ g < 128, ∀ i < 3, chkB2 i (g + 128 * 4) = true := by decide +kernel

end Binary73.TypeBC.Bridge
