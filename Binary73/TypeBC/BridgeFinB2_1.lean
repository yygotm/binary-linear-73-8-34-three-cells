import Binary73.TypeBC.BridgeFinB



namespace Binary73.TypeBC.Bridge

set_option maxRecDepth 100000

theorem flB2_1 : ∀ g < 128, ∀ i < 3, chkB2 i (g + 128 * 1) = true := by decide +kernel

end Binary73.TypeBC.Bridge
