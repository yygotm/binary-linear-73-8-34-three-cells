import Binary73.TypeBC.BridgeFinB



namespace Binary73.TypeBC.Bridge

set_option maxRecDepth 100000

theorem flB2_2 : ∀ g < 128, ∀ i < 3, chkB2 i (g + 128 * 2) = true := by decide +kernel

end Binary73.TypeBC.Bridge
