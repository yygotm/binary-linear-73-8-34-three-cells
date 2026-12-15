import Binary73.TypeBC.BridgeFin



namespace Binary73.TypeBC.Bridge

theorem fl3C_0 : ∀ g < 256, ∀ ε < 16, chk3C (g + 256 * 0) ε = true := by decide +kernel
theorem fl3C_1 : ∀ g < 256, ∀ ε < 16, chk3C (g + 256 * 1) ε = true := by decide +kernel
theorem fl3C_2 : ∀ g < 256, ∀ ε < 16, chk3C (g + 256 * 2) ε = true := by decide +kernel
theorem fl3C_3 : ∀ g < 256, ∀ ε < 16, chk3C (g + 256 * 3) ε = true := by decide +kernel

theorem fl3C_all (g ε : Nat) (h : g < 1024) (he : ε < 16) : chk3C g ε = true := by
  obtain ⟨r, q, hr, hq, rfl⟩ : ∃ r q, r < 256 ∧ q < 4 ∧ g = r + 256 * q :=
    ⟨g % 256, g / 256, Nat.mod_lt _ (by decide), by omega, by omega⟩
  interval_cases q
  · exact fl3C_0 r hr ε he
  · exact fl3C_1 r hr ε he
  · exact fl3C_2 r hr ε he
  · exact fl3C_3 r hr ε he

end Binary73.TypeBC.Bridge
