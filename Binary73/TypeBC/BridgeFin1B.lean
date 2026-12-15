import Binary73.TypeBC.BridgeFin



namespace Binary73.TypeBC.Bridge

set_option maxRecDepth 100000

theorem fl1B_0 : ∀ S < 4096, chk1B (S + 4096 * 0) = true := by decide +kernel
theorem fl1B_1 : ∀ S < 4096, chk1B (S + 4096 * 1) = true := by decide +kernel
theorem fl1B_2 : ∀ S < 4096, chk1B (S + 4096 * 2) = true := by decide +kernel
theorem fl1B_3 : ∀ S < 4096, chk1B (S + 4096 * 3) = true := by decide +kernel
theorem fl1B_4 : ∀ S < 4096, chk1B (S + 4096 * 4) = true := by decide +kernel
theorem fl1B_5 : ∀ S < 4096, chk1B (S + 4096 * 5) = true := by decide +kernel
theorem fl1B_6 : ∀ S < 4096, chk1B (S + 4096 * 6) = true := by decide +kernel
theorem fl1B_7 : ∀ S < 4096, chk1B (S + 4096 * 7) = true := by decide +kernel
theorem fl1B_8 : ∀ S < 4096, chk1B (S + 4096 * 8) = true := by decide +kernel
theorem fl1B_9 : ∀ S < 4096, chk1B (S + 4096 * 9) = true := by decide +kernel
theorem fl1B_10 : ∀ S < 4096, chk1B (S + 4096 * 10) = true := by decide +kernel
theorem fl1B_11 : ∀ S < 4096, chk1B (S + 4096 * 11) = true := by decide +kernel
theorem fl1B_12 : ∀ S < 4096, chk1B (S + 4096 * 12) = true := by decide +kernel
theorem fl1B_13 : ∀ S < 4096, chk1B (S + 4096 * 13) = true := by decide +kernel
theorem fl1B_14 : ∀ S < 4096, chk1B (S + 4096 * 14) = true := by decide +kernel
theorem fl1B_15 : ∀ S < 4096, chk1B (S + 4096 * 15) = true := by decide +kernel

theorem fl1B_all (S : Nat) (h : S < 65536) : chk1B S = true := by
  obtain ⟨r, q, hr, hq, rfl⟩ : ∃ r q, r < 4096 ∧ q < 16 ∧ S = r + 4096 * q :=
    ⟨S % 4096, S / 4096, Nat.mod_lt _ (by decide), by omega, by omega⟩
  interval_cases q
  · exact fl1B_0 r hr
  · exact fl1B_1 r hr
  · exact fl1B_2 r hr
  · exact fl1B_3 r hr
  · exact fl1B_4 r hr
  · exact fl1B_5 r hr
  · exact fl1B_6 r hr
  · exact fl1B_7 r hr
  · exact fl1B_8 r hr
  · exact fl1B_9 r hr
  · exact fl1B_10 r hr
  · exact fl1B_11 r hr
  · exact fl1B_12 r hr
  · exact fl1B_13 r hr
  · exact fl1B_14 r hr
  · exact fl1B_15 r hr

end Binary73.TypeBC.Bridge
