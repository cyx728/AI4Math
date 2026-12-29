import Mathlib.Tactic.Linarith

private theorem tripleGap (a b c d e f : ℤ)
    (hab : a ≤ b) (hbc : b ≤ c) (hde : d ≤ e) (hef : e ≤ f)
    (had : a < d) (h : a + b + c = d + e + f)
    (q : a^2 + b^2 + c^2 = d^2 + e^2 + f^2) : c < f := by
  by_contra! hfc
  have bal : (d-a)*((b-a)+(e-d)) + (c-f)*((c-b)+(f-e)) = 0 := by
    nlinarith only [q, congrArg (fun z => z * (b+e)) h]
  rcases hab.eq_or_lt with rfl | hlt
  · have hcf : f < c := by omega
    nlinarith only [bal, mul_nonneg (sub_nonneg.mpr had.le) (sub_nonneg.mpr hde),
      mul_pos (sub_pos.mpr hcf) (show 0 < c-a+(f-e) by omega)]
  · nlinarith only [bal, mul_pos (sub_pos.mpr had) (show 0 < b-a+(e-d) by omega),
      mul_nonneg (sub_nonneg.mpr hfc) (show 0 ≤ c-b+(f-e) by omega)]

theorem OG.S9971347ef0d00fb54fbb94470cf52e1d : ∀ a b c d e f : Fin 6, a ≤ b → b ≤ c → d ≤ e → e ≤ f → a.val + 1 ≤ d.val → a.val + b.val + c.val = d.val + e.val + f.val → a.val^2 + b.val^2 + c.val^2 = d.val^2 + e.val^2 + f.val^2 → (a,b,c,d,e,f) = (0,3,3,1,1,4) ∨ (a,b,c,d,e,f) = (1,4,4,2,2,5) := by
  intro a b c d e f hab hbc hde hef had h q
  have hcf : (c.val : ℤ) < f.val := by
    apply tripleGap a.val b.val c.val d.val e.val f.val
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact_mod_cast q
  have hd : d.val = a.val + 1 := by omega
  have hf : f.val = c.val + 1 := by omega
  have he : b.val = e.val + 2 := by omega
  rw [hd, hf, he] at q
  have lin : 2 * e.val + 1 = a.val + c.val := by nlinarith only [q]
  have ha : a.val = 0 ∨ a.val = 1 := by omega
  rcases ha with h0 | h1
  · left
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · right
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
