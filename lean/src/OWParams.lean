import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Real Filter

namespace Ostmann

noncomputable def err (D H : ℝ) (k t : ℕ) : ℝ :=
  (k : ℝ) * t * (D * 2 * log (log H) / log H) ^ 2 +
    ((k : ℝ) * (t : ℝ) ^ 2 * (D * t * log (log H) / log H)) ^ t

private theorem floor_decay {L : ℝ} (hL : 0 < L) (hℓ : 2 ≤ log L) :
    exp (-4) ^ ⌊log L⌋₊ ≤ 1 / L ^ 2 := by
  rw [← exp_nat_mul]
  calc
    _ ≤ exp (-((2 : ℕ) * log L)) := by
      apply exp_le_exp.mpr
      push_cast
      linarith [Nat.lt_floor_add_one (log L)]
    _ = 1 / L ^ 2 := by rw [exp_neg, exp_nat_mul, exp_log hL, one_div]

-- The power term uses t = ⌊log L⌋ when possible. For smaller k, one factor
-- of k in the square at t = 2 can be bounded by log L.
private theorem power_term {D L X : ℝ} {k : ℕ}
    (hD : 1 ≤ D) (hL : 0 < L) (hℓ : 2 ≤ log L) (hk : 2 ≤ k)
    (hwin : (k : ℝ) * log L ^ 4 ≤ exp (-4) / D * L)
    (hX : 1 ≤ X) (hkX : (k : ℝ) * log L ^ 3 ≤ X) :
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ k ∧ (t : ℝ) ≤ log L ∧
      ((k : ℝ) * (t : ℝ) ^ 2 * (D * t * log L / L)) ^ t ≤ 64 * D ^ 2 * X / L ^ 2 := by
  have hD₀ : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hℓ₀ : 0 ≤ log L := by linarith
  have hfloor := Nat.floor_le hℓ₀
  by_cases h : ⌊log L⌋₊ ≤ k
  · refine ⟨⌊log L⌋₊, Nat.le_floor (by simpa using hℓ), h, hfloor, ?_⟩
    have hbase :
        (k : ℝ) * (⌊log L⌋₊ : ℝ) ^ 2 * (D * ⌊log L⌋₊ * log L / L) ≤ exp (-4) := by
      calc
        _ ≤ (k : ℝ) * log L ^ 2 * (D * log L * log L / L) := by gcongr
        _ = D * (k * log L ^ 4) / L := by ring
        _ ≤ D * (exp (-4) / D * L) / L := by gcongr
        _ = exp (-4) := by field_simp
    calc
      _ ≤ exp (-4) ^ ⌊log L⌋₊ := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ 1 / L ^ 2 := floor_decay hL hℓ
      _ ≤ 64 * D ^ 2 * X / L ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg L)
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hD)) hX
  · refine ⟨2, le_rfl, hk, by simpa using hℓ, ?_⟩
    have hkl : (k : ℝ) ≤ log L := (Nat.cast_le.mpr (le_of_not_ge h)).trans hfloor
    push_cast
    calc
      _ = 64 * D ^ 2 * (k * log L ^ 2 * k) / L ^ 2 := by ring
      _ ≤ 64 * D ^ 2 * (k * log L ^ 2 * log L) / L ^ 2 := by gcongr
      _ = 64 * D ^ 2 * (k * log L ^ 3) / L ^ 2 := by ring
      _ ≤ 64 * D ^ 2 * X / L ^ 2 := by gcongr

private theorem err_bound {D H X : ℝ} {k : ℕ}
    (hD : 1 ≤ D) (hL : 0 < log H) (hℓ : 2 ≤ log (log H)) (hk : 2 ≤ k)
    (hwin : (k : ℝ) * log (log H) ^ 4 ≤ exp (-4) / D * log H)
    (hX : 1 ≤ X) (hkX : (k : ℝ) * log (log H) ^ 3 ≤ X) :
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ k ∧ (t : ℝ) ≤ log (log H) ∧
      err D H k t ≤ 68 * D ^ 2 * X / (log H) ^ 2 := by
  obtain ⟨t, ht, htk, htℓ, hpow⟩ := power_term hD hL hℓ hk hwin hX hkX
  refine ⟨t, ht, htk, htℓ, ?_⟩
  have hfirst : (k : ℝ) * t * (D * 2 * log (log H) / log H) ^ 2 ≤
      4 * D ^ 2 * X / (log H) ^ 2 := by
    calc
      _ ≤ (k : ℝ) * log (log H) * (D * 2 * log (log H) / log H) ^ 2 := by gcongr
      _ = 4 * D ^ 2 * (k * log (log H) ^ 3) / (log H) ^ 2 := by ring
      _ ≤ 4 * D ^ 2 * X / (log H) ^ 2 := by gcongr
  exact (add_le_add hfirst hpow).trans_eq (by ring)

theorem parameters (D : ℝ) (hD : 1 ≤ D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ c * log H / (log (log H)) ^ 4 →
      ∃ t : ℕ, 2 ≤ t ∧ t ≤ k ∧ (t : ℝ) ≤ log (log H) ∧
        err D H k t ≤ C / (log H * log (log H)) := by
  have hD₀ : 0 < D := lt_of_lt_of_le zero_lt_one hD
  refine ⟨exp (-4) / D, 68 * D ^ 2, by positivity, by positivity, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0,
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually_ge_atTop 2)] with H hL hℓ
  intro k hk hkw
  have hℓ₀ : 0 < log (log H) := lt_of_lt_of_le (by norm_num) hℓ
  have hwin := (le_div_iff₀ (pow_pos hℓ₀ 4)).mp hkw
  have hc : exp (-4) / D ≤ 1 := (div_le_one hD₀).mpr
    ((exp_le_one_iff.mpr (by norm_num)).trans hD)
  have hX : 1 ≤ log H / log (log H) := (one_le_div hℓ₀).mpr (log_le_self hL.le)
  have hkX : (k : ℝ) * log (log H) ^ 3 ≤ log H / log (log H) := by
    rw [le_div_iff₀ hℓ₀, mul_assoc, ← pow_succ]
    exact hwin.trans (mul_le_of_le_one_left hL.le hc)
  obtain ⟨t, ht, htk, htℓ, herr⟩ := err_bound hD hL hℓ hk hwin hX hkX
  exact ⟨t, ht, htk, htℓ, herr.trans_eq (by field_simp)⟩

private theorem log_pow_bound (n : ℕ) {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, log L ^ n ≤ c * L ^ a := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).def hc] with L hL h
  apply (le_abs_self _).trans
  simpa only [rpow_natCast, Real.norm_of_nonneg (rpow_nonneg hL a), Real.norm_eq_abs] using h

theorem parameters_eps (D : ℝ) (hD : 1 ≤ D) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ (log H) ^ (1 - ε) →
      ∃ t : ℕ, 2 ≤ t ∧ t ≤ k ∧ (t : ℝ) ≤ log (log H) ∧
        err D H k t ≤ C / (log H) ^ (1 + ε / 2) := by
  have hD₀ : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hc : 0 < exp (-4) / D := by positivity
  refine ⟨68 * D ^ 2, by positivity, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually_ge_atTop 2),
    tendsto_log_atTop.eventually (log_pow_bound 4 hc hε),
    tendsto_log_atTop.eventually (log_pow_bound 3 zero_lt_one (half_pos hε))] with H hL₁ hℓ h₄ h₃
  intro k hk hkw
  let L := log H
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL₁
  have hℓ₀ : 0 < log L := lt_of_lt_of_le (by norm_num) hℓ
  have hwin : (k : ℝ) * log L ^ 4 ≤ exp (-4) / D * L := by
    calc
      _ ≤ L ^ (1 - ε) * (exp (-4) / D * L ^ ε) := mul_le_mul hkw h₄ (by positivity) (by positivity)
      _ = exp (-4) / D * L := by
        rw [mul_left_comm, ← rpow_add hL, sub_add_cancel, rpow_one]
  have hX : 1 ≤ L ^ (1 - ε / 2) := one_le_rpow hL₁ (by linarith)
  have hkX : (k : ℝ) * log L ^ 3 ≤ L ^ (1 - ε / 2) := by
    rw [one_mul] at h₃
    calc
      _ ≤ L ^ (1 - ε) * L ^ (ε / 2) := mul_le_mul hkw h₃ (by positivity) (by positivity)
      _ = L ^ (1 - ε / 2) := by rw [← rpow_add hL, show 1 - ε + ε / 2 = 1 - ε / 2 by ring]
  obtain ⟨t, ht, htk, htℓ, herr⟩ := err_bound hD hL hℓ hk hwin hX hkX
  refine ⟨t, ht, htk, htℓ, herr.trans_eq ?_⟩
  change 68 * D ^ 2 * L ^ (1 - ε / 2) / L ^ 2 = 68 * D ^ 2 / L ^ (1 + ε / 2)
  rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc (68 * D ^ 2),
    ← rpow_add hL, show 1 - ε / 2 + (1 + ε / 2) = 2 by ring, rpow_two]

end Ostmann
