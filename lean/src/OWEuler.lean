import Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic.Mertens

namespace Ostmann

open Real Finset Filter

private noncomputable def primeWindow (w z : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊

private lemma window_mem {w z : ℝ} {p : ℕ} (hp : p ∈ primeWindow w z) :
    p.Prime ∧ w < (p : ℝ) := by
  obtain ⟨hz, hw⟩ := mem_sdiff.mp hp
  have hprime := (Nat.mem_primesLE.mp hz).2
  exact ⟨hprime, lt_of_not_ge fun h => hw (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hprime⟩)⟩

-- On (w,z] at most w deleted indices cost at most one unit of reciprocal mass.
private lemma window_reciprocal {w z B : ℝ} (hw : 3 ≤ w) (hwz : w ≤ z)
    (hB : ∀ x : ℝ, 3 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - log (log x)| ≤ B)
    {bad : Finset ℕ} (hbad : (bad.card : ℝ) ≤ w) :
    log (log z) - log (log w) - (2 * B + 1) ≤
      ∑ p ∈ primeWindow w z \ bad, (p : ℝ)⁻¹ := by
  have hw₀ : 0 < w := by linarith
  have hsub : Nat.primesLE ⌊w⌋₊ ⊆ Nat.primesLE ⌊z⌋₊ := by
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono hwz), hprime⟩
  have hsum := sum_sdiff (f := fun p : ℕ => (p : ℝ)⁻¹) hsub
  have hcost : (∑ p ∈ primeWindow w z ∩ bad, (p : ℝ)⁻¹) ≤ 1 := by
    calc
      _ ≤ ∑ _p ∈ primeWindow w z ∩ bad, w⁻¹ := by
        refine sum_le_sum fun p hp => ?_
        exact inv_anti₀ hw₀ (window_mem (mem_inter.mp hp).1).2.le
      _ = ((primeWindow w z ∩ bad).card : ℝ) / w := by
        rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ 1 := by
        apply (div_le_one hw₀).mpr
        exact le_trans (Nat.cast_le.mpr (card_le_card inter_subset_right)) hbad
  have hsplit := sum_inter_add_sum_sdiff (primeWindow w z) bad (fun p => (p : ℝ)⁻¹)
  unfold primeWindow at hsplit hcost ⊢
  linarith only [hsplit, hsum, hcost, (abs_le.mp (hB w hw)).2,
    (abs_le.mp (hB z (hw.trans hwz))).1]

private lemma product_le_exp_reciprocal (s : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, s < p) :
    (∏ p ∈ P, (1 - (s : ℝ) / p)) ≤ exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) ^ s := by
  rw [← exp_nat_mul, ← sum_neg_distrib, mul_sum, exp_sum]
  refine prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
  · have hsp : (s : ℝ) < p := by exact_mod_cast hP p hp
    exact sub_nonneg.mpr ((div_le_one (lt_of_le_of_lt (Nat.cast_nonneg _) hsp)).mpr hsp.le)
  · simpa only [div_eq_mul_inv, mul_neg, sub_eq_add_neg, add_comm] using
      add_one_le_exp ((s : ℝ) * -(p : ℝ)⁻¹)

private lemma window_log_moment {L z : ℝ} {s : ℕ} (hs : 0 < (s : ℝ)) (hL : 0 ≤ L)
    (hz : log z = L / (1000 * s))
    (hlog : (∑ p ∈ Nat.primesLE ⌊z⌋₊, log p / p) ≤ 2 * log z)
    {P : Finset ℕ} (hP : P ⊆ Nat.primesLE ⌊z⌋₊) :
    (∑ p ∈ P, (s : ℝ) / p * log p) ≤ L / 100 := by
  calc
    _ = (s : ℝ) * ∑ p ∈ P, log p / p := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ => by ring
    _ ≤ (s : ℝ) * (2 * log z) := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      refine le_trans (sum_le_sum_of_subset_of_nonneg hP ?_) hlog
      intro p hp _
      have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact div_nonneg (log_nonneg hp₁) (Nat.cast_nonneg _)
    _ = L / 500 := by rw [hz]; field_simp; ring
    _ ≤ L / 100 := by linarith

private lemma eventually_log_square :
    ∀ᶠ L : ℝ in atTop, 6000 * (log L) ^ 2 ≤ L := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 / 6000 by norm_num)
  filter_upwards [h, eventually_ge_atTop 0] with L hL hL₀
  simp only [rpow_two, rpow_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log L)),
    abs_of_nonneg hL₀] at hL
  linarith

/-- A single prime window gives both the log moment and the Euler product estimate,
uniformly over all exceptional sets of cardinality at most `(log H) ^ 4`. -/
theorem euler_bound :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ H : ℝ in atTop, ∀ s : ℕ, 2 ≤ s → (s : ℝ) ≤ log (log H) →
      ∀ bad : Finset ℕ, (bad.card : ℝ) ≤ (log H)^4 → ∃ P : Finset ℕ,
        (∀ p ∈ P, Nat.Prime p ∧ s < p ∧ p ∉ bad ∧ (p : ℝ) ≤ exp (log H / 100)) ∧
        (∑ p ∈ P, ((s : ℝ) / p) * log p) ≤ log H / 100 ∧
        (∏ p ∈ P, (1 - (s : ℝ) / p)) ≤ (D * s * log (log H) / log H)^s := by
  obtain ⟨B, hB₀, hB⟩ := ArithmeticFunction.exists_abs_sum_primesLE_inv_sub_log_log_le
  obtain ⟨C, hC₀, hC⟩ := WeightedTorusJets.Mertens.prime_log_div_bounded_error
  refine ⟨6000 * exp (2 * B + 1), ?_, ?_⟩
  · have : 1 ≤ exp (2 * B + 1) := one_le_exp_iff.mpr (by positivity)
    linarith
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 3,
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually_ge_atTop C),
    tendsto_log_atTop.eventually eventually_log_square] with H hL hCL hsq
  generalize log H = L at hL hCL hsq ⊢
  intro s hs hsL bad hbad
  let w := L ^ 6
  let z := exp (L / (1000 * s))
  let P := primeWindow w z \ bad
  have hL₀ : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hs₂ : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : 0 < (s : ℝ) := by linarith
  have hLw : L ≤ w := le_self_pow₀ hL₁ (by decide : 6 ≠ 0)
  have hw := hL.trans hLw
  have hwlog : log w = 6 * log L := by simp [w, log_pow]
  have hzlog : log z = L / (1000 * s) := log_exp _
  have hwz : w ≤ z := by
    apply (log_le_log_iff (by linarith : 0 < w) (exp_pos _)).mp
    rw [hwlog, hzlog, le_div_iff₀ (by positivity)]
    nlinarith only [hsq, mul_le_mul_of_nonneg_right hsL (hC₀.le.trans hCL)]
  have hP : P ⊆ Nat.primesLE ⌊z⌋₊ :=
    fun _ hp => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hsp : ∀ p ∈ P, s < p := by
    intro p hp
    have hpw := (window_mem (mem_sdiff.mp hp).1).2
    have h : (s : ℝ) < p := by linarith [log_le_sub_one_of_pos hL₀]
    exact_mod_cast h
  refine ⟨P, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp (hP hp)
    refine ⟨hprime, hsp p hp, (mem_sdiff.mp hp).2, ?_⟩
    calc
      (p : ℝ) ≤ z := (Nat.cast_le.mpr hle).trans (Nat.floor_le (exp_pos _).le)
      _ ≤ exp (L / 100) := exp_le_exp.mpr
        (div_le_div_of_nonneg_left hL₀.le (by norm_num) (by linarith))
  · apply window_log_moment hs₀ hL₀.le hzlog _ hP
    have hCz : C ≤ log z := hCL.trans (log_le_log hL₀ (hLw.trans hwz))
    linarith only [hCz, (abs_le.mp (hC z (hL₁.trans (hLw.trans hwz)))).2]
  · have hbadw : (bad.card : ℝ) ≤ w :=
      hbad.trans (pow_le_pow_right₀ hL₁ (by decide : 4 ≤ 6))
    have hmass := window_reciprocal hw hwz hB hbadw
    have hlw := log_pos (by linarith : 1 < w)
    have hlz := log_pos (by linarith : 1 < z)
    refine (product_le_exp_reciprocal s P hsp).trans (pow_le_pow_left₀ (exp_pos _).le ?_ s)
    calc
      exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) ≤ exp (2 * B + 1 + log (log w) - log (log z)) := by
        apply exp_le_exp.mpr
        dsimp only [P]
        linarith only [hmass]
      _ = exp (2 * B + 1) * log w / log z := by
        rw [exp_sub, exp_add, exp_log hlw, exp_log hlz]
      _ = 6000 * exp (2 * B + 1) * s * log L / L := by
        rw [hwlog, hzlog]
        field_simp
        ring

end Ostmann
