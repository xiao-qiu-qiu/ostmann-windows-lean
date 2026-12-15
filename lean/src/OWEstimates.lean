import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform estimates for the prime factors of differences and the sieve error. -/
namespace Ostmann
open Finset Real Filter

theorem large_window :
    ∀ᶠ H : ℝ in atTop, 2 ≤ H ∧ 1 ≤ log H ∧ 2 ≤ log (log H) ∧
      2 ≤ log H * log 2 ∧ 4 * (log (log H))^2 ≤ log H := by
  have hl := log_pos (show (1 : ℝ) < 2 by norm_num)
  have small : ∀ᶠ L : ℝ in atTop, 4 * (log L)^2 ≤ L := by
    filter_upwards [eventually_ge_atTop 0,
      (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).bound
        (show (0 : ℝ) < 1 / 4 by norm_num)] with L hL h
    simp only [rpow_two, rpow_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log L)),
      abs_of_nonneg hL] at h
    linarith
  filter_upwards [eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually_ge_atTop 2),
    tendsto_log_atTop.eventually_ge_atTop (2 / log 2),
    tendsto_log_atTop.eventually small] with H hH hL hl' h2 hsq
  exact ⟨hH, hL, hl', (div_le_iff₀ hl).mp h2, hsq⟩

private theorem factors_le (H : ℝ) (hH : 2 ≤ H) (h2 : 2 ≤ log H * log 2)
    (n : ℕ) (hn : (n : ℝ) ≤ 2 * H) :
    (n.primeFactors.card : ℝ) ≤ (log H)^2 := by
  by_cases hn0 : n = 0
  · simp [hn0, sq_nonneg]
  have bound : 2 ^ n.primeFactors.card ≤ n :=
    (pow_card_le_prod n.primeFactors id 2
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.prod_primeFactors_dvd n))
  have lhs : (2 : ℝ) ^ n.primeFactors.card ≤ 2 * H :=
    (show (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) by exact_mod_cast bound).trans hn
  have hpos : 0 < H := by linarith
  have hlog := log_le_log (by positivity) lhs
  rw [log_pow, log_mul (by norm_num) hpos.ne'] at hlog
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1 : ℝ) < 2))
  calc
    _ ≤ 2 * log H := by linarith [log_le_log (by norm_num) hH]
    _ ≤ (log H * log 2) * log H :=
      mul_le_mul_of_nonneg_right h2 (log_nonneg (by linarith))
    _ = _ := by ring

theorem exceptional_primes_le (T : Finset ℤ) (H : ℝ) (hH : 2 ≤ H)
    (h2 : 2 ≤ log H * log 2) (hs : (T.card : ℝ) ≤ log (log H))
    (hb : ∀ h ∈ T, |(h : ℝ)| ≤ H) :
    (((T ×ˢ T).biUnion fun uv => (uv.1 - uv.2).natAbs.primeFactors).card : ℝ) ≤ (log H)^4 := by
  have hL : 0 ≤ log H := log_nonneg (by linarith)
  have hc := hs.trans (log_le_self hL)
  calc
    _ ≤ ((∑ uv ∈ T ×ˢ T, (uv.1 - uv.2).natAbs.primeFactors.card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _uv ∈ T ×ˢ T, (log H)^2 := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun uv huv => factors_le H hH h2 _ ?_
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      exact (abs_sub _ _).trans ((add_le_add (hb _ hu) (hb _ hv)).trans_eq (two_mul H).symm)
    _ = (T.card : ℝ) * T.card * (log H)^2 := by
      rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
    _ ≤ log H * log H * (log H)^2 := by gcongr
    _ = _ := by ring

private theorem exponential_room {H : ℝ} (hH : 0 < H) (hL : 1 ≤ log H)
    (hℓ : 2 ≤ log (log H)) (hsq : 4 * (log (log H))^2 ≤ log H)
    {s : ℕ} (hs : 2 ≤ s) (hs' : (s : ℝ) ≤ log (log H)) {D : ℝ} (hD : 1 ≤ D) :
    exp (log H / 2) ≤ H * (D * s * log (log H) / log H)^s := by
  have hL0 : 0 < log H := zero_lt_one.trans_le hL
  have hℓ0 : 0 ≤ log (log H) := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have num : 1 ≤ D * s * log (log H) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD hs1) (by linarith)
  calc
    _ ≤ H * (1 / log H)^s := by
      rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos hL0 _),
        ← exp_log (pow_pos hL0 s), log_pow, ← exp_add]
      apply le_trans _ (exp_log hH).le
      apply exp_le_exp.mpr
      nlinarith only [hsq, mul_le_mul_of_nonneg_right hs' hℓ0]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right num hL0.le) _) hH.le

/-- Both floor loss and the two remainders are absorbed before summing records. -/
theorem absorb_error {H D : ℝ} (hH : 0 < H) (hL : 1 ≤ log H) (hℓ : 2 ≤ log (log H))
    (hsq : 4 * (log (log H))^2 ≤ log H) (hD : 1 ≤ D)
    {s : ℕ} (hs : 2 ≤ s) (hs' : (s : ℝ) ≤ log (log H))
    (m : ℕ) (hm : (m : ℝ) ≤ 2 * H) :
    2 * m * (D * s * log (log H) / log H)^s +
      10 * exp (log H / 50)^10 + (s : ℝ) * exp (log H / 100) ≤
      H * (15 * D * s * log (log H) / log H)^s := by
  let b := D * s * log (log H) / log H
  have hL0 := zero_lt_one.trans_le hL
  have hd := zero_lt_one.trans_le hD
  have he : 0 < log (log H) := by linarith
  have hb : 0 ≤ b := by unfold b; positivity
  have room : exp (log H / 2) ≤ H * b^s := exponential_room hH hL hℓ hsq hs hs' hD
  have hR : exp (log H / 50)^10 ≤ H * b^s := by
    rw [← exp_nat_mul]
    apply le_trans _ room
    rw [exp_le_exp]
    push_cast
    linarith
  have hz : (s : ℝ) * exp (log H / 100) ≤ H * b^s := by
    have hsl := hs'.trans (log_le_self hL0.le)
    calc
      _ ≤ exp (log (log H)) * exp (log H / 100) :=
        mul_le_mul_of_nonneg_right (hsl.trans_eq (exp_log hL0).symm) (exp_pos _).le
      _ ≤ exp (log H / 2) := by rw [← exp_add, exp_le_exp]; nlinarith only [hsq, hℓ]
      _ ≤ _ := room
  have hpow : (15 : ℝ) ≤ 15^s := le_self_pow₀ (by norm_num) (by omega)
  calc
    _ ≤ 15 * (H * b^s) := by
      change 2 * m * b^s + _ + _ ≤ _
      linarith only [hR, hz, mul_le_mul_of_nonneg_right hm (pow_nonneg hb s)]
    _ ≤ (15 : ℝ)^s * (H * b^s) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by
      rw [show 15 * D * s * log (log H) / log H = 15 * b by unfold b; ring, mul_pow]
      ring

end Ostmann
