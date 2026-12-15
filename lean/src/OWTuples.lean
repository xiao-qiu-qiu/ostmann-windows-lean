import OWWindow
import OWEstimates
import OWResidues
import OWEuler

/-! Sieve each real window by translating the integer interval, uniformly
in its location, the shifts and the growing number of shifts. -/

namespace Ostmann
open Finset Real Filter

private theorem integer_window (x H : ℝ) (hH : 2 ≤ H) :
    ∃ (a : ℤ) (m : ℕ), window x (x + H) = Ico a (a + (m : ℤ)) ∧ (m : ℝ) ≤ 2 * H := by
  have h : ⌊x⌋ ≤ ⌊x + H⌋ := Int.floor_mono (by linarith)
  let m := (⌊x + H⌋ - ⌊x⌋).toNat
  have he : (m : ℤ) = ⌊x + H⌋ - ⌊x⌋ := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  refine ⟨⌊x⌋ + 1, m, ?_, ?_⟩
  · ext n
    rw [window, mem_Ioc, mem_Ico, he]
    omega
  · have hcast := congrArg (fun z : ℤ => (z : ℝ)) he
    push_cast at hcast
    linarith [Int.lt_floor_add_one x, Int.floor_le (x + H)]

theorem tuple_bound :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ H : ℝ in atTop, ∀ (x : ℝ) (T : Finset ℤ),
      2 ≤ T.card → (T.card : ℝ) ≤ log (log H) → (∀ h ∈ T, |(h : ℝ)| ≤ H) →
      ((tuples (window x (x + H)) T).card : ℝ) ≤
        H * (D * T.card * log (log H) / log H)^T.card := by
  obtain ⟨D, hD, ev⟩ := euler_bound
  refine ⟨15 * D, by linarith, ?_⟩
  filter_upwards [ev, large_window] with H hEuler h
  obtain ⟨hH, hL, hℓ, h2, hsq⟩ := h
  intro x T hs hs' hb
  have he : ((badPrimes T).card : ℝ) ≤ (log H)^4 :=
    exceptional_primes_le T H hH h2 hs' hb
  obtain ⟨P, hp, hmoment, hprod⟩ := hEuler T.card hs hs' _ he
  obtain ⟨a, m, hw, hm⟩ := integer_window x H hH
  have hr : 1 < exp (log H / 50) := one_lt_exp_iff.mpr (by linarith)
  have moment : (∑ p ∈ P, ((T.card : ℝ) / p) * log p) ≤ log (exp (log H / 50)) / 2 := by
    rw [log_exp]
    linarith
  rw [hw]
  refine (raw_tuples a m T P _ _ hr (exp_pos _).le hp moment).trans ?_
  refine le_trans ?_ (absorb_error (by linarith : 0 < H) hL hℓ hsq hD hs hs' m hm)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hprod (by positivity)) le_rfl) le_rfl

end Ostmann
