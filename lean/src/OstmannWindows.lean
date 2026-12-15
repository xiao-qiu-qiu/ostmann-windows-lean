import OWTuples
import OWParams

/-! Finite-window discrepancy for sumsets near the positive primes. -/

namespace Ostmann
open Filter Real
open scoped Pointwise symmDiff

private theorem parameter_bound :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ H : ℝ in atTop, ∀ (x : ℝ) (A B : Set ℤ), A.Finite →
      ∀ t : ℕ, 2 ≤ t → t ≤ A.ncard → (t : ℝ) ≤ log (log H) →
      let M : ℝ := ((sSup A - sInf A : ℤ) : ℝ)
      M ≤ H / 2 →
      (({n : ℤ | n.toNat.Prime} ∩
        {n : ℤ | (n : ℝ) ∈ Set.Ioc (x + M) (x + H - M)}).ncard : ℝ) ≤
      ((((A + B) ∆ {n : ℤ | n.toNat.Prime}) ∩
        {n : ℤ | (n : ℝ) ∈ Set.Ioc x (x + H)}).ncard : ℝ) + H * err D H A.ncard t := by
  obtain ⟨D, hD, ev⟩ := tuple_bound
  refine ⟨D, hD, ?_⟩
  filter_upwards [ev, large_window] with H hT h
  intro x A B hA t ht htA htℓ M hM
  obtain ⟨hH, hL, hℓ, _⟩ := h
  let K (s : ℕ) := H * (D * s * log (log H) / log H)^s
  have pos (s : ℕ) (_ : 2 ≤ s) (_ : s ≤ t) : 0 ≤ K s := by
    have hp : 0 < H := by linarith
    have hd := zero_lt_one.trans_le hD
    have hl := zero_lt_one.trans_le hL
    have he : 0 < log (log H) := by linarith
    unfold K
    positivity
  have bound (s : ℕ) (hs : 2 ≤ s) (hst : s ≤ t) (T : Finset ℤ) (hc : T.card = s)
      (hb : ∀ h ∈ T, |(h : ℝ)| ≤ H) :
      ((tuples (window x (x + H)) T).card : ℝ) ≤ K s := by
    subst s
    exact hT x T hs ((Nat.cast_le.mpr hst).trans htℓ) hb
  refine (window_comparison x H A B hA hM t ht htA K pos bound).trans_eq ?_
  congr 1
  unfold K err
  push_cast
  rw [mul_pow ((A.ncard : ℝ) * (t : ℝ)^2)]
  ring

/-- In every sufficiently long real window the discrepancy is at least the
actual inner prime count less `C H / (log H log log H)`. -/
theorem finite_window :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ H : ℝ in atTop,
      ∀ (x : ℝ) (A B : Set ℤ), A.Finite → 2 ≤ A.ncard →
      (A.ncard : ℝ) ≤ c * log H / (log (log H))^4 →
      let M : ℝ := ((sSup A - sInf A : ℤ) : ℝ)
      M ≤ H / 2 →
      (({n : ℤ | n.toNat.Prime} ∩
        {n : ℤ | (n : ℝ) ∈ Set.Ioc (x + M) (x + H - M)}).ncard : ℝ)
        - C * H / (log H * log (log H)) ≤
      ((((A + B) ∆ {n : ℤ | n.toNat.Prime}) ∩
        {n : ℤ | (n : ℝ) ∈ Set.Ioc x (x + H)}).ncard : ℝ) := by
  obtain ⟨D, hD, hw⟩ := parameter_bound
  obtain ⟨c, C, hc, hC, hp⟩ := parameters D hD
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [hw, hp, eventually_ge_atTop 0] with H h hpar hH
  intro x A B hA hk hsize M hM
  obtain ⟨t, ht, htk, htℓ, herr⟩ := hpar A.ncard hk hsize
  rw [sub_le_iff_le_add]
  exact (h x A B hA t ht htk htℓ hM).trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left herr hH).trans_eq (by ring)))

/-- The power-saving version for every fixed `0 < ε < 1`. -/
theorem finite_window_eps (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop,
      ∀ (x : ℝ) (A B : Set ℤ), A.Finite → 2 ≤ A.ncard →
      (A.ncard : ℝ) ≤ (log H)^(1 - ε) →
      let M : ℝ := ((sSup A - sInf A : ℤ) : ℝ)
      M ≤ H / 2 →
      (({n : ℤ | n.toNat.Prime} ∩
        {n : ℤ | (n : ℝ) ∈ Set.Ioc (x + M) (x + H - M)}).ncard : ℝ)
        - C * H / (log H)^(1 + ε / 2) ≤
      ((((A + B) ∆ {n : ℤ | n.toNat.Prime}) ∩
        {n : ℤ | (n : ℝ) ∈ Set.Ioc x (x + H)}).ncard : ℝ) := by
  obtain ⟨D, hD, hw⟩ := parameter_bound
  obtain ⟨C, hC, hp⟩ := parameters_eps D hD ε hε hε'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hw, hp, eventually_ge_atTop 0] with H h hpar hH
  intro x A B hA hk hsize M hM
  obtain ⟨t, ht, htk, htℓ, herr⟩ := hpar A.ncard hk hsize
  rw [sub_le_iff_le_add]
  exact (h x A B hA t ht htk htℓ hM).trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left herr hH).trans_eq (by ring)))

end Ostmann
