import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3_H2_R1
import Mathlib


/- A pure high binary exponent has a large charged seed. Erasing that single
globally blocked prime leaves the unconditional budget-four forest problem,
with the same strict abundance interval as the old 811729-state baseline.
This is a structural bridge only; no finite forest certificate is asserted.
The source/uniqueness facts are credited to the accepted common reduction;
the Fermat normalization follows @ryansolves' reductions #49055/#55352. -/
namespace Erdos1052HighSevenSeedErasure
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow exists_prime_mod3)

theorem balance_q {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q)) :
    (1 + 1 / (2 : ℚ) ^ a) * (∏ q ∈ Q, (1 + 1 / (q : ℚ))) = 243 / 128 := by
  have hpos : ∀ q ∈ Q, 0 < q := fun q hq => (hQ q hq).1.pos
  have hY : (0 : ℚ) < ∏ q ∈ Q, (q : ℚ) :=
    Finset.prod_pos fun q hq => by exact_mod_cast hpos q hq
  have hcast : ((2 : ℚ) ^ a + 1) * 256 * (∏ q ∈ Q, ((q : ℚ) + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, (q : ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : (∏ q ∈ Q, (1 + 1 / (q : ℚ))) =
      (∏ q ∈ Q, ((q : ℚ) + 1)) / (∏ q ∈ Q, (q : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have : (0 : ℚ) < q := by exact_mod_cast hpos q hq
    field_simp [ne_of_gt this]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [e]
  field_simp [h2.ne', hY.ne']
  rw [pow_succ] at hcast
  linarith

set_option maxHeartbeats 2000000 in
theorem large_seed_interval {a r : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (hr : r ∈ Q)
    (ha : 130 ≤ a) (hrlarge : 2 ^ 130 ≤ r)
    (E : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q)) :
    (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) <
        ∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ)) ∧
      (∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ))) < 243 / 128 := by
  have h2 : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hrpos : (0 : ℚ) < r := by exact_mod_cast (hQ r hr).1.pos
  have hprod : (0 : ℚ) < ∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ)) := by
    apply Finset.prod_pos
    intro q hq
    have hqpos : (0 : ℚ) < q := by
      exact_mod_cast (hQ q (Finset.mem_of_mem_erase hq)).1.pos
    positivity
  have heq := balance_q hQ E
  rw [← Finset.mul_prod_erase Q (fun q : ℕ => (1 : ℚ) + 1 / (q : ℚ)) hr] at heq
  rw [← mul_assoc] at heq
  have hpowa : (2 : ℚ) ^ 130 ≤ 2 ^ a :=
    pow_le_pow_right₀ (by norm_num) ha
  have hrq : (2 : ℚ) ^ 130 ≤ r := by exact_mod_cast hrlarge
  have ha_inv : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 130 :=
    one_div_le_one_div_of_le (by positivity) hpowa
  have hr_inv : 1 / (r : ℚ) ≤ 1 / (2 : ℚ) ^ 130 :=
    one_div_le_one_div_of_le (by positivity) hrq
  have ha_one : (1 : ℚ) + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 130 := by
    simpa only [add_comm] using (add_le_add_left ha_inv (1 : ℚ))
  have hr_one : (1 : ℚ) + 1 / (r : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ 130 := by
    simpa only [add_comm] using (add_le_add_left hr_inv (1 : ℚ))
  have hfactor : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (r : ℚ)) <
      1 + 1 / (2 : ℚ) ^ 128 := by
    calc
      _ ≤ (1 + 1 / (2 : ℚ) ^ 130) * (1 + 1 / (2 : ℚ) ^ 130) :=
        mul_le_mul ha_one hr_one
          (by positivity) (by positivity)
      _ < _ := by norm_num
  have hone : (1 : ℚ) < (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (r : ℚ)) := by
    have hia : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    have hir : (0 : ℚ) < 1 / (r : ℚ) := by positivity
    nlinarith
  constructor
  · apply (div_lt_iff₀ (by positivity : (0 : ℚ) < 1 + 1 / (2 : ℚ) ^ 128)).mpr
    calc
      (243 / 128 : ℚ) =
          ((1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (r : ℚ))) *
            (∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ))) := heq.symm
      _ < (1 + 1 / (2 : ℚ) ^ 128) *
            (∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ))) :=
        mul_lt_mul_of_pos_right hfactor hprod
      _ = _ := mul_comm _ _
  · calc
      (∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ))) =
          1 * (∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ))) := (one_mul _).symm
      _ < ((1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (r : ℚ))) *
            (∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ))) :=
        mul_lt_mul_of_pos_right hone hprod
      _ = _ := heq

theorem erased_graph {a r : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    (hr : r ∈ Q) (hseed : r ∣ 2 ^ a + 1) (hcharged : r % 3 = 2) :
    (∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q.erase r,
      c ∣ p + 1 → c ∈ Q.erase r) ∧
    (∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q.erase r, ∀ p' ∈ Q.erase r,
      c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q.erase r, ¬ c * c ∣ p + 1) ∧
    ¬ 3 ^ 5 ∣ ∏ p ∈ Q.erase r, (p + 1) := by
  have hQ2 : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩
  have hK : ∀ c, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    simpa using prime_dvd_prime_pow (z := 3) (e := 5) Nat.prime_three
  obtain ⟨closed, _, unique, blocked, _, square, _, _⟩ := facts hQ2 hK E
  have hrblock : ∀ p ∈ Q, ¬ r ∣ p + 1 :=
    blocked r (hQ r hr).1 (hQ r hr).2.1 (by simpa using (hQ r hr).2.2) hseed
  have h6 : ¬ 3 ^ 6 ∣ ∏ p ∈ Q, (p + 1) := by
    intro hd
    have hd' : 3 ^ 6 ∣ 2 ^ (a + 1) * 3 ^ 5 * ∏ p ∈ Q, p := by
      have hh := dvd_mul_of_dvd_right hd ((2 ^ a + 1) * 256)
      rw [E] at hh
      simpa only [show (243 : ℕ) = 3 ^ 5 by norm_num] using hh
    have hd'' : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (a + 1) * ∏ p ∈ Q, p) := by
      simpa only [show (3 : ℕ) ^ 6 = 3 ^ 5 * 3 by norm_num,
        mul_assoc, mul_comm, mul_left_comm] using hd'
    have ht := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < (3 : ℕ) ^ 5) hd''
    rcases Nat.prime_three.dvd_mul.mp ht with ht | ht
    · have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow ht)
      norm_num at hh
    · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp ht
      have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ p hp).1).mp hd
      exact (hQ p hp).2.2 hh.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc3 p hp hd
    have hpQ := Finset.mem_of_mem_erase hp
    refine Finset.mem_erase.mpr ⟨?_, closed c hc hc2 (by simpa using hc3) p hpQ hd⟩
    intro he
    subst c
    exact hrblock p hpQ hd
  · intro c hc hc2 hc3 p hp p' hp' hd hd'
    exact unique c hc hc2 (by simpa using hc3) p (Finset.mem_of_mem_erase hp)
      p' (Finset.mem_of_mem_erase hp') hd hd'
  · intro c hc hc2 hc3 p hp
    exact square c hc hc2 (by simpa using hc3) p (Finset.mem_of_mem_erase hp)
  · intro hd
    have h3 : 3 ∣ r + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hh := mul_dvd_mul h3 hd
    rw [Finset.mul_prod_erase Q (fun p : ℕ => p + 1) hr] at hh
    exact h6 (by simpa only [show (3 : ℕ) * 3 ^ 5 = 3 ^ 6 by norm_num] using hh)

theorem high_fermat_seed {t : ℕ} {Q : Finset ℕ} (ht : 128 ≤ t)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q)) :
    ∃ r ∈ Q, r % 3 = 2 ∧ r ∣ 2 ^ (2 ^ t) + 1 ∧ 2 ^ 130 ≤ r := by
  have ev : Even (2 ^ t) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hm : (2 ^ (2 ^ t) + 1) % 3 = 2 := by
    obtain ⟨k, hk⟩ := ev
    rw [hk, ← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨r, hprime, hd, hc⟩ := exists_prime_mod3 _ hm
  have h2 : r ≠ 2 := by
    intro he
    subst r
    have hh : 2 ∣ 2 ^ (2 ^ t) := dvd_pow_self 2 (by positivity)
    omega
  have h3 : r ≠ 3 := by omega
  have hK : ∀ c, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    simpa using prime_dvd_prime_pow (z := 3) (e := 5) Nat.prime_three
  obtain ⟨_, seed, _⟩ := facts (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩) hK E
  have hrQ := seed r hprime h2 (by simpa using h3) hd
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t r (by omega) hprime hd
  have hdiv : 2 ^ (t + 2) ∣ r - 1 := ⟨k, by rw [hk, Nat.add_sub_cancel, Nat.mul_comm]⟩
  have hr1 : 0 < r - 1 := by have := hprime.two_le; omega
  have hpow : (2 : ℕ) ^ 130 ≤ 2 ^ (t + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hh := hpow.trans (Nat.le_of_dvd hr1 hdiv)
  exact ⟨r, hrQ, hc, hd, by omega⟩

theorem bound_of_forest_exclusion
    (forest_exclusion : ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      23 ∉ P → 137 ∉ P → 547 ∉ P →
      (∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) →
      (∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P,
        c ∣ p + 1 → c ∣ p' + 1 → p = p') →
      (∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1) →
      (¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)) →
      (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) <
        (∏ p ∈ P, (1 + 1 / (p : ℚ))) →
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 243 / 128 → False) :
    ∃ T : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 33 ≤ t →
      (∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      23 ∉ Q → 137 ∉ Q → 547 ∉ Q →
      (2 ^ (2 ^ t) + 1) * 256 * (∏ p ∈ Q, (p + 1)) =
        2 ^ (2 ^ t + 1) * 243 * (∏ p ∈ Q, p) → t ≤ T := by
  refine ⟨127, ?_⟩
  intro t Q ht hQ h23 h137 h547 E
  by_contra! hlarge
  have ht128 : 128 ≤ t := by omega
  obtain ⟨r, hr, hc, hseed, hrlarge⟩ := high_fermat_seed ht128 hQ E
  obtain ⟨closed, unique, square, ledger⟩ := erased_graph hQ E hr hseed hc
  have ha130 : 130 ≤ 2 ^ t := calc
    130 ≤ (2 : ℕ) ^ 8 := by decide
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨lower, upper⟩ := large_seed_interval
    (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩) hr ha130 hrlarge E
  exact forest_exclusion (Q.erase r)
    (fun p hp => hQ p (Finset.mem_of_mem_erase hp))
    (fun hp => h23 (Finset.mem_of_mem_erase hp))
    (fun hp => h137 (Finset.mem_of_mem_erase hp))
    (fun hp => h547 (Finset.mem_of_mem_erase hp))
    closed unique square ledger lower upper

end Erdos1052HighSevenSeedErasure

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3_H2_R1.H1 := by
  intro t Q ht hQ h23 h137 h547 E
  obtain ⟨r, hr, hc, hseed, hrlarge⟩ :=
    Erdos1052HighSevenSeedErasure.high_fermat_seed ht hQ E
  obtain ⟨s1, s3, s6, led⟩ :=
    Erdos1052HighSevenSeedErasure.erased_graph hQ E hr hseed hc
  have ha130 : 130 ≤ 2 ^ t := calc
    130 ≤ (2 : ℕ) ^ 8 := by decide
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨lower, upper⟩ := Erdos1052HighSevenSeedErasure.large_seed_interval
    (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩) hr ha130 hrlarge E
  refine ⟨Q.erase r, ?_, s1, s3, s6, led, lower.le, upper⟩
  intro p hp
  have hpQ := Finset.mem_of_mem_erase hp
  have hpr := hQ p hpQ
  refine ⟨hpr.1, ?_, ?_⟩
  · have := hpr.1.two_le
    omega
  · intro hbad
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbad
    rcases hbad with rfl | rfl | rfl
    · exact h23 hpQ
    · exact h137 hpQ
    · exact h547 hpQ
