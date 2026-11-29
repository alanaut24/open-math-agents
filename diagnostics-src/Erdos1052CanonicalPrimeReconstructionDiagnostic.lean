import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/- Generic reconstruction diagnostic. The four public hypothesis definitions below
are copied byte-for-byte from their frozen registered reductions, under the same
namespaces, to test the exact theorem signatures without building a newer import
chain. These are definitions, not added axioms. All exclusions stay explicit
theorem parameters. No arithmetic search certificate is included. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 2 = 1 → 2 ^ 80 < padicValNat 2 n →
    ∃ P : Finset ℕ, (padicValNat 2 n).Prime ∧
      (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) ∧
      ((2 ^ padicValNat 2 n + 1) * 256 * (∏ p ∈ P, (p + 1)) =
        2 ^ (padicValNat 2 n + 1) * 243 * (∏ p ∈ P, p)) ∧
      (∀ q ∈ P, q ∣ 2 ^ padicValNat 2 n + 1 → 2 ^ 81 ≤ q)

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 5 → False

def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 → False

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3


/-!
Reconstruct a unitary-perfect number from the normalized seventh-power balance.
The product identities used here are from @adammcarter's accepted common module.
The Fermat descent at the end is the accepted argument of @ryansolves, copied
into this separate namespace so the draft needs no newer high-even import.
This is an unchecked local draft; the normalized forest exclusions remain
explicit hypotheses. No finite certificate or public source is changed.
-/

namespace Erdos1052OddSevenBalanceReconstruction
open scoped BigOperators
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (sum_udiv_eq_prod sum_udiv_eq_sum_proper_add facts prime_dvd_prime_pow)

theorem factorization_prime_product {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ S, p ^ e p).factorization q = if q ∈ S then e q else 0 := by
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hS p hp).ne_zero),
    Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(hS p hp).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

/-- The full prime-power balance has a converse, with all exponents controlled. -/
theorem of_full_balance {M : ℕ} {R : Finset ℕ} (hM : 0 < M)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2 ^ M + 1) * (3 ^ 7 + 1) * (∏ p ∈ R, (p + 1)) =
      2 ^ (M + 1) * 3 ^ 7 * (∏ p ∈ R, p)) :
    ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
      n.factorization 3 = 7 ∧ padicValNat 2 n = M ∧
      n = 2 ^ M * 3 ^ 7 * (∏ p ∈ R, p) := by
  classical
  let S : Finset ℕ := insert 2 (insert 3 R)
  let e : ℕ → ℕ := fun p => if p = 2 then M else if p = 3 then 7 else 1
  let n : ℕ := ∏ p ∈ S, p ^ e p
  have h2R : 2 ∉ R := fun h => (hR 2 h).2.1 rfl
  have h3R : 3 ∉ R := fun h => (hR 3 h).2.2 rfl
  have h2S : 2 ∉ insert 3 R := by simp [h2R]
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact (hR p hp).1
  have hepos : ∀ p, 0 < e p := by
    intro p
    dsimp [e]
    split_ifs <;> omega
  have hn0 : n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hS p hp).ne_zero
  have hf (q : ℕ) : n.factorization q = if q ∈ S then e q else 0 :=
    factorization_prime_product hS e q
  have hpf : n.primeFactors = S := by
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hf]
    by_cases hq : q ∈ S
    · simp [hq, ne_of_gt (hepos q)]
    · simp [hq]
  have hf2 : n.factorization 2 = M := by simp [hf, S, e]
  have hf3 : n.factorization 3 = 7 := by simp [hf, S, e]
  have hfr (p : ℕ) (hp : p ∈ R) : n.factorization p = 1 := by
    have hpS : p ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
    simp [hf, hpS, e, (hR p hp).2.1, (hR p hp).2.2]
  have hnshape : n = 2 ^ M * 3 ^ 7 * (∏ p ∈ R, p) := by
    change (∏ p ∈ insert 2 (insert 3 R), p ^ e p) = _
    rw [Finset.prod_insert h2S, Finset.prod_insert h3R]
    have heR : (∏ p ∈ R, p ^ e p) = ∏ p ∈ R, p := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [e, (hR p hp).2.1, (hR p hp).2.2]
    rw [heR]
    simp [e, mul_assoc]
  have hprod : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n := by
    rw [hpf]
    change (∏ p ∈ insert 2 (insert 3 R), (1 + p ^ n.factorization p)) = _
    rw [Finset.prod_insert h2S, Finset.prod_insert h3R, hf2, hf3]
    have hsimple : (∏ p ∈ R, (1 + p ^ n.factorization p)) =
        ∏ p ∈ R, (p + 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hfr p hp, pow_one, Nat.add_comm]
    rw [hsimple, hnshape]
    calc
      (1 + 2 ^ M) * ((1 + 3 ^ 7) * (∏ p ∈ R, (p + 1))) =
          (2 ^ M + 1) * (3 ^ 7 + 1) * (∏ p ∈ R, (p + 1)) := by ring
      _ = 2 ^ (M + 1) * 3 ^ 7 * (∏ p ∈ R, p) := E
      _ = 2 * (2 ^ M * 3 ^ 7 * (∏ p ∈ R, p)) := by rw [pow_succ]; ring
  have hperfect : Erdos1052.IsUnitaryPerfect n := by
    have hs := sum_udiv_eq_prod hn0
    rw [sum_udiv_eq_sum_proper_add hn0, hprod] at hs
    exact ⟨by omega, Nat.pos_of_ne_zero hn0⟩
  have hsole : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 := by
    intro p
    constructor
    · rintro ⟨hp, hp2, hdiv⟩
      have hexp := (hp.pow_dvd_iff_le_factorization hn0).mp hdiv
      by_contra hp3
      rw [hf] at hexp
      split_ifs at hexp with hpS
      · simp [e, hp2, hp3] at hexp
      · omega
    · rintro rfl
      refine ⟨Nat.prime_three, by decide, ?_⟩
      apply (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mpr
      rw [hf3]
      omega
  have hval : padicValNat 2 n = M := by
    simpa only [Nat.factorization_def n Nat.prime_two] using hf2
  exact ⟨n, hperfect, hsole, hf3, hval, hnshape⟩

/-- Restore the three canceled simple primes in the normalized balance. -/
theorem of_normalized_balance {M : ℕ} {P : Finset ℕ} (hM : 0 < M)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (h23 : 23 ∉ P) (h137 : 137 ∉ P) (h547 : 547 ∉ P)
    (E : (2 ^ M + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (M + 1) * 243 * (∏ p ∈ P, p)) :
    ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
      n.factorization 3 = 7 ∧ padicValNat 2 n = M := by
  classical
  let R : Finset ℕ := insert 23 (insert 137 (insert 547 P))
  have hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    simp only [R, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hp
    · norm_num
    · norm_num
    · norm_num
    · exact hP p hp
  have hprod : (∏ p ∈ R, p) = 23 * (137 * (547 * (∏ p ∈ P, p))) := by
    simp [R, Finset.prod_insert, h23, h137, h547]
  have hsucc : (∏ p ∈ R, (p + 1)) = 24 * (138 * (548 * (∏ p ∈ P, (p + 1)))) := by
    simp [R, Finset.prod_insert, h23, h137, h547]
  have Efull : (2 ^ M + 1) * (3 ^ 7 + 1) * (∏ p ∈ R, (p + 1)) =
      2 ^ (M + 1) * 3 ^ 7 * (∏ p ∈ R, p) := by
    rw [hprod, hsucc]
    calc
      (2 ^ M + 1) * (3 ^ 7 + 1) * (24 * (138 * (548 * (∏ p ∈ P, (p + 1))))) =
          ((2 ^ M + 1) * 256 * (∏ p ∈ P, (p + 1))) * (9 * 23 * 137 * 547) := by
        norm_num <;> ring
      _ = (2 ^ (M + 1) * 243 * (∏ p ∈ P, p)) * (9 * 23 * 137 * 547) := by rw [E]
      _ = 2 ^ (M + 1) * 3 ^ 7 * (23 * (137 * (547 * (∏ p ∈ P, p)))) := by
        norm_num <;> ring
  obtain ⟨n, hn, hs, h7, hval, _⟩ := of_full_balance hM hR Efull
  exact ⟨n, hn, hs, h7, hval⟩

/-- The normalized reduction proves this stronger odd bound directly; no
small-divisor sieve or prime-factor-count premise is silently discarded. -/
theorem odd_bound_of_normalized
    (hnormalize : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H1)
    (hfive : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2)
    (hone : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H3)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (h7 : n.factorization 3 = 7) (ho : padicValNat 2 n % 2 = 1) :
    padicValNat 2 n ≤ 2 ^ 80 := by
  by_contra! hbig
  obtain ⟨P, hp, hP, E, hfloor⟩ := hnormalize n hn hs h7 ho hbig
  have hgt : 3 < padicValNat 2 n :=
    (by decide : 3 < (2 : ℕ) ^ 80).trans hbig
  have hn3 : padicValNat 2 n % 3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ padicValNat 2 n := Nat.dvd_of_mod_eq_zero hz
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  have hclass : padicValNat 2 n % 6 = 1 ∨ padicValNat 2 n % 6 = 5 := by omega
  rcases hclass with hmod | hmod
  · exact hone _ P hp hbig hP E hfloor hmod
  · exact hfive _ P hp hbig hP E hfloor hmod

/-- An arbitrary unconditional odd-seven bound transfers to normalized balances. -/
theorem normalized_bound {A M : ℕ} {P : Finset ℕ}
    (hbound : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
      n.factorization 3 = 7 → padicValNat 2 n % 2 = 1 → padicValNat 2 n ≤ A)
    (hM : 0 < M) (ho : M % 2 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (h23 : 23 ∉ P) (h137 : 137 ∉ P) (h547 : 547 ∉ P)
    (E : (2 ^ M + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (M + 1) * 243 * (∏ p ∈ P, p)) : M ≤ A := by
  obtain ⟨n, hn, hs, h7, hval⟩ := of_normalized_balance hM hP h23 h137 h547 E
  have hodd : padicValNat 2 n % 2 = 1 := by rwa [hval]
  simpa only [hval] using hbound n hn hs h7 hodd

/-- This interface also applies directly to the already-descended balance in
the registered high-even prime-Fermat subcase; it needs no original support Q. -/
theorem mersenne_level_le_eighty
    (hnormalize : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H1)
    (hfive : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2)
    (hone : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H3)
    {t : ℕ} {P : Finset ℕ} (ht : 1 ≤ t)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (h23 : 23 ∉ P) (h137 : 137 ∉ P) (h547 : 547 ∉ P)
    (E : (2 ^ (2 ^ t - 1) + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (2 ^ t - 1 + 1) * 243 * (∏ p ∈ P, p)) : t ≤ 80 := by
  have hpow : 2 ≤ 2 ^ t := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have heven : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
  have ho : (2 ^ t - 1) % 2 = 1 := by omega
  have hb : 2 ^ t - 1 ≤ 2 ^ 80 := normalized_bound
    (fun n hn hs h7 ho => odd_bound_of_normalized hnormalize hfive hone hn hs h7 ho)
    (by omega) ho hP h23 h137 h547 E
  by_contra! hlarge
  have hl : (2 : ℕ) ^ 81 ≤ 2 ^ t :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 81 ≤ t)
  have hgap : (2 : ℕ) ^ 80 + 1 < 2 ^ 81 := by decide
  omega

/- This descent proof is copied from the accepted SevenFermatStrip.descend
argument of @ryansolves (reference-high-seven-55352.lean). -/
theorem fermat_descend {t : ℕ} {Q : Finset ℕ} (ht : 1 ≤ t)
    (qp : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2 ^ (2 ^ t) + 1) * 256 * (∏ p ∈ Q, (p + 1)) =
      2 ^ (2 ^ t + 1) * 243 * (∏ p ∈ Q, p))
    (fp : (2 ^ (2 ^ t) + 1).Prime) :
    let F := 2 ^ (2 ^ t) + 1
    let M := 2 ^ t - 1
    F ∈ Q ∧ Odd M ∧
      (2 ^ M + 1) * 256 * (∏ p ∈ Q.erase F, (p + 1)) =
        2 ^ (M + 1) * 243 * (∏ p ∈ Q.erase F, p) := by
  intro F M
  have a : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have ae : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
  have mo : Odd M := Nat.odd_iff.mpr (by dsimp [M]; omega)
  have fm : F ∈ Q := by
    have x : 2 ≤ 2 ^ t := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have y := Nat.pow_le_pow_right (by decide : 0 < 2) x
    have l : 3 < F := by dsimp [F]; omega
    obtain ⟨_, seed, _⟩ := facts (fun p h => ⟨(qp p h).1, (qp p h).2.1⟩)
      (prime_dvd_prime_pow (e := 5) Nat.prime_three) E
    exact seed F fp (by omega) (by simp; omega) (dvd_refl _)
  refine ⟨fm, mo, ?_⟩
  have shift := Finset.mul_prod_erase Q (fun q : ℕ => q + 1) fm
  have prod := Finset.mul_prod_erase Q (fun q : ℕ => q) fm
  change F * 256 * (∏ p ∈ Q, (p + 1)) = 2 ^ (2 ^ t + 1) * 243 * (∏ p ∈ Q, p) at E
  rw [← shift, ← prod] at E
  have cancel : 256 * ((F + 1) * (∏ p ∈ Q.erase F, (p + 1))) =
      2 ^ (2 ^ t + 1) * 243 * (∏ p ∈ Q.erase F, p) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < F from fp.pos)
    convert E using 1 <;> ac_rfl
  have M1 : M + 1 = 2 ^ t := by dsimp [M]; omega
  have fs : F + 1 = (2 ^ M + 1) * 2 := by
    dsimp [F]
    rw [← M1, pow_succ]
    ring
  rw [fs, pow_succ] at cancel
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [M1]
  convert cancel using 1 <;> ac_rfl

/-- Prime Fermat descent produces an actual unitary-perfect number, rather than
merely a formal prime graph, with odd binary exponent exactly 2^t-1. -/
theorem prime_fermat_reconstruction {t : ℕ} {Q : Finset ℕ} (ht : 1 ≤ t)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (h23 : 23 ∉ Q) (h137 : 137 ∉ Q) (h547 : 547 ∉ Q)
    (E : (2 ^ (2 ^ t) + 1) * 256 * (∏ p ∈ Q, (p + 1)) =
      2 ^ (2 ^ t + 1) * 243 * (∏ p ∈ Q, p))
    (fp : (2 ^ (2 ^ t) + 1).Prime) :
    ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
      n.factorization 3 = 7 ∧ padicValNat 2 n = 2 ^ t - 1 ∧
      padicValNat 2 n % 2 = 1 := by
  obtain ⟨_, ho, Ed⟩ := fermat_descend ht hQ E fp
  have hpow : 2 ≤ 2 ^ t := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have sub : Q.erase (2 ^ (2 ^ t) + 1) ⊆ Q := Finset.erase_subset _ _
  obtain ⟨n, hn, hs, h7, hval⟩ := of_normalized_balance (by omega : 0 < 2 ^ t - 1)
    (fun p hp => hQ p (sub hp)) (fun hp => h23 (sub hp))
    (fun hp => h137 (sub hp)) (fun hp => h547 (sub hp)) Ed
  refine ⟨n, hn, hs, h7, hval, ?_⟩
  rw [hval]
  exact Nat.odd_iff.mp ho

/-- Once the normalized odd-seven cases close, a prime Fermat seed has level at
most 80. In particular it cannot occur in the registered level-at-least-512 case. -/
theorem prime_fermat_level_le_eighty
    (hnormalize : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H1)
    (hfive : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2)
    (hone : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H3)
    {t : ℕ} {Q : Finset ℕ} (ht : 1 ≤ t)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (h23 : 23 ∉ Q) (h137 : 137 ∉ Q) (h547 : 547 ∉ Q)
    (E : (2 ^ (2 ^ t) + 1) * 256 * (∏ p ∈ Q, (p + 1)) =
      2 ^ (2 ^ t + 1) * 243 * (∏ p ∈ Q, p))
    (fp : (2 ^ (2 ^ t) + 1).Prime) : t ≤ 80 := by
  obtain ⟨n, hn, hs, h7, hval, ho⟩ := prime_fermat_reconstruction ht hQ h23 h137 h547 E fp
  have hb := odd_bound_of_normalized hnormalize hfive hone hn hs h7 ho
  rw [hval] at hb
  by_contra! hlarge
  have hl : (2 : ℕ) ^ 81 ≤ 2 ^ t :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 81 ≤ t)
  have hgap : (2 : ℕ) ^ 80 + 1 < 2 ^ 81 := by decide
  omega

end Erdos1052OddSevenBalanceReconstruction

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
open scoped BigOperators

def H2 : Prop :=
  ∃B : ℕ, ∀t : ℕ, ∀P : Finset ℕ, 512≤t →
    (∀q∈P,q.Prime ∧ q≠2 ∧ q≠3) → 23∉P → 137∉P → 547∉P →
    (2^(2^t)+1).Prime → 2^(2^t)+1∉P →
    ¬((4∣t ∧ 13∈P) ∨ 6∣t ∨ 9∣t ∨ 14∣t ∨ 22∣t ∨ 5∣t ∨ (58∣t ∧ 13∈P) ∨ 69∣t) →
    let M:=2^t-1
    (2^M+1)*256*(∏q∈P,(q+1))=2^(M+1)*243*(∏q∈P,q) → t≤B

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1


/- Append after OddSevenBalanceReconstructionUnchecked.lean.
This conditional bridge targets the exact registered prime-Fermat branch.
The three normalized odd-seven hypotheses remain explicit; this is not yet
a closed proof of that branch. No sieve or cardinality assumption is dropped. -/
namespace Erdos1052HighSevenPrimeFermatFromOdd

theorem excluded_prime_branch
    (hnormalize : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H1)
    (hfive : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2)
    (hone : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H3) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  refine ⟨80, ?_⟩
  intro t P ht hP h23 h137 h547 _hprime _hoff _hclasses
  dsimp only
  intro E
  exact Erdos1052OddSevenBalanceReconstruction.mersenne_level_le_eighty
    hnormalize hfive hone (by omega) hP h23 h137 h547 E

end Erdos1052HighSevenPrimeFermatFromOdd

#print axioms Erdos1052OddSevenBalanceReconstruction.factorization_prime_product
#print axioms Erdos1052OddSevenBalanceReconstruction.of_full_balance
#print axioms Erdos1052OddSevenBalanceReconstruction.of_normalized_balance
#print axioms Erdos1052OddSevenBalanceReconstruction.odd_bound_of_normalized
#print axioms Erdos1052OddSevenBalanceReconstruction.normalized_bound
#print axioms Erdos1052OddSevenBalanceReconstruction.mersenne_level_le_eighty
#print axioms Erdos1052OddSevenBalanceReconstruction.fermat_descend
#print axioms Erdos1052OddSevenBalanceReconstruction.prime_fermat_reconstruction
#print axioms Erdos1052OddSevenBalanceReconstruction.prime_fermat_level_le_eighty
#print axioms Erdos1052HighSevenPrimeFermatFromOdd.excluded_prime_branch

/- Exact canonical HIGH.R3.H1 signature overlay. This diagnostic retains
the three normalized odd-seven callbacks as assumptions; it does not
assert their closure or a solution of the high-even branch. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3

def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, 33 ≤ t →
    (2^(2^t)+1).Prime →
    (∀ k ∈ ([73,106,166,194,226,236,239,283,298,303,333,377,428,431,556,719,911,1121,1486] : List ℕ), ¬ k ∣ t) →
    let e := 2^t-1
    let seed := 2^e+1
    let supportStep := fun S : Finset ℕ => S ∪ S.biUnion (fun a =>
      (a+1).primeFactors.filter (fun b => 3 < b ∧ b < a))
    let C := supportStep^[e] (seed.primeFactors.filter (fun p => 3 < p))
    23 ∉ C → 137 ∉ C → 547 ∉ C →
    seed*256*(∏ q ∈ C, (q+1)) = 2^(e+1)*243*(∏ q ∈ C, q) → t ≤ T

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3


/- Append after the kernel-checked OddSevenBalanceReconstruction source.
This is the canonical-support prime branch of the accepted reduction #72168,
distinct from the arbitrary-support prime branch handled by
HighSevenPrimeFermatFromOddUnchecked.lean. The support induction is copied
from the staged high-interval normalization reduction. The three normalized
odd-seven hypotheses remain explicit until their child proofs are accepted.
The Fermat descent/reconstruction argument credits @ryansolves (#55352).
-/
namespace Erdos1052HighSevenCanonicalPrimeFromOdd

theorem ordinary_support (F n : ℕ) :
    let step := fun S : Finset ℕ => S ∪ S.biUnion (fun a =>
      (a + 1).primeFactors.filter (fun b => 3 < b ∧ b < a))
    ∀ p ∈ step^[n] (F.primeFactors.filter (fun p => 3 < p)), p.Prime ∧ 3 < p := by
  intro step
  induction n with
  | zero =>
    intro p hp
    obtain ⟨hf, hgt⟩ := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hf).1, hgt⟩
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ_apply'] at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact ih p hp
    · obtain ⟨a, _, hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hf, hgt, _⟩ := Finset.mem_filter.mp hp
      exact ⟨(Nat.mem_primeFactors.mp hf).1, hgt⟩

theorem excluded_canonical_prime_branch
    (hnormalize : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H1)
    (hfive : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2)
    (hone : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H3) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3.H1 := by
  refine ⟨80, ?_⟩
  intro t ht _hprime _hlevels e seed step C h23 h137 h547 E
  have hC : ∀ p ∈ C, p.Prime ∧ 3 < p := ordinary_support seed e
  have hP : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    exact ⟨(hC p hp).1, by have := (hC p hp).2; omega,
      by have := (hC p hp).2; omega⟩
  exact Erdos1052OddSevenBalanceReconstruction.mersenne_level_le_eighty
    hnormalize hfive hone (by omega) hP h23 h137 h547 E

end Erdos1052HighSevenCanonicalPrimeFromOdd

#print axioms Erdos1052HighSevenCanonicalPrimeFromOdd.ordinary_support
#print axioms Erdos1052HighSevenCanonicalPrimeFromOdd.excluded_canonical_prime_branch
