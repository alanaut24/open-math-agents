import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1

-- Credit: @alanaut24. Successive ordinary-prime and repeated-support constraints.
-- The finite classification remains in H4; no checking instructions are hypotheses.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1

/-- The repeated support excludes 7 and 13, while 13 is an ordinary prime factor. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    n.factorization 3 = 1 → ¬ 5 ∣ n → padicValNat 2 n % 2 = 1 →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 5 →
    7 ∉ S ∧ 13 ∉ S ∧ 13 ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S)

/-- The ordinary prime 43 and the repeated prime 11 are forced. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    n.factorization 3 = 1 → ¬ 5 ∣ n → padicValNat 2 n % 2 = 1 →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 5 →
    7 ∉ S → 13 ∉ S → 13 ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S) →
    43 ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S) ∧ 11 ∈ S

/-- The repeated support also contains 17 and 19. -/
def H3 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    n.factorization 3 = 1 → ¬ 5 ∣ n → padicValNat 2 n % 2 = 1 →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 5 →
    7 ∉ S → 13 ∉ S → 13 ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S) →
    43 ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S) → 11 ∈ S →
    17 ∈ S ∧ 19 ∈ S

/-- The two remaining repeated primes determine one of the two stated supports. -/
def H4 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    n.factorization 3 = 1 → ¬ 5 ∣ n → padicValNat 2 n % 2 = 1 →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 5 →
    (∀ p ∈ S, p < 1000000) →
    7 ∉ S → 13 ∉ S → 13 ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S) →
    43 ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S) → 11 ∈ S →
    17 ∈ S → 19 ∈ S →
    S = {11, 17, 19, 41, 79} ∨ S = {11, 17, 19, 53, 79}

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro first second third finish
  intro n S hn h3 hn5 haodd hS hcard hsmall
  obtain ⟨h7, h13, hord13⟩ := first n S hn h3 hn5 haodd hS hcard
  obtain ⟨hord43, h11⟩ := second n S hn h3 hn5 haodd hS hcard h7 h13 hord13
  obtain ⟨h17, h19⟩ := third n S hn h3 hn5 haodd hS hcard h7 h13 hord13 hord43 h11
  exact finish n S hn h3 hn5 haodd hS hcard hsmall h7 h13 hord13 hord43 h11 h17 h19

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1
