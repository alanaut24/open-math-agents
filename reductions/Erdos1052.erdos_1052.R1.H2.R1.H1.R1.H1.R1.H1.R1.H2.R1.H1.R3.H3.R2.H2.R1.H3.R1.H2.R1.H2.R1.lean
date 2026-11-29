import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1

-- Credit: @alanaut24. Actual residual-prime support and next-prime cases.
-- No assumption about the absence of charged seeds is used in this reduction.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1
open scoped BigOperators

def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 43 ({5,7,11,13,19,31,37} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 44 → p ∈ insert 43 ({5,7,11,13,19,31,37} : Finset ℕ)) →
    ∃ q ∈ ({47,61,73} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43} : Finset ℕ) ⊆ P ∧
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43} : Finset ℕ))

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 47 ({5,7,11,13,19,31,37,43} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 48 → p ∈ insert 47 ({5,7,11,13,19,31,37,43} : Finset ℕ)) → False

def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 61 ({5,7,11,13,19,31,37,43} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 62 → p ∈ insert 61 ({5,7,11,13,19,31,37,43} : Finset ℕ)) → False

def H4 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 73 ({5,7,11,13,19,31,37,43} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 74 → p ∈ insert 73 ({5,7,11,13,19,31,37,43} : Finset ℕ)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro hforce hc0 hc1 hc2 a P ha hbig hP E hfloor ha1 hinc hbelow
  obtain ⟨q, hq, hnext, hcomplete⟩ := hforce a P ha hbig hP E hfloor ha1 hinc hbelow
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact hc0 a P ha hbig hP E hfloor ha1 hnext hcomplete
  · exact hc1 a P ha hbig hP E hfloor ha1 hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 hnext hcomplete

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1
