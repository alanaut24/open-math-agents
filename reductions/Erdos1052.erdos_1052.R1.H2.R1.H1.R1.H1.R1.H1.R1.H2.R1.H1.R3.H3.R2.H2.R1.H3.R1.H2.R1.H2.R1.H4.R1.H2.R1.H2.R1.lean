import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1

-- Credit: @alanaut24. Actual residual-prime support and next-prime cases.
-- No assumption about the absence of charged seeds is used in this reduction.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
open scoped BigOperators

def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 127 ({5,7,11,13,19,31,37,43,73,103} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 128 → p ∈ insert 127 ({5,7,11,13,19,31,37,43,73,103} : Finset ℕ)) →
    ∃ q ∈ ({4127,4943,5503,6143,6277,7873,8191,9343,10663} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43,73,103,127} : Finset ℕ) ⊆ P ∧
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43,73,103,127} : Finset ℕ))

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    ∀ q ∈ ({4127,4943,5503,6143,6277,7873} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43,73,103,127} : Finset ℕ) ⊆ P →
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43,73,103,127} : Finset ℕ)) → False

def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 8191 ({5,7,11,13,19,31,37,43,73,103,127} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 8192 → p ∈ insert 8191 ({5,7,11,13,19,31,37,43,73,103,127} : Finset ℕ)) → False

def H4 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    ∀ q ∈ ({9343,10663} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43,73,103,127} : Finset ℕ) ⊆ P →
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43,73,103,127} : Finset ℕ)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro hforce hc0 hc1 hc2 a P ha hbig hP E hfloor ha1 hinc hbelow
  obtain ⟨q, hq, hnext, hcomplete⟩ := hforce a P ha hbig hP E hfloor ha1 hinc hbelow
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc0 a P ha hbig hP E hfloor ha1 4127 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 4943 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 5503 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 6143 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 6277 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 7873 (by decide) hnext hcomplete
  · exact hc1 a P ha hbig hP E hfloor ha1 hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 9343 (by decide) hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 10663 (by decide) hnext hcomplete

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
