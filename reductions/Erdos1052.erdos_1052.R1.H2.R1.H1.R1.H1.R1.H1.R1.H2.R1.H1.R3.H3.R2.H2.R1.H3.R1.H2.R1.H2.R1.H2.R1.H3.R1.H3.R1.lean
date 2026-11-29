import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Credit: @alanaut24. Actual residual-prime support and next-prime cases.
-- No assumption about the absence of charged seeds is used in this reduction.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
open scoped BigOperators

def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 751 ({5,7,11,13,19,31,37,43,47,127} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 752 → p ∈ insert 751 ({5,7,11,13,19,31,37,43,47,127} : Finset ℕ)) →
    ∃ q ∈ ({887,991,1031,1117,1487,1523,1663,2063,2293,3181,3301,3847,3967} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43,47,127,751} : Finset ℕ) ⊆ P ∧
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43,47,127,751} : Finset ℕ))

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    ∀ q ∈ ({887,991,1031,1117,1487,1523} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43,47,127,751} : Finset ℕ) ⊆ P →
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43,47,127,751} : Finset ℕ)) → False

def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 1663 ({5,7,11,13,19,31,37,43,47,127,751} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 1664 → p ∈ insert 1663 ({5,7,11,13,19,31,37,43,47,127,751} : Finset ℕ)) → False

def H4 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    ∀ q ∈ ({2063,2293,3181,3301,3847,3967} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43,47,127,751} : Finset ℕ) ⊆ P →
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43,47,127,751} : Finset ℕ)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro hforce hc0 hc1 hc2 a P ha hbig hP E hfloor ha1 hinc hbelow
  obtain ⟨q, hq, hnext, hcomplete⟩ := hforce a P ha hbig hP E hfloor ha1 hinc hbelow
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc0 a P ha hbig hP E hfloor ha1 887 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 991 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 1031 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 1117 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 1487 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 1523 (by decide) hnext hcomplete
  · exact hc1 a P ha hbig hP E hfloor ha1 hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 2063 (by decide) hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 2293 (by decide) hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 3181 (by decide) hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 3301 (by decide) hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 3847 (by decide) hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 3967 (by decide) hnext hcomplete

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
