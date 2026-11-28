import Mathlib

namespace OMA.S_oeis_a224002

/-- Rows and diagonals are nondecreasing: for neighbouring columns `j`, `j' = j + 1`, every entry
of column `j` is at most the entry to its right and at most the entry below that one. -/
def RowsDiagsNondecreasing {n : ℕ} (x : Fin n → Fin 4 → Fin 3) : Prop :=
  ∀ j j' : Fin n, (j' : ℕ) = j + 1 →
    (∀ i : Fin 4, x j i ≤ x j' i) ∧ (∀ i i' : Fin 4, (i' : ℕ) = i + 1 → x j i ≤ x j' i')

/-- Every antidiagonal is unimodal: on the antidiagonal `d` (the cells with row + column = `d`),
read from left to right, the entries are nondecreasing up to some column `m` and nonincreasing
from column `m` on. -/
def AntidiagonalsUnimodal {n : ℕ} (x : Fin n → Fin 4 → Fin 3) : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, ∀ (j j' : Fin n) (i i' : Fin 4),
    (i : ℕ) + j = d → (i' : ℕ) + j' = d → (j : ℕ) ≤ j' →
      ((j' : ℕ) ≤ m → x j i ≤ x j' i') ∧ (m ≤ (j : ℕ) → x j' i' ≤ x j i)

/-- a(n): the number of 4 X n arrays with entries in 0..2 whose antidiagonals are unimodal and
whose rows and diagonals are nondecreasing. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : Fin n → Fin 4 → Fin 3 // RowsDiagsNondecreasing x ∧ AntidiagonalsUnimodal x}

end OMA.S_oeis_a224002

/-! The four-row ternary array count. The UG generic automaton and certificate lemmas
are reused from this project's five-row proof (PR 37309). The generic monotonicity predicate also checks adjacent down-right cells. The four-row equivalence,
transition certificate, starting values and power-series argument are
specialized here to the original A223953 statement. -/

namespace UG

open Finset

/-- Cells (i1, j1) and (i2, j2) (row, column) lie on a common line of type t:
0 a row, 1 a diagonal (i - j constant), 2 an antidiagonal (i + j constant). -/
def al (t i1 j1 i2 j2 : ℕ) : Prop :=
  (t = 0 ∧ i1 = i2) ∨ (t = 1 ∧ i1 + j2 = i2 + j1) ∨ (t = 2 ∧ i1 + j1 = i2 + j2)

instance (t i1 j1 i2 j2 : ℕ) : Decidable (al t i1 j1 i2 j2) := by unfold al; infer_instance

/-- The cell (i, j + 1) continues the line of type t through (p, j). -/
def PR (t i p : ℕ) : Prop := (t = 0 ∧ p = i) ∨ (t = 1 ∧ p + 1 = i) ∨ (t = 2 ∧ p = i + 1)

section Sem

variable {R m : ℕ}

/-- No valley along the lines of type t (arrays given by their columns). -/
def UC (t : ℕ) {N : ℕ} (y : Fin N → Fin R → Fin m) : Prop :=
  ∀ j1 j2 j3 : Fin N, ∀ i1 i2 i3 : Fin R, j1 < j2 → j2 < j3 →
    al t i1 j1 i3 j3 → al t i2 j2 i3 j3 → ¬ (y j2 i2 < y j1 i1 ∧ y j2 i2 < y j3 i3)

def PairOK (u v : Fin R → Fin m) : Prop :=
  ∀ i j : Fin R, (i.val = j.val ∨ i.val + 1 = j.val) → u i ≤ v j

def RN {N : ℕ} (y : Fin N → Fin R → Fin m) : Prop :=
  ∀ a b : Fin N, b.val = a.val + 1 → PairOK (y a) (y b)

instance instDecRN {N : ℕ} (y : Fin N → Fin R → Fin m) : Decidable (RN y) := by
  unfold RN PairOK
  infer_instance

/-- The line of type t through the cell (p, N) of the last column has a strict descent. -/
def DS (t : ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (p : ℕ) : Prop :=
  ∃ j1 j2 : Fin (N + 1), ∃ i1 i2 : Fin R, j1 < j2 ∧ al t i1 j1 p N ∧ al t i2 j2 p N ∧
    y j2 i2 < y j1 i1

instance (t : ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (p : ℕ) : Decidable (DS t y p) := by
  unfold DS; infer_instance

lemma al_last {t p N : ℕ} {i2 : ℕ} (ht : t < 3) (h : al t i2 N p N) : i2 = p := by
  unfold al at h; omega

lemma al_pred {t i1 j1 i N : ℕ} (ht : t < 3) (hj : j1 ≤ N) (h : al t i1 j1 i (N + 1)) :
    ∃ p, PR t i p ∧ al t i1 j1 p N := by
  unfold al at h; unfold PR al
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨i, by omega, by omega⟩
  · exact ⟨i - 1, by omega, by omega⟩
  · exact ⟨i + 1, by omega, by omega⟩

lemma al_pred_bound {t i1 j1 i N p R : ℕ} (hi1 : i1 < R) (hi : i < R) (hj : j1 ≤ N)
    (hp : PR t i p) (h : al t i1 j1 p N) : p < R := by
  unfold PR at hp; unfold al at h; omega

lemma al_succ {t i1 j1 i N p : ℕ} (hp : PR t i p) (h : al t i1 j1 p N) : al t i1 j1 i (N + 1) := by
  unfold PR at hp; unfold al at h ⊢; omega

lemma al_self_succ {t i N p : ℕ} (hp : PR t i p) : al t p N i (N + 1) := by
  unfold PR at hp; unfold al; omega

lemma al_refl (t i N : ℕ) (ht : t < 3) : al t i N i N := by unfold al; omega

theorem UC_snoc (t : ℕ) (ht : t < 3) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) :
    UC t (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) ↔
      UC t y ∧ ∀ i p : Fin R, PR t i p → ¬ (DS t y p ∧ y (Fin.last N) p < c i) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j1 j2 j3 i1 i2 i3 h12 h23 a1 a2
      have := h j1.castSucc j2.castSucc j3.castSucc i1 i2 i3 (by simpa using h12)
        (by simpa using h23) (by simpa using a1) (by simpa using a2)
      simpa using this
    · rintro i p hp ⟨⟨j1, j2, i1, i2, h12, a1, a2, hv⟩, hc⟩
      by_cases hj2 : (j2 : ℕ) = N
      · have hi2 : (i2 : ℕ) = p := al_last ht (hj2 ▸ a2)
        have e2 : j2 = Fin.last N := Fin.ext hj2
        have e3 : i2 = p := Fin.ext hi2
        subst e2 e3
        apply h j1.castSucc (Fin.last N).castSucc (Fin.last (N + 1)) i1 i2 i
          (Fin.castSucc_lt_castSucc_iff.2 h12) (Fin.castSucc_lt_last _) (by simpa using al_succ hp a1)
          (by simpa using al_self_succ (N := N) hp)
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact ⟨hv, hc⟩
      · have hj2' : (j2 : ℕ) < N := by have := j2.isLt; omega
        by_cases hlt : y (Fin.last N) p < y j2 i2
        · apply h j2.castSucc (Fin.last N).castSucc (Fin.last (N + 1)) i2 p i
            (by rw [Fin.lt_iff_val_lt_val]; simp only [Fin.coe_castSucc, Fin.val_last]; omega) (Fin.castSucc_lt_last _) (by simpa using al_succ hp a2)
            (by simpa using al_self_succ (N := N) hp)
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact ⟨hlt, hc⟩
        · push_neg at hlt
          apply h j1.castSucc j2.castSucc (Fin.last (N + 1)) i1 i2 i
            (Fin.castSucc_lt_castSucc_iff.2 h12) (Fin.castSucc_lt_last _) (by simpa using al_succ hp a1)
            (by simpa using al_succ hp a2)
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact ⟨hv, lt_of_le_of_lt hlt hc⟩
  · rintro ⟨h, hn⟩ j1 j2 j3 i1 i2 i3 h12 h23 a1 a2
    by_cases hj3 : (j3 : ℕ) = N + 1
    · have e3 : j3 = Fin.last (N + 1) := Fin.ext hj3
      subst e3
      have k12 : (j1 : ℕ) < j2 := h12
      have k23 : (j2 : ℕ) < N + 1 := h23
      have hj1 : (j1 : ℕ) ≤ N := by omega
      have hj2 : (j2 : ℕ) ≤ N := by omega
      obtain ⟨p, hp, ap1⟩ := al_pred ht hj1 (by simpa using a1)
      obtain ⟨p', hp', ap2⟩ := al_pred ht hj2 (by simpa using a2)
      have hpp : p' = p := by unfold PR at hp hp'; omega
      subst hpp
      have hpR : p' < R := al_pred_bound i1.isLt i3.isLt hj1 hp ap1
      let j1' : Fin (N + 1) := ⟨j1, by omega⟩
      let j2' : Fin (N + 1) := ⟨j2, by omega⟩
      have ej1 : j1 = j1'.castSucc := Fin.ext rfl
      have ej2 : j2 = j2'.castSucc := Fin.ext rfl
      rw [ej1, ej2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rintro ⟨v1, v2⟩
      have hds : DS t y p' := ⟨j1', j2', i1, i2, show (j1 : ℕ) < j2 from k12,
        ap1, ap2, v1⟩
      have hnot := hn i3 ⟨p', hpR⟩ hp
      have hle : c i3 ≤ y (Fin.last N) ⟨p', hpR⟩ := by
        by_contra hh; push_neg at hh; exact hnot ⟨hds, hh⟩
      by_cases hj2N : (j2 : ℕ) = N
      · have : j2' = Fin.last N := Fin.ext hj2N
        have hi2 : (i2 : ℕ) = p' := al_last ht (by simpa [j2', hj2N] using ap2)
        have : i2 = ⟨p', hpR⟩ := Fin.ext hi2
        subst this
        rw [show j2' = Fin.last N from Fin.ext hj2N] at v2
        exact absurd (lt_of_lt_of_le v2 hle) (lt_irrefl _)
      · apply h j1' j2' (Fin.last N) i1 i2 ⟨p', hpR⟩ (show (j1 : ℕ) < j2 from k12)
          (show (j2 : ℕ) < N by omega) ap1 ap2
        exact ⟨v1, lt_of_lt_of_le v2 hle⟩
    · have hj3' : (j3 : ℕ) < N + 1 := by have := j3.isLt; omega
      have k12 : (j1 : ℕ) < j2 := h12
      have k23 : (j2 : ℕ) < j3 := h23
      let j1' : Fin (N + 1) := ⟨j1, by omega⟩
      let j2' : Fin (N + 1) := ⟨j2, by omega⟩
      let j3' : Fin (N + 1) := ⟨j3, hj3'⟩
      have ej1 : j1 = j1'.castSucc := Fin.ext rfl
      have ej2 : j2 = j2'.castSucc := Fin.ext rfl
      have ej3 : j3 = j3'.castSucc := Fin.ext rfl
      rw [ej1, ej2, ej3]
      simp only [Fin.snoc_castSucc]
      exact h j1' j2' j3' i1 i2 i3 h12 h23 a1 a2

theorem DS_snoc (t : ℕ) (ht : t < 3) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m)
    (i : Fin R) :
    DS t (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) i ↔
      ∃ p : Fin R, PR t i p ∧ (DS t y p ∨ c i < y (Fin.last N) p) := by
  constructor
  · rintro ⟨j1, j2, i1, i2, h12, a1, a2, hv⟩
    have k12 : (j1 : ℕ) < j2 := h12
    have hj1 : (j1 : ℕ) ≤ N := by have := j2.isLt; omega
    obtain ⟨p, hp, ap1⟩ := al_pred ht hj1 a1
    have hpR : p < R := al_pred_bound i1.isLt i.isLt hj1 hp ap1
    refine ⟨⟨p, hpR⟩, hp, ?_⟩
    let j1' : Fin (N + 1) := ⟨j1, by omega⟩
    have ej1 : j1 = j1'.castSucc := Fin.ext rfl
    by_cases hj2 : (j2 : ℕ) = N + 1
    · have e2 : j2 = Fin.last (N + 1) := Fin.ext hj2
      have hi2 : (i2 : ℕ) = i := al_last ht (by simpa [hj2] using a2)
      have e2' : i2 = i := Fin.ext hi2
      subst e2 e2'
      rw [ej1] at hv
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hv
      by_cases hj1N : (j1 : ℕ) = N
      · right
        have hi1 : (i1 : ℕ) = p := al_last ht (by simpa [hj1N] using ap1)
        have : i1 = ⟨p, hpR⟩ := Fin.ext hi1
        subst this
        rwa [show j1' = Fin.last N from Fin.ext hj1N] at hv
      · by_cases hlt : c i2 < y (Fin.last N) ⟨p, hpR⟩
        · exact Or.inr hlt
        · left
          push_neg at hlt
          exact ⟨j1', Fin.last N, i1, ⟨p, hpR⟩, show (j1 : ℕ) < N by omega, ap1,
            al_refl t p N ht, lt_of_le_of_lt hlt hv⟩
    · left
      have hj2' : (j2 : ℕ) < N + 1 := by have := j2.isLt; omega
      let j2' : Fin (N + 1) := ⟨j2, hj2'⟩
      have ej2 : j2 = j2'.castSucc := Fin.ext rfl
      rw [ej1, ej2] at hv
      simp only [Fin.snoc_castSucc] at hv
      obtain ⟨p', hp', ap2⟩ := al_pred ht (by omega : (j2 : ℕ) ≤ N) a2
      have hpp : p' = p := by unfold PR at hp hp'; omega
      subst hpp
      exact ⟨j1', j2', i1, i2, h12, ap1, ap2, hv⟩
  · rintro ⟨p, hp, hd | hc⟩
    · obtain ⟨j1, j2, i1, i2, h12, a1, a2, hv⟩ := hd
      refine ⟨j1.castSucc, j2.castSucc, i1, i2, by simpa using h12, by simpa using al_succ hp a1,
        by simpa using al_succ hp a2, ?_⟩
      simpa using hv
    · refine ⟨(Fin.last N).castSucc, Fin.last (N + 1), p, i, Fin.castSucc_lt_last _,
        by simpa using al_self_succ (N := N) hp, by simpa using al_refl t i (N + 1) ht, ?_⟩
      simpa using hc

theorem RN_snoc {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) :
    RN (Fin.snoc y c : Fin (N+2) → Fin R → Fin m) ↔ RN y ∧ PairOK (y (Fin.last N)) c := by
  constructor
  · intro h
    refine ⟨fun a b hnext => ?_, ?_⟩
    · simpa only [Fin.snoc_castSucc] using h a.castSucc b.castSucc hnext
    · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
        h (Fin.last N).castSucc (Fin.last (N+1)) rfl
  · rintro ⟨h, last⟩ a b hab
    by_cases hb : b.val = N+1
    · have eb : b = Fin.last (N+1) := Fin.ext hb
      have ea : a = (Fin.last N).castSucc := Fin.ext (by change a.val = N; omega)
      simpa only [ea, eb, Fin.snoc_castSucc, Fin.snoc_last] using last
    · let a' : Fin (N+1) := ⟨a.val, by have := b.isLt; omega⟩
      let b' : Fin (N+1) := ⟨b.val, by have := b.isLt; omega⟩
      have ea : a = a'.castSucc := Fin.ext rfl
      have eb : b = b'.castSucc := Fin.ext rfl
      simpa only [ea, eb, Fin.snoc_castSucc] using h a' b' hab

end Sem

end UG

namespace UG

open Finset

section Gen

variable {R m : ℕ}

/-- The generic array condition: every column satisfies CO, rows are nondecreasing when rn,
and no line of a type in U has a valley. -/
def P (CO : (Fin R → Fin m) → Prop) (rn : Bool) (U : List ℕ) {N : ℕ}
    (y : Fin N → Fin R → Fin m) : Prop :=
  (∀ j, CO (y j)) ∧ (rn = true → RN y) ∧ ∀ t ∈ U, UC t y

/-- The condition on a new last column c. -/
def OK (CO : (Fin R → Fin m) → Prop) (rn : Bool) (U : List ℕ) {N : ℕ}
    (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) : Prop :=
  CO c ∧ (rn = true → PairOK (y (Fin.last N)) c) ∧
    ∀ t ∈ U, ∀ i p : Fin R, PR t i p → ¬ (DS t y p ∧ y (Fin.last N) p < c i)

theorem P_snoc (CO : (Fin R → Fin m) → Prop) (rn : Bool) (U : List ℕ) (hU : ∀ t ∈ U, t < 3)
    {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) :
    P CO rn U (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) ↔ P CO rn U y ∧ OK CO rn U y c := by
  unfold P OK
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hr : (rn = true → RN (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m)) ↔
      (rn = true → RN y) ∧ (rn = true → PairOK (y (Fin.last N)) c) := by
    rw [RN_snoc]
    constructor
    · intro h; exact ⟨fun h1 => (h h1).1, fun h1 => (h h1).2⟩
    · intro h h1; exact ⟨h.1 h1, h.2 h1⟩
  have hu : (∀ t ∈ U, UC t (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m)) ↔
      (∀ t ∈ U, UC t y) ∧
        ∀ t ∈ U, ∀ i p : Fin R, PR t i p → ¬ (DS t y p ∧ y (Fin.last N) p < c i) := by
    constructor
    · intro h
      exact ⟨fun t ht => ((UC_snoc t (hU t ht) y c).1 (h t ht)).1,
        fun t ht => ((UC_snoc t (hU t ht) y c).1 (h t ht)).2⟩
    · intro h t ht
      exact (UC_snoc t (hU t ht) y c).2 ⟨h.1 t ht, h.2 t ht⟩
  rw [hr, hu]
  tauto

theorem P_one (CO : (Fin R → Fin m) → Prop) (rn : Bool) (U : List ℕ)
    (y : Fin 1 → Fin R → Fin m) : P CO rn U y ↔ CO (y 0) := by
  unfold P
  constructor
  · rintro ⟨h, -, -⟩; exact h 0
  · intro h
    refine ⟨fun j => by rw [Fin.fin_one_eq_zero j]; exact h, fun _ => ?_, fun t _ => ?_⟩
    · intro j1 j2 hnext
      have := j1.isLt
      have := j2.isLt
      omega
    · intro j1 j2 _ _ _ _ h12
      rw [Fin.fin_one_eq_zero j1, Fin.fin_one_eq_zero j2] at h12
      exact absurd h12 (lt_irrefl _)

lemma DS_one (t : ℕ) (y : Fin 1 → Fin R → Fin m) (p : ℕ) : ¬ DS t y p := by
  rintro ⟨j1, j2, -, -, h12, -⟩
  rw [Fin.fin_one_eq_zero j1, Fin.fin_one_eq_zero j2] at h12
  exact lt_irrefl _ h12

/-! Codes. -/

def dg (m c i : ℕ) : ℕ := c / m ^ i % m

def ccode (v : Fin R → Fin m) : ℕ := (finFunctionFinEquiv v : ℕ)

lemma ccode_lt (v : Fin R → Fin m) : ccode v < m ^ R := (finFunctionFinEquiv v).isLt

lemma dg_ccode (v : Fin R → Fin m) (i : Fin R) : dg m (ccode v) i = v i := by
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv v) i
  rw [Equiv.symm_apply_apply] at this
  rw [this]; rfl

lemma ccode_inj {v w : Fin R → Fin m} (h : ccode v = ccode w) : v = w := by
  have : finFunctionFinEquiv v = finFunctionFinEquiv w := Fin.ext h
  exact finFunctionFinEquiv.injective this

/-- The flags of y: bit t * R + p says that the line of type t ∈ U through (p, last) descends. -/
def gS (U : List ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) : Fin (3 * R) → Fin 2 :=
  fun q => if (q : ℕ) / R ∈ U ∧ DS ((q : ℕ) / R) y ((q : ℕ) % R) then 1 else 0

/-- The code of the state after y: last column and flags. -/
def stS (U : List ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) : ℕ :=
  ccode (y (Fin.last N)) + m ^ R * (finFunctionFinEquiv (gS U y) : ℕ)

def fb (R m s q : ℕ) : Bool := s / m ^ R / 2 ^ q % 2 == 1

def vb (R t i : ℕ) : Bool := t == 0 || (t == 1 && decide (0 < i)) || (t == 2 && decide (i + 1 < R))

def pv (t i : ℕ) : ℕ := if t = 0 then i else if t = 1 then i - 1 else i + 1

def allB (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allB f n && f n

def bsum (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bsum f n + if f n then 2 ^ n else 0

def okc (R m : ℕ) (COc : ℕ → Bool) (rn : Bool) (U : List ℕ) (s c : ℕ) : Bool :=
  COc c && (!rn || allB (fun i => allB (fun j => decide ((i = j ∨ i + 1 = j) → dg m (s % m ^ R) i ≤ dg m c j)) R) R) &&
    U.all (fun t => allB (fun i => !(vb R t i) ||
      !(fb R m s (t * R + pv t i) && decide (dg m (s % m ^ R) (pv t i) < dg m c i))) R)

def nfl (R m : ℕ) (U : List ℕ) (s c q : ℕ) : Bool :=
  U.contains (q / R) && vb R (q / R) (q % R) &&
    (fb R m s ((q / R) * R + pv (q / R) (q % R)) ||
      decide (dg m c (q % R) < dg m (s % m ^ R) (pv (q / R) (q % R))))

def dc (R m : ℕ) (U : List ℕ) (s c : ℕ) : ℕ := c + m ^ R * bsum (nfl R m U s c) (3 * R)

lemma allB_iff (f : ℕ → Bool) (n : ℕ) : allB f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    simp only [allB, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h1 i h
      · rw [h]; exact h2
    · intro h; exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

lemma bsum_eq (f : ℕ → Bool) (n : ℕ) : bsum f n = ∑ i ∈ range n, if f i then 2 ^ i else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bsum, ih, Finset.sum_range_succ]

lemma vb_pv (R t i : ℕ) (ht : t < 3) (hi : i < R) (p : ℕ) :
    (PR t i p ∧ p < R) ↔ (vb R t i = true ∧ p = pv t i) := by
  unfold PR vb pv
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with h | h | h <;> subst h <;> simp <;> omega

lemma stS_mod (U : List ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) :
    stS U y % m ^ R = ccode (y (Fin.last N)) := by
  unfold stS
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ccode_lt _)]

lemma fb_stS (U : List ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (q : Fin (3 * R)) :
    fb R m (stS U y) q = decide ((q : ℕ) / R ∈ U ∧ DS ((q : ℕ) / R) y ((q : ℕ) % R)) := by
  have hm : 0 < m ^ R := by
    have := ccode_lt (y (Fin.last N)); omega
  unfold fb stS
  rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ccode_lt _), zero_add]
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv (gS U y)) q
  rw [Equiv.symm_apply_apply] at this
  rw [← this]
  unfold gS
  split_ifs with h <;> simp [h]

theorem okc_stS (CO : (Fin R → Fin m) → Prop) (COc : ℕ → Bool)
    (hCO : ∀ v, COc (ccode v) = true ↔ CO v) (rn : Bool) (U : List ℕ) (hU : ∀ t ∈ U, t < 3)
    {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) :
    okc R m COc rn U (stS U y) (ccode c) = true ↔ OK CO rn U y c := by
  unfold okc OK
  simp only [Bool.and_eq_true, hCO, stS_mod]
  rw [and_assoc]
  apply and_congr (Iff.rfl)
  apply and_congr
  · cases rn
    · simp
    · simp only [Bool.not_true, Bool.false_or, allB_iff, decide_eq_true_eq, forall_const]
      constructor
      · intro h i j hij
        have hv := h i i.isLt j j.isLt hij
        apply Fin.le_iff_val_le_val.mpr
        simpa only [dg_ccode] using hv
      · intro h i hi j hj hij
        have hv := h ⟨i,hi⟩ ⟨j,hj⟩ hij
        have h1 := dg_ccode (y (Fin.last N)) (⟨i,hi⟩ : Fin R)
        have h2 := dg_ccode c (⟨j,hj⟩ : Fin R)
        simp only [Fin.val_mk] at h1 h2
        rw [h1,h2]
        exact Fin.le_iff_val_le_val.mp hv
  · simp only [List.all_eq_true, allB_iff]
    apply forall_congr'; intro t
    apply forall_congr'; intro htU
    have ht := hU t htU
    constructor
    · intro h i p hp ⟨hd, hc⟩
      have hpR : (p : ℕ) < R := p.isLt
      obtain ⟨hvb, hpe⟩ := (vb_pv R t i ht i.isLt p).1 ⟨hp, hpR⟩
      have := h i i.isLt
      rw [hvb, ← hpe] at this
      have hq : t * R + p < 3 * R := by
        have : t * R ≤ 2 * R := Nat.mul_le_mul_right _ (by omega)
        omega
      have hfb := fb_stS U y ⟨t * R + p, hq⟩
      simp only at hfb
      have e1 : (t * R + p) / R = t := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hpR, zero_add]
      have e2 : (t * R + p) % R = p := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpR]
      rw [e1, e2] at hfb
      rw [hfb] at this
      have hdg1 : dg m (ccode (y (Fin.last N))) p = y (Fin.last N) p := dg_ccode _ p
      have hdg2 : dg m (ccode c) i = c i := dg_ccode _ i
      rw [hdg1, hdg2] at this
      simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at this
      rcases this with h1 | h1
      · exact h1 ⟨htU, hd⟩
      · exact h1 hc
    · intro h i hi
      cases hv : vb R t i
      · simp
      · simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not]
        have hpe : pv t i < R ∧ PR t i (pv t i) := by
          have := (vb_pv R t i ht hi (pv t i)).2 ⟨hv, rfl⟩
          exact ⟨this.2, this.1⟩
        have hq : t * R + pv t i < 3 * R := by
          have : t * R ≤ 2 * R := Nat.mul_le_mul_right _ (by omega)
          omega
        have hfb := fb_stS U y ⟨t * R + pv t i, hq⟩
        simp only at hfb
        have e1 : (t * R + pv t i) / R = t := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hpe.1, zero_add]
        have e2 : (t * R + pv t i) % R = pv t i := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpe.1]
        rw [e1, e2] at hfb
        rw [hfb]
        have hdg1 : dg m (ccode (y (Fin.last N))) (pv t i) = y (Fin.last N) ⟨pv t i, hpe.1⟩ :=
          dg_ccode _ ⟨pv t i, hpe.1⟩
        have hdg2 : dg m (ccode c) i = c ⟨i, hi⟩ := dg_ccode _ ⟨i, hi⟩
        rw [hdg1, hdg2]
        have := h ⟨i, hi⟩ ⟨pv t i, hpe.1⟩ hpe.2
        by_cases hd : t ∈ U ∧ DS t y (pv t i)
        · right
          intro hc
          exact this ⟨hd.2, hc⟩
        · left
          simpa using hd

theorem dc_stS (U : List ℕ) (hU : ∀ t ∈ U, t < 3) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m)
    (c : Fin R → Fin m) :
    dc R m U (stS U y) (ccode c) = stS U (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) := by
  unfold dc
  conv_rhs => unfold stS
  simp only [Fin.snoc_last]
  congr 2
  rw [bsum_eq, finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  have hR : 0 < R := by have := q.isLt; omega
  have hqR : (q : ℕ) % R < R := Nat.mod_lt _ hR
  have ht3 : (q : ℕ) / R < 3 := by
    have := q.isLt
    exact Nat.div_lt_of_lt_mul (by linarith)
  have key : nfl R m U (stS U y) (ccode c) q = true ↔
      ((q : ℕ) / R ∈ U ∧ DS ((q : ℕ) / R) (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m)
        ((q : ℕ) % R)) := by
    have hds := DS_snoc ((q : ℕ) / R) ht3 y c ⟨(q : ℕ) % R, hqR⟩
    simp only at hds
    rw [hds]
    unfold nfl
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hU', hv⟩, hor⟩
      have hp := (vb_pv R _ _ ht3 hqR (pv ((q : ℕ) / R) ((q : ℕ) % R))).2 ⟨hv, rfl⟩
      refine ⟨hU', ⟨_, hp.2⟩, hp.1, ?_⟩
      have hq : (q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R) < 3 * R := by
        have : (q : ℕ) / R * R ≤ 2 * R := Nat.mul_le_mul_right _ (by omega)
        omega
      have hfb := fb_stS U y ⟨_, hq⟩
      simp only at hfb
      have e1 : ((q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R)) / R = (q : ℕ) / R := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hp.2, zero_add]
      have e2 : ((q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R)) % R =
          pv ((q : ℕ) / R) ((q : ℕ) % R) := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
      rw [e1, e2] at hfb
      rcases hor with h1 | h1
      · rw [hfb] at h1
        simp only [decide_eq_true_eq] at h1
        exact Or.inl h1.2
      · right
        rw [stS_mod, dg_ccode c ⟨_, hqR⟩, dg_ccode _ ⟨_, hp.2⟩] at h1
        exact h1
    · rintro ⟨hU', ⟨p, hpR⟩, hp, hor⟩
      have hv := (vb_pv R _ _ ht3 hqR p).1 ⟨hp, hpR⟩
      refine ⟨⟨hU', hv.1⟩, ?_⟩
      have hpe : p = pv ((q : ℕ) / R) ((q : ℕ) % R) := hv.2
      subst hpe
      have hq : (q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R) < 3 * R := by
        have : (q : ℕ) / R * R ≤ 2 * R := Nat.mul_le_mul_right _ (by omega)
        omega
      have hfb := fb_stS U y ⟨_, hq⟩
      simp only at hfb
      have e1 : ((q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R)) / R = (q : ℕ) / R := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hpR, zero_add]
      have e2 : ((q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R)) % R =
          pv ((q : ℕ) / R) ((q : ℕ) % R) := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpR]
      rw [e1, e2] at hfb
      rcases hor with h1 | h1
      · left
        rw [hfb]
        simp only [decide_eq_true_eq]
        exact ⟨hU', h1⟩
      · right
        rw [stS_mod, dg_ccode c ⟨_, hqR⟩, dg_ccode _ ⟨_, hpR⟩]
        exact h1
  unfold gS
  by_cases h : nfl R m U (stS U y) (ccode c) q = true
  · rw [if_pos h, if_pos (key.1 h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]; simp

end Gen

end UG

namespace UG

open Finset

section Count

variable {R m : ℕ} (CO : (Fin R → Fin m) → Prop) [DecidablePred CO] (COc : ℕ → Bool)
  (hCO : ∀ v, COc (ccode v) = true ↔ CO v) (rn : Bool) (U : List ℕ) (hU : ∀ t ∈ U, t < 3)

instance instDecP {N : ℕ} (y : Fin N → Fin R → Fin m) : Decidable (P CO rn U y) := by
  unfold P UC; infer_instance

/-- Arrays of width N + 1 satisfying P, weighted by g of their final state. -/
def Cnt (N : ℕ) (g : ℕ → ℕ) : ℕ :=
  ∑ y : Fin (N + 1) → Fin R → Fin m, if P CO rn U y then g (stS U y) else 0

lemma sum_range_list (f : ℕ → ℕ) (B : ℕ) : ∑ i ∈ range B, f i = ((List.range B).map f).sum := by
  induction B with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

lemma sum_col (f : ℕ → ℕ) :
    ∑ c : Fin R → Fin m, f (ccode c) = ((List.range (m ^ R)).map f).sum := by
  rw [← sum_range_list, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ (fun c => rfl)

include hCO hU in
theorem Cnt_succ (N : ℕ) (g : ℕ → ℕ) :
    Cnt CO rn U (N + 1) g = Cnt CO rn U N (fun s => ((List.range (m ^ R)).map (fun c =>
      if okc R m COc rn U s c = true then g (dc R m U s c) else 0)).sum) := by
  unfold Cnt
  rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ => Fin R → Fin m))
    (fun p => if P CO rn U (Fin.snoc p.2 p.1 : Fin (N + 2) → Fin R → Fin m) then
      g (stS U (Fin.snoc p.2 p.1 : Fin (N + 2) → Fin R → Fin m)) else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : P CO rn U y
  · rw [if_pos hy]
    beta_reduce
    rw [← sum_col]
    apply Finset.sum_congr rfl
    intro c _
    rw [dc_stS U hU y c]
    by_cases hc : OK CO rn U y c
    · rw [if_pos ((P_snoc CO rn U hU y c).2 ⟨hy, hc⟩),
        if_pos ((okc_stS CO COc hCO rn U hU y c).2 hc)]
    · rw [if_neg (fun h => hc ((P_snoc CO rn U hU y c).1 h).2),
        if_neg (fun h => hc ((okc_stS CO COc hCO rn U hU y c).1 h))]
  · rw [if_neg hy]
    apply Finset.sum_eq_zero
    intro c _
    rw [if_neg (fun h => hy ((P_snoc CO rn U hU y c).1 h).1)]

/-- Continuation counts on codes. -/
def Wc (R m : ℕ) (COc : ℕ → Bool) (rn : Bool) (U : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, s => ((List.range (m ^ R)).map (fun c =>
      if okc R m COc rn U s c = true then Wc R m COc rn U j (dc R m U s c) else 0)).sum

include hCO hU in
theorem Cnt_W (N j : ℕ) :
    Cnt CO rn U N (Wc R m COc rn U j) = Cnt CO rn U 0 (Wc R m COc rn U (N + j)) := by
  induction N generalizing j with
  | zero => simp
  | succ N ih =>
    rw [Cnt_succ CO COc hCO rn U hU]
    have : (fun s => ((List.range (m ^ R)).map (fun c =>
      if okc R m COc rn U s c = true then Wc R m COc rn U j (dc R m U s c) else 0)).sum) =
        Wc R m COc rn U (j + 1) := rfl
    rw [this, ih, show N + (j + 1) = N + 1 + j by omega]

include hCO in
theorem Cnt_zero (g : ℕ → ℕ) :
    Cnt CO rn U 0 g = ((List.range (m ^ R)).map (fun k => if COc k = true then g k else 0)).sum := by
  unfold Cnt
  rw [← sum_col]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin R → Fin m)) _ _ (fun y => ?_)
  have hy : y = fun _ => y 0 := by funext j; rw [Fin.fin_one_eq_zero j]
  have hst : stS U y = ccode (y 0) := by
    unfold stS
    have : gS U y = fun _ => 0 := by
      funext q; unfold gS; rw [if_neg (fun h => DS_one _ y _ h.2)]
    rw [this, finFunctionFinEquiv_apply]
    simp
  simp only [Equiv.funUnique_apply, Function.eval]
  rw [show (default : Fin 1) = 0 from rfl, hst]
  by_cases h : CO (y 0)
  · rw [if_pos ((P_one CO rn U y).2 h), if_pos ((hCO _).2 h)]
  · rw [if_neg (fun h' => h ((P_one CO rn U y).1 h')), if_neg (fun h' => h ((hCO _).1 h'))]

include hCO hU in
theorem count_eq (N : ℕ) :
    (univ.filter (fun y : Fin (N + 1) → Fin R → Fin m => P CO rn U y)).card =
      ((List.range (m ^ R)).map (fun k => if COc k = true then Wc R m COc rn U N k else 0)).sum := by
  rw [Finset.card_filter]
  have : (∑ y : Fin (N + 1) → Fin R → Fin m, if P CO rn U y then 1 else 0) =
      Cnt CO rn U N (Wc R m COc rn U 0) := rfl
  rw [this, Cnt_W CO COc hCO rn U hU, Cnt_zero CO COc hCO, Nat.add_zero]

end Count

/-! The certificate. -/

def gL (L : List ℕ) (i : ℕ) : ℕ := L.getD i 0

lemma flt_sum (L : List ℕ) (p : ℕ → Bool) (g : ℕ → ℕ) (f : ℕ → ℕ) :
    (L.map (fun c => if p c = true then f (g c) else 0)).sum =
      ((L.filterMap (fun c => if p c = true then some (g c) else none)).map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => by_cases h : p a = true <;> simp [List.filterMap_cons, h, ih]

def Lin (cs : List (ℕ × ℕ)) (F : ℕ → ℕ) (n : ℕ) : ℕ := (cs.map (fun p => p.1 * F (n + p.2))).sum

lemma Lin_sum (cs : List (ℕ × ℕ)) (L : List ℕ) (G : ℕ → ℕ → ℕ) (n : ℕ) :
    Lin cs (fun j => (L.map (fun t => G t j)).sum) n = (L.map (fun t => Lin cs (G t) n)).sum := by
  induction cs with
  | nil => simp [Lin]
  | cons p cs ih =>
    unfold Lin at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, ← List.sum_map_mul_left]
    simp only [List.map_cons, List.sum_cons]
    rw [← List.sum_map_add]

section Cert

variable (R m : ℕ) (COc : ℕ → Bool) (rn : Bool) (U : List ℕ) (RL : List ℕ) (SI : List (List ℕ))
  (BL : List ℕ) (BS : List (List ℕ)) (VT : List (List ℕ)) (NS NB : ℕ)

def c1 (idx : ℕ) : Bool :=
  ((List.range (m ^ R)).filterMap (fun c =>
    if okc R m COc rn U (gL RL idx) c = true then some (dc R m U (gL RL idx) c) else none)) ==
      (SI.getD idx []).map (gL RL) && (SI.getD idx []).all (fun t => decide (t < NS))

def chk1 : Bool := (List.range NS).all (c1 R m COc rn U RL SI NS)

lemma all_split (f : ℕ → Bool) (a k n : ℕ) (h1 : (List.range' a k).all f = true)
    (h2 : (List.range' (a + k) n).all f = true) : (List.range' a (k + n)).all f = true := by
  rw [List.all_eq_true] at h1 h2 ⊢
  intro x hx
  rw [List.mem_range'_1] at hx
  by_cases hxa : x < a + k
  · exact h1 x (List.mem_range'_1.2 ⟨hx.1, hxa⟩)
  · exact h2 x (List.mem_range'_1.2 ⟨by omega, by omega⟩)

lemma chk1_of (h : (List.range' 0 NS).all (c1 R m COc rn U RL SI NS) = true) :
    chk1 R m COc rn U RL SI NS = true := by
  unfold chk1; rw [List.range_eq_range']; exact h

def c2 : ℕ → Bool := fun idx =>
  decide (gL BL idx < NB) && ((SI.getD idx []).map (gL BL)).isPerm (BS.getD (gL BL idx) [])

def chk2 : Bool := (List.range NS).all (c2 SI BL BS NB)

lemma chk2_of (h : (List.range' 0 NS).all (c2 SI BL BS NB) = true) : chk2 SI BL BS NS NB = true := by
  unfold chk2; rw [List.range_eq_range']; exact h

def chkV (J : ℕ) : Bool :=
  (List.range NB).all (fun b => gL (VT.getD 0 []) b == 1) &&
    (List.range J).all (fun j => (List.range NB).all (fun b =>
      gL (VT.getD (j + 1) []) b == ((BS.getD b []).map (gL (VT.getD j []))).sum))

lemma W_succ (h1 : chk1 R m COc rn U RL SI NS = true) (idx : ℕ) (hi : idx < NS) (j : ℕ) :
    Wc R m COc rn U (j + 1) (gL RL idx) =
      ((SI.getD idx []).map (fun t => Wc R m COc rn U j (gL RL t))).sum := by
  unfold chk1 at h1
  rw [List.all_eq_true] at h1
  have h := h1 idx (List.mem_range.2 hi)
  unfold c1 at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  rw [Wc, flt_sum, h.1, List.map_map]
  rfl

lemma W_SI_lt (h1 : chk1 R m COc rn U RL SI NS = true) (idx : ℕ) (hi : idx < NS) :
    ∀ t ∈ SI.getD idx [], t < NS := by
  unfold chk1 at h1
  rw [List.all_eq_true] at h1
  have h := h1 idx (List.mem_range.2 hi)
  unfold c1 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  intro t ht
  simpa using h.2 t ht

theorem W_eq_V (J : ℕ) (h1 : chk1 R m COc rn U RL SI NS = true) (h2 : chk2 SI BL BS NS NB = true)
    (hV : chkV BS VT NB J = true) :
    ∀ j ≤ J, ∀ idx < NS, Wc R m COc rn U j (gL RL idx) = gL (VT.getD j []) (gL BL idx) := by
  unfold chk2 c2 at h2
  unfold chkV at hV
  rw [List.all_eq_true] at h2
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hV
  intro j
  induction j with
  | zero =>
    intro _ idx hi
    have hb := h2 idx (List.mem_range.2 hi)
    rw [Bool.and_eq_true, decide_eq_true_eq] at hb
    have := hV.1 _ (List.mem_range.2 hb.1)
    rw [beq_iff_eq] at this
    rw [this]; rfl
  | succ j ih =>
    intro hj idx hi
    rw [W_succ R m COc rn U RL SI NS h1 idx hi]
    have hb := h2 idx (List.mem_range.2 hi)
    rw [Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hb
    have e : ((SI.getD idx []).map (fun t => Wc R m COc rn U j (gL RL t))).sum =
        (((SI.getD idx []).map (gL BL)).map (gL (VT.getD j []))).sum := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro t ht
      exact ih (by omega) t (W_SI_lt R m COc rn U RL SI NS h1 idx hi t ht)
    rw [e, (hb.2.map _).sum_eq]
    have := List.all_eq_true.1 (hV.2 j (List.mem_range.2 (by omega))) (gL BL idx)
      (List.mem_range.2 hb.1)
    rw [beq_iff_eq] at this
    rw [this]

def chkI (LC RC : List (ℕ × ℕ)) (e : ℕ) : Bool :=
  (List.range NB).all (fun b =>
    Lin LC (fun j => gL (VT.getD j []) b) e == Lin RC (fun j => gL (VT.getD j []) b) e)

theorem W_ident (J : ℕ) (h1 : chk1 R m COc rn U RL SI NS = true) (h2 : chk2 SI BL BS NS NB = true)
    (hV : chkV BS VT NB J = true) (LC RC : List (ℕ × ℕ)) (e : ℕ)
    (hI : chkI VT NB LC RC e = true) (hJ : ∀ p ∈ LC ++ RC, e + p.2 ≤ J) :
    ∀ n, ∀ idx < NS, Lin LC (fun j => Wc R m COc rn U j (gL RL idx)) (e + n) =
      Lin RC (fun j => Wc R m COc rn U j (gL RL idx)) (e + n) := by
  intro n
  induction n with
  | zero =>
    intro idx hi
    have hWV := W_eq_V R m COc rn U RL SI BL BS VT NS NB J h1 h2 hV
    have hb : gL BL idx < NB := by
      unfold chk2 c2 at h2; rw [List.all_eq_true] at h2
      have := h2 idx (List.mem_range.2 hi)
      rw [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    unfold chkI at hI
    rw [List.all_eq_true] at hI
    have := hI _ (List.mem_range.2 hb)
    rw [beq_iff_eq] at this
    have eL : Lin LC (fun j => Wc R m COc rn U j (gL RL idx)) (e + 0) =
        Lin LC (fun j => gL (VT.getD j []) (gL BL idx)) e := by
      unfold Lin; congr 1; apply List.map_congr_left; intro p hp
      dsimp only
      rw [Nat.add_zero, hWV _ (hJ p (List.mem_append_left _ hp)) idx hi]
    have eR : Lin RC (fun j => Wc R m COc rn U j (gL RL idx)) (e + 0) =
        Lin RC (fun j => gL (VT.getD j []) (gL BL idx)) e := by
      unfold Lin; congr 1; apply List.map_congr_left; intro p hp
      dsimp only
      rw [Nat.add_zero, hWV _ (hJ p (List.mem_append_right _ hp)) idx hi]
    rw [eL, eR, this]
  | succ n ih =>
    intro idx hi
    have key : ∀ cs : List (ℕ × ℕ), Lin cs (fun j => Wc R m COc rn U j (gL RL idx)) (e + (n + 1)) =
        ((SI.getD idx []).map (fun t => Lin cs (fun j => Wc R m COc rn U j (gL RL t)) (e + n))).sum := by
      intro cs
      rw [← Lin_sum]
      unfold Lin
      congr 1
      apply List.map_congr_left
      intro p _
      dsimp only
      rw [show e + (n + 1) + p.2 = (e + n + p.2) + 1 by omega,
        W_succ R m COc rn U RL SI NS h1 idx hi]
    rw [key, key]
    congr 1
    apply List.map_congr_left
    intro t ht
    exact ih t (W_SI_lt R m COc rn U RL SI NS h1 idx hi t ht)

/-- The total counts. -/
def Ac (N : ℕ) : ℕ :=
  ((List.range (m ^ R)).map (fun k => if COc k = true then Wc R m COc rn U N k else 0)).sum

def chk3 (IL : List ℕ) : Bool :=
  ((List.range (m ^ R)).filterMap (fun k => if COc k = true then some k else none)) ==
    IL.map (gL RL) && IL.all (fun t => decide (t < NS))

lemma Ac_IL (IL : List ℕ) (h3 : chk3 R m COc RL NS IL = true) (N : ℕ) :
    Ac R m COc rn U N = (IL.map (fun t => Wc R m COc rn U N (gL RL t))).sum := by
  unfold chk3 at h3
  rw [Bool.and_eq_true, beq_iff_eq] at h3
  unfold Ac
  have e := flt_sum (List.range (m ^ R)) COc (fun k => k) (Wc R m COc rn U N)
  rw [e, h3.1, List.map_map]
  rfl

theorem A_ident (J : ℕ) (h1 : chk1 R m COc rn U RL SI NS = true) (h2 : chk2 SI BL BS NS NB = true)
    (hV : chkV BS VT NB J = true) (LC RC : List (ℕ × ℕ)) (e : ℕ)
    (hI : chkI VT NB LC RC e = true) (hJ : ∀ p ∈ LC ++ RC, e + p.2 ≤ J) (IL : List ℕ)
    (h3 : chk3 R m COc RL NS IL = true) (n : ℕ) :
    Lin LC (Ac R m COc rn U) (e + n) = Lin RC (Ac R m COc rn U) (e + n) := by
  have hA : Ac R m COc rn U = fun N => (IL.map (fun t => Wc R m COc rn U N (gL RL t))).sum := by
    funext N; exact Ac_IL R m COc rn U RL NS IL h3 N
  rw [hA, Lin_sum, Lin_sum]
  congr 1
  apply List.map_congr_left
  intro t ht
  have : t < NS := by
    unfold chk3 at h3; rw [Bool.and_eq_true, List.all_eq_true] at h3
    simpa using h3.2 t ht
  exact W_ident R m COc rn U RL SI BL BS VT NS NB J h1 h2 hV LC RC e hI hJ n t this

theorem A_val (J : ℕ) (h1 : chk1 R m COc rn U RL SI NS = true) (h2 : chk2 SI BL BS NS NB = true)
    (hV : chkV BS VT NB J = true) (IL : List ℕ) (h3 : chk3 R m COc RL NS IL = true) (N : ℕ)
    (hN : N ≤ J) :
    Ac R m COc rn U N = (IL.map (fun t => gL (VT.getD N []) (gL BL t))).sum := by
  rw [Ac_IL R m COc rn U RL NS IL h3]
  congr 1
  apply List.map_congr_left
  intro t ht
  have : t < NS := by
    unfold chk3 at h3; rw [Bool.and_eq_true, List.all_eq_true] at h3
    simpa using h3.2 t ht
  exact W_eq_V R m COc rn U RL SI BL BS VT NS NB J h1 h2 hV N hN t this

end Cert

end UG

namespace FourRows
open UG PowerSeries

def EdgesIncrease {n : ℕ} (x : Fin n → Fin 4 → Fin 3) : Prop :=
  ∀ a b : Fin n, b.val = a.val + 1 → ∀ i j : Fin 4,
    (i.val = j.val ∨ i.val + 1 = j.val) → x a i ≤ x b j

def AntiUnimodal {n : ℕ} (x : Fin n → Fin 4 → Fin 3) : Prop :=
  ∀ a b c : Fin n, ∀ i j k : Fin 4, a < b → b < c →
    a.val + i.val = c.val + k.val → b.val + j.val = c.val + k.val →
    ¬ (x b j < x a i ∧ x b j < x c k)

def Good {n : ℕ} (x : Fin n → Fin 4 → Fin 3) : Prop :=
  EdgesIncrease x ∧ AntiUnimodal x

instance {n : ℕ} : DecidablePred (@Good n) := fun x => by
  unfold Good EdgesIncrease AntiUnimodal
  infer_instance

def a (n : ℕ) : ℕ := (Finset.univ.filter (@Good n)).card



def CO (_ : Fin 4 → Fin 3) : Prop := True
instance : DecidablePred CO := fun _ => instDecidableTrue
def COc (_ : ℕ) : Bool := true
theorem hCO (v : Fin 4 → Fin 3) : COc (ccode v) = true ↔ CO v := by simp [COc, CO]
theorem hU : ∀ t ∈ ([2] : List ℕ), t < 3 := by decide

theorem au {n : ℕ} (x : Fin n → Fin 4 → Fin 3) : AntiUnimodal x ↔ UC 2 x := by
  constructor
  · intro h a b c i j k h1 h2 p q
    exact h a b c i j k h1 h2 (by unfold al at p; omega) (by unfold al at q; omega)
  · intro h a b c i j k h1 h2 p q
    exact h a b c i j k h1 h2 (by unfold al; omega) (by unfold al; omega)

theorem good {n : ℕ} (x : Fin n → Fin 4 → Fin 3) : Good x ↔ P CO true [2] x := by
  have he : EdgesIncrease x ↔ RN x := Iff.rfl
  simp only [Good, P, he, au, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
    CO, forall_const, true_and, implies_true, true_implies]

theorem a_eq (N : ℕ) : a (N+1) = Ac 4 3 COc true [2] N := by
  rw [a, Ac, ← count_eq CO COc hCO true [2] hU N]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x hx
  exact good x

def RL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 20748, 20751, 20757, 20760, 20775, 20778, 20784, 20787, 20802, 20805, 20811, 20814, 20761, 20788, 20815, 41508, 41509, 41510, 41517, 41518, 41519, 41535, 41536, 41537, 41544, 41545, 41546, 41547, 41548, 41549, 62283, 82971, 82972, 82973, 82974, 82975, 82976, 82977, 82978, 82979, 82998, 82999, 83000, 83001, 83002, 83003, 83004, 83005, 83006, 83007, 83008, 83009, 83010, 83011, 83012, 83013, 83014, 83015, 103746, 103749, 124479, 124480, 124481, 62244, 62253, 62271, 62280, 145215, 62284, 124443, 124444, 124445, 124470, 124471, 124472, 124482, 124483, 124484, 145218, 145179, 145206, 145219]

def SI : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80], [4, 5, 7, 8, 13, 14, 16, 17, 22, 23, 25, 26, 31, 32, 34, 35, 40, 41, 43, 44, 49, 50, 52, 53, 58, 59, 61, 62, 67, 68, 70, 71, 76, 77, 79, 80], [8, 17, 26, 35, 44, 53, 62, 71, 80], [81, 13, 14, 82, 16, 17, 83, 22, 23, 84, 25, 26, 85, 40, 41, 86, 43, 44, 87, 49, 50, 88, 52, 53, 89, 67, 68, 90, 70, 71, 91, 76, 77, 92, 79, 80], [13, 14, 16, 17, 22, 23, 25, 26, 40, 41, 43, 44, 49, 50, 52, 53, 67, 68, 70, 71, 76, 77, 79, 80], [17, 26, 44, 53, 71, 80], [84, 93, 26, 88, 94, 53, 92, 95, 80], [93, 26, 94, 53, 95, 80], [26, 53, 80], [96, 97, 98, 39, 40, 41, 42, 43, 44, 99, 100, 101, 48, 49, 50, 51, 52, 53, 102, 103, 104, 66, 67, 68, 69, 70, 71, 105, 106, 107, 75, 76, 77, 78, 79, 80], [40, 41, 43, 44, 49, 50, 52, 53, 67, 68, 70, 71, 76, 77, 79, 80], [44, 53, 71, 80], [85, 40, 41, 86, 43, 44, 87, 49, 50, 88, 52, 53, 89, 67, 68, 90, 70, 71, 91, 76, 77, 92, 79, 80], [40, 41, 43, 44, 49, 50, 52, 53, 67, 68, 70, 71, 76, 77, 79, 80], [44, 53, 71, 80], [88, 94, 53, 92, 95, 80], [94, 53, 95, 80], [53, 80], [105, 106, 107, 108, 109, 110, 78, 79, 80], [109, 110, 79, 80], [80], [111, 109, 110, 92, 79, 80], [109, 110, 79, 80], [80], [92, 95, 80], [95, 80], [80], [112, 113, 114, 115, 116, 117, 118, 119, 120, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 121, 122, 123, 124, 125, 126, 127, 128, 129, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80], [116, 117, 119, 120, 40, 41, 43, 44, 49, 50, 52, 53, 125, 126, 128, 129, 67, 68, 70, 71, 76, 77, 79, 80], [120, 44, 53, 129, 71, 80], [85, 40, 41, 86, 43, 44, 87, 49, 50, 88, 52, 53, 89, 67, 68, 90, 70, 71, 91, 76, 77, 92, 79, 80], [40, 41, 43, 44, 49, 50, 52, 53, 67, 68, 70, 71, 76, 77, 79, 80], [44, 53, 71, 80], [88, 94, 53, 92, 95, 80], [94, 53, 95, 80], [53, 80], [96, 97, 98, 39, 40, 41, 42, 43, 44, 99, 100, 101, 48, 49, 50, 51, 52, 53, 102, 103, 104, 66, 67, 68, 69, 70, 71, 105, 106, 107, 75, 76, 77, 78, 79, 80], [40, 41, 43, 44, 49, 50, 52, 53, 67, 68, 70, 71, 76, 77, 79, 80], [44, 53, 71, 80], [85, 40, 41, 86, 43, 44, 87, 49, 50, 88, 52, 53, 89, 67, 68, 90, 70, 71, 91, 76, 77, 92, 79, 80], [40, 41, 43, 44, 49, 50, 52, 53, 67, 68, 70, 71, 76, 77, 79, 80], [44, 53, 71, 80], [88, 94, 53, 92, 95, 80], [94, 53, 95, 80], [53, 80], [105, 106, 107, 108, 109, 110, 78, 79, 80], [109, 110, 79, 80], [80], [111, 109, 110, 92, 79, 80], [109, 110, 79, 80], [80], [92, 95, 80], [95, 80], [80], [121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 72, 73, 74, 75, 76, 77, 78, 79, 80], [125, 126, 128, 129, 134, 135, 137, 138, 76, 77, 79, 80], [129, 138, 80], [139, 134, 135, 140, 137, 138, 91, 76, 77, 92, 79, 80], [134, 135, 137, 138, 76, 77, 79, 80], [138, 80], [92, 95, 80], [95, 80], [80], [141, 142, 143, 133, 134, 135, 136, 137, 138, 105, 106, 107, 75, 76, 77, 78, 79, 80], [134, 135, 137, 138, 76, 77, 79, 80], [138, 80], [139, 134, 135, 140, 137, 138, 91, 76, 77, 92, 79, 80], [134, 135, 137, 138, 76, 77, 79, 80], [138, 80], [92, 95, 80], [95, 80], [80], [105, 106, 107, 108, 109, 110, 78, 79, 80], [109, 110, 79, 80], [80], [111, 109, 110, 92, 79, 80], [109, 110, 79, 80], [80], [92, 95, 80], [95, 80], [80], [85, 40, 41, 86, 43, 44, 87, 49, 50, 88, 52, 53, 89, 67, 68, 90, 70, 71, 91, 76, 77, 92, 79, 80], [88, 94, 53, 92, 95, 80], [111, 109, 110, 92, 79, 80], [92, 95, 80], [85, 40, 41, 86, 43, 44, 87, 49, 50, 88, 52, 53, 89, 67, 68, 90, 70, 71, 91, 76, 77, 92, 79, 80], [88, 94, 53, 92, 95, 80], [111, 109, 110, 92, 79, 80], [92, 95, 80], [139, 134, 135, 140, 137, 138, 91, 76, 77, 92, 79, 80], [92, 95, 80], [111, 109, 110, 92, 79, 80], [92, 95, 80], [95, 80], [95, 80], [95, 80], [144, 85, 86, 145, 87, 88, 146, 89, 90, 147, 91, 92], [], [], [147, 111, 92], [], [], [148, 139, 140, 147, 91, 92], [], [], [147, 111, 92], [], [], [111, 149, 92, 95], [149, 95], [], [111, 149, 92, 95], [150, 151, 152, 96, 97, 98, 99, 100, 101, 153, 154, 155, 102, 103, 104, 105, 106, 107], [], [], [], [], [], [], [], [], [153, 154, 155, 141, 142, 143, 105, 106, 107], [], [], [], [], [], [], [], [], [141, 142, 143, 156, 157, 158, 105, 106, 107, 108, 109, 110], [157, 158, 109, 110], [], [159, 157, 158, 111, 109, 110], [157, 158, 109, 110], [], [], [], [], [159, 157, 158, 111, 109, 110], [], [148, 159, 147, 111], [], [], [144, 85, 86, 145, 87, 88, 146, 89, 90, 147, 91, 92], [147, 111, 92], [148, 139, 140, 147, 91, 92], [147, 111, 92], [148, 159, 147, 111], [149, 95], [160, 144, 145, 161, 146, 147], [], [], [161, 148, 147], [], [], [159, 162, 111, 149], [162, 149], [], [159, 162, 111, 149], [160, 144, 145, 161, 146, 147], [161, 148, 147], [162, 149]]

def BL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 10, 11, 13, 14, 15, 16, 17, 18, 19, 17, 18, 20, 21, 18, 22, 23, 24, 12, 10, 11, 13, 14, 15, 9, 10, 11, 12, 10, 11, 13, 14, 15, 16, 17, 18, 19, 17, 18, 20, 21, 18, 25, 26, 27, 28, 29, 30, 20, 21, 18, 31, 29, 30, 28, 29, 30, 20, 21, 18, 16, 17, 18, 19, 17, 18, 20, 21, 18, 12, 13, 19, 20, 12, 13, 19, 20, 28, 20, 19, 20, 21, 21, 21, 32, 33, 33, 34, 33, 33, 35, 33, 33, 34, 33, 33, 36, 37, 33, 36, 38, 33, 33, 33, 33, 33, 33, 33, 33, 39, 33, 33, 33, 33, 33, 33, 33, 33, 40, 41, 33, 42, 41, 33, 33, 33, 33, 42, 33, 43, 33, 33, 32, 34, 35, 34, 43, 37, 44, 33, 33, 45, 33, 33, 46, 47, 33, 46, 44, 45, 47]

def BS : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 22, 23, 24, 25, 26, 27, 28, 28, 29, 29, 29, 30, 30, 30, 31], [4, 5, 7, 8, 10, 10, 10, 11, 11, 11, 14, 14, 14, 15, 15, 15, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 21, 21, 21, 21, 21, 29, 29, 30, 30], [8, 15, 15, 15, 18, 18, 18, 18, 18], [10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 28, 29, 30], [10, 10, 11, 11, 14, 14, 15, 15, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 21, 21, 21, 21, 29, 30], [15, 15, 18, 18, 18, 18], [18, 18, 18, 20, 20, 20, 21, 21, 21], [18, 18, 18, 21, 21, 21], [18, 18, 18], [10, 11, 12, 13, 14, 15, 17, 17, 18, 18, 18, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 28, 29, 30, 32, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 35], [10, 11, 14, 15, 17, 17, 18, 18, 18, 18, 18, 21, 21, 21, 29, 30], [15, 18, 18, 18], [10, 11, 12, 13, 14, 15, 17, 17, 18, 18, 18, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 28, 29, 30], [18, 18, 20, 20, 21, 21], [18, 18, 21, 21], [18, 18], [18, 20, 21, 33, 33, 33, 34, 36, 37], [18, 21, 33, 37], [18], [18, 20, 21, 33, 36, 37], [18, 20, 21], [18, 21], [9, 10, 10, 11, 11, 12, 13, 14, 15, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 28, 29, 29, 30, 30, 31, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 38, 39], [10, 11, 14, 15, 17, 17, 18, 18, 18, 18, 18, 21, 21, 21, 29, 30, 33, 33, 33, 33, 33, 33, 33, 33], [15, 18, 18, 18, 33, 33], [16, 17, 17, 18, 18, 18, 19, 20, 21, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 39, 40, 41, 41, 42], [17, 18, 18, 21, 33, 33, 33, 33, 33, 33, 33, 41], [18, 33, 33], [17, 18, 18, 19, 20, 21, 33, 33, 33, 33, 41, 42], [17, 18, 18, 21, 33, 33, 33, 41], [18, 33], [17, 18, 18, 19, 20, 21, 33, 33, 33, 33, 33, 33, 33, 33, 34, 41, 42, 43], [12, 13, 19, 19, 20, 20, 20, 28, 32, 34, 34, 35], [], [20, 34, 36], [19, 20, 33, 34, 42, 43], [20, 21, 36, 37], [21, 37], [32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 35, 44, 45], [33, 33, 33, 33, 33, 33, 34, 43, 45], [33, 33, 33, 33, 33, 33, 34, 36, 37, 43, 46, 47], [33, 33, 37, 47], [33, 33, 36, 37, 46, 47], [34, 36, 43, 46], [32, 34, 34, 35, 44, 45], [34, 43, 45], [36, 37, 46, 47], [37, 47]]

def VT : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [81, 36, 9, 36, 24, 6, 9, 6, 3, 36, 16, 4, 24, 6, 4, 2, 9, 4, 1, 6, 3, 2, 54, 24, 6, 27, 12, 3, 12, 8, 2, 18, 12, 0, 3, 6, 4, 2, 18, 9, 12, 4, 6, 4, 6, 3, 4, 2], [793, 167, 14, 191, 89, 8, 18, 9, 3, 142, 55, 5, 118, 12, 6, 2, 15, 5, 1, 12, 6, 3, 257, 55, 5, 66, 12, 1, 27, 12, 1, 34, 87, 0, 10, 22, 11, 4, 33, 10, 19, 4, 12, 15, 33, 10, 12, 4], [2980, 377, 14, 530, 183, 8, 30, 12, 3, 433, 105, 5, 304, 20, 8, 2, 35, 8, 1, 25, 10, 4, 638, 105, 5, 98, 14, 1, 44, 14, 1, 69, 328, 0, 27, 55, 24, 7, 172, 35, 56, 8, 31, 48, 172, 35, 31, 8], [7927, 648, 14, 1109, 302, 8, 45, 15, 3, 1053, 168, 5, 616, 30, 10, 2, 73, 12, 1, 46, 15, 5, 1538, 168, 5, 231, 22, 1, 88, 22, 1, 163, 885, 0, 61, 141, 45, 11, 644, 110, 145, 15, 70, 130, 644, 110, 70, 15], [17929, 998, 14, 2034, 456, 8, 63, 18, 3, 2271, 252, 5, 1123, 42, 12, 2, 138, 17, 1, 77, 21, 6, 3461, 252, 5, 521, 34, 1, 165, 34, 1, 356, 2019, 0, 121, 322, 76, 16, 1902, 301, 332, 26, 141, 306, 1902, 301, 141, 26], [36845, 1457, 14, 3469, 659, 8, 84, 21, 3, 4493, 363, 5, 1910, 56, 14, 2, 241, 23, 1, 120, 28, 7, 7344, 363, 5, 1105, 51, 1, 290, 51, 1, 717, 4130, 0, 218, 666, 119, 22, 4786, 728, 686, 42, 259, 644, 4786, 728, 259, 42], [71061, 2059, 14, 5618, 924, 8, 108, 24, 3, 8320, 508, 5, 3088, 72, 16, 2, 395, 30, 1, 177, 36, 8, 14762, 508, 5, 2202, 74, 1, 481, 74, 1, 1343, 7812, 0, 365, 1269, 176, 29, 10746, 1590, 1304, 64, 442, 1240, 10746, 1590, 442, 64], [130767, 2840, 14, 8742, 1266, 8, 135, 27, 3, 14609, 695, 5, 4798, 90, 18, 2, 615, 38, 1, 250, 45, 9, 28237, 695, 5, 4143, 104, 1, 759, 104, 1, 2364, 13914, 0, 577, 2260, 249, 37, 22147, 3195, 2316, 93, 711, 2223, 22147, 3195, 711, 93], [231730, 3841, 14, 13167, 1702, 8, 165, 30, 3, 24543, 933, 5, 7215, 110, 20, 2, 918, 47, 1, 341, 55, 10, 51643, 933, 5, 7406, 142, 1, 1148, 142, 1, 3948, 23610, 0, 871, 3806, 340, 46, 42670, 5995, 3890, 130, 1090, 3760, 42670, 5995, 1090, 130], [397675, 5108, 14, 19292, 2251, 8, 198, 33, 3, 39710, 1232, 5, 10552, 132, 22, 2, 1323, 57, 1, 452, 66, 11, 90721, 1232, 5, 12656, 189, 1, 1675, 189, 1, 6306, 38478, 0, 1266, 6117, 451, 56, 77823, 10626, 6237, 176, 1606, 6061, 77823, 10626, 1606, 176], [663404, 6692, 14, 27597, 2934, 8, 234, 36, 3, 62191, 1603, 5, 15064, 156, 24, 2, 1851, 68, 1, 585, 78, 12, 153718, 1603, 5, 20790, 246, 1, 2370, 246, 1, 9697, 60588, 0, 1783, 9451, 584, 67, 135576, 17953, 9616, 232, 2289, 9384, 135576, 17953, 2289, 232], [1078800, 8649, 14, 38651, 3774, 8, 273, 39, 3, 94657, 2058, 5, 21052, 182, 26, 2, 2525, 80, 1, 742, 91, 13, 252164, 2058, 5, 32987, 314, 1, 3266, 314, 1, 14433, 92599, 0, 2445, 14119, 741, 79, 227134, 29120, 14339, 299, 3172, 14040, 227134, 29120, 3172, 299], [1713877, 11040, 14, 53120, 4796, 8, 315, 42, 3, 140475, 2610, 5, 28867, 210, 28, 2, 3370, 93, 1, 925, 105, 14, 401801, 2610, 5, 50763, 394, 1, 4399, 394, 1, 20884, 137865, 0, 3277, 20490, 924, 92, 367862, 45605, 20776, 378, 4291, 20398, 367862, 45605, 4291, 378], [2665051, 13931, 14, 71775, 6027, 8, 360, 45, 3, 203823, 3273, 5, 38914, 240, 30, 2, 4413, 107, 1, 1136, 120, 15, 623678, 3273, 5, 76031, 487, 1, 5808, 487, 1, 29483, 200550, 0, 4306, 28996, 1135, 106, 578376, 69280, 29360, 470, 5685, 28890, 578376, 69280, 5685, 470]]

def IL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80]

def AV : List ℕ := [0, 81, 793, 2980, 7927, 17929, 36845, 71061, 130767, 231730, 397675, 663404, 1078800, 1713877, 2665051, 4062821]

def LC : List (ℕ × ℕ) := [(1, 9), (36, 7), (126, 5), (84, 3), (9, 1)]

def RC : List (ℕ × ℕ) := [(9, 8), (84, 6), (126, 4), (36, 2), (1, 0)]

set_option maxRecDepth 100000 in
theorem h1_0 : (List.range' 0 16).all (c1 4 3 COc true [2] RL SI 163) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_1 : (List.range' 16 16).all (c1 4 3 COc true [2] RL SI 163) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_2 : (List.range' 32 16).all (c1 4 3 COc true [2] RL SI 163) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_3 : (List.range' 48 16).all (c1 4 3 COc true [2] RL SI 163) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_4 : (List.range' 64 16).all (c1 4 3 COc true [2] RL SI 163) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_5 : (List.range' 80 16).all (c1 4 3 COc true [2] RL SI 163) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_6 : (List.range' 96 16).all (c1 4 3 COc true [2] RL SI 163) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_7 : (List.range' 112 16).all (c1 4 3 COc true [2] RL SI 163) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_8 : (List.range' 128 16).all (c1 4 3 COc true [2] RL SI 163) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_9 : (List.range' 144 16).all (c1 4 3 COc true [2] RL SI 163) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1_10 : (List.range' 160 3).all (c1 4 3 COc true [2] RL SI 163) = true := by decide +kernel

theorem h1 : chk1 4 3 COc true [2] RL SI 163 = true :=
  chk1_of 4 3 COc true [2] RL SI 163 (all_split (c1 4 3 COc true [2] RL SI 163) 0 160 3 (all_split (c1 4 3 COc true [2] RL SI 163) 0 144 16 (all_split (c1 4 3 COc true [2] RL SI 163) 0 128 16 (all_split (c1 4 3 COc true [2] RL SI 163) 0 112 16 (all_split (c1 4 3 COc true [2] RL SI 163) 0 96 16 (all_split (c1 4 3 COc true [2] RL SI 163) 0 80 16 (all_split (c1 4 3 COc true [2] RL SI 163) 0 64 16 (all_split (c1 4 3 COc true [2] RL SI 163) 0 48 16 (all_split (c1 4 3 COc true [2] RL SI 163) 0 32 16 (all_split (c1 4 3 COc true [2] RL SI 163) 0 16 16 h1_0 h1_1) h1_2) h1_3) h1_4) h1_5) h1_6) h1_7) h1_8) h1_9) h1_10)

set_option maxRecDepth 100000 in
theorem h2_0 : (List.range' 0 32).all (c2 SI BL BS 48) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_1 : (List.range' 32 32).all (c2 SI BL BS 48) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_2 : (List.range' 64 32).all (c2 SI BL BS 48) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_3 : (List.range' 96 32).all (c2 SI BL BS 48) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_4 : (List.range' 128 32).all (c2 SI BL BS 48) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2_5 : (List.range' 160 3).all (c2 SI BL BS 48) = true := by decide +kernel

theorem h2 : chk2 SI BL BS 163 48 = true :=
  chk2_of SI BL BS 163 48 (all_split (c2 SI BL BS 48) 0 160 3 (all_split (c2 SI BL BS 48) 0 128 32 (all_split (c2 SI BL BS 48) 0 96 32 (all_split (c2 SI BL BS 48) 0 64 32 (all_split (c2 SI BL BS 48) 0 32 32 h2_0 h2_1) h2_2) h2_3) h2_4) h2_5)

set_option maxRecDepth 100000 in
theorem hV : chkV BS VT 48 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hI : chkI VT 48 LC RC 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h3 : chk3 4 3 COc RL 163 IL = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hJ : ∀ p ∈ LC ++ RC, 5 + p.2 ≤ 14 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hAV : ∀ N ≤ 14, (IL.map (fun t => gL (VT.getD N []) (gL BL t))).sum = gL AV (N + 1) := by decide +kernel

theorem hid (M : ℕ) : Lin LC (Ac 4 3 COc true [2]) (5 + M) = Lin RC (Ac 4 3 COc true [2]) (5 + M) :=
  A_ident 4 3 COc true [2] RL SI BL BS VT 163 48 14 h1 h2 hV LC RC 5 hI hJ IL h3 M

theorem hval (N : ℕ) (hN : N ≤ 14) : a (N + 1) = gL AV (N + 1) := by
  rw [a_eq, A_val 4 3 COc true [2] RL SI BL BS VT 163 48 14 h1 h2 hV IL h3 N hN, hAV N hN]

theorem v1 : a 1 = 81 := hval 0 (by decide)

theorem v2 : a 2 = 793 := hval 1 (by decide)

theorem v3 : a 3 = 2980 := hval 2 (by decide)

theorem v4 : a 4 = 7927 := hval 3 (by decide)

theorem v5 : a 5 = 17929 := hval 4 (by decide)

theorem v6 : a 6 = 36845 := hval 5 (by decide)

theorem v7 : a 7 = 71061 := hval 6 (by decide)

theorem v8 : a 8 = 130767 := hval 7 (by decide)

theorem v9 : a 9 = 231730 := hval 8 (by decide)

theorem v10 : a 10 = 397675 := hval 9 (by decide)

theorem v11 : a 11 = 663404 := hval 10 (by decide)

theorem v12 : a 12 = 1078800 := hval 11 (by decide)

theorem v13 : a 13 = 1713877 := hval 12 (by decide)

theorem v14 : a 14 = 2665051 := hval 13 (by decide)

theorem v15 : a 15 = 4062821 := hval 14 (by decide)

set_option maxHeartbeats 4000000 in
theorem recAbstract (f G : ℕ → ℕ) (ha : ∀ n, f (n+1) = G n)
    (hhid : ∀ M, Lin LC G (5 + M) = Lin RC G (5 + M)) (M : ℕ) :
  1 * f (M + 15) + 36 * f (M + 13) + 126 * f (M + 11) + 84 * f (M + 9) + 9 * f (M + 7) =
  9 * f (M + 14) + 84 * f (M + 12) + 126 * f (M + 10) + 36 * f (M + 8) + 1 * f (M + 6) := by
  have hh := hhid M
  simp only [LC, RC, Lin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hh
  rw [show M + 6 = (5 + M + 0) + 1 by omega, ha (5 + M + 0), show M + 7 = (5 + M + 1) + 1 by omega, ha (5 + M + 1), show M + 8 = (5 + M + 2) + 1 by omega, ha (5 + M + 2), show M + 9 = (5 + M + 3) + 1 by omega, ha (5 + M + 3), show M + 10 = (5 + M + 4) + 1 by omega, ha (5 + M + 4), show M + 11 = (5 + M + 5) + 1 by omega, ha (5 + M + 5), show M + 12 = (5 + M + 6) + 1 by omega, ha (5 + M + 6), show M + 13 = (5 + M + 7) + 1 by omega, ha (5 + M + 7), show M + 14 = (5 + M + 8) + 1 by omega, ha (5 + M + 8), show M + 15 = (5 + M + 9) + 1 by omega, ha (5 + M + 9)]
  simp only [Nat.add_zero] at hh ⊢
  omega

theorem recA (M : ℕ) :
  1 * a (M + 15) + 36 * a (M + 13) + 126 * a (M + 11) + 84 * a (M + 9) + 9 * a (M + 7) =
  9 * a (M + 14) + 84 * a (M + 12) + 126 * a (M + 10) + 36 * a (M + 8) + 1 * a (M + 6) :=
  recAbstract a (Ac 4 3 COc true [2]) a_eq hid M

theorem recurrence (n : ℕ) (hn : 13 < n) : (a n : ℤ) = 9 * (a (n - 1) : ℤ) - 36 * (a (n - 2) : ℤ) + 84 * (a (n - 3) : ℤ) - 126 * (a (n - 4) : ℤ) + 126 * (a (n - 5) : ℤ) - 84 * (a (n - 6) : ℤ) + 36 * (a (n - 7) : ℤ) - 9 * (a (n - 8) : ℤ) + (a (n - 9) : ℤ) := by
  by_cases hb : 15 ≤ n
  · obtain ⟨M, rfl⟩ : ∃ M, n = M + 15 := ⟨n - 15, by omega⟩
    have hh := recA M
    simp only [show M + 15 - 1 = M + 14 by omega, show M + 15 - 2 = M + 13 by omega, show M + 15 - 3 = M + 12 by omega, show M + 15 - 4 = M + 11 by omega, show M + 15 - 5 = M + 10 by omega, show M + 15 - 6 = M + 9 by omega, show M + 15 - 7 = M + 8 by omega, show M + 15 - 8 = M + 7 by omega, show M + 15 - 9 = M + 6 by omega]
    omega
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]

theorem recQ (n : ℕ) (hn : 13 < n) : (a n : ℚ) = 9 * (a (n - 1) : ℚ) - 36 * (a (n - 2) : ℚ) + 84 * (a (n - 3) : ℚ) - 126 * (a (n - 4) : ℚ) + 126 * (a (n - 5) : ℚ) - 84 * (a (n - 6) : ℚ) + 36 * (a (n - 7) : ℚ) - 9 * (a (n - 8) : ℚ) + (a (n - 9) : ℚ) := by
  exact_mod_cast recurrence n hn

theorem closed_form (n : ℕ) (hn : 4 < n) : (a n : ℚ) = (-17 / 1) * (n : ℚ) ^ 0 + (-6649 / 30) * (n : ℚ) ^ 1 + (2719 / 16) * (n : ℚ) ^ 2 + (4247 / 90) * (n : ℚ) ^ 3 + (18649 / 2880) * (n : ℚ) ^ 4 + (169 / 180) * (n : ℚ) ^ 5 + (25 / 288) * (n : ℚ) ^ 6 + (1 / 180) * (n : ℚ) ^ 7 + (1 / 2880) * (n : ℚ) ^ 8 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hsmall : n < 14
    · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
    · rw [recQ n (by omega)]
      rw [ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega), ih (n - 3) (by omega) (by omega), ih (n - 4) (by omega) (by omega), ih (n - 5) (by omega) (by omega), ih (n - 6) (by omega) (by omega), ih (n - 7) (by omega) (by omega), ih (n - 8) (by omega) (by omega), ih (n - 9) (by omega) (by omega)]
      simp (disch := omega) only [Nat.cast_sub, Nat.cast_ofNat, Nat.cast_one]
      ring

theorem gf : PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * (1 - X) ^ 9 = 81 + 64 * X - 1241 * X ^ 2 + 2851 * X ^ 3 - 2540 * X ^ 4 + 248 * X ^ 5 + 1398 * X ^ 6 - 1380 * X ^ 7 + 796 * X ^ 8 - 347 * X ^ 9 + 88 * X ^ 10 - 1 * X ^ 11 - 3 * X ^ 12 := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => (a (n + 1) : ℚ)) with hF
  have hm : F * (1 - X) ^ 9 = F - C (9 : ℚ) * (X ^ 1 * F) + C (36 : ℚ) * (X ^ 2 * F) - C (84 : ℚ) * (X ^ 3 * F) + C (126 : ℚ) * (X ^ 4 * F) - C (126 : ℚ) * (X ^ 5 * F) + C (84 : ℚ) * (X ^ 6 * F) - C (36 : ℚ) * (X ^ 7 * F) + C (9 : ℚ) * (X ^ 8 * F) - (X ^ 9 * F) := by
    (try simp only [map_one, map_ofNat]); ring
  have hp : (81 + 64 * X - 1241 * X ^ 2 + 2851 * X ^ 3 - 2540 * X ^ 4 + 248 * X ^ 5 + 1398 * X ^ 6 - 1380 * X ^ 7 + 796 * X ^ 8 - 347 * X ^ 9 + 88 * X ^ 10 - 1 * X ^ 11 - 3 * X ^ 12 : PowerSeries ℚ) = C (81 : ℚ) + C (64 : ℚ) * X ^ 1 - C (1241 : ℚ) * X ^ 2 + C (2851 : ℚ) * X ^ 3 - C (2540 : ℚ) * X ^ 4 + C (248 : ℚ) * X ^ 5 + C (1398 : ℚ) * X ^ 6 - C (1380 : ℚ) * X ^ 7 + C (796 : ℚ) * X ^ 8 - C (347 : ℚ) * X ^ 9 + C (88 : ℚ) * X ^ 10 - C (1 : ℚ) * X ^ 11 - C (3 : ℚ) * X ^ 12 := by
    (try simp only [map_one, map_ofNat]); ring
  rw [hm, hp]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_C, coeff_X_pow, hF, coeff_mk]
  by_cases hn : n < 13
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
  · simp (disch := omega) only [if_pos, if_neg, mul_zero, sub_zero, add_zero, mul_one]
    have hr := recQ (n+1) (by omega)
    simp only [show n + 1 - 1 = (n - 1) + 1 by omega, show n + 1 - 2 = (n - 2) + 1 by omega, show n + 1 - 3 = (n - 3) + 1 by omega, show n + 1 - 4 = (n - 4) + 1 by omega, show n + 1 - 5 = (n - 5) + 1 by omega, show n + 1 - 6 = (n - 6) + 1 by omega, show n + 1 - 7 = (n - 7) + 1 by omega, show n + 1 - 8 = (n - 8) + 1 by omega, show n + 1 - 9 = (n - 9) + 1 by omega] at hr
    linarith

end FourRows


namespace FourRows
open OMA.S_oeis_a224002 PowerSeries

theorem edgesIff {n : ℕ} (x : Fin n → Fin 4 → Fin 3) :
    RowsDiagsNondecreasing x ↔ EdgesIncrease x := by
  constructor
  · intro h a b hab i j hij
    rcases hij with he | he
    · have e : i = j := Fin.ext he
      subst j
      exact (h a b hab).1 i
    · exact (h a b hab).2 i j he.symm
  · intro h a b hab
    exact ⟨fun i => h a b hab i i (Or.inl rfl),
      fun i j e => h a b hab i j (Or.inr e.symm)⟩

theorem antiIff {n : ℕ} (x : Fin n → Fin 4 → Fin 3) :
    AntidiagonalsUnimodal x ↔ AntiUnimodal x := by
  classical
  constructor
  · intro h a b c i j k hab hbc d1 d2 hval
    obtain ⟨m, hm⟩ := h (c.val + k.val)
    by_cases hmB : b.val ≤ m
    · have hle := (hm a b i j (by omega) (by omega) hab.le).1 hmB
      exact (not_lt_of_ge hle) hval.1
    · have hle := (hm b c j k (by omega) (by omega) hbc.le).2 (by omega)
      exact (not_lt_of_ge hle) hval.2
  · intro nv d
    let D := (Finset.univ : Finset (Fin n × Fin 4)).filter
      (fun z => z.2.val + z.1.val = d)
    have memD (a : Fin n) (i : Fin 4) : (a,i) ∈ D ↔ i.val + a.val = d := by simp [D]
    by_cases hD : D.Nonempty
    · obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image D
        (fun z : Fin n × Fin 4 => (x z.1 z.2).val) hD
      rcases z with ⟨p,k⟩
      have dk := (memD p k).1 hz
      refine ⟨p.val, ?_⟩
      intro a b i j da db hab
      have maxA : (x a i).val ≤ (x p k).val := hmax (a,i) ((memD a i).2 da)
      have maxB : (x b j).val ≤ (x p k).val := hmax (b,j) ((memD b j).2 db)
      by_cases same : a.val = b.val
      · have e : a = b := Fin.ext same
        have ei : i = j := Fin.ext (by omega)
        subst b; subst j
        exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
      have ltAB : a < b := Fin.mk_lt_mk.mpr (by omega)
      constructor
      · intro bm
        by_cases eqp : b.val = p.val
        · have eb : b = p := Fin.ext eqp
          have e : j = k := Fin.ext (by omega)
          subst b; subst j
          exact Fin.le_iff_val_le_val.mpr maxA
        · have ltBP : b < p := Fin.mk_lt_mk.mpr (by omega)
          have hv := nv a b p i j k ltAB ltBP (by omega) (by omega)
          exact le_of_not_gt (fun bad => hv ⟨bad,lt_of_lt_of_le bad (Fin.le_iff_val_le_val.mpr maxA)⟩)
      · intro ma
        by_cases eqp : a.val = p.val
        · have ea : a = p := Fin.ext eqp
          have e : i = k := Fin.ext (by omega)
          subst a; subst i
          exact Fin.le_iff_val_le_val.mpr maxB
        · have ltPA : p < a := Fin.mk_lt_mk.mpr (by omega)
          have hv := nv p a b k i j ltPA ltAB (by omega) (by omega)
          exact le_of_not_gt (fun bad => hv ⟨lt_of_lt_of_le bad (Fin.le_iff_val_le_val.mpr maxB),bad⟩)
    · refine ⟨0, ?_⟩
      intro a b i j da
      exact False.elim (hD ⟨(a,i),(memD a i).2 da⟩)

open Classical in
theorem countsIff (n : ℕ) : OMA.S_oeis_a224002.a n = FourRows.a n := by
  unfold OMA.S_oeis_a224002.a FourRows.a
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun x => (edgesIff x).and (antiIff x))

theorem gfInt : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (FourRows.a n : ℤ)) * (1-X)^9 = X * (81 + 64 * X - 1241 * X ^ 2 + 2851 * X ^ 3 - 2540 * X ^ 4 + 248 * X ^ 5 + 1398 * X ^ 6 - 1380 * X ^ 7 + 796 * X ^ 8 - 347 * X ^ 9 + 88 * X ^ 10 - X ^ 11 - 3 * X ^ 12) := by
  set F : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (FourRows.a n : ℤ)) with hF
  have hm : F * (1-X)^9 = F - C (9 : ℤ) * (X ^ 1 * F) + C (36 : ℤ) * (X ^ 2 * F) - C (84 : ℤ) * (X ^ 3 * F) + C (126 : ℤ) * (X ^ 4 * F) - C (126 : ℤ) * (X ^ 5 * F) + C (84 : ℤ) * (X ^ 6 * F) - C (36 : ℤ) * (X ^ 7 * F) + C (9 : ℤ) * (X ^ 8 * F) - (X ^ 9 * F) := by
    (try simp only [map_one, map_ofNat]); ring
  have hp : (X * (81 + 64 * X - 1241 * X ^ 2 + 2851 * X ^ 3 - 2540 * X ^ 4 + 248 * X ^ 5 + 1398 * X ^ 6 - 1380 * X ^ 7 + 796 * X ^ 8 - 347 * X ^ 9 + 88 * X ^ 10 - X ^ 11 - 3 * X ^ 12) : PowerSeries ℤ) = C (81 : ℤ) * X ^ 1 + C (64 : ℤ) * X ^ 2 - C (1241 : ℤ) * X ^ 3 + C (2851 : ℤ) * X ^ 4 - C (2540 : ℤ) * X ^ 5 + C (248 : ℤ) * X ^ 6 + C (1398 : ℤ) * X ^ 7 - C (1380 : ℤ) * X ^ 8 + C (796 : ℤ) * X ^ 9 - C (347 : ℤ) * X ^ 10 + C (88 : ℤ) * X ^ 11 - X ^ 12 - C (3 : ℤ) * X ^ 13 := by
    (try simp only [map_one, map_ofNat]); ring
  rw [hm,hp]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, hF, coeff_mk]
  by_cases hn : n < 14
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14]
  · simp (disch := omega) only [if_pos, if_neg, mul_zero, sub_zero, add_zero, mul_one]
    have h := recurrence n (by omega)
    linarith

end FourRows


namespace OMA.S_oeis_a224002
open PowerSeries

theorem solution :
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * (1 - X) ^ 9 =
      X * (81 + 64 * X - 1241 * X ^ 2 + 2851 * X ^ 3 - 2540 * X ^ 4 + 248 * X ^ 5 + 1398 * X ^ 6
        - 1380 * X ^ 7 + 796 * X ^ 8 - 347 * X ^ 9 + 88 * X ^ 10 - X ^ 11 - 3 * X ^ 12)) ∧
    (∀ n : ℕ, 13 < n → (a n : ℤ) = 9 * (a (n - 1) : ℤ) - 36 * (a (n - 2) : ℤ) + 84 * (a (n - 3) : ℤ)
      - 126 * (a (n - 4) : ℤ) + 126 * (a (n - 5) : ℤ) - 84 * (a (n - 6) : ℤ) + 36 * (a (n - 7) : ℤ)
      - 9 * (a (n - 8) : ℤ) + (a (n - 9) : ℤ)) := by
  simp only [FourRows.countsIff]
  exact ⟨FourRows.gfInt, FourRows.recurrence⟩

end OMA.S_oeis_a224002

#print axioms OMA.S_oeis_a224002.solution
