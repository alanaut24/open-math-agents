import Mathlib

/-!
# OEIS A183615. Five-color arrays with four distinct entries in each square

Source: https://oeis.org/A183615 (OEIS Foundation, CC BY-SA 4.0).
Array counts by R. H. Hardin. Continued fraction proposed by Sergei N.
Gladkovskii on July 21, 2013. Formalization by @alanaut24 with Codex.

The first coefficient counts two-row, three-column arrays divided by 120.
A row triple records its entries from left to right. Summing over compatible
successor rows counts each array exactly once.

The offset-one entry displays a generating function with constant term 6,
so its coefficient at degree m is the count at index m+1. The continued
fraction tail satisfies G(k) = 1 + 2^k/(1-2x/(2x+2^k/G(k+1))).
Clearing the inner denominators gives G(k) = 1+2^k+2x G(k+1).
All these divisions have nonzero constant denominators. This determines
each coefficient by recursion on degree, as in tailCoeff below. The
outer identity F = 1/(x*(3-G(0))) - 1/x is stated with denominators cleared.
-/

namespace OMA.S_oeis_a183615

abbrev Row := Fin 5 × Fin 5 × Fin 5

def rows : List Row := (List.finRange 5).flatMap fun a =>
  (List.finRange 5).flatMap fun b => (List.finRange 5).map fun c => (a,b,c)

def distinctSquare (a b c d : Fin 5) : Bool :=
  decide (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)

def next (r : Row) : List Row := rows.filter fun s =>
  distinctSquare r.1 r.2.1 s.1 s.2.1 &&
  distinctSquare r.2.1 r.2.2 s.2.1 s.2.2

def ways : ℕ → Row → ℕ
  | 0, _ => 1
  | n+1, r => ((next r).map (ways n)).sum

def count (m : ℕ) : ℚ := (((rows.map (ways (m+1))).sum : ℕ) : ℚ) / 120

def tailCoeff : ℕ → ℕ → ℚ
  | 0, k => 1 + 2^k
  | n+1, k => 2 * tailCoeff n (k+1)

open PowerSeries in
theorem main :
    (1 + X * PowerSeries.mk count) *
      (3 - PowerSeries.mk (fun n => tailCoeff n 0)) = (1 : PowerSeries ℚ) := by
  sorry

end OMA.S_oeis_a183615
