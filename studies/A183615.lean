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

end OMA.S_oeis_a183615

namespace FiveColor
open OMA.S_oeis_a183615 PowerSeries

def eqEnd (r : Row) : Bool := decide (r.1 = r.2.2 ∧ r.1 ≠ r.2.1)
def allDiff (r : Row) : Bool := decide (r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2)
def num (l : List Row) (p : Row → Bool) : ℕ := (l.filter p).length
def val (r : Row) (u v : ℕ) := (if eqEnd r then u else 0) + (if allDiff r then v else 0)

theorem weighted (l : List Row) (u v : ℕ) :
    (l.map (fun r => val r u v)).sum = num l eqEnd * u + num l allDiff * v := by
  induction l with
  | nil => simp [num]
  | cons r l ih =>
    cases h : eqEnd r <;> cases j : allDiff r <;>
      simp [val, num, List.filter_cons, h, j, Nat.succ_mul] at ih ⊢ <;> omega

set_option maxHeartbeats 4000000 in
theorem table : ∀ r : Row, (num (next r) eqEnd = val r 6 2) ∧
    (num (next r) allDiff = val r 6 6) ∧ ((next r).length = val r 12 8) := by
  decide +kernel

theorem initial : num rows eqEnd = 20 ∧ num rows allDiff = 60 := by decide +kernel

def uv : ℕ → ℕ × ℕ
  | 0 => (12, 8)
  | n+1 => (6*(uv n).1 + 6*(uv n).2, 2*(uv n).1+6*(uv n).2)

theorem ways_eq (m : ℕ) : ∀ r, ways (m+1) r = val r (uv m).1 (uv m).2 := by
  induction m with
  | zero =>
    intro r
    simpa [ways, uv] using (table r).2.2
  | succ m ih =>
    intro r
    change ((next r).map (ways (m+1))).sum = _
    rw [show ways (m+1) = (fun s => val s (uv m).1 (uv m).2) from funext ih,
      weighted, (table r).1, (table r).2.1]
    cases h : eqEnd r <;> cases j : allDiff r <;> simp [uv, val, h, j] <;> ring

def total (s : ℕ × ℕ) : ℚ := (20*(s.1 : ℚ) + 60*(s.2 : ℚ))/120

theorem count_eq (n : ℕ) : count n = total (uv n) := by
  unfold count
  rw [funext (ways_eq n), weighted, initial.1, initial.2]
  push_cast
  rfl

theorem count_rec (n : ℕ) : count (n+2) = 12*count (n+1)-24*count n := by
  simp only [count_eq, uv, total, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem c0 : count 0 = 6 := by rw [count_eq]; norm_num [total, uv]
theorem c1 : count 1 = 56 := by rw [count_eq]; norm_num [total, uv]

theorem tail_eq (n k : ℕ) : tailCoeff n k = (2 : ℚ)^n * (1 + 2^(k+n)) := by
  induction n generalizing k with
  | zero => simp [tailCoeff]
  | succ n ih =>
    rw [tailCoeff, ih, pow_succ, show k+1+n = k+(n+1) by omega]
    ring

theorem tail_rec (n : ℕ) : tailCoeff (n+2) 0 =
    6*tailCoeff (n+1) 0-8*tailCoeff n 0 := by
  simp only [tail_eq, Nat.zero_add, pow_succ]
  ring

def F : PowerSeries ℚ := PowerSeries.mk count
def G : PowerSeries ℚ := PowerSeries.mk (fun n => tailCoeff n 0)

theorem quad (f : ℕ → ℚ) (a b u v : ℚ) (h0 : f 0 = u) (h1 : f 1 = a*u+v)
    (h : ∀ n, f (n+2) = a*f (n+1)-b*f n) :
    (1-C a*X+C b*X^2)*PowerSeries.mk f = C u+C v*X := by
  set S : PowerSeries ℚ := PowerSeries.mk f with hs
  rw [show (1-C a*X+C b*X^2)*S = S - C a*(X^1*S) + C b*(X^2*S) by ring,
      show C u+C v*X = C u+C v*X^1 by ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_C, coeff_X_pow, hs, coeff_mk]
  cases n with
  | zero => simp [h0]
  | succ n =>
    cases n with
    | zero => simp [h1, h0]
    | succ n =>
      simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, zero_add]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_sub_cancel_right] at *
      have hn := h n
      convert_to f (n+2) - a*f (n+1) + b*f n = 0
      · congr 2 <;> congr 1 <;> omega
      linarith

theorem f_eq : (1-12*X+24*X^2)*F = (6-16*X : PowerSeries ℚ) := by
  have h := quad count 12 24 6 (-16) c0 (by rw [c1]; norm_num) count_rec
  simpa [F, map_ofNat, sub_eq_add_neg] using h

theorem g_eq : (1-6*X+8*X^2)*G = (2-6*X : PowerSeries ℚ) := by
  have h := quad (fun n => tailCoeff n 0) 6 8 2 (-6)
    (by norm_num [tailCoeff]) (by norm_num [tailCoeff]) tail_rec
  simpa [G, map_ofNat, sub_eq_add_neg] using h

theorem finish : (1+X*F)*(3-G) = (1 : PowerSeries ℚ) := by
  have hd : (1-6*X+8*X^2 : PowerSeries ℚ) ≠ 0 := by
    intro he
    have hh := congrArg (PowerSeries.constantCoeff (R := ℚ)) he
    norm_num at hh
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_right hd
  linear_combination X*f_eq - (1+X*F)*g_eq
end FiveColor


namespace OMA.S_oeis_a183615
open PowerSeries in
theorem solution :
    (1 + X * PowerSeries.mk count) *
      (3 - PowerSeries.mk (fun n => tailCoeff n 0)) = (1 : PowerSeries ℚ) := FiveColor.finish
end OMA.S_oeis_a183615

#print axioms OMA.S_oeis_a183615.solution
