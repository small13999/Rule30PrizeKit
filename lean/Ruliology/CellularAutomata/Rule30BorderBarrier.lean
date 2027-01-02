module

public import Ruliology.CellularAutomata.Rule30LightSpeedEntropy
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

/-!
# Rule 30: a floor for how often two right halves agree left of the center

Two rows of rule 30 share their left half (cells `p < 0`) and have different right halves. At
time `t` their rows may still agree at every cell left of the center. This module counts the pairs
of right halves for which they do, and bounds that count from below by the number of readings at
light speed of `Rule30LightSpeedEntropy`.

Row `t` at the cells `p < 0` reads only the first `t` cells of the right half (`evol_eq_withRight`).
So right halves are words of length `t`, with `4 ^ t` ordered pairs, and `agreeing l t t` of these
have equal rows `t` at every `p < 0` (`rowWord_eq_iff`).

* `barrier`: for every left half `l` and every list `R` of all readings of the right diagonals
  through `0` and `1` over `(t + 1) / 2` steps, `4 ^ t ≤ agreeing l t t * R.length`. So the share
  of agreeing pairs is at least one over the number of these readings.
* `agreeing_floor`: with `pairReading_count`, the share at `t = 2 (n + 6)` is at least
  `(100 / 199) ^ n / 439`, beside every left half.
* `readings_grow_of_decay`: if for every `t` some left half (it may depend on `t`) has at most the
  share `C (p / q) ^ t` of agreeing pairs, then every list of all `n`-step pair readings has at
  least `(q / p) ^ (2 n) / C` entries.

**Proof.** With the left half fixed, the cells left of the right diagonal through `0` are driven
by that diagonal and its right neighbor, and a reading after time `(t - 1) / 2` comes too late to
reach a cell `p < 0` by time `t` (`left_of_readings`). So equal readings give equal rows, and by
Cauchy–Schwarz (`sq_length_le`) at least a share `1 / R.length` of the pairs has equal readings.

**What it is for.** In simulations over fair left halves the share of agreeing pairs falls
exponentially. By `readings_grow_of_decay`, a proof of that, even beside one left half, would make
the number of pair readings grow exponentially. By `Rule30LightSpeedEntropy` this growth rate is
the entropy of rule 30 at light speed (not formalized there or here), and whether it is positive is
open; `Rule30LightSpeedQuadraticLowerBound` has a quadratic lower bound. The hypothesis is not
proved, the converse is not claimed, and nothing here concerns the right half of the single black
cell or decides a prize problem.

**Related.** `Rule30LightSpeedMaskEngine.pair_diag_forward_and_backward_reconstruction_and_covers`
rebuilds row `d` left of the diagonal from `d` readings beside the white left half. Here the left
half is arbitrary, and up to the center half as many readings are enough.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BorderBarrier

open Rule30Jen Rule30Realization Rule30DiagonalWords Rule30LightSpeedEntropy
open Rule30ZeroBoundaryBarriers (evol_local_le)

/-! ### Counting pairs with equal labels -/

/-- The number of ordered pairs of entries of `W` with the same label `f`. -/
def samePairs {α β : Type} [DecidableEq β] (f : α → β) (W : List α) : Nat :=
  (W.map fun a => W.countP fun b => f b = f a).sum

theorem samePairs_mono {α β γ : Type} [DecidableEq β] [DecidableEq γ] (f : α → β) (g : α → γ)
    (W : List α) (h : ∀ a b, g b = g a → f b = f a) : samePairs g W ≤ samePairs f W :=
  sum_map_le _ _ _ fun a _ => List.countP_mono_left fun b _ hb => by
    simpa using h a b (by simpa using hb)

/-- Entries labelled `c` and the others count separately. -/
theorem samePairs_split {α β : Type} [DecidableEq β] (f : α → β) (c : β) (W : List α) :
    samePairs f W = (W.countP fun a => f a = c) * (W.countP fun a => f a = c) +
      samePairs f (W.filter fun a => !decide (f a = c)) := by
  have hp := List.filter_append_perm (fun a => decide (f a = c)) W
  have h1 : samePairs f W = ((W.filter fun a => decide (f a = c)).map fun a =>
      W.countP fun b => f b = f a).sum +
      ((W.filter fun a => !decide (f a = c)).map fun a => W.countP fun b => f b = f a).sum := by
    rw [← List.sum_append_nat, ← List.map_append]
    exact ((hp.map _).sum_nat).symm
  rw [h1]
  congr 1
  · rw [List.map_congr_left (g := fun _ => W.countP fun a => f a = c)]
    · rw [List.map_const', List.sum_replicate_nat, List.countP_eq_length_filter]
    · intro a ha
      have : f a = c := by simpa using (List.mem_filter.1 ha).2
      simp only [this]
  · refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    have : f a ≠ c := by simpa using (List.mem_filter.1 ha).2
    rw [List.countP_filter]
    refine List.countP_congr fun b _ => ?_
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun e => ⟨e, e ▸ this⟩, fun e => e.1⟩

theorem sq_add_le {a b S n : Nat} (h : b * b ≤ S * n) :
    (a + b) * (a + b) ≤ (a * a + S) * (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : b = 0 := by
      rcases Nat.mul_eq_zero.1 (Nat.le_zero.1 h) with e | e <;> exact e
    simp
  · have h2 : 2 * (n * a) * b ≤ n * a * (n * a) + b * b := by
      rcases Nat.le_total (n * a) b with e | e <;> obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le e <;>
        rw [e] <;> grind
    have h3 := Nat.mul_le_mul_left n h
    have e1 : n * ((a + b) * (a + b)) = n * (a * a) + 2 * (n * a) * b + n * (b * b) := by grind
    have e2 : n * ((a * a + S) * (n + 1)) =
        n * a * (n * a) + n * (a * a) + n * (S * n) + S * n := by grind
    exact Nat.le_of_mul_le_mul_left (c := n) (by omega) hn

/-- **Cauchy–Schwarz**: with labels from a list of length `n`, a share `1 / n` or more of the pairs
has equal labels. -/
theorem sq_length_le {α β : Type} [DecidableEq β] (f : α → β) : ∀ (R : List β) (W : List α),
    (∀ a ∈ W, f a ∈ R) → W.length * W.length ≤ samePairs f W * R.length
  | [], W, h => by
    cases W with
    | nil => simp
    | cons a W => exact absurd (h a (by simp)) (by simp)
  | c :: R, W, h => by
    have ih := sq_length_le f R (W.filter fun a => !decide (f a = c)) fun a ha => by
      have hm := List.mem_filter.1 ha
      have hc : f a ≠ c := by simpa using hm.2
      exact (List.mem_cons.1 (h a hm.1)).resolve_left hc
    have hl := List.length_eq_countP_add_countP (fun a => decide (f a = c)) (l := W)
    rw [samePairs_split f c W, hl]
    rw [← List.countP_eq_length_filter] at ih
    simp only [Bool.not_eq_true, Bool.decide_eq_false, List.length_cons] at ih ⊢
    generalize W.countP (fun a => decide (f a = c)) = a at *
    generalize W.countP (fun a => !decide (f a = c)) = b at *
    generalize samePairs f _ = S at *
    generalize R.length = n at *
    exact sq_add_le ih

/-! ### One left half, many right halves -/

/-- The row with the left half `l` (cells `p < 0`) and the right half `r`, white after `r`. -/
def withRight (l : Int → Bool) (r : List Bool) (p : Int) : Bool :=
  if p < 0 then l p else r.getD p.toNat false

/-- Row `t` from the left half `l` and the right half `r`, at the `k` cells `-t, …, k - t - 1`. -/
def rowWord (l : Int → Bool) (t k : Nat) (r : List Bool) : List Bool :=
  (List.range k).map fun j : Nat => evol (withRight l r) t ((j : Int) - t)

/-- The number of ordered pairs of right halves of length `k` whose rows `t` agree at every cell
`i < k - t` (`rowWord_eq_iff`). For `k = t` this is: at every cell left of the center. -/
def agreeing (l : Int → Bool) (t k : Nat) : Nat := samePairs (rowWord l t k) (allLists k)

theorem evol_congr_left {x y : Int → Bool} {b : Int} (h : ∀ p, p < b → x p = y p) (t : Nat)
    (i : Int) (hi : i + t < b) : evol x t i = evol y t i := by
  have := evol_local_le (x := y) (x' := x) (d := 0) (b := b - 1)
    (fun p hp => by rw [Int.add_zero]; exact h p (by omega)) t i (by omega)
  rwa [Int.add_zero] at this

/-- Equal row words mean agreement at **every** cell left of `k - t`. -/
theorem rowWord_eq_iff (l : Int → Bool) (t k : Nat) (r r' : List Bool) :
    rowWord l t k r = rowWord l t k r' ↔
      ∀ i : Int, i < (k : Int) - t → evol (withRight l r) t i = evol (withRight l r') t i := by
  simp only [rowWord, List.map_inj_left, List.mem_range]
  refine ⟨fun h i hi => ?_, fun h j hj => h _ (by omega)⟩
  by_cases h0 : i + t < 0
  · exact evol_congr_left (b := 0) (fun p hp => by simp [withRight, hp]) t i h0
  · have := h (i + t).toNat (by omega)
    rwa [show (((i + t).toNat : Nat) : Int) - t = i by omega] at this

/-- Length `k` is long enough: at the cells `i < k - t`, row `t` of any row `x` is that of its left
half and the first `k` cells of its right half. -/
theorem evol_eq_withRight (x : Int → Bool) (t k : Nat) (i : Int) (hi : i < (k : Int) - t) :
    evol x t i = evol (withRight x ((List.range k).map fun n : Nat => x n)) t i := by
  refine evol_congr_left (b := k) (fun p hp => ?_) t i (by omega)
  unfold withRight
  split
  · rfl
  · have : p.toNat < k := by omega
    simp [List.getD_eq_getElem?_getD, this, show ((p.toNat : Nat) : Int) = p by omega]

/-! ### The barrier -/

/-- Two rows with the same left half and the same readings of the right diagonals through `0` and
`1` at the times `s < (t + 1) / 2` agree at time `t` left of the center. -/
theorem left_of_readings {x y : Int → Bool} (t : Nat) (h0 : ∀ i : Int, i < 0 → x i = y i)
    (hr : ∀ s, 2 * s + 1 ≤ t → diag x 0 s = diag y 0 s ∧ diag x 1 s = diag y 1 s) :
    ∀ i : Int, i < 0 → evol x t i = evol y t i := by
  have key : ∀ s : Nat, ∀ i : Int, i < s → i + s < t → evol x s i = evol y s i := by
    intro s
    induction s with
    | zero => exact fun i hi _ => h0 i (by omega)
    | succ s ih =>
      intro i hi hit
      have cell : ∀ j : Int, j ≤ s + 1 → j + s < t → evol x s j = evol y s j := by
        intro j hj hjt
        by_cases h1 : j < s
        · exact ih j h1 hjt
        · have := hr s (by omega)
          rcases (by omega : j = 0 + s ∨ j = 1 + s) with rfl | rfl
          · exact this.1
          · exact this.2
      show rule _ _ _ = rule _ _ _
      rw [cell (i - 1) (by omega) (by omega), cell i (by omega) (by omega),
        cell (i + 1) (by omega) (by omega)]
  intro i hi
  exact t.eq_zero_or_pos.elim (fun h => h ▸ h0 i hi) fun _ => key t i (by omega) (by omega)

theorem diag_of_pairReading {x y : Int → Bool} {p : Int} : ∀ {L s : Nat},
    pairReading x p s L = pairReading y p s L → ∀ u, u < L →
      diag x p (s + u) = diag y p (s + u) ∧ diag x (p + 1) (s + u) = diag y (p + 1) (s + u)
  | 0, _, _ => fun u hu => by omega
  | L + 1, s, h => fun u hu => by
    rw [pairReading_succ, pairReading_succ, List.cons.injEq, Prod.mk.injEq] at h
    match u with
    | 0 => exact h.1
    | u + 1 => rw [Nat.add_comm u 1, ← Nat.add_assoc]; exact diag_of_pairReading h.2 u (by omega)

/-- **The barrier.** For every left half `l` and every list `R` that contains the readings of the
right diagonals through `0` and `1` over `(t + 1) / 2` steps beside `l`, at least a share
`1 / R.length` of the `4 ^ t` pairs of right halves has rows `t` that agree left of the center. -/
theorem barrier (l : Int → Bool) (t : Nat) (R : List (List (Bool × Bool)))
    (hR : ∀ r, pairReading (withRight l r) 0 0 ((t + 1) / 2) ∈ R) :
    4 ^ t ≤ agreeing l t t * R.length := by
  have h1 := sq_length_le (fun r => pairReading (withRight l r) 0 0 ((t + 1) / 2)) R (allLists t)
    fun r _ => hR r
  rw [length_allLists, ← Nat.mul_pow] at h1
  refine Nat.le_trans h1 (Nat.mul_le_mul_right _ (samePairs_mono _ _ _ fun r r' h => ?_))
  rw [rowWord_eq_iff]
  intro i hi
  refine left_of_readings t (fun p hp => by simp [withRight, hp]) (fun s hs => ?_) i (by omega)
  have := diag_of_pairReading h s (by omega)
  rwa [Nat.zero_add, Int.zero_add] at this

/-- **What exponential decay would give.** If for every `t` some left half has at most the share
`C (p / q) ^ t` of agreeing pairs, every list of all `n`-step pair readings has length at least
`(q² / p²) ^ n / C`. For `p < q` that is exponential growth. -/
theorem readings_grow_of_decay {C p q : Nat}
    (h : ∀ t, ∃ l, agreeing l t t * q ^ t ≤ C * p ^ t * 4 ^ t) (n : Nat)
    (R : List (List (Bool × Bool))) (hR : ∀ x a s, pairReading x a s n ∈ R) :
    (q ^ 2) ^ n ≤ C * (p ^ 2) ^ n * R.length := by
  obtain ⟨l, hl⟩ := h (2 * n)
  have hb := barrier l (2 * n) R fun r => by
    rw [show (2 * n + 1) / 2 = n by omega]; exact hR _ _ _
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  refine Nat.le_of_mul_le_mul_left (c := 4 ^ (2 * n)) ?_ (Nat.pow_pos (by decide))
  calc 4 ^ (2 * n) * q ^ (2 * n)
      ≤ agreeing l (2 * n) (2 * n) * R.length * q ^ (2 * n) := Nat.mul_le_mul_right _ hb
    _ = agreeing l (2 * n) (2 * n) * q ^ (2 * n) * R.length := by ac_rfl
    _ ≤ C * p ^ (2 * n) * 4 ^ (2 * n) * R.length := Nat.mul_le_mul_right _ hl
    _ = 4 ^ (2 * n) * (C * p ^ (2 * n) * R.length) := by ac_rfl

/-- **The floor from `pairReading_count`.** Beside every left half, rows `2 (n + 6)` agree left of
the center for at least the share `(100 / 199) ^ n / 439` of the pairs. -/
theorem agreeing_floor (l : Int → Bool) (n : Nat) :
    100 ^ n * 4 ^ (2 * (n + 6)) ≤ agreeing l (2 * (n + 6)) (2 * (n + 6)) * (439 * 199 ^ n) := by
  obtain ⟨R, hlen, hR⟩ := pairReading_count n
  have hb := barrier l (2 * (n + 6)) R fun r => by
    rw [show (2 * (n + 6) + 1) / 2 = n + 6 by omega]; exact hR _ _ _
  refine Nat.le_trans (Nat.mul_le_mul_left _ hb) ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ hlen

end Ruliology.CellularAutomata.Rule30BorderBarrier
