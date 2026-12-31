module

public import Ruliology.CellularAutomata.Rule30EveryColor
public import Ruliology.CellularAutomata.Rule30FrontLaw

/-!
# Rule 30's recipe with `q` colors: columns that climb and pause only at `0` do not repeat

The rule is `x' = l + [c ≠ 0 or r ≠ 0]` modulo `q` (`Rule30ManyColors`); for `q = 2` this is Rule 30.
Start from any row with a leftmost nonzero cell; nothing is assumed about its right side.

* `climbing_not_periodic`: let `q ≥ 5`. If from some tick on the color of a column only rises by `1`
  modulo `q` or stays at `0`, then the column is not eventually periodic. The pauses at `0` may have any
  lengths, and these may vary.
* `periodic_breaks`: equivalently, an eventually periodic column makes other steps for ever.

So no column finally repeats a word `0^m 1 2 ... (q - 1)`, for any `m ≥ 1`, nor any mixture of such words.

**What is new.** `Rule30EveryColor.long_gap` and `period_ge` already exclude these columns when the pauses
finally have at most `q - 2` ticks. With longer pauses again and again the columns can satisfy these theorems and
`shows_every_color`. The word with `m = q - 1` has the period `2 q - 2`, the smallest that `period_ge` allows.

**Method.** Follow the diagonals to the right, one cell per tick. On each of them the color counts modulo
`q`, and the count stops exactly where the next two diagonals are both `0` (`adds`). Let a pause start at
tick `s`, let the cells `1, ..., G` be `0` and cell `G + 1` not, and let `d = 0` if the diagonal from cell
`G` is `0` again after `q` ticks, `d = 1` otherwise. For `G ≥ 4` these two numbers decide everything we need;
for `G = 3` one more condition is used (`Near`).
* All diagonals between the cell `G` and the last one that starts at the column in the pause are known for two
  rounds (`Block.zone1`, `Block.zone2`). If `G + d` is even, those that start at the column never stop. If it is
  odd, every second one stops once per round, and the place of its next zero alternates (`Block.period2`).
* So `G` and `d` at the next pause depend only on `G`, `d` and the length of the pause (`Block.next`, `Next`).
* In the pause the next cell is `0` exactly during the first `G` ticks (`Block.vis`).
* After at most three pauses always `q - 2 ≤ G ≤ q + 1`, and `Near` holds if `G = 3` (`good_start`).
So the right side acts as an automaton with finitely many states, driven by the column. If the column repeats,
a state returns after a multiple of its period. From then on the zeros of the next cell repeat too, against
`Rule30ManyColors.key`.

**What this does not show.** Nothing for `q = 2`: there the climb has only the color `1`, and the count that
starts the induction fails, since `2 = 0`. For `q = 3` and `q = 4` smaller `G` occur, and these cases are not
proved here. Columns that also pause in other colors are not covered. We know of no repeating column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30ClimbingColumns
open Rule30ManyColors Rule30EveryColor

/-! ### Counters that stop beside two zeros -/

/-- `u` counts modulo `q` and stops exactly when `x` and `y` are both `0`. -/
def Adds (q : Nat) (u x y : Nat → Nat) (b : Nat) : Prop :=
  ∀ k, b ≤ k → (x k = 0 ∧ y k = 0 ∧ u (k + 1) = u k) ∨
    ((x k ≠ 0 ∨ y k ≠ 0) ∧ ((u k + 1 < q ∧ u (k + 1) = u k + 1) ∨ (u k + 1 = q ∧ u (k + 1) = 0)))

section counters
variable {q b : Nat} {u x y : Nat → Nat}

theorem ticks (A : Adds q u x y b) {k0 n : Nat} (h0 : b ≤ k0) (hv : u k0 + n < q)
    (t : ∀ k, k0 ≤ k → k < k0 + n → x k ≠ 0 ∨ y k ≠ 0) : ∀ i, i ≤ n → u (k0 + i) = u k0 + i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have := ih (by omega)
    have a := A (k0 + i) (by omega)
    have := t (k0 + i) (by omega) (by omega)
    show u (k0 + i + 1) = _
    omega

theorem holds (A : Adds q u x y b) {k0 n : Nat} (h0 : b ≤ k0)
    (t : ∀ k, k0 ≤ k → k < k0 + n → x k = 0 ∧ y k = 0) : ∀ i, i ≤ n → u (k0 + i) = u k0 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have := ih (by omega)
    have a := A (k0 + i) (by omega)
    have := t (k0 + i) (by omega) (by omega)
    show u (k0 + i + 1) = _
    omega

theorem wall (A : Adds q u x y b) {k0 n : Nat} (h0 : b ≤ k0) (h1 : 1 ≤ u k0) (hn : u k0 + n < q) :
    ∀ i, i ≤ n → 1 ≤ u (k0 + i) ∧ u (k0 + i) ≤ u k0 + i := by
  intro i
  induction i with
  | zero => intro _; exact ⟨h1, Nat.le_refl _⟩
  | succ i ih =>
    intro hi
    have := ih (by omega)
    have a := A (k0 + i) (by omega)
    show 1 ≤ u (k0 + i + 1) ∧ u (k0 + i + 1) ≤ _
    omega

/-- Without a stop a counter is back at `0` after `q` ticks. -/
theorem round_zero (hq : 3 ≤ q) (A : Adds q u x y b) {k0 : Nat} (h0 : b ≤ k0) (z : u k0 = 0)
    (t : ∀ i, i < q → x (k0 + i) ≠ 0 ∨ y (k0 + i) ≠ 0) : u (k0 + q) = 0 := by
  have a := ticks A (n := q - 1) h0 (by omega) (fun k h1 h2 => by
    have := t (k - k0) (by omega); rwa [show k0 + (k - k0) = k by omega] at this) (q - 1) (Nat.le_refl _)
  have c := A (k0 + (q - 1)) (by omega)
  have := t (q - 1) (by omega)
  rw [show k0 + (q - 1) + 1 = k0 + q by omega] at c
  omega

/-- With a stop in between it is not. -/
theorem round_ne (hq : 3 ≤ q) (A : Adds q u x y b) {k0 i : Nat} (h0 : b ≤ k0) (z : u k0 = 0)
    (t0 : x k0 ≠ 0 ∨ y k0 ≠ 0) (hi : i < q) (s : x (k0 + i) = 0 ∧ y (k0 + i) = 0) : u (k0 + q) ≠ 0 := by
  have i0 : i ≠ 0 := by rintro rfl; rw [Nat.add_zero] at s; omega
  have a0 := A k0 h0
  have w := wall A (k0 := k0 + 1) (n := i - 1) (by omega) (by omega) (by omega) (i - 1) (Nat.le_refl _)
  rw [show k0 + 1 + (i - 1) = k0 + i by omega] at w
  have a1 := A (k0 + i) (by omega)
  have w2 := wall A (k0 := k0 + i + 1) (n := q - 1 - i) (by omega) (by omega) (by omega) (q - 1 - i) (Nat.le_refl _)
  rw [show k0 + i + 1 + (q - 1 - i) = k0 + q by omega] at w2
  omega

/-- Two rounds of a counter: `0` up to `a`, then one round, then (after a stop in color `q - 1` if `e = 1`)
the next round. -/
structure Cnt (q : Nat) (u : Nat → Nat) (b a e : Nat) : Prop where
  z : ∀ k, b ≤ k → k ≤ a → u k = 0
  v : ∀ k, a ≤ k → k < a + q → u k = k - a
  e0 : e = 0 → u (a + q) = 0
  e1 : e = 1 → u (a + q) + 1 = q
  w : ∀ k, a + q + e ≤ k → k < a + 2 * q → u k = k - a - q - e

theorem cnt_step {a e : Nat} (hq : 3 ≤ q) (he : e ≤ 1) (hba : b ≤ a) (A : Adds q u x y b) (h0 : u b = 0)
    (s0 : ∀ k, b ≤ k → k < a → x k = 0 ∧ y k = 0)
    (t1 : ∀ k, a ≤ k → k + 1 < a + q → x k ≠ 0 ∨ y k ≠ 0)
    (m0 : e = 0 → x (a + q - 1) ≠ 0 ∨ y (a + q - 1) ≠ 0)
    (m1 : e = 1 → (x (a + q - 1) = 0 ∧ y (a + q - 1) = 0) ∧ (x (a + q) ≠ 0 ∨ y (a + q) ≠ 0))
    (t2 : ∀ k, a + q + e ≤ k → k + 1 < a + 2 * q → x k ≠ 0 ∨ y k ≠ 0) : Cnt q u b a e := by
  have hz := holds A (k0 := b) (n := a - b) (Nat.le_refl _) (fun k h1 h2 => s0 k h1 (by omega))
  have ha := hz (a - b) (Nat.le_refl _)
  rw [show b + (a - b) = a by omega, h0] at ha
  have hv := ticks A (k0 := a) (n := q - 1) hba (by omega) (fun k h1 h2 => t1 k h1 (by omega))
  have h1 := hv (q - 1) (Nat.le_refl _)
  rw [show a + (q - 1) = a + q - 1 by omega] at h1
  have r1 := A (a + q - 1) (by omega)
  rw [show a + q - 1 + 1 = a + q by omega] at r1
  have r2 := A (a + q) (by omega)
  have hw0 : u (a + q + e) = 0 := by
    rcases Nat.eq_zero_or_pos e with g | g
    · subst g; have := m0 rfl; rw [Nat.add_zero]; omega
    · obtain rfl : e = 1 := by omega
      have := m1 rfl
      omega
  have hw := ticks A (k0 := a + q + e) (n := q - 1 - e) (by omega) (by omega)
    (fun k h1 h2 => t2 k h1 (by omega))
  refine ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_, fun g => ?_, fun g => ?_, fun k h1 h2 => ?_⟩
  · have := hz (k - b) (by omega)
    rwa [show b + (k - b) = k by omega, h0] at this
  · have := hv (k - a) (by omega)
    rw [show a + (k - a) = k by omega] at this
    omega
  · have := m0 g; omega
  · have := m1 g; omega
  · have := hw (k - (a + q + e)) (by omega)
    rw [show a + q + e + (k - (a + q + e)) = k by omega] at this
    omega

end counters

/-! ### The diagonals beside one pause of the column -/

/-- Diagonal `j`, counted to the left from the one that starts in cell `G` at tick `s`. -/
def W (X : Nat → Nat → Nat) (s G j k : Nat) : Nat := X (s + k) (G + k - j)

theorem adds {q : Nat} {X : Nat → Nat → Nat} (hX : HalfPlane q X) (s G j : Nat) {b : Nat} (hb : j + 2 ≤ G + b) :
    Adds q (W X s G (j + 2)) (W X s G (j + 1)) (W X s G j) b := by
  intro k hk
  have h := f_spec (hX.lt (s + k) (G + k - (j + 2))) (X (s + k) (G + k - (j + 2) + 1))
    (X (s + k) (G + k - (j + 2) + 2))
  rw [← hX.rule] at h
  show (X (s + k) (G + k - (j + 1)) = 0 ∧ X (s + k) (G + k - j) = 0 ∧
      X (s + k + 1) (G + (k + 1) - (j + 2)) = X (s + k) (G + k - (j + 2))) ∨
    ((X (s + k) (G + k - (j + 1)) ≠ 0 ∨ X (s + k) (G + k - j) ≠ 0) ∧
      ((X (s + k) (G + k - (j + 2)) + 1 < q ∧
          X (s + k + 1) (G + (k + 1) - (j + 2)) = X (s + k) (G + k - (j + 2)) + 1) ∨
        (X (s + k) (G + k - (j + 2)) + 1 = q ∧ X (s + k + 1) (G + (k + 1) - (j + 2)) = 0)))
  rw [show G + (k + 1) - (j + 2) = G + k - (j + 2) + 1 by omega,
    show G + k - (j + 1) = G + k - (j + 2) + 1 by omega,
    show G + k - j = G + k - (j + 2) + 2 by omega]
  rcases h with ⟨a, b, c⟩ | h
  · exact Or.inl ⟨a, b, c⟩
  · exact Or.inr h

/-- The same for a diagonal at any place. -/
theorem adds_right {q : Nat} {X : Nat → Nat → Nat} (hX : HalfPlane q X) (s c : Nat) :
    Adds q (fun k => X (s + k) (c + k)) (fun k => X (s + k) (c + k + 1)) (fun k => X (s + k) (c + k + 2)) 0 := by
  intro k _
  have h := f_spec (hX.lt (s + k) (c + k)) (X (s + k) (c + k + 1)) (X (s + k) (c + k + 2))
  rw [← hX.rule] at h
  rcases h with ⟨a, b, c⟩ | h
  · exact Or.inl ⟨a, b, c⟩
  · exact Or.inr h

/-- One pause of length `m` from tick `s`, the climb after it, and the data `G`, `d` of the right side:
`G + 1` is the first nonzero cell at tick `s`; `d = 0` says that its left neighbor diagonal is `0` again after
`q` ticks. -/
structure Block (q : Nat) (X : Nat → Nat → Nat) (s G m d : Nat) : Prop where
  hX : HalfPlane q X
  hq : 3 ≤ q
  hm : 1 ≤ m
  hG : 3 ≤ G
  z : ∀ j, j ≤ G → X s j = 0
  nz : X s (G + 1) ≠ 0
  d1 : d ≤ 1
  dl : d = 0 ↔ X (s + q) (G + q) = 0
  c0 : ∀ k, k < m → X (s + k) 0 = 0
  ci : ∀ i, i + 1 < q → X (s + m + i) 0 = i + 1
  ce : X (s + m + (q - 1)) 0 = 0

section block
variable {q s G m d : Nat} {X : Nat → Nat → Nat}

theorem Block.born (h : Block q X s G m d) {j : Nat} (hj : j < G + m) : W X s G j (j - G) = 0 := by
  unfold W
  rcases Nat.lt_or_ge G j with g | g
  · rw [show G + (j - G) - j = 0 by omega]; exact h.c0 _ (by omega)
  · rw [show j - G = 0 by omega]; exact h.z _ (by omega)

/-- Not both of the first two diagonals are `0` after `q` ticks. -/
def Near (q : Nat) (X : Nat → Nat → Nat) (s G : Nat) : Prop :=
  X (s + q) (G + q) ≠ 0 ∨ X (s + q) (G + q + 1) ≠ 0

theorem Block.first (h : Block q X s G m d) :
    W X s G 2 0 = 0 ∧ (∀ k, 1 ≤ k → k ≤ q → W X s G 2 k = k - 1) ∧ (d = 1 → W X s G 2 (q + 1) = 0) ∧
      (d = 0 → W X s G 2 (q + 1) + 1 = q) ∧
    W X s G 3 0 = 0 ∧ (∀ k, 1 ≤ k → k ≤ q → W X s G 3 k = k - 1) ∧ W X s G 3 (q + 1) = 0 ∧
      W X s G 3 (q + 2) = 1 ∧ (∀ k, q + 2 ≤ k → k ≤ 2 * q → 1 ≤ W X s G 3 k) ∧
      (Near q X s G → ∀ k, q + 1 ≤ k → k < 2 * q → W X s G 1 k ≠ 0) := by
  have hq := h.hq
  have hG := h.hG
  have hd := h.d1
  have aD := adds_right h.hX s G
  have aC := adds_right h.hX s (G - 1)
  have eC : ∀ k, G - 1 + k = G + k - 1 := fun k => by omega
  have eC1 : ∀ k, G - 1 + k + 1 = G + k := fun k => by omega
  have eC2 : ∀ k, G - 1 + k + 2 = G + k + 1 := fun k => by omega
  simp only [eC1, eC2] at aC
  simp only [eC] at aC
  have aB := adds h.hX s G 0 (b := 0) (by omega)
  have aA := adds h.hX s G 1 (b := 0) (by omega)
  have D0 : X (s + 0) (G + 0) = 0 := h.z _ (Nat.le_refl _)
  have E0 : X (s + 0) (G + 0 + 1) ≠ 0 := h.nz
  have C0 : W X s G 1 0 = 0 := h.z _ (by omega)
  have B0 : W X s G 2 0 = 0 := h.z _ (by omega)
  have A0 : W X s G 3 0 = 0 := h.z _ (by omega)
  have WD : ∀ k, X (s + k) (G + k) = W X s G 0 k := fun k => rfl
  have WC : ∀ k, X (s + k) (G + k - 1) = W X s G 1 k := fun k => rfl
  have dq : d = 0 ↔ W X s G 0 q = 0 := h.dl
  -- D
  have a := aD 0 (Nat.le_refl _)
  simp only [WD] at a D0
  have D1 : W X s G 0 1 = 1 := by
    simp only [Nat.zero_add] at a
    omega
  have hD := wall aD (k0 := 1) (n := q - 2) (by omega) (by simp only [WD]; omega) (by simp only [WD]; omega)
  simp only [WD] at hD
  have hD : ∀ k, 1 ≤ k → k ≤ q - 1 → 1 ≤ W X s G 0 k := fun k h1 h2 => by
    have := hD (k - 1) (by omega)
    rw [show 1 + (k - 1) = k by omega] at this
    exact this.1
  -- C
  have hC := ticks aC (k0 := 0) (n := q - 1) (Nat.le_refl _) (by simp only [WC]; omega) (fun k _ h2 => by
    simp only [WD]
    rcases Nat.eq_zero_or_pos k with g | g
    · subst g; exact Or.inr E0
    · have := hD k g (by omega); omega)
  simp only [WC, C0, Nat.zero_add] at hC
  have c1 := aC (q - 1) (by omega)
  simp only [WC, WD, show q - 1 + 1 = q by omega] at c1
  have := hD (q - 1) (by omega) (Nat.le_refl _)
  have := hC (q - 1) (Nat.le_refl _)
  have Cq : W X s G 1 q = 0 := by omega
  have c2 := aC q (by omega)
  simp only [WC, WD] at c2
  have Cq1 : d = 1 → W X s G 1 (q + 1) = 1 := fun g => by omega
  -- B
  have b0 := aB 0 (Nat.le_refl _)
  simp only [Nat.zero_add] at b0
  have B1 : W X s G 2 1 = 0 := by omega
  have tC : ∀ k, 1 ≤ k → k < 1 + (q - 1) → W X s G 1 k ≠ 0 := fun k h1 h2 => by
    have := hC k (by omega); omega
  have hB := ticks aB (k0 := 1) (n := q - 1) (by omega) (by simp only [Nat.zero_add]; omega)
    (fun k h1 h2 => Or.inl (tC k h1 h2))
  simp only [Nat.zero_add, B1] at hB
  have hB : ∀ k, 1 ≤ k → k ≤ q → W X s G 2 k = k - 1 := fun k h1 h2 => by
    have := hB (k - 1) (by omega)
    rwa [show 1 + (k - 1) = k by omega] at this
  have b1 := aB q (by omega)
  simp only [Nat.zero_add] at b1
  have Bq := hB q (by omega) (Nat.le_refl _)
  -- A
  have a0 := aA 0 (Nat.le_refl _)
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 aA
  have A1 : W X s G 3 1 = 0 := by omega
  have hA := ticks aA (k0 := 1) (n := q - 1) (by omega) (by omega) (fun k h1 h2 => Or.inr (tC k h1 h2))
  simp only [A1] at hA
  have hA : ∀ k, 1 ≤ k → k ≤ q → W X s G 3 k = k - 1 := fun k h1 h2 => by
    have := hA (k - 1) (by omega)
    rw [show 1 + (k - 1) = k by omega] at this
    omega
  have a1 := aA q (by omega)
  have Aq := hA q (by omega) (Nat.le_refl _)
  have Aq1 : W X s G 3 (q + 1) = 0 := by omega
  have a2 := aA (q + 1) (by omega)
  rw [show q + 1 + 1 = q + 2 by omega] at a2
  have Aq2 : W X s G 3 (q + 2) = 1 := by omega
  have hA2 := wall aA (k0 := q + 2) (n := q - 2) (by omega) (by omega) (by omega)
  refine ⟨B0, hB, fun g => by omega, fun g => by omega, A0, hA, Aq1, Aq2, fun k h1 h2 => ?_, fun g k h1 h2 => ?_⟩
  · have := hA2 (k - (q + 2)) (by omega)
    rw [show q + 2 + (k - (q + 2)) = k by omega] at this
    exact this.1
  · have g : W X s G 0 q ≠ 0 ∨ X (s + q) (G + q + 1) ≠ 0 := g
    have w := wall aC (k0 := q + 1) (n := q - 2) (by omega) (by simp only [WC]; omega) (by simp only [WC]; omega)
      (k - (q + 1)) (by omega)
    simp only [WC, show q + 1 + (k - (q + 1)) = k by omega] at w
    omega

/-- With this knowledge the diagonals `2` and `3` are known for two rounds. -/
theorem Block.first2 (h : Block q X s G m d) (g : Near q X s G) :
    (∀ e, e + d = 1 → Cnt q (W X s G 2) 0 1 e) ∧ Cnt q (W X s G 3) 0 1 0 := by
  have hq := h.hq
  have hG := h.hG
  obtain ⟨B0, hB, Bd1, Bd0, A0, hA, Aq1, Aq2, hA2, hC⟩ := h.first
  have hC := hC g
  have aB : Adds q (W X s G 2) (W X s G 1) (W X s G 0) 0 := adds h.hX s G 0 (by omega)
  have aA : Adds q (W X s G 3) (W X s G 2) (W X s G 1) 0 := adds h.hX s G 1 (by omega)
  constructor
  · intro e he
    have b1 := aB (q + 1) (by omega)
    have := hC (q + 1) (by omega) (by omega)
    rw [show q + 1 + 1 = q + 2 by omega] at b1
    have b0 : W X s G 2 (q + 1 + e) = 0 := by
      rcases (show e = 0 ∨ e = 1 by omega) with g | g
      · subst g; exact Bd1 (by omega)
      · subst g
        have := Bd0 (by omega)
        show W X s G 2 (q + 2) = 0
        omega
    have t := ticks aB (k0 := q + 1 + e) (n := q - 1 - e) (by omega) (by omega)
      (fun k h1 h2 => Or.inl (hC k (by omega) (by omega)))
    refine ⟨fun k _ h2 => ?_, fun k h1 h2 => ?_, fun g => ?_, fun g => ?_, fun k h1 h2 => ?_⟩
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact B0
      · exact hB 1 (by omega) (by omega)
    · exact hB k (by omega) (by omega)
    · rw [Nat.add_comm 1 q]; exact Bd1 (by omega)
    · rw [Nat.add_comm 1 q]; exact Bd0 (by omega)
    · have := t (k - (q + 1 + e)) (by omega)
      rw [show q + 1 + e + (k - (q + 1 + e)) = k by omega] at this
      omega
  · have t := ticks aA (k0 := q + 1) (n := q - 1) (by omega) (by omega)
      (fun k h1 h2 => Or.inr (hC k (by omega) (by omega)))
    refine ⟨fun k _ h2 => ?_, fun k h1 h2 => ?_, fun g => ?_, fun g => by omega, fun k h1 h2 => ?_⟩
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact A0
      · exact hA 1 (by omega) (by omega)
    · exact hA k (by omega) (by omega)
    · rw [Nat.add_comm 1 q]; exact Aq1
    · have := t (k - (q + 1)) (by omega)
      rw [show q + 1 + (k - (q + 1)) = k by omega] at this
      omega

theorem Block.zone1 (h : Block q X s G m d) : ∀ n,
    (n + 2 ≤ G → 2 * n + 4 < G + m → ∀ e, e = (n + d) % 2 →
      Cnt q (W X s G (2 * n + 4)) (2 * n + 4 - G) (n + 2) e) ∧
    (n + 3 ≤ G → 2 * n + 5 < G + m → Cnt q (W X s G (2 * n + 5)) (2 * n + 5 - G) (n + 2) 0) := by
  have hq := h.hq
  have hG := h.hG
  have hd := h.d1
  obtain ⟨B0, hB, Bd1, Bd0, A0, hA, Aq1, Aq2, hA2, _⟩ := h.first
  intro n
  induction n with
  | zero =>
    have c4 : 4 < G + m → Cnt q (W X s G 4) (4 - G) 2 d := fun hj => by
      have a : Adds q (W X s G 4) (W X s G 3) (W X s G 2) (4 - G) := adds h.hX s G 2 (by omega)
      refine cnt_step hq hd (by omega) a (h.born hj) ?_ ?_ ?_ ?_ ?_
      · intro k h1 h2
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · exact ⟨A0, B0⟩
        · have := hA 1 (by omega) (by omega)
          have := hB 1 (by omega) (by omega)
          omega
      · intro k h1 h2
        have := hA k (by omega) (by omega)
        omega
      · intro g
        have := Bd0 g
        rw [show 2 + q - 1 = q + 1 by omega]
        omega
      · intro g
        have := Bd1 g
        rw [show 2 + q - 1 = q + 1 by omega, show 2 + q = q + 2 by omega]
        omega
      · intro k h1 h2
        have := hA2 k (by omega) (by omega)
        omega
    refine ⟨fun _ hj e he => ?_, fun g hj => ?_⟩
    · obtain rfl : e = d := by omega
      exact c4 hj
    · have a : Adds q (W X s G 5) (W X s G 4) (W X s G 3) (5 - G) := adds h.hX s G 3 (by omega)
      have c := c4 (by omega)
      refine cnt_step hq (by omega) (by omega) a (h.born hj) ?_ ?_ ?_ ?_ ?_
      · intro k h1 h2
        have := c.z k (by omega) (by omega)
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · exact ⟨this, A0⟩
        · have := hA 1 (by omega) (by omega)
          omega
      · intro k h1 h2
        have := hA k (by omega) (by omega)
        omega
      · intro _
        have := c.v (0 + 2 + q - 1) (by omega) (by omega)
        omega
      · intro g; omega
      · intro k h1 h2
        have := hA2 k (by omega) (by omega)
        omega
  | succ n ih =>
    have c6 : n + 1 + 2 ≤ G → 2 * (n + 1) + 4 < G + m → ∀ e, e = (n + 1 + d) % 2 →
        Cnt q (W X s G (2 * (n + 1) + 4)) (2 * (n + 1) + 4 - G) (n + 1 + 2) e := by
      intro g hj e he
      have cx := ih.2 (by omega) (by omega)
      have cy := ih.1 (by omega) (by omega) _ rfl
      have a : Adds q (W X s G (2 * (n + 1) + 4)) (W X s G (2 * n + 5)) (W X s G (2 * n + 4))
          (2 * (n + 1) + 4 - G) := adds h.hX s G (2 * n + 4) (by omega)
      have x0 := cx.e0 rfl
      have x1 := cx.w (n + 2 + q + 1) (by omega) (by omega)
      refine cnt_step hq (by omega) (by omega) a (h.born hj) ?_ ?_ ?_ ?_ ?_
      · intro k h1 h2
        exact ⟨cx.z k (by omega) (by omega), cy.z k (by omega) (by omega)⟩
      · intro k h1 h2
        have := cx.v k (by omega) (by omega)
        omega
      · intro g
        have := cy.e1 (by omega)
        rw [show n + 1 + 2 + q - 1 = n + 2 + q by omega]
        omega
      · intro g
        have := cy.e0 (by omega)
        rw [show n + 1 + 2 + q - 1 = n + 2 + q by omega, show n + 1 + 2 + q = n + 2 + q + 1 by omega]
        omega
      · intro k h1 h2
        have := cx.w k (by omega) (by omega)
        omega
    refine ⟨c6, fun g hj => ?_⟩
    have cx := c6 (by omega) (by omega) _ rfl
    have cy := ih.2 (by omega) (by omega)
    have a : Adds q (W X s G (2 * (n + 1) + 5)) (W X s G (2 * (n + 1) + 4)) (W X s G (2 * n + 5))
        (2 * (n + 1) + 5 - G) := adds h.hX s G (2 * n + 5) (by omega)
    refine cnt_step hq (by omega) (by omega) a (h.born hj) ?_ ?_ ?_ ?_ ?_
    · intro k h1 h2
      exact ⟨cx.z k (by omega) (by omega), cy.z k (by omega) (by omega)⟩
    · intro k h1 h2
      have := cy.v k (by omega) (by omega)
      omega
    · intro _
      have := cx.v (n + 1 + 2 + q - 1) (by omega) (by omega)
      omega
    · intro g; omega
    · intro k h1 h2
      have := cy.w k (by omega) (by omega)
      omega

/-- The last three diagonals before the column. -/
theorem Block.last (h : Block q X s G m d) (g : G < m + 2) {e : Nat} (he : e = (G + 1 + d) % 2) :
    Cnt q (W X s G (2 * G - 2)) (G - 2) (G - 1) e := by
  have hG := h.hG
  have := (h.zone1 (G - 3)).1 (by omega) (by omega) e (by omega)
  rwa [show 2 * (G - 3) + 4 - G = G - 2 by omega, show 2 * (G - 3) + 4 = 2 * G - 2 by omega,
    show G - 3 + 2 = G - 1 by omega] at this

theorem Block.last3 (h : Block q X s G m d) (n : 4 ≤ G ∨ Near q X s G) (g : G < m + 3) :
    Cnt q (W X s G (2 * G - 3)) (G - 3) (G - 2) 0 := by
  have hG := h.hG
  rcases Nat.eq_or_lt_of_le hG with g3 | g3
  · subst g3
    exact (h.first2 (n.resolve_left (by omega))).2
  · have := (h.zone1 (G - 4)).2 (by omega) (by omega)
    rwa [show 2 * (G - 4) + 5 - G = G - 3 by omega, show 2 * (G - 4) + 5 = 2 * G - 3 by omega,
      show G - 4 + 2 = G - 2 by omega] at this

theorem Block.last4 (h : Block q X s G m d) (n : 4 ≤ G ∨ Near q X s G) (g : G < m + 4) {e : Nat}
    (he : e = (G + d) % 2) : Cnt q (W X s G (2 * G - 4)) (G - 4) (G - 2) e := by
  have hG := h.hG
  have hd := h.d1
  rcases Nat.eq_or_lt_of_le hG with g3 | g3
  · subst g3
    exact (h.first2 (n.resolve_left (by omega))).1 e (by omega)
  · have := (h.zone1 (G - 4)).1 (by omega) (by omega) e (by omega)
    rwa [show 2 * (G - 4) + 4 - G = G - 4 by omega, show 2 * (G - 4) + 4 = 2 * G - 4 by omega,
      show G - 4 + 2 = G - 2 by omega] at this

/-- The rule for the diagonals that start at the column. -/
theorem Block.adds2 (h : Block q X s G m d) (r : Nat) :
    Adds q (W X s G (2 * G - 1 + r)) (W X s G (2 * G - 2 + r)) (W X s G (2 * G - 3 + r)) (G - 1 + r) := by
  have hG := h.hG
  have := adds h.hX s G (2 * G - 3 + r) (b := G - 1 + r) (by omega)
  rwa [show 2 * G - 3 + r + 2 = 2 * G - 1 + r by omega, show 2 * G - 3 + r + 1 = 2 * G - 2 + r by omega] at this

theorem Block.zone2 (h : Block q X s G m d) : ∀ r, r + G ≤ m → ∀ e, e ≤ 1 → ((G + d) % 2 = 0 → e = 0) →
    ((G + d) % 2 = 1 → e = r % 2) → Cnt q (W X s G (2 * G - 1 + r)) (G - 1 + r) (G - 1 + r) e := by
  have hq := h.hq
  have hG := h.hG
  have hd := h.d1
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r, ih with
    | 0, _ =>
      intro hr e he e0 e1
      obtain rfl : e = 0 := by omega
      have := (h.zone1 (G - 3)).2 (by omega) (by omega)
      rwa [show 2 * (G - 3) + 5 - G = G - 1 + 0 by omega, show 2 * (G - 3) + 5 = 2 * G - 1 + 0 by omega,
        show G - 3 + 2 = G - 1 + 0 by omega] at this
    | 1, _ =>
      intro hr e he e0 e1
      have := (h.zone1 (G - 2)).1 (by omega) (by omega) e (by omega)
      rwa [show 2 * (G - 2) + 4 - G = G - 1 + 1 by omega, show 2 * (G - 2) + 4 = 2 * G - 1 + 1 by omega,
        show G - 2 + 2 = G - 1 + 1 by omega] at this
    | r + 2, ih =>
      intro hr e he e0 e1
      have a := h.adds2 (r + 2)
      rw [show 2 * G - 2 + (r + 2) = 2 * G - 1 + (r + 1) by omega,
        show 2 * G - 3 + (r + 2) = 2 * G - 1 + r by omega] at a
      have hj := h.born (j := 2 * G - 1 + (r + 2)) (by omega)
      rw [show 2 * G - 1 + (r + 2) - G = G - 1 + (r + 2) by omega] at hj
      by_cases l : (G + d) % 2 = 0
      · obtain rfl : e = 0 := e0 l
        have cx := ih (r + 1) (by omega) (by omega) 0 (by omega) (fun _ => rfl) (fun g => by omega)
        have cy := ih r (by omega) (by omega) 0 (by omega) (fun _ => rfl) (fun g => by omega)
        refine cnt_step hq (by omega) (Nat.le_refl _) a hj ?_ ?_ ?_ ?_ ?_
        · intro k h1 h2; omega
        · intro k h1 h2
          have := cx.v k (by omega) (by omega)
          omega
        · intro _
          have := cy.w (G - 1 + (r + 2) + q - 1) (by omega) (by omega)
          omega
        · intro g; omega
        · intro k h1 h2
          have := cx.w k (by omega) (by omega)
          omega
      · have cx := ih (r + 1) (by omega) (by omega) ((r + 1) % 2) (by omega) (fun g => by omega) (fun _ => rfl)
        have cy := ih r (by omega) (by omega) (r % 2) (by omega) (fun g => by omega) (fun _ => rfl)
        have he := e1 (by omega)
        have x0 := cx.e0
        have x1 := cx.e1
        rw [show G - 1 + (r + 1) + q = G - 1 + (r + 2) + q - 1 by omega] at x0 x1
        have y0 := cy.w (G - 1 + (r + 2) + q - 1)
        have x2 := cx.w (G - 1 + (r + 2) + q)
        have y2 := cy.w (G - 1 + (r + 2) + q)
        refine cnt_step hq (by omega) (Nat.le_refl _) a hj ?_ ?_ ?_ ?_ ?_
        · intro k h1 h2; omega
        · intro k h1 h2
          have := cx.v k (by omega) (by omega)
          omega
        · intro g
          have := x1 (by omega)
          omega
        · intro g
          have := x0 (by omega)
          have := y0 (by omega) (by omega)
          have := x2 (by omega) (by omega)
          omega
        · intro k h1 h2
          have cx := cx.w k
          have cy := cy.w k
          rcases Nat.eq_zero_or_pos (r % 2) with g | g
          · rcases Nat.eq_or_lt_of_le (show G - 1 + (r + 2) + q ≤ k by omega) with g' | g'
            · have := cy (by omega) (by omega)
              omega
            · have := cx (by omega) (by omega)
              omega
          · have := cx (by omega) (by omega)
            omega

/-! ### One round later -/

theorem Cnt.beyond {b a : Nat} {u x y : Nat → Nat} (hq : 3 ≤ q) (C : Cnt q u b a 1) (A : Adds q u x y b)
    (hb : b ≤ a) : u (a + 2 * q) ≠ 0 := by
  have c := C.w (a + 2 * q - 1) (by omega) (by omega)
  have r := A (a + 2 * q - 1) (by omega)
  rw [show a + 2 * q - 1 + 1 = a + 2 * q by omega] at r
  omega

theorem Cnt.turn {b a : Nat} {u x y : Nat → Nat} (hq : 3 ≤ q) (C : Cnt q u b a 0) (A : Adds q u x y b)
    (hb : b ≤ a) (t0 : x (a + 2 * q - 1) ≠ 0 ∨ y (a + 2 * q - 1) ≠ 0)
    (t1 : x (a + 2 * q) ≠ 0 ∨ y (a + 2 * q) ≠ 0) :
    u (a + 2 * q) = 0 ∧ u (a + 2 * q + 1) = 1 := by
  have c := C.w (a + 2 * q - 1) (by omega) (by omega)
  have r := A (a + 2 * q - 1) (by omega)
  rw [show a + 2 * q - 1 + 1 = a + 2 * q by omega] at r
  have r' := A (a + 2 * q) (by omega)
  omega

theorem Block.locked (h : Block q X s G m d) (l : (G + d) % 2 = 0) : ∀ r, r + G ≤ m →
    W X s G (2 * G - 1 + r) (G - 1 + r + 2 * q) = 0 ∧ W X s G (2 * G - 1 + r) (G - 1 + r + 2 * q + 1) = 1 := by
  have hq := h.hq
  have hG := h.hG
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    have c := h.zone2 r hr 0 (by omega) (fun _ => rfl) (fun g => by omega)
    have a := h.adds2 r
    have c2 := h.last (by omega) (e := 1) (by omega)
    have a2 : Adds q (W X s G (2 * G - 2)) (W X s G (2 * G - 3)) (W X s G (2 * G - 4)) (G - 2) := by
      have := adds h.hX s G (2 * G - 4) (b := G - 2) (by omega)
      rwa [show 2 * G - 4 + 2 = 2 * G - 2 by omega, show 2 * G - 4 + 1 = 2 * G - 3 by omega] at this
    have b2 := c2.beyond hq a2 (by omega)
    match r, ih with
    | 0, _ =>
      refine c.turn hq a (Nat.le_refl _) (Or.inl ?_) (Or.inl b2)
      have := c2.w (G - 1 + 2 * q - 1) (by omega) (by omega)
      simp only [Nat.add_zero]
      omega
    | 1, ih =>
      have x := ih 0 (by omega) (by omega)
      refine c.turn hq a (Nat.le_refl _) (Or.inr ?_) (Or.inl ?_)
      · rw [show G - 1 + 1 + 2 * q - 1 = G - 1 + 2 * q by omega, show 2 * G - 3 + 1 = 2 * G - 2 by omega]
        exact b2
      · rw [show G - 1 + 1 + 2 * q = G - 1 + 0 + 2 * q + 1 by omega, show 2 * G - 2 + 1 = 2 * G - 1 + 0 by omega]
        omega
    | r + 2, ih =>
      have x := ih (r + 1) (by omega) (by omega)
      have y := ih r (by omega) (by omega)
      refine c.turn hq a (Nat.le_refl _) (Or.inr ?_) (Or.inl ?_)
      · rw [show G - 1 + (r + 2) + 2 * q - 1 = G - 1 + r + 2 * q + 1 by omega,
          show 2 * G - 3 + (r + 2) = 2 * G - 1 + r by omega]
        omega
      · rw [show G - 1 + (r + 2) + 2 * q = G - 1 + (r + 1) + 2 * q + 1 by omega,
          show 2 * G - 2 + (r + 2) = 2 * G - 1 + (r + 1) by omega]
        omega

/-- If every second diagonal is stopped, its next zero alternates. -/
def Late (q : Nat) (u : Nat → Nat) (k r : Nat) : Prop :=
  (r % 2 = 0 → u k = 0 ∧ u (k + 1) = 1 ∧ u (k + 2) ≠ 0) ∧ (r % 4 = 1 → u k + 2 = q ∧ u (k + 1) + 1 = q) ∧
    (r % 4 = 3 → u k + 1 = q ∧ u (k + 1) = 0)

theorem Block.base (h : Block q X s G m d) (n : 4 ≤ G ∨ Near q X s G) (l : (G + d) % 2 = 1) (hm : G ≤ m) :
    W X s G (2 * G - 4) (G - 2 + 2 * q) ≠ 0 ∧ W X s G (2 * G - 3) (G - 2 + 2 * q) = 0 ∧
      W X s G (2 * G - 3) (G - 2 + 2 * q + 1) = 1 ∧ W X s G (2 * G - 2) (G - 1 + 2 * q) = 0 := by
  have hq := h.hq
  have hG := h.hG
  have c4 := h.last4 n (by omega) (e := 1) (by omega)
  have c3 := h.last3 n (by omega)
  have c2 := h.last (by omega) (e := 0) (by omega)
  have a4 : Adds q (W X s G (2 * G - 4)) (W X s G (2 * G - 5)) (W X s G (2 * G - 6)) (G - 4) := by
    have := adds h.hX s G (2 * G - 6) (b := G - 4) (by omega)
    rwa [show 2 * G - 6 + 2 = 2 * G - 4 by omega, show 2 * G - 6 + 1 = 2 * G - 5 by omega] at this
  have a3 : Adds q (W X s G (2 * G - 3)) (W X s G (2 * G - 4)) (W X s G (2 * G - 5)) (G - 3) := by
    have := adds h.hX s G (2 * G - 5) (b := G - 3) (by omega)
    rwa [show 2 * G - 5 + 2 = 2 * G - 3 by omega, show 2 * G - 5 + 1 = 2 * G - 4 by omega] at this
  have a2 : Adds q (W X s G (2 * G - 2)) (W X s G (2 * G - 3)) (W X s G (2 * G - 4)) (G - 2) := by
    have := adds h.hX s G (2 * G - 4) (b := G - 2) (by omega)
    rwa [show 2 * G - 4 + 2 = 2 * G - 2 by omega, show 2 * G - 4 + 1 = 2 * G - 3 by omega] at this
  have b4 := c4.beyond hq a4 (by omega)
  have x := c4.w (G - 2 + 2 * q - 1) (by omega) (by omega)
  have b3 := c3.turn hq a3 (by omega) (Or.inl (by omega)) (Or.inl b4)
  have b2 := c2.turn hq a2 (by omega)
    (Or.inr (by rw [show G - 1 + 2 * q - 1 = G - 2 + 2 * q by omega]; exact b4))
    (Or.inl (by rw [show G - 1 + 2 * q = G - 2 + 2 * q + 1 by omega]; omega))
  exact ⟨b4, b3.1, b3.2, b2.1⟩

theorem Block.period2 (h : Block q X s G m d) (n : 4 ≤ G ∨ Near q X s G)
    (l : (G + d) % 2 = 1) : ∀ r, r + G ≤ m →
    Late q (W X s G (2 * G - 1 + r)) (G - 1 + r + 2 * q) r := by
  have hq := h.hq
  have hG := h.hG
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    have c := h.zone2 r hr (r % 2) (by omega) (fun _ => by omega) (fun _ => rfl)
    have a := h.adds2 r
    obtain ⟨b4, b3, b3', b2⟩ := h.base n l (by omega)
    have ev : r % 2 = 0 →
        (W X s G (2 * G - 2 + r) (G - 1 + r + 2 * q - 1) ≠ 0 ∨ W X s G (2 * G - 3 + r) (G - 1 + r + 2 * q - 1) ≠ 0) →
        (W X s G (2 * G - 2 + r) (G - 1 + r + 2 * q) ≠ 0 ∨ W X s G (2 * G - 3 + r) (G - 1 + r + 2 * q) ≠ 0) →
        Late q (W X s G (2 * G - 1 + r)) (G - 1 + r + 2 * q) r := by
      intro g t0 t1
      rw [g] at c
      have := c.turn hq a (Nat.le_refl _) t0 t1
      have a' := a (G - 1 + r + 2 * q + 1) (by omega)
      rw [show G - 1 + r + 2 * q + 1 + 1 = G - 1 + r + 2 * q + 2 by omega] at a'
      refine ⟨fun _ => ⟨this.1, this.2, by omega⟩, fun g' => by omega, fun g' => by omega⟩
    have r1 := a (G - 1 + r + 2 * q - 1) (by omega)
    rw [show G - 1 + r + 2 * q - 1 + 1 = G - 1 + r + 2 * q by omega] at r1
    have r2 := a (G - 1 + r + 2 * q) (by omega)
    match r, ih with
    | 0, _ =>
      have c2 := h.last (by omega) (e := 0) (by omega)
      have := c2.w (G - 1 + 2 * q - 1) (by omega) (by omega)
      refine ev rfl (Or.inl ?_) (Or.inr ?_)
      · simp only [Nat.add_zero]; omega
      · simp only [Nat.add_zero]
        rw [show G - 1 + 2 * q = G - 2 + 2 * q + 1 by omega]; omega
    | 1, ih =>
      have x := (ih 0 (by omega) (by omega)).1 rfl
      have cw := c.w (G - 1 + 1 + 2 * q - 1) (by omega) (by omega)
      simp only [show 2 * G - 2 + 1 = 2 * G - 1 + 0 by omega, show 2 * G - 3 + 1 = 2 * G - 2 by omega,
        show G - 1 + 1 + 2 * q - 1 = G - 1 + 2 * q by omega] at r1 r2 cw
      simp only [Nat.add_zero] at x r1 r2
      rw [show G - 1 + 1 + 2 * q = G - 1 + 2 * q + 1 by omega] at r1 r2 ⊢
      unfold Late
      omega
    | r + 2, ih =>
      have x := ih (r + 1) (by omega) (by omega)
      have y := ih r (by omega) (by omega)
      have cw := c.w (G - 1 + (r + 2) + 2 * q - 1)
      simp only [show 2 * G - 2 + (r + 2) = 2 * G - 1 + (r + 1) by omega,
        show 2 * G - 3 + (r + 2) = 2 * G - 1 + r by omega] at r1 r2 ev
      rw [show G - 1 + (r + 2) + 2 * q = G - 1 + r + 2 * q + 2 by omega] at r1 r2 cw ev ⊢
      rw [show G - 1 + (r + 1) + 2 * q = G - 1 + r + 2 * q + 1 by omega] at x
      rw [show G - 1 + r + 2 * q + 2 - 1 = G - 1 + r + 2 * q + 1 by omega] at r1 cw ev
      unfold Late at x y
      rw [show G - 1 + r + 2 * q + 1 + 1 = G - 1 + r + 2 * q + 2 by omega] at x
      rcases Nat.mod_two_eq_zero_or_one r with g | g
      · exact ev (by omega) (by omega) (by omega)
      · have cw := cw (by omega) (by omega)
        have x' := x.1 (by omega)
        clear ev x c a b4 b3 b3' b2 ih
        rcases (show r % 4 = 1 ∨ r % 4 = 3 by omega) with g4 | g4
        · have y' := (y.2.1 g4).2
          clear y
          have r1 : W X s G (2 * G - 1 + (r + 2)) (G - 1 + r + 2 * q + 2) + 1 = q := by omega
          have r2 : W X s G (2 * G - 1 + (r + 2)) (G - 1 + r + 2 * q + 2 + 1) = 0 := by omega
          exact ⟨fun _ => by omega, fun _ => by omega, fun _ => ⟨r1, r2⟩⟩
        · have y' := (y.2.2 g4).2
          clear y
          have r1 : W X s G (2 * G - 1 + (r + 2)) (G - 1 + r + 2 * q + 2) + 2 = q := by omega
          have r2 : W X s G (2 * G - 1 + (r + 2)) (G - 1 + r + 2 * q + 2 + 1) + 1 = q := by omega
          exact ⟨fun _ => by omega, fun _ => ⟨r1, r2⟩, fun _ => by omega⟩

/-! ### The next pause -/

/-- The data of the right side at the first tick `s` of a pause. -/
structure St (q : Nat) (X : Nat → Nat → Nat) (s G d : Nat) : Prop where
  z : ∀ j, j ≤ G → X s j = 0
  nz : X s (G + 1) ≠ 0
  d1 : d ≤ 1
  dl : d = 0 ↔ X (s + q) (G + q) = 0

theorem St.go (hX : HalfPlane q X) (hq : 3 ≤ q) (z : ∀ j, j ≤ G → X s j = 0) (nz : X s (G + 1) ≠ 0)
    (t : ∀ i, i < q → X (s + i) (G + i + 1) ≠ 0 ∨ X (s + i) (G + i + 2) ≠ 0) : St q X s G 0 := by
  refine ⟨z, nz, by omega, fun _ => ?_, fun _ => rfl⟩
  have := round_zero hq (adds_right hX s G) (k0 := 0) (Nat.le_refl _) (z _ (Nat.le_refl _))
    (fun i hi => by simpa only [Nat.zero_add] using t i hi)
  simpa only [Nat.zero_add] using this

theorem St.stop (hX : HalfPlane q X) (hq : 3 ≤ q) (z : ∀ j, j ≤ G → X s j = 0) (nz : X s (G + 1) ≠ 0)
    {i : Nat} (hi : i < q) (t : X (s + i) (G + i + 1) = 0 ∧ X (s + i) (G + i + 2) = 0) : St q X s G 1 := by
  have := round_ne hq (adds_right hX s G) (k0 := 0) (Nat.le_refl _) (z _ (Nat.le_refl _)) (Or.inl nz) hi
    (by simpa only [Nat.zero_add] using t)
  simp only [Nat.zero_add] at this
  exact ⟨z, nz, by omega, fun g => by omega, fun g => absurd g this⟩

theorem St.some (z : ∀ j, j ≤ G → X s j = 0) (nz : X s (G + 1) ≠ 0) : ∃ d, St q X s G d := by
  by_cases g : X (s + q) (G + q) = 0
  · exact ⟨0, z, nz, by omega, fun _ => g, fun _ => rfl⟩
  · exact ⟨1, z, nz, by omega, fun e => by omega, fun e => absurd e g⟩

/-- After a climb `1, ..., q - 1` the cells `0, ..., q - 2` are `0`. -/
theorem climbed (hX : HalfPlane q X) (hq : 3 ≤ q) {a : Nat} (ci : ∀ i, i + 1 < q → X (a + i) 0 = i + 1)
    (ce : X (a + (q - 1)) 0 = 0) : ∀ c, c ≤ q - 2 → X (a + (q - 1)) c = 0 := by
  intro c hc
  rcases Nat.eq_zero_or_pos c with g | g
  · subst g; exact ce
  · obtain ⟨i, hi, i1⟩ : ∃ i, i + c + 1 = q ∧ 1 ≤ i := ⟨q - 1 - c, by omega, by omega⟩
    have A := adds_right hX (a + i) 0
    simp only [Nat.zero_add] at A
    have w := color_wall hX (a := a + (i - 1)) (k := i) (K := c) i1 (by omega)
      (by have := ci (i - 1) (by omega); omega)
    have t : ∀ k, k < c → X (a + i + k) (k + 1) ≠ 0 := fun k hk => by
      have := (w (k + 1) (by omega)).1
      rw [show a + (i - 1) + (k + 1) = a + i + k by omega] at this
      omega
    have u0 : X (a + i + 0) 0 = i + 1 := ci i (by omega)
    have v := ticks A (k0 := 0) (n := c - 1) (Nat.le_refl _) (by simp only [u0]; omega)
      (fun k _ h2 => Or.inl (t k (by omega))) (c - 1) (Nat.le_refl _)
    simp only [Nat.zero_add, u0] at v
    have r := A (c - 1) (by omega)
    have := t (c - 1) (by omega)
    simp only [show c - 1 + 1 = c by omega] at r this
    rw [show a + (q - 1) = a + i + c by omega]
    omega

/-- News travels one cell per tick. -/
theorem cone (hX : HalfPlane q X) (z : ∀ j, j ≤ G → X s j = 0) (c0 : ∀ k, k < m → X (s + k) 0 = 0) :
    ∀ k, k ≤ m → ∀ c, (c = 0 → k < m) → c + k ≤ G → X (s + k) c = 0 := by
  intro k
  induction k with
  | zero => intro _ c _ hc; exact z c (by omega)
  | succ k ih =>
    intro hk c c1 hc
    cases c with
    | zero => exact c0 _ (c1 rfl)
    | succ c =>
      have h1 := ih (by omega) c (by omega) (by omega)
      have h2 := ih (by omega) (c + 1) (by omega) (by omega)
      have h3 := ih (by omega) (c + 2) (by omega) (by omega)
      have r := f_spec (hX.lt (s + k) c) (X (s + k) (c + 1)) (X (s + k) (c + 2))
      rw [← hX.rule] at r
      show X (s + k + 1) (c + 1) = 0
      omega

/-- If the right side is `0` far enough, the diagonal of color `1` stops at once. -/
theorem front (hX : HalfPlane q X) (hq : 3 ≤ q) (z : ∀ j, j ≤ m + 2 → X s j = 0)
    (c0 : ∀ k, k < m → X (s + k) 0 = 0) (c1 : X (s + m) 0 = 1) : X (s + m + (q - 1)) (q - 1) ≠ 0 := by
  have h1 := cone hX z c0 m (Nat.le_refl _) 1 (by omega) (by omega)
  have h2 := cone hX z c0 m (Nat.le_refl _) 2 (by omega) (by omega)
  have A := adds_right hX (s + m) 0
  simp only [Nat.zero_add] at A
  have a := A 0 (Nat.le_refl _)
  simp only [Nat.zero_add, Nat.add_zero, h1, h2, c1] at a
  have w := wall A (k0 := 1) (n := q - 2) (by omega) (by show 1 ≤ X (s + m + 1) 1; omega)
    (by show X (s + m + 1) 1 + (q - 2) < q; omega) (q - 2) (Nat.le_refl _)
  simp only [show 1 + (q - 2) = q - 1 by omega] at w
  omega

/-- Cell `1` beside the pause: it is `0` during the first `G` ticks and not `0` later. -/
theorem Block.vis (h : Block q X s G m d) {k : Nat} (hk : k < m) : X (s + k) 1 = 0 ↔ k < G := by
  have hG := h.hG
  have hq := h.hq
  have hd := h.d1
  constructor
  · intro g
    apply Classical.byContradiction
    intro g'
    obtain ⟨r, rfl⟩ : ∃ r, k = G + r := ⟨k - G, by omega⟩
    have c : ∃ e, Cnt q (W X s G (2 * G - 1 + r)) (G - 1 + r) (G - 1 + r) e := by
      by_cases l : (G + d) % 2 = 0
      · exact ⟨0, h.zone2 r (by omega) 0 (by omega) (fun _ => rfl) (fun g => by omega)⟩
      · exact ⟨r % 2, h.zone2 r (by omega) _ (by omega) (fun g => by omega) (fun _ => rfl)⟩
    obtain ⟨e, c⟩ := c
    have := c.v (G + r) (by omega) (by omega)
    unfold W at this
    rw [show G + (G + r) - (2 * G - 1 + r) = 1 by omega] at this
    omega
  · intro g
    exact cone h.hX h.z h.c0 k (by omega) 1 (by omega) (by omega)

/-- The transition table: from the data `G`, `d` and the length `m` of the pause to the next data. -/
def Next (q G d m G' d' : Nat) : Prop :=
  (m + 2 ≤ G → G' + 2 = q ∧ d' = (G + m + 1) % 2) ∧ (m + 1 = G → G' + 1 = q ∧ d' = 0) ∧
    (G ≤ m → (G + d) % 2 = 0 → G' = q ∧ d' = 0) ∧
    (G ≤ m → (G + d) % 2 = 1 → (m - G) % 2 = 1 → G' + 1 = q ∧ d' = 0) ∧
    (G ≤ m → (G + d) % 2 = 1 → (m - G) % 4 = 0 → G' = q + 1 ∧ d' = 0) ∧
    (G ≤ m → (G + d) % 2 = 1 → (m - G) % 4 = 2 → G' = q + 1 ∧ d' = 1)

theorem Next.cases (q G d m : Nat) : ∃ g e, g ≤ q + 1 ∧ q ≤ g + 2 ∧
    ∀ {G' d' : Nat}, Next q G d m G' d' → 3 ≤ q → G' = g ∧ d' = e := by
  rcases (show m + 2 ≤ G ∨ m + 1 = G ∨ G ≤ m by omega) with g | g | g
  · exact ⟨q - 2, (G + m + 1) % 2, by omega, by omega, fun h hq => by have := h.1 g; omega⟩
  · exact ⟨q - 1, 0, by omega, by omega, fun h hq => by have := h.2.1 g; omega⟩
  · rcases Nat.mod_two_eq_zero_or_one (G + d) with l | l
    · exact ⟨q, 0, by omega, by omega, fun h hq => h.2.2.1 g l⟩
    · rcases (show (m - G) % 2 = 1 ∨ (m - G) % 4 = 0 ∨ (m - G) % 4 = 2 by omega) with r | r | r
      · exact ⟨q - 1, 0, by omega, by omega, fun h hq => by have := h.2.2.2.1 g l r; omega⟩
      · exact ⟨q + 1, 0, by omega, by omega, fun h hq => h.2.2.2.2.1 g l r⟩
      · exact ⟨q + 1, 1, by omega, by omega, fun h hq => h.2.2.2.2.2 g l r⟩

theorem Block.cell (_ : Block q X s G m d) {j i c : Nat} (e : c + j = G + m + (q - 1) + i) :
    X (s + m + (q - 1) + i) c = W X s G j (m + (q - 1) + i) := by
  unfold W
  rw [show G + (m + (q - 1) + i) - j = c by omega, show s + (m + (q - 1) + i) = s + m + (q - 1) + i by omega]

/-- The diagonal of color `1` counts too. -/
theorem Block.one (h : Block q X s G m d) :
    W X s G (G + m) m = 1 ∧ Adds q (W X s G (G + m)) (W X s G (G + m - 1)) (W X s G (G + m - 2)) m := by
  have hG := h.hG
  constructor
  · unfold W
    rw [Nat.sub_self]
    exact h.ci 0 (by have := h.hq; omega)
  · have := adds h.hX s G (G + m - 2) (b := m) (by omega)
    rwa [show G + m - 2 + 2 = G + m by omega, show G + m - 2 + 1 = G + m - 1 by omega] at this

/-- If it does not stop, cell `q - 1` is `0` when the next pause starts. -/
theorem Block.wiped (h : Block q X s G m d)
    (t : ∀ k, m ≤ k → k < m + (q - 1) → W X s G (G + m - 1) k ≠ 0 ∨ W X s G (G + m - 2) k ≠ 0) :
    ∀ j, j ≤ q - 1 → X (s + m + (q - 1)) j = 0 := by
  intro j hj
  have hq := h.hq
  rcases Nat.lt_or_ge j (q - 1) with g | g
  · exact climbed h.hX hq h.ci h.ce j (by omega)
  · obtain rfl : j = q - 1 := by omega
    obtain ⟨u0, A⟩ := h.one
    have v := ticks A (k0 := m) (n := q - 2) (Nat.le_refl _) (by omega) (fun k h1 h2 => t k h1 (by omega))
      (q - 2) (Nat.le_refl _)
    have r := A (m + (q - 2)) (by omega)
    have := t (m + (q - 2)) (by omega) (by omega)
    rw [show m + (q - 2) + 1 = m + (q - 1) by omega] at r
    have e := h.cell (j := G + m) (i := 0) (c := q - 1) (by omega)
    simp only [Nat.add_zero] at e
    rw [e]
    omega

/-- Short pause. -/
theorem Block.next1 (h : Block q X s G m d) (g : m + 2 ≤ G) (b : G ≤ q + 1) :
    St q X (s + m + (q - 1)) (q - 2) ((G + m + 1) % 2) ∧ Near q X (s + m + (q - 1)) (q - 2) := by
  have hq := h.hq
  have hG := h.hG
  have hm := h.hm
  obtain ⟨u0, A⟩ := h.one
  obtain ⟨t, e, te, e1⟩ : ∃ t e, G + m = 2 * t + e ∧ e ≤ 1 := ⟨(G + m) / 2, (G + m) % 2, by omega, by omega⟩
  have F : (∀ k, m ≤ k → k < t → W X s G (G + m - 1) k = 0 ∧ W X s G (G + m - 2) k = 0) ∧
      (∀ k, t ≤ k → k < t + q - 1 → W X s G (G + m - 1) k ≠ 0 ∨ W X s G (G + m - 2) k ≠ 0) ∧
      (e = 0 → W X s G (G + m - 1) (t + q - 1) = 0) ∧ (e = 1 → W X s G (G + m - 1) (t + q - 1) ≠ 0) := by
    rcases (show (e = 0 ∧ t = 2) ∨ (e = 0 ∧ 3 ≤ t) ∨ (e = 1 ∧ t = 2) ∨ (e = 1 ∧ 3 ≤ t) by omega) with
      ⟨e0, t2⟩ | ⟨e0, t3⟩ | ⟨e1, t2⟩ | ⟨e1, t3⟩
    · obtain ⟨_, hB, _, _, _, hA, Aq1, _⟩ := h.first
      rw [show G + m - 1 = 3 by omega, show G + m - 2 = 2 by omega]
      refine ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_, fun _ => ?_, fun g => by omega⟩
      · have := hA k (by omega) (by omega)
        have := hB k (by omega) (by omega)
        omega
      · have := hA k (by omega) (by omega)
        omega
      · rw [show t + q - 1 = q + 1 by omega]; exact Aq1
    · have cx := (h.zone1 (t - 3)).2 (by omega) (by omega)
      have cy := (h.zone1 (t - 3)).1 (by omega) (by omega) _ rfl
      rw [show 2 * (t - 3) + 5 = G + m - 1 by omega, show t - 3 + 2 = t - 1 by omega] at cx
      rw [show 2 * (t - 3) + 4 = G + m - 2 by omega, show t - 3 + 2 = t - 1 by omega] at cy
      refine ⟨fun k h1 h2 => ⟨cx.z k (by omega) (by omega), cy.z k (by omega) (by omega)⟩, fun k h1 h2 => ?_,
        fun _ => ?_, fun g => by omega⟩
      · have := cx.v k (by omega) (by omega)
        omega
      · have := cx.e0 rfl
        rwa [show t - 1 + q = t + q - 1 by omega] at this
    · have cx : Cnt q (W X s G 4) (4 - G) 2 ((0 + d) % 2) := (h.zone1 0).1 (by omega) (by omega) _ rfl
      obtain ⟨_, _, _, _, A0, hA, _⟩ := h.first
      rw [show G + m - 1 = 4 by omega, show G + m - 2 = 3 by omega]
      refine ⟨fun k h1 h2 => ⟨cx.z k (by omega) (by omega), ?_⟩, fun k h1 h2 => ?_, fun g => by omega, fun _ => ?_⟩
      · have := hA k (by omega) (by omega)
        omega
      · rcases Nat.eq_or_lt_of_le h1 with g | g
        · have := hA k (by omega) (by omega)
          omega
        · have := cx.v k (by omega) (by omega)
          omega
      · have := cx.v (t + q - 1) (by omega) (by omega)
        omega
    · have cx := (h.zone1 (t - 2)).1 (by omega) (by omega) _ rfl
      have cy := (h.zone1 (t - 3)).2 (by omega) (by omega)
      rw [show 2 * (t - 2) + 4 = G + m - 1 by omega, show t - 2 + 2 = t by omega] at cx
      rw [show 2 * (t - 3) + 5 = G + m - 2 by omega, show t - 3 + 2 = t - 1 by omega] at cy
      refine ⟨fun k h1 h2 => ⟨cx.z k (by omega) (by omega), cy.z k (by omega) (by omega)⟩, fun k h1 h2 => ?_,
        fun g => by omega, fun _ => ?_⟩
      · have := cy.v k (by omega) (by omega)
        omega
      · have := cx.v (t + q - 1) (by omega) (by omega)
        omega
  obtain ⟨F0, F1, F2, F3⟩ := F
  have hh := holds A (k0 := m) (n := t - m) (Nat.le_refl _) (fun k h1 h2 => F0 k h1 (by omega))
  have ut := hh (t - m) (Nat.le_refl _)
  rw [show m + (t - m) = t by omega, u0] at ut
  have tt := ticks A (k0 := t) (n := q - 2) (by omega) (by omega) (fun k h1 h2 => F1 k h1 (by omega))
  have U : ∀ k, m ≤ k → k < t + q - 1 → W X s G (G + m) k ≠ 0 := by
    intro k h1 h2
    rcases Nat.lt_or_ge k t with g' | g'
    · have := hh (k - m) (by omega)
      rw [show m + (k - m) = k by omega] at this
      omega
    · have := tt (k - t) (by omega)
      rw [show t + (k - t) = k by omega] at this
      omega
  have U0 : W X s G (G + m) (t + q - 1) = 0 := by
    have := tt (q - 2) (Nat.le_refl _)
    have r := A (t + (q - 2)) (by omega)
    have := F1 (t + (q - 2)) (by omega) (by omega)
    rw [show t + (q - 2) + 1 = t + q - 1 by omega] at r
    omega
  have z := climbed h.hX hq h.ci h.ce
  have nz : X (s + m + (q - 1)) (q - 2 + 1) ≠ 0 := by
    have e := h.cell (j := G + m) (i := 0) (c := q - 2 + 1) (by omega)
    simp only [Nat.add_zero] at e
    rw [e]
    exact U _ (by omega) (by omega)
  rcases Nat.eq_zero_or_pos e with e0 | e0
  · rw [show (G + m + 1) % 2 = 1 by omega]
    have st := St.stop h.hX hq z nz (i := t - m) (by omega) ⟨?_, ?_⟩
    · exact ⟨st, Or.inl fun g => by have := st.dl.2 g; omega⟩
    · rw [h.cell (j := G + m) (by omega), show m + (q - 1) + (t - m) = t + q - 1 by omega]
      exact U0
    · rw [h.cell (j := G + m - 1) (by omega), show m + (q - 1) + (t - m) = t + q - 1 by omega]
      exact F2 e0
  · rw [show (G + m + 1) % 2 = 0 by omega]
    have f3 := F3 (by omega)
    have r := A (t + q - 1) (by omega)
    rw [show t + q - 1 + 1 = t + q by omega] at r
    have w := wall A (k0 := t + q) (n := q - 2) (by omega) (by omega) (by omega)
    refine ⟨St.go h.hX hq z nz (fun i hi => ?_), Or.inr ?_⟩
    rotate_left
    · rw [h.cell (j := G + m) (by omega)]
      have := w (m + (q - 1) + q - (t + q)) (by omega)
      rw [show t + q + (m + (q - 1) + q - (t + q)) = m + (q - 1) + q by omega] at this
      omega
    rw [h.cell (j := G + m) (by omega), h.cell (j := G + m - 1) (by omega)]
    rcases Nat.lt_trichotomy (m + (q - 1) + i) (t + q - 1) with g' | g' | g'
    · exact Or.inl (U _ (by omega) g')
    · rw [g']; exact Or.inr f3
    · have w := w (m + (q - 1) + i - (t + q)) (by omega)
      rw [show t + q + (m + (q - 1) + i - (t + q)) = m + (q - 1) + i by omega] at w
      omega

theorem Block.next2 (h : Block q X s G m d) (n : 4 ≤ G ∨ Near q X s G) (g : m + 1 = G) :
    St q X (s + m + (q - 1)) (q - 1) 0 := by
  have hq := h.hq
  have hG := h.hG
  have c2 := h.last (by omega) rfl
  have c3 := h.last3 n (by omega)
  rw [show 2 * G - 2 = G + m - 1 by omega] at c2
  rw [show 2 * G - 3 = G + m - 2 by omega] at c3
  have nz : W X s G (G + m - 1) (m + (q - 1)) ≠ 0 := by
    have := c2.v (m + (q - 1)) (by omega) (by omega)
    omega
  refine St.go h.hX hq (h.wiped fun k h1 h2 => ?_) ?_ (fun i hi => ?_)
  · rcases Nat.eq_or_lt_of_le h1 with g' | g'
    · have := c3.v k (by omega) (by omega)
      omega
    · have := c2.v k (by omega) (by omega)
      omega
  · have e := h.cell (j := G + m - 1) (i := 0) (c := q - 1 + 1) (by omega)
    simp only [Nat.add_zero] at e
    rw [e]; exact nz
  · rw [h.cell (j := G + m - 1) (by omega), h.cell (j := G + m - 2) (by omega)]
    rcases Nat.eq_zero_or_pos i with g' | g'
    · subst g'; exact Or.inl nz
    · have := c3.w (m + (q - 1) + i) (by omega) (by omega)
      omega

theorem Block.next5 (h : Block q X s G m d) (l : (G + d) % 2 = 1) (g : G ≤ m) (r2 : (m - G) % 2 = 1) :
    St q X (s + m + (q - 1)) (q - 1) 0 := by
  have hq := h.hq
  have hG := h.hG
  obtain ⟨r, hr⟩ : ∃ r, r + G = m := ⟨m - G, by omega⟩
  have x := h.zone2 r (by omega) 1 (by omega) (fun g => by omega) (fun _ => by omega)
  have y := h.zone2 (r - 1) (by omega) 0 (by omega) (fun g => by omega) (fun _ => by omega)
  rw [show 2 * G - 1 + r = G + m - 1 by omega, show G - 1 + r = m - 1 by omega] at x
  rw [show 2 * G - 1 + (r - 1) = G + m - 2 by omega, show G - 1 + (r - 1) = m - 2 by omega] at y
  have nz : W X s G (G + m - 1) (m + (q - 1)) ≠ 0 := by
    have := x.e1 rfl
    rw [show m - 1 + q = m + (q - 1) by omega] at this
    omega
  refine St.go h.hX hq (h.wiped fun k h1 h2 => ?_) ?_ (fun i hi => ?_)
  · have := x.v k (by omega) (by omega)
    omega
  · have e := h.cell (j := G + m - 1) (i := 0) (c := q - 1 + 1) (by omega)
    simp only [Nat.add_zero] at e
    rw [e]; exact nz
  · rw [h.cell (j := G + m - 1) (by omega), h.cell (j := G + m - 2) (by omega)]
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with g' | g' | g'
    · subst g'; exact Or.inl nz
    · have := y.w (m + (q - 1) + i) (by omega) (by omega)
      omega
    · have := x.w (m + (q - 1) + i) (by omega) (by omega)
      omega

theorem Block.beyond2 (h : Block q X s G m d) (l : (G + d) % 2 = 0) (hm : G ≤ m) :
    W X s G (2 * G - 2) (G - 1 + 2 * q) ≠ 0 := by
  have hG := h.hG
  have c2 := h.last (by omega) (e := 1) (by omega)
  have a2 : Adds q (W X s G (2 * G - 2)) (W X s G (2 * G - 3)) (W X s G (2 * G - 4)) (G - 2) := by
    have := adds h.hX s G (2 * G - 4) (b := G - 2) (by omega)
    rwa [show 2 * G - 4 + 2 = 2 * G - 2 by omega, show 2 * G - 4 + 1 = 2 * G - 3 by omega] at this
  exact c2.beyond h.hq a2 (by omega)

theorem Block.next4 (h : Block q X s G m d) (n : 4 ≤ G ∨ Near q X s G) (l : (G + d) % 2 = 0) (g : G ≤ m) :
    St q X (s + m + (q - 1)) q 0 := by
  have hq := h.hq
  have hG := h.hG
  obtain ⟨r, hr⟩ : ∃ r, r + G = m := ⟨m - G, by omega⟩
  have x := h.zone2 r (by omega) 0 (by omega) (fun _ => rfl) (fun g => by omega)
  rw [show 2 * G - 1 + r = G + m - 1 by omega, show G - 1 + r = m - 1 by omega] at x
  have z : ∀ j, j ≤ q → X (s + m + (q - 1)) j = 0 := by
    intro j hj
    rcases Nat.lt_or_ge j q with g' | g'
    · exact h.wiped (fun k h1 h2 => by have := x.v k (by omega) (by omega); omega) j (by omega)
    · have e := h.cell (j := G + m - 1) (i := 0) (c := j) (by omega)
      have := x.e0 rfl
      rw [show m - 1 + q = m + (q - 1) by omega] at this
      simp only [Nat.add_zero] at e
      rw [e, this]
  have t : ∀ i, i < q → W X s G (G + m - 2) (m + (q - 1) + i) ≠ 0 ∨ W X s G (G + m - 3) (m + (q - 1) + i) ≠ 0 := by
    intro i hi
    rcases (show r = 0 ∨ 1 ≤ r by omega) with g' | g'
    · have y := h.last (by omega) (e := 1) (by omega)
      have w := h.last3 n (by omega)
      rw [show 2 * G - 2 = G + m - 2 by omega] at y
      rw [show 2 * G - 3 = G + m - 3 by omega] at w
      rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with g' | g' | g'
      · have := y.e1 rfl
        rw [show G - 1 + q = m + (q - 1) + i by omega] at this
        omega
      · have := w.w (m + (q - 1) + i) (by omega) (by omega)
        omega
      · have := y.w (m + (q - 1) + i) (by omega) (by omega)
        omega
    · have y := h.zone2 (r - 1) (by omega) 0 (by omega) (fun _ => rfl) (fun g => by omega)
      rw [show 2 * G - 1 + (r - 1) = G + m - 2 by omega, show G - 1 + (r - 1) = m - 2 by omega] at y
      rcases Nat.lt_or_ge i (q - 1) with g2 | g2
      · have := y.w (m + (q - 1) + i) (by omega) (by omega)
        omega
      · right
        rcases (show r = 1 ∨ 2 ≤ r by omega) with g3 | g3
        · have := h.beyond2 l g
          rwa [show 2 * G - 2 = G + m - 3 by omega, show G - 1 + 2 * q = m + (q - 1) + i by omega] at this
        · have := (h.locked l (r - 2) (by omega)).2
          rw [show 2 * G - 1 + (r - 2) = G + m - 3 by omega,
            show G - 1 + (r - 2) + 2 * q + 1 = m + (q - 1) + i by omega] at this
          omega
  refine St.go h.hX hq z ?_ (fun i hi => ?_)
  · have e := h.cell (j := G + m - 2) (i := 0) (c := q + 1) (by omega)
    simp only [Nat.add_zero] at e
    rw [e]
    have t0 := t 0 (by omega)
    simp only [Nat.add_zero] at t0
    rcases (show r = 0 ∨ 1 ≤ r by omega) with g' | g'
    · have y := (h.last (by omega) (e := 1) (by omega)).e1 rfl
      rw [show 2 * G - 2 = G + m - 2 by omega, show G - 1 + q = m + (q - 1) by omega] at y
      omega
    · have y := (h.zone2 (r - 1) (by omega) 0 (by omega) (fun _ => rfl) (fun g => by omega)).w (m + (q - 1))
        (by omega) (by omega)
      rw [show 2 * G - 1 + (r - 1) = G + m - 2 by omega] at y
      omega
  · rw [h.cell (j := G + m - 2) (by omega), h.cell (j := G + m - 3) (by omega)]
    exact t i hi

/-- Long pause, period 2, even length. -/
theorem Block.next6 (h : Block q X s G m d) (n : 4 ≤ G ∨ Near q X s G) (l : (G + d) % 2 = 1) (g : G ≤ m)
    (r2 : (m - G) % 2 = 0) :
    ((m - G) % 4 = 0 → St q X (s + m + (q - 1)) (q + 1) 0) ∧ ((m - G) % 4 = 2 → St q X (s + m + (q - 1)) (q + 1) 1) := by
  have hq := h.hq
  have hG := h.hG
  obtain ⟨r, hr⟩ : ∃ r, r + G = m := ⟨m - G, by omega⟩
  have x := h.zone2 r (by omega) 0 (by omega) (fun _ => rfl) (fun g => by omega)
  rw [show 2 * G - 1 + r = G + m - 1 by omega, show G - 1 + r = m - 1 by omega] at x
  have y0 : W X s G (G + m - 2) (m + (q - 1)) = 0 := by
    rcases (show r = 0 ∨ 2 ≤ r by omega) with g' | g'
    · have := (h.last (by omega) (e := 0) (by omega)).e0 rfl
      rwa [show 2 * G - 2 = G + m - 2 by omega, show G - 1 + q = m + (q - 1) by omega] at this
    · have := (h.zone2 (r - 1) (by omega) 1 (by omega) (fun g => by omega) (fun _ => by omega)).w (m + (q - 1))
        (by omega) (by omega)
      rw [show 2 * G - 1 + (r - 1) = G + m - 2 by omega] at this
      omega
  have z : ∀ j, j ≤ q + 1 → X (s + m + (q - 1)) j = 0 := by
    intro j hj
    rcases (show j < q ∨ j = q ∨ j = q + 1 by omega) with g' | g' | g'
    · exact h.wiped (fun k h1 h2 => by have := x.v k (by omega) (by omega); omega) j (by omega)
    · have e := h.cell (j := G + m - 1) (i := 0) (c := j) (by omega)
      have := x.e0 rfl
      rw [show m - 1 + q = m + (q - 1) by omega] at this
      simp only [Nat.add_zero] at e
      rw [e, this]
    · have e := h.cell (j := G + m - 2) (i := 0) (c := j) (by omega)
      simp only [Nat.add_zero] at e
      rw [e, y0]
  have cE : ∀ i, X (s + m + (q - 1) + i) (q + 1 + i + 1) = W X s G (G + m - 3) (m + (q - 1) + i) :=
    fun i => h.cell (by omega)
  have cH : ∀ i, X (s + m + (q - 1) + i) (q + 1 + i + 2) = W X s G (G + m - 4) (m + (q - 1) + i) :=
    fun i => h.cell (by omega)
  rcases (show r = 0 ∨ 2 ≤ r by omega) with g' | g'
  · refine ⟨fun _ => ?_, fun g => by omega⟩
    have w := h.last3 n (by omega)
    rw [show 2 * G - 3 = G + m - 3 by omega] at w
    have b := (h.base n l g).1
    rw [show 2 * G - 4 = G + m - 4 by omega] at b
    refine St.go h.hX hq z ?_ (fun i hi => ?_)
    · have := w.w (m + (q - 1)) (by omega) (by omega)
      have e := cE 0
      simp only [Nat.add_zero] at e
      omega
    · rw [cE, cH]
      rcases Nat.lt_or_ge i (q - 1) with g2 | g2
      · have := w.w (m + (q - 1) + i) (by omega) (by omega)
        omega
      · rw [show G - 2 + 2 * q = m + (q - 1) + i by omega] at b
        exact Or.inr b
  · have w := h.zone2 (r - 2) (by omega) 0 (by omega) (fun _ => rfl) (fun g => by omega)
    have p := (h.period2 n l (r - 2) (by omega)).1 (by omega)
    rw [show 2 * G - 1 + (r - 2) = G + m - 3 by omega] at w p
    rw [show G - 1 + (r - 2) + 2 * q = m + (q - 1) + (q - 2) by omega] at p
    have nz : X (s + m + (q - 1)) (q + 1 + 1) ≠ 0 := by
      have := w.w (m + (q - 1)) (by omega) (by omega)
      have e := cE 0
      simp only [Nat.add_zero] at e
      omega
    constructor
    · intro r4
      have b := (h.period2 n l (r - 3) (by omega)).2.1 (by omega)
      rw [show 2 * G - 1 + (r - 3) = G + m - 4 by omega,
        show G - 1 + (r - 3) + 2 * q + 1 = m + (q - 1) + (q - 2) by omega] at b
      refine St.go h.hX hq z nz (fun i hi => ?_)
      rw [cE, cH]
      rcases (show i < q - 2 ∨ i = q - 2 ∨ i = q - 2 + 1 by omega) with g2 | g2 | g2
      · have := w.w (m + (q - 1) + i) (by omega) (by omega)
        omega
      · subst g2
        omega
      · subst g2
        rw [show m + (q - 1) + (q - 2 + 1) = m + (q - 1) + (q - 2) + 1 by omega]
        omega
    · intro r4
      refine St.stop h.hX hq z nz (i := q - 2) (by omega) ⟨?_, ?_⟩
      · rw [cE]; exact p.1
      · rw [cH]
        rcases (show r = 2 ∨ 3 < r by omega) with g3 | g3
        · have := (h.base n l g).2.2.2
          rwa [show 2 * G - 2 = G + m - 4 by omega, show G - 1 + 2 * q = m + (q - 1) + (q - 2) by omega] at this
        · have b := (h.period2 n l (r - 3) (by omega)).2.2 (by omega)
          rw [show 2 * G - 1 + (r - 3) = G + m - 4 by omega,
            show G - 1 + (r - 3) + 2 * q + 1 = m + (q - 1) + (q - 2) by omega] at b
          exact b.2

/-- **The transition table.** -/
theorem Block.next (h : Block q X s G m d) (n : 4 ≤ G ∨ Near q X s G) (b : m + 2 ≤ G → G ≤ q + 1) :
    ∃ G' d', Next q G d m G' d' ∧ St q X (s + m + (q - 1)) G' d' ∧
      (q ≤ G' + 1 ∨ Near q X (s + m + (q - 1)) G') := by
  have hq := h.hq
  rcases (show m + 2 ≤ G ∨ m + 1 = G ∨ G ≤ m by omega) with g | g | g
  · obtain ⟨st, n'⟩ := h.next1 g (b g)
    exact ⟨_, _, ⟨fun _ => ⟨by omega, rfl⟩, fun _ => by omega, fun _ => by omega, fun _ => by omega,
      fun _ => by omega, fun _ => by omega⟩, st, Or.inr n'⟩
  · exact ⟨_, _, ⟨fun _ => by omega, fun _ => ⟨by omega, rfl⟩, fun _ => by omega, fun _ => by omega,
      fun _ => by omega, fun _ => by omega⟩, h.next2 n g, Or.inl (by omega)⟩
  · rcases Nat.mod_two_eq_zero_or_one (G + d) with l | l
    · exact ⟨_, _, ⟨fun _ => by omega, fun _ => by omega, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => by omega,
        fun _ _ => by omega, fun _ _ => by omega⟩, h.next4 n l g, Or.inl (by omega)⟩
    · rcases (show (m - G) % 2 = 1 ∨ (m - G) % 4 = 0 ∨ (m - G) % 4 = 2 by omega) with r | r | r
      · exact ⟨_, _, ⟨fun _ => by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ _ => ⟨by omega, rfl⟩,
          fun _ _ _ => by omega, fun _ _ _ => by omega⟩, h.next5 l g r, Or.inl (by omega)⟩
      · exact ⟨_, _, ⟨fun _ => by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega,
          fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => by omega⟩, (h.next6 n l g (by omega)).1 r, Or.inl (by omega)⟩
      · exact ⟨_, _, ⟨fun _ => by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega,
          fun _ _ _ => by omega, fun _ _ _ => ⟨rfl, rfl⟩⟩, (h.next6 n l g (by omega)).2 r, Or.inl (by omega)⟩

/-- Without `Near` at least the range of the next `G` is known. -/
theorem Block.weak (h : Block q X s G m d) (b : m + 2 ≤ G → G ≤ q + 1) :
    ∃ G' d', St q X (s + m + (q - 1)) G' d' ∧ q ≤ G' + 2 ∧ G' ≤ q + 1 ∧
      (q ≤ G' + 1 ∨ Near q X (s + m + (q - 1)) G') := by
  have hq := h.hq
  have hG := h.hG
  have three : G = 3 → W X s G (2 * G - 3) 2 = 1 ∧ W X s G (2 * G - 3) (q + 2) = 1 := by
    intro g
    subst g
    obtain ⟨_, _, _, _, _, hA, _, Aq2, _⟩ := h.first
    exact ⟨hA 2 (by omega) (by omega), Aq2⟩
  rcases (show m + 2 ≤ G ∨ m + 1 = G ∨ G ≤ m by omega) with g | g | g
  · obtain ⟨st, n'⟩ := h.next1 g (b g)
    exact ⟨_, _, st, by omega, by omega, Or.inr n'⟩
  · have c2 := h.last (by omega) rfl
    rw [show 2 * G - 2 = G + m - 1 by omega] at c2
    have y : W X s G (G + m - 2) m = 1 := by
      rcases Nat.eq_or_lt_of_le hG with g3 | g3
      · have := (three g3.symm).1
        have e : m = 2 := by omega
        rw [show 2 * G - 3 = G + m - 2 by omega, e] at this
        rw [e]; exact this
      · have := (h.last3 (Or.inl g3) (by omega)).v m (by omega) (by omega)
        rw [show 2 * G - 3 = G + m - 2 by omega] at this
        omega
    have z := h.wiped (fun k h1 h2 => by
      rcases Nat.eq_or_lt_of_le h1 with g' | g'
      · subst g'; omega
      · have := c2.v k (by omega) (by omega)
        omega)
    have e := h.cell (j := G + m - 1) (i := 0) (c := q - 1 + 1) (by omega)
    simp only [Nat.add_zero] at e
    have := c2.v (m + (q - 1)) (by omega) (by omega)
    obtain ⟨d', st⟩ := St.some (q := q) z (by omega)
    exact ⟨_, d', st, by omega, by omega, Or.inl (by omega)⟩
  · obtain ⟨r, hr⟩ : ∃ r, r + G = m := ⟨m - G, by omega⟩
    have zone : ∀ r, r + G ≤ m → ∃ e, e ≤ 1 ∧ (r = 0 → e = 0) ∧
        Cnt q (W X s G (2 * G - 1 + r)) (G - 1 + r) (G - 1 + r) e := by
      intro r hr
      by_cases l : (G + d) % 2 = 0
      · exact ⟨0, by omega, fun _ => rfl, h.zone2 r hr 0 (by omega) (fun _ => rfl) (fun g => by omega)⟩
      · exact ⟨r % 2, by omega, fun g => by omega,
          h.zone2 r hr _ (by omega) (fun g => by omega) (fun _ => rfl)⟩
    obtain ⟨e, e1, _, x⟩ := zone r (by omega)
    rw [show 2 * G - 1 + r = G + m - 1 by omega] at x
    have z := h.wiped (fun k h1 h2 => by have := x.v k (by omega) (by omega); omega)
    have c1 := h.cell (j := G + m - 1) (i := 0) (c := q) (by omega)
    have c2 := h.cell (j := G + m - 2) (i := 0) (c := q + 1) (by omega)
    have c3 := h.cell (j := G + m - 3) (i := 0) (c := q + 2) (by omega)
    simp only [Nat.add_zero] at c1 c2 c3
    by_cases z1 : X (s + m + (q - 1)) q = 0
    · by_cases z2 : X (s + m + (q - 1)) (q + 1) = 0
      · have nz : X (s + m + (q - 1)) (q + 2) ≠ 0 := by
          rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with g' | g' | g'
          · rcases Nat.eq_or_lt_of_le hG with g3 | g3
            · have := (three g3.symm).2
              rw [show 2 * G - 3 = G + m - 3 by omega, show q + 2 = m + (q - 1) by omega] at this
              omega
            · have := (h.last3 (Or.inl g3) (by omega)).w (m + (q - 1)) (by omega) (by omega)
              rw [show 2 * G - 3 = G + m - 3 by omega] at this
              omega
          · obtain ⟨e, e1, e0, y⟩ := zone 0 (by omega)
            have := y.w (m + (q - 1)) (by omega) (by omega)
            rw [show 2 * G - 1 + 0 = G + m - 2 by omega] at this
            omega
          · obtain ⟨e, e1, _, y⟩ := zone (r - 2) (by omega)
            have := y.w (m + (q - 1)) (by omega) (by omega)
            rw [show 2 * G - 1 + (r - 2) = G + m - 3 by omega] at this
            omega
        obtain ⟨d', st⟩ := St.some (q := q) (X := X) (s := s + m + (q - 1)) (G := q + 1) (fun j hj => by
          rcases (show j ≤ q - 1 ∨ j = q ∨ j = q + 1 by omega) with g' | g' | g'
          · exact z j g'
          · rw [g']; exact z1
          · rw [g']; exact z2) nz
        exact ⟨_, d', st, by omega, by omega, Or.inl (by omega)⟩
      · obtain ⟨d', st⟩ := St.some (q := q) (X := X) (s := s + m + (q - 1)) (G := q) (fun j hj => by
          rcases (show j ≤ q - 1 ∨ j = q by omega) with g' | g'
          · exact z j g'
          · rw [g']; exact z1) z2
        exact ⟨_, d', st, by omega, by omega, Or.inl (by omega)⟩
    · obtain ⟨d', st⟩ := St.some (q := q) z (by rwa [show q - 1 + 1 = q by omega])
      exact ⟨_, d', st, by omega, by omega, Or.inl (by omega)⟩

end block

/-! ### Whole columns -/

/-- From tick `T` on the column rises by `1` modulo `q` or stays at `0`. -/
def Climbs (q : Nat) (c : Nat → Nat) (T : Nat) : Prop :=
  ∀ t, T ≤ t → (c t = 0 ∧ c (t + 1) = 0) ∨ (c t + 1 < q ∧ c (t + 1) = c t + 1) ∨ (c t + 1 = q ∧ c (t + 1) = 0)

/-- A pause of length `m` from tick `s` and the climb after it. -/
structure Pause (q : Nat) (c : Nat → Nat) (s m : Nat) : Prop where
  hm : 1 ≤ m
  c0 : ∀ k, k < m → c (s + k) = 0
  ci : ∀ i, i + 1 < q → c (s + m + i) = i + 1
  ce : c (s + m + (q - 1)) = 0

theorem pause {q : Nat} (hq : 3 ≤ q) {c : Nat → Nat} {T s : Nat} (hc : Climbs q c T) (hs : T ≤ s) (z : c s = 0)
    (one : ∃ t, s ≤ t ∧ c t = 1) : ∃ m, Pause q c s m := by
  obtain ⟨t, ht, h1⟩ := one
  obtain ⟨m, hm, min⟩ := Rule30FrontLaw.exists_least (P := fun n => c (s + n) ≠ 0)
    ⟨t - s, by show c (s + (t - s)) ≠ 0; rw [show s + (t - s) = t by omega]; omega⟩
  have m1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with g | g
    · subst g; exact absurd z hm
    · exact g
  have c0 : ∀ k, k < m → c (s + k) = 0 := fun k hk => Classical.byContradiction (min k hk)
  have ci : ∀ i, i + 1 < q → c (s + m + i) = i + 1 := by
    intro i
    induction i with
    | zero =>
      intro _
      have a := hc (s + (m - 1)) (by omega)
      have b := c0 (m - 1) (by omega)
      rw [show s + (m - 1) + 1 = s + m by omega] at a
      show c (s + m) = 1
      have : c (s + m) ≠ 0 := hm
      omega
    | succ i ih =>
      intro hi
      have a := hc (s + m + i) (by omega)
      have b := ih (by omega)
      show c (s + m + i + 1) = _
      omega
  refine ⟨m, m1, c0, ci, ?_⟩
  have a := hc (s + m + (q - 2)) (by omega)
  have b := ci (q - 2) (by omega)
  rw [show s + m + (q - 2) + 1 = s + m + (q - 1) by omega] at a
  omega

/-- The state at the first tick of a pause, from some pause on. -/
structure Good (q : Nat) (X : Nat → Nat → Nat) (s G d : Nat) : Prop where
  z : X s 0 = 0
  st : St q X s G d
  lo : q ≤ G + 2
  hi : G ≤ q + 1
  n : 4 ≤ G ∨ Near q X s G

section columns
variable {q s G m d : Nat} {X : Nat → Nat → Nat}

theorem St.block (hX : HalfPlane q X) (hq : 5 ≤ q) (st : St q X s G d) (g : q ≤ G + 2)
    (p : Pause q (fun t => X t 0) s m) : Block q X s G m d :=
  ⟨hX, by omega, p.hm, by omega, st.z, st.nz, st.d1, st.dl, p.c0, p.ci, p.ce⟩

/-- The next state depends only on `G`, `d` and `m`. -/
theorem Good.next (hX : HalfPlane q X) (hq : 5 ≤ q) (g : Good q X s G d) (p : Pause q (fun t => X t 0) s m) :
    ∃ G' d', Next q G d m G' d' ∧ Good q X (s + m + (q - 1)) G' d' := by
  obtain ⟨G', d', n, st, n'⟩ := (g.st.block hX hq g.lo p).next g.n (fun _ => g.hi)
  obtain ⟨g1, e1, a, b, f⟩ := Next.cases q G d m
  have := f n (by omega)
  exact ⟨G', d', n, p.ce, st, by omega, by omega, n'.imp (fun _ => by omega) id⟩

theorem good_weak (hX : HalfPlane q X) (hq : 5 ≤ q) (st : St q X s G d) (g : q ≤ G + 2)
    (b : m + 2 ≤ G → G ≤ q + 1) (p : Pause q (fun t => X t 0) s m) :
    ∃ G' d', Good q X (s + m + (q - 1)) G' d' := by
  obtain ⟨G', d', st', lo, hi, n⟩ := (st.block hX hq g p).weak b
  exact ⟨G', d', p.ce, st', lo, hi, n.imp (fun _ => by omega) id⟩

/-- After at most three pauses the state is good, whatever stands to the right. -/
theorem good_start (hX : HalfPlane q X) (hq : 5 ≤ q) {T : Nat}
    (ps : ∀ s, T ≤ s → X s 0 = 0 → ∃ m, Pause q (fun t => X t 0) s m) (hs : T ≤ s) (z : X s 0 = 0) :
    ∃ s' G' d', T ≤ s' ∧ Good q X s' G' d' := by
  obtain ⟨m, p⟩ := ps s hs z
  obtain ⟨m1, p1⟩ := ps (s + m + (q - 1)) (by omega) p.ce
  have low := climbed hX (by omega) p.ci p.ce
  by_cases f : ∀ j, j ≤ m1 + 2 → X (s + m + (q - 1)) j = 0
  · have nz := front hX (by omega) f p1.c0 (p1.ci 0 (by omega))
    obtain ⟨d', st⟩ := St.some (q := q) (G := q - 2) (climbed hX (by omega) p1.ci p1.ce)
      (by rwa [show q - 2 + 1 = q - 1 by omega])
    obtain ⟨m2, p2⟩ := ps (s + m + (q - 1) + m1 + (q - 1)) (by omega) p1.ce
    obtain ⟨G2, d2, g⟩ := good_weak hX hq st (by omega) (fun _ => by omega) p2
    exact ⟨_, G2, d2, by omega, g⟩
  · obtain ⟨F, hF, min⟩ := Rule30FrontLaw.exists_least (P := fun j => X (s + m + (q - 1)) j ≠ 0) (by
      apply Classical.byContradiction
      intro no
      exact f fun j _ => Classical.byContradiction fun e => no ⟨j, e⟩)
    have F1 : F ≤ m1 + 2 := by
      apply Classical.byContradiction
      intro g
      exact f fun j hj => Classical.byContradiction (min j (by omega))
    have F2 : q - 1 ≤ F := by
      apply Classical.byContradiction
      intro g
      exact hF (low F (by omega))
    obtain ⟨d', st⟩ := St.some (q := q) (X := X) (s := s + m + (q - 1)) (G := F - 1)
      (fun j hj => Classical.byContradiction (min j (by omega)))
      (by rw [show F - 1 + 1 = F by omega]; exact hF)
    obtain ⟨G2, d2, g⟩ := good_weak hX hq st (by omega) (fun g => by omega) p1
    exact ⟨_, G2, d2, by omega, g⟩

/-- Two equal states beside equal columns give the same zeros of cell `1` for ever. -/
theorem same_from (hX : HalfPlane q X) (hq : 5 ≤ q) {T P : Nat} (per : ∀ t, T ≤ t → X (t + P) 0 = X t 0)
    (ps : ∀ s, T ≤ s → X s 0 = 0 → ∃ m, Pause q (fun t => X t 0) s m) : ∀ N s G d, T ≤ s → Good q X s G d →
    Good q X (s + P) G d → ∀ t, s ≤ t → t < s + N → X t 0 = 0 → (X (t + P) 1 = 0 ↔ X t 1 = 0) := by
  intro N
  induction N with
  | zero => intro s G d _ _ _ t h1 h2; omega
  | succ N ih =>
    intro s G d hs g g' t h1 h2 z
    obtain ⟨m, p⟩ := ps s hs g.z
    have p' : Pause q (fun t => X t 0) (s + P) m := by
      refine ⟨p.hm, fun k hk => ?_, fun i hi => ?_, ?_⟩
      · have := per (s + k) (by omega)
        rw [show s + k + P = s + P + k by omega] at this
        exact this.trans (p.c0 k hk)
      · have := per (s + m + i) (by omega)
        rw [show s + m + i + P = s + P + m + i by omega] at this
        exact this.trans (p.ci i hi)
      · have := per (s + m + (q - 1)) (by omega)
        rw [show s + m + (q - 1) + P = s + P + m + (q - 1) by omega] at this
        exact this.trans p.ce
    rcases (show t < s + m ∨ (s + m ≤ t ∧ t < s + m + (q - 1)) ∨ s + m + (q - 1) ≤ t by omega) with c | c | c
    · have v := (g.st.block hX hq g.lo p).vis (k := t - s) (by omega)
      have v' := (g'.st.block hX hq g'.lo p').vis (k := t - s) (by omega)
      rw [show s + (t - s) = t by omega] at v
      rw [show s + P + (t - s) = t + P by omega] at v'
      rw [v, v']
    · have : X (s + m + (t - (s + m))) 0 = t - (s + m) + 1 := p.ci (t - (s + m)) (by omega)
      rw [show s + m + (t - (s + m)) = t by omega] at this
      omega
    · obtain ⟨G1, d1, n1, g1⟩ := g.next hX hq p
      obtain ⟨G2, d2, n2, g2⟩ := g'.next hX hq p'
      obtain ⟨_, _, _, _, f⟩ := Next.cases q G d m
      have e1 := f n1 (by omega)
      have e2 := f n2 (by omega)
      rw [show s + P + m + (q - 1) = s + m + (q - 1) + P by omega, e2.1, e2.2, ← e1.1, ← e1.2] at g2
      have := p.hm
      exact ih _ G1 d1 (by omega) g1 g2 t c (by omega) z

/-- A state returns after a multiple of the period. -/
theorem good_returns (hX : HalfPlane q X) (hq : 5 ≤ q) {T p : Nat} (hp : 0 < p)
    (ps : ∀ s, T ≤ s → X s 0 = 0 → ∃ m, Pause q (fun t => X t 0) s m) (z : ∃ s, T ≤ s ∧ X s 0 = 0) :
    ∃ s G d K, T ≤ s ∧ 0 < K ∧ Good q X s G d ∧ Good q X (s + K * p) G d := by
  have start : ∃ z : Nat × Nat × Nat, T ≤ z.1 ∧ Good q X z.1 z.2.1 z.2.2 := by
    obtain ⟨s, hs, z⟩ := z
    obtain ⟨s', G, d, hs', g⟩ := good_start hX hq ps hs z
    exact ⟨(s', G, d), hs', g⟩
  have step : ∀ z : {z : Nat × Nat × Nat // T ≤ z.1 ∧ Good q X z.1 z.2.1 z.2.2},
      ∃ w : {z : Nat × Nat × Nat // T ≤ z.1 ∧ Good q X z.1 z.2.1 z.2.2}, z.1.1 < w.1.1 := by
    intro ⟨(s, G, d), hs, g⟩
    obtain ⟨m, a⟩ := ps s hs g.z
    obtain ⟨G', d', _, g'⟩ := g.next hX hq a
    have := a.hm
    have hs : T ≤ s := hs
    exact ⟨⟨(s + m + (q - 1), G', d'), by show T ≤ s + m + (q - 1); omega, g'⟩, by
      show s < s + m + (q - 1); omega⟩
  obtain ⟨z0, h0⟩ := start
  obtain ⟨nx, hnx⟩ := Classical.axiomOfChoice step
  let u : Nat → {z : Nat × Nat × Nat // T ≤ z.1 ∧ Good q X z.1 z.2.1 z.2.2} :=
    fun n => Nat.rec ⟨z0, h0⟩ (fun _ z => nx z) n
  have mono : ∀ a k, (u a).1.1 < (u (a + k + 1)).1.1 := by
    intro a k
    induction k with
    | zero => exact hnx (u a)
    | succ k ih => exact Nat.lt_trans ih (hnx (u (a + k + 1)))
  obtain ⟨a, b, ab, e⟩ := strip_returns (q := p + q + 2) (n := 3)
    (fun a j => if j = 0 then (u a).1.1 % p else if j = 1 then (u a).1.2.1 else (u a).1.2.2) (fun a j => by
      have := Nat.mod_lt (u a).1.1 hp
      have := (u a).2.2.hi
      have := (u a).2.2.st.d1
      show (if j = 0 then _ else if j = 1 then _ else _) < _
      split
      · omega
      · split <;> omega)
  have e0 : (u a).1.1 % p = (u b).1.1 % p := e 0 (by omega)
  have e1 : (u a).1.2.1 = (u b).1.2.1 := e 1 (by omega)
  have e2 : (u a).1.2.2 = (u b).1.2.2 := e 2 (by omega)
  have lt := mono a (b - a - 1)
  rw [show a + (b - a - 1) + 1 = b by omega] at lt
  have d1 := Nat.div_add_mod (u a).1.1 p
  have d2 := Nat.div_add_mod (u b).1.1 p
  have le : (u a).1.1 / p ≤ (u b).1.1 / p := Nat.div_le_div_right (Nat.le_of_lt lt)
  have ne : (u a).1.1 / p ≠ (u b).1.1 / p := by
    intro g
    rw [g, e0] at d1
    omega
  refine ⟨(u a).1.1, (u a).1.2.1, (u a).1.2.2, (u b).1.1 / p - (u a).1.1 / p, (u a).2.1, by omega, (u a).2.2, ?_⟩
  have : (u a).1.1 + ((u b).1.1 / p - (u a).1.1 / p) * p = (u b).1.1 := by
    have := Nat.mul_le_mul_left p le
    rw [Nat.mul_comm, Nat.mul_sub]
    omega
  rw [this, e1, e2]
  exact (u b).2.2

end columns

/-- **Columns that climb and pause only at `0` do not repeat.** Let `q ≥ 5` and start from any row with a leftmost
nonzero cell. If from some tick on the color of a column only rises by `1` modulo `q` or stays at `0`, with pauses
of any lengths, then the column is not eventually periodic. -/
theorem climbing_not_periodic {q : Nat} (hq : 5 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int) {T : Nat}
    (hc : Climbs q (fun t => run q x t i) T) : ¬ EventuallyPeriodic (fun t => run q x t i) := by
  intro ep
  have s0 := shows_every_color (by omega) h i ep (k := 0) (by omega)
  have s1 := shows_every_color (by omega) h i ep (k := 1) (by omega)
  obtain ⟨T1, p, p0, per⟩ := ep
  have hX := halfPlane h i
  have x0 : ∀ t, run q x t (i + (0 : Nat)) = run q x t i := fun t => by
    rw [show i + ((0 : Nat) : Int) = i by omega]
  have ps : ∀ s, T + T1 ≤ s → run q x s (i + (0 : Nat)) = 0 →
      ∃ m, Pause q (fun t => run q x t (i + (0 : Nat))) s m := by
    intro s hs z
    refine pause (T := T) (by omega) (fun t ht => ?_) (by omega) z ?_
    · simp only [x0]; exact hc t ht
    · obtain ⟨t, ht, e⟩ := s1 s
      exact ⟨t, ht, by simp only [x0]; exact e⟩
  obtain ⟨s, G, d, K, hs, K0, g, g'⟩ := good_returns hX hq p0 ps (by
    obtain ⟨t, ht, e⟩ := s0 (T + T1)
    exact ⟨t, ht, by simp only [x0]; exact e⟩)
  have per' : ∀ t, T1 ≤ t → run q x (t + K * p) i = run q x t i :=
    Rule30MaskedAnchors.output_period_mul (f := fun t => run q x t i) per K
  have r := fun t (ht : s ≤ t) => same_from hX hq (T := T + T1) (P := K * p)
    (fun t ht => by simp only [x0]; exact per' t (by omega)) ps (t - s + 1) s G d hs g g' t ht (by omega)
  refine key (by omega) h i s (K * p) (Nat.mul_pos K0 p0) (fun t ht => per' t (by omega)) (fun t ht z => ?_)
  exact r t ht (by simp only [x0]; exact z)

/-- **The contrapositive.** For `q ≥ 5` an eventually periodic column makes, after every tick, a step that is
neither a rise by `1` modulo `q` nor a stay at `0`. -/
theorem periodic_breaks {q : Nat} (hq : 5 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int)
    (hc : EventuallyPeriodic (fun t => run q x t i)) (T : Nat) :
    ∃ t, T ≤ t ∧ ¬ (run q x t i = 0 ∧ run q x (t + 1) i = 0) ∧ run q x (t + 1) i ≠ (run q x t i + 1) % q := by
  apply Classical.byContradiction
  intro no
  refine climbing_not_periodic hq h i (T := T) (fun t ht => ?_) hc
  have l := run_lt h.colors t i
  by_cases a : run q x t i = 0 ∧ run q x (t + 1) i = 0
  · exact Or.inl a
  · have b : run q x (t + 1) i = (run q x t i + 1) % q :=
      Classical.byContradiction fun e => no ⟨t, ht, a, e⟩
    rcases Nat.lt_or_ge (run q x t i + 1) q with g | g
    · rw [Nat.mod_eq_of_lt g] at b
      exact Or.inr (Or.inl ⟨g, b⟩)
    · have g' : run q x t i + 1 = q := by omega
      rw [g', Nat.mod_self] at b
      exact Or.inr (Or.inr ⟨g', b⟩)

end Rule30ClimbingColumns
end Ruliology.CellularAutomata

