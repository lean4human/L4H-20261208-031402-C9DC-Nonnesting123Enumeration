import Mathlib

/-- Doubled words with no nested equal-letter pairs and no increasing triple.
Positions and labels are shifted down by one from the labels and positions in the paper. -/
def isNonnesting123Word {n : ℕ} (w : Fin (2 * n) → Fin n) : Prop :=
  (∀ a : Fin n, Nat.card {i : Fin (2 * n) // w i = a} = 2) ∧
  (∀ i j k l : Fin (2 * n), i < j → j < k → k < l →
    w i = w l → w j = w k → w i = w j) ∧
  (∀ i j k : Fin (2 * n), i < j → j < k → ¬ (w i < w j ∧ w j < w k))

/-- The coefficient at degree n counts the size-n words, including the empty word. -/
noncomputable def nonnesting123Series : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (Nat.card {w : Fin (2 * n) → Fin n // isNonnesting123Word w} : ℚ))

/-- Elizalde–Luo's question, with the formula of Cowan, Theorem 1.1.
The denominator in the paper has degree-zero coefficient 2, so it is a unit over ℚ. -/
def wishpool_target_prop : Prop :=
  let z : PowerSeries ℚ := PowerSeries.X
  ∃ U V : PowerSeries ℚ,
    PowerSeries.constantCoeff U = 1 ∧
    PowerSeries.constantCoeff V = 1 ∧
    U = 1 + 3 * z + z * U ^ 2 ∧
    V = 1 + z * V ^ 2 ∧
    (nonnesting123Series - 1) * (2 - z * (1 + U) * (1 + V)) = z * (1 + U)
