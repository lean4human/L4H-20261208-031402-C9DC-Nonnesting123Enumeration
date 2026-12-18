import Mathlib
import Target

open scoped BigOperators

private def catSeq : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), catSeq i.1 * catSeq (n - i.1)

private def uSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | n + 2 => ∑ i : Fin (n + 2), uSeq i.1 * uSeq (n + 1 - i.1)

private noncomputable def V_ser : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (catSeq n : ℚ))

private noncomputable def U_ser : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (uSeq n : ℚ))

private lemma V_ser_const : PowerSeries.constantCoeff V_ser = 1 := by
  simp [V_ser, catSeq]

private lemma U_ser_const : PowerSeries.constantCoeff U_ser = 1 := by
  simp [U_ser, uSeq]

private lemma coeff_sq_mk (a : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk a ^ 2) =
      ∑ i : Fin (n + 1), a i.1 * a (n - i.1) := by
  rw [sq, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j),
    Fin.sum_univ_eq_sum_range (fun i => a i * a (n - i))]

private lemma V_ser_eq : V_ser = 1 + PowerSeries.X * V_ser ^ 2 := by
  ext n
  cases n with
  | zero =>
    simp [V_ser, catSeq]
  | succ k =>
    simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add,
      PowerSeries.coeff_succ_X_mul, V_ser, PowerSeries.coeff_mk, coeff_sq_mk]
    simp [catSeq]

private lemma U_ser_eq : U_ser = 1 + 3 * PowerSeries.X + PowerSeries.X * U_ser ^ 2 := by
  ext n
  match n with
  | 0 =>
    simp [U_ser, uSeq]
  | 1 =>
    have h3 : (3 : PowerSeries ℚ) * PowerSeries.X = PowerSeries.C 3 * PowerSeries.X := rfl
    simp [h3, U_ser, uSeq, coeff_sq_mk]
    norm_num
  | k + 2 =>
    have h3 : (3 : PowerSeries ℚ) * PowerSeries.X = PowerSeries.C 3 * PowerSeries.X := rfl
    rw [h3]
    simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_succ_X_mul, U_ser, PowerSeries.coeff_mk, coeff_sq_mk]
    have h1 : k + 2 ≠ 1 := by omega
    simp [h1, uSeq]

private noncomputable def zSum (p : ℕ → PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (p m))

private lemma zSum_coeff (p : ℕ → PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (zSum p) = ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (p m) := by
  simp [zSum]

private lemma zSum_zero : zSum (fun _ => (0 : PowerSeries ℚ)) = 0 := by
  ext n; simp [zSum]

private lemma zSum_add (p q : ℕ → PowerSeries ℚ) :
    zSum (fun m => p m + q m) = zSum p + zSum q := by
  ext n
  simp [zSum, Finset.sum_add_distrib]

private lemma zSum_sub (p q : ℕ → PowerSeries ℚ) :
    zSum (fun m => p m - q m) = zSum p - zSum q := by
  ext n
  simp [zSum, Finset.sum_sub_distrib]

private lemma zSum_C (a : ℕ → ℚ) :
    zSum (fun m => PowerSeries.C (a m)) = PowerSeries.mk a := by
  ext n
  rw [zSum_coeff, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m hm hmn
    have hlt : m < n := by
      have := Finset.mem_range.mp hm
      omega
    have hne : n - m ≠ 0 := by omega
    simp [PowerSeries.coeff_C, hne]
  · intro h; simp at h

private lemma zSum_shift (p : ℕ → PowerSeries ℚ) :
    zSum (fun m => if m = 0 then 0 else p (m - 1)) = PowerSeries.X * zSum p := by
  ext n
  cases n with
  | zero =>
    simp [zSum]
  | succ k =>
    rw [zSum_coeff, PowerSeries.coeff_succ_X_mul, zSum_coeff, Finset.sum_range_succ']
    simp

private lemma zSum_mul_left (R : PowerSeries ℚ) (p : ℕ → PowerSeries ℚ) :
    zSum (fun m => R * p m) = R * zSum p := by
  ext n
  rw [zSum_coeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i R * PowerSeries.coeff j (zSum p))]
  have hLHS :
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - m) (R * p m) =
        ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
          if i + m ≤ n then PowerSeries.coeff i R * PowerSeries.coeff (n - m - i) (p m) else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := by have := Finset.mem_range.mp hm; omega
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i R * PowerSeries.coeff j (p m))]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun i _ => rfl
    ext i
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have hRHS :
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i R * PowerSeries.coeff (n - i) (zSum p) =
        ∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          if i + m ≤ n then PowerSeries.coeff i R * PowerSeries.coeff (n - m - i) (p m) else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
    rw [zSum_coeff, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun m _ => ?_
    · ext m
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    · have : n - i - m = n - m - i := by omega
      rw [this]
  rw [hLHS, hRHS, Finset.sum_comm]

private lemma zSum_mul_right (p : ℕ → PowerSeries ℚ) (R : PowerSeries ℚ) :
    zSum (fun m => p m * R) = zSum p * R := by
  simpa [mul_comm] using zSum_mul_left R p

private lemma zSum_single_one (R : PowerSeries ℚ) :
    zSum (fun m => if m = 1 then R else 0) = PowerSeries.X * R := by
  ext n
  cases n with
  | zero =>
    simp [zSum]
  | succ k =>
    rw [zSum_coeff, PowerSeries.coeff_succ_X_mul, Finset.sum_eq_single 1]
    · simp
    · intro m _ hm; simp [hm]
    · intro h1; simp at h1

private def transMult (r s r' s' : ℕ) : ℕ :=
  if r = 0 then
    if s = 0 then
      if r' = 1 ∧ s' = 0 then 1 else 0
    else
      (if r' = 1 ∧ s' = s then 1 else 0) +
      (if r' = 0 ∧ 2 ≤ s' ∧ s' ≤ s + 1 then 1 else 0)
  else
    (if r' = r + 1 ∧ s' = s then 1 else 0) +
    (if r' = 0 ∧ s' = 2 then 1 else 0) +
    (if s' = 1 ∧ r' + 2 ≤ r then 2 else 0) +
    (if s' = 0 ∧ 1 ≤ r' ∧ r' + 1 ≤ r then 2 else 0) +
    (if r' + 1 = r ∧ s' = 1 then s + 1 else 0) +
    (if r' = r ∧ s' = 0 then s + 1 else 0)

-- Abstract kernel-method proof from the generating tree recurrence
private lemma kernel_method_from_tree
    (f : ℕ → ℕ → ℕ → ℕ)
    (hf00 : f 0 0 0 = 1)
    (hf0_ne : ∀ r s, (r ≠ 0 ∨ s ≠ 0) → f 0 r s = 0)
    (hf_bound : ∀ n r s, n < r + s → f n r s = 0)
    (hf_pos : ∀ n, 1 ≤ n → f n 0 0 = 0)
    (hf_rec : ∀ n r' s',
      f (n + 1) r' s' =
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
          f n r s * transMult r s r' s') :
    let F : PowerSeries ℚ :=
      PowerSeries.mk (fun n => ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), (f n r s : ℚ))
    (F - 1) * (2 - PowerSeries.X * (1 + U_ser) * (1 + V_ser)) = PowerSeries.X * (1 + U_ser) := by
  intro F
  -- Helper: f n r s = 0 if r > n or s > n
  have hf_r : ∀ n r s, n < r → f n r s = 0 := fun n r s h => hf_bound n r s (by omega)
  have hf_s : ∀ n r s, n < s → f n r s = 0 := fun n r s h => hf_bound n r s (by omega)
  -- Helper: f 1 r s
  have hf1 : ∀ r' s', f 1 r' s' = if r' = 1 ∧ s' = 0 then 1 else 0 := by
    intro r' s'
    rw [hf_rec 0 r' s']
    simp [hf00, transMult]
  -- Proposition 4.2 (4): f n r s = f (n - r) 0 s for r >= 1, s >= 2
  have h4 : ∀ n r s, 1 ≤ r → 2 ≤ s → f n r s = f (n - r) 0 s := by
    intro n
    induction n with
    | zero =>
      intro r s hr hs
      have h1 : f 0 r s = 0 := hf0_ne r s (Or.inl (by omega))
      have h2 : f 0 0 s = 0 := hf0_ne 0 s (Or.inr (by omega))
      simp [h1, h2]
    | succ m ih =>
      intro r s hr hs
      have hstep : f (m + 1) r s = f m (r - 1) s := by
        rw [hf_rec m r s]
        by_cases hrm : r - 1 < m + 1
        · rw [Finset.sum_eq_single (r - 1)]
          · by_cases hsm : s < m + 1
            · rw [Finset.sum_eq_single s]
              · have htm : transMult (r - 1) s r s = 1 := by
                  unfold transMult
                  by_cases hr1 : r - 1 = 0
                  · have : r = 1 := by omega
                    subst this
                    have hs0 : s ≠ 0 := by omega
                    simp [hs0]
                  · have : r - 1 + 1 = r := by omega
                    have hs1 : s ≠ 1 := by omega
                    have hs0 : s ≠ 0 := by omega
                    have hr0 : r ≠ 0 := by omega
                    simp [hr1, this, hs1, hs0, hr0]
                rw [htm, mul_one]
              · intro s0 _ hs0
                have htm : transMult (r - 1) s0 r s = 0 := by
                  unfold transMult
                  by_cases hr1 : r - 1 = 0
                  · by_cases hs0' : s0 = 0
                    · simp [hr1, hs0']; omega
                    · simp [hr1, hs0']; omega
                  · simp [hr1]; omega
                rw [htm, mul_zero]
              · intro h; exact absurd (Finset.mem_range.mpr hsm) h
            · have h0 : f m (r - 1) s = 0 := hf_s m (r - 1) s (by omega)
              rw [h0]
              apply Finset.sum_eq_zero
              intro s0 hs0
              have hs0ne : s0 ≠ s := by have := Finset.mem_range.mp hs0; omega
              have htm : transMult (r - 1) s0 r s = 0 := by
                unfold transMult
                by_cases hr1 : r - 1 = 0
                · by_cases hs0' : s0 = 0
                  · simp [hr1, hs0']; omega
                  · simp [hr1, hs0']; omega
                · simp [hr1]; omega
              rw [htm, mul_zero]
          · intro r0 _ hr0
            apply Finset.sum_eq_zero
            intro s0 _
            have htm : transMult r0 s0 r s = 0 := by
              unfold transMult
              by_cases hr0z : r0 = 0
              · by_cases hs0z : s0 = 0
                · simp [hr0z, hs0z]; omega
                · simp [hr0z, hs0z]; omega
              · simp [hr0z]; omega
            rw [htm, mul_zero]
          · intro h; exact absurd (Finset.mem_range.mpr hrm) h
        · have h0 : f m (r - 1) s = 0 := hf_r m (r - 1) s (by omega)
          rw [h0]
          apply Finset.sum_eq_zero
          intro r0 hr0
          apply Finset.sum_eq_zero
          intro s0 _
          have hr0ne : r0 ≠ r - 1 := by have := Finset.mem_range.mp hr0; omega
          have htm : transMult r0 s0 r s = 0 := by
            unfold transMult
            by_cases hr0z : r0 = 0
            · by_cases hs0z : s0 = 0
              · simp [hr0z, hs0z]; omega
              · simp [hr0z, hs0z]; omega
            · simp [hr0z]; omega
          rw [htm, mul_zero]
      rw [hstep]
      by_cases hr1 : r = 1
      · subst hr1; simp
      · have hr' : 1 ≤ r - 1 := by omega
        rw [ih (r - 1) s hr' hs]
        have : m - (r - 1) = m + 1 - r := by omega
        rw [this]
  -- Proposition 4.2 (2): f n 1 0 = (if n = 1 then 1 else 0) + f n 0 1
  have h2 : ∀ n, f n 1 0 = (if n = 1 then 1 else 0) + f n 0 1 := by
    intro n
    cases n with
    | zero =>
      simp [hf0_ne 1 0 (Or.inl one_ne_zero), hf0_ne 0 1 (Or.inr one_ne_zero)]
    | succ m =>
      rw [hf_rec m 1 0, hf_rec m 0 1]
      cases m with
      | zero =>
        simp [hf00, transMult]
      | succ k =>
        simp only [Nat.add_eq_right, Nat.succ_ne_zero, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        by_cases hrz : r = 0
        · subst hrz
          by_cases hsz : s = 0
          · subst hsz
            rw [hf_pos (k + 1) (by omega)]
            simp
          · have htm : transMult 0 s 1 0 = transMult 0 s 0 1 := by
              unfold transMult
              simp [hsz]; omega
            rw [htm]
        · have htm : transMult r s 1 0 = transMult r s 0 1 := by
            unfold transMult
            simp only [hrz, ↓reduceIte, Nat.reduceEqDiff, false_and, and_false, and_true, true_and,
              add_zero, zero_add, Nat.le_refl]
          rw [htm]
  -- Proposition 4.2 (3): f n r 1 + (if n = r + 1 then 1 else 0) = f n (r + 1) 0 for r >= 1
  have h3 : ∀ n r, 1 ≤ r → f n r 1 + (if n = r + 1 then 1 else 0) = f n (r + 1) 0 := by
    intro n
    induction n with
    | zero =>
      intro r hr
      simp [hf0_ne r 1 (Or.inl (by omega)), hf0_ne (r + 1) 0 (Or.inl (by omega))]
    | succ m ih =>
      intro r hr
      cases m with
      | zero =>
        rw [hf1 r 1, hf1 (r + 1) 0]
        have : r + 1 ≠ 1 := by omega
        simp [this]
      | succ k =>
        -- Compare f (k+2) (r+1) 0 and f (k+2) r 1 via hf_rec
        have hdiff :
            f (k + 2) (r + 1) 0 + f (k + 1) (r - 1) 1 =
              f (k + 2) r 1 + f (k + 1) r 0 := by
          rw [hf_rec (k + 1) (r + 1) 0, hf_rec (k + 1) r 1]
          -- Express f (k+1) r 0 and f (k+1) (r-1) 1 as double sums over range (k+2)
          have hsum_single : ∀ a b,
              f (k + 1) a b =
                ∑ R ∈ Finset.range (k + 2), ∑ S ∈ Finset.range (k + 2),
                  f (k + 1) R S * (if R = a ∧ S = b then 1 else 0) := by
            intro a b
            by_cases ha : a < k + 2
            · rw [Finset.sum_eq_single a]
              · by_cases hb : b < k + 2
                · rw [Finset.sum_eq_single b]
                  · simp
                  · intro S _ hS; simp [hS]
                  · intro h; exact absurd (Finset.mem_range.mpr hb) h
                · rw [hf_s (k + 1) a b (by omega)]
                  symm
                  apply Finset.sum_eq_zero
                  intro S hS
                  have : S ≠ b := by have := Finset.mem_range.mp hS; omega
                  simp [this]
              · intro R _ hR
                apply Finset.sum_eq_zero
                intro S _
                simp [hR]
              · intro h; exact absurd (Finset.mem_range.mpr ha) h
            · rw [hf_r (k + 1) a b (by omega)]
              symm
              apply Finset.sum_eq_zero
              intro R hR
              apply Finset.sum_eq_zero
              intro S _
              have : R ≠ a := by have := Finset.mem_range.mp hR; omega
              simp [this]
          rw [hsum_single (r - 1) 1, hsum_single r 0]
          simp only [← Finset.sum_add_distrib, ← mul_add]
          refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun S _ => ?_
          by_cases hRZ : R = 0
          · subst hRZ
            by_cases hSZ : S = 0
            · subst hSZ
              rw [hf_pos (k + 1) (by omega)]
              simp
            · congr 1
              unfold transMult
              have hr1 : r + 1 ≠ 1 := by omega
              have hr0 : r ≠ 0 := by omega
              simp only [hSZ, ↓reduceIte, hr1, hr0, false_and, Nat.reduceEqDiff, and_false, add_zero, zero_add]
              by_cases hreq1 : r = 1
              · subst hreq1
                by_cases hS1 : S = 1
                · subst hS1; simp
                · have h1S : 1 ≠ S := Ne.symm hS1
                  simp [hS1, h1S]
              · have hrm1 : r - 1 ≠ 0 := by omega
                simp [hreq1, hrm1]; omega
          · congr 1
            unfold transMult
            have hr0 : r ≠ 0 := by omega
            have hr1 : r + 1 ≠ 0 := by omega
            simp only [hRZ, ↓reduceIte, hr0, hr1, false_and, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, Nat.reduceEqDiff, and_true, true_and, add_zero, zero_add]
            have h1 : (r + 1 = R + 1 ↔ R = r) := by omega
            have h2' : (r = R + 1 ↔ R = r - 1) := by omega
            have h3' : (1 ≤ r + 1) := by omega
            have h4' : (r + 1 + 1 ≤ R ↔ r + 2 ≤ R) := by omega
            have h5' : (r + 1 = R ↔ R = r + 1) := by omega
            have h6' : (0 = S ↔ S = 0) := by omega
            have h7' : (1 = S ↔ S = 1) := by omega
            have h8' : (r = R ↔ R = r) := by omega
            simp only [h1, h2', h3', h4', h5', h6', h7', h8', true_and]
            ring
        -- Now use IH or h2
        by_cases hr1 : r = 1
        · subst hr1
          have h2k := h2 (k + 1)
          change f (k + 2) 2 0 + f (k + 1) 0 1 = f (k + 2) 1 1 + f (k + 1) 1 0 at hdiff
          change f (k + 2) 1 1 + (if k + 2 = 2 then 1 else 0) = f (k + 2) 2 0
          by_cases hk : k = 0
          · subst hk; simp at h2k hdiff ⊢; omega
          · have ha : k + 1 ≠ 1 := by omega
            have hb : k + 2 ≠ 2 := by omega
            simp only [ha, hb, ↓reduceIte] at h2k ⊢; omega
        · have ih' := ih (r - 1) (by omega)
          have hrm : r - 1 + 1 = r := by omega
          rw [hrm] at ih'
          change f (k + 2) r 1 + (if k + 2 = r + 1 then 1 else 0) = f (k + 2) (r + 1) 0
          change f (k + 1) (r - 1) 1 + (if k + 1 = r then 1 else 0) = f (k + 1) r 0 at ih'
          change f (k + 2) (r + 1) 0 + f (k + 1) (r - 1) 1 = f (k + 2) r 1 + f (k + 1) r 0 at hdiff
          by_cases hk : k + 1 = r
          · have hb : k + 2 = r + 1 := by omega
            simp only [hk, hb, ↓reduceIte] at ih' hdiff ⊢; omega
          · have hb : k + 2 ≠ r + 1 := by omega
            simp only [hk, hb, ↓reduceIte] at ih' ⊢; omega
  -- Now define the univariate power series P, Q, alpha, A1p, T
  let P_coeff : ℕ → ℚ := fun m =>
    if m = 0 then 0 else ∑ s ∈ Finset.Icc 1 m, (f m 0 s : ℚ)
  let Q_coeff : ℕ → ℚ := fun m =>
    if m = 0 then 0 else ∑ r ∈ Finset.Icc 1 m, ∑ s ∈ Finset.range (m + 1), (f m r s : ℚ)
  let alpha_coeff : ℕ → ℚ := fun m =>
    if m = 0 then 0 else (f m 0 1 : ℚ)
  let A1p_coeff : ℕ → ℚ := fun m =>
    if m = 0 then 0 else ∑ s ∈ Finset.Icc 1 m, (s : ℚ) * (f m 0 s : ℚ)
  let P : PowerSeries ℚ := PowerSeries.mk P_coeff
  let Q : PowerSeries ℚ := PowerSeries.mk Q_coeff
  let alpha : PowerSeries ℚ := PowerSeries.mk alpha_coeff
  let A1p : PowerSeries ℚ := PowerSeries.mk A1p_coeff
  let T : PowerSeries ℚ := F - 1
  -- Show T = P + Q
  have hT_eq : T = P + Q := by
    ext n
    cases n with
    | zero =>
      simp [T, F, P, Q, P_coeff, Q_coeff, hf00]
    | succ m =>
      simp only [T, F, P, Q, P_coeff, Q_coeff, map_sub, map_add, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, sub_zero]
      rw [Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · -- r = 0 term
        rw [Finset.sum_range_succ', hf_pos (m + 1) (by omega)]
        simp only [Nat.cast_zero, add_zero]
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
        · intro i1 _ i2 _ h; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl
      · -- r >= 1 terms
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
        · intro i1 _ i2 _ h; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl
  -- Recurrence for f (m+1) 0 t (t >= 2)
  have hf_0t : ∀ m t, 2 ≤ t →
      (f (m + 1) 0 t : ℚ) =
        (∑ s' ∈ Finset.Icc (t - 1) m, (f m 0 s' : ℚ)) +
        (if t = 2 then Q_coeff m else 0) := by
    intro m t ht
    rw [hf_rec m 0 t]
    push_cast
    rw [Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    · -- r = 0 part: sum over s in range (m+1) of f m 0 s * transMult 0 s 0 t
      have hsub : ∀ s, (transMult 0 s 0 t : ℚ) = if 1 ≤ s ∧ t - 1 ≤ s then 1 else 0 := by
        intro s
        unfold transMult
        by_cases hs : s = 0
        · subst hs; simp
        · have : (2 ≤ t ∧ t ≤ s + 1) ↔ (1 ≤ s ∧ t - 1 ≤ s) := by omega
          simp [hs, this]
      simp_rw [hsub, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      have hflt : Finset.filter (fun s => 1 ≤ s ∧ t - 1 ≤ s) (Finset.range (m + 1)) =
          Finset.Icc (t - 1) m := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [hflt]
    · -- r >= 1 part
      cases m with
      | zero =>
        simp [Q_coeff]
      | succ k =>
        simp only [Q_coeff, Nat.succ_ne_zero, ↓reduceIte]
        have htm : ∀ r s, (transMult (r + 1) s 0 t : ℚ) = if t = 2 then 1 else 0 := by
          intro r s
          unfold transMult
          have ht1 : t ≠ 1 := by omega
          have ht0 : t ≠ 0 := by omega
          simp [ht1, ht0]
        simp_rw [htm]
        split_ifs with ht2
        · simp only [mul_one]
          refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
          · intro i1 _ i2 _ h; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i _; rfl
        · simp
  -- Identity X * A1p = P - alpha - X * Q
  have hA1p_eq : PowerSeries.X * A1p = P - alpha - PowerSeries.X * Q := by
    ext n
    cases n with
    | zero =>
      simp [A1p, P, alpha, Q, P_coeff, alpha_coeff]
    | succ m =>
      simp only [map_sub, PowerSeries.coeff_succ_X_mul, A1p, P, alpha, Q, PowerSeries.coeff_mk,
        P_coeff, alpha_coeff, Nat.succ_ne_zero, ↓reduceIte]
      -- LHS = A1p_coeff m
      -- RHS = (sum_{s in Icc 1 (m+1)} f (m+1) 0 s) - f (m+1) 0 1 - Q_coeff m
      -- Note sum_{s in Icc 1 (m+1)} - f (m+1) 0 1 = sum_{t in Icc 2 (m+1)} f (m+1) 0 t
      have hsplit : ∑ s ∈ Finset.Icc 1 (m + 1), (f (m + 1) 0 s : ℚ) - (f (m + 1) 0 1 : ℚ) =
          ∑ t ∈ Finset.Icc 2 (m + 1), (f (m + 1) 0 t : ℚ) := by
        have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        ring
      rw [hsplit]
      have hsum : ∑ t ∈ Finset.Icc 2 (m + 1), (f (m + 1) 0 t : ℚ) = A1p_coeff m + Q_coeff m := by
        cases m with
        | zero =>
          simp [A1p_coeff, Q_coeff]
        | succ k =>
          have hrew : ∀ t ∈ Finset.Icc 2 (k + 2),
              (f (k + 2) 0 t : ℚ) =
                (∑ s' ∈ Finset.Icc (t - 1) (k + 1), (f (k + 1) 0 s' : ℚ)) +
                (if t = 2 then Q_coeff (k + 1) else 0) :=
            fun t ht => hf_0t (k + 1) t (Finset.mem_Icc.mp ht).1
          rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
          have hQ : ∑ t ∈ Finset.Icc 2 (k + 2), (if t = 2 then Q_coeff (k + 1) else 0) =
              Q_coeff (k + 1) := by
            rw [Finset.sum_eq_single 2]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; simp at h
          rw [hQ]
          congr 1
          simp only [A1p_coeff, Nat.succ_ne_zero, ↓reduceIte]
          -- Double sum swap: sum_{t in Icc 2 (k+2)} sum_{s' in Icc (t-1) (k+1)} f = sum_{s' in Icc 1 (k+1)} s' * f
          have h1 :
              ∑ t ∈ Finset.Icc 2 (k + 2), ∑ s' ∈ Finset.Icc (t - 1) (k + 1), (f (k + 1) 0 s' : ℚ) =
                ∑ t ∈ Finset.Icc 2 (k + 2), ∑ s' ∈ Finset.Icc 1 (k + 1),
                  if t ≤ s' + 1 then (f (k + 1) 0 s' : ℚ) else 0 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht' := Finset.mem_Icc.mp ht
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext s'; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' hs' => ?_
          have hs'' := Finset.mem_Icc.mp hs'
          rw [← Finset.sum_filter]
          have hflt : Finset.filter (fun t => t ≤ s' + 1) (Finset.Icc 2 (k + 2)) =
              Finset.Icc 2 (s' + 1) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hflt, Finset.sum_const, Nat.card_Icc]
          have : s' + 1 + 1 - 2 = s' := by omega
          rw [this, nsmul_eq_mul]
      linarith
  -- Now Proposition 4.1 (eq 7): for any S : PowerSeries ℚ
  let polyA : PowerSeries ℚ → ℕ → PowerSeries ℚ := fun S m =>
    if m = 0 then 0 else ∑ s ∈ Finset.Icc 1 m, PowerSeries.C (f m 0 s : ℚ) * S ^ s
  let evalA : PowerSeries ℚ → PowerSeries ℚ := fun S => zSum (polyA S)
  have hEq7 : ∀ S : PowerSeries ℚ,
      evalA S * (1 - S + PowerSeries.X * S ^ 2) =
        alpha * S * (1 - S) + PowerSeries.X * S ^ 2 * P + PowerSeries.X * S ^ 2 * Q * (1 - S) := by
    intro S
    -- Prove termwise for polyA S m:
    have hpoly : ∀ m : ℕ,
        polyA S m * (1 - S) =
          PowerSeries.C (alpha_coeff m) * S * (1 - S) +
          (if m = 0 then 0 else
            S ^ 2 * (PowerSeries.C (P_coeff (m - 1)) - polyA S (m - 1)) +
            S ^ 2 * PowerSeries.C (Q_coeff (m - 1)) * (1 - S)) := by
      intro m
      cases m with
      | zero =>
        simp [polyA, alpha_coeff]
      | succ k =>
        simp only [polyA, alpha_coeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hIcc : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), add_mul, pow_one]
        congr 1
        cases k with
        | zero =>
          simp [P_coeff, Q_coeff]
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hrew : ∀ t ∈ Finset.Icc 2 (j + 2),
              PowerSeries.C (f (j + 2) 0 t : ℚ) * S ^ t =
                (∑ s' ∈ Finset.Icc (t - 1) (j + 1), PowerSeries.C (f (j + 1) 0 s' : ℚ) * S ^ t) +
                (if t = 2 then PowerSeries.C (Q_coeff (j + 1)) * S ^ 2 else 0) := by
            intro t ht
            rw [hf_0t (j + 1) t (Finset.mem_Icc.mp ht).1, map_add, add_mul, map_sum, Finset.sum_mul]
            congr 1
            split_ifs with ht2
            · subst ht2; rfl
            · simp
          rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, add_mul]
          have hQ : (∑ t ∈ Finset.Icc 2 (j + 2),
              if t = 2 then PowerSeries.C (Q_coeff (j + 1)) * S ^ 2 else 0) * (1 - S) =
              S ^ 2 * PowerSeries.C (Q_coeff (j + 1)) * (1 - S) := by
            rw [Finset.sum_eq_single 2]
            · simp [mul_comm]
            · intro b _ hb; simp [hb]
            · intro h; simp at h
          rw [hQ]
          congr 1
          -- Telescoping sum!
          have h1 :
              ∑ t ∈ Finset.Icc 2 (j + 2), ∑ s' ∈ Finset.Icc (t - 1) (j + 1),
                  PowerSeries.C (f (j + 1) 0 s' : ℚ) * S ^ t =
                ∑ t ∈ Finset.Icc 2 (j + 2), ∑ s' ∈ Finset.Icc 1 (j + 1),
                  if t ≤ s' + 1 then PowerSeries.C (f (j + 1) 0 s' : ℚ) * S ^ t else 0 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht' := Finset.mem_Icc.mp ht
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext s'; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
          rw [h1, Finset.sum_comm, Finset.sum_mul]
          simp only [P_coeff, Nat.succ_ne_zero, ↓reduceIte, map_sum, ← Finset.sum_sub_distrib,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' hs' => ?_
          have hs'' := Finset.mem_Icc.mp hs'
          rw [← Finset.sum_filter]
          have hflt : Finset.filter (fun t => t ≤ s' + 1) (Finset.Icc 2 (j + 2)) =
              Finset.Icc 2 (s' + 1) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hflt, ← Finset.mul_sum]
          -- (sum_{t in Icc 2 (s'+1)} S^t) * (1 - S) = S^2 * (1 - S^s')
          have hgeom : (∑ t ∈ Finset.Icc 2 (s' + 1), S ^ t) * (1 - S) = S ^ 2 * (1 - S ^ s') := by
            have hidx : ∑ t ∈ Finset.Icc 2 (s' + 1), S ^ t = S ^ 2 * ∑ i ∈ Finset.range s', S ^ i := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun t _ => t - 2) ?_ ?_ ?_ ?_
              · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
              · intro t1 ht1 t2 ht2 h
                simp only [Finset.mem_Icc] at ht1 ht2; omega
              · intro i hi; simp only [Finset.mem_range] at hi
                exact ⟨i + 2, Finset.mem_Icc.mpr (by omega), by omega⟩
              · intro t ht
                simp only [Finset.mem_Icc] at ht
                rw [← pow_add]
                congr 1; omega
            rw [hidx, mul_assoc]
            congr 1
            have := geom_sum_mul S s'
            -- (sum_{i < s'} S^i) * (S - 1) = S^s' - 1
            linear_combination -this
          calc
            PowerSeries.C (f (j + 1) 0 s' : ℚ) * (∑ t ∈ Finset.Icc 2 (s' + 1), S ^ t) * (1 - S)
                = PowerSeries.C (f (j + 1) 0 s' : ℚ) * ((∑ t ∈ Finset.Icc 2 (s' + 1), S ^ t) * (1 - S)) := by ring
            _ = PowerSeries.C (f (j + 1) 0 s' : ℚ) * (S ^ 2 * (1 - S ^ s')) := by rw [hgeom]
            _ = S ^ 2 * (PowerSeries.C (f (j + 1) 0 s' : ℚ) - PowerSeries.C (f (j + 1) 0 s' : ℚ) * S ^ s') := by ring
    -- Apply zSum to hpoly!
    have hz := congrArg zSum (funext hpoly)
    rw [zSum_mul_right, zSum_add, zSum_mul_right, zSum_mul_right, zSum_C,
      zSum_shift (p := fun k => S ^ 2 * (PowerSeries.C (P_coeff k) - polyA S k) +
        S ^ 2 * PowerSeries.C (Q_coeff k) * (1 - S))] at hz
    rw [zSum_add, zSum_mul_left, zSum_sub, zSum_C, zSum_mul_right, zSum_mul_left, zSum_C] at hz
    change evalA S * (1 - S) =
      alpha * S * (1 - S) + PowerSeries.X * (S ^ 2 * (P - evalA S) + S ^ 2 * Q * (1 - S)) at hz
    linear_combination hz
  -- First kernel: substitute S = V_ser into hEq7!
  have hV_ker : 1 - V_ser + PowerSeries.X * V_ser ^ 2 = 0 := by
    have := V_ser_eq
    linear_combination -this
  have hV_sub1_ne : V_ser - 1 ≠ 0 := by
    intro h
    have h1 : PowerSeries.coeff 1 (V_ser - 1) = 0 := by rw [h]; simp
    simp [V_ser, catSeq] at h1
  have hV_ne : V_ser ≠ 0 := by
    intro h
    have h0 := V_ser_const
    rw [h, map_zero] at h0
    norm_num at h0
  have h8 : P = alpha * V_ser + (V_ser - 1) * Q := by
    have h7V := hEq7 V_ser
    rw [hV_ker, mul_zero] at h7V
    have hfac : (V_ser - 1) * (P - alpha * V_ser - (V_ser - 1) * Q) = 0 := by
      have hVsq : PowerSeries.X * V_ser ^ 2 = V_ser - 1 := by linear_combination -V_ser_eq
      linear_combination -h7V - (P + Q * (1 - V_ser)) * hVsq
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hV_sub1_ne
    · linear_combination h
  -- Proposition 5.1 (denominator-free):
  have hVQ : V_ser * Q = T - alpha * V_ser := by
    linear_combination -h8 - hT_eq
  have hP_sub_alpha : P - alpha = PowerSeries.X * V_ser * T := by
    have hfac : V_ser * (P - alpha - PowerSeries.X * V_ser * T) = 0 := by
      have hVsq : PowerSeries.X * V_ser ^ 2 = V_ser - 1 := by linear_combination -V_ser_eq
      linear_combination V_ser * h8 + (V_ser - 1) * hVQ - T * hVsq
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hV_ne
    · linear_combination h
  -- Now Proposition 4.3 (at v = 1 and dv|_{v=1}) and Proposition 4.4!
  let polyG : PowerSeries ℚ → ℕ → PowerSeries ℚ := fun S m =>
    if m = 0 then 0 else ∑ r ∈ Finset.Icc 1 m, PowerSeries.C (f m r 0 : ℚ) * S ^ r
  let polyB1 : PowerSeries ℚ → ℕ → PowerSeries ℚ := fun S m =>
    if m = 0 then 0 else
      ∑ r ∈ Finset.Icc 1 m, ∑ s ∈ Finset.range (m + 1), PowerSeries.C (f m r s : ℚ) * S ^ r
  let polyB1p : PowerSeries ℚ → ℕ → PowerSeries ℚ := fun S m =>
    if m = 0 then 0 else
      ∑ r ∈ Finset.Icc 1 m, ∑ s ∈ Finset.range (m + 1),
        PowerSeries.C ((s : ℚ) * (f m r s : ℚ)) * S ^ r
  let evalG : PowerSeries ℚ → PowerSeries ℚ := fun S => zSum (polyG S)
  let evalB1 : PowerSeries ℚ → PowerSeries ℚ := fun S => zSum (polyB1 S)
  let evalB1p : PowerSeries ℚ → PowerSeries ℚ := fun S => zSum (polyB1p S)
  -- Helper: zSum of (if m = 0 then 0 else S^m)
  have hgeom_zSum : ∀ S : PowerSeries ℚ,
      (1 - PowerSeries.X * S) * zSum (fun m => if m = 0 then 0 else S ^ m) = PowerSeries.X * S := by
    intro S
    have hstep : ∀ m : ℕ,
        (if m = 0 then (0 : PowerSeries ℚ) else S ^ m) -
          (if m = 0 then 0 else S * (if m - 1 = 0 then 0 else S ^ (m - 1))) =
        if m = 1 then S else 0 := by
      intro m
      match m with
      | 0 => simp
      | 1 => simp
      | k + 2 =>
        simp [pow_succ']
    have hz := congrArg zSum (funext hstep)
    rw [zSum_sub, zSum_shift (p := fun k => S * (if k = 0 then 0 else S ^ k)),
      zSum_mul_left, zSum_single_one] at hz
    linear_combination hz
  -- Helper for s >= 2 part of B1 and B1p:
  have hge2_zSum : ∀ (S : PowerSeries ℚ) (c : ℕ → ℚ), c 0 = 0 →
      (1 - PowerSeries.X * S) *
        zSum (fun m => if m = 0 then 0 else
          ∑ r ∈ Finset.Icc 1 m, PowerSeries.C (c (m - r)) * S ^ r) =
      PowerSeries.X * S * PowerSeries.mk c := by
    intro S c hc0
    have hstep : ∀ m : ℕ,
        (if m = 0 then (0 : PowerSeries ℚ) else
          ∑ r ∈ Finset.Icc 1 m, PowerSeries.C (c (m - r)) * S ^ r) -
        (if m = 0 then 0 else S * (if m - 1 = 0 then 0 else
          ∑ r ∈ Finset.Icc 1 (m - 1), PowerSeries.C (c (m - 1 - r)) * S ^ r)) =
        if m = 0 then 0 else S * PowerSeries.C (c (m - 1)) := by
      intro m
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        cases k with
        | zero =>
          simp
          ring
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hIcc : Finset.Icc 1 (j + 2) = insert 1 (Finset.Icc 2 (j + 2)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have htail :
              ∑ r ∈ Finset.Icc 2 (j + 2), PowerSeries.C (c (j + 2 - r)) * S ^ r =
                S * ∑ r ∈ Finset.Icc 1 (j + 1), PowerSeries.C (c (j + 1 - r)) * S ^ r := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
            · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
            · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
            · intro r' hr'; simp only [Finset.mem_Icc] at hr'
              exact ⟨r' + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
            · intro r hr
              simp only [Finset.mem_Icc] at hr
              have h1 : j + 2 - r = j + 1 - (r - 1) := by omega
              have h2 : S ^ r = S * S ^ (r - 1) := by
                conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
              rw [h1, h2]; ring
          rw [htail]
          have : j + 2 - 1 = j + 1 := by omega
          rw [this]; ring
    have hz := congrArg zSum (funext hstep)
    rw [zSum_sub,
      zSum_shift (p := fun k => S * (if k = 0 then 0 else
        ∑ r ∈ Finset.Icc 1 k, PowerSeries.C (c (k - r)) * S ^ r)),
      zSum_mul_left,
      zSum_shift (p := fun k => S * PowerSeries.C (c k)),
      zSum_mul_left, zSum_C] at hz
    linear_combination hz
  -- Helper for s = 1 part:
  let polyB1_s1 : PowerSeries ℚ → ℕ → PowerSeries ℚ := fun S m =>
    if m = 0 then 0 else ∑ r ∈ Finset.Icc 1 m, PowerSeries.C (f m r 1 : ℚ) * S ^ r
  have hs1_eq : ∀ S : PowerSeries ℚ,
      S * (1 - PowerSeries.X * S) * zSum (polyB1_s1 S) =
        (1 - PowerSeries.X * S) * (evalG S - S * (PowerSeries.X + alpha)) -
        PowerSeries.X ^ 2 * S ^ 2 := by
    intro S
    have hstep : ∀ m : ℕ,
        S * polyB1_s1 S m =
          polyG S m - S * PowerSeries.C (alpha_coeff m) - (if m = 0 then 0 else S ^ m) := by
      intro m
      cases m with
      | zero => simp [polyB1_s1, polyG, alpha_coeff]
      | succ k =>
        simp only [polyB1_s1, polyG, alpha_coeff, Nat.succ_ne_zero, ↓reduceIte]
        have hIcc : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        conv_rhs => rw [hIcc, Finset.sum_insert (by simp)]
        have h2' : (f (k + 1) 1 0 : ℚ) = (if k = 0 then 1 else 0) + (f (k + 1) 0 1 : ℚ) := by
          have := h2 (k + 1)
          have hcast := congrArg (Nat.cast (R := ℚ)) this
          simpa using hcast
        rw [h2', map_add, add_mul]
        -- Compare S * sum_{r in Icc 1 (k+1)} f (k+1) r 1 * S^r with sum_{r' in Icc 2 (k+1)} f (k+1) r' 0 * S^r'
        have hsum_s1 :
            S * ∑ r ∈ Finset.Icc 1 (k + 1), PowerSeries.C (f (k + 1) r 1 : ℚ) * S ^ r =
              (∑ r' ∈ Finset.Icc 2 (k + 1), PowerSeries.C (f (k + 1) r' 0 : ℚ) * S ^ r') -
              (if k = 0 then 0 else S ^ (k + 1)) := by
          cases k with
          | zero =>
            simp [hf1]
          | succ j =>
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            have htop : f (j + 2) (j + 2) 1 = 0 := hf_bound (j + 2) (j + 2) 1 (by omega)
            have hIcc2 : Finset.Icc 1 (j + 2) = insert (j + 2) (Finset.Icc 1 (j + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc2, Finset.sum_insert (by simp), htop]
            simp only [Nat.cast_zero, map_zero, zero_mul, zero_add, Finset.mul_sum]
            have hrew : ∀ r ∈ Finset.Icc 1 (j + 1),
                S * (PowerSeries.C (f (j + 2) r 1 : ℚ) * S ^ r) =
                  PowerSeries.C (f (j + 2) (r + 1) 0 : ℚ) * S ^ (r + 1) -
                  (if r = j + 1 then S ^ (j + 2) else 0) := by
              intro r hr
              have hr' := Finset.mem_Icc.mp hr
              have h3r := h3 (j + 2) r hr'.1
              have h3q : (f (j + 2) r 1 : ℚ) =
                  (f (j + 2) (r + 1) 0 : ℚ) - (if r = j + 1 then 1 else 0) := by
                have hcast := congrArg (Nat.cast (R := ℚ)) h3r
                have hiff : (j + 2 = r + 1) ↔ (r = j + 1) := by omega
                simp only [hiff, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hcast
                linarith
              rw [h3q, map_sub]
              split_ifs with hrj
              · subst hrj; simp [pow_succ']; ring
              · simp [pow_succ']; ring
            rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib]
            congr 1
            · refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
              · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
              · intro r1 _ r2 _ h; omega
              · intro r' hr'; simp only [Finset.mem_Icc] at hr'
                exact ⟨r' - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
              · intro r _; rfl
            · rw [Finset.sum_eq_single (j + 1)]
              · simp
              · intro r _ hr; simp [hr]
              · intro h; simp at h
        rw [hsum_s1]
        cases k with
        | zero => simp; ring
        | succ j => simp; ring
    have hz := congrArg zSum (funext hstep)
    rw [zSum_mul_left, zSum_sub, zSum_sub, zSum_mul_left, zSum_C] at hz
    have hgm := hgeom_zSum S
    linear_combination (1 - PowerSeries.X * S) * hz - hgm
  -- Now prove Proposition 4.3 at v = 1 and dv|_{v=1}:
  have hB1_eq : ∀ S : PowerSeries ℚ,
      S * (1 - PowerSeries.X * S) * evalB1 S =
        (1 - PowerSeries.X * S) * ((S + 1) * evalG S - S * (PowerSeries.X + alpha)) +
        PowerSeries.X * S ^ 2 * (P - PowerSeries.X - alpha) := by
    intro S
    let c : ℕ → ℚ := fun k => P_coeff k - alpha_coeff k
    have hc0 : c 0 = 0 := by simp [c, P_coeff, alpha_coeff]
    have hsplit : ∀ m : ℕ,
        polyB1 S m = polyG S m + polyB1_s1 S m +
          (if m = 0 then 0 else ∑ r ∈ Finset.Icc 1 m, PowerSeries.C (c (m - r)) * S ^ r) := by
      intro m
      cases m with
      | zero => simp [polyB1, polyG, polyB1_s1]
      | succ k =>
        simp only [polyB1, polyG, polyB1_s1, Nat.succ_ne_zero, ↓reduceIte]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := Finset.mem_Icc.mp hr
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest :
            ∑ s ∈ Finset.range k, PowerSeries.C (f (k + 1) r (s + 2) : ℚ) * S ^ r =
              PowerSeries.C (c (k + 1 - r)) * S ^ r := by
          rw [← Finset.sum_mul, ← map_sum]
          congr 2
          -- sum_{s < k} f (k+1) r (s+2) = sum_{s < k} f (k+1-r) 0 (s+2) = P_coeff (k+1-r) - alpha_coeff (k+1-r)
          have hrew : ∀ s ∈ Finset.range k, (f (k + 1) r (s + 2) : ℚ) = (f (k + 1 - r) 0 (s + 2) : ℚ) := by
            intro s _
            rw [h4 (k + 1) r (s + 2) hr'.1 (by omega)]
          rw [Finset.sum_congr rfl hrew]
          by_cases hkr : k + 1 - r = 0
          · simp only [hkr, c, P_coeff, alpha_coeff, ↓reduceIte, sub_self]
            apply Finset.sum_eq_zero
            intro s _
            rw [hf0_ne 0 (s + 2) (Or.inr (by omega))]
            simp
          · simp only [c, P_coeff, alpha_coeff, hkr, ↓reduceIte]
            have hIcc : Finset.Icc 1 (k + 1 - r) = insert 1 (Finset.Icc 2 (k + 1 - r)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            have hsub : ∑ s ∈ Finset.range k, (f (k + 1 - r) 0 (s + 2) : ℚ) =
                ∑ t ∈ Finset.Icc 2 (k + 1 - r), (f (k + 1 - r) 0 t : ℚ) := by
              symm
              rw [Finset.sum_subset (s₁ := Finset.Icc 2 (k + 1 - r)) (s₂ := Finset.Icc 2 (k + 1))]
              · refine Finset.sum_bij (fun t _ => t - 2) ?_ ?_ ?_ ?_
                · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
                · intro t1 ht1 t2 ht2 h; simp only [Finset.mem_Icc] at ht1 ht2; omega
                · intro s hs; simp only [Finset.mem_range] at hs
                  exact ⟨s + 2, Finset.mem_Icc.mpr (by omega), by omega⟩
                · intro t ht; simp only [Finset.mem_Icc] at ht
                  have : t - 2 + 2 = t := by omega
                  rw [this]
              · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
              · intro x hx hnx
                simp only [Finset.mem_Icc] at hx hnx
                rw [hf_s (k + 1 - r) 0 x (by omega)]
                simp
            rw [hsub]; ring
        rw [hrest]; ring
    have hz := congrArg zSum (funext hsplit)
    rw [zSum_add, zSum_add] at hz
    have hge2 := hge2_zSum S c hc0
    have hmk : PowerSeries.mk c = P - alpha := by ext n; simp [c, P, alpha]
    rw [hmk] at hge2
    have hs1 := hs1_eq S
    change evalB1 S = evalG S + zSum (polyB1_s1 S) + _ at hz
    linear_combination S * (1 - PowerSeries.X * S) * hz + hs1 + S * hge2
  have hB1p_eq : ∀ S : PowerSeries ℚ,
      S * (1 - PowerSeries.X * S) * evalB1p S =
        (1 - PowerSeries.X * S) * (evalG S - S * (PowerSeries.X + alpha)) +
        PowerSeries.X * S ^ 2 * (A1p - PowerSeries.X - alpha) := by
    intro S
    let c : ℕ → ℚ := fun k => A1p_coeff k - alpha_coeff k
    have hc0 : c 0 = 0 := by simp [c, A1p_coeff, alpha_coeff]
    have hsplit : ∀ m : ℕ,
        polyB1p S m = polyB1_s1 S m +
          (if m = 0 then 0 else ∑ r ∈ Finset.Icc 1 m, PowerSeries.C (c (m - r)) * S ^ r) := by
      intro m
      cases m with
      | zero => simp [polyB1p, polyB1_s1]
      | succ k =>
        simp only [polyB1p, polyB1_s1, Nat.succ_ne_zero, ↓reduceIte]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := Finset.mem_Icc.mp hr
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, map_zero, add_zero, Nat.cast_one, one_mul]
        have hrest :
            ∑ s ∈ Finset.range k, PowerSeries.C (((s + 2 : ℕ) : ℚ) * (f (k + 1) r (s + 2) : ℚ)) * S ^ r =
              PowerSeries.C (c (k + 1 - r)) * S ^ r := by
          rw [← Finset.sum_mul, ← map_sum]
          congr 2
          have hrew : ∀ s ∈ Finset.range k,
              ((s + 2 : ℕ) : ℚ) * (f (k + 1) r (s + 2) : ℚ) =
                ((s + 2 : ℕ) : ℚ) * (f (k + 1 - r) 0 (s + 2) : ℚ) := by
            intro s _
            rw [h4 (k + 1) r (s + 2) hr'.1 (by omega)]
          rw [Finset.sum_congr rfl hrew]
          by_cases hkr : k + 1 - r = 0
          · simp only [hkr, c, A1p_coeff, alpha_coeff, ↓reduceIte, sub_self]
            apply Finset.sum_eq_zero
            intro s _
            rw [hf0_ne 0 (s + 2) (Or.inr (by omega))]
            simp
          · simp only [c, A1p_coeff, alpha_coeff, hkr, ↓reduceIte]
            have hIcc : Finset.Icc 1 (k + 1 - r) = insert 1 (Finset.Icc 2 (k + 1 - r)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            simp only [Nat.cast_one, one_mul]
            have hsub : ∑ s ∈ Finset.range k, ((s + 2 : ℕ) : ℚ) * (f (k + 1 - r) 0 (s + 2) : ℚ) =
                ∑ t ∈ Finset.Icc 2 (k + 1 - r), (t : ℚ) * (f (k + 1 - r) 0 t : ℚ) := by
              symm
              rw [Finset.sum_subset (s₁ := Finset.Icc 2 (k + 1 - r)) (s₂ := Finset.Icc 2 (k + 1))]
              · refine Finset.sum_bij (fun t _ => t - 2) ?_ ?_ ?_ ?_
                · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
                · intro t1 ht1 t2 ht2 h; simp only [Finset.mem_Icc] at ht1 ht2; omega
                · intro s hs; simp only [Finset.mem_range] at hs
                  exact ⟨s + 2, Finset.mem_Icc.mpr (by omega), by omega⟩
                · intro t ht; simp only [Finset.mem_Icc] at ht
                  have : t - 2 + 2 = t := by omega
                  rw [this]
              · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
              · intro x hx hnx
                simp only [Finset.mem_Icc] at hx hnx
                rw [hf_s (k + 1 - r) 0 x (by omega)]
                simp
            rw [hsub]; ring
        rw [hrest]; ring
    have hz := congrArg zSum (funext hsplit)
    rw [zSum_add] at hz
    have hge2 := hge2_zSum S c hc0
    have hmk : PowerSeries.mk c = A1p - alpha := by ext n; simp [c, A1p, alpha]
    rw [hmk] at hge2
    have hs1 := hs1_eq S
    change evalB1p S = zSum (polyB1_s1 S) + _ at hz
    linear_combination S * (1 - PowerSeries.X * S) * hz + hs1 + S * hge2
  -- Now Proposition 4.4 (eq 6, multiplied by 1 - S):
  have hG_eq : ∀ S : PowerSeries ℚ,
      (1 - S) * evalG S =
        PowerSeries.X * S * (1 - S) +
        PowerSeries.X * S * (1 - S) * evalG S +
        2 * PowerSeries.X * (S * Q - evalB1 S) +
        PowerSeries.X * (1 - S) * (evalB1 S + evalB1p S) := by
    intro S
    have hpoly : ∀ m : ℕ,
        (1 - S) * polyG S m =
          (if m = 1 then S * (1 - S) else 0) +
          (if m = 0 then 0 else
            S * (1 - S) * polyG S (m - 1) +
            2 * (S * PowerSeries.C (Q_coeff (m - 1)) - polyB1 S (m - 1)) +
            (1 - S) * (polyB1 S (m - 1) + polyB1p S (m - 1))) := by
      intro m
      cases m with
      | zero => simp [polyG]
      | succ k =>
        cases k with
        | zero =>
          simp only [polyG, polyB1, polyB1p, Q_coeff, hf1, Nat.succ_ne_zero, ↓reduceIte,
            Finset.Icc_self, Finset.sum_singleton, and_true, true_and, Nat.cast_one, map_one,
            map_zero, one_mul, pow_one, mul_zero, add_zero, zero_add, sub_zero, Finset.range_zero,
            Finset.sum_empty]
          ring
        | succ j =>
          simp only [Nat.succ_ne_zero, Nat.add_eq_right, ↓reduceIte, zero_add, Nat.add_sub_cancel,
            polyG, polyB1, polyB1p, Q_coeff]
          -- Expand f (j+2) r 0 using hf_rec
          have hf_r0 : ∀ r ∈ Finset.Icc 1 (j + 2),
              (f (j + 2) r 0 : ℚ) =
                (if 2 ≤ r then (f (j + 1) (r - 1) 0 : ℚ) else 0) +
                (∑ R ∈ Finset.Icc (r + 1) (j + 1), ∑ s ∈ Finset.range (j + 2),
                  2 * (f (j + 1) R s : ℚ)) +
                (if r ≤ j + 1 then ∑ s ∈ Finset.range (j + 2), ((s : ℚ) + 1) * (f (j + 1) r s : ℚ) else 0) := by
            intro r hr
            have hr' := Finset.mem_Icc.mp hr
            rw [hf_rec (j + 1) r 0]
            push_cast
            rw [Finset.sum_range_succ']
            -- R = 0 contributes 0 because f (j+1) 0 0 = 0 and for s >= 1 transMult 0 s r 0 = 0
            have hR0 : ∑ s ∈ Finset.range (j + 2), (f (j + 1) 0 s : ℚ) * (transMult 0 s r 0 : ℚ) = 0 := by
              apply Finset.sum_eq_zero
              intro s _
              by_cases hs : s = 0
              · subst hs; rw [hf_pos (j + 1) (by omega)]; simp
              · unfold transMult; simp [hs]; omega
            rw [hR0, add_zero]
            -- Reindex R+1 as R in Icc 1 (j+1)
            have hidx :
                ∑ R ∈ Finset.range (j + 1), ∑ s ∈ Finset.range (j + 2),
                    (f (j + 1) (R + 1) s : ℚ) * (transMult (R + 1) s r 0 : ℚ) =
                  ∑ R ∈ Finset.Icc 1 (j + 1), ∑ s ∈ Finset.range (j + 2),
                    (f (j + 1) R s : ℚ) * (transMult R s r 0 : ℚ) := by
              refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
              · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
              · intro i1 _ i2 _ h; omega
              · intro R hR; simp only [Finset.mem_Icc] at hR
                exact ⟨R - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro i _; rfl
            rw [hidx]
            have htm : ∀ R ∈ Finset.Icc 1 (j + 1), ∀ s,
                (f (j + 1) R s : ℚ) * (transMult R s r 0 : ℚ) =
                  (if r = R + 1 ∧ s = 0 then (f (j + 1) R s : ℚ) else 0) +
                  (if r + 1 ≤ R then 2 * (f (j + 1) R s : ℚ) else 0) +
                  (if r = R then ((s : ℚ) + 1) * (f (j + 1) R s : ℚ) else 0) := by
              intro R hR s
              have hR' := Finset.mem_Icc.mp hR
              unfold transMult
              have hRz : R ≠ 0 := by omega
              have hrz : r ≠ 0 := by omega
              have h1r : 1 ≤ r := hr'.1
              have hA' : (r = R + 1 ∧ 0 = s) ↔ (r = R + 1 ∧ s = 0) := by omega
              simp only [hRz, hrz, h1r, ↓reduceIte, false_and, Nat.reduceEqDiff, and_false, and_true,
                add_zero, zero_add, true_and, hA']
              push_cast
              split_ifs <;> ring
            have hcongr :
                ∑ R ∈ Finset.Icc 1 (j + 1), ∑ s ∈ Finset.range (j + 2),
                    (f (j + 1) R s : ℚ) * (transMult R s r 0 : ℚ) =
                  (∑ R ∈ Finset.Icc 1 (j + 1), ∑ s ∈ Finset.range (j + 2),
                    if r = R + 1 ∧ s = 0 then (f (j + 1) R s : ℚ) else 0) +
                  (∑ R ∈ Finset.Icc 1 (j + 1), ∑ s ∈ Finset.range (j + 2),
                    if r + 1 ≤ R then 2 * (f (j + 1) R s : ℚ) else 0) +
                  (∑ R ∈ Finset.Icc 1 (j + 1), ∑ s ∈ Finset.range (j + 2),
                    if r = R then ((s : ℚ) + 1) * (f (j + 1) R s : ℚ) else 0) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun R hR => Finset.sum_congr rfl fun s _ => htm R hR s
            rw [hcongr]
            congr 1
            · congr 1
              · -- First term: R = r - 1, s = 0
                by_cases hr2 : 2 ≤ r
                · simp only [hr2, ↓reduceIte]
                  rw [Finset.sum_eq_single (r - 1)]
                  · rw [Finset.sum_eq_single 0]
                    · have hr_eq : r - 1 + 1 = r := by omega
                      simp [hr_eq]
                    · intro s _ hs; simp [hs]
                    · intro h; simp at h
                  · intro R _ hR
                    apply Finset.sum_eq_zero
                    intro s _
                    have : r ≠ R + 1 := by omega
                    simp [this]
                  · intro h
                    simp only [Finset.mem_Icc] at h
                    omega
                · simp only [hr2, ↓reduceIte]
                  apply Finset.sum_eq_zero
                  intro R hR
                  apply Finset.sum_eq_zero
                  intro s _
                  have hR' := Finset.mem_Icc.mp hR
                  have : r ≠ R + 1 := by omega
                  simp [this]
              · -- Second term: R in Icc (r+1) (j+1)
                have hinner : ∀ R ∈ Finset.Icc 1 (j + 1),
                    (∑ s ∈ Finset.range (j + 2), if r + 1 ≤ R then 2 * (f (j + 1) R s : ℚ) else 0) =
                    if r + 1 ≤ R then ∑ s ∈ Finset.range (j + 2), 2 * (f (j + 1) R s : ℚ) else 0 := by
                  intro R _; split_ifs <;> simp
                rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext R; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            · -- Third term: R = r
              by_cases hrj : r ≤ j + 1
              · simp only [hrj, ↓reduceIte]
                rw [Finset.sum_eq_single r]
                · simp
                · intro R _ hR
                  apply Finset.sum_eq_zero
                  intro s _
                  have : r ≠ R := Ne.symm hR
                  simp [this]
                · intro h
                  simp only [Finset.mem_Icc] at h; omega
              · simp only [hrj, ↓reduceIte]
                apply Finset.sum_eq_zero
                intro R hR
                apply Finset.sum_eq_zero
                intro s _
                have hR' := Finset.mem_Icc.mp hR
                have : r ≠ R := by omega
                simp [this]
          -- Plug hf_r0 into LHS
          have hLHS_rew :
              ∑ r ∈ Finset.Icc 1 (j + 2), PowerSeries.C (f (j + 2) r 0 : ℚ) * S ^ r =
                (∑ r ∈ Finset.Icc 1 (j + 2),
                  (if 2 ≤ r then PowerSeries.C (f (j + 1) (r - 1) 0 : ℚ) * S ^ r else 0)) +
                (∑ r ∈ Finset.Icc 1 (j + 2),
                  (∑ R ∈ Finset.Icc (r + 1) (j + 1), ∑ s ∈ Finset.range (j + 2),
                    2 * PowerSeries.C (f (j + 1) R s : ℚ) * S ^ r)) +
                (∑ r ∈ Finset.Icc 1 (j + 2),
                  (if r ≤ j + 1 then
                    ∑ s ∈ Finset.range (j + 2),
                      PowerSeries.C (((s : ℚ) + 1) * (f (j + 1) r s : ℚ)) * S ^ r else 0)) := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [hf_r0 r hr, map_add, map_add, add_mul, add_mul]
            congr 1
            · congr 1
              · split_ifs <;> simp
              · rw [map_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun R _ => ?_
                rw [map_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [map_mul, map_ofNat]
            · split_ifs
              · rw [map_sum, Finset.sum_mul]
              · simp
          rw [hLHS_rew, mul_add, mul_add]
          -- Match each of the 3 summands!
          have hpart1 :
              (1 - S) * ∑ r ∈ Finset.Icc 1 (j + 2),
                  (if 2 ≤ r then PowerSeries.C (f (j + 1) (r - 1) 0 : ℚ) * S ^ r else 0) =
                S * (1 - S) * ∑ r ∈ Finset.Icc 1 (j + 1), PowerSeries.C (f (j + 1) r 0 : ℚ) * S ^ r := by
            rw [← Finset.sum_filter]
            have hflt : Finset.filter (fun r => 2 ≤ r) (Finset.Icc 1 (j + 2)) = Finset.Icc 2 (j + 2) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [hflt, mul_comm S (1 - S), mul_assoc (1 - S)]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
            · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
            · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
            · intro r' hr'; simp only [Finset.mem_Icc] at hr'
              exact ⟨r' + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
            · intro r hr
              simp only [Finset.mem_Icc] at hr
              have : S ^ r = S * S ^ (r - 1) := by
                conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
              rw [this]; ring
          have hpart2 :
              (1 - S) * ∑ r ∈ Finset.Icc 1 (j + 2),
                  ∑ R ∈ Finset.Icc (r + 1) (j + 1), ∑ s ∈ Finset.range (j + 2),
                    2 * PowerSeries.C (f (j + 1) R s : ℚ) * S ^ r =
                2 * (S * PowerSeries.C (∑ R ∈ Finset.Icc 1 (j + 1), ∑ s ∈ Finset.range (j + 2),
                    (f (j + 1) R s : ℚ)) -
                  ∑ R ∈ Finset.Icc 1 (j + 1), ∑ s ∈ Finset.range (j + 2),
                    PowerSeries.C (f (j + 1) R s : ℚ) * S ^ R) := by
            have hswap :
                ∑ r ∈ Finset.Icc 1 (j + 2), ∑ R ∈ Finset.Icc (r + 1) (j + 1),
                    ∑ s ∈ Finset.range (j + 2), 2 * PowerSeries.C (f (j + 1) R s : ℚ) * S ^ r =
                  ∑ R ∈ Finset.Icc 1 (j + 1), ∑ r ∈ Finset.Icc 1 (R - 1),
                    ∑ s ∈ Finset.range (j + 2), 2 * PowerSeries.C (f (j + 1) R s : ℚ) * S ^ r := by
              have h1 :
                  ∑ r ∈ Finset.Icc 1 (j + 2), ∑ R ∈ Finset.Icc (r + 1) (j + 1),
                      ∑ s ∈ Finset.range (j + 2), 2 * PowerSeries.C (f (j + 1) R s : ℚ) * S ^ r =
                    ∑ r ∈ Finset.Icc 1 (j + 2), ∑ R ∈ Finset.Icc 1 (j + 1),
                      if r + 1 ≤ R then
                        ∑ s ∈ Finset.range (j + 2), 2 * PowerSeries.C (f (j + 1) R s : ℚ) * S ^ r
                      else 0 := by
                refine Finset.sum_congr rfl fun r hr => ?_
                have hr' := Finset.mem_Icc.mp hr
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext R; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
              rw [h1, Finset.sum_comm]
              refine Finset.sum_congr rfl fun R hR => ?_
              have hR' := Finset.mem_Icc.mp hR
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [hswap, Finset.mul_sum]
            simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun R hR => ?_
            have hR' := Finset.mem_Icc.mp hR
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.mul_sum]
            have hgeom : (1 - S) * ∑ r ∈ Finset.Icc 1 (R - 1), S ^ r = S - S ^ R := by
              have hidx : ∑ r ∈ Finset.Icc 1 (R - 1), S ^ r = S * ∑ i ∈ Finset.range (R - 1), S ^ i := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
                · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
                · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
                · intro i hi; simp only [Finset.mem_range] at hi
                  exact ⟨i + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
                · intro r hr; simp only [Finset.mem_Icc] at hr
                  conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
              rw [hidx]
              have hg := geom_sum_mul S (R - 1)
              have hSR : S * S ^ (R - 1) = S ^ R := by
                conv_rhs => rw [show R = (R - 1) + 1 by omega, pow_succ']
              linear_combination -S * hg - hSR
            have hfac : ∑ r ∈ Finset.Icc 1 (R - 1), 2 * PowerSeries.C (f (j + 1) R s : ℚ) * S ^ r =
                2 * PowerSeries.C (f (j + 1) R s : ℚ) * ∑ r ∈ Finset.Icc 1 (R - 1), S ^ r := by
              rw [Finset.mul_sum]
            rw [hfac]
            linear_combination 2 * PowerSeries.C (f (j + 1) R s : ℚ) * hgeom
          have hpart3 :
              (1 - S) * ∑ r ∈ Finset.Icc 1 (j + 2),
                  (if r ≤ j + 1 then
                    ∑ s ∈ Finset.range (j + 2),
                      PowerSeries.C (((s : ℚ) + 1) * (f (j + 1) r s : ℚ)) * S ^ r else 0) =
                (1 - S) * ((∑ r ∈ Finset.Icc 1 (j + 1), ∑ s ∈ Finset.range (j + 2),
                    PowerSeries.C (f (j + 1) r s : ℚ) * S ^ r) +
                  (∑ r ∈ Finset.Icc 1 (j + 1), ∑ s ∈ Finset.range (j + 2),
                    PowerSeries.C ((s : ℚ) * (f (j + 1) r s : ℚ)) * S ^ r)) := by
            congr 1
            rw [← Finset.sum_filter, ← Finset.sum_add_distrib]
            have hflt : Finset.filter (fun r => r ≤ j + 1) (Finset.Icc 1 (j + 2)) =
                Finset.Icc 1 (j + 1) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [hflt]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => ?_
            have : ((s : ℚ) + 1) * (f (j + 1) r s : ℚ) =
                (f (j + 1) r s : ℚ) + (s : ℚ) * (f (j + 1) r s : ℚ) := by ring
            rw [this, map_add, add_mul]
          rw [hpart1, hpart2, hpart3]
    have hz := congrArg zSum (funext hpoly)
    rw [zSum_mul_left, zSum_add, zSum_single_one,
      zSum_shift (p := fun k => S * (1 - S) * polyG S k +
        2 * (S * PowerSeries.C (Q_coeff k) - polyB1 S k) +
        (1 - S) * (polyB1 S k + polyB1p S k)),
      zSum_add, zSum_add, zSum_mul_left, zSum_mul_left, zSum_sub, zSum_mul_left, zSum_C,
      zSum_mul_left, zSum_add] at hz
    change (1 - S) * evalG S =
      PowerSeries.X * (S * (1 - S)) +
      PowerSeries.X * (S * (1 - S) * evalG S + 2 * (S * Q - evalB1 S) + (1 - S) * (evalB1 S + evalB1p S)) at hz
    linear_combination hz
  -- Second kernel: combine hG_eq, hB1_eq, hB1p_eq at S = U_ser!
  have hU_ker : 1 + 3 * PowerSeries.X - U_ser + PowerSeries.X * U_ser ^ 2 = 0 := by
    linear_combination -U_ser_eq
  have hU_ne : U_ser ≠ 0 := by
    intro h
    have h0 := U_ser_const
    rw [h, map_zero] at h0
    norm_num at h0
  have hX_ne : (PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h1 : PowerSeries.coeff 1 (PowerSeries.X : PowerSeries ℚ) = 0 := by rw [h]; simp
    simp at h1
  let Phi : PowerSeries ℚ :=
    PowerSeries.X * A1p * (1 - U_ser) - PowerSeries.X * P * (1 + U_ser) +
    2 * Q * (1 - PowerSeries.X * U_ser) + 2 * alpha +
    PowerSeries.X * U_ser ^ 2 - PowerSeries.X * U_ser - U_ser + 2 * PowerSeries.X + 1
  have hEq10 : PowerSeries.X * U_ser ^ 2 * Phi = 0 := by
    have hG := hG_eq U_ser
    have hB1 := hB1_eq U_ser
    have hB1p := hB1p_eq U_ser
    -- U*(1-X*U)*hG + X*(1+U)*hB1 - X*(1-U)*hB1p gives U*(1-X*U)*(1+3*X-U+X*U^2)*evalG U - X*U^2*Phi = 0
    have hcomb :
        U_ser * (1 - PowerSeries.X * U_ser) * (1 + 3 * PowerSeries.X - U_ser + PowerSeries.X * U_ser ^ 2) * evalG U_ser =
          PowerSeries.X * U_ser ^ 2 * Phi := by
      dsimp only [Phi]
      linear_combination
        U_ser * (1 - PowerSeries.X * U_ser) * hG -
        PowerSeries.X * (1 + U_ser) * hB1 +
        PowerSeries.X * (1 - U_ser) * hB1p
    rw [hU_ker] at hcomb
    linear_combination -hcomb
  have hPhi0 : Phi = 0 := by
    rcases mul_eq_zero.mp hEq10 with hXU | h
    · rcases mul_eq_zero.mp hXU with hX | hU2
      · exact absurd hX hX_ne
      · exact absurd (eq_zero_of_pow_eq_zero hU2) hU_ne
    · exact h
  -- Final algebraic elimination: V_ser * (T * (2 - X*(1+U)*(1+V)) - X*(1+U)) = 0!
  have hV_final : V_ser * (T * (2 - PowerSeries.X * (1 + U_ser) * (1 + V_ser)) -
      PowerSeries.X * (1 + U_ser)) = 0 := by
    have hVsq : PowerSeries.X * V_ser ^ 2 = V_ser - 1 := by linear_combination -V_ser_eq
    have hUsq : PowerSeries.X * U_ser ^ 2 = U_ser - 1 - 3 * PowerSeries.X := by
      linear_combination -U_ser_eq
    dsimp only [Phi] at hPhi0
    linear_combination
      V_ser * hPhi0 -
      V_ser * (1 - U_ser) * hA1p_eq -
      (2 - PowerSeries.X * (1 + U_ser)) * hVQ -
      (V_ser * (1 - U_ser) - PowerSeries.X * V_ser * (1 + U_ser)) * hP_sub_alpha -
      V_ser * hUsq -
      T * (2 - PowerSeries.X * (1 + U_ser)) * hVsq
  rcases mul_eq_zero.mp hV_final with hV | hres
  · exact absurd hV hV_ne
  · linear_combination hres

-- ============================================================================
-- Part 2: Basic properties of nonnesting 123-avoiding doubled words & labels
-- ============================================================================

private abbrev W (n : ℕ) := {w : Fin (2 * n) → Fin n // isNonnesting123Word w}

private def occSet {n : ℕ} (w : Fin (2 * n) → Fin n) (a : Fin n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun i => w i = a)

private lemma occSet_card {n : ℕ} (w : W n) (a : Fin n) : (occSet w.1 a).card = 2 := by
  have h := w.2.1 a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  exact h

private lemma occSet_nonempty {n : ℕ} (w : W n) (a : Fin n) : (occSet w.1 a).Nonempty := by
  rw [← Finset.card_pos, occSet_card]
  omega

private def p1 {n : ℕ} (w : W n) (a : Fin n) : Fin (2 * n) :=
  (occSet w.1 a).min' (occSet_nonempty w a)

private def p2 {n : ℕ} (w : W n) (a : Fin n) : Fin (2 * n) :=
  (occSet w.1 a).max' (occSet_nonempty w a)

private lemma p1_mem {n : ℕ} (w : W n) (a : Fin n) : w.1 (p1 w a) = a := by
  have h : p1 w a ∈ occSet w.1 a := Finset.min'_mem _ _
  simpa [occSet] using h

private lemma p2_mem {n : ℕ} (w : W n) (a : Fin n) : w.1 (p2 w a) = a := by
  have h : p2 w a ∈ occSet w.1 a := Finset.max'_mem _ _
  simpa [occSet] using h

private lemma p1_le {n : ℕ} (w : W n) {a : Fin n} {i : Fin (2 * n)} (hi : w.1 i = a) :
    p1 w a ≤ i :=
  Finset.min'_le _ i (by simpa [occSet] using hi)

private lemma le_p2 {n : ℕ} (w : W n) {a : Fin n} {i : Fin (2 * n)} (hi : w.1 i = a) :
    i ≤ p2 w a :=
  Finset.le_max' _ i (by simpa [occSet] using hi)

private lemma p1_lt_p2 {n : ℕ} (w : W n) (a : Fin n) : p1 w a < p2 w a := by
  have hle : p1 w a ≤ p2 w a := p1_le w (p2_mem w a)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hsub : occSet w.1 a ⊆ {p1 w a} := by
      intro x hx
      have hx' : w.1 x = a := by simpa [occSet] using hx
      have h1 : p1 w a ≤ x := p1_le w hx'
      have h2 : x ≤ p1 w a := heq ▸ le_p2 w hx'
      simp [le_antisymm h2 h1]
    have hcard := Finset.card_le_card hsub
    rw [occSet_card, Finset.card_singleton] at hcard
    omega

private lemma occSet_eq_pair {n : ℕ} (w : W n) (a : Fin n) :
    occSet w.1 a = {p1 w a, p2 w a} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.min'_mem _ _
    · exact Finset.max'_mem _ _
  · rw [occSet_card, Finset.card_pair (ne_of_lt (p1_lt_p2 w a))]

private lemma eq_p1_or_p2 {n : ℕ} (w : W n) {a : Fin n} {i : Fin (2 * n)} (hi : w.1 i = a) :
    i = p1 w a ∨ i = p2 w a := by
  have hm : i ∈ occSet w.1 a := by simpa [occSet] using hi
  rw [occSet_eq_pair] at hm
  simpa using hm

private lemma p1_eq_of_lt {n : ℕ} (w : W n) {i j : Fin (2 * n)} (hij : i < j)
    (heq : w.1 i = w.1 j) : p1 w (w.1 i) = i ∧ p2 w (w.1 i) = j := by
  have hi := eq_p1_or_p2 w (a := w.1 i) rfl
  have hj := eq_p1_or_p2 w (a := w.1 i) heq.symm
  have hlt := p1_lt_p2 w (w.1 i)
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exfalso; exact ne_of_lt hij (hi.trans hj.symm)
  · exact ⟨hi.symm, hj.symm⟩
  · exfalso; rw [hi, hj] at hij; exact not_lt_of_gt hlt hij
  · exfalso; exact ne_of_lt hij (hi.trans hj.symm)

private lemma p1_inj {n : ℕ} (w : W n) {a b : Fin n} (h : p1 w a = p1 w b) : a = b := by
  have := congrArg w.1 h
  rwa [p1_mem, p1_mem] at this

private lemma p2_inj {n : ℕ} (w : W n) {a b : Fin n} (h : p2 w a = p2 w b) : a = b := by
  have := congrArg w.1 h
  rwa [p2_mem, p2_mem] at this

-- Lemma 2.1: FIFO closure
private lemma fifo_closure {n : ℕ} (w : W n) (a b : Fin n)
    (h1 : p1 w a < p1 w b) (h2 : p2 w b ≤ p2 w a) : False := by
  have hab : a ≠ b := fun h => by subst h; exact lt_irrefl _ h1
  have hne : p2 w b ≠ p2 w a := fun h => hab (p2_inj w h).symm
  have hlt : p2 w b < p2 w a := lt_of_le_of_ne h2 hne
  have heq := w.2.2.1 (p1 w a) (p1 w b) (p2 w b) (p2 w a) h1 (p1_lt_p2 w b) hlt
    (by rw [p1_mem, p2_mem]) (by rw [p1_mem, p2_mem])
  rw [p1_mem, p1_mem] at heq
  exact hab heq

-- Weakly decreasing initial segment
private def isWeakDecPrefix {n : ℕ} (w : Fin (2 * n) → Fin n) (L : ℕ) : Prop :=
  L ≤ 2 * n ∧ ∀ i j : Fin (2 * n), i.1 < j.1 → j.1 < L → w j ≤ w i

private instance {n : ℕ} (w : Fin (2 * n) → Fin n) (L : ℕ) : Decidable (isWeakDecPrefix w L) := by
  unfold isWeakDecPrefix
  infer_instance

private lemma isWeakDecPrefix_zero {n : ℕ} (w : Fin (2 * n) → Fin n) : isWeakDecPrefix w 0 :=
  ⟨Nat.zero_le _, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

private def prefLen {n : ℕ} (w : Fin (2 * n) → Fin n) : ℕ :=
  ((Finset.range (2 * n + 1)).filter (isWeakDecPrefix w)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), isWeakDecPrefix_zero w⟩⟩

private lemma prefLen_spec {n : ℕ} (w : Fin (2 * n) → Fin n) : isWeakDecPrefix w (prefLen w) := by
  have hm := Finset.max'_mem ((Finset.range (2 * n + 1)).filter (isWeakDecPrefix w))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), isWeakDecPrefix_zero w⟩⟩
  exact (Finset.mem_filter.mp hm).2

private lemma prefLen_le {n : ℕ} (w : Fin (2 * n) → Fin n) : prefLen w ≤ 2 * n :=
  (prefLen_spec w).1

private lemma le_prefLen {n : ℕ} {w : Fin (2 * n) → Fin n} {L : ℕ} (h : isWeakDecPrefix w L) :
    L ≤ prefLen w := by
  apply Finset.le_max'
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := h.1; omega), h⟩

private lemma prefLen_pos {n : ℕ} (w : Fin (2 * n) → Fin n) (hn : 1 ≤ n) : 1 ≤ prefLen w := by
  apply le_prefLen
  exact ⟨by omega, fun i j hij hj => by omega⟩

private lemma prefLen_lt_ascent {n : ℕ} (w : Fin (2 * n) → Fin n) (hL : prefLen w < 2 * n) :
    1 ≤ prefLen w ∧ w ⟨prefLen w - 1, by omega⟩ < w ⟨prefLen w, hL⟩ := by
  have hnot : ¬ isWeakDecPrefix w (prefLen w + 1) := by
    intro h
    have := le_prefLen h
    omega
  unfold isWeakDecPrefix at hnot
  push Not at hnot
  rcases hnot (by omega) with ⟨i, j, hij, hj, hw⟩
  have hj_eq : j.1 = prefLen w := by
    by_contra hne
    have hjlt : j.1 < prefLen w := by omega
    exact not_lt_of_ge ((prefLen_spec w).2 i j hij hjlt) hw
  have hpos : 1 ≤ prefLen w := by omega
  refine ⟨hpos, ?_⟩
  have hjeq : j = ⟨prefLen w, hL⟩ := Fin.ext hj_eq
  rw [hjeq] at hw
  by_cases hi_last : i.1 = prefLen w - 1
  · have : i = ⟨prefLen w - 1, by omega⟩ := Fin.ext hi_last
    rwa [← this]
  · have hile : i.1 < prefLen w - 1 := by omega
    have hdec := (prefLen_spec w).2 i ⟨prefLen w - 1, by omega⟩ hile (by show prefLen w - 1 < prefLen w; omega)
    exact lt_of_le_of_lt hdec hw

private lemma eq_prefLen_of {n : ℕ} {w : Fin (2 * n) → Fin n} {L : ℕ}
    (hdec : isWeakDecPrefix w L)
    (hmax : L = 2 * n ∨ ∃ (h1 : L - 1 < 2 * n) (h2 : L < 2 * n), 1 ≤ L ∧ w ⟨L - 1, h1⟩ < w ⟨L, h2⟩) :
    prefLen w = L := by
  apply le_antisymm
  · rcases hmax with rfl | ⟨h1, h2, hpos, hlt⟩
    · exact prefLen_le w
    · by_contra hgt
      push Not at hgt
      have hbad := (prefLen_spec w).2 ⟨L - 1, h1⟩ ⟨L, h2⟩ (by dsimp; omega) (by dsimp; omega)
      exact not_lt_of_ge hbad hlt
  · exact le_prefLen hdec

-- Label (rVal, sVal)
private def isPairPrefix {n : ℕ} (w : Fin (2 * n) → Fin n) (r : ℕ) : Prop :=
  2 * r ≤ prefLen w ∧
    ∀ k < r, ∀ (h1 : 2 * k < 2 * n) (h2 : 2 * k + 1 < 2 * n), w ⟨2 * k, h1⟩ = w ⟨2 * k + 1, h2⟩

private instance {n : ℕ} (w : Fin (2 * n) → Fin n) (r : ℕ) : Decidable (isPairPrefix w r) := by
  unfold isPairPrefix
  infer_instance

private lemma isPairPrefix_zero {n : ℕ} (w : Fin (2 * n) → Fin n) : isPairPrefix w 0 :=
  ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩

private def rVal {n : ℕ} (w : Fin (2 * n) → Fin n) : ℕ :=
  ((Finset.range (n + 1)).filter (isPairPrefix w)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), isPairPrefix_zero w⟩⟩

private def sVal {n : ℕ} (w : Fin (2 * n) → Fin n) : ℕ :=
  prefLen w - 2 * rVal w

private def wordLabel {n : ℕ} (w : W n) : ℕ × ℕ :=
  (rVal w.1, sVal w.1)

private lemma rVal_spec {n : ℕ} (w : Fin (2 * n) → Fin n) : isPairPrefix w (rVal w) := by
  have hm := Finset.max'_mem ((Finset.range (n + 1)).filter (isPairPrefix w))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), isPairPrefix_zero w⟩⟩
  exact (Finset.mem_filter.mp hm).2

private lemma le_rVal {n : ℕ} {w : Fin (2 * n) → Fin n} {r : ℕ} (h : isPairPrefix w r) :
    r ≤ rVal w := by
  have hle : 2 * r ≤ 2 * n := le_trans h.1 (prefLen_le w)
  apply Finset.le_max'
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩

private lemma two_mul_rVal_add_sVal {n : ℕ} (w : Fin (2 * n) → Fin n) :
    2 * rVal w + sVal w = prefLen w := by
  have h := (rVal_spec w).1
  unfold sVal
  omega

private lemma rVal_pair_p1_p2 {n : ℕ} (w : W n) {k : ℕ} (hk : k < rVal w.1)
    (h1 : 2 * k < 2 * n) (h2 : 2 * k + 1 < 2 * n) :
    p1 w (w.1 ⟨2 * k, h1⟩) = ⟨2 * k, h1⟩ ∧ p2 w (w.1 ⟨2 * k, h1⟩) = ⟨2 * k + 1, h2⟩ := by
  have heq := (rVal_spec w.1).2 k hk h1 h2
  exact p1_eq_of_lt w (by show 2 * k < 2 * k + 1; omega) heq

private lemma rVal_maximal {n : ℕ} (w : Fin (2 * n) → Fin n)
    (h : 2 * rVal w + 1 < prefLen w) (h1 : 2 * rVal w < 2 * n) (h2 : 2 * rVal w + 1 < 2 * n) :
    w ⟨2 * rVal w, h1⟩ ≠ w ⟨2 * rVal w + 1, h2⟩ := by
  intro heq
  have hpp : isPairPrefix w (rVal w + 1) := by
    refine ⟨by omega, fun k hk h1' h2' => ?_⟩
    by_cases hlt : k < rVal w
    · exact (rVal_spec w).2 k hlt h1' h2'
    · have hk_eq : k = rVal w := by omega
      subst hk_eq
      exact heq
  have := le_rVal hpp
  omega

-- Lemma 3.2: Every position in [2 * rVal w, prefLen w) is a first occurrence, with p2 >= prefLen w
private lemma open_prefix_p1 {n : ℕ} (w : W n) {t : ℕ}
    (ht1 : 2 * rVal w.1 ≤ t) (ht2 : t < prefLen w.1) (htn : t < 2 * n) :
    p1 w (w.1 ⟨t, htn⟩) = ⟨t, htn⟩ := by
  -- Strong induction on t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_contra hne
    have hle : p1 w (w.1 ⟨t, htn⟩) ≤ ⟨t, htn⟩ := p1_le w rfl
    have hlt : p1 w (w.1 ⟨t, htn⟩) < ⟨t, htn⟩ := lt_of_le_of_ne hle hne
    have hp2_eq : p2 w (w.1 ⟨t, htn⟩) = ⟨t, htn⟩ := by
      rcases eq_p1_or_p2 w (a := w.1 ⟨t, htn⟩) rfl with h1 | h2
      · exact absurd h1.symm hne
      · exact h2.symm
    -- Cannot have (p1 w a).1 < 2 * rVal w.1
    have hp1_ge : 2 * rVal w.1 ≤ (p1 w (w.1 ⟨t, htn⟩)).1 := by
      by_contra hlt2r
      push Not at hlt2r
      let k := (p1 w (w.1 ⟨t, htn⟩)).1 / 2
      have hk : k < rVal w.1 := by omega
      have hL := prefLen_le w.1
      have h2r := (rVal_spec w.1).1
      have hk1 : 2 * k < 2 * n := by omega
      have hk2 : 2 * k + 1 < 2 * n := by omega
      have hpair := rVal_pair_p1_p2 w hk hk1 hk2
      have hp1_cases : (p1 w (w.1 ⟨t, htn⟩)).1 = 2 * k ∨ (p1 w (w.1 ⟨t, htn⟩)).1 = 2 * k + 1 := by omega
      rcases hp1_cases with h_even | h_odd
      · have heq_idx : p1 w (w.1 ⟨t, htn⟩) = ⟨2 * k, hk1⟩ := Fin.ext h_even
        have ha_eq : w.1 ⟨t, htn⟩ = w.1 ⟨2 * k, hk1⟩ := by
          rw [← p1_mem w (w.1 ⟨t, htn⟩), heq_idx]
        have hp2_k : p2 w (w.1 ⟨t, htn⟩) = ⟨2 * k + 1, hk2⟩ := by rw [ha_eq]; exact hpair.2
        rw [hp2_eq] at hp2_k
        have := congrArg Fin.val hp2_k
        dsimp at this
        omega
      · have heq_idx : p1 w (w.1 ⟨t, htn⟩) = ⟨2 * k + 1, hk2⟩ := Fin.ext h_odd
        have ha_eq : w.1 ⟨t, htn⟩ = w.1 ⟨2 * k, hk1⟩ := by
          rw [← p1_mem w (w.1 ⟨t, htn⟩), heq_idx, ← (rVal_spec w.1).2 k hk hk1 hk2]
        have hp1_k : p1 w (w.1 ⟨t, htn⟩) = ⟨2 * k, hk1⟩ := by rw [ha_eq]; exact hpair.1
        rw [heq_idx] at hp1_k
        have := congrArg Fin.val hp1_k
        dsimp at this
        omega
    -- So 2 * rVal w.1 <= (p1 w a).1 < t
    have h2r_lt : 2 * rVal w.1 + 1 < prefLen w.1 →
        ∀ (h1 : 2 * rVal w.1 < 2 * n) (h2 : 2 * rVal w.1 + 1 < 2 * n),
          w.1 ⟨2 * rVal w.1, h1⟩ ≠ w.1 ⟨2 * rVal w.1 + 1, h2⟩ := rVal_maximal w.1
    have hlt_val : (p1 w (w.1 ⟨t, htn⟩)).1 < t := hlt
    have h2r_n : 2 * rVal w.1 < 2 * n := by omega
    have h2r1_n : 2 * rVal w.1 + 1 < 2 * n := by omega
    by_cases h_eq2r : (p1 w (w.1 ⟨t, htn⟩)).1 = 2 * rVal w.1
    · -- Then w (2*r) = w t
      have hw_eq : w.1 ⟨2 * rVal w.1, h2r_n⟩ = w.1 ⟨t, htn⟩ := by
        have : p1 w (w.1 ⟨t, htn⟩) = ⟨2 * rVal w.1, h2r_n⟩ := Fin.ext h_eq2r
        rw [← this, p1_mem]
      by_cases ht_eq : t = 2 * rVal w.1 + 1
      · have hne2r := h2r_lt (by omega) h2r_n h2r1_n
        have : (⟨t, htn⟩ : Fin (2 * n)) = ⟨2 * rVal w.1 + 1, h2r1_n⟩ := Fin.ext ht_eq
        rw [this] at hw_eq
        exact hne2r hw_eq
      · have ht_ge : 2 * rVal w.1 + 1 < t := by omega
        have hdec1 := (prefLen_spec w.1).2 ⟨2 * rVal w.1, h2r_n⟩ ⟨2 * rVal w.1 + 1, h2r1_n⟩
          (by dsimp; omega) (by dsimp; omega)
        have hdec2 := (prefLen_spec w.1).2 ⟨2 * rVal w.1 + 1, h2r1_n⟩ ⟨t, htn⟩
          (by dsimp; omega) (by dsimp; omega)
        rw [← hw_eq] at hdec2
        exact h2r_lt (by omega) h2r_n h2r1_n (le_antisymm hdec2 hdec1)
    · -- (p1 w a).1 > 2 * rVal w.1; use FIFO closure with c = w (2 * rVal w.1)
      have hc_p1 : p1 w (w.1 ⟨2 * rVal w.1, h2r_n⟩) = ⟨2 * rVal w.1, h2r_n⟩ :=
        ih (2 * rVal w.1) (by omega) le_rfl (by omega) h2r_n
      have hc_p2_ge : t ≤ (p2 w (w.1 ⟨2 * rVal w.1, h2r_n⟩)).1 := by
        by_contra hlt_t
        push Not at hlt_t
        let q := (p2 w (w.1 ⟨2 * rVal w.1, h2r_n⟩)).1
        have hq_gt : 2 * rVal w.1 < q := by
          have := p1_lt_p2 w (w.1 ⟨2 * rVal w.1, h2r_n⟩)
          rw [hc_p1] at this
          exact this
        have hq_n : q < 2 * n := (p2 w (w.1 ⟨2 * rVal w.1, h2r_n⟩)).2
        have hq_p1 := ih q hlt_t (by omega) (by omega) hq_n
        have hq_eq : (⟨q, hq_n⟩ : Fin (2 * n)) = p2 w (w.1 ⟨2 * rVal w.1, h2r_n⟩) := Fin.ext rfl
        rw [hq_eq, p2_mem] at hq_p1
        exact ne_of_lt (p1_lt_p2 w (w.1 ⟨2 * rVal w.1, h2r_n⟩)) hq_p1
      have h1 : p1 w (w.1 ⟨2 * rVal w.1, h2r_n⟩) < p1 w (w.1 ⟨t, htn⟩) := by
        rw [hc_p1]
        show 2 * rVal w.1 < (p1 w (w.1 ⟨t, htn⟩)).1
        omega
      have h2 : p2 w (w.1 ⟨t, htn⟩) ≤ p2 w (w.1 ⟨2 * rVal w.1, h2r_n⟩) := by
        rw [hp2_eq]
        exact hc_p2_ge
      exact fifo_closure w _ _ h1 h2

private lemma open_prefix_p2_ge {n : ℕ} (w : W n) {t : ℕ}
    (ht1 : 2 * rVal w.1 ≤ t) (ht2 : t < prefLen w.1) (htn : t < 2 * n) :
    prefLen w.1 ≤ (p2 w (w.1 ⟨t, htn⟩)).1 := by
  by_contra hlt
  push Not at hlt
  let q := (p2 w (w.1 ⟨t, htn⟩)).1
  have hqn : q < 2 * n := (p2 w (w.1 ⟨t, htn⟩)).2
  have ht_lt_q : t < q := by
    have := p1_lt_p2 w (w.1 ⟨t, htn⟩)
    rw [open_prefix_p1 w ht1 ht2 htn] at this
    exact this
  have hq_p1 := open_prefix_p1 w (by omega) hlt hqn
  have hq_eq : (⟨q, hqn⟩ : Fin (2 * n)) = p2 w (w.1 ⟨t, htn⟩) := Fin.ext rfl
  rw [hq_eq, p2_mem] at hq_p1
  exact ne_of_lt (p1_lt_p2 w (w.1 ⟨t, htn⟩)) hq_p1

private lemma rVal_add_sVal_le {n : ℕ} (w : W n) : rVal w.1 + sVal w.1 ≤ n := by
  have hL := prefLen_le w.1
  have hsum := two_mul_rVal_add_sVal w.1
  let g : Fin (rVal w.1 + sVal w.1) → Fin n := fun i =>
    if hi : i.1 < rVal w.1 then
      w.1 ⟨2 * i.1, by omega⟩
    else
      w.1 ⟨rVal w.1 + i.1, by omega⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hp1_g : ∀ x : Fin (rVal w.1 + sVal w.1),
        (p1 w (g x)).1 = if x.1 < rVal w.1 then 2 * x.1 else rVal w.1 + x.1 := by
      intro x
      dsimp only [g]
      split_ifs with hx
      · have hpair := rVal_pair_p1_p2 w hx (by omega) (by omega)
        rw [hpair.1]
      · have hop := open_prefix_p1 w (t := rVal w.1 + x.1) (by omega) (by omega) (by omega)
        rw [hop]
    have h1 := congrArg (fun a => (p1 w a).1) hij
    rw [hp1_g i, hp1_g j] at h1
    ext
    split_ifs at h1 <;> omega
  have hcard := Fintype.card_le_of_injective g hginj
  simpa using hcard

-- ============================================================================
-- Part 3: Insertion/deletion bijection, Lemma 3.4, Lemma 3.5, Theorem 3.6
-- ============================================================================

private def insIdx {n : ℕ} (i j : ℕ) (p : Fin (2 * n)) : Fin (2 * (n + 1)) :=
  if p.1 < i then ⟨p.1, by omega⟩
  else if p.1 < j then ⟨p.1 + 1, by omega⟩
  else ⟨p.1 + 2, by omega⟩

private lemma insIdx_strictMono {n : ℕ} {i j : ℕ} (hij : i ≤ j) :
    StrictMono (insIdx (n := n) i j) := by
  intro p q hpq
  show (insIdx i j p).1 < (insIdx i j q).1
  unfold insIdx
  split_ifs <;> dsimp <;> omega

private lemma insIdx_ne_i {n : ℕ} {i j : ℕ} (p : Fin (2 * n)) : (insIdx i j p).1 ≠ i := by
  unfold insIdx; split_ifs <;> dsimp <;> omega

private lemma insIdx_ne_j1 {n : ℕ} {i j : ℕ} (hij : i ≤ j) (p : Fin (2 * n)) :
    (insIdx i j p).1 ≠ j + 1 := by
  unfold insIdx; split_ifs <;> dsimp <;> omega

private lemma insIdx_lt_i_iff {n : ℕ} {i j : ℕ} (p : Fin (2 * n)) :
    (insIdx i j p).1 < i ↔ p.1 < i := by
  unfold insIdx; split_ifs <;> dsimp <;> omega

private lemma i_lt_insIdx_iff {n : ℕ} {i j : ℕ} (p : Fin (2 * n)) :
    i < (insIdx i j p).1 ↔ i ≤ p.1 := by
  unfold insIdx; split_ifs <;> dsimp <;> omega

private lemma insIdx_lt_j1_iff {n : ℕ} {i j : ℕ} (hij : i ≤ j) (p : Fin (2 * n)) :
    (insIdx i j p).1 < j + 1 ↔ p.1 < j := by
  unfold insIdx; split_ifs <;> dsimp <;> omega

private lemma j1_lt_insIdx_iff {n : ℕ} {i j : ℕ} (hij : i ≤ j) (p : Fin (2 * n)) :
    j + 1 < (insIdx i j p).1 ↔ j ≤ p.1 := by
  unfold insIdx; split_ifs <;> dsimp <;> omega

private def insWord {n : ℕ} (w : Fin (2 * n) → Fin n) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 2 * n) :
    Fin (2 * (n + 1)) → Fin (n + 1) :=
  fun x =>
    if hx1 : x.1 < i then Fin.castSucc (w ⟨x.1, by omega⟩)
    else if hx2 : x.1 = i then Fin.last n
    else if hx3 : x.1 < j + 1 then Fin.castSucc (w ⟨x.1 - 1, by omega⟩)
    else if hx4 : x.1 = j + 1 then Fin.last n
    else Fin.castSucc (w ⟨x.1 - 2, by omega⟩)

private lemma insWord_insIdx {n : ℕ} (w : Fin (2 * n) → Fin n) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ 2 * n) (p : Fin (2 * n)) :
    insWord w i j hij hj (insIdx i j p) = Fin.castSucc (w p) := by
  unfold insWord insIdx
  by_cases h1 : p.1 < i
  · simp [h1]
  · by_cases h2 : p.1 < j
    · have ha : ¬ p.1 + 1 < i := by omega
      have hb : p.1 + 1 ≠ i := by omega
      have hc : p.1 + 1 < j + 1 := by omega
      simp [h1, h2, ha, hb, hc]
    · have ha : ¬ p.1 + 2 < i := by omega
      have hb : p.1 + 2 ≠ i := by omega
      have hc : ¬ p.1 + 2 < j + 1 := by omega
      have hd : p.1 + 2 ≠ j + 1 := by omega
      simp [h1, h2, ha, hb, hc, hd]

private lemma insWord_i {n : ℕ} (w : Fin (2 * n) → Fin n) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ 2 * n) :
    insWord w i j hij hj ⟨i, by omega⟩ = Fin.last n := by
  unfold insWord; simp

private lemma insWord_j1 {n : ℕ} (w : Fin (2 * n) → Fin n) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ 2 * n) :
    insWord w i j hij hj ⟨j + 1, by omega⟩ = Fin.last n := by
  unfold insWord
  have h1 : ¬ j + 1 < i := by omega
  have h2 : j + 1 ≠ i := by omega
  simp [h1, h2]

private lemma insWord_eq_last_iff {n : ℕ} (w : Fin (2 * n) → Fin n) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ 2 * n) (x : Fin (2 * (n + 1))) :
    insWord w i j hij hj x = Fin.last n ↔ x.1 = i ∨ x.1 = j + 1 := by
  unfold insWord
  split_ifs with h1 h2 h3 h4
  · simp [Fin.castSucc_ne_last]; omega
  · simp [h2]
  · simp [Fin.castSucc_ne_last]; omega
  · simp [h4]
  · simp [Fin.castSucc_ne_last]; omega

private lemma exists_insIdx_of_ne {n : ℕ} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * n)
    (x : Fin (2 * (n + 1))) (hxi : x.1 ≠ i) (hxj : x.1 ≠ j + 1) :
    ∃ p : Fin (2 * n), insIdx i j p = x := by
  by_cases h1 : x.1 < i
  · refine ⟨⟨x.1, by omega⟩, ?_⟩
    ext; unfold insIdx; simp [h1]
  · by_cases h2 : x.1 < j + 1
    · refine ⟨⟨x.1 - 1, by omega⟩, ?_⟩
      ext; unfold insIdx
      have ha : ¬ x.1 - 1 < i := by omega
      have hb : x.1 - 1 < j := by omega
      simp [ha, hb]; omega
    · refine ⟨⟨x.1 - 2, by omega⟩, ?_⟩
      ext; unfold insIdx
      have ha : ¬ x.1 - 2 < i := by omega
      have hb : ¬ x.1 - 2 < j := by omega
      simp [ha, hb]; omega

-- Deletion of the maximal label Fin.last n
private def delMax {n : ℕ} (w' : W (n + 1)) : Fin (2 * n) → Fin n :=
  let i := (p1 w' (Fin.last n)).1
  let j := (p2 w' (Fin.last n)).1 - 1
  fun p =>
    let x := insIdx i j p
    have hne : w'.1 x ≠ Fin.last n := by
      intro heq
      rcases eq_p1_or_p2 w' heq with h1 | h2
      · exact insIdx_ne_i p (congrArg Fin.val h1)
      · have hij : i ≤ j := by
          have hlt := p1_lt_p2 w' (Fin.last n)
          change i < (p2 w' (Fin.last n)).1 at hlt
          omega
        have hval : x.1 = j + 1 := by
          have hlt := p1_lt_p2 w' (Fin.last n)
          have := congrArg Fin.val h2
          dsimp only [j]
          omega
        exact insIdx_ne_j1 hij p hval
    ⟨(w'.1 x).1, lt_of_le_of_ne (Nat.lt_succ_iff.mp (w'.1 x).2) (fun h => hne (Fin.ext h))⟩

private lemma delMax_castSucc {n : ℕ} (w' : W (n + 1)) (p : Fin (2 * n)) :
    Fin.castSucc (delMax w' p) =
      w'.1 (insIdx (p1 w' (Fin.last n)).1 ((p2 w' (Fin.last n)).1 - 1) p) := by
  ext; rfl

private lemma delMax_isWord {n : ℕ} (w' : W (n + 1)) : isNonnesting123Word (delMax w') := by
  let i := (p1 w' (Fin.last n)).1
  let j := (p2 w' (Fin.last n)).1 - 1
  have hlt : i < (p2 w' (Fin.last n)).1 := p1_lt_p2 w' (Fin.last n)
  have hij : i ≤ j := by omega
  have hj : j ≤ 2 * n := by
    have := (p2 w' (Fin.last n)).2
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [Nat.card_eq_fintype_card]
    have hcard := w'.2.1 (Fin.castSucc a)
    rw [Nat.card_eq_fintype_card] at hcard
    trans Fintype.card {x : Fin (2 * (n + 1)) // w'.1 x = Fin.castSucc a}
    swap; · exact hcard
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨p, hp⟩ => ⟨insIdx i j p, by rw [← delMax_castSucc, hp]⟩
        invFun := fun ⟨x, hx⟩ =>
          have hxi : x.1 ≠ i := by
            intro h
            have hxeq : x = p1 w' (Fin.last n) := Fin.ext h
            rw [hxeq, p1_mem] at hx
            exact Fin.castSucc_ne_last a hx.symm
          have hxj : x.1 ≠ j + 1 := by
            intro h
            have hxeq : x = p2 w' (Fin.last n) := Fin.ext (by dsimp [j] at h; omega)
            rw [hxeq, p2_mem] at hx
            exact Fin.castSucc_ne_last a hx.symm
          let p := Classical.choose (exists_insIdx_of_ne hij hj x hxi hxj)
          have hp : insIdx i j p = x := Classical.choose_spec (exists_insIdx_of_ne hij hj x hxi hxj)
          ⟨p, Fin.castSucc_injective n (by rw [delMax_castSucc, hp, hx])⟩
        left_inv := fun ⟨p, _⟩ => by
          ext
          have := Classical.choose_spec (exists_insIdx_of_ne hij hj (insIdx i j p)
            (insIdx_ne_i p) (insIdx_ne_j1 hij p))
          exact congrArg Fin.val ((insIdx_strictMono hij).injective this)
        right_inv := fun ⟨x, hx⟩ => by
          ext
          have hxi : x.1 ≠ i := by
            intro h
            have hxeq : x = p1 w' (Fin.last n) := Fin.ext h
            rw [hxeq, p1_mem] at hx
            exact Fin.castSucc_ne_last a hx.symm
          have hxj : x.1 ≠ j + 1 := by
            intro h
            have hxeq : x = p2 w' (Fin.last n) := Fin.ext (by dsimp [j] at h; omega)
            rw [hxeq, p2_mem] at hx
            exact Fin.castSucc_ne_last a hx.symm
          exact congrArg Fin.val (Classical.choose_spec (exists_insIdx_of_ne hij hj x hxi hxj)) }
  · intro a b c d hab hbc hcd had hbc_eq
    have hsm := insIdx_strictMono (n := n) hij
    have h := w'.2.2.1 _ _ _ _ (hsm hab) (hsm hbc) (hsm hcd)
      (by rw [← delMax_castSucc, ← delMax_castSucc, had])
      (by rw [← delMax_castSucc, ← delMax_castSucc, hbc_eq])
    rw [← delMax_castSucc, ← delMax_castSucc] at h
    exact Fin.castSucc_injective n h
  · intro a b c hab hbc ⟨h1, h2⟩
    have hsm := insIdx_strictMono (n := n) hij
    apply w'.2.2.2 _ _ _ (hsm hab) (hsm hbc)
    rw [← delMax_castSucc, ← delMax_castSucc, ← delMax_castSucc]
    exact ⟨Fin.castSucc_lt_castSucc_iff.mpr h1, Fin.castSucc_lt_castSucc_iff.mpr h2⟩

private lemma insWord_delMax {n : ℕ} (w' : W (n + 1)) :
    let i := (p1 w' (Fin.last n)).1
    let j := (p2 w' (Fin.last n)).1 - 1
    have hlt : i < (p2 w' (Fin.last n)).1 := p1_lt_p2 w' (Fin.last n)
    have hij : i ≤ j := by omega
    have hj : j ≤ 2 * n := by have := (p2 w' (Fin.last n)).2; omega
    insWord (delMax w') i j hij hj = w'.1 := by
  intro i j hlt hij hj
  funext x
  by_cases hxi : x.1 = i
  · have hxeq : x = ⟨i, by omega⟩ := Fin.ext hxi
    rw [hxeq, insWord_i]
    have : (⟨i, by omega⟩ : Fin (2 * (n + 1))) = p1 w' (Fin.last n) := Fin.ext rfl
    rw [this, p1_mem]
  · by_cases hxj : x.1 = j + 1
    · have hxeq : x = ⟨j + 1, by omega⟩ := Fin.ext hxj
      rw [hxeq, insWord_j1]
      have : (⟨j + 1, by omega⟩ : Fin (2 * (n + 1))) = p2 w' (Fin.last n) := Fin.ext (by dsimp [j]; omega)
      rw [this, p2_mem]
    · rcases exists_insIdx_of_ne hij hj x hxi hxj with ⟨p, rfl⟩
      rw [insWord_insIdx, delMax_castSucc]

private lemma delMax_insWord {n : ℕ} (w : W n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * n)
    (hw' : isNonnesting123Word (insWord w.1 i j hij hj)) :
    let w' : W (n + 1) := ⟨insWord w.1 i j hij hj, hw'⟩
    (p1 w' (Fin.last n)).1 = i ∧ (p2 w' (Fin.last n)).1 = j + 1 ∧ delMax w' = w.1 := by
  intro w'
  have h12 := p1_eq_of_lt w'
    (show (⟨i, by omega⟩ : Fin (2 * (n + 1))) < ⟨j + 1, by omega⟩ by show i < j + 1; omega)
    (by dsimp only [w']; rw [insWord_i, insWord_j1])
  change p1 w' (insWord w.1 i j hij hj ⟨i, by omega⟩) = ⟨i, by omega⟩ ∧
    p2 w' (insWord w.1 i j hij hj ⟨i, by omega⟩) = ⟨j + 1, by omega⟩ at h12
  rw [insWord_i] at h12
  refine ⟨congrArg Fin.val h12.1, congrArg Fin.val h12.2, ?_⟩
  funext p
  apply Fin.castSucc_injective n
  rw [delMax_castSucc]
  have h1 : (p1 w' (Fin.last n)).1 = i := congrArg Fin.val h12.1
  have h2 : (p2 w' (Fin.last n)).1 - 1 = j := by
    have := congrArg Fin.val h12.2
    dsimp at this
    omega
  rw [h1, h2]
  exact insWord_insIdx w.1 hij hj p

-- Valid gap predicate (purely a function of r, s, i, j)
private def validPair (r s i j : ℕ) : Prop :=
  i ≤ j ∧ j ≤ 2 * r + s ∧
  (1 ≤ s → i ≤ 2 * r) ∧
  (∀ k < r, ¬ (i ≤ 2 * k ∧ 2 * k + 2 ≤ j)) ∧
  (∀ k < r, ¬ (i = 2 * k + 1 ∧ j = 2 * k + 1))

private instance (r s i j : ℕ) : Decidable (validPair r s i j) := by
  unfold validPair
  infer_instance

-- Lemma 3.4: insWord w i j is a valid nonnesting 123-avoiding word iff validPair (rVal w) (sVal w) i j
private lemma insWord_isWord_iff {n : ℕ} (w : W n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * n) :
    isNonnesting123Word (insWord w.1 i j hij hj) ↔ validPair (rVal w.1) (sVal w.1) i j := by
  have hL : 2 * rVal w.1 + sVal w.1 = prefLen w.1 := two_mul_rVal_add_sVal w.1
  -- First, doubled-word condition always holds for insWord
  have hdoubled : ∀ a : Fin (n + 1), Nat.card {x : Fin (2 * (n + 1)) // insWord w.1 i j hij hj x = a} = 2 := by
    intro a
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Fin.lastCases ?_ ?_ a
    · have hflt : Finset.univ.filter (fun x : Fin (2 * (n + 1)) => insWord w.1 i j hij hj x = Fin.last n) =
          {⟨i, by omega⟩, ⟨j + 1, by omega⟩} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, insWord_eq_last_iff]
        rw [Fin.ext_iff, Fin.ext_iff]
      rw [hflt, Finset.card_pair]
      intro h
      have := congrArg Fin.val h
      dsimp at this; omega
    · intro b
      have hcard := w.2.1 b
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
      symm
      trans (Finset.univ.filter (fun p : Fin (2 * n) => w.1 p = b)).card
      · exact hcard.symm
      refine Finset.card_bij (fun p _ => insIdx i j p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [insWord_insIdx, hp]
      · intro p1 _ p2 _ h
        exact (insIdx_strictMono hij).injective h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hne : insWord w.1 i j hij hj x ≠ Fin.last n := by
          rw [hx]; exact Fin.castSucc_ne_last b
        simp only [ne_eq, insWord_eq_last_iff] at hne
        push Not at hne
        rcases exists_insIdx_of_ne hij hj x hne.1 hne.2 with ⟨p, rfl⟩
        rw [insWord_insIdx] at hx
        exact ⟨p, by simp [Fin.castSucc_injective n hx], rfl⟩
  -- 123-avoiding iff j <= prefLen w.1
  have h123 : (∀ x y z : Fin (2 * (n + 1)), x < y → y < z →
      ¬ (insWord w.1 i j hij hj x < insWord w.1 i j hij hj y ∧
         insWord w.1 i j hij hj y < insWord w.1 i j hij hj z)) ↔ j ≤ prefLen w.1 := by
    constructor
    · intro havoid
      by_contra hgt
      push Not at hgt
      have hLlt : prefLen w.1 < 2 * n := by omega
      rcases prefLen_lt_ascent w.1 hLlt with ⟨hLpos, hasc⟩
      let p : Fin (2 * n) := ⟨prefLen w.1 - 1, by omega⟩
      let q : Fin (2 * n) := ⟨prefLen w.1, hLlt⟩
      have hpq : p < q := by show prefLen w.1 - 1 < prefLen w.1; omega
      have hx_lt_y : insIdx i j p < insIdx i j q := insIdx_strictMono hij hpq
      have hy_lt_z : insIdx i j q < ⟨j + 1, by omega⟩ :=
        (insIdx_lt_j1_iff hij q).mpr (by show prefLen w.1 < j; exact hgt)
      apply havoid (insIdx i j p) (insIdx i j q) ⟨j + 1, by omega⟩ hx_lt_y hy_lt_z
      rw [insWord_insIdx, insWord_insIdx, insWord_j1]
      exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hasc, Fin.castSucc_lt_last _⟩
    · intro hjL x y z hxy hyz ⟨h1, h2⟩
      have hxne : insWord w.1 i j hij hj x ≠ Fin.last n := by
        intro h; rw [h] at h1; exact not_lt_of_ge (Fin.le_last _) h1
      have hyne : insWord w.1 i j hij hj y ≠ Fin.last n := by
        intro h; rw [h] at h2; exact not_lt_of_ge (Fin.le_last _) h2
      simp only [ne_eq, insWord_eq_last_iff] at hxne hyne
      push Not at hxne hyne
      rcases exists_insIdx_of_ne hij hj x hxne.1 hxne.2 with ⟨p, rfl⟩
      rcases exists_insIdx_of_ne hij hj y hyne.1 hyne.2 with ⟨q, rfl⟩
      have hpq : p < q := (insIdx_strictMono hij).lt_iff_lt.mp hxy
      rw [insWord_insIdx, insWord_insIdx] at h1
      have hwpq : w.1 p < w.1 q := Fin.castSucc_lt_castSucc_iff.mp h1
      by_cases hzne : insWord w.1 i j hij hj z = Fin.last n
      · rw [insWord_eq_last_iff] at hzne
        have hzle : z.1 ≤ j + 1 := by rcases hzne with h | h <;> omega
        have hqlt : (insIdx i j q).1 < j + 1 := lt_of_lt_of_le hyz hzle
        have hqj : q.1 < j := (insIdx_lt_j1_iff hij q).mp hqlt
        have hdec := (prefLen_spec w.1).2 p q hpq (by omega)
        exact not_lt_of_ge hdec hwpq
      · rw [insWord_eq_last_iff] at hzne
        push Not at hzne
        rcases exists_insIdx_of_ne hij hj z hzne.1 hzne.2 with ⟨r, rfl⟩
        have hqr : q < r := (insIdx_strictMono hij).lt_iff_lt.mp hyz
        rw [insWord_insIdx, insWord_insIdx] at h2
        exact w.2.2.2 p q r hpq hqr ⟨hwpq, Fin.castSucc_lt_castSucc_iff.mp h2⟩
  constructor
  · intro ⟨_, hnn, hav⟩
    have hjL : j ≤ prefLen w.1 := h123.mp hav
    refine ⟨hij, by omega, ?_, ?_, ?_⟩
    · -- 1 <= s -> i <= 2*r
      intro hs
      by_contra hgt
      push Not at hgt
      have h2rn : 2 * rVal w.1 < 2 * n := by have := prefLen_le w.1; omega
      let a := w.1 ⟨2 * rVal w.1, h2rn⟩
      have hp1a : p1 w a = ⟨2 * rVal w.1, h2rn⟩ := open_prefix_p1 w le_rfl (by omega) h2rn
      have hp2a : prefLen w.1 ≤ (p2 w a).1 := open_prefix_p2_ge w le_rfl (by omega) h2rn
      have h1 : insIdx i j (p1 w a) < ⟨i, by omega⟩ :=
        (insIdx_lt_i_iff (p1 w a)).mpr (by rw [hp1a]; exact hgt)
      have h2 : (⟨i, by omega⟩ : Fin (2 * (n + 1))) < ⟨j + 1, by omega⟩ := by
        show i < j + 1; omega
      have h3 : ⟨j + 1, by omega⟩ < insIdx i j (p2 w a) :=
        (j1_lt_insIdx_iff hij (p2 w a)).mpr (by omega)
      have heq := hnn _ _ _ _ h1 h2 h3
        (by rw [insWord_insIdx, insWord_insIdx, p1_mem, p2_mem])
        (by rw [insWord_i, insWord_j1])
      rw [insWord_insIdx, insWord_i] at heq
      exact Fin.castSucc_ne_last _ heq
    · -- No completed arc contained in new arc
      intro k hk ⟨hi2k, hj2k⟩
      have hLn := prefLen_le w.1
      have hk1 : 2 * k < 2 * n := by omega
      have hk2 : 2 * k + 1 < 2 * n := by omega
      have hpair := rVal_pair_p1_p2 w hk hk1 hk2
      have h1 : ⟨i, by omega⟩ < insIdx i j ⟨2 * k, hk1⟩ :=
        (i_lt_insIdx_iff ⟨2 * k, hk1⟩).mpr hi2k
      have h2 : insIdx i j ⟨2 * k, hk1⟩ < insIdx i j ⟨2 * k + 1, hk2⟩ :=
        insIdx_strictMono hij (by show 2 * k < 2 * k + 1; omega)
      have h3 : insIdx i j ⟨2 * k + 1, hk2⟩ < ⟨j + 1, by omega⟩ :=
        (insIdx_lt_j1_iff hij ⟨2 * k + 1, hk2⟩).mpr (by show 2 * k + 1 < j; omega)
      have heq := hnn _ _ _ _ h1 h2 h3
        (by rw [insWord_i, insWord_j1])
        (by rw [insWord_insIdx, insWord_insIdx, (rVal_spec w.1).2 k hk hk1 hk2])
      rw [insWord_i, insWord_insIdx] at heq
      exact Fin.castSucc_ne_last _ heq.symm
    · -- New arc not contained in completed arc
      intro k hk ⟨hi2k, hj2k⟩
      have hLn := prefLen_le w.1
      have hk1 : 2 * k < 2 * n := by omega
      have hk2 : 2 * k + 1 < 2 * n := by omega
      have h1 : insIdx i j ⟨2 * k, hk1⟩ < ⟨i, by omega⟩ :=
        (insIdx_lt_i_iff ⟨2 * k, hk1⟩).mpr (by show 2 * k < i; omega)
      have h2 : (⟨i, by omega⟩ : Fin (2 * (n + 1))) < ⟨j + 1, by omega⟩ := by
        show i < j + 1; omega
      have h3 : ⟨j + 1, by omega⟩ < insIdx i j ⟨2 * k + 1, hk2⟩ :=
        (j1_lt_insIdx_iff hij ⟨2 * k + 1, hk2⟩).mpr (by show j ≤ 2 * k + 1; omega)
      have heq := hnn _ _ _ _ h1 h2 h3
        (by rw [insWord_insIdx, insWord_insIdx, (rVal_spec w.1).2 k hk hk1 hk2])
        (by rw [insWord_i, insWord_j1])
      rw [insWord_insIdx, insWord_i] at heq
      exact Fin.castSucc_ne_last _ heq
  · intro ⟨_, hj2rs, hcond2, hcond3, hcond4⟩
    have hjL : j ≤ prefLen w.1 := by omega
    refine ⟨hdoubled, ?_, h123.mpr hjL⟩
    intro x y z u hxy hyz hzu hxu hyz_eq
    by_cases hxlast : insWord w.1 i j hij hj x = Fin.last n
    · -- x and u are Fin.last n, so x = i and u = j + 1
      have hulast : insWord w.1 i j hij hj u = Fin.last n := hxu.symm.trans hxlast
      rw [insWord_eq_last_iff] at hxlast hulast
      have hxi : x.1 = i := by
        rcases hxlast with h | h
        · exact h
        · rcases hulast with hu | hu
          · exfalso; have : x.1 < u.1 := lt_trans (lt_trans hxy hyz) hzu; omega
          · exfalso; have : x.1 < u.1 := lt_trans (lt_trans hxy hyz) hzu; omega
      have huj : u.1 = j + 1 := by
        rcases hulast with hu | hu
        · exfalso; have : x.1 < u.1 := lt_trans (lt_trans hxy hyz) hzu; omega
        · exact hu
      by_cases hylast : insWord w.1 i j hij hj y = Fin.last n
      · rw [hylast]
        exact (insWord_eq_last_iff w.1 hij hj x).mpr (Or.inl hxi)
      · have hzlast : insWord w.1 i j hij hj z ≠ Fin.last n := fun h => hylast (hyz_eq.trans h)
        simp only [ne_eq, insWord_eq_last_iff] at hylast hzlast
        push Not at hylast hzlast
        rcases exists_insIdx_of_ne hij hj y hylast.1 hylast.2 with ⟨p, rfl⟩
        rcases exists_insIdx_of_ne hij hj z hzlast.1 hzlast.2 with ⟨q, rfl⟩
        rw [insWord_insIdx, insWord_insIdx] at hyz_eq
        have hwpq : w.1 p = w.1 q := Fin.castSucc_injective n hyz_eq
        have hpq : p < q := (insIdx_strictMono hij).lt_iff_lt.mp hyz
        have h12 := p1_eq_of_lt w hpq hwpq
        have hip : i ≤ p.1 := (i_lt_insIdx_iff p).mp (hxi ▸ (show x.1 < (insIdx i j p).1 from hxy))
        have hqj : q.1 < j := (insIdx_lt_j1_iff hij q).mp (huj ▸ hzu)
        -- p < q < j <= L, so p cannot be in [2*r, L) (else p2 >= L >= j > q)
        by_cases hp2r : p.1 < 2 * rVal w.1
        · let k := p.1 / 2
          have hk : k < rVal w.1 := by omega
          have hLn := prefLen_le w.1
          have hk1 : 2 * k < 2 * n := by omega
          have hk2 : 2 * k + 1 < 2 * n := by omega
          have hpair := rVal_pair_p1_p2 w hk hk1 hk2
          have hp_even : p.1 = 2 * k := by
            have hcases : p.1 = 2 * k ∨ p.1 = 2 * k + 1 := by omega
            rcases hcases with he | ho
            · exact he
            · exfalso
              have hpeq : p = ⟨2 * k + 1, hk2⟩ := Fin.ext ho
              have hwa : w.1 p = w.1 ⟨2 * k, hk1⟩ := by
                rw [hpeq, ← (rVal_spec w.1).2 k hk hk1 hk2]
              have := h12.1
              rw [hwa, hpair.1] at this
              have := congrArg Fin.val this
              dsimp at this; omega
          have hq_odd : q.1 = 2 * k + 1 := by
            have hpeq : p = ⟨2 * k, hk1⟩ := Fin.ext hp_even
            have := h12.2
            rw [hpeq, hpair.2] at this
            exact (congrArg Fin.val this).symm
          exact absurd ⟨by omega, by omega⟩ (hcond3 k hk)
        · -- p.1 >= 2 * rVal w.1 and p.1 < L: open arc has p2 >= L
          exfalso
          have hge := open_prefix_p2_ge w (t := p.1) (by omega) (by omega) p.2
          have hpeq : (⟨p.1, p.2⟩ : Fin (2 * n)) = p := Fin.ext rfl
          rw [hpeq, h12.2] at hge
          omega
    · by_cases hylast : insWord w.1 i j hij hj y = Fin.last n
      · -- y and z are Fin.last n, so y = i and z = j + 1; x and u are old
        have hzlast : insWord w.1 i j hij hj z = Fin.last n := hyz_eq.symm.trans hylast
        have hulast : insWord w.1 i j hij hj u ≠ Fin.last n := fun h => hxlast (hxu.trans h)
        simp only [ne_eq, insWord_eq_last_iff] at hxlast hulast hylast hzlast
        push Not at hxlast hulast
        have hyi : y.1 = i := by
          rcases hylast with h | h
          · exact h
          · rcases hzlast with hz | hz
            · exfalso; have : y.1 < z.1 := hyz; omega
            · exfalso; have : y.1 < z.1 := hyz; omega
        have hzj : z.1 = j + 1 := by
          rcases hzlast with hz | hz
          · exfalso; have : y.1 < z.1 := hyz; omega
          · exact hz
        rcases exists_insIdx_of_ne hij hj x hxlast.1 hxlast.2 with ⟨p, rfl⟩
        rcases exists_insIdx_of_ne hij hj u hulast.1 hulast.2 with ⟨q, rfl⟩
        rw [insWord_insIdx, insWord_insIdx] at hxu
        have hwpq : w.1 p = w.1 q := Fin.castSucc_injective n hxu
        have hpq : p < q := (insIdx_strictMono hij).lt_iff_lt.mp (lt_trans (lt_trans hxy hyz) hzu)
        have h12 := p1_eq_of_lt w hpq hwpq
        have hpi : p.1 < i := (insIdx_lt_i_iff p).mp (hyi ▸ (show (insIdx i j p).1 < y.1 from hxy))
        have hjq : j ≤ q.1 := (j1_lt_insIdx_iff hij q).mp (hzj ▸ hzu)
        -- p.1 < i <= j <= L
        by_cases hp2r : p.1 < 2 * rVal w.1
        · let k := p.1 / 2
          have hk : k < rVal w.1 := by omega
          have hLn := prefLen_le w.1
          have hk1 : 2 * k < 2 * n := by omega
          have hk2 : 2 * k + 1 < 2 * n := by omega
          have hpair := rVal_pair_p1_p2 w hk hk1 hk2
          have hp_even : p.1 = 2 * k := by
            have hcases : p.1 = 2 * k ∨ p.1 = 2 * k + 1 := by omega
            rcases hcases with he | ho
            · exact he
            · exfalso
              have hpeq : p = ⟨2 * k + 1, hk2⟩ := Fin.ext ho
              have hwa : w.1 p = w.1 ⟨2 * k, hk1⟩ := by
                rw [hpeq, ← (rVal_spec w.1).2 k hk hk1 hk2]
              have := h12.1
              rw [hwa, hpair.1] at this
              have := congrArg Fin.val this
              dsimp at this; omega
          have hq_odd : q.1 = 2 * k + 1 := by
            have hpeq : p = ⟨2 * k, hk1⟩ := Fin.ext hp_even
            have := h12.2
            rw [hpeq, hpair.2] at this
            exact (congrArg Fin.val this).symm
          exact absurd ⟨by omega, by omega⟩ (hcond4 k hk)
        · -- p.1 >= 2 * rVal w.1 and p.1 < i <= L, so s >= 1 and i > 2*r!
          exfalso
          have hs1 : 1 ≤ sVal w.1 := by omega
          have hi2r := hcond2 hs1
          omega
      · -- All four are old positions!
        have hulast : insWord w.1 i j hij hj u ≠ Fin.last n := fun h => hxlast (hxu.trans h)
        have hzlast : insWord w.1 i j hij hj z ≠ Fin.last n := fun h => hylast (hyz_eq.trans h)
        simp only [ne_eq, insWord_eq_last_iff] at hxlast hylast hzlast hulast
        push Not at hxlast hylast hzlast hulast
        rcases exists_insIdx_of_ne hij hj x hxlast.1 hxlast.2 with ⟨a, rfl⟩
        rcases exists_insIdx_of_ne hij hj y hylast.1 hylast.2 with ⟨b, rfl⟩
        rcases exists_insIdx_of_ne hij hj z hzlast.1 hzlast.2 with ⟨c, rfl⟩
        rcases exists_insIdx_of_ne hij hj u hulast.1 hulast.2 with ⟨d, rfl⟩
        rw [insWord_insIdx, insWord_insIdx] at hxu hyz_eq ⊢
        have hsm := insIdx_strictMono (n := n) hij
        have heq := w.2.2.1 a b c d (hsm.lt_iff_lt.mp hxy) (hsm.lt_iff_lt.mp hyz)
          (hsm.lt_iff_lt.mp hzu) (Fin.castSucc_injective n hxu) (Fin.castSucc_injective n hyz_eq)
        rw [heq]

-- Lemma 3.5: Child label
private def childLabel (r s i j : ℕ) : ℕ × ℕ :=
  if i = 0 then
    if j = 0 then (r + 1, s) else (0, j + 1)
  else
    (i / 2, i % 2)

private lemma insWord_label {n : ℕ} (w : W n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * n)
    (hv : validPair (rVal w.1) (sVal w.1) i j) :
    let w' := insWord w.1 i j hij hj
    (rVal w', sVal w') = childLabel (rVal w.1) (sVal w.1) i j := by
  intro w'
  have hL : 2 * rVal w.1 + sVal w.1 = prefLen w.1 := two_mul_rVal_add_sVal w.1
  rcases hv with ⟨_, hj2rs, hcond2, hcond3, _⟩
  have hjL : j ≤ prefLen w.1 := by omega
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0
      -- Case i = 0, j = 0: w' = max, max, w_0, w_1, ...
      have hw'_ge2 : ∀ (t : ℕ) (ht : t + 2 < 2 * (n + 1)),
          w' ⟨t + 2, ht⟩ = Fin.castSucc (w.1 ⟨t, by omega⟩) := by
        intro t ht
        have : (⟨t + 2, ht⟩ : Fin (2 * (n + 1))) = insIdx 0 0 ⟨t, by omega⟩ := by
          ext; unfold insIdx; simp
        rw [this]; exact insWord_insIdx w.1 hij hj _
      have hpref : prefLen w' = prefLen w.1 + 2 := by
        apply eq_prefLen_of
        · refine ⟨by have := prefLen_le w.1; omega, fun a b hab hb => ?_⟩
          by_cases ha2 : a.1 < 2
          · have hwa : w' a = Fin.last n := by
              have : a.1 = 0 ∨ a.1 = 1 := by omega
              exact (insWord_eq_last_iff w.1 hij hj a).mpr this
            rw [hwa]; exact Fin.le_last _
          · have ha' : a.1 - 2 + 2 = a.1 := by omega
            have hb' : b.1 - 2 + 2 = b.1 := by omega
            have haeq : a = ⟨a.1 - 2 + 2, by omega⟩ := Fin.ext ha'.symm
            have hbeq : b = ⟨b.1 - 2 + 2, by omega⟩ := Fin.ext hb'.symm
            rw [haeq, hbeq, hw'_ge2, hw'_ge2]
            exact Fin.castSucc_le_castSucc_iff.mpr
              ((prefLen_spec w.1).2 ⟨a.1 - 2, by omega⟩ ⟨b.1 - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega))
        · by_cases hfull : prefLen w.1 = 2 * n
          · left; omega
          · right
            have hlt : prefLen w.1 < 2 * n := by have := prefLen_le w.1; omega
            rcases prefLen_lt_ascent w.1 hlt with ⟨hpos, hasc⟩
            refine ⟨by omega, by omega, by omega, ?_⟩
            have h1 : (⟨prefLen w.1 + 2 - 1, by omega⟩ : Fin (2 * (n + 1))) =
                ⟨(prefLen w.1 - 1) + 2, by omega⟩ := by ext; dsimp; omega
            rw [h1, hw'_ge2, hw'_ge2]
            exact Fin.castSucc_lt_castSucc_iff.mpr hasc
      have hr : rVal w' = rVal w.1 + 1 := by
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          have h2r_le : 2 * (rVal w.1 + 2) ≤ prefLen w' := by
            have := (rVal_spec w').1; omega
          have h2r1_lt : 2 * rVal w.1 + 1 < prefLen w.1 := by omega
          have hLn := prefLen_le w.1
          have heq := (rVal_spec w').2 (rVal w.1 + 1) hgt (by omega) (by omega)
          have h1 : (⟨2 * (rVal w.1 + 1), by omega⟩ : Fin (2 * (n + 1))) =
              ⟨2 * rVal w.1 + 2, by omega⟩ := by ext; dsimp; omega
          have h2 : (⟨2 * (rVal w.1 + 1) + 1, by omega⟩ : Fin (2 * (n + 1))) =
              ⟨(2 * rVal w.1 + 1) + 2, by omega⟩ := by ext; dsimp; omega
          rw [h1, h2, hw'_ge2, hw'_ge2] at heq
          exact rVal_maximal w.1 h2r1_lt (by omega) (by omega) (Fin.castSucc_injective n heq)
        · apply le_rVal
          refine ⟨by omega, fun k hk h1 h2 => ?_⟩
          cases k with
          | zero =>
            have ha : w' ⟨0, h1⟩ = Fin.last n := insWord_i w.1 hij hj
            have hb : w' ⟨1, h2⟩ = Fin.last n := insWord_j1 w.1 hij hj
            rw [ha, hb]
          | succ k' =>
            have h1' : (⟨2 * (k' + 1), h1⟩ : Fin (2 * (n + 1))) = ⟨2 * k' + 2, h1⟩ := by
              ext; dsimp; omega
            have h2' : (⟨2 * (k' + 1) + 1, h2⟩ : Fin (2 * (n + 1))) = ⟨(2 * k' + 1) + 2, h2⟩ := by
              ext; dsimp; omega
            rw [h1', h2', hw'_ge2, hw'_ge2]
            exact congrArg Fin.castSucc ((rVal_spec w.1).2 k' (by omega) (by omega) (by omega))
      have hs : sVal w' = sVal w.1 := by unfold sVal; omega
      simp [childLabel, hr, hs]
    · -- Case i = 0, j >= 1: w' 0 = max, w' 1..j = w 0..j-1, w' (j+1) = max
      have hw'_mid : ∀ (t : ℕ) (ht : t < j),
          w' ⟨t + 1, by omega⟩ = Fin.castSucc (w.1 ⟨t, by omega⟩) := by
        intro t ht
        have : (⟨t + 1, by omega⟩ : Fin (2 * (n + 1))) = insIdx 0 j ⟨t, by omega⟩ := by
          ext; unfold insIdx; simp [ht]
        rw [this]; exact insWord_insIdx w.1 hij hj _
      have hpref : prefLen w' = j + 1 := by
        apply eq_prefLen_of
        · refine ⟨by omega, fun a b hab hb => ?_⟩
          by_cases ha0 : a.1 = 0
          · have hwa : w' a = Fin.last n :=
              (insWord_eq_last_iff w.1 hij hj a).mpr (Or.inl ha0)
            rw [hwa]; exact Fin.le_last _
          · have haeq : a = ⟨(a.1 - 1) + 1, by omega⟩ := by ext; dsimp; omega
            have hbeq : b = ⟨(b.1 - 1) + 1, by omega⟩ := by ext; dsimp; omega
            rw [haeq, hbeq, hw'_mid (a.1 - 1) (by omega), hw'_mid (b.1 - 1) (by omega)]
            exact Fin.castSucc_le_castSucc_iff.mpr
              ((prefLen_spec w.1).2 ⟨a.1 - 1, by omega⟩ ⟨b.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
        · right
          refine ⟨by omega, by omega, by omega, ?_⟩
          have h1 : (⟨j + 1 - 1, by omega⟩ : Fin (2 * (n + 1))) = ⟨(j - 1) + 1, by omega⟩ := by
            ext; dsimp; omega
          rw [h1, hw'_mid (j - 1) (by omega)]
          dsimp only [w']; rw [insWord_j1]
          exact Fin.castSucc_lt_last _
      have hr : rVal w' = 0 := by
        by_contra hne
        have hpos : 0 < rVal w' := Nat.pos_of_ne_zero hne
        have heq := (rVal_spec w').2 0 hpos (by omega) (by omega)
        have ha : w' ⟨0, by omega⟩ = Fin.last n := insWord_i w.1 hij hj
        have hb : w' ⟨1, by omega⟩ = Fin.castSucc (w.1 ⟨0, by omega⟩) := hw'_mid 0 (by omega)
        rw [ha, hb] at heq
        exact Fin.castSucc_ne_last _ heq.symm
      have hs : sVal w' = j + 1 := by unfold sVal; omega
      simp [childLabel, hj0, hr, hs]
  · -- Case i >= 1: w' 0..i-1 = w 0..i-1, w' i = max
    have hi2r : i ≤ 2 * rVal w.1 := by
      by_cases hs : 1 ≤ sVal w.1
      · exact hcond2 hs
      · omega
    have hw'_lt : ∀ (t : ℕ) (ht : t < i),
        w' ⟨t, by omega⟩ = Fin.castSucc (w.1 ⟨t, by omega⟩) := by
      intro t ht
      have : (⟨t, by omega⟩ : Fin (2 * (n + 1))) = insIdx i j ⟨t, by omega⟩ := by
        ext; unfold insIdx; simp [ht]
      rw [this]; exact insWord_insIdx w.1 hij hj _
    have hpref : prefLen w' = i := by
      apply eq_prefLen_of
      · refine ⟨by omega, fun a b hab hb => ?_⟩
        rw [show a = ⟨a.1, a.2⟩ from rfl, show b = ⟨b.1, b.2⟩ from rfl,
          hw'_lt a.1 (by omega), hw'_lt b.1 hb]
        exact Fin.castSucc_le_castSucc_iff.mpr
          ((prefLen_spec w.1).2 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab (by dsimp; omega))
      · right
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [hw'_lt (i - 1) (by omega)]
        dsimp only [w']; rw [insWord_i]
        exact Fin.castSucc_lt_last _
    have hr : rVal w' = i / 2 := by
      apply le_antisymm
      · have := (rVal_spec w').1; omega
      · apply le_rVal
        refine ⟨by omega, fun k hk h1 h2 => ?_⟩
        rw [hw'_lt (2 * k) (by omega), hw'_lt (2 * k + 1) (by omega)]
        exact congrArg Fin.castSucc ((rVal_spec w.1).2 k (by omega) (by omega) (by omega))
    have hs : sVal w' = i % 2 := by unfold sVal; omega
    simp [childLabel, hi0, hr, hs]

-- Theorem 3.6 arithmetic core: counting valid (i, j) pairs by childLabel
private lemma card_validPair_eq_transMult (r s r' s' : ℕ) :
    (((Finset.range (2 * r + s + 1)) ×ˢ (Finset.range (2 * r + s + 1))).filter
      (fun ij => validPair r s ij.1 ij.2 ∧ childLabel r s ij.1 ij.2 = (r', s'))).card =
    transMult r s r' s' := by
  -- Express as sum over i in range (2*r + s + 1) of card of valid j's
  have hsum :
      (((Finset.range (2 * r + s + 1)) ×ˢ (Finset.range (2 * r + s + 1))).filter
        (fun ij => validPair r s ij.1 ij.2 ∧ childLabel r s ij.1 ij.2 = (r', s'))).card =
      ∑ i ∈ Finset.range (2 * r + s + 1),
        ((Finset.range (2 * r + s + 1)).filter
          (fun j => validPair r s i j ∧ childLabel r s i j = (r', s'))).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hsum]
  by_cases hr0 : r = 0
  · subst hr0
    by_cases hs0 : s = 0
    · subst hs0
      by_cases h : r' = 1 ∧ s' = 0
      · rcases h with ⟨rfl, rfl⟩
        simp [transMult, validPair, childLabel, Finset.filter_eq_self.mpr]
      · simp [transMult, validPair, childLabel, h]; omega
    · -- r = 0, s >= 1: only i = 0 contributes
      have honly0 :
          ∑ i ∈ Finset.range (2 * 0 + s + 1),
              ((Finset.range (2 * 0 + s + 1)).filter
                (fun j => validPair 0 s i j ∧ childLabel 0 s i j = (r', s'))).card =
            ((Finset.range (s + 1)).filter
              (fun j => childLabel 0 s 0 j = (r', s'))).card := by
        rw [Finset.sum_eq_single 0]
        · simp only [mul_zero, zero_add]
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_range, validPair, Nat.zero_le, true_and]
          constructor
          · intro ⟨hj, _, hc⟩; exact ⟨hj, hc⟩
          · intro ⟨hj, hc⟩; exact ⟨hj, ⟨by omega, fun _ => trivial, fun _ h => by omega, fun _ h => by omega⟩, hc⟩
        · intro i _ hi
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ ⟨hv, _⟩
          have := hv.2.2.1 (by omega)
          omega
        · intro h; simp at h
      rw [honly0]
      -- Split j = 0 vs 1 <= j <= s
      have hsplit : Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.filter_insert]
      have h0not : (0 : ℕ) ∉ (Finset.Icc 1 s).filter (fun j => childLabel 0 s 0 j = (r', s')) := by
        simp
      have htail :
          ((Finset.Icc 1 s).filter (fun j => childLabel 0 s 0 j = (r', s'))).card =
            if r' = 0 ∧ 2 ≤ s' ∧ s' ≤ s + 1 then 1 else 0 := by
        split_ifs with h
        · have hflt : (Finset.Icc 1 s).filter (fun j => childLabel 0 s 0 j = (r', s')) = {s' - 1} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, childLabel,
              ↓reduceIte]
            constructor
            · intro ⟨hj, hc⟩
              have hj0 : j ≠ 0 := by omega
              simp only [hj0, ↓reduceIte, Prod.mk.injEq] at hc
              omega
            · intro hj; subst hj
              have hne : s' - 1 ≠ 0 := by omega
              refine ⟨by omega, ?_⟩
              simp [hne, h.1]; omega
          rw [hflt, Finset.card_singleton]
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj hc
          simp only [Finset.mem_Icc] at hj
          have hj0 : j ≠ 0 := by omega
          simp only [childLabel, ↓reduceIte, hj0, Prod.mk.injEq] at hc
          exact h ⟨hc.1.symm, by omega, by omega⟩
      unfold transMult
      simp only [↓reduceIte, hs0]
      by_cases h0 : childLabel 0 s 0 0 = (r', s')
      · simp only [h0, ↓reduceIte]
        rw [Finset.card_insert_of_notMem h0not, htail]
        simp only [childLabel, ↓reduceIte, Prod.mk.injEq] at h0
        have h1 : r' = 1 ∧ s' = s := ⟨h0.1.symm, h0.2.symm⟩
        have h2 : ¬ (r' = 0 ∧ 2 ≤ s' ∧ s' ≤ s + 1) := by omega
        simp [h1, h2]
      · simp only [h0, ↓reduceIte]
        rw [htail]
        simp only [childLabel, ↓reduceIte, Prod.mk.injEq] at h0
        have h1 : ¬ (r' = 1 ∧ s' = s) := fun ⟨a, b⟩ => h0 ⟨a.symm, b.symm⟩
        simp [h1]
  · -- r >= 1: only i in 0 .. 2*r can be valid
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have htrunc :
        ∑ i ∈ Finset.range (2 * r + s + 1),
            ((Finset.range (2 * r + s + 1)).filter
              (fun j => validPair r s i j ∧ childLabel r s i j = (r', s'))).card =
          ∑ i ∈ Finset.range (2 * r + 1),
            ((Finset.range (2 * r + s + 1)).filter
              (fun j => validPair r s i j ∧ childLabel r s i j = (r', s'))).card := by
      refine (Finset.sum_subset (Finset.range_mono (show 2 * r + 1 ≤ 2 * r + s + 1 by omega)) ?_).symm
      intro i hi hni
      simp only [Finset.mem_range] at hi hni
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ ⟨hv, _⟩
      by_cases hs : 1 ≤ s
      · have := hv.2.2.1 hs; omega
      · have := hv.1; have := hv.2.1; omega
    rw [htrunc]
    -- Compute the inner card for each i <= 2*r
    have hinner : ∀ i ∈ Finset.range (2 * r + 1),
        ((Finset.range (2 * r + s + 1)).filter
          (fun j => validPair r s i j ∧ childLabel r s i j = (r', s'))).card =
        if i = 0 then
          (if r' = r + 1 ∧ s' = s then 1 else 0) + (if r' = 0 ∧ s' = 2 then 1 else 0)
        else if i = 2 * r then
          if r' = r ∧ s' = 0 then s + 1 else 0
        else if i = 2 * r - 1 then
          if r' + 1 = r ∧ s' = 1 then s + 1 else 0
        else
          if r' = i / 2 ∧ s' = i % 2 then 2 else 0 := by
      intro i hi
      simp only [Finset.mem_range] at hi
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte]
        have hflt : (Finset.range (2 * r + s + 1)).filter
            (fun j => validPair r s 0 j ∧ childLabel r s 0 j = (r', s')) =
            ({0, 1} : Finset ℕ).filter (fun j => childLabel r s 0 j = (r', s')) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro ⟨_, hv, hc⟩
            have hj2 : ¬ 2 ≤ j := fun h => hv.2.2.2.1 0 hr1 ⟨le_rfl, by omega⟩
            exact ⟨by omega, hc⟩
          · intro ⟨hj01, hc⟩
            refine ⟨by omega, ⟨Nat.zero_le _, by omega, fun _ => Nat.zero_le _, ?_, ?_⟩, hc⟩
            · intro k _ ⟨_, h2⟩; omega
            · intro k _ ⟨h1, _⟩; omega
        rw [hflt]
        have h01 : ({0, 1} : Finset ℕ).filter (fun j => childLabel r s 0 j = (r', s')) =
            (if r' = r + 1 ∧ s' = s then {0} else ∅) ∪ (if r' = 0 ∧ s' = 2 then {1} else ∅) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
          rcases eq_or_ne j 0 with rfl | hj0
          · simp only [childLabel, ↓reduceIte, Prod.mk.injEq, true_or, true_and]
            split_ifs <;> simp_all [eq_comm]
          · rcases eq_or_ne j 1 with rfl | hj1
            · simp only [childLabel, ↓reduceIte, one_ne_zero, Prod.mk.injEq, or_true, true_and]
              split_ifs <;> simp_all [eq_comm]
            · simp [hj0, hj1]
              split_ifs <;> simp [hj0, hj1]
        rw [h01, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          split_ifs at hx1 hx2 <;> simp_all
      · by_cases hi2r : i = 2 * r
        · subst hi2r
          simp only [hi0, ↓reduceIte]
          have hcl : childLabel r s (2 * r) = fun _ => (r, 0) := by
            funext j; simp [childLabel, hi0]
          have hflt : (Finset.range (2 * r + s + 1)).filter
              (fun j => validPair r s (2 * r) j ∧ childLabel r s (2 * r) j = (r', s')) =
              if r' = r ∧ s' = 0 then Finset.Icc (2 * r) (2 * r + s) else ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, hcl, Prod.mk.injEq]
            split_ifs with h
            · simp only [Finset.mem_Icc]
              constructor
              · intro ⟨_, hv, _⟩; exact ⟨hv.1, hv.2.1⟩
              · intro ⟨h1, h2⟩
                refine ⟨by omega, ⟨h1, h2, fun _ => le_rfl, ?_, ?_⟩, h.1.symm, h.2.symm⟩
                · intro k hk ⟨h', _⟩; omega
                · intro k hk ⟨h', _⟩; omega
            · simp only [Finset.notMem_empty, iff_false]
              intro ⟨_, _, h1, h2⟩; exact h ⟨h1.symm, h2.symm⟩
          rw [hflt]
          split_ifs
          · rw [Nat.card_Icc]; omega
          · simp
        · by_cases hi2r1 : i = 2 * r - 1
          · subst hi2r1
            simp only [hi0, hi2r, ↓reduceIte]
            have hdiv : (2 * r - 1) / 2 = r - 1 := by omega
            have hmod : (2 * r - 1) % 2 = 1 := by omega
            have hcl : ∀ j, childLabel r s (2 * r - 1) j = (r - 1, 1) := by
              intro j; simp [childLabel, hi0, hdiv, hmod]
            have hflt : (Finset.range (2 * r + s + 1)).filter
                (fun j => validPair r s (2 * r - 1) j ∧ childLabel r s (2 * r - 1) j = (r', s')) =
                if r' + 1 = r ∧ s' = 1 then Finset.Icc (2 * r) (2 * r + s) else ∅ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_range, hcl, Prod.mk.injEq]
              split_ifs with h
              · simp only [Finset.mem_Icc]
                constructor
                · intro ⟨_, hv, _⟩
                  have hne : j ≠ 2 * r - 1 := fun heq =>
                    hv.2.2.2.2 (r - 1) (by omega) ⟨by omega, by omega⟩
                  exact ⟨by have := hv.1; omega, hv.2.1⟩
                · intro ⟨h1, h2⟩
                  refine ⟨by omega, ⟨by omega, h2, fun _ => by omega, ?_, ?_⟩, by omega, h.2.symm⟩
                  · intro k hk ⟨h', _⟩; omega
                  · intro k hk ⟨_, h'⟩; omega
              · simp only [Finset.notMem_empty, iff_false]
                intro ⟨_, _, h1, h2⟩; exact h ⟨by omega, h2.symm⟩
            rw [hflt]
            split_ifs
            · rw [Nat.card_Icc]; omega
            · simp
          · -- Interior i: 1 <= i <= 2*r - 2
            simp only [hi0, hi2r, hi2r1, ↓reduceIte]
            have hcl : ∀ j, childLabel r s i j = (i / 2, i % 2) := by
              intro j; simp [childLabel, hi0]
            let a := if i % 2 = 0 then i else i + 1
            have ha_le : a + 1 ≤ 2 * r := by
              dsimp only [a]; split_ifs <;> omega
            have hflt : (Finset.range (2 * r + s + 1)).filter
                (fun j => validPair r s i j ∧ childLabel r s i j = (r', s')) =
                if r' = i / 2 ∧ s' = i % 2 then {a, a + 1} else ∅ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_range, hcl, Prod.mk.injEq]
              split_ifs with h
              · simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro ⟨_, hv, _⟩
                  by_cases hev : i % 2 = 0
                  · have hlt : j < i + 2 := by
                      by_contra hge; push Not at hge
                      exact hv.2.2.2.1 (i / 2) (by omega) ⟨by omega, by omega⟩
                    have : a = i := by simp [a, hev]
                    have := hv.1
                    omega
                  · have hne : j ≠ i := fun heq =>
                      hv.2.2.2.2 (i / 2) (by omega) ⟨by omega, by omega⟩
                    have hlt : j < i + 3 := by
                      by_contra hge; push Not at hge
                      exact hv.2.2.2.1 (i / 2 + 1) (by omega) ⟨by omega, by omega⟩
                    have : a = i + 1 := by simp [a, hev]
                    have := hv.1
                    omega
                · intro hj_eq
                  have hj_bounds : (i % 2 = 0 → j = i ∨ j = i + 1) ∧ (i % 2 ≠ 0 → j = i + 1 ∨ j = i + 2) := by
                    dsimp only [a] at hj_eq
                    constructor <;> intro hm <;> simp only [hm, ↓reduceIte] at hj_eq <;> omega
                  refine ⟨by omega, ⟨by omega, by omega, fun _ => by omega, ?_, ?_⟩,
                    h.1.symm, h.2.symm⟩
                  · intro k hk ⟨h1, h2⟩; omega
                  · intro k hk ⟨h1, h2⟩; omega
              · simp only [Finset.notMem_empty, iff_false]
                intro ⟨_, _, h1, h2⟩; exact h ⟨h1.symm, h2.symm⟩
            rw [hflt]
            split_ifs
            · rw [Finset.card_pair (by omega)]
            · simp
    rw [Finset.sum_congr rfl hinner]
    -- Evaluate the sum over i in range (2*r + 1)!
    -- Split off i = 0, i = 2*r - 1, i = 2*r, and interior i in Icc 1 (2*r - 2)
    rw [Finset.sum_range_succ]
    conv_lhs => arg 1; arg 1; rw [show 2 * r = (2 * r - 1) + 1 by omega]
    rw [Finset.sum_range_succ]
    -- Now we have: (sum over range (2*r - 1)) + (term at 2*r - 1) + (term at 2*r)
    have h2r_eq : 2 * r - 1 + 1 = 2 * r := by omega
    have h0_split :
        ∑ i ∈ Finset.range (2 * r - 1),
          (if i = 0 then (if r' = r + 1 ∧ s' = s then 1 else 0) + (if r' = 0 ∧ s' = 2 then 1 else 0)
           else if i = 2 * r then if r' = r ∧ s' = 0 then s + 1 else 0
           else if i = 2 * r - 1 then if r' + 1 = r ∧ s' = 1 then s + 1 else 0
           else if r' = i / 2 ∧ s' = i % 2 then 2 else 0) =
        ((if r' = r + 1 ∧ s' = s then 1 else 0) + (if r' = 0 ∧ s' = 2 then 1 else 0)) +
        (if s' = 1 ∧ r' + 2 ≤ r then 2 else 0) +
        (if s' = 0 ∧ 1 ≤ r' ∧ r' + 1 ≤ r then 2 else 0) := by
      have hpos : 2 * r - 1 = (2 * r - 2) + 1 := by omega
      conv_lhs => arg 1; rw [hpos]
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte]
      rw [add_comm _ ((if r' = r + 1 ∧ s' = s then 1 else 0) + (if r' = 0 ∧ s' = 2 then 1 else 0))]
      conv_rhs => rw [add_assoc]
      congr 1
      -- Sum over j in range (2*r - 2) with i = j + 1:
      have hrew : ∀ j ∈ Finset.range (2 * r - 2),
          (if j + 1 = 0 then (if r' = r + 1 ∧ s' = s then 1 else 0) + (if r' = 0 ∧ s' = 2 then 1 else 0)
           else if j + 1 = 2 * r then if r' = r ∧ s' = 0 then s + 1 else 0
           else if j + 1 = 2 * r - 1 then if r' + 1 = r ∧ s' = 1 then s + 1 else 0
           else if r' = (j + 1) / 2 ∧ s' = (j + 1) % 2 then 2 else 0) =
          if r' = (j + 1) / 2 ∧ s' = (j + 1) % 2 then 2 else 0 := by
        intro j hj
        simp only [Finset.mem_range] at hj
        have h1 : j + 1 ≠ 0 := by omega
        have h2 : j + 1 ≠ 2 * r := by omega
        have h3 : j + 1 ≠ 2 * r - 1 := by omega
        simp [h1, h2, h3]
      rw [Finset.sum_congr rfl hrew]
      -- At most one j in range (2*r - 2) satisfies (j+1)/2 = r' and (j+1)%2 = s'!
      by_cases hodd : s' = 1 ∧ r' + 2 ≤ r
      · have heven : ¬ (s' = 0 ∧ 1 ≤ r' ∧ r' + 1 ≤ r) := by omega
        simp only [hodd, heven, ↓reduceIte, add_zero]
        rw [Finset.sum_eq_single (2 * r')]
        · simp [hodd.1]; omega
        · intro j _ hj
          have hne : ¬ (r' = (j + 1) / 2 ∧ 1 = (j + 1) % 2) := by omega
          exact if_neg hne
        · intro h; simp only [Finset.mem_range] at h; omega
      · by_cases heven : s' = 0 ∧ 1 ≤ r' ∧ r' + 1 ≤ r
        · simp only [hodd, heven, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single (2 * r' - 1)]
          · have h1 : 2 * r' - 1 + 1 = 2 * r' := by omega
            simp [h1, heven.1]
          · intro j _ hj
            have hne : ¬ (r' = (j + 1) / 2 ∧ 0 = (j + 1) % 2) := by omega
            exact if_neg hne
          · intro h; simp only [Finset.mem_range] at h; omega
        · simp only [hodd, heven, ↓reduceIte, add_zero]
          apply Finset.sum_eq_zero
          intro j hj
          simp only [Finset.mem_range] at hj
          have : ¬ (r' = (j + 1) / 2 ∧ s' = (j + 1) % 2) := by omega
          simp [this]
    have hlast1 :
        (if 2 * r - 1 = 0 then (if r' = r + 1 ∧ s' = s then 1 else 0) + (if r' = 0 ∧ s' = 2 then 1 else 0)
         else if 2 * r - 1 = 2 * r then if r' = r ∧ s' = 0 then s + 1 else 0
         else if 2 * r - 1 = 2 * r - 1 then if r' + 1 = r ∧ s' = 1 then s + 1 else 0
         else if r' = (2 * r - 1) / 2 ∧ s' = (2 * r - 1) % 2 then 2 else 0) =
        if r' + 1 = r ∧ s' = 1 then s + 1 else 0 := by
      have ha : 2 * r - 1 ≠ 0 := by omega
      have hb : 2 * r - 1 ≠ 2 * r := by omega
      simp [ha, hb]
    have hlast2 :
        (if 2 * r = 0 then (if r' = r + 1 ∧ s' = s then 1 else 0) + (if r' = 0 ∧ s' = 2 then 1 else 0)
         else if 2 * r = 2 * r then if r' = r ∧ s' = 0 then s + 1 else 0
         else if 2 * r = 2 * r - 1 then if r' + 1 = r ∧ s' = 1 then s + 1 else 0
         else if r' = 2 * r / 2 ∧ s' = 2 * r % 2 then 2 else 0) =
        if r' = r ∧ s' = 0 then s + 1 else 0 := by
      have ha : 2 * r ≠ 0 := by omega
      simp [ha]
    have h2r_sub : 2 * r = (2 * r - 1) + 1 := by omega
    -- Align the two sum_range_succ terms
    have hterm_eq :
        ∑ i ∈ Finset.range (2 * r - 1),
            (if i = 0 then (if r' = r + 1 ∧ s' = s then 1 else 0) + (if r' = 0 ∧ s' = 2 then 1 else 0)
             else if i = 2 * r then if r' = r ∧ s' = 0 then s + 1 else 0
             else if i = 2 * r - 1 then if r' + 1 = r ∧ s' = 1 then s + 1 else 0
             else if r' = i / 2 ∧ s' = i % 2 then 2 else 0) +
          (if r' + 1 = r ∧ s' = 1 then s + 1 else 0) +
          (if r' = r ∧ s' = 0 then s + 1 else 0) =
        transMult r s r' s' := by
      rw [h0_split]
      unfold transMult
      simp [hr0]
    -- Re-align range (2*r + 1) -> range (2*r) -> range (2*r - 1)
    rw [hlast1, hlast2]
    exact hterm_eq

-- Define fCount and prove all hypotheses of kernel_method_from_tree
private noncomputable def fCount (n r s : ℕ) : ℕ :=
  Nat.card {w : W n // wordLabel w = (r, s)}

private lemma fCount_zero_zero : fCount 0 0 0 = 1 := by
  unfold fCount
  have hsub : Subsingleton {w : W 0 // wordLabel w = (0, 0)} := by
    constructor
    intro ⟨⟨w1, _⟩, _⟩ ⟨⟨w2, _⟩, _⟩
    ext x; exact Fin.elim0 x
  have hne : Nonempty {w : W 0 // wordLabel w = (0, 0)} := by
    let w0 : Fin (2 * 0) → Fin 0 := fun i => Fin.elim0 i
    have hw0 : isNonnesting123Word w0 := ⟨fun a => Fin.elim0 a, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    refine ⟨⟨⟨w0, hw0⟩, ?_⟩⟩
    have hL : prefLen w0 = 0 := Nat.eq_zero_of_le_zero (prefLen_le w0)
    have hr : rVal w0 = 0 := by have := (rVal_spec w0).1; omega
    have hs : sVal w0 = 0 := by unfold sVal; omega
    show (rVal w0, sVal w0) = (0, 0)
    rw [hr, hs]
  exact Nat.card_unique

private lemma fCount_zero_ne (r s : ℕ) (h : r ≠ 0 ∨ s ≠ 0) : fCount 0 r s = 0 := by
  unfold fCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨w, hw⟩ => ?_⟩
  have hL : prefLen w.1 = 0 := Nat.eq_zero_of_le_zero (prefLen_le w.1)
  have hr : rVal w.1 = 0 := by have := (rVal_spec w.1).1; omega
  have hs : sVal w.1 = 0 := by unfold sVal; omega
  simp only [wordLabel, hr, hs, Prod.mk.injEq] at hw
  rcases h with h | h
  · exact h hw.1.symm
  · exact h hw.2.symm

private lemma fCount_bound (n r s : ℕ) (h : n < r + s) : fCount n r s = 0 := by
  unfold fCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨w, hw⟩ => ?_⟩
  have hle := rVal_add_sVal_le w
  simp only [wordLabel, Prod.mk.injEq] at hw
  omega

private lemma fCount_pos_zero (n : ℕ) (hn : 1 ≤ n) : fCount n 0 0 = 0 := by
  unfold fCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨w, hw⟩ => ?_⟩
  have hpos := prefLen_pos w.1 hn
  have hsum := two_mul_rVal_add_sVal w.1
  simp only [wordLabel, Prod.mk.injEq] at hw
  omega

private lemma card_W_eq_sum_fCount (n : ℕ) :
    Nat.card (W n) = ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), fCount n r s := by
  classical
  have h1 : Nat.card (W n) = Fintype.card (W n) := Nat.card_eq_fintype_card
  rw [h1]
  have hbij :
      Fintype.card (W n) =
        Fintype.card (Σ p : Fin (n + 1) × Fin (n + 1), {w : W n // wordLabel w = (p.1.1, p.2.1)}) := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun w =>
          have hle := rVal_add_sVal_le w
          ⟨(⟨rVal w.1, by omega⟩, ⟨sVal w.1, by omega⟩), ⟨w, rfl⟩⟩
        invFun := fun x => x.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨r, s⟩, ⟨w, hw⟩⟩ => by
          simp only [wordLabel, Prod.mk.injEq] at hw
          ext
          · exact hw.1
          · exact hw.2
          · rfl }
  rw [hbij, Fintype.card_sigma, Fintype.sum_prod_type]
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun r => ∑ y : Fin (n + 1), Fintype.card {w : W n // wordLabel w = (r, y.1)})]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun s => Fintype.card {w : W n // wordLabel w = (r, s)})]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact (Nat.card_eq_fintype_card).symm

private lemma sigma_subtype_ext {α β : Type} {P : α → β → Prop}
    {a b : α} {x : {p : β // P a p}} {y : {p : β // P b p}}
    (hab : a = b) (hxy : x.1 = y.1) :
    (⟨a, x⟩ : Σ c, {p : β // P c p}) = ⟨b, y⟩ := by
  subst hab
  congr 1
  exact Subtype.ext hxy

-- Theorem 3.6: Recurrence for fCount
private lemma fCount_rec (n r' s' : ℕ) :
    fCount (n + 1) r' s' =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        fCount n r s * transMult r s r' s' := by
  classical
  let S (r s : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.range (2 * r + s + 1)) ×ˢ (Finset.range (2 * r + s + 1))).filter
      (fun ij => validPair r s ij.1 ij.2 ∧ childLabel r s ij.1 ij.2 = (r', s'))
  have hbij :
      Fintype.card {w' : W (n + 1) // wordLabel w' = (r', s')} =
        Fintype.card (Σ w : W n, {ij // ij ∈ S (rVal w.1) (sVal w.1)}) := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨w', hw'⟩ =>
          let w : W n := ⟨delMax w', delMax_isWord w'⟩
          let i := (p1 w' (Fin.last n)).1
          let j := (p2 w' (Fin.last n)).1 - 1
          have hlt : i < (p2 w' (Fin.last n)).1 := p1_lt_p2 w' (Fin.last n)
          have hij : i ≤ j := by omega
          have hj : j ≤ 2 * n := by have := (p2 w' (Fin.last n)).2; omega
          have hins : insWord w.1 i j hij hj = w'.1 := insWord_delMax w'
          have hv : validPair (rVal w.1) (sVal w.1) i j :=
            (insWord_isWord_iff w hij hj).mp (hins.symm ▸ w'.2)
          have hcl : childLabel (rVal w.1) (sVal w.1) i j = (r', s') := by
            have := insWord_label w hij hj hv
            rw [hins] at this
            exact this.symm.trans hw'
          ⟨w, ⟨(i, j), by
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨by have := hv.1; have := hv.2.1; omega, by have := hv.2.1; omega⟩, hv, hcl⟩⟩⟩
        invFun := fun ⟨w, ⟨⟨i, j⟩, hijS⟩⟩ =>
          have hmem := Finset.mem_filter.mp hijS
          have hv : validPair (rVal w.1) (sVal w.1) i j := hmem.2.1
          have hij : i ≤ j := hv.1
          have hj : j ≤ 2 * n := by
            have h1 := hv.2.1
            have h2 := two_mul_rVal_add_sVal w.1
            have h3 := prefLen_le w.1
            omega
          have hvalid : isNonnesting123Word (insWord w.1 i j hij hj) :=
            (insWord_isWord_iff w hij hj).mpr hv
          have hlab : wordLabel ⟨insWord w.1 i j hij hj, hvalid⟩ = (r', s') :=
            (insWord_label w hij hj hv).trans hmem.2.2
          ⟨⟨insWord w.1 i j hij hj, hvalid⟩, hlab⟩
        left_inv := fun ⟨w', _⟩ => by
          apply Subtype.ext
          apply Subtype.ext
          exact insWord_delMax w'
        right_inv := fun ⟨w, ⟨⟨i, j⟩, hijS⟩⟩ => by
          have hmem := Finset.mem_filter.mp hijS
          have hv : validPair (rVal w.1) (sVal w.1) i j := hmem.2.1
          have hij : i ≤ j := hv.1
          have hj : j ≤ 2 * n := by
            have h1 := hv.2.1; have h2 := two_mul_rVal_add_sVal w.1; have h3 := prefLen_le w.1; omega
          have hvalid := (insWord_isWord_iff w hij hj).mpr hv
          have hdi := delMax_insWord w hij hj hvalid
          apply sigma_subtype_ext (P := fun (u : W n) (ij : ℕ × ℕ) => ij ∈ S (rVal u.1) (sVal u.1)) (Subtype.ext hdi.2.2)
          ext
          · exact hdi.1
          · dsimp; omega }
  unfold fCount
  rw [Nat.card_eq_fintype_card, hbij, Fintype.card_sigma]
  have hcardS : ∀ w : W n, Fintype.card {ij // ij ∈ S (rVal w.1) (sVal w.1)} =
      transMult (rVal w.1) (sVal w.1) r' s' := fun w => by
    rw [Fintype.card_coe]
    exact card_validPair_eq_transMult (rVal w.1) (sVal w.1) r' s'
  simp_rw [hcardS]
  have hgroup :
      ∑ w : W n, transMult (rVal w.1) (sVal w.1) r' s' =
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
          (Finset.univ.filter (fun w : W n => wordLabel w = (r, s))).card * transMult r s r' s' := by
    have hsum_eq :
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
            (Finset.univ.filter (fun w : W n => wordLabel w = (r, s))).card * transMult r s r' s' =
          ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
            ∑ w : W n, if wordLabel w = (r, s) then transMult (rVal w.1) (sVal w.1) r' s' else 0 := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_filter, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hlab := (Finset.mem_filter.mp hw).2
      have hr : rVal w.1 = r := (Prod.mk.inj hlab).1
      have hs : sVal w.1 = s := (Prod.mk.inj hlab).2
      rw [hr, hs]
    rw [hsum_eq]
    rw [Finset.sum_comm]
    have hswap :
        ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
            ∑ w : W n, (if wordLabel w = (r, s) then transMult (rVal w.1) (sVal w.1) r' s' else 0) =
          ∑ w : W n, ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
            if wordLabel w = (r, s) then transMult (rVal w.1) (sVal w.1) r' s' else 0 := by
      simp_rw [Finset.sum_comm (s := Finset.range (n + 1)) (t := Finset.univ)]
    rw [hswap]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hle := rVal_add_sVal_le w
    rw [Finset.sum_eq_single (sVal w.1)]
    · rw [Finset.sum_eq_single (rVal w.1)]
      · simp [wordLabel]
      · intro r _ hr; simp [wordLabel, Ne.symm hr]
      · intro h; simp only [Finset.mem_range] at h; omega
    · intro s _ hs
      apply Finset.sum_eq_zero
      intro r _
      simp [wordLabel, Ne.symm hs]
    · intro h; simp only [Finset.mem_range] at h; omega
  rw [hgroup]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨U_ser, V_ser, U_ser_const, V_ser_const, U_ser_eq, V_ser_eq, ?_⟩
  have hser : nonnesting123Series =
      PowerSeries.mk (fun n => ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), (fCount n r s : ℚ)) := by
    ext n
    simp only [nonnesting123Series, PowerSeries.coeff_mk]
    rw [card_W_eq_sum_fCount n]
    push_cast
    rfl
  rw [hser]
  exact kernel_method_from_tree fCount fCount_zero_zero fCount_zero_ne fCount_bound fCount_pos_zero fCount_rec
