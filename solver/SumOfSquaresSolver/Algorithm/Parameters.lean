module

public import SumOfSquaresSolver.GridMoments

/-!
# The parameters of the algorithm

All parameters of the algorithm are powers of `2` in the size `Z ≥ 4` of the input and the
budget: the box `R = 2^(3Z²+1)`, the slack `τ = 2^(-16Z⁴)`, the mixing weight `t = 2^(-8Z²)`, the
starting ball `s = 2^(8Z²)`, the ball radius `ρ = 2^(-32Z⁴)` around each lifted competitor, the
number of steps, the precision, and the clamp. This file proves the inequalities between them that
the argument needs, as statements about real numbers.
-/

@[expose] public section

namespace SoS.Solver.Correctness

/-! ### The parameters

All parameters are powers of `2` in the size `Z ≥ 4`; these are the inequalities they satisfy. -/

section Parameters

theorem two_pow_le {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h

theorem two_pow_pos' (a : ℕ) : (0 : ℝ) < 2 ^ a := by positivity

/-- The box `R₀` of the lifted competitors. -/
theorem R₀_bound {Z : ℕ} (hZ : 4 ≤ Z) {Ry W F η : ℝ} (hRy : Ry ≤ 2 ^ (Z ^ 2)) (hRy0 : 0 ≤ Ry)
    (hW : W ≤ 2 ^ Z) (hF : F ≤ 2 ^ Z) (hF0 : 0 ≤ F) (hη : η ≤ 2 ^ Z) :
    Ry ≤ 2 ^ (3 * Z ^ 2) ∧ W * Ry + η * F ≤ 2 ^ (3 * Z ^ 2) := by
  refine ⟨hRy.trans (two_pow_le (by nlinarith)), ?_⟩
  have h1 : W * Ry ≤ 2 ^ (Z + Z ^ 2) := by
    rw [pow_add]
    exact mul_le_mul hW hRy hRy0 (by positivity)
  have h2 : η * F ≤ 2 ^ (Z + Z ^ 2) := by
    calc η * F ≤ 2 ^ Z * 2 ^ Z := mul_le_mul hη hF hF0 (by positivity)
      _ = 2 ^ (Z + Z) := (pow_add _ _ _).symm
      _ ≤ _ := two_pow_le (by nlinarith)
  calc W * Ry + η * F ≤ 2 ^ (Z + Z ^ 2) + 2 ^ (Z + Z ^ 2) := add_le_add h1 h2
    _ = 2 ^ (Z + Z ^ 2 + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (3 * Z ^ 2) := two_pow_le (by nlinarith)


/-- `ρ (n + 1)^ℓ ≤ τ / 2`. -/
theorem ρ_bound₁ {Z : ℕ} (hZ : 4 ≤ Z) {c : ℝ} (hc : c ≤ 2 ^ Z) :
    1 / 2 ^ (32 * Z ^ 4) * c ≤ 1 / 2 ^ (16 * Z ^ 4) / 2 := by
  rw [div_div, one_div_mul_eq_div]
  rw [div_le_div_iff₀ (two_pow_pos' _) (by positivity)]
  calc c * (2 ^ (16 * Z ^ 4) * 2) ≤ 2 ^ Z * (2 ^ (16 * Z ^ 4) * 2) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 2 ^ (Z + 16 * Z ^ 4 + 1) := by rw [pow_succ, pow_add]; ring
    _ ≤ 2 ^ (32 * Z ^ 4) := two_pow_le (by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) Z; omega)
    _ = 1 * 2 ^ (32 * Z ^ 4) := (one_mul _).symm

/-- Comparing ratios of powers of `2`. -/
theorem two_pow_div_le {a b c d : ℕ} (h : a + d ≤ b + c) :
    (2 : ℝ) ^ a / 2 ^ b ≤ 2 ^ c / 2 ^ d := by
  rw [div_le_div_iff₀ (two_pow_pos' _) (two_pow_pos' _), ← pow_add, ← pow_add]
  exact two_pow_le (by omega)

theorem cast_le_two_pow (N : ℕ) : (N : ℝ) ≤ 2 ^ N := by
  exact_mod_cast (Nat.lt_two_pow_self).le

/-- The distance condition of the ball: `(n + 1)^ℓ (ρ (W + 1))² ≤ ((γ / 2) F)²`. -/
theorem ρ_bound₂ {Z : ℕ} (hZ : 4 ≤ Z) {c W F γ : ℝ} (hc : c ≤ 2 ^ Z)
    (hW : W ≤ 2 ^ Z) (hW0 : 0 ≤ W) (hF : 1 / 2 ^ Z ≤ F) (hγ : 1 / 2 ^ Z ≤ γ) :
    c * (1 / 2 ^ (32 * Z ^ 4) * (W + 1)) ^ 2 ≤ (γ / 2 * F) ^ 2 := by
  have h1 : W + 1 ≤ 2 ^ (Z + 1) := by
    have : (1 : ℝ) ≤ 2 ^ Z := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith
  have h2 : 1 / 2 ^ (32 * Z ^ 4) * (W + 1) ≤ 2 ^ (Z + 1) / 2 ^ (32 * Z ^ 4) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have h3 : c * (1 / 2 ^ (32 * Z ^ 4) * (W + 1)) ^ 2 ≤ 2 ^ (3 * Z + 2) / 2 ^ (64 * Z ^ 4) := by
    calc c * (1 / 2 ^ (32 * Z ^ 4) * (W + 1)) ^ 2
        ≤ 2 ^ Z * (2 ^ (Z + 1) / 2 ^ (32 * Z ^ 4)) ^ 2 :=
          mul_le_mul hc (pow_le_pow_left₀ (by positivity) h2 2) (by positivity) (by positivity)
      _ = 2 ^ (3 * Z + 2) / 2 ^ (64 * Z ^ 4) := by
          rw [div_pow, ← pow_mul, ← pow_mul, mul_div_assoc', ← pow_add]
          congr 2 <;> ring
  have h4 : (2 : ℝ) ^ (3 * Z + 2) / 2 ^ (64 * Z ^ 4) ≤ 2 ^ 0 / 2 ^ (4 * Z + 2) :=
    two_pow_div_le (by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) Z; omega)
  have h5 : (2 : ℝ) ^ 0 / 2 ^ (4 * Z + 2) = (1 / 2 ^ (Z + 1) * (1 / 2 ^ Z)) ^ 2 := by
    rw [pow_zero, one_div_mul_one_div, ← pow_add, one_div_pow, ← pow_mul]
    congr 2; ring
  have h6 : 1 / 2 ^ (Z + 1) * (1 / 2 ^ Z) ≤ γ / 2 * F := by
    have : 1 / (2 : ℝ) ^ (Z + 1) ≤ γ / 2 := by
      rw [pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right hγ (by norm_num)
    exact mul_le_mul this hF (by positivity)
      ((by positivity : (0 : ℝ) ≤ 1 / 2 ^ (Z + 1)).trans this)
  calc c * (1 / 2 ^ (32 * Z ^ 4) * (W + 1)) ^ 2 ≤ 2 ^ (3 * Z + 2) / 2 ^ (64 * Z ^ 4) := h3
    _ ≤ 2 ^ 0 / 2 ^ (4 * Z + 2) := h4
    _ = (1 / 2 ^ (Z + 1) * (1 / 2 ^ Z)) ^ 2 := h5
    _ ≤ (γ / 2 * F) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2

/-- The objective changes by at most `γ / 2` on the ball. -/
theorem ρ_bound₃ {Z : ℕ} (hZ : 4 ≤ Z) {a b γ : ℝ} (ha : a ≤ 2 ^ Z) (hb : b ≤ 2 ^ (3 * Z))
    (hγ : 1 / 2 ^ Z ≤ γ) :
    1 / 2 ^ (32 * Z ^ 4) * (a + 2 * 2 ^ (3 * Z ^ 2 + 1) * b) ≤ γ / 2 := by
  have h1 : a + 2 * 2 ^ (3 * Z ^ 2 + 1) * b ≤ 2 ^ (3 * Z ^ 2 + 3 * Z + 3) := by
    have e1 : (2 : ℝ) ^ Z ≤ 2 ^ (3 * Z ^ 2 + 3 * Z + 2) := two_pow_le (by nlinarith)
    have e2 : 2 * (2 : ℝ) ^ (3 * Z ^ 2 + 1) * b ≤ 2 ^ (3 * Z ^ 2 + 3 * Z + 2) := by
      calc 2 * (2 : ℝ) ^ (3 * Z ^ 2 + 1) * b ≤ 2 * 2 ^ (3 * Z ^ 2 + 1) * 2 ^ (3 * Z) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 2 ^ (3 * Z ^ 2 + 3 * Z + 2) := by rw [← pow_succ', ← pow_add]; ring_nf
    calc a + 2 * 2 ^ (3 * Z ^ 2 + 1) * b ≤ 2 ^ (3 * Z ^ 2 + 3 * Z + 2) +
          2 ^ (3 * Z ^ 2 + 3 * Z + 2) := add_le_add (ha.trans e1) e2
      _ = 2 ^ (3 * Z ^ 2 + 3 * Z + 3) := by rw [pow_succ]; ring
  have h2 : (1 : ℝ) / 2 ^ (Z + 1) ≤ γ / 2 := by
    rw [pow_succ, ← div_div]
    exact div_le_div_of_nonneg_right hγ (by norm_num)
  calc 1 / 2 ^ (32 * Z ^ 4) * (a + 2 * 2 ^ (3 * Z ^ 2 + 1) * b)
      ≤ 1 / 2 ^ (32 * Z ^ 4) * 2 ^ (3 * Z ^ 2 + 3 * Z + 3) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 ^ (3 * Z ^ 2 + 3 * Z + 3) / 2 ^ (32 * Z ^ 4) := one_div_mul_eq_div _ _
    _ ≤ 2 ^ 0 / 2 ^ (Z + 1) := two_pow_div_le (by
        have := Nat.le_self_pow (by norm_num : 4 ≠ 0) Z
        have : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        nlinarith)
    _ = 1 / 2 ^ (Z + 1) := by rw [pow_zero]
    _ ≤ γ / 2 := h2

/-- The starting ball contains the box: `N R² ≤ s`. -/
theorem ball_bound {Z N : ℕ} (hZ : 4 ≤ Z) (hN : N ≤ Z ^ 2) :
    (N : ℝ) * (2 ^ (3 * Z ^ 2 + 1)) ^ 2 ≤ 2 ^ (8 * Z ^ 2) := by
  calc (N : ℝ) * (2 ^ (3 * Z ^ 2 + 1)) ^ 2 ≤ 2 ^ (Z ^ 2) * 2 ^ (6 * Z ^ 2 + 2) := by
        rw [← pow_mul]
        refine mul_le_mul ((cast_le_two_pow N).trans (two_pow_le hN)) (le_of_eq (by ring_nf))
          (by positivity) (by positivity)
    _ = 2 ^ (7 * Z ^ 2 + 2) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (8 * Z ^ 2) := two_pow_le (by nlinarith)

/-- **Enough steps**: `(1/2)^J sᴺ < (ρ²)ᴺ`. -/
theorem det_bound {Z N : ℕ} (hN : 1 ≤ N) :
    (1 / 2 : ℝ) ^ (N * (64 * Z ^ 4 + 8 * Z ^ 2 + 1)) * (2 ^ (8 * Z ^ 2)) ^ N <
      ((1 / 2 ^ (32 * Z ^ 4)) ^ 2) ^ N := by
  rw [one_div_pow, ← pow_mul, one_div_pow, one_div_pow, ← pow_mul, ← pow_mul, one_div_mul_eq_div,
    div_lt_div_iff₀ (two_pow_pos' _) (two_pow_pos' _), one_mul, ← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by nlinarith)

theorem pow_le_two_pow_mul (N k : ℕ) : (N : ℝ) ^ k ≤ 2 ^ (k * N) := by
  rw [mul_comm, pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (cast_le_two_pow N) k

/-- **The rounding is fine enough.** -/
theorem δ_bounds {N K : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 1 ≤ s) :
    (N : ℝ) * (2 / 2 ^ (2 * K + 3 * N + 16)) ≤ (1 / (4 * N)) ^ 2 * (s / 4 ^ K) / 8 ∧
      (N : ℝ) * (2 / 2 ^ (2 * K + 3 * N + 16)) ^ 2 ≤ (1 / (4 * N)) ^ 4 * (s / 4 ^ K) / 128 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (4 : ℝ) ^ K = 2 ^ (2 * K) := by rw [pow_mul]; norm_num
  have h3 := pow_le_two_pow_mul N 3
  have h5 := pow_le_two_pow_mul N 5
  constructor
  · have e : (1 / (4 * (N : ℝ))) ^ 2 * (s / 2 ^ (2 * K)) / 8 = s / (8 * (16 * N ^ 2 * 2 ^ (2 * K)))
        := by field_simp; ring
    rw [h4, e, le_div_iff₀ (by positivity), ← mul_assoc]
    calc (N : ℝ) * (2 / 2 ^ (2 * K + 3 * N + 16)) * 8 * (16 * N ^ 2 * 2 ^ (2 * K))
        = 256 * N ^ 3 * 2 ^ (2 * K) / 2 ^ (2 * K + 3 * N + 16) := by ring
      _ ≤ 2 ^ 8 * 2 ^ (3 * N) * 2 ^ (2 * K) / 2 ^ (2 * K + 3 * N + 16) := by
          gcongr; norm_num
      _ = 2 ^ (2 * K + 3 * N + 8) / 2 ^ (2 * K + 3 * N + 16) := by
          rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 1 := by
          rw [div_le_one (two_pow_pos' _)]
          exact two_pow_le (by omega)
      _ ≤ s := hs
  · have e : (1 / (4 * (N : ℝ))) ^ 4 * (s / 2 ^ (2 * K)) / 128 =
        s / (128 * (256 * N ^ 4 * 2 ^ (2 * K))) := by field_simp; ring
    rw [h4, e, le_div_iff₀ (by positivity), ← mul_assoc]
    calc (N : ℝ) * (2 / 2 ^ (2 * K + 3 * N + 16)) ^ 2 * 128 * (256 * N ^ 4 * 2 ^ (2 * K))
        = 2 ^ 17 * N ^ 5 * 2 ^ (2 * K) / (2 ^ (2 * K + 3 * N + 16)) ^ 2 := by
          rw [div_pow]; ring
      _ ≤ 2 ^ 17 * 2 ^ (5 * N) * 2 ^ (2 * K) / (2 ^ (2 * K + 3 * N + 16)) ^ 2 := by gcongr
      _ = 2 ^ (2 * K + 5 * N + 17) / 2 ^ (4 * K + 6 * N + 32) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ 1 := by
          rw [div_le_one (two_pow_pos' _)]
          exact two_pow_le (by omega)
      _ ≤ s := hs

/-- **The clamps never act**: the centers and shapes reachable in `K` steps stay below
`B = 2^(2K + 1) s`. -/
theorem clamp_bound {K k : ℕ} (hk : k < K) {s δ σ : ℝ} (hs : 1 ≤ s) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hσ : σ ≤ 1) :
    k * (Real.sqrt (2 ^ K * s) + δ) + σ * Real.sqrt (2 ^ k * s) + δ ≤ 2 ^ (2 * K + 1) * s ∧
      2 * (2 ^ k * s) + δ ≤ 2 ^ (2 * K + 1) * s := by
  have hK1 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hKs : 1 ≤ (2 : ℝ) ^ K * s := one_le_mul_of_one_le_of_one_le hK1 hs
  have hsq : Real.sqrt (2 ^ K * s) ≤ 2 ^ K * s := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hsqk : Real.sqrt (2 ^ k * s) ≤ Real.sqrt (2 ^ K * s) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (two_pow_le hk.le) (by linarith))
  have hKle : ((K : ℕ) : ℝ) + 1 ≤ 2 ^ K := by
    have := cast_le_two_pow K
    have h2 : (K : ℝ) + 1 ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
    exact h2
  have hk' : (k : ℝ) ≤ K := by exact_mod_cast hk.le
  have h2K : (2 : ℝ) ^ (2 * K + 1) * s = 2 * (2 ^ K * (2 ^ K * s)) := by
    rw [pow_succ, two_mul, pow_add]; ring
  constructor
  · have hsqrt0 := Real.sqrt_nonneg (2 ^ k * s)
    calc k * (Real.sqrt (2 ^ K * s) + δ) + σ * Real.sqrt (2 ^ k * s) + δ
        ≤ K * (2 ^ K * s + 1) + 1 * (2 ^ K * s) + 1 :=
          add_le_add (add_le_add (mul_le_mul hk' (add_le_add hsq hδ) (by positivity)
            (by positivity)) (mul_le_mul hσ (hsqk.trans hsq) hsqrt0 zero_le_one)) hδ
      _ = (K + 1) * (2 ^ K * s + 1) := by ring
      _ ≤ 2 ^ K * (2 ^ K * s + 1) := by gcongr
      _ ≤ 2 ^ K * (2 ^ K * s + 2 ^ K * s) := by gcongr
      _ = 2 ^ (2 * K + 1) * s := by rw [h2K]; ring
  · have h1 : (2 : ℝ) * 2 ^ k ≤ 2 ^ K := by
      rw [← pow_succ']; exact two_pow_le hk
    rw [h2K]
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ s)]

/-- **The grid is well conditioned enough**: `τ ≤ t κ`. -/
theorem τ_bound {Z n d : ℕ} (hZ : 4 ≤ Z) (hn : n ≤ Z) (hd : d ≤ Z) :
    (1 / 2 ^ (16 * Z ^ 4) : ℝ) ≤ 1 / 2 ^ (8 * Z ^ 2) * (gridEig n d : ℝ) := by
  have hZ2 : Z + 1 ≤ 2 ^ Z := Nat.lt_two_pow_self
  have hden : (n + 1) ^ d * interpBound d ^ (2 * n) * (d + 1) ^ (2 * n) ≤
      2 ^ (16 * Z ^ 4 - 8 * Z ^ 2) := by
    have hd2 : d + 1 ≤ 2 ^ Z := (Nat.succ_le_succ hd).trans hZ2
    have hn2 : n + 1 ≤ 2 ^ Z := (Nat.succ_le_succ hn).trans hZ2
    have h2Z : 1 ≤ 2 ^ Z := Nat.one_le_two_pow
    have h1 : (n + 1) ^ d ≤ 2 ^ (Z * Z) :=
      calc (n + 1) ^ d ≤ (2 ^ Z) ^ d := Nat.pow_le_pow_left hn2 d
        _ ≤ (2 ^ Z) ^ Z := Nat.pow_le_pow_right (by positivity) hd
        _ = 2 ^ (Z * Z) := by rw [← pow_mul]
    have h2 : interpBound d ^ (2 * n) ≤ 2 ^ (Z * ((Z + 1) ^ 2 * (2 * Z))) :=
      calc interpBound d ^ (2 * n) ≤ ((d + 1) ^ ((d + 1) ^ 2)) ^ (2 * n) :=
            Nat.pow_le_pow_left (interpBound_le d) _
        _ ≤ ((2 ^ Z) ^ ((d + 1) ^ 2)) ^ (2 * n) :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_left hd2 _) _
        _ ≤ ((2 ^ Z) ^ ((Z + 1) ^ 2)) ^ (2 * n) :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_right (by positivity)
              (Nat.pow_le_pow_left (Nat.succ_le_succ hd) 2)) _
        _ ≤ ((2 ^ Z) ^ ((Z + 1) ^ 2)) ^ (2 * Z) :=
            Nat.pow_le_pow_right (by positivity) (by omega)
        _ = 2 ^ (Z * ((Z + 1) ^ 2 * (2 * Z))) := by rw [← pow_mul, ← pow_mul]
    have h3 : (d + 1) ^ (2 * n) ≤ 2 ^ (Z * (2 * Z)) :=
      calc (d + 1) ^ (2 * n) ≤ (2 ^ Z) ^ (2 * n) := Nat.pow_le_pow_left hd2 _
        _ ≤ (2 ^ Z) ^ (2 * Z) := Nat.pow_le_pow_right (by positivity) (by omega)
        _ = 2 ^ (Z * (2 * Z)) := by rw [← pow_mul]
    have a1 : 4 * Z ^ 2 ≤ Z ^ 3 :=
      calc 4 * Z ^ 2 ≤ Z * Z ^ 2 := Nat.mul_le_mul_right _ hZ
        _ = Z ^ 3 := by ring
    have a2 : 4 * Z ^ 3 ≤ Z ^ 4 :=
      calc 4 * Z ^ 3 ≤ Z * Z ^ 3 := Nat.mul_le_mul_right _ hZ
        _ = Z ^ 4 := by ring
    have h4 : Z * Z + Z * ((Z + 1) ^ 2 * (2 * Z)) + Z * (2 * Z) + 8 * Z ^ 2 ≤ 16 * Z ^ 4 := by
      ring_nf
      omega
    calc (n + 1) ^ d * interpBound d ^ (2 * n) * (d + 1) ^ (2 * n)
        ≤ 2 ^ (Z * Z) * 2 ^ (Z * ((Z + 1) ^ 2 * (2 * Z))) * 2 ^ (Z * (2 * Z)) := by gcongr
      _ = 2 ^ (Z * Z + Z * ((Z + 1) ^ 2 * (2 * Z)) + Z * (2 * Z)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (16 * Z ^ 4 - 8 * Z ^ 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [gridEig]
  have hpos : 0 < (n + 1) ^ d * interpBound d ^ (2 * n) * (d + 1) ^ (2 * n) := by
    have : 0 < interpBound d := by unfold interpBound; positivity
    positivity
  push_cast
  rw [one_div_mul_one_div, one_div_le_one_div (by positivity)
    (mul_pos (by positivity) (by exact_mod_cast hpos))]
  have hcast : ((n + 1 : ℝ) ^ d * (interpBound d : ℝ) ^ (2 * n) * (d + 1 : ℝ) ^ (2 * n)) ≤
      2 ^ (16 * Z ^ 4 - 8 * Z ^ 2) := by exact_mod_cast hden
  calc (2 : ℝ) ^ (8 * Z ^ 2) * ((n + 1 : ℝ) ^ d * (interpBound d : ℝ) ^ (2 * n) *
        (d + 1 : ℝ) ^ (2 * n)) ≤ 2 ^ (8 * Z ^ 2) * 2 ^ (16 * Z ^ 4 - 8 * Z ^ 2) := by gcongr
    _ = 2 ^ (16 * Z ^ 4) := by
        rw [← pow_add]
        congr 1
        have h22 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega

/-- The output's distance condition: `(n + 1)^ℓ (t (W + 1) Dμ)² ≤ ((γ - γ/2) F)²`. -/
theorem t_bound₁ {Z : ℕ} (hZ : 4 ≤ Z) {c W F γ D : ℝ} (hc : c ≤ 2 ^ Z) (hW : W ≤ 2 ^ Z)
    (hW0 : 0 ≤ W) (hD : D ≤ 2 ^ (Z ^ 2)) (hD0 : 0 ≤ D) (hF : 1 / 2 ^ Z ≤ F)
    (hγ : 1 / 2 ^ Z ≤ γ) :
    c * (1 / 2 ^ (8 * Z ^ 2) * ((W + 1) * D)) ^ 2 ≤ ((γ - γ / 2) * F) ^ 2 := by
  have h1 : (W + 1) * D ≤ 2 ^ (Z ^ 2 + Z + 1) := by
    have e : (1 : ℝ) ≤ 2 ^ Z := one_le_pow₀ (by norm_num)
    calc (W + 1) * D ≤ 2 ^ (Z + 1) * 2 ^ (Z ^ 2) :=
          mul_le_mul (by rw [pow_succ]; linarith) hD hD0 (by positivity)
      _ = 2 ^ (Z ^ 2 + Z + 1) := by rw [← pow_add]; ring_nf
  have h2 : 1 / 2 ^ (8 * Z ^ 2) * ((W + 1) * D) ≤ 2 ^ (Z ^ 2 + Z + 1) / 2 ^ (8 * Z ^ 2) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have h3 : c * (1 / 2 ^ (8 * Z ^ 2) * ((W + 1) * D)) ^ 2 ≤
      2 ^ (2 * Z ^ 2 + 3 * Z + 2) / 2 ^ (16 * Z ^ 2) := by
    by_cases hc0 : c ≤ 0
    · calc c * (1 / 2 ^ (8 * Z ^ 2) * ((W + 1) * D)) ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hc0 (sq_nonneg _)
        _ ≤ _ := by positivity
    push Not at hc0
    calc c * (1 / 2 ^ (8 * Z ^ 2) * ((W + 1) * D)) ^ 2
        ≤ 2 ^ Z * (2 ^ (Z ^ 2 + Z + 1) / 2 ^ (8 * Z ^ 2)) ^ 2 :=
          mul_le_mul hc (pow_le_pow_left₀ (by positivity) h2 2) (by positivity) (by positivity)
      _ = 2 ^ (2 * Z ^ 2 + 3 * Z + 2) / 2 ^ (16 * Z ^ 2) := by
          rw [div_pow, ← pow_mul, ← pow_mul, mul_div_assoc', ← pow_add]
          congr 2 <;> ring
  have h4 : (2 : ℝ) ^ (2 * Z ^ 2 + 3 * Z + 2) / 2 ^ (16 * Z ^ 2) ≤ 2 ^ 0 / 2 ^ (4 * Z + 2) :=
    two_pow_div_le (by nlinarith)
  have h5 : (2 : ℝ) ^ 0 / 2 ^ (4 * Z + 2) = (1 / 2 ^ (Z + 1) * (1 / 2 ^ Z)) ^ 2 := by
    rw [pow_zero, one_div_mul_one_div, ← pow_add, one_div_pow, ← pow_mul]
    congr 2; ring
  have h6 : 1 / 2 ^ (Z + 1) * (1 / 2 ^ Z) ≤ (γ - γ / 2) * F := by
    have : 1 / (2 : ℝ) ^ (Z + 1) ≤ γ - γ / 2 := by
      rw [pow_succ, ← div_div, show γ - γ / 2 = γ / 2 by ring]
      exact div_le_div_of_nonneg_right hγ (by norm_num)
    exact mul_le_mul this hF (by positivity)
      ((by positivity : (0 : ℝ) ≤ 1 / 2 ^ (Z + 1)).trans this)
  calc c * (1 / 2 ^ (8 * Z ^ 2) * ((W + 1) * D)) ^ 2
      ≤ 2 ^ (2 * Z ^ 2 + 3 * Z + 2) / 2 ^ (16 * Z ^ 2) := h3
    _ ≤ 2 ^ 0 / 2 ^ (4 * Z + 2) := h4
    _ = (1 / 2 ^ (Z + 1) * (1 / 2 ^ Z)) ^ 2 := h5
    _ ≤ ((γ - γ / 2) * F) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2

/-- Mixing in the grid moves the objective by at most `γ / 2`. -/
theorem t_bound₂ {Z : ℕ} (hZ : 4 ≤ Z) {a b γ D : ℝ} (ha : a ≤ 2 ^ Z) (hb : b ≤ 2 ^ (3 * Z))
    (hD : D ≤ 2 ^ (Z ^ 2)) (hD0 : 0 ≤ D) (hγ : 1 / 2 ^ Z ≤ γ) :
    1 / 2 ^ (8 * Z ^ 2) * (2 ^ (3 * Z ^ 2 + 1) + D) *
      (a + 2 * (2 ^ (3 * Z ^ 2 + 1) + D) * b) ≤ γ / 2 := by
  have hRD : (2 : ℝ) ^ (3 * Z ^ 2 + 1) + D ≤ 2 ^ (3 * Z ^ 2 + 2) := by
    have : (2 : ℝ) ^ (Z ^ 2) ≤ 2 ^ (3 * Z ^ 2 + 1) := two_pow_le (by nlinarith)
    rw [pow_succ 2 (3 * Z ^ 2 + 1)]; linarith
  have hRD0 : (0 : ℝ) ≤ 2 ^ (3 * Z ^ 2 + 1) + D := by positivity
  have h1 : a + 2 * (2 ^ (3 * Z ^ 2 + 1) + D) * b ≤ 2 ^ (3 * Z ^ 2 + 3 * Z + 4) := by
    have e1 : (2 : ℝ) ^ Z ≤ 2 ^ (3 * Z ^ 2 + 3 * Z + 3) := two_pow_le (by nlinarith)
    have e2 : 2 * ((2 : ℝ) ^ (3 * Z ^ 2 + 1) + D) * b ≤ 2 ^ (3 * Z ^ 2 + 3 * Z + 3) := by
      by_cases hb0 : b ≤ 0
      · calc 2 * ((2 : ℝ) ^ (3 * Z ^ 2 + 1) + D) * b ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) hb0
          _ ≤ _ := by positivity
      push Not at hb0
      calc 2 * ((2 : ℝ) ^ (3 * Z ^ 2 + 1) + D) * b ≤ 2 * 2 ^ (3 * Z ^ 2 + 2) * 2 ^ (3 * Z) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hRD (by norm_num)) hb hb0.le (by positivity)
        _ = 2 ^ (3 * Z ^ 2 + 3 * Z + 3) := by rw [← pow_succ', ← pow_add]; ring_nf
    calc a + 2 * (2 ^ (3 * Z ^ 2 + 1) + D) * b ≤ 2 ^ (3 * Z ^ 2 + 3 * Z + 3) +
          2 ^ (3 * Z ^ 2 + 3 * Z + 3) := add_le_add (ha.trans e1) e2
      _ = 2 ^ (3 * Z ^ 2 + 3 * Z + 4) := by rw [pow_succ]; ring
  have h2 : (1 : ℝ) / 2 ^ (Z + 1) ≤ γ / 2 := by
    rw [pow_succ, ← div_div]
    exact div_le_div_of_nonneg_right hγ (by norm_num)
  by_cases hneg : a + 2 * (2 ^ (3 * Z ^ 2 + 1) + D) * b ≤ 0
  · calc 1 / 2 ^ (8 * Z ^ 2) * (2 ^ (3 * Z ^ 2 + 1) + D) * (a + 2 * (2 ^ (3 * Z ^ 2 + 1) + D) * b)
        ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      _ ≤ 1 / 2 ^ (Z + 1) := by positivity
      _ ≤ γ / 2 := h2
  push Not at hneg
  calc 1 / 2 ^ (8 * Z ^ 2) * (2 ^ (3 * Z ^ 2 + 1) + D) * (a + 2 * (2 ^ (3 * Z ^ 2 + 1) + D) * b)
      ≤ 1 / 2 ^ (8 * Z ^ 2) * 2 ^ (3 * Z ^ 2 + 2) * 2 ^ (3 * Z ^ 2 + 3 * Z + 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRD (by positivity)) h1 hneg.le (by positivity)
    _ = 2 ^ (6 * Z ^ 2 + 3 * Z + 6) / 2 ^ (8 * Z ^ 2) := by
        rw [one_div_mul_eq_div, div_mul_eq_mul_div, ← pow_add]; ring_nf
    _ ≤ 2 ^ 0 / 2 ^ (Z + 1) := two_pow_div_le (by nlinarith)
    _ = 1 / 2 ^ (Z + 1) := by rw [pow_zero]
    _ ≤ γ / 2 := h2

end Parameters

end SoS.Solver.Correctness
