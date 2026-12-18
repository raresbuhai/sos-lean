module

public import SumOfSquaresSolver.Prover.Semantics
public import SumOfSquaresSolver.Algorithm.Sizes
public import SumOfSquares.Calculus

/-!
# The slack of the block `∅`, from the ball constraint

The ball constraint `B - ‖x‖² ≥ 0` of a valid problem proves `ε - μ ∑_β x^(2β) ≥ 0`, over the
exponent vectors `β` of degree at most `ℓ / 2`, for the slack `μ = ε / 2^(4 Zx²)`
(`SoS.Solver.Prover.derives_eps_sub_mu_sqSum`). So the target `g + ε - μ ∑_β x^(2β)` of the
reduced problem has a proof whenever `g ≥ 0` has one, with the size increased by `2ε`.

**Proof.** With `c = |B| + 1` and `N = ‖B - ‖x‖²‖₁ + 2c + n`, `c^|β| - x^(2β) ≥ 0` in degree
`2|β|` with size `|β| c^|β| N` (`SoS.Solver.Prover.derives_pow_sub_monomial_sq`), by induction on
`β`: `c - xᵢ² = (B - ‖x‖²) + (c - B) + ∑_{j ≠ i} xⱼ²`, and
`c^(|β| + |β'|) - x^(2(β + β')) = c^|β'| (c^|β| - x^(2β)) + x^(2β) (c^|β'| - x^(2β'))`. Then
`ε - μ ∑_β x^(2β) = μ ∑_β (c^|β| - x^(2β)) + (ε - μ ∑_β c^|β|)`, where the constant is
nonnegative and the size is at most `2ε`: there are at most `(n + 1)^(ℓ / 2)` exponent vectors,
each of degree at most `ℓ / 2`, and `|B| ≤ ‖B - ‖x‖²‖₁ ≤ 2^Zx`, `n ≤ Zx`, and `ℓ + 4 ≤ Zx`, so
`(n + 1)^(ℓ / 2) c^(ℓ / 2) ((ℓ / 2) N + 1) ≤ (2^(Zx + 1))^Zx ≤ 2^(4 Zx²)`.
-/

@[expose] public section

namespace SoS.Solver.Prover

open MvPolynomial SoS.Solver.Poly SoS.Solver.Correctness

namespace Ball

variable {σ : Type*} {A : System σ}

/-- The ball constraint has degree at most `2`. -/
theorem totalDegree_ball_le [Fintype σ] (B : ℝ) :
    (C B - ∑ i, X i ^ 2 : MvPolynomial σ ℝ).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le (by simp)
    (totalDegree_finsetSum_le fun i _ => (totalDegree_X_pow i 2).le))

/-- `c - xᵢ² = (B - ‖x‖²) + (c - B) + ∑_{j ≠ i} xⱼ² ≥ 0`, for `c = |B| + 1`. -/
theorem derives_C_sub_X_sq [Fintype σ] {B : ℝ} (hB : C B - ∑ i, X i ^ 2 ∈ A.ineq) (a : σ) :
    Derives A 2 1
      (coeffNorm1 (C B - ∑ i, X i ^ 2 : MvPolynomial σ ℝ) + 2 * (|B| + 1) + Fintype.card σ)
      (C (|B| + 1) - X a ^ 2) := by
  classical
  have hcB : 0 ≤ |B| + 1 - B := by linarith [le_abs_self B]
  have h₁ := Derives.of_mem hB (totalDegree_ball_le B) (q := 1)
  have h₂ : Derives A 2 1 (2 * (|B| + 1)) (C (|B| + 1 - B)) :=
    Derives.of_isSumSq A (isSumSq_C hcB) ((totalDegree_C _).trans_le (by omega)) (by
      rw [coeffNorm1_C, abs_of_nonneg hcB]; linarith [neg_abs_le B, abs_nonneg B])
  have h₃ : Derives A 2 1 (Fintype.card σ) (∑ i ∈ Finset.univ.erase a, X i ^ 2) := by
    refine Derives.of_isSumSq A (IsSumSq.sum_sq _ _)
      (totalDegree_finsetSum_le fun i _ => (totalDegree_X_pow i 2).le) ?_
    refine (coeffNorm1_sum_le _ _).trans ?_
    simp only [coeffNorm1_X_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_erase_le.trans_eq Finset.card_univ
  refine ((h₁.add h₂).add h₃).congr ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), map_sub]
  ring

section Step

variable {c N : ℝ}

/-- The case `β = 0`: `c^0 - x^0 = 0`. -/
theorem derives_zero :
    Derives A (2 * (0 : σ →₀ ℕ).degree) 1 ((0 : σ →₀ ℕ).degree * c ^ (0 : σ →₀ ℕ).degree * N)
      (C (c ^ (0 : σ →₀ ℕ).degree) - monomial (2 • (0 : σ →₀ ℕ)) 1) := by
  simpa using Derives.zero A 0 1 le_rfl

/-- The step `β + β'`: `c^(|β| + |β'|) - x^(2(β + β')) =
c^|β'| (c^|β| - x^(2β)) + x^(2β) (c^|β'| - x^(2β'))`. -/
theorem derives_add (hc : 1 ≤ c) (hN : 0 ≤ N) {f g : σ →₀ ℕ}
    (hf : Derives A (2 * f.degree) 1 (f.degree * c ^ f.degree * N)
      (C (c ^ f.degree) - monomial (2 • f) 1))
    (hg : Derives A (2 * g.degree) 1 (g.degree * c ^ g.degree * N)
      (C (c ^ g.degree) - monomial (2 • g) 1)) :
    Derives A (2 * (f + g).degree) 1 ((f + g).degree * c ^ (f + g).degree * N)
      (C (c ^ (f + g).degree) - monomial (2 • (f + g)) 1) := by
  have h₁ := hf.C_mul (pow_nonneg (zero_le_one.trans hc) g.degree)
  have h₂ := hg.mul_left (IsSumSq.sq (monomial f (1 : ℝ)))
  rw [monomial_pow, one_pow, totalDegree_monomial_one, coeffNorm1_monomial, abs_one, one_mul,
    map_nsmul, smul_eq_mul] at h₂
  have e : monomial (2 • (f + g)) (1 : ℝ) = monomial (2 • f) 1 * monomial (2 • g) 1 := by
    rw [monomial_mul_monomial, smul_add, mul_one]
  rw [map_add, e]
  refine (((h₁.mono_degree (by omega)).add (h₂.mono_degree (by omega))).mono_size ?_).congr ?_
  · have hle : c ^ g.degree ≤ c ^ f.degree * c ^ g.degree :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc)
    push_cast
    rw [pow_add]
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (mul_nonneg (Nat.cast_nonneg (α := ℝ) g.degree) hN)]
  · rw [pow_add, map_mul]
    ring

end Step

/-- `∑_β μ (a_β - m_β) + (ε - μ ∑_β a_β) = ε - μ ∑_β m_β`. -/
theorem sum_add_C_sub {α : Type*} (l : List α) (a : α → ℝ) (m : α → MvPolynomial σ ℝ)
    (ε μ : ℝ) :
    (l.map fun β => C μ * (C (a β) - m β)).sum + C (ε - μ * (l.map a).sum) =
      C ε - C μ * (l.map m).sum := by
  induction l with
  | nil => simp
  | cons β l ih =>
    simp only [List.map_cons, List.sum_cons, map_sub, map_mul, map_add] at ih ⊢
    linear_combination ih

/-- From the proofs of `c^|β| - x^(2β) ≥ 0` with size `|β| c^|β| N`, the proof of
`ε - μ ∑_β x^(2β) ≥ 0` over a list of exponent vectors of degree at most `D`, with size `2ε`,
when `μ |l| c^D (D N + 1) ≤ ε`. -/
theorem derives_C_sub_C_mul_sum {c N : ℝ} (hc : 1 ≤ c) (hN : 0 ≤ N)
    (h : ∀ β : σ →₀ ℕ, Derives A (2 * β.degree) 1 (β.degree * c ^ β.degree * N)
      (C (c ^ β.degree) - monomial (2 • β) 1))
    (l : List (σ →₀ ℕ)) {D k : ℕ} (hl : ∀ β ∈ l, β.degree ≤ D) (hk : 2 * D ≤ k) {ε μ : ℝ}
    (hμ : 0 ≤ μ) (hε : μ * (l.length * (c ^ D * (D * N + 1))) ≤ ε) :
    Derives A k 1 (2 * ε) (C ε - C μ * (l.map fun β => monomial (2 • β) (1 : ℝ)).sum) := by
  have hsum := Derives.list_sum l (k := k) (q := 1)
    (f := fun β => C μ * (C (c ^ β.degree) - monomial (2 • β) 1))
    (Z := fun β => μ * (β.degree * c ^ β.degree * N)) fun β hβ =>
      ((h β).C_mul hμ).mono_degree (by have := hl β hβ; omega)
  have hpow : ∀ β ∈ l, c ^ β.degree ≤ c ^ D := fun β hβ => pow_le_pow_right₀ hc (hl β hβ)
  have hS₁ : (l.map fun β => c ^ β.degree).sum ≤ l.length * c ^ D := by
    have := List.sum_le_length_nsmul _ _ fun y hy => by
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hy
      exact hpow β hβ
    rwa [List.length_map, nsmul_eq_mul] at this
  have hS₁' : 0 ≤ μ * (l.map fun β => c ^ β.degree).sum :=
    mul_nonneg hμ (List.sum_nonneg fun y hy => by
      obtain ⟨β, -, rfl⟩ := List.mem_map.1 hy
      exact pow_nonneg (zero_le_one.trans hc) _)
  have hS₂ : (l.map fun β => μ * (β.degree * c ^ β.degree * N)).sum ≤
      l.length * (μ * (D * c ^ D * N)) := by
    have := List.sum_le_length_nsmul _ _ fun y hy => by
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hy
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul
        (Nat.cast_le.2 (hl β hβ)) (hpow β hβ) (by positivity) (Nat.cast_nonneg _)) hN) hμ
    rwa [List.length_map, nsmul_eq_mul] at this
  have hS₂' : 0 ≤ (l.map fun β => μ * (β.degree * c ^ β.degree * N)).sum :=
    List.sum_nonneg fun y hy => by
      obtain ⟨β, -, rfl⟩ := List.mem_map.1 hy
      have : 0 ≤ c := zero_le_one.trans hc
      positivity
  have hS : μ * (l.map fun β => c ^ β.degree).sum +
      (l.map fun β => μ * (β.degree * c ^ β.degree * N)).sum ≤ ε := by
    have e : μ * (l.length * (c ^ D * (D * N + 1))) =
        μ * (l.length * c ^ D) + l.length * (μ * (D * c ^ D * N)) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hS₁ hμ]
  have hconst : 0 ≤ ε - μ * (l.map fun β => c ^ β.degree).sum := by linarith
  have h₀ : Derives A k 1 (ε - μ * (l.map fun β => c ^ β.degree).sum)
      (C (ε - μ * (l.map fun β => c ^ β.degree).sum)) :=
    Derives.of_isSumSq A (isSumSq_C hconst) ((totalDegree_C _).trans_le (Nat.zero_le _))
      (by rw [coeffNorm1_C, abs_of_nonneg hconst])
  refine ((hsum.add h₀).mono_size (by linarith)).congr ?_
  exact sum_add_C_sub l (fun β => c ^ β.degree) (fun β => monomial (2 • β) 1) ε μ

/-- The number bound: `K c^(ℓ / 2) ((ℓ / 2) N + 1) ≤ (2^(Z + 1))^Z ≤ 2^(4 Z²)` for
`c = |B| + 1`, `N = b + 2c + n`, when `K ≤ (n + 1)^(ℓ / 2)`, `|B|, b ≤ 2^Z`, `n ≤ Z`, and
`ℓ + 4 ≤ Z`. -/
theorem bound_le {Z n ℓ K : ℕ} {B b : ℝ} (hn : n ≤ Z) (hℓ : ℓ + 4 ≤ Z)
    (hK : K ≤ (n + 1) ^ (ℓ / 2)) (hb0 : 0 ≤ b) (hb : b ≤ 2 ^ Z) (hB : |B| ≤ 2 ^ Z) :
    (K : ℝ) * ((|B| + 1) ^ (ℓ / 2) * ((ℓ / 2 : ℕ) * (b + 2 * (|B| + 1) + n) + 1)) ≤
      2 ^ (4 * Z ^ 2) := by
  have hT : (2 : ℝ) ^ (Z + 1) = 2 * 2 ^ Z := by rw [pow_succ]; ring
  have h2Z : (4 : ℝ) ≤ 2 ^ Z := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Z := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlt : ∀ a : ℕ, a ≤ Z → (a : ℝ) + 1 ≤ 2 ^ (Z + 1) := fun a ha => by
    exact_mod_cast (Nat.add_le_add_right ha 1).trans Nat.lt_two_pow_self.le
  have hn1 := hlt n hn
  have hD1 := hlt (ℓ / 2) (by omega)
  have hc : |B| + 1 ≤ 2 ^ (Z + 1) := by rw [hT]; linarith
  have hN0 : 0 ≤ b + 2 * (|B| + 1) + n := by positivity
  have hN : b + 2 * (|B| + 1) + n ≤ (2 ^ (Z + 1)) ^ 2 := by
    rw [hT]; nlinarith [abs_nonneg B]
  have hDN : (ℓ / 2 : ℕ) * (b + 2 * (|B| + 1) + n) + 1 ≤ (2 ^ (Z + 1)) ^ 3 := by
    have := mul_le_mul hD1 hN hN0 (by positivity)
    rw [pow_succ _ 2]
    nlinarith [abs_nonneg B]
  have hKT : (K : ℝ) ≤ (2 ^ (Z + 1)) ^ (ℓ / 2) :=
    (Nat.cast_le.2 hK).trans (by push_cast; exact pow_le_pow_left₀ (by positivity) hn1 _)
  have hcT : (|B| + 1) ^ (ℓ / 2) ≤ (2 ^ (Z + 1)) ^ (ℓ / 2) :=
    pow_le_pow_left₀ (by positivity) hc _
  calc (K : ℝ) * ((|B| + 1) ^ (ℓ / 2) * ((ℓ / 2 : ℕ) * (b + 2 * (|B| + 1) + n) + 1))
      ≤ (2 ^ (Z + 1)) ^ (ℓ / 2) * ((2 ^ (Z + 1)) ^ (ℓ / 2) * (2 ^ (Z + 1)) ^ 3) :=
        mul_le_mul hKT (mul_le_mul hcT hDN (by positivity) (by positivity)) (by positivity)
          (by positivity)
    _ = (2 ^ (Z + 1)) ^ (ℓ / 2 + ℓ / 2 + 3) := by rw [pow_add, pow_add]; ring
    _ ≤ (2 ^ (Z + 1)) ^ Z := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
    _ = 2 ^ ((Z + 1) * Z) := by rw [pow_mul]
    _ ≤ 2 ^ (4 * Z ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)

/-- `x^(2e) = (xᵉ)²` as a monomial. -/
theorem monomialOf_sq (n : ℕ) (e : List ℕ) :
    monomialOf n e ^ 2 = monomial (2 • Mono.toFinsupp n e) (1 : ℝ) := by
  have h := term_eq_monomial n (e, 1)
  rw [Rat.cast_one, map_one, one_mul, toFinsupp_expo] at h
  rw [monomialOf, h, monomial_pow, one_pow]

end Ball

/-- **Powers of the ball constraint**: from `B - ‖x‖² ≥ 0`, `c^|β| - x^(2β) ≥ 0` for
`c = |B| + 1`, in degree `2 |β|`, with one hypothesis in each term of the proof. -/
theorem derives_pow_sub_monomial_sq {σ : Type*} [Fintype σ] {A : System σ} {B : ℝ}
    (hB : C B - ∑ i, X i ^ 2 ∈ A.ineq) (β : σ →₀ ℕ) :
    Derives A (2 * β.degree) 1
      (β.degree * (|B| + 1) ^ β.degree *
        (coeffNorm1 (C B - ∑ i, X i ^ 2 : MvPolynomial σ ℝ) + 2 * (|B| + 1) + Fintype.card σ))
      (C ((|B| + 1) ^ β.degree) - monomial (2 • β) 1) := by
  have hc : (1 : ℝ) ≤ |B| + 1 := by linarith [abs_nonneg B]
  have hN : 0 ≤ coeffNorm1 (C B - ∑ i, X i ^ 2 : MvPolynomial σ ℝ) + 2 * (|B| + 1) +
      Fintype.card σ :=
    add_nonneg (add_nonneg (coeffNorm1_nonneg _) (by positivity)) (Nat.cast_nonneg _)
  have hsingle : ∀ a : σ, Derives A (2 * (Finsupp.single a (1 : ℕ)).degree) 1
      ((Finsupp.single a (1 : ℕ)).degree * (|B| + 1) ^ (Finsupp.single a (1 : ℕ)).degree *
        (coeffNorm1 (C B - ∑ i, X i ^ 2 : MvPolynomial σ ℝ) + 2 * (|B| + 1) + Fintype.card σ))
      (C ((|B| + 1) ^ (Finsupp.single a (1 : ℕ)).degree) -
        monomial (2 • Finsupp.single a (1 : ℕ)) 1) := by
    intro a
    simp only [Finsupp.degree_single, Finsupp.smul_single, smul_eq_mul, mul_one, pow_one,
      Nat.cast_one, one_mul, ← X_pow_eq_monomial]
    exact (Ball.derives_C_sub_X_sq hB a).mono_size (le_mul_of_one_le_left hN hc)
  induction β using Finsupp.induction_linear with
  | zero => exact Ball.derives_zero
  | add f g hf hg => exact Ball.derives_add hc hN hf hg
  | single a b =>
    induction b with
    | zero => rw [Finsupp.single_zero]; exact Ball.derives_zero
    | succ b ih => rw [Finsupp.single_add]; exact Ball.derives_add hc hN ih (hsingle a)

variable {x : Input × ℕ}

/-- **The slack of the block `∅`**: the ball constraint of a valid problem proves
`ε - μ ∑_β x^(2β) ≥ 0` in degree `ℓ`, with one hypothesis in each term, and size `2 ε`. -/
theorem derives_eps_sub_mu_sqSum (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2)
    (hε : 0 < x.1.2.2) :
    Derives x.1.1.system x.1.1.degree 1 (2 * x.1.2.2)
      (C (x.1.2.2 : ℝ) - C (mu x : ℝ) * sqSum x) := by
  obtain ⟨B, hB⟩ := hP.ball
  obtain ⟨f, hf, hfB⟩ := List.mem_map.1 hB
  have hZ : (encProblem x.1.1).length ≤ Core.sizeZ x.1 x.2 :=
    lenP_le_Zof (P := x.1.1) (η := x.1.2.1) (γ := x.1.2.2) (L := x.2)
  have hLZ : x.2 + 4 ≤ Core.sizeZ x.1 x.2 :=
    budget_le_Zof (P := x.1.1) (η := x.1.2.1) (γ := x.1.2.2) (L := x.2)
  have hb : coeffNorm1 (C B - ∑ i, X i ^ 2 : MvPolynomial (Fin x.1.1.numVars) ℝ) ≤
      2 ^ Core.sizeZ x.1 x.2 := by
    rw [← hfB]
    exact (coeffNorm1_toPoly_le _ f).trans ((rawNorm1_le f).trans
      (two_pow_le ((length_encRaw_le_of_mem hf).trans hZ)))
  have hBb : |B| ≤ coeffNorm1 (C B - ∑ i, X i ^ 2 : MvPolynomial (Fin x.1.1.numVars) ℝ) := by
    have h0 : (C B - ∑ i, X i ^ 2 : MvPolynomial (Fin x.1.1.numVars) ℝ).coeff 0 = B := by
      simp [coeff_X_pow, @eq_comm _ (0 : Fin x.1.1.numVars →₀ ℕ)]
    have := abs_coeff_le_coeffNorm1 (C B - ∑ i, X i ^ 2 : MvPolynomial (Fin x.1.1.numVars) ℝ) 0
    rwa [h0] at this
  have hmu : (mu x : ℝ) = (x.1.2.2 : ℝ) / 2 ^ (4 * Core.sizeZ x.1 x.2 ^ 2) := by
    rw [mu]; push_cast; rfl
  have hμ : 0 ≤ (mu x : ℝ) := by
    rw [hmu]; exact div_nonneg (by exact_mod_cast hε.le) (by positivity)
  have hsq : sqSum x = (((ms x []).map (Mono.toFinsupp x.1.1.numVars)).map
      fun β => monomial (2 • β) (1 : ℝ)).sum := by
    simp only [sqSum, List.map_map, Function.comp_def, Ball.monomialOf_sq]
  rw [hsq]
  refine Ball.derives_C_sub_C_mul_sum (by linarith [abs_nonneg B])
    (add_nonneg (add_nonneg (coeffNorm1_nonneg _) (by positivity)) (Nat.cast_nonneg _))
    (derives_pow_sub_monomial_sq hB) _ (D := x.1.1.degree / 2) ?_ (Nat.mul_div_le _ _) hμ ?_
  · intro β hβ
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hβ
    rw [ms_nil hP hL] at he
    obtain ⟨hlen, hsum⟩ := Mono.mem_all.1 he
    rw [Mono.degree_toFinsupp hlen]
    exact hsum
  · have hK : ((ms x []).map (Mono.toFinsupp x.1.1.numVars)).length ≤
        (x.1.1.numVars + 1) ^ (x.1.1.degree / 2) := by
      rw [List.length_map, ms_nil hP hL]
      exact Mono.length_all_le _ _
    have hW := Ball.bound_le ((numVars_le_length hP).trans hZ)
      (by have := hL.enough.deg; omega) hK (coeffNorm1_nonneg _) hb (hBb.trans hb)
    rw [Fintype.card_fin]
    calc _ ≤ (mu x : ℝ) * 2 ^ (4 * Core.sizeZ x.1 x.2 ^ 2) := mul_le_mul_of_nonneg_left hW hμ
      _ = x.1.2.2 := by rw [hmu]; field_simp

end SoS.Solver.Prover
