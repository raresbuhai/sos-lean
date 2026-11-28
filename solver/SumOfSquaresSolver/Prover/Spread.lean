module

public import SumOfSquaresSolver.Prover.Defs

/-!
# Spreading a residual over a Gram matrix

The output turns the solver's approximate identity into an exact one by adding to the Gram matrix
of the block `∅` the matrix `μ I + E`, where `E` spreads the residual `e`: its entry `(a, b)` is the
coefficient of `x^(m_a + m_b)` in `e`, divided by the number of pairs with that sum
(`SoS.Solver.Prover.spread`).

* `SoS.Solver.Prover.sum_spread`: the Gram polynomial of `E` is `∑_γ e_γ x^γ` over the sums `γ` of
  pairs, which is `e` when every monomial of `e` is such a sum.
* `SoS.Solver.Prover.sum_abs_spread_le`: every row of `E` has `∑_b |E a b| ≤ ∑_γ |e_γ|`, since
  `b ↦ m_a + m_b` is injective.
* `SoS.Solver.Prover.posSemidef_smul_one_add`: a symmetric matrix `E` with `∑_b |E a b| ≤ μ` for
  every row has `μ I + E ⪰ 0`, as `vᵀ E v ≥ -∑_{a,b} |E a b| (v_a² + v_b²) / 2 ≥ -μ ‖v‖²`.
-/

@[expose] public section

namespace SoS.Solver.Prover

open MvPolynomial Matrix SoS.Solver.Poly

variable {n : ℕ} {ms : List (List ℕ)}

/-! ### Counting the pairs with a given sum -/

private theorem count_map_eq_sum (l : List (List ℕ)) (g : List ℕ → List ℕ) (c : List ℕ) :
    (l.map g).count c = (l.map fun b => if g b = c then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.count_cons, ih, add_comm]

/-- The number of pairs `(a, b)` with `m_a + m_b = c`. -/
private theorem count_pairSums (c : List ℕ) :
    (pairSums n ms).count c =
      ∑ a : Fin ms.length, ∑ b : Fin ms.length, if addE n ms[a] ms[b] = c then 1 else 0 := by
  rw [pairSums, List.count_flatMap, ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Function.comp_apply, count_map_eq_sum, ← Fin.sum_univ_fun_getElem]
  rfl

private theorem mem_pairSums (a b : Fin ms.length) : addE n ms[a] ms[b] ∈ pairSums n ms :=
  List.mem_flatMap.2 ⟨ms[a], List.getElem_mem _, List.mem_map.2 ⟨ms[b], List.getElem_mem _, rfl⟩⟩

/-- A double sum, grouped by the values `c` of `g`, over a set `T` that contains them. -/
private theorem sum_fiber {β M : Type*} [DecidableEq β] [AddCommMonoid M] {k : ℕ}
    (g : Fin k → Fin k → β) {T : Finset β} (hT : ∀ a b, g a b ∈ T) (f : β → M) :
    ∑ a, ∑ b, f (g a b) = ∑ c ∈ T, (∑ a, ∑ b, if g a b = c then 1 else 0 : ℕ) • f c := by
  calc ∑ a, ∑ b, f (g a b) = ∑ a, ∑ b, ∑ c ∈ T, if g a b = c then f c else 0 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [Finset.sum_ite_eq, ite_eq_left (hT a b)]
    _ = ∑ c ∈ T, ∑ a, ∑ b, if g a b = c then f c else 0 :=
        (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => by
        simp only [Finset.sum_smul, ite_smul, one_smul, zero_smul]

/-- `b ↦ m + b` is injective on the exponent vectors of length `n`. -/
private theorem addE_right_injective {u v v' : List ℕ} (hv : v.length = n) (hv' : v'.length = n)
    (h : addE n u v = addE n u v') : v = v' := by
  refine List.ext_getElem (hv.trans hv'.symm) fun i hi hi' => ?_
  have hin : i < n := hv ▸ hi
  have h1 := congrArg (fun l : List ℕ => l.getD i 0) h
  simpa [addE, List.getD_eq_getElem?_getD, hin, hi, hi'] using h1

/-! ### The spread -/

/-- **The Gram polynomial of the spread**: spreading `e γ` evenly over the pairs `(a, b)` with
`m_a + m_b = γ` gives `∑_γ e γ x^γ` over the sums `γ` of pairs. -/
theorem sum_spread (e : List ℕ → ℝ) :
    ∑ a : Fin ms.length, ∑ b : Fin ms.length,
      C (e (addE n ms[a] ms[b]) / ((pairSums n ms).count (addE n ms[a] ms[b]) : ℝ)) *
        monomial (Mono.toFinsupp n (addE n ms[a] ms[b])) 1 =
      ∑ γ ∈ (pairSums n ms).toFinset, C (e γ) * monomial (Mono.toFinsupp n γ) 1 := by
  refine (sum_fiber (fun a b : Fin ms.length => addE n ms[a] ms[b])
    (fun a b => List.mem_toFinset.2 (mem_pairSums a b))
    (fun c => C (e c / ((pairSums n ms).count c : ℝ)) * monomial (Mono.toFinsupp n c) 1)).trans ?_
  refine Finset.sum_congr rfl fun c hc => ?_
  have hne : ((pairSums n ms).count c : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (List.count_pos_iff.2 (List.mem_toFinset.1 hc)).ne'
  rw [← count_pairSums, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_C_mul, ← mul_assoc, ← C_mul,
    mul_div_cancel₀ _ hne]

/-- **The rows of the spread**: `∑_b |e (m_a + m_b)| / #(m_a + m_b) ≤ ∑_γ |e γ|`, for distinct
exponent vectors of length `n`. -/
theorem sum_abs_spread_le (hnd : ms.Nodup) (hlen : ∀ m ∈ ms, m.length = n) (e : List ℕ → ℝ)
    (a : Fin ms.length) :
    ∑ b : Fin ms.length,
      |e (addE n ms[a] ms[b])| / ((pairSums n ms).count (addE n ms[a] ms[b]) : ℝ) ≤
      ∑ γ ∈ (pairSums n ms).toFinset, |e γ| := by
  have hinj : Function.Injective fun b : Fin ms.length => addE n ms[a] ms[b] := by
    intro b b' h
    have h' := addE_right_injective (hlen _ (List.getElem_mem _)) (hlen _ (List.getElem_mem _)) h
    exact Fin.ext (hnd.getElem_inj_iff.1 h')
  calc _ ≤ ∑ b : Fin ms.length, |e (addE n ms[a] ms[b])| := Finset.sum_le_sum fun b _ =>
        div_le_self (abs_nonneg _) (Nat.one_le_cast.2 (List.count_pos_iff.2 (mem_pairSums a b)))
    _ = ∑ γ ∈ Finset.univ.image fun b : Fin ms.length => addE n ms[a] ms[b], |e γ| :=
        (Finset.sum_image (f := fun γ => |e γ|) fun b _ b' _ h => hinj h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.2 fun b _ => List.mem_toFinset.2 (mem_pairSums a b))
        fun _ _ _ => abs_nonneg _

/-- **A diagonally dominant shift is positive semidefinite**: if `E` is symmetric and every row
has `∑_b |E a b| ≤ μ`, then `μ I + E` is positive semidefinite. -/
theorem posSemidef_smul_one_add {N : ℕ} {μ : ℝ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : Eᵀ = E)
    (hrow : ∀ a, ∑ b, |E a b| ≤ μ) : (μ • (1 : Matrix (Fin N) (Fin N) ℝ) + E).PosSemidef := by
  have hsym : ∀ a b, E a b = E b a := fun a b => by simpa using congrFun (congrFun hE b) a
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one, star_trivial,
      conjTranspose_eq_transpose_of_trivial, hE]
  have hrow' : ∀ b, ∑ a, |E a b| ≤ μ := fun b => by simpa only [hsym _ b] using hrow b
  have key : ∀ a b, -(E a b * (v a * v b)) ≤ (|E a b| * v a ^ 2 + |E a b| * v b ^ 2) / 2 := by
    intro a b
    have h1 : -(E a b * (v a * v b)) ≤ |E a b| * |v a * v b| := by
      rw [← abs_mul]
      exact neg_le_abs _
    have h2 : |v a * v b| ≤ (v a ^ 2 + v b ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
    calc _ ≤ |E a b| * |v a * v b| := h1
      _ ≤ |E a b| * ((v a ^ 2 + v b ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = _ := by ring
  have hA : ∑ a, ∑ b, |E a b| * v a ^ 2 ≤ μ * ∑ a, v a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow a) (sq_nonneg _)
  have hB : ∑ a, ∑ b, |E a b| * v b ^ 2 ≤ μ * ∑ a, v a ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow' b) (sq_nonneg _)
  have hq : v ⬝ᵥ (E *ᵥ v) = ∑ a, ∑ b, E a b * (v a * v b) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hvv : v ⬝ᵥ v = ∑ a, v a ^ 2 := by simp [dotProduct, sq]
  have hsum : -∑ a, ∑ b, E a b * (v a * v b) ≤ μ * ∑ a, v a ^ 2 := by
    calc -∑ a, ∑ b, E a b * (v a * v b) = ∑ a, ∑ b, -(E a b * (v a * v b)) := by
          simp only [Finset.sum_neg_distrib]
      _ ≤ ∑ a, ∑ b, (|E a b| * v a ^ 2 + |E a b| * v b ^ 2) / 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => key a b
      _ = ((∑ a, ∑ b, |E a b| * v a ^ 2) + ∑ a, ∑ b, |E a b| * v b ^ 2) / 2 := by
          simp only [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ μ * ∑ a, v a ^ 2 := by linarith
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hq, hvv]
  linarith

end SoS.Solver.Prover
