import FermionDephasing.Proofs.Renyi1.Bounds.RowAndSpectrum
import FermionDephasing.Proofs.Renyi1.Local.Supports

/-! Counting overlapping supports and combining disjoint color classes to bound the spectrum. -/

open Matrix Renyi1
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs

variable {n ι κ : Type*} [Fintype n] [DecidableEq n]
variable [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq κ]

omit [Nonempty ι] in
/-- Separate the anchor and all overlapping targets, then enumerate each
remaining color by its actual cardinality. -/
private theorem sum_of_disjoint_colors (S : ι → Finset κ) (L : ℕ) (hL : 0 < L)
    (hsize : ∀ i, (S i).card ≤ L) (hcount : ∀ k, (Finset.univ.filter fun i => k ∈ S i).card ≤ L)
    (i : ι) (f : ι → ℝ) (hf : ∀ j, f j ≤ 1) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (m : ℕ), 0 < m → ∀ j : Fin m → ι, Function.Injective j → (∀ t, j t ≠ i) →
      (∀ t, Disjoint (S i) (S (j t))) →
      (∀ t u, t ≠ u → Disjoint (S (j t)) (S (j u))) → ∑ t, f (j t) ≤ K) :
    ∑ j, f j ≤ ((L^2 : ℕ):ℝ) + ((L^2 : ℕ):ℝ)*K := by
  classical
  obtain ⟨c,hc⟩ := disjointSupportColors S L hL hsize hcount
  let near := insert i (meeting S (S i))
  have hnear : near.card ≤ L^2 := by
    by_cases hs : (S i).Nonempty
    · have hi : i ∈ meeting S (S i) := (mem_meeting ..).2 (fun hd => by
          obtain ⟨k, hk⟩ := hs
          exact Finset.disjoint_left.mp hd hk hk)
      simpa only [near, Finset.insert_eq_of_mem hi, pow_two] using
        (meeting_card S _ L hcount).trans (Nat.mul_le_mul_right _ (hsize i))
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hs
      simpa [near, meeting, hempty] using (show 1 ≤ L^2 from Nat.succ_le_of_lt (by positivity))
  have hn : ∑ j ∈ near, f j ≤ ((L^2 : ℕ):ℝ) := calc
    _ ≤ ∑ _j ∈ near, (1:ℝ) := Finset.sum_le_sum fun j _ => hf j
    _ ≤ _ := by simpa using (Nat.cast_le.mpr hnear : (near.card:ℝ) ≤ _)
  have hclass (k : Fin (L^2)) : ∑ j ∈ nearᶜ.filter (fun j => c j = k), f j ≤ K := by
    let t := nearᶜ.filter (fun j => c j = k)
    by_cases ht : 0 < t.card
    · let e := t.equivFin
      let j := fun u : Fin t.card => (e.symm u).val
      have hij : Function.Injective j := Subtype.val_injective.comp e.symm.injective
      have hj (u : Fin t.card) : j u ∉ near ∧ c (j u) = k := by
        simpa only [t, Finset.mem_filter, Finset.mem_compl, j] using (e.symm u).property
      have hrow := h _ ht j hij (fun u he => (hj u).1 (he ▸ Finset.mem_insert_self _ _))
        (fun u => by
          by_contra hbad
          exact (hj u).1 (Finset.mem_insert_of_mem ((mem_meeting _ _ _).2 hbad)))
        (fun u v huv => hc _ _ (hij.ne huv) ((hj u).2.trans (hj v).2.symm))
      have heq : (∑ u, f (j u)) = ∑ v : t, f v.val := e.symm.sum_comp (fun v : t => f v.val)
      rw [heq, Finset.sum_coe_sort] at hrow
      exact hrow
    · have hz : t = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos ht)
      change ∑ j ∈ t, f j ≤ K
      simpa [hz] using hK
  rw [← Finset.sum_add_sum_compl near f]
  apply add_le_add hn
  calc
    _ = ∑ k, ∑ j ∈ nearᶜ.filter (fun j => c j = k), f j :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f).symm
    _ ≤ ∑ _k : Fin (L^2), K := Finset.sum_le_sum fun k _ => hclass k
    _ = _ := by simp

/-- A nonnegative symmetric matrix is bounded spectrally by any uniform bound
on its complete row sums. -/
private theorem largestEigenvalue_le_rows (F : Matrix ι ι ℝ) (hF : F.IsHermitian)
    (hp : ∀ i j, 0 ≤ F i j) {R : ℝ} (hr : ∀ i, ∑ j, F i j ≤ R) : largestEigenvalue hF ≤ R := by
  apply Finset.sup'_le
  intro j _
  have heig : Module.End.HasEigenvalue F.toLin' (hF.eigenvalues j) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
    exact hF.eigenvalues_mem_spectrum_real j
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, Real.dist_eq] at hi
  simp only [Real.norm_eq_abs, abs_of_nonneg (hp _ _)] at hi
  have h := Finset.sum_erase_add Finset.univ (F i) (Finset.mem_univ i)
  linarith [(abs_le.mp hi).2, hr i]

/-- The full fourth moment of each row and the normalized largest eigenvalue
are bounded in terms of the input entropy with a common constant. -/
def EntropyRenyiOneBounds (ρ : Matrix n n ℂ) (O : ι → Matrix n n ℂ) (S C : ℝ) : Prop :=
  let P₁ := renyiOneMatrix ρ O
  let F := fidelityMatrix ρ O
  let M : ℝ := Fintype.card ι
  (∀ i, (∑ j, P₁ i j ^ 4) ≤ ∑ j, F i j ^ 4 ∧
        (∑ j, F i j ^ 4) ≤ C * (1 + Real.sqrt M * S)) ∧
  largestEigenvalue (renyiOneMatrix_psd ρ O).isHermitian / M ≤
    largestEigenvalue (fidelityMatrix_hermitian ρ O) / M ∧
  largestEigenvalue (fidelityMatrix_hermitian ρ O) / M ≤
    C^(1/4 : ℝ) * (1/M + S/Real.sqrt M)^(1/4 : ℝ)

/-- Vanishing probes satisfy the row and spectral bounds with any nonnegative constant. -/
theorem entropyBounds_zero (ρ : Matrix n n ℂ) (O : ι → Matrix n n ℂ)
    (hzero : ∀ i, O i = 0) (S C : ℝ) (hS : 0 ≤ S) (hC : 0 ≤ C) :
    EntropyRenyiOneBounds ρ O S C := by
  have hF : fidelityMatrix ρ O = 0 := by ext i j; simp [fidelityMatrix, hzero, rectangularTraceNorm_zero]
  have hP : renyiOneMatrix ρ O = 0 := by ext i j; simp [renyiOneMatrix, hzero, hoppingTrace]
  unfold EntropyRenyiOneBounds
  simp only [hP, hF, Matrix.zero_apply, zero_pow (by decide : 4 ≠ 0), Finset.sum_const_zero]
  have hspec : largestEigenvalue (Matrix.isHermitian_zero : (0 : Matrix ι ι ℝ).IsHermitian) ≤ 0 :=
    largestEigenvalue_le_rows 0 _ (by simp) (by simp)
  refine ⟨fun i => ⟨le_rfl, by positivity⟩, le_rfl, ?_⟩
  apply le_trans (div_nonpos_of_nonpos_of_nonneg hspec (Nat.cast_nonneg (Fintype.card ι)))
  positivity

private theorem normalize_fourth (m C S : ℝ) (hm : 0 < m) (hC : 0 ≤ C) (hS : 0 ≤ S) :
    m^(3/4 : ℝ) * (C*(1+Real.sqrt m*S))^(1/4 : ℝ)/m =
    C^(1/4 : ℝ) * (1/m+S/Real.sqrt m)^(1/4 : ℝ) := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have he : 1/m + S/Real.sqrt m = (1+Real.sqrt m*S)/m := by
    field_simp
    linear_combination -S * Real.sq_sqrt hm.le
  rw [he, Real.div_rpow (by positivity) hm.le, Real.mul_rpow hC (by positivity)]
  have hpow : m^(3/4 : ℝ)*m^(1/4 : ℝ) = m := by rw [← Real.rpow_add hm]; norm_num
  rw [← mul_div_assoc]
  apply (div_eq_div_iff hm.ne' (Real.rpow_pos_of_pos hm _).ne').2
  linear_combination (C^(1/4 : ℝ)*(1+Real.sqrt m*S)^(1/4 : ℝ))*hpow

theorem entropyBounds_of_disjoint_colors (S : ι → Finset κ) (L : ℕ)
    (hsize : ∀ i, (S i).card ≤ L) (hcount : ∀ k, (Finset.univ.filter fun i => k ∈ S i).card ≤ L)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (O : ι → Matrix n n ℂ) (hO : ∀ i, ‖O i‖ ≤ 1) (hzero : L = 0 → ∀ i, O i = 0)
    (E K : ℝ) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (h : ∀ (i : ι) (m : ℕ), 0 < m → ∀ j : Fin m → ι, Function.Injective j → (∀ t, j t ≠ i) →
      (∀ t, Disjoint (S i) (S (j t))) → (∀ t u, t ≠ u → Disjoint (S (j t)) (S (j u))) →
      ∑ t, fidelityMatrix ρ O i (j t)^4 ≤ K*(1+Real.sqrt m*E)) :
    EntropyRenyiOneBounds ρ O E (((L^2 : ℕ):ℝ)*(1+K)) := by
  let m : ℝ := Fintype.card ι
  let N : ℝ := (L^2 : ℕ)
  let C := N*(1+K)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hC : 0 ≤ C := by dsimp [C,N]; positivity
  by_cases hL : L = 0
  · exact entropyBounds_zero ρ O (hzero hL) E C hE hC
  have hrow (i : ι) : (∑ j, fidelityMatrix ρ O i j^4) ≤ C*(1+Real.sqrt m*E) := by
    have hnear j : fidelityMatrix ρ O i j ^ 4 ≤ 1 := by
      simpa only [fidelityMatrix, one_pow] using pow_le_pow_left₀ (rectangularTraceNorm_nonneg _)
        (correlatorComparison hρ ht _ (transition_contraction O hO i j)).2.2 4
    apply (sum_of_disjoint_colors S L (Nat.pos_of_ne_zero hL) hsize hcount i _ hnear
      (K*(1+Real.sqrt m*E)) (by positivity) ?_).trans
    · change N + N*(K*(1+Real.sqrt m*E)) ≤ N*(1+K)*(1+Real.sqrt m*E)
      have hN : 0 ≤ N := Nat.cast_nonneg _
      nlinarith only [mul_nonneg hN (mul_nonneg (Real.sqrt_nonneg m) hE)]
    · intro k hk j hj hji ha hpair
      have hk' : (k:ℝ) ≤ m := by
        dsimp only [m]
        exact_mod_cast (show k ≤ Fintype.card ι by simpa using Fintype.card_le_of_injective j hj)
      exact (h i k hk j hj hji ha hpair).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt hk') hE) 1) hK)
  refine ⟨fun i => ⟨?_, hrow i⟩, div_le_div_of_nonneg_right ?_ hm.le, ?_⟩
  · exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀
      (hoppingTrace_nonneg (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)) _)
      (hoppingTrace_le_norm _ _ (transition_contraction O hO i j)) 4
  · exact largestEigenvalue_mono_entries _ _ (fun _ _ => hoppingTrace_nonneg
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)) _) (fun i j =>
      hoppingTrace_le_norm _ _ (transition_contraction O hO i j))
  · have hsum (i : ι) : (∑ j, fidelityMatrix ρ O i j) ≤
        m^(3/4 : ℝ) * (C*(1+Real.sqrt m*E))^(1/4 : ℝ) := by
      have hholder := sum_le_card_three_quarters Finset.univ (fidelityMatrix ρ O i)
        (fun _ _ => rectangularTraceNorm_nonneg _)
      simp only [Finset.card_univ] at hholder
      exact hholder.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) (hrow i) (by norm_num))
        (by positivity))
    exact (div_le_div_of_nonneg_right (largestEigenvalue_le_rows _ (fidelityMatrix_hermitian ρ O)
      (fun _ _ => rectangularTraceNorm_nonneg _) hsum) hm.le).trans_eq (normalize_fourth m C E hm hC hE)

end FermionDephasing.Proofs
