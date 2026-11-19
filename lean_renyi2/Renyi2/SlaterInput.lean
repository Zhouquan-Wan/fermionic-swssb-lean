import Renyi2.SlaterGap

/-! Slater inputs built by applying distinct orthonormal creation modes to vacuum. -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder
namespace Renyi2.Slater

variable {V : ℕ}

def fockVacuum : Config V → ℂ := fun X => if X = ∅ then 1 else 0

/-- Columns of `B` parameterize annihilation modes, so their conjugated
coefficients parameterize the corresponding creation modes. -/
def orbitalSlater (B : Matrix (Fin V) (Fin V) ℂ) :
    List (Fin V) → Config V → ℂ
  | [] => fockVacuum
  | i :: l => (annMode (B.col i))ᴴ *ᵥ orbitalSlater B l

private theorem orbital_mixed (B : Matrix (Fin V) (Fin V) ℂ) (hB : Bᴴ * B = 1) (i j : Fin V) :
    annMode (B.col i) * (annMode (B.col j))ᴴ + (annMode (B.col j))ᴴ * annMode (B.col i)
      = if j=i then 1 else 0 := by
  simp only [annMode, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ k, ∑ l, (star (B k j) * B l i) •
        (annih l * (annih k)ᴴ + (annih k)ᴴ * annih l) := by
      simp only [smul_add, mul_comm, Matrix.col_apply]
    _ = _ := by
      simp only [mixedCAR, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_smul]
      have h := congrFun (congrFun hB j) i
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      simp only [Matrix.conjTranspose_apply] at h
      rw [h]
      split <;> simp

private theorem mode_anti (u v : Fin V → ℂ) :
    annMode u * annMode v + annMode v * annMode u = 0 := by
  simp only [annMode, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Finset.smul_sum, smul_smul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  simpa only [smul_add, smul_zero, mul_comm] using congrArg ((v i * u j) • ·) (annihCAR j i)

private theorem orbital_creator_anti (B : Matrix (Fin V) (Fin V) ℂ) (i j : Fin V) :
    (annMode (B.col i))ᴴ * (annMode (B.col j))ᴴ + (annMode (B.col j))ᴴ * (annMode (B.col i))ᴴ
      = 0 := by
  simpa using congrArg Matrix.conjTranspose (mode_anti (B.col j) (B.col i))

private theorem vacuum_annih (u : Fin V → ℂ) : annMode u *ᵥ fockVacuum = 0 := by
  have hv (i : Fin V) : annih i *ᵥ fockVacuum = 0 := by
    rw [annih_mulVec]
    funext X
    simp [lower, fockVacuum]
  simp [annMode, Matrix.sum_mulVec, Matrix.smul_mulVec, hv]

private theorem occupation_modes (B : Matrix (Fin V) (Fin V) ℂ) (hB : Bᴴ * B = 1)
    (l : List (Fin V)) (hl : l.Nodup) :
    mass (orbitalSlater B l) = 1 ∧
      (∀ i ∈ l, (annMode (B.col i))ᴴ *ᵥ orbitalSlater B l = 0) ∧
      (∀ i ∉ l, annMode (B.col i) *ᵥ orbitalSlater B l = 0) := by
  induction l with
  | nil => simp [orbitalSlater, mass, fockVacuum, vacuum_annih]
  | cons j l ih =>
    obtain ⟨hnew, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hn, ho, he⟩ := ih hl
    let ψ := orbitalSlater B l
    have hac (i : Fin V) := congrArg (fun M : Matrix (Config V) (Config V) ℂ => M *ᵥ ψ)
      (orbital_creator_anti B i j)
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec] at hac
    have hmass : mass (B.col j) = 1 := by
      have h := congrFun (congrFun hB j) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
      exact_mod_cast (real_mass_dot (B.col j)).trans h
    refine ⟨?_, ?_, ?_⟩
    · have hc := mode_mass_car (B.col j) ψ
      rw [he j hnew, show mass (0 : Config V → ℂ) = 0 by simp [mass], hmass, hn] at hc
      simpa [orbitalSlater] using hc
    · intro i hi
      rcases List.mem_cons.mp hi with hij | hi
      · subst i
        have h := hac j
        funext X
        exact add_self_eq_zero.mp (congrFun h X)
      · have h := hac i
        rw [ho i hi, Matrix.mulVec_zero, add_zero] at h
        exact h
    · intro i hi
      have hij : j ≠ i := fun h => hi (by simp [h])
      have hx := congrArg (fun M : Matrix (Config V) (Config V) ℂ => M *ᵥ ψ)
        (orbital_mixed B hB i j)
      have hz : annMode (B.col i) *ᵥ ψ = 0 := he i (fun h => hi (List.mem_cons_of_mem _ h))
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ite_eq_right hij, Matrix.zero_mulVec,
        hz, Matrix.mulVec_zero, add_zero] at hx
      exact hx

/-- A finite Slater built from a list of occupied modes in an orthonormal orbital
basis is normalized and has an idempotent one-body matrix. -/
theorem orbitalSlater_input (B : Matrix (Fin V) (Fin V) ℂ) (hB : Bᴴ * B = 1)
    (l : List (Fin V)) (hl : l.Nodup) :
    let ψ := orbitalSlater B l
    mass ψ = 1 ∧ oneBody ψ * oneBody ψ = oneBody ψ := by
  let ψ := orbitalSlater B l
  let P := oneBody ψ
  obtain ⟨hn, ho, he⟩ := occupation_modes B hB l hl
  refine ⟨hn, ?_⟩
  have hfix (i : Fin V) : P *ᵥ (P *ᵥ B.col i) = P *ᵥ B.col i := by
    let u := B.col i
    have hm := mode_mass_oneBody u ψ
    by_cases hi : i ∈ l
    · have hc := mode_mass_car u ψ
      rw [ho i hi, show mass (0 : Config V → ℂ) = 0 by simp [mass], zero_add, hn, mul_one] at hc
      have hq : star u ⬝ᵥ ((1-P) *ᵥ u) = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← hm, hc, real_mass_dot, sub_self]
      have h := (one_sub_oneBody_psd ψ hn).dotProduct_mulVec_zero_iff.mp hq
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
      simp only [show P *ᵥ B.col i = B.col i from h.symm]
    · rw [he i hi, show mass (0 : Config V → ℂ) = 0 by simp [mass], Complex.ofReal_zero] at hm
      have h := (oneBody_psd ψ).dotProduct_mulVec_zero_iff.mp hm.symm
      rw [show P *ᵥ B.col i = 0 from h, Matrix.mulVec_zero]
  have hPB : (P * P) * B = P * B := by
    ext i j
    have h := congrFun (hfix j) i
    rw [Matrix.mulVec_mulVec] at h
    exact h
  have hBB : B * Bᴴ = 1 := mul_eq_one_comm.mp hB
  simpa only [Matrix.mul_assoc, hBB, Matrix.mul_one] using congrArg (· * Bᴴ) hPB

end Renyi2.Slater
