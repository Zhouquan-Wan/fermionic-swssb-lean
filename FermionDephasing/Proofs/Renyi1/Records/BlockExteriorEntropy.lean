import FermionDephasing.Proofs.Renyi1.Records.BlockMixedPhysical
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import FermionDephasing.Proofs.Renyi1.RowL4

/-! Homogeneous form of the mixed record row and averaging over a common
projection on the exterior registers. -/

noncomputable section
open Matrix FermionDephasing.Proofs
open _root_.Renyi1 (rowL4 rowL4_smul rowL4_mono rowL4_sum_le rowL4_fourth rowL4_nonneg)
open scoped Matrix MatrixOrder ComplexOrder

namespace FermionDephasing.Proofs.Renyi1
variable {n a : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
variable {M : ℕ} {β : Fin M → Type} [∀ k, Fintype (β k)] [∀ k, DecidableEq (β k)]

namespace BlockRecords

/-- Unnormalized physical fidelity of a channel transition, represented by
the trace norm of its reference-and-record purification sandwich. -/
def recordedFidelity (R : BlockRecords (Fin M) β) (q : (k : Fin M) → n → β k)
    (L : List (Fin M)) (W : Matrix (R.Space []) n ℂ) (A : Matrix n n ℂ) :=
  let P := R.purification q W L
  rectangularTraceNorm (P * A * Pᴴ)

theorem recordedFidelity_eq (R : BlockRecords (Fin M) β) (q : (k : Fin M) → n → β k)
    (L : List (Fin M)) (W : Matrix (R.Space []) n ℂ) (A : Matrix n n ℂ) :
    let P := R.purification q W L
    R.recordedFidelity q L W A = rectangularTraceNorm (CFC.sqrt (Pᴴ * P) * A * CFC.sqrt (Pᴴ * P)) :=
  (_root_.Renyi1.purification_traceNorm _ _).symm

/-- Purification amplitudes are linear before taking their Gram matrix. -/
theorem purification_real_smul (R : BlockRecords (Fin M) β) (q : (k : Fin M) → n → β k)
    (t : ℝ) (W : Matrix (R.Space []) n ℂ) (L : List (Fin M)) :
    R.purification q (t • W) L = t • R.purification q W L := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    simp only [purification, ih, appendRecord, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum]

theorem recordedFidelity_real_smul (R : BlockRecords (Fin M) β) (q : (k : Fin M) → n → β k)
    (t : ℝ) (W : Matrix (R.Space []) n ℂ) (L : List (Fin M)) (A : Matrix n n ℂ) :
    R.recordedFidelity q L (t • W) A = t^2 * R.recordedFidelity q L W A := by
  simp only [recordedFidelity, purification_real_smul, conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  have cast (B : Matrix (R.Space L) (R.Space L) ℂ) : t^2 • B = ((t^2 : ℝ) : ℂ) • B := by
    ext; simp [Complex.real_smul]
  rw [cast, rectangularTraceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

/-- A normalized entropy-dependent fidelity row bound applies with a factor
of the branch mass on any exterior projection, including null projections. -/
theorem mixedRecordRow_homogeneous (R : BlockRecords (Fin M) β) (q : (k : Fin M) → n → β k)
    (A : Fin M → Matrix n n ℂ) (J : Finset (Fin M)) (B : ℝ → ℝ)
    (bound : ∀ W : Matrix (R.Space []) n ℂ, inputMass W = 1 →
      rowL4 J (fun j => R.recordedFidelity q J.toList W (A j)) ≤ B (inputEntropy W))
    (U : Matrix (R.Space []) n ℂ) :
    rowL4 J (fun j => R.recordedFidelity q J.toList U (A j)) ≤ inputMass U * B (inputEntropy U) := by
  by_cases h : inputMass U = 0
  · obtain rfl := inputMass_zero U h
    have zero (j : Fin M) : R.recordedFidelity q J.toList (0 : Matrix (R.Space []) n ℂ) (A j) = 0 := by
      simpa only [zero_smul, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
        R.recordedFidelity_real_smul q 0 (0 : Matrix (R.Space []) n ℂ) J.toList (A j)
    simp [rowL4, zero, inputMass]
  have hm : 0 < inputMass U := (inputMass_nonneg U).lt_of_ne (Ne.symm h)
  let t : ℝ := (√(inputMass U))⁻¹
  have ht : t^2 = (inputMass U)⁻¹ := by simp [t, inv_pow, Real.sq_sqrt hm.le]
  let V := t • U
  have clean : Vᴴ * V = branchDensity U := by
    simp only [V, branchDensity, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← sq, ht]
  have nv : inputMass V = 1 := by simp only [inputMass, clean, branchDensity_trace U h, Complex.one_re]
  have rho : branchDensity V = branchDensity U := by simp only [branchDensity, nv, inv_one, one_smul, clean]
  have hv : inputEntropy V = inputEntropy U := vonNeumannEntropy_congr rho _ _
  have hrow := bound V nv
  simp only [V, recordedFidelity_real_smul, ht, hv] at hrow
  rw [rowL4_smul _ _ _ (inv_nonneg.mpr hm.le)] at hrow
  apply (inv_mul_le_iff₀ hm).mp
  exact hrow

end BlockRecords

/-- Recombine exterior outcomes whose individual row estimates may use
different record registers and elementary transitions. The input entropy
survives the average by entropy concavity and Jensen's inequality. -/
theorem mixedExteriorRow {z ι : Type} [Fintype z] [DecidableEq z]
    (q : n → z) (W : Matrix a n ℂ) (hW : inputMass W = 1) (J : Finset ι)
    (f : ι → ℝ) (hf : ∀ j ∈ J, 0 ≤ f j) (G : z → ι → ℝ) (hG : ∀ x j, 0 ≤ G x j)
    {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (projection : ∀ j ∈ J, f j ≤ ∑ x, G x j)
    (branches : ∀ x, rowL4 J (G x) ≤ inputMass (W * labelProj q x) *
      (K * (1 + D*inputEntropy (W * labelProj q x)))^(1/4 : ℝ)) :
    ∑ j ∈ J, f j^4 ≤ K * (1 + D*inputEntropy W) := by
  let m := fun x => inputMass (W * labelProj q x)
  let B := fun x => K * (1 + D*inputEntropy (W * labelProj q x))
  have hm (x) : 0 ≤ m x := inputMass_nonneg _
  have hmass : ∑ x, m x = 1 := (inputMass_partition q W).trans hW
  have hB (x) : 0 ≤ B x := mul_nonneg hK (by linarith only [mul_nonneg hD (inputEntropy_nonneg (W * labelProj q x))])
  have avg : (∑ x, m x * B x) ≤ K * (1 + D*inputEntropy W) := calc
    _ = K * (1 + D*∑ x, m x * inputEntropy (W * labelProj q x)) := by
      simp only [B, mul_add, mul_one, Finset.sum_add_distrib]
      simp_rw [mul_left_comm (m _) K, mul_left_comm (m _) D]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hmass, one_mul]
    _ ≤ _ := by
      gcongr
      simpa only [m, hW, one_mul] using weighted_label_entropy q W
  have jensen := (Real.concaveOn_rpow (p := (1/4 : ℝ)) (by norm_num) (by norm_num)).le_map_sum
    (t := Finset.univ) (w := m) (p := B) (fun x _ => hm x) hmass (fun x _ => hB x)
  have hroot : rowL4 J f ≤ (K * (1 + D*inputEntropy W))^(1/4 : ℝ) := calc
    _ ≤ _ := rowL4_mono hf projection
    _ ≤ ∑ x, rowL4 J (G x) := rowL4_sum_le J Finset.univ G (fun x _ j _ => hG x j)
    _ ≤ ∑ x, m x * (B x)^(1/4 : ℝ) := Finset.sum_le_sum fun x _ => branches x
    _ ≤ _ := jensen.trans (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => mul_nonneg (hm x) (hB x))
      avg (by norm_num : (0:ℝ) ≤ 1/4))
  have hk := mul_nonneg hK (by linarith only [mul_nonneg hD (inputEntropy_nonneg W)] : 0 ≤ 1 + D*inputEntropy W)
  have hfourth := pow_le_pow_left₀ (rowL4_nonneg _ _) hroot 4
  rwa [rowL4_fourth, ← Real.rpow_natCast, ← Real.rpow_mul hk, show (1/4:ℝ) * (4:ℕ) = 1 by norm_num,
    Real.rpow_one] at hfourth

end FermionDephasing.Proofs.Renyi1
