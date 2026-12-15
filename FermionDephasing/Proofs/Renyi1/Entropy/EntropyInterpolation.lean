import FermionDephasing.Proofs.Renyi1.Entropy.EntropyMoment
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.LinearAlgebra.Lagrange

/-! Polynomial representations of the single-probe exponential factors.
Interpolation on the spectra and their negatives makes the partial-transpose
calculation finite for arbitrary Hermitian probes. -/

open scoped Matrix Matrix.Norms.L2Operator
open Matrix
namespace FermionDephasing.Proofs
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem polynomial_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (K : Finset ℕ) (a : ℕ → ℂ) :
    (∑ k ∈ K, a k • A^k) = cfc (fun z : ℂ => ∑ k ∈ K, a k * z^k) A := by
  have hf : (∑ k ∈ K, fun z : ℂ => a k * z^k) = fun z => ∑ k ∈ K, a k * z^k := by
    ext z
    simp
  rw [← hf, cfc_sum (fun k (z : ℂ) => a k * z^k) A K (fun _ _ => by fun_prop)]
  apply Finset.sum_congr rfl
  intro k _
  rw [cfc_const_mul (a k) (fun z : ℂ => z^k) A (by fun_prop), cfc_pow_id A k hA.isSelfAdjoint.isStarNormal]

private theorem phase_coefficient (k : ℕ) :
    Complex.I^(k%2) =
      (1 + Complex.I)/2 + (1 - Complex.I)/2 * (-1)^k := by
  rw [neg_one_pow_eq_pow_mod_two (R := ℂ)]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> ring

private theorem phase_exponential (x : ℝ) :
    (1 + Complex.I)/2 * (Real.exp x : ℂ) + (1 - Complex.I)/2 * (Real.exp (-x) : ℂ) =
      (⟨Real.cosh x, Real.sinh x⟩ : ℂ) := by
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    linarith only [Real.cosh_add_sinh x, Real.cosh_sub_sinh x]

/-- A single real polynomial represents the positive and negative exponentials
and their even/odd combination for every probe in a finite family. -/
theorem replica_moment_interpolation (s : ℝ) (L : List (Matrix n n ℂ))
    (hh : ∀ A ∈ L, A.IsHermitian) :
    ∃ (K : Finset ℕ) (c : ℕ → ℝ), ∀ A ∈ L,
      (∑ k ∈ K, (c k : ℂ) • A^k) = NormedSpace.exp (s • A) ∧
      (∑ k ∈ K, ((-1 : ℂ)^k * c k) • A^k) = NormedSpace.exp ((-s) • A) ∧
      (∑ k ∈ K, (Complex.I^(k%2) * c k) • A^k) = cfc (entropyMomentSymbol s) A := by
  classical
  let eig (A : Matrix n n ℂ) : Finset ℝ :=
    if h : A.IsHermitian then Finset.univ.image h.eigenvalues else ∅
  let vals := L.toFinset.biUnion eig
  let nodes := vals ∪ vals.image Neg.neg
  let p := Lagrange.interpolate nodes id (fun x : ℝ => Real.exp (s*x))
  let K := Finset.range (p.natDegree + 1)
  have hp (x : ℝ) (hx : x ∈ nodes) :
      (∑ k ∈ K, (p.coeff k : ℂ)*(x : ℂ)^k) = (Real.exp (s*x) : ℂ) := by
    have he : p.eval x = Real.exp (s*x) :=
      Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) hx
    rw [Polynomial.eval_eq_sum_range] at he
    exact_mod_cast he
  refine ⟨K, p.coeff, ?_⟩
  intro A hA
  have herm := hh A hA
  have spectral {z : ℂ} (hz : z ∈ spectrum ℂ A) :
      ∃ x : ℝ, (x : ℂ) = z ∧ x ∈ nodes ∧ -x ∈ nodes := by
    obtain ⟨x, ⟨i, rfl⟩, rfl⟩ := herm.spectrum_eq_image_range ▸ hz
    let y := herm.eigenvalues i
    have hy : y ∈ vals := Finset.mem_biUnion.mpr ⟨A, List.mem_toFinset.mpr hA, by
      simp [eig, herm, y]⟩
    exact ⟨y, rfl, Finset.mem_union_left _ hy,
      Finset.mem_union_right _ (Finset.mem_image_of_mem Neg.neg hy)⟩
  have neg_eval (x : ℝ) (hx : -x ∈ nodes) :
      (∑ k ∈ K, ((-1 : ℂ)^k * p.coeff k)*(x : ℂ)^k) = (Real.exp (-s*x) : ℂ) := by
    convert hp (-x) hx using 1
    · push_cast
      apply Finset.sum_congr rfl
      intro k _
      rw [show -(x:ℂ) = -1*(x:ℂ) by ring, mul_pow]
      ring
    · congr 2
      ring
  have exp_cfc (t : ℝ) :
      NormedSpace.exp (t • A) = cfc (fun z : ℂ => Complex.exp ((t:ℂ)*z)) A := by
    have he : t • A = (t : ℂ) • A := by ext i j; simp [Complex.real_smul]
    rw [← CFC.complex_exp_eq_normedSpace_exp (herm.smul (IsSelfAdjoint.all t)).isSelfAdjoint.isStarNormal,
      he, ← cfc_comp_const_mul (t : ℂ) Complex.exp A (by fun_prop) herm.isSelfAdjoint.isStarNormal]
  constructor
  · rw [polynomial_cfc herm, exp_cfc]
    apply cfc_congr
    intro z hz
    obtain ⟨x, rfl, hx, _⟩ := spectral hz
    simpa only [Complex.ofReal_exp, Complex.ofReal_mul] using hp x hx
  constructor
  · rw [polynomial_cfc herm, exp_cfc]
    apply cfc_congr
    intro z hz
    obtain ⟨x, rfl, _, hx⟩ := spectral hz
    simpa only [Complex.ofReal_exp, Complex.ofReal_mul] using neg_eval x hx
  · rw [polynomial_cfc herm]
    apply cfc_congr
    intro z hz
    obtain ⟨x, rfl, hx, hneg⟩ := spectral hz
    calc
      _ = ∑ k ∈ K, ((1+Complex.I)/2 * ((p.coeff k:ℂ)*(x:ℂ)^k) +
        (1-Complex.I)/2 * (((-1:ℂ)^k * p.coeff k)*(x:ℂ)^k)) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [phase_coefficient]
          ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp x hx, neg_eval x hneg,
          neg_mul, phase_exponential]
        rfl

end
end FermionDephasing.Proofs
