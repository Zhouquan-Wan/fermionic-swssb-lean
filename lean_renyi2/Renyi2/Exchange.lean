module

public import Renyi2.CAR
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace Renyi2

variable {V : ℕ}

abbrev TwoSector (V : ℕ) := Config V → Config V → ℂ

/-- Squared Fock-space norm in the two-sector occupation basis. -/
def psiMass (ψ : TwoSector V) : ℝ :=
  ∑ X, ∑ Y, Complex.normSq (ψ X Y)

/-- Density-density energy of a pair of occupation configurations. -/
def energy (U : Fin V → Fin V → ℝ) (X Y : Config V) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, U i j

def dressed (U : Fin V → Fin V → ℝ) (up dn : Config V → ℂ) : TwoSector V :=
  fun X Y => up X * dn Y * (Real.exp (energy U X Y) : ℂ)

/-- The Jastrow-dressed, normalized arbitrary product reference. For zero input the
formula extends by zero. Fixed-number vectors are included by extending by zero. -/
def jastrow (U : Fin V → Fin V → ℝ) (up dn : Config V → ℂ) : TwoSector V :=
  fun X Y => dressed U up dn X Y / (Real.sqrt (psiMass (dressed U up dn)) : ℂ)

theorem psiMass_nonneg (ψ : TwoSector V) : 0 ≤ psiMass ψ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem psiMass_jastrow_le_one (U : Fin V → Fin V → ℝ) (up dn : Config V → ℂ) :
    psiMass (jastrow U up dn) ≤ 1 := by
  let m := psiMass (dressed U up dn)
  have hm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (psiMass_nonneg _)
  change (∑ X, ∑ Y, Complex.normSq (dressed U up dn X Y / (Real.sqrt m : ℂ))) ≤ 1
  simp only [Complex.normSq_div, Complex.normSq_ofReal, hm]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  change m * m⁻¹ ≤ 1
  by_cases h : m = 0 <;> simp [h]

theorem companion_mass (U : Fin V → Fin V → ℝ) (up dn : Config V → ℂ) :
    psiMass (dressed U up (fun Y => star (dn Y))) = psiMass (dressed U up dn) := by
  simp [psiMass, dressed, Complex.normSq_mul]

def fockOverlap (u v : Config V → ℂ) : ℂ := ∑ X, star (u X) * v X

/-- The down-sector amplitude remaining at an up spectator configuration. -/
def upSlice (ψ : TwoSector V) (a : Fin V) (X : Config V) : Config V → ℂ :=
  fun Y => lower a (fun X' => ψ X' Y) X

def pairColumn (ψ : TwoSector V) (i : Fin V × Fin V) : TwoSector V :=
  fun X => lower i.2 (upSlice ψ i.1 X)

def particleHoleColumn (ψ : TwoSector V) (i : Fin V × Fin V) : TwoSector V :=
  fun X => raise i.2 (upSlice ψ i.1 X)

/-- Gram matrix with both occupation-space spectator indices summed. -/
def twoGram {ι : Type*} (v : ι → TwoSector V) : Matrix ι ι ℂ :=
  fun i j => ∑ X, fockOverlap (v i X) (v j X)

def pairDM (ψ : TwoSector V) := twoGram (pairColumn ψ)
def particleHoleDM (ψ : TwoSector V) := twoGram (particleHoleColumn ψ)
def upDM (ψ : TwoSector V) := twoGram (upSlice ψ)

theorem twoGram_psd {ι : Type*} [Fintype ι] (v : ι → TwoSector V) : (twoGram v).PosSemidef := by
  let C : Matrix (Config V × Config V) ι ℂ := fun p i => v i p.1 p.2
  have h : twoGram v = Cᴴ * C := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem pairDM_psd (ψ : TwoSector V) : (pairDM ψ).PosSemidef := twoGram_psd _
theorem particleHoleDM_psd (ψ : TwoSector V) : (particleHoleDM ψ).PosSemidef := twoGram_psd _
theorem upDM_psd (ψ : TwoSector V) : (upDM ψ).PosSemidef := twoGram_psd _

private theorem fockOverlap_eq (u v : Config V → ℂ) :
    fockOverlap u v = ((ket u)ᴴ * ket v) () () := rfl

private theorem ket_lower (i : Fin V) (u : Config V → ℂ) :
    ket (lower i u) = annih i * ket u := by
  ext X j
  exact (congrFun (annih_mulVec i u) X).symm

private theorem ket_raise (i : Fin V) (u : Config V → ℂ) :
    ket (raise i u) = (annih i)ᴴ * ket u := by
  ext X j
  exact (congrFun (adjoint_annih_mulVec i u) X).symm

/-- Polarized CAR on a single occupation-space slice. -/
theorem crossedCAR (b d : Fin V) (u v : Config V → ℂ) :
    fockOverlap (lower d u) (lower b v) + fockOverlap (raise b u) (raise d v) =
    if b = d then fockOverlap u v else 0 := by
  simp only [fockOverlap_eq, ket_lower, ket_raise, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have h := congrArg (fun M : Matrix (Config V) (Config V) ℂ =>
    ((ket u)ᴴ * M * ket v) () ()) (mixedCAR b d)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.mul_assoc] at h ⊢
  rw [add_comm]
  by_cases he : b = d <;> simpa [he] using h

theorem pairDM_crossedCAR (ψ : TwoSector V) (a b c d : Fin V) :
    pairDM ψ (a,d) (c,b) + particleHoleDM ψ (a,b) (c,d) =
    if b = d then upDM ψ a c else 0 := by
  simp only [pairDM, particleHoleDM, twoGram, pairColumn, particleHoleColumn,
    ← Finset.sum_add_distrib, crossedCAR]
  by_cases h : b = d <;> simp [h, upDM, twoGram]

private theorem energy_endpoint (U : Fin V → Fin V → ℝ) (X Y : Config V) (i j : Fin V)
    (hi : i ∉ X) (hj : j ∉ Y) :
    energy U (insert i X) (insert j Y) =
      energy U X Y + (∑ k ∈ Y, U i k) + (∑ k ∈ X, U k j) + U i j := by
  simp [energy, Finset.sum_insert, hi, hj, Finset.sum_add_distrib]
  ring

private theorem energy_exchange (U : Fin V → Fin V → ℝ) (X Y : Config V)
    (a b c d : Fin V) (ha : a ∉ X) (hc : c ∉ X) (hb : b ∉ Y) (hd : d ∉ Y) :
    energy U (insert a X) (insert b Y) + energy U (insert c X) (insert d Y) =
    (U a b + U c d - U a d - U c b) +
    (energy U (insert a X) (insert d Y) + energy U (insert c X) (insert b Y)) := by
  simp only [energy_endpoint, ha, hb, hc, hd, not_false_eq_true]
  ring

private theorem pairTerm_exchange (U : Fin V → Fin V → ℝ) (up dn : Config V → ℂ)
    (a b c d : Fin V) (X Y : Config V) :
    star (pairColumn (jastrow U up dn) (a,b) X Y) *
      pairColumn (jastrow U up dn) (c,d) X Y =
    (Real.exp (U a b + U c d - U a d - U c b) : ℂ) *
      (star (pairColumn (jastrow U up (fun Z => star (dn Z))) (a,d) X Y) *
      pairColumn (jastrow U up (fun Z => star (dn Z))) (c,b) X Y) := by
  by_cases ha : a ∈ X
  · by_cases hb : b ∈ Y <;> by_cases hd : d ∈ Y <;> simp [pairColumn, upSlice, lower, *]
  by_cases hc : c ∈ X
  · by_cases hb : b ∈ Y <;> by_cases hd : d ∈ Y <;> simp [pairColumn, upSlice, lower, *]
  by_cases hb : b ∈ Y
  · simp [pairColumn, upSlice, lower, hb]
  by_cases hd : d ∈ Y
  · simp [pairColumn, upSlice, lower, hd]
  have he := congrArg (fun r : ℝ => (Real.exp r : ℂ))
    (energy_exchange U X Y a b c d ha hc hb hd)
  simp only [Real.exp_add, Complex.ofReal_mul] at he
  have ofReal_star (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  have raw (dn' : Config V → ℂ) (A B : Config V) :
      dressed U up dn' A B = up A * dn' B * (Real.exp (energy U A B) : ℂ) := rfl
  simp only [pairColumn, upSlice, lower, ite_eq_right ha, ite_eq_right hb, ite_eq_right hc,
    ite_eq_right hd, jastrow, companion_mass, raw, star_mul', star_phase, star_star, star_div₀,
    ofReal_star]
  linear_combination (norm := ring) he *
    (phase a X * phase b Y * phase c X * phase d Y *
    star (up (insert a X)) * star (dn (insert b Y)) * up (insert c X) * dn (insert d Y) /
    (Real.sqrt (psiMass (dressed U up dn)) : ℂ) ^ 2)

/-- Companion-state exchange, obtained before dividing by any reference coefficient. -/
theorem companion_exchange (U : Fin V → Fin V → ℝ) (up dn : Config V → ℂ)
    (a b c d : Fin V) :
    pairDM (jastrow U up dn) (a,b) (c,d) =
    (Real.exp (U a b + U c d - U a d - U c b) : ℂ) *
      ((if b = d then upDM (jastrow U up (fun Y => star (dn Y))) a c else 0) -
      particleHoleDM (jastrow U up (fun Y => star (dn Y))) (a,b) (c,d)) := by
  rw [← eq_sub_of_add_eq (pairDM_crossedCAR (jastrow U up (fun Y => star (dn Y))) a b c d)]
  simp only [pairDM, twoGram, fockOverlap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ =>
    pairTerm_exchange U up dn a b c d X Y

private def upVacant (ψ : TwoSector V) (a : Fin V) : TwoSector V :=
  fun Y => raise a (fun X => ψ X Y)

/-- Transposed vacant Gram plus occupied Gram gives the squared norm times identity. -/
private theorem upDM_CAR (ψ : TwoSector V) (a c : Fin V) :
    upDM ψ a c + twoGram (upVacant ψ) c a =
      if a = c then (psiMass ψ : ℂ) else 0 := by
  have hup : upDM ψ a c = ∑ Y, fockOverlap (lower a (fun X => ψ X Y))
      (lower c (fun X => ψ X Y)) := by
    unfold upDM twoGram upSlice fockOverlap
    exact Finset.sum_comm
  rw [hup]
  simp only [twoGram, upVacant, ← Finset.sum_add_distrib, crossedCAR]
  by_cases he : c = a
  · subst c
    simp only [ite_true, psiMass, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
      fockOverlap]
    exact Finset.sum_comm
  · simp [he, Ne.symm he]

theorem one_sub_upDM_psd (ψ : TwoSector V) (hψ : psiMass ψ ≤ 1) :
    (1 - upDM ψ).PosSemidef := by
  let D : Matrix (Fin V) (Fin V) ℂ := Matrix.diagonal (fun _ => 1 - (psiMass ψ : ℂ))
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun _ => by
    change (0 : ℂ) ≤ 1 - (psiMass ψ : ℂ)
    exact_mod_cast sub_nonneg.mpr hψ
  have h : 1 - upDM ψ = D + (twoGram (upVacant ψ))ᵀ := by
    ext a c
    have hcar := upDM_CAR ψ a c
    by_cases he : a = c <;>
      simp [he] at hcar
    all_goals simp [D, he]; linear_combination -hcar
  rw [h]
  exact hD.add (twoGram_psd _).transpose

/-- Fixing the down endpoint leaves a contraction by Pauli and the pair Gram. -/
theorem one_sub_particleHole_col_psd (ψ : TwoSector V) (hψ : psiMass ψ ≤ 1) (d : Fin V) :
    (1 - (particleHoleDM ψ).submatrix (fun a => (a,d)) (fun c => (c,d))).PosSemidef := by
  let f := fun a : Fin V => (a,d)
  have h : 1 - (particleHoleDM ψ).submatrix f f =
      (1 - upDM ψ) + (pairDM ψ).submatrix f f := by
    ext a c
    have hcar := pairDM_crossedCAR ψ a d c d
    simp only [ite_true] at hcar
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply, f]
    linear_combination -hcar
  rw [h]
  exact (one_sub_upDM_psd ψ hψ).add ((pairDM_psd ψ).submatrix _)

/-- Fixing the up endpoint leaves the creator contraction. -/
theorem one_sub_particleHole_row_psd (ψ : TwoSector V) (hψ : psiMass ψ ≤ 1) (a : Fin V) :
    (1 - (particleHoleDM ψ).submatrix (Prod.mk a) (Prod.mk a)).PosSemidef := by
  let D : Matrix (Fin V) (Fin V) ℂ := Matrix.diagonal (fun _ => 1 - upDM ψ a a)
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun _ => by
    simpa using (one_sub_upDM_psd ψ hψ).diag_nonneg (i := a)
  have h : 1 - (particleHoleDM ψ).submatrix (Prod.mk a) (Prod.mk a) =
      D + ((pairDM ψ).submatrix (Prod.mk a) (Prod.mk a))ᵀ := by
    ext b d
    have hcar := pairDM_crossedCAR ψ a b a d
    by_cases he : b = d <;>
      simp [he] at hcar
    all_goals simp [D, he]; linear_combination -hcar
  rw [h]
  exact hD.add ((pairDM_psd ψ).submatrix _).transpose

end Renyi2
