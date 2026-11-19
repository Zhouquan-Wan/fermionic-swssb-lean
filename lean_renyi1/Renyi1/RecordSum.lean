import Renyi1.Records

noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder BigOperators
namespace Renyi1
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

def bitInjection (n : Type) [DecidableEq n] (t : ℝ) (b : Bool) :
    Matrix (Bool × n) n ℂ :=
  fun u v => if u.2 = v then (bitVec t b u.1 : ℂ) else 0

theorem bitInjection_gram {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (b c : Bool) :
    (bitInjection n t b)ᴴ * bitInjection n t c =
      ((if b = c then 1 else t : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  ext x y
  have hb := congrArg Complex.ofReal (bitVec_gram t ht ht' b c)
  push_cast at hb
  by_cases h : x = y
  · subst y
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, bitInjection, Matrix.conjTranspose_apply,
      apply_ite star, ite_mul, Matrix.one_apply] using hb
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, bitInjection, Matrix.conjTranspose_apply,
      apply_ite star, ite_mul, h, Ne.symm h]

theorem bitInjection_sandwich (t : ℝ) (b c : Bool) (A : Matrix n n ℂ) (u v : Bool × n) :
    (bitInjection n t b * A * (bitInjection n t c)ᴴ) u v =
      (bitVec t b u.1 : ℂ) * A u.2 v.2 * (bitVec t c v.1 : ℂ) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, bitInjection, apply_ite star, ite_mul,
    mul_ite]

/-- Sum of the complex-weighted spectator projectors, in the product record basis. -/
def recordSum (t : ℝ) (L : List ι) (z : Finset ι → ℂ) :
    Matrix (Register L.length) (Register L.length) ℂ :=
  fun u v => ∑ Y, z Y * (recordVec t L Y u : ℂ) * (recordVec t L Y v : ℂ)

omit [Fintype ι] in
theorem recordVec_insert_of_notMem (t : ℝ) (L : List ι) (X : Finset ι) (k : ι)
    (h : k ∉ L) (u : Register L.length) : recordVec t L (insert k X) u = recordVec t L X u := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨b,u⟩ := u
    have hk : a ≠ k := fun hh => h (hh ▸ List.mem_cons_self ..)
    have hb : bits (insert k X) a = bits X a := by simp [bits, hk]
    simp only [recordVec, hb, ih (fun h' => h (List.mem_cons_of_mem a h'))]

theorem recordSum_split (t : ℝ) (k : ι) (L : List ι) (z : Finset ι → ℂ) :
    recordSum t (k :: L) z =
      bitInjection (Register L.length) t false *
        recordSum t L (fun Y => if bits Y k = false then z Y else 0) *
        (bitInjection (Register L.length) t false)ᴴ +
      bitInjection (Register L.length) t true *
        recordSum t L (fun Y => if bits Y k = true then z Y else 0) *
        (bitInjection (Register L.length) t true)ᴴ := by
  ext ⟨b,u⟩ ⟨c,v⟩
  rw [Matrix.add_apply, bitInjection_sandwich, bitInjection_sandwich]
  simp only [recordSum, recordVec, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  cases bits X k <;> simp <;> ring

theorem recordSum_split_add (t : ℝ) (k : ι) (L : List ι) (z : Finset ι → ℂ) :
    recordSum t L (fun Y => if bits Y k = false then z Y else 0) +
    recordSum t L (fun Y => if bits Y k = true then z Y else 0) = recordSum t L z := by
  ext u v
  simp only [Matrix.add_apply, recordSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  cases bits X k <;> simp

theorem recordSum_nil (t : ℝ) (z : Finset ι → ℂ) :
    rectangularTraceNorm (recordSum t [] z) = ‖∑ Y, z Y‖ := by
  have h : recordSum t [] z = (∑ Y, z Y) • (1 : Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp [recordSum, recordVec]
  rw [h, rectangularTraceNorm_smul]
  have h1 : rectangularTraceNorm (1 : Matrix Unit Unit ℂ) = 1 := by
    rw [rectangularTraceNorm_eq_re_trace_abs]
    simp [CFC.abs, Matrix.trace, Matrix.diag]
  simp [h1]

theorem recordSum_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (L : List ι) (z : Finset ι → ℂ) :
    rectangularTraceNorm (recordSum t L z) ≤ ∑ Y, ‖z Y‖ := by
  induction L generalizing z with
  | nil =>
    rw [recordSum_nil]
    exact norm_sum_le _ _
  | cons k L ih =>
    rw [recordSum_split]
    apply (rectangularTraceNorm_add_le _ _).trans
    have h (b : Bool) : (bitInjection (Register L.length) t b)ᴴ *
        bitInjection (Register L.length) t b = 1 := by simp [bitInjection_gram ht ht']
    rw [rectangularTraceNorm_isometry_sandwich _ _ _ (h false) (h false),
      rectangularTraceNorm_isometry_sandwich _ _ _ (h true) (h true)]
    apply (add_le_add (ih _) (ih _)).trans_eq
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro X _
    cases bits X k <;> simp

end Renyi1
