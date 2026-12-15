import FermionDephasing.Proofs.Renyi1.Records.RecordErasure
import QICLean.Channel.RectangularTraceNormContraction

/-! Erasure bounds for normalized bath vectors with finitely many labels. -/

noncomputable section
open Matrix Renyi1
open scoped Matrix

namespace FermionDephasing.Proofs.Renyi1

variable {κ n b : Type} [Fintype κ] [Fintype n] [Fintype b]
  [DecidableEq κ] [DecidableEq n] [DecidableEq b]

/-- Insert a bath record vector on the right of a spectator space. -/
def recordEmbedding (e : b → ℂ) : Matrix (n × b) n ℂ :=
  fun z i => if z.1 = i then e z.2 else 0

omit [DecidableEq b] in
theorem recordEmbedding_gram (e f : b → ℂ) :
    (recordEmbedding (n := n) e)ᴴ * recordEmbedding (n := n) f =
    (∑ z, star (e z) * f z) • (1 : Matrix n n ℂ) := by
  ext i j
  simp [recordEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite star, Matrix.one_apply, ite_mul, mul_ite,
    Matrix.smul_apply, eq_comm]

omit [DecidableEq b] [Fintype b] in
theorem recordEmbedding_entry (e : b → ℂ) (H : Matrix n n ℂ) (i j : n) (s t : b) :
    (recordEmbedding (n := n) e * H * (recordEmbedding (n := n) e)ᴴ) (i,s) (j,t) =
      e s * H i j * star (e t) := by
  simp [recordEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply,
    apply_ite star, ite_mul, mul_ite]

omit [DecidableEq b] [DecidableEq κ] in
private theorem traceRight_records (e : κ → b → ℂ) (H : κ → Matrix n n ℂ)
    (he : ∀ x, ∑ z, star (e x z) * e x z = 1) :
    partialTraceRight (∑ x, recordEmbedding (n := n) (e x) * H x * (recordEmbedding (n := n) (e x))ᴴ) =
    ∑ x, H x := by
  ext i j
  simp only [partialTraceRight_apply, Matrix.sum_apply, recordEmbedding_entry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ z, H x i j * (star (e x z) * e x z) := by
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = H x i j := by rw [← Finset.mul_sum, he, mul_one]

/-- For `k` normalized bath vectors with pairwise overlap magnitudes at least `δ`,
any positive `ε` with `ε k² ≤ δ` allows erasure rates in `[0, ε)`. -/
theorem finiteRecordErasure [Nonempty κ] (e : κ → b → ℂ) (H : κ → Matrix n n ℂ)
    (he : ∀ x, ∑ z, star (e x z) * e x z = 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hscale : ε * (Fintype.card κ : ℝ)^2 ≤ δ)
    (hov : ∀ x y, δ ≤ ‖∑ z, star (e x z) * e y z‖) :
    let q := traceNorm (∑ x, recordEmbedding (n := n) (e x) * H x * (recordEmbedding (n := n) (e x))ᴴ)
    let m := ∑ x, traceNorm (H x)
    let h := traceNorm (∑ x, H x)
    h ≤ q ∧ q ≤ m ∧ q^2 + ε^2 * (m-h)^2 ≤ m^2 ∧
      ∀ r : ℝ, 0 ≤ r → r < ε → q * √(1-r^2/ε^2) ≤ (1-r)*m + r*h := by
  let E := fun x => recordEmbedding (n := n) (e x)
  let c := fun x y => ∑ z, star (e x z) * e y z
  have hE (x) : (E x)ᴴ * E x = 1 := by rw [recordEmbedding_gram, he, one_smul]
  have hg (x y) : (E x)ᴴ * E y = c x y • (1 : Matrix n n ℂ) := recordEmbedding_gram _ _
  refine ⟨?_, ?_, recordErasureSquared H E c hE hg hδ hε.le hscale hov,
    fun r hr hlt => recordErasure H E c hE hg hδ hr hlt hscale hov⟩
  · rw [← traceRight_records e H he]
    exact rectangularTraceNorm_partialTraceRight_le _
  · apply (rectangularTraceNorm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro x _
    exact (rectangularTraceNorm_isometry_sandwich (H x) (E x) (E x) (hE x) (hE x)).le

end FermionDephasing.Proofs.Renyi1
