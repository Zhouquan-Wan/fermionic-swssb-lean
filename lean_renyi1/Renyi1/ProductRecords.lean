import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
/-! Product occupation records. The environment has one two-dimensional factor
per listed site. Equal column Gram matrices suffice even for singular states. -/
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

namespace Renyi1

abbrev Register : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Register n

instance registerFintype (n : ℕ) : Fintype (Register n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (Bool × Register n))

instance registerDecEq (n : ℕ) : DecidableEq (Register n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih => exact inferInstanceAs (DecidableEq (Bool × Register n))

/-- Coordinates of two real unit records with overlap t. -/
def bitVec (t : ℝ) (b u : Bool) : ℝ :=
  match b, u with
  | false, false => 1
  | false, true => 0
  | true, false => t
  | true, true => Real.sqrt (1 - t^2)

theorem bitVec_gram (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (a b : Bool) :
    ∑ u, bitVec t a u * bitVec t b u = if a = b then 1 else t := by
  have h : 0 ≤ 1 - t ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1+t by linarith)]
  cases a <;> cases b <;> simp [bitVec, ← sq, Real.sq_sqrt h]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def bits (X : Finset ι) (k : ι) : Bool := decide (k ∈ X)

/-- The product ket for occupations X on a list of sites. -/
def recordVec (t : ℝ) : (L : List ι) → Finset ι → Register L.length → ℝ
  | [], _, _ => 1
  | k :: L, X, (b,u) => bitVec t (bits X k) b * recordVec t L X u

theorem recordVec_gram (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (L : List ι) (X Y : Finset ι) :
    ∑ u, recordVec t L X u * recordVec t L Y u =
      (L.map (fun k => if bits X k = bits Y k then (1:ℝ) else t)).prod := by
  induction L with
  | nil => simp [recordVec, Register]
  | cons k L ih =>
    change (∑ u : Bool × Register L.length, _ ) = _
    rw [Fintype.sum_prod_type, List.map_cons, List.prod_cons]
    simp only [recordVec]
    simp_rw [show ∀ b u, bitVec t (bits X k) b * recordVec t L X u *
        (bitVec t (bits Y k) b * recordVec t L Y u) =
        (bitVec t (bits X k) b * bitVec t (bits Y k) b) *
        (recordVec t L X u * recordVec t L Y u) by intros; ring,
      ← Finset.mul_sum, ih, ← Finset.sum_mul, bitVec_gram t ht ht']

/-- W†W is the physical density matrix. The complex conjugation here fixes
the ket/bra orientation of the environmental operator. -/
def purificationMatrix (t : ℝ) (L : List ι) (ψ : Finset ι → ℂ) :
    Matrix (Register L.length) (Finset ι) ℂ :=
  fun u X => star (ψ X) * (recordVec t L X u : ℂ)

def density (t : ℝ) (ψ : Finset ι → ℂ) : Matrix (Finset ι) (Finset ι) ℂ :=
  fun X Y => ψ X * star (ψ Y) * (t : ℂ) ^ (symmDiff X Y).card

theorem purification_gram (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ψ : Finset ι → ℂ) (L : List ι) (hL : L.Nodup) (hall : L.toFinset = Finset.univ) :
    (purificationMatrix t L ψ)ᴴ * purificationMatrix t L ψ = density t ψ := by
  classical
  ext X Y
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, purificationMatrix, star_mul', star_star,
    Complex.star_def, Complex.conj_ofReal]
  have hg := recordVec_gram t ht ht' L X Y
  have hp : (L.map (fun k => if bits X k = bits Y k then (1:ℝ) else t)).prod =
      t ^ (symmDiff X Y).card := by
    rw [← List.prod_toFinset _ hL, hall, Finset.prod_ite]
    simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 2
    ext k
    simp [bits, Finset.mem_symmDiff]
    tauto
  simp only [density]
  have hh := congrArg Complex.ofReal (hg.trans hp)
  push_cast at hh
  rw [← hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Complex.conj_conj, Complex.star_def]
  ring

end Renyi1
