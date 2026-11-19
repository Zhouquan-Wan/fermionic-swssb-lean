import Renyi1.Physical
import Renyi1.CAR
import Renyi1.RecordSum

noncomputable section
open Matrix
open scoped Matrix ComplexOrder MatrixOrder BigOperators
namespace Renyi1
variable {V : ℕ}

/-- Record norm for a partial list of sites. The hopping endpoint j is omitted. -/
def rowQ (t : ℝ) (L : List (Fin V)) (ψ : Config V → ℂ) (i j : Fin V) : ℝ :=
  rectangularTraceNorm (recordSum t (L.filter (· != j)) (hopCoefficient ψ i j))

theorem rowQ_nonneg (t : ℝ) (L : List (Fin V)) (ψ : Config V → ℂ) (i j : Fin V) :
    0 ≤ rowQ t L ψ i j := rectangularTraceNorm_nonneg _

theorem rowQ_nil (t : ℝ) (ψ : Config V → ℂ) (i j : Fin V) :
    rowQ t [] ψ i j = ‖oneBody ψ i j‖ := by
  rw [rowQ, List.filter_nil, recordSum_nil, oneBody_eq_sum_coefficients]

theorem rowQ_cons_self (t : ℝ) (L : List (Fin V)) (ψ : Config V → ℂ) (i j : Fin V) :
    rowQ t (j :: L) ψ i j = rowQ t L ψ i j := by
  exact congrArg (fun M => rectangularTraceNorm (recordSum t M (hopCoefficient ψ i j)))
    (List.filter_cons_of_neg (p := fun x : Fin V => x != j) (by simp))

private theorem annih_purification (t : ℝ) (L : List (Fin V)) (ψ : Config V → ℂ)
    (k : Fin V) (Y : Config V) (u : Register L.length) :
    (annih k * (purificationMatrix t L ψ)ᴴ) Y u =
      lower k (fun X => ψ X * (recordVec t L X u : ℂ)) Y := by
  have h := congrFun (annih_mulVec k (fun X => ψ X * (recordVec t L X u : ℂ))) Y
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    purificationMatrix, star_mul', mul_comm] using h

private theorem full_sandwich (t : ℝ) (L : List (Fin V)) (ψ : Config V → ℂ)
    (i j : Fin V) (hij : i ≠ j) (hi : i ∉ L) (hj : j ∉ L) :
    let W := purificationMatrix t (i :: j :: L) ψ
    let H := recordSum t L (hopCoefficient ψ i j)
    let E := bitInjection (Register L.length)
    let D := bitInjection (Bool × Register L.length)
    W * hop i j * Wᴴ =
      D t true * (E t false * H * (E t true)ᴴ) * (D t false)ᴴ := by
  dsimp only
  let W := purificationMatrix t (i :: j :: L) ψ
  change W * ((annih i)ᴴ * annih j) * Wᴴ = _
  have he : W * ((annih i)ᴴ * annih j) * Wᴴ =
      (annih i * Wᴴ)ᴴ * (annih j * Wᴴ) := by
    simp [conjTranspose_mul, Matrix.mul_assoc]
  rw [he]
  ext ⟨b,c,u⟩ ⟨d,e,v⟩
  rw [bitInjection_sandwich, bitInjection_sandwich, Matrix.mul_apply]
  simp only [W, conjTranspose_apply, annih_purification, recordSum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro Y _
  by_cases hI : i ∈ Y <;> by_cases hJ : j ∈ Y <;>
    simp [lower, hI, hJ, hopCoefficient_apply, recordVec, bits, hij, Ne.symm hij,
      recordVec_insert_of_notMem _ _ _ _ hi, recordVec_insert_of_notMem _ _ _ _ hj,
      star_mul'] <;> ring

/-- Exact environmental identity after both endpoint factors are removed. -/
theorem F_eq_recordSum {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ψ : Config V → ℂ)
    (i j : Fin V) (hij : i ≠ j) (L : List (Fin V)) (hL : (i::j::L).Nodup)
    (hall : (i::j::L).toFinset = Finset.univ) :
    F t ψ i j = rectangularTraceNorm (recordSum t L (hopCoefficient ψ i j)) := by
  let W := purificationMatrix t (i :: j :: L) ψ
  have hg : Wᴴ * W = density t ψ := purification_gram t ht ht' ψ _ hL hall
  have hi : i ∉ L := fun h => (List.nodup_cons.mp hL).1 (List.mem_cons_of_mem j h)
  have hj : j ∉ L := (List.nodup_cons.mp (List.nodup_cons.mp hL).2).1
  rw [F, root, ← hg, purification_traceNorm, show W * hop i j * Wᴴ = _ from
    full_sandwich t L ψ i j hij hi hj]
  have iso (n : Type) [Fintype n] [DecidableEq n] (b : Bool) :
      (bitInjection n t b)ᴴ * bitInjection n t b = 1 := by simp [bitInjection_gram ht ht']
  let E := bitInjection (Register L.length) t
  let D := bitInjection (Bool × Register L.length) t
  let H := recordSum t L (hopCoefficient ψ i j)
  exact (rectangularTraceNorm_isometry_sandwich (E false * H * (E true)ᴴ)
    (D true) (D false) (iso _ _) (iso _ _)).trans
    (rectangularTraceNorm_isometry_sandwich H (E false) (E true) (iso _ _) (iso _ _))

/-- Use a single ordering of all sites other than the row anchor. -/
def otherSites (i : Fin V) := (Finset.univ.erase i).toList

theorem F_eq_rowQ {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ψ : Config V → ℂ) (i j : Fin V)
    (hij : i ≠ j) : F t ψ i j = rowQ t (otherSites i) ψ i j := by
  let L := (otherSites i).filter (· != j)
  apply F_eq_recordSum ht ht' ψ i j hij L
  · simp [L, otherSites, List.nodup_cons, List.Nodup.filter, Finset.nodup_toList, hij]
  · ext k
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp_all [L, otherSites]

/-- Projection onto K on the input selects exactly the terms in one observed fiber. -/
theorem F_project_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ψ : Config V → ℂ)
    (K : Config V) (i j : Fin V) (hi : i ∉ K) (hj : j ∉ K) (hij : i ≠ j) :
    F t ψ i j ≤ ∑ z ∈ K.powerset, F t (project K z ψ) i j := by
  simp only [F_eq_rowQ ht ht' _ i j hij, rowQ]
  let L := (otherSites i).filter (· != j)
  have he : recordSum t L (hopCoefficient ψ i j) =
      ∑ z ∈ K.powerset, recordSum t L (hopCoefficient (project K z ψ) i j) := by
    ext u v
    simp only [recordSum, Matrix.sum_apply, projected_coefficient K _ ψ hi hj]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro Y _
    have hm : Y ∩ K ∈ K.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
    simp [ite_mul, hm]
  exact he ▸ rectangularTraceNorm_sum_le _ _

end Renyi1
