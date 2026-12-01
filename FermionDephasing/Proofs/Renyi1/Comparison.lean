import FermionDephasing.Proofs.Renyi1.HoppingRecords
import FermionDephasing.Proofs.Renyi1.Erasure

noncomputable section
open Matrix
open scoped Matrix ComplexOrder MatrixOrder BigOperators
namespace Renyi1
variable {V : ℕ}

/-- Local comparison on the two actual occupancy fibers of the hopping row. -/
theorem rowQ_cons_le {t r : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 ≤ r) (hrt : r < t)
    (L : List (Fin V)) (ψ : Config V → ℂ) {k i j : Fin V} (hki : k ≠ i) (hkj : k ≠ j) :
    rowQ t (k :: L) ψ i j * Real.sqrt (1 - r^2/t^2) ≤
      (1-r) * (rowQ t L (project {k} ∅ ψ) i j + rowQ t L (project {k} {k} ψ) i j) +
      r * rowQ t L ψ i j := by
  let S := L.filter (· != j)
  let z := hopCoefficient ψ i j
  let H (b : Bool) := recordSum t S (fun Y => if bits Y k = b then z Y else 0)
  let E := bitInjection (Register S.length) t
  have hi : i ∉ ({k} : Config V) := by simpa using hki.symm
  have hj : j ∉ ({k} : Config V) := by simpa using hkj.symm
  have h0 : hopCoefficient (project {k} ∅ ψ) i j =
      fun Y => if bits Y k = false then z Y else 0 := by
    funext Y
    rw [projected_coefficient _ _ _ hi hj]
    by_cases hy : k ∈ Y <;> simp [Finset.inter_singleton, hy, bits, z]
  have h1 : hopCoefficient (project {k} {k} ψ) i j =
      fun Y => if bits Y k = true then z Y else 0 := by
    funext Y
    rw [projected_coefficient _ _ _ hi hj]
    by_cases hy : k ∈ Y <;> simp [Finset.inter_singleton, hy, bits, z]
  have he (b : Bool) : (E b)ᴴ * E b = 1 := by simp [E, bitInjection_gram ht.le ht']
  have he01 : (E false)ᴴ * E true = (t : ℂ) • 1 := by simp [E, bitInjection_gram ht.le ht']
  have h := localErasure (H false) (H true) (E false) (E true) ht hr hrt (he _) (he _) he01
  have hs : H false + H true = recordSum t S z := recordSum_split_add t k S z
  rw [hs] at h
  have hcons : rowQ t (k::L) ψ i j = rectangularTraceNorm (recordSum t (k::S) z) :=
    congrArg (fun M => rectangularTraceNorm (recordSum t M z))
      (List.filter_cons_of_pos (p := fun x : Fin V => x != j) (bne_iff_ne.mpr hkj))
  rw [hcons, recordSum_split]
  simpa only [rowQ, h0, h1] using h

end Renyi1
