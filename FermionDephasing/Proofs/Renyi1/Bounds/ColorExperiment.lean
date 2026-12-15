import FermionDephasing.Proofs.Renyi1.Bounds.DisjointPatchRow

/-! One physical shared-record experiment, constructed from the Gaussian
patch geometry and usable for both pure and mixed inputs. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace FermionDephasing.Proofs.Renyi1

variable {n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] {M : ℕ}

structure ColorExperiment (W : Matrix r n ℂ) (A : Fin M → Matrix n n ℂ) (f : Fin M → ℝ) (ε : ℝ) where
  Exterior : Type
  [extFin : Fintype Exterior]
  [extDec : DecidableEq Exterior]
  Level : Fin M → Type
  [levFin : ∀ k, Fintype (Level k)]
  [levDec : ∀ k, DecidableEq (Level k)]
  [levNonempty : ∀ k, Nonempty (Level k)]
  q0 : n → Exterior
  q : (k : Fin M) → n → Level k
  left : (k : Fin M) → Level k
  right : (k : Fin M) → Level k
  bath : (k : Fin M) → Level k → Level k → ℂ
  normalized : ∀ k x, ∑ s, star (bath k x s) * bath k x s = 1
  δ : Fin M → ℝ
  positive : ∀ k, 0 < δ k
  scale : ∀ k, ε * (Fintype.card (Level k) : ℝ)^2 ≤ δ k
  overlap : ∀ k x y, δ k ≤ ‖∑ s, star (bath k x s) * bath k y s‖
  target : ∀ k x y, A k x y ≠ 0 → q k x = left k ∧ q k y = right k
  spectator : ∀ l k, l ≠ k → ∀ x y, A k x y ≠ 0 → q l x = q l y
  compareF : ∀ k, f k ≤ ∑ z, let P := targetPurification q bath left right (W * labelProj q0 z)
    rectangularTraceNorm (CFC.sqrt (Pᴴ*P) * A k * CFC.sqrt (Pᴴ*P))

attribute [instance] ColorExperiment.extFin ColorExperiment.extDec ColorExperiment.levFin
  ColorExperiment.levDec ColorExperiment.levNonempty

variable {p site ι : Type} [Fintype p] [DecidableEq p] [DecidableEq site]
  {α : p → Type} [∀ a, Fintype (α a)] [∀ a, DecidableEq (α a)] [∀ a, Nonempty (α a)]
  {tag : p → site} {label : (a : p) → n → α a} {S : ι → Finset site} {O : ι → Matrix n n ℂ}
  {C dBlk b : ℕ} {i : ι} {j : Fin M → ι}

def transitionNorm (ρ A : Matrix n n ℂ) : ℝ := rectangularTraceNorm (CFC.sqrt ρ * A * CFC.sqrt ρ)

/-- Construct all shared-mask inputs from the patch labels at a disjoint family.
The comparator acts on the original covariance, including its off-diagonal entries. -/
theorem DisjointPatchRow.experiment (row : DisjointPatchRow S i j) (E : LocalExpansion tag label S O C)
    (hb : ∀ k, (univ.filter fun a => tag a ∈ S (j k)).card ≤ b)
    (hD : ∀ k, (∏ a ∈ univ.filter (fun a => tag a ∈ S (j k)), Fintype.card (α a)) ≤ dBlk)
    (hd : 0 < dBlk)
    {gMax : ℝ} (hg : 0 ≤ gMax) {«Σ» : Matrix (Sigma α) (Sigma α) ℝ} (hCov : Matrix.PosSemidef «Σ») (hmax : «Σ» ≤ gMax • 1)
    (W : Matrix r n ℂ) (t u : Fin C) :
    let ρ := phaseChannel (patchCharges label) «Σ» (Wᴴ*W)
    let A := fun k => (E.unit i t)ᴴ * E.unit (j k) u
    Nonempty (ColorExperiment W A (fun k => transitionNorm ρ (A k)) (patchEpsilon dBlk b gMax)) := by
  classical
  let owner := colorOwner tag S i j
  let q := groupLabel owner label
  let tar : Fin M → PatchOwner M := fun k => some (some k)
  have memTags k a : a ∈ univ.filter (fun a => tag a ∈ S (j k)) ↔ owner a = tar k := by
    simpa only [mem_filter, mem_univ, true_and] using (colorOwner_target i j row.anchor row.targets k a).symm
  have tags k := (Fintype.card_of_subtype _ (memTags k)).trans_le (hb k)
  have labels k : Fintype.card (GroupLabel (α := α) owner (tar k)) ≤ dBlk := by
    rw [Fintype.card_pi, ← prod_subtype _ (memTags k) (fun a => Fintype.card (α a))]
    exact hD k
  let l := fun k => q (tar k) (E.outgoing (j k) u)
  let w := fun k => q (tar k) (E.incoming (j k) u)
  obtain ⟨e,he,ho,hf⟩ := patchGroupVectors owner label hg
  have overlap k x y : Real.exp (-(b : ℝ) * gMax) ≤ ‖∑ s, star (e (tar k) x s) * e (tar k) y s‖ := by
    apply le_trans (Real.exp_le_exp.mpr ?_) (ho (tar k) x y)
    rw [neg_mul, neg_mul, mul_comm gMax]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tags k)) hg)
  let A := fun k => (E.unit i t)ᴴ * E.unit (j k) u
  have ep k x y (h : A k x y ≠ 0) := row.endpoints E t u k x y h
  let ea := e (some none)
  let et := fun k => e (tar k)
  refine ⟨{ Exterior := GroupLabel (α := α) owner none
            Level := fun k => GroupLabel (α := α) owner (tar k)
            q0 := q none, q := fun k => q (tar k), left := l, right := w
            bath := et, normalized := fun k => he (tar k), δ := fun _ => Real.exp (-(b : ℝ) * gMax)
            positive := fun k => Real.exp_pos _
            scale := fun k => patchEpsilon_scale hd (labels k)
            overlap := overlap
            target := fun k x y h => (ep k x y h).2.1
            spectator := fun r k hr x y h => (ep k x y h).2.2 (tar r) (by simp [tar]) (by simpa [tar] using hr)
            compareF := ?_ }⟩
  intro k
  exact patchColorComparison (q none) (q (some none)) (fun v => q (tar v)) et l w ea
    (q (some none) (E.incoming i t)) (q (some none) (E.outgoing i t)) (he (some none))
    (patchCharges label) hg hCov hmax hf W (A k) (E.pair_shift i (j k) (row.anchor k) t u)
    (fun x y h => (ep k x y h).2.2 none (by simp) (by simp)) (fun x y h => (ep k x y h).1)

end FermionDephasing.Proofs.Renyi1
