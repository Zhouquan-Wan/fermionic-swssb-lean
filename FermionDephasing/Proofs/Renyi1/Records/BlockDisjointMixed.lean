import FermionDephasing.Proofs.Renyi1.Records.BlockExteriorEntropy
import FermionDephasing.Proofs.Renyi1.Entropy.EntropyRow
import FermionDephasing.Proofs.Renyi1.Local.SupportedUnits

/-! Mixed-state comparison on one family of disjoint odd occupation transitions,
including the common projective measurement on its exterior. -/

noncomputable section
open Matrix FermionDephasing.Proofs
open scoped Matrix MatrixOrder ComplexOrder
namespace FermionDephasing.Proofs.Renyi1
variable {n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
variable {M : ℕ} {β bath : Fin M → Type}
  [∀ k, Fintype (β k)] [∀ k, DecidableEq (β k)]
  [∀ k, Fintype (bath k)] [∀ k, DecidableEq (bath k)]

/-- Local matrix-unit and disjoint-support graded commutation relations.
These imply the mixed-state entropy row for every normalized input. -/
structure DisjointOddUnits {ι : Type} (A : Matrix n n ℂ) (B : ι → Matrix n n ℂ) : Prop where
  anchor_nil : A*A = 0
  anchor_bound : Aᴴ*A + A*Aᴴ ≤ 1
  target_nil : ∀ j, B j*B j = 0
  target_bound : ∀ j, (B j)ᴴ*B j + B j*(B j)ᴴ ≤ 1
  anchor_cross : ∀ j, A*B j = -(B j*A) ∧ Aᴴ*B j = -(B j*Aᴴ)
  target_cross : ∀ i j, i ≠ j → B i*B j = -(B j*B i) ∧ (B i)ᴴ*B j = -(B j*(B i)ᴴ)

theorem DisjointOddUnits.entropyRow {ι : Type} {A : Matrix n n ℂ} {B : ι → Matrix n n ℂ}
    (h : DisjointOddUnits A B) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) (T : Finset ι) :
    (∑ j ∈ T, rectangularTraceNorm (CFC.sqrt ρ * (Aᴴ * B j) * CFC.sqrt ρ)^2) ≤
      1 + 2*√(2*(T.card : ℝ)*vonNeumannEntropy ρ hρ.isHermitian) :=
  odd_transition_entropy_row T hρ ht A B h.anchor_nil h.anchor_bound
    (fun j _ => h.target_nil j) (fun j _ => h.target_bound j)
    (fun j _ => h.anchor_cross j) (fun i _ j _ => h.target_cross i j)

open Classical in
/-- A physical family dominated by a common exterior measurement followed by
independent endpoint records obeys the mixed one-color row bound. -/
theorem mixedDisjointExteriorRow {z : Type} [Fintype z] [DecidableEq z]
    (q0 : n → z) (q : (j : Fin M) → n → β j)
    (e : (j : Fin M) → β j → bath j → ℂ) (left right : (j : Fin M) → β j)
    (A : Matrix n n ℂ) (B : Fin M → Matrix n n ℂ) (car : DisjointOddUnits A B)
    (target : ∀ j x y, (Aᴴ * B j) x y ≠ 0 → q j x = left j ∧ q j y = right j)
    (spectator : ∀ k j, k ≠ j → ∀ x y, (Aᴴ * B j) x y ≠ 0 → q k x = q k y)
    (he : ∀ j x, ∑ t, star (e j x t) * e j x t = 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (δ : Fin M → ℝ)
    (hδ : ∀ j, 0 < δ j) (hscale : ∀ j, ε * (Fintype.card (β j) : ℝ)^2 ≤ δ j)
    (overlap : ∀ j x y, δ j ≤ ‖∑ t, star (e j x t) * e j y t‖)
    (W : Matrix r n ℂ) (hW : inputMass W = 1) (f : Fin M → ℝ) (hf : ∀ j, 0 ≤ f j)
    (comparison : ∀ j, f j ≤ ∑ v,
      let P := (BlockRecords.ofVectorsWithReference r e left right).purification q
        (W * labelProj q0 v) Finset.univ.toList
      rectangularTraceNorm (CFC.sqrt (Pᴴ*P) * (Aᴴ*B j) * CFC.sqrt (Pᴴ*P))) :
    ∑ j, f j^4 ≤ mixedMaskConstant ε * (1+√(M:ℝ)*inputEntropy W) := by
  letI : ∀ j, Nonempty (β j) := fun j => ⟨left j⟩
  let R := BlockRecords.ofVectorsWithReference r e left right
  let c := fun j x y => ∑ t, star (e j x t) * e j y t
  have gram (j L x y) : (R.insert j L x)ᴴ * R.insert j L y = c j x y • 1 := recordEmbedding_gram _ _
  have iso (j L x) : (R.insert j L x)ᴴ * R.insert j L x = 1 := by rw [gram, show c j x x = 1 from he j x, one_smul]
  let J := (Finset.univ : Finset (Fin M))
  let G := fun v j => R.recordedFidelity q J.toList (W * labelProj q0 v) (Aᴴ * B j)
  have hK : 0 ≤ mixedMaskConstant ε := (by positivity : 0 ≤ 16/ε^2).trans (le_max_left ..)
  apply mixedExteriorRow q0 W hW J f (fun j _ => hf j) G (fun _ _ => rectangularTraceNorm_nonneg _) hK (Real.sqrt_nonneg _)
  · intro j _
    exact (comparison j).trans_eq (Finset.sum_congr rfl fun v _ =>
      (R.recordedFidelity_eq q J.toList (W * labelProj q0 v) (Aᴴ * B j)).symm)
  · intro v
    apply R.mixedRecordRow_homogeneous q (fun j => Aᴴ * B j) J
      (fun S => (mixedMaskConstant ε * (1+√(M:ℝ)*S))^(1/4 : ℝ)) _ (W * labelProj q0 v)
    intro V hV
    unfold _root_.Renyi1.rowL4
    apply Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => by positivity) _ (by norm_num)
    simp_rw [R.recordedFidelity_eq]
    exact mixedRecordRow_of_entropyRow R q (fun j => Aᴴ * B j) target spectator V hV
      hε hε₁ c δ hδ hscale overlap iso gram car.entropyRow J

namespace Supported
open Graded Classical
variable {K : ℕ} {d : Fin K → Type} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]

/-- Arbitrarily shaped disjoint odd cell transitions satisfy all hypotheses
of the entropy theorem, including when the supports interleave. -/
theorem disjointOddUnits {ι : Type} (π : (k : Fin K) → d k → Bool)
    (anchor : Finset (Fin K)) (targets : ι → Finset (Fin K)) (A B : Config d) (C D : ι → Config d)
    (anchor_disjoint : ∀ j, Disjoint anchor (targets j))
    (pairwise : ∀ i j, i ≠ j → Disjoint (targets i) (targets j))
    (anchor_odd : Odd (changes π anchor A B).card)
    (target_odd : ∀ j, Odd (changes π (targets j) (C j) (D j)).card) :
    DisjointOddUnits (unit π anchor A B) (fun j => unit π (targets j) (C j) (D j)) where
  anchor_nil := unit_nil π anchor A B anchor_odd
  anchor_bound := unit_self π anchor A B anchor_odd
  target_nil j := unit_nil π _ _ _ (target_odd j)
  target_bound j := unit_self π _ _ _ (target_odd j)
  anchor_cross j := ⟨eq_neg_of_add_eq_zero_left (unit_cross π (anchor_disjoint j) _ _ _ _ anchor_odd (target_odd j)),
    eq_neg_of_add_eq_zero_left (unit_adjoint_cross π (anchor_disjoint j) _ _ _ _ anchor_odd (target_odd j))⟩
  target_cross i j hij := ⟨eq_neg_of_add_eq_zero_left (unit_cross π (pairwise i j hij) _ _ _ _ (target_odd i) (target_odd j)),
    eq_neg_of_add_eq_zero_left (unit_adjoint_cross π (pairwise i j hij) _ _ _ _ (target_odd i) (target_odd j))⟩

end Supported
end FermionDephasing.Proofs.Renyi1
