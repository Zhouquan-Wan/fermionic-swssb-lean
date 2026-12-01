import FermionDephasing.Proofs.Renyi1.Local.SupportedSigns

/-! Fermionic occupation matrix units on arbitrary sets of cells. Distinct
disjoint odd units obey the graded CAR even when their supports interleave. -/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder
noncomputable section
namespace FermionDephasing.Proofs.Renyi1.Supported
open Graded
open Classical
variable {K : ℕ} {d : Fin K → Type} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]

/-- The local matrix unit taking `B` to `A` on the support `S`. Only the
restrictions of those configurations to `S` enter the definition. -/
def unit (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K)) (A B : Config d) :
    Matrix (Config d) (Config d) ℂ := by
  classical
  exact fun X Y => if agrees S X A ∧ write S B X = Y then sign π (changes π S A B) X else 0

theorem unit_action (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K)) (A B X : Config d)
    (f : Config d → ℂ) :
    (unit π S A B *ᵥ f) X =
      if agrees S X A then sign π (changes π S A B) X * f (write S B X) else 0 := by
  classical
  by_cases h : agrees S X A <;> simp [unit, Matrix.mulVec, dotProduct, h, ite_mul]

theorem unit_adjoint (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K)) (A B : Config d) :
    (unit π S A B)ᴴ = unit π S B A := by
  classical
  ext X Y
  have h : agrees S Y A ∧ write S B Y = X ↔ agrees S X B ∧ write S A X = Y := by
    constructor
    · rintro ⟨ha,rfl⟩
      exact ⟨agrees_write S B Y, write_restore B ha⟩
    · rintro ⟨hb,rfl⟩
      exact ⟨agrees_write S A X, write_restore A hb⟩
  by_cases hp : agrees S Y A ∧ write S B Y = X
  · obtain ⟨ha,rfl⟩ := hp
    simp [unit, conjTranspose_apply, ha, agrees_write, write_restore B ha, sign_star,
      ← changes_comm π S A B, sign_own_write π S A B Y ha]
  · simp [unit, conjTranspose_apply, hp, mt h.mpr hp]

/-- The anticommutator of two odd local matrix units on disjoint sets is zero. -/
theorem unit_cross (π : (k : Fin K) → d k → Bool) {S T : Finset (Fin K)} (hd : Disjoint S T)
    (A B C D : Config d) (hs : Odd (changes π S A B).card) (ht : Odd (changes π T C D).card) :
    unit π S A B * unit π T C D + unit π T C D * unit π S A B = 0 := by
  classical
  apply Matrix.ext_iff_mulVec.mpr
  intro f
  funext X
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply]
  simp only [unit_action, agrees_write_disjoint hd, agrees_write_disjoint hd.symm]
  by_cases ha : agrees S X A <;> by_cases hc : agrees T X C
  · simp only [ite_eq_left ha, ite_eq_left hc, write_comm hd B D X, ← mul_assoc, ← add_mul,
      exchange_signs π hd A B C D X ha hc hs ht, zero_mul]
  · simp [ha, hc]
  · simp [ha, hc]
  · simp [ha, hc]

theorem unit_adjoint_cross (π : (k : Fin K) → d k → Bool)
    {S T : Finset (Fin K)} (hd : Disjoint S T) (A B C D : Config d)
    (hs : Odd (changes π S A B).card) (ht : Odd (changes π T C D).card) :
    (unit π S A B)ᴴ * unit π T C D + unit π T C D * (unit π S A B)ᴴ = 0 := by
  rw [unit_adjoint]
  exact unit_cross π hd B A C D (by rwa [changes_comm]) ht

theorem unit_inverse_mul (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K))
    (A B : Config d) :
    unit π S A B * unit π S B A = diagonal (fun X => if agrees S X A then (1 : ℂ) else 0) := by
  classical
  apply Matrix.ext_iff_mulVec.mpr
  intro f
  funext X
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, unit_action]
  by_cases ha : agrees S X A
  · simp [ha, unit_action, agrees_write, write_restore B ha, ← changes_comm π S A B,
      sign_own_write π S A B X ha, ← mul_assoc, sign_sq]
  · simp [ha]

theorem unit_self (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K)) (A B : Config d)
    (hs : Odd (changes π S A B).card) :
    (unit π S A B)ᴴ * unit π S A B + unit π S A B * (unit π S A B)ᴴ ≤ 1 := by
  classical
  rw [unit_adjoint, unit_inverse_mul, unit_inverse_mul]
  apply sub_nonneg.mp
  apply nonneg_iff_posSemidef.mpr
  change (diagonal (fun _ : Config d => (1 : ℂ)) - (_ + _)).PosSemidef
  rw [Matrix.diagonal_add, diagonal_sub]
  apply PosSemidef.diagonal
  intro X
  have hd : ¬ (agrees S X A ∧ agrees S X B) := by
    rintro ⟨h₁,h₂⟩
    have he : changes π S A B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hk,hn⟩ := Finset.mem_filter.mp hk
      exact hn (congrArg (π k) ((h₁ k hk).symm.trans (h₂ k hk)))
    simp [he] at hs
  by_cases ha : agrees S X A <;> by_cases hb : agrees S X B <;> simp_all

/-- Nonzero two-endpoint transitions fix the complete source and destination
levels of both supports and preserve all remaining cells. -/
theorem unit_transition (π : (k : Fin K) → d k → Bool) {S T : Finset (Fin K)} (hd : Disjoint S T)
    (A B C D X Y : Config d) (hn : ((unit π S A B)ᴴ * unit π T C D) X Y ≠ 0) :
    agrees S X B ∧ agrees S Y A ∧ agrees T X C ∧ agrees T Y D ∧
      ∀ k, k ∉ S → k ∉ T → X k = Y k := by
  classical
  rw [unit_adjoint, Matrix.mul_apply] at hn
  have hterm : ∃ Z, unit π S B A X Z * unit π T C D Z Y ≠ 0 := by
    by_contra! h
    exact hn (Finset.sum_eq_zero fun Z _ => h Z)
  obtain ⟨Z,hZ⟩ := hterm
  have hl : agrees S X B ∧ write S A X = Z := by
    by_contra h
    simp [unit, h] at hZ
  have hr : agrees T Z C ∧ write T D Z = Y := by
    by_contra h
    simp [unit, h] at hZ
  obtain ⟨hx,rfl⟩ := hl
  obtain ⟨hz,rfl⟩ := hr
  refine ⟨hx, (agrees_write_disjoint hd _ _ _).mpr (agrees_write S A X),
    (agrees_write_disjoint hd.symm _ _ _).mp hz, agrees_write T D (write S A X), ?_⟩
  intro k hS hT
  simp [write, hS, hT]

/-- Squaring an odd occupation transition would require its two distinct
occupation patterns to hold simultaneously on its support. -/
theorem unit_nil (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K))
    (A B : Config d) (hs : Odd (changes π S A B).card) : unit π S A B * unit π S A B = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro f
  funext X
  rw [← Matrix.mulVec_mulVec, unit_action]
  by_cases h : agrees S X A
  · have hno : ¬ agrees S (write S B X) A := by
      intro hba
      have hb := agrees_write S B X
      have hem : changes π S A B = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨hk,hn⟩ := Finset.mem_filter.mp hk
        exact hn (congrArg (π k) ((hba k hk).symm.trans (hb k hk)))
      simp [hem] at hs
    simp [h, unit_action, hno]
  · simp [h]

end FermionDephasing.Proofs.Renyi1.Supported
