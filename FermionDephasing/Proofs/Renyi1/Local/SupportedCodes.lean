import FermionDephasing.Proofs.Renyi1.Local.SupportedProbe

/-! A common finite set indexes matrix-unit expansions on regions of different
sizes. Unused codes and zero local matrix entries give zero operators. -/

open Matrix Classical
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs.Renyi1.Supported
open Graded

variable {K C : ℕ} {d : Fin K → Type} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    [∀ k, Nonempty (d k)]

abbrev LevelPair (d : Fin K → Type) (S : Finset (Fin K)) := Level d S × Level d S

def encode (S : Finset (Fin K)) (hC : Fintype.card (LevelPair d S) ≤ C) : LevelPair d S ↪ Fin C :=
  (Fintype.equivFin (LevelPair d S)).toEmbedding.trans (Fin.castLEEmb hC)

def decode (S : Finset (Fin K)) (hC : Fintype.card (LevelPair d S) ≤ C) (t : Fin C) :
    LevelPair d S := Function.invFun (encode S hC) t

def codeCoeff (S : Finset (Fin K)) (hC : Fintype.card (LevelPair d S) ≤ C)
    (M : Matrix (Level d S) (Level d S) ℂ) (t : Fin C) : ℂ :=
  M (decode S hC t).1 (decode S hC t).2

def codeUnit (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K))
    (hC : Fintype.card (LevelPair d S) ≤ C) (M : Matrix (Level d S) (Level d S) ℂ)
    (t : Fin C) : Matrix (Config d) (Config d) ℂ :=
  if t ∈ Set.range (encode S hC) ∧ codeCoeff S hC M t ≠ 0 then
    unit π S (extend S (decode S hC t).1) (extend S (decode S hC t).2) else 0

theorem codeUnit_cases (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K))
    (hC : Fintype.card (LevelPair d S) ≤ C) (M : Matrix (Level d S) (Level d S) ℂ)
    (ho : IsOdd π S M) (t : Fin C) :
    codeUnit π S hC M t = 0 ∨
      let u := decode S hC t
      M u.1 u.2 ≠ 0 ∧ Odd (changes π S (extend S u.1) (extend S u.2)).card ∧
        codeUnit π S hC M t = unit π S (extend S u.1) (extend S u.2) := by
  by_cases h : t ∈ Set.range (encode S hC) ∧ codeCoeff S hC M t ≠ 0
  · exact Or.inr ⟨h.2, ho _ _ h.2, ite_eq_left h⟩
  · exact Or.inl (ite_eq_right h)

theorem probe_eq_codes (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K))
    (hC : Fintype.card (LevelPair d S) ≤ C) (M : Matrix (Level d S) (Level d S) ℂ) :
    localProbe π S M = ∑ t, codeCoeff S hC M t • codeUnit π S hC M t := by
  classical
  let e := encode S hC
  let f := fun t => codeCoeff S hC M t • codeUnit π S hC M t
  have hor (p : LevelPair d S) :
      f (e p) = M p.1 p.2 • unit π S (extend S p.1) (extend S p.2) := by
    have hp : decode S hC (e p) = p := Function.leftInverse_invFun e.injective p
    have he : e p ∈ Set.range (encode S hC) := ⟨p,rfl⟩
    by_cases h : M p.1 p.2 = 0
    · simp only [f, codeUnit, codeCoeff, hp, h, zero_smul]
    · simp only [f, codeUnit, codeCoeff, hp, he, true_and, ite_eq_left h]
  have hoff (t : Fin C) (ht : t ∉ Finset.univ.image e) : f t = 0 := by
    have hr : t ∉ Set.range (encode S hC) := by
      rintro ⟨p,rfl⟩
      exact ht (Finset.mem_image_of_mem e (Finset.mem_univ p))
    simp only [f, codeUnit, hr, false_and, ite_false, smul_zero]
  rw [probe_eq_sum]
  calc
    _ = ∑ p, f (e p) := Finset.sum_congr rfl fun p _ => (hor p).symm
    _ = ∑ t ∈ Finset.univ.image e, f t := (Finset.sum_image e.injective.injOn).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ _) fun t _ ht => hoff t ht

/-- A code fixes the entire enlarged region and changes only cells in the
original region of a probe. -/
theorem codeUnit_entries (π : (k : Fin K) → d k → Bool) {S T : Finset (Fin K)}
    (hST : S ⊆ T) (hC : Fintype.card (LevelPair d T) ≤ C) (M : Matrix (Level d S) (Level d S) ℂ)
    (ho : IsOdd π S M) (t : Fin C) (X Y : Config d)
    (hn : codeUnit π T hC (expand S T M) t X Y ≠ 0) :
    agrees T X (extend T (decode T hC t).1) ∧ agrees T Y (extend T (decode T hC t).2) ∧
      agrees Sᶜ X Y := by
  rcases codeUnit_cases π T hC _ (expand_odd π hST ho) t with hz | ⟨hm,_,he⟩
  · simp [hz] at hn
  rw [he] at hn
  let A := extend T (decode T hC t).1
  let B := extend T (decode T hC t).2
  have h : agrees T X A ∧ write T B X = Y := by
    by_contra h
    change unit π T A B X Y ≠ 0 at hn
    simp [unit, h] at hn
  have hb : agrees T Y B := h.2 ▸ agrees_write T B X
  refine ⟨h.1,hb,?_⟩
  intro k hk
  by_cases ht : k ∈ T
  · exact (h.1 k ht).trans ((expand_stable hm k (Finset.mem_sdiff.mpr ⟨ht,Finset.mem_compl.mp hk⟩)).trans (hb k ht).symm)
  · rw [← h.2]; simp [write, ht]

omit [∀ k, DecidableEq (d k)] [∀ k, Nonempty (d k)] in
theorem levelPair_card_le (S : Finset (Fin K)) (D : ℕ) (hd : ∀ k, Fintype.card (d k) ≤ D) :
    Fintype.card (LevelPair d S) ≤ (D ^ S.card) ^ 2 := by
  have hl : Fintype.card (Level d S) ≤ D ^ S.card := by
    rw [Fintype.card_pi]
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun (k : S) _ => hd k)
  rw [Fintype.card_prod, pow_two]
  exact Nat.mul_le_mul hl hl

end FermionDephasing.Proofs.Renyi1.Supported
