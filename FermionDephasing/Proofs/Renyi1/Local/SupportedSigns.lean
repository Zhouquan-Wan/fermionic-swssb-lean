import FermionDephasing.Proofs.Renyi1.Local.GradedConfig

/-! Fermionic signs of matrix units supported on arbitrary subsets of an
ordered cell lattice. The string excludes the changed-parity cells; including
the remaining interior parities fixes one constant sign on each matrix unit. -/

open scoped BigOperators
noncomputable section
namespace FermionDephasing.Proofs.Renyi1.Supported
open Graded

variable {K : ℕ} {d : Fin K → Type}

def agrees (S : Finset (Fin K)) (X A : Config d) : Prop := ∀ k ∈ S, X k = A k

def write (S : Finset (Fin K)) (A X : Config d) : Config d :=
  fun k => if k ∈ S then A k else X k

def changes (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K)) (A B : Config d) :=
  S.filter fun k => π k (A k) ≠ π k (B k)

theorem changes_comm (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K)) (A B : Config d) :
    changes π S A B = changes π S B A := by ext k; simp [changes, ne_comm]

theorem agrees_write (S : Finset (Fin K)) (A X : Config d) : agrees S (write S A X) A :=
  fun _ hk => ite_eq_left hk

theorem write_restore {S : Finset (Fin K)} {A X : Config d} (B : Config d) (h : agrees S X A) :
    write S A (write S B X) = X := by
  funext k; by_cases hk : k ∈ S <;> simp [write, hk, h k]

theorem write_comm {S T : Finset (Fin K)} (hd : Disjoint S T) (A B X : Config d) :
    write S A (write T B X) = write T B (write S A X) := by
  funext k
  by_cases hs : k ∈ S
  · simp [write, hs, Finset.disjoint_left.mp hd hs]
  · simp [write, hs]

theorem agrees_write_disjoint {S T : Finset (Fin K)} (hd : Disjoint S T) (A B X : Config d) :
    agrees S (write T B X) A ↔ agrees S X A := by
  have h (k : Fin K) (hk : k ∈ S) : write T B X k = X k :=
    ite_eq_right (Finset.disjoint_left.mp hd hk)
  constructor <;> intro ha k hk
  · exact (h k hk).symm.trans (ha k hk)
  · rw [h k hk]; exact ha k hk

private def χ (b : Bool) : ℂ := if b then -1 else 1

def sign (π : (k : Fin K) → d k → Bool) (F : Finset (Fin K)) (X : Config d) : ℂ :=
  ∏ k : Fin K, ∏ l : Fin K, if k ∈ F ∧ l ∉ F ∧ l < k then χ (π l (X l)) else 1

/-- Keep only parity factors on the indicated cells. -/
def onRegion (π : (k : Fin K) → d k → Bool) (R : Finset (Fin K)) (k : Fin K) (x : d k) : Bool :=
  if k ∈ R then π k x else false

/-- The internal factor of the Jordan–Wigner string depends only on the local
occupation pattern. The exterior factor is the usual string outside the support. -/
theorem sign_split (π : (k : Fin K) → d k → Bool) (S F : Finset (Fin K)) (X Y : Config d)
    (h : agrees S X Y) : sign π F X = sign (onRegion π S) F Y * sign (onRegion π Sᶜ) F X := by
  unfold sign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro k _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro l _
  by_cases he : k ∈ F ∧ l ∉ F ∧ l < k <;> by_cases hl : l ∈ S <;> simp [he, hl, onRegion, χ, h l]

private def exchange (S T : Finset (Fin K)) : ℂ :=
  ∏ k : Fin K, ∏ l : Fin K, if k ∈ S ∧ l ∈ T ∧ l < k then -1 else 1

private theorem χ_sq (x : Bool) : χ x * χ x = 1 := by cases x <;> simp [χ]
private theorem χ_star (x : Bool) : star (χ x) = χ x := by cases x <;> simp [χ]

theorem sign_sq (π : (k : Fin K) → d k → Bool) (F : Finset (Fin K)) (X : Config d) :
    sign π F X * sign π F X = 1 := by
  simp +contextual [sign, ← Finset.prod_mul_distrib, mul_ite, χ_sq]

theorem sign_star (π : (k : Fin K) → d k → Bool) (F : Finset (Fin K)) (X : Config d) :
    star (sign π F X) = sign π F X := by simp [sign, apply_ite star, χ_star]

theorem sign_norm (π : (k : Fin K) → d k → Bool) (F : Finset (Fin K)) (X : Config d) :
    ‖sign π F X‖ = 1 := by
  have h := congrArg norm (sign_sq π F X)
  rw [norm_mul, norm_one] at h
  nlinarith [norm_nonneg (sign π F X)]

theorem sign_own_write (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K)) (A B X : Config d)
    (ha : agrees S X A) :
    sign π (changes π S A B) (write S B X) = sign π (changes π S A B) X := by
  apply Finset.prod_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro l _
  split
  · rename_i h
    by_cases hl : l ∈ S
    · have hp : π l (A l) = π l (B l) := by
        by_contra hp
        exact h.2.1 (Finset.mem_filter.mpr ⟨hl,hp⟩)
      simp [write, hl, ha l hl, hp]
    · simp [write, hl]
  · rfl

private theorem sign_other_write (π : (k : Fin K) → d k → Bool) (F T : Finset (Fin K))
    (hd : Disjoint F T) (A B X : Config d) (ha : agrees T X A) :
    sign π F (write T B X) = exchange F (changes π T A B) * sign π F X := by
  unfold sign exchange
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  by_cases ht : l ∈ T
  · have hF := Finset.disjoint_right.mp hd ht
    by_cases hK : k ∈ F <;> by_cases hlt : l < k <;>
      cases h₁ : π l (A l) <;> cases h₂ : π l (B l) <;>
      simp [changes, write, ht, hF, hK, hlt, ha l ht, h₁, h₂, χ]
  · simp [changes, write, ht]

private theorem exchange_pair (S T : Finset (Fin K)) (hd : Disjoint S T) :
    exchange S T * exchange T S = (-1 : ℂ) ^ (S.card * T.card) := by
  unfold exchange
  rw [show (∏ l : Fin K, ∏ k : Fin K, if l ∈ T ∧ k ∈ S ∧ k < l then (-1 : ℂ) else 1) =
      ∏ k : Fin K, ∏ l : Fin K, if l ∈ T ∧ k ∈ S ∧ k < l then -1 else 1 from Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ k : Fin K, if k ∈ S then (∏ l : Fin K, if l ∈ T then (-1 : ℂ) else 1) else 1 := by
      apply Finset.prod_congr rfl
      intro k _
      rw [← Finset.prod_mul_distrib]
      by_cases hk : k ∈ S
      · rw [ite_eq_left hk]
        apply Finset.prod_congr rfl
        intro l _
        by_cases hl : l ∈ T
        · have hne : k ≠ l := fun h => Finset.disjoint_left.mp hd hk (h ▸ hl)
          rcases lt_or_gt_of_ne hne with h | h <;> simp [hk, hl, h, not_lt_of_gt h]
        · simp [hk, hl]
      · simp [hk]
    _ = _ := by simp [Finset.prod_ite_mem, ← pow_mul, Nat.mul_comm]

private theorem exchange_sq (S T : Finset (Fin K)) : exchange S T * exchange S T = 1 := by
  simp +contextual [exchange, ← Finset.prod_mul_distrib, mul_ite]

/-- For disjoint odd transitions the two orders of application have opposite
signs. Each pair of changed cells contributes once, irrespective of how the
two supports are interleaved in the ordering. -/
theorem exchange_signs (π : (k : Fin K) → d k → Bool) {S T : Finset (Fin K)} (hd : Disjoint S T)
    (A B C D X : Config d) (hX : agrees S X A) (hY : agrees T X C)
    (hs : Odd (changes π S A B).card) (ht : Odd (changes π T C D).card) :
    sign π (changes π S A B) X * sign π (changes π T C D) (write S B X) +
      sign π (changes π T C D) X * sign π (changes π S A B) (write T D X) = 0 := by
  let F := changes π S A B
  let G := changes π T C D
  have hf : F ⊆ S := Finset.filter_subset _ _
  have hg : G ⊆ T := Finset.filter_subset _ _
  have he := exchange_pair F G (hd.mono hf hg)
  rw [(hs.mul ht).neg_one_pow] at he
  have hx := exchange_sq F G
  have hadd : exchange G F + exchange F G = 0 := by
    linear_combination (exchange F G) * he - (exchange G F) * hx
  rw [sign_other_write π G S (hd.symm.mono_left hg) A B X hX,
    sign_other_write π F T (hd.mono_left hf) C D X hY]
  change sign π F X * (exchange G F * sign π G X) + sign π G X * (exchange F G * sign π F X) = 0
  linear_combination (sign π F X * sign π G X) * hadd

end FermionDephasing.Proofs.Renyi1.Supported
