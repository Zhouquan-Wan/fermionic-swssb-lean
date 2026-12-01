import FermionDephasing.Proofs.Renyi1.Local.SupportedUnits
import QICLean.Analysis.JordanBlockPower

/-! Graded local operators in an arbitrary region. Enlarging the region
extends its local coefficient matrix by the identity on the extra cells. -/

open Matrix Classical
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs.Renyi1.Supported
open Graded
variable {K : ℕ} {d : Fin K → Type} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    [∀ k, Nonempty (d k)]

abbrev Level (d : Fin K → Type) (S : Finset (Fin K)) := (k : S) → d k.val

def restrict (S : Finset (Fin K)) (X : Config d) : Level d S := fun k => X k.val

def extend (S : Finset (Fin K)) (a : Level d S) : Config d :=
  fun k => if hk : k ∈ S then a ⟨k,hk⟩ else Classical.arbitrary (d k)

@[simp] theorem restrict_extend (S : Finset (Fin K)) (a : Level d S) :
    restrict S (extend S a) = a := by funext k; simp [restrict, extend]

theorem agrees_iff_restrict (S : Finset (Fin K)) (X A : Config d) :
    agrees S X A ↔ restrict S X = restrict S A := by
  constructor
  · intro h; exact funext fun k => h k.val k.property
  · intro h k hk; exact congrFun h ⟨k,hk⟩

theorem restrict_eq_of_subset {S T : Finset (Fin K)} (hST : S ⊆ T)
    {X Y : Config d} (h : restrict T X = restrict T Y) : restrict S X = restrict S Y :=
  funext fun k => congrFun h ⟨k.val, hST k.property⟩

theorem changes_congr (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K))
    {A B X Y : Config d} (ha : restrict S A = restrict S X) (hb : restrict S B = restrict S Y) :
    changes π S A B = changes π S X Y := by
  ext k
  by_cases hk : k ∈ S
  · simp [changes, hk, (agrees_iff_restrict S A X).mpr ha k hk,
      (agrees_iff_restrict S B Y).mpr hb k hk]
  · simp [changes, hk]

def IsOdd (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K))
    (M : Matrix (Level d S) (Level d S) ℂ) : Prop :=
  ∀ a b, M a b ≠ 0 → Odd (changes π S (extend S a) (extend S b)).card

/-- In the occupation basis, the local coefficients acquire only the parity
string for their changed-parity cells. -/
def localProbe (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K))
    (M : Matrix (Level d S) (Level d S) ℂ) : Matrix (Config d) (Config d) ℂ :=
  fun X Y => if agrees Sᶜ X Y then M (restrict S X) (restrict S Y) * sign π (changes π S X Y) X else 0

/-- Every conventional local matrix with only the exterior Jordan–Wigner
string is represented by `localProbe`. The change of local coordinates
preserves each entry norm, so it preserves all zero and parity restrictions. -/
theorem exteriorString_representation (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K))
    (M : Matrix (Level d S) (Level d S) ℂ) :
    ∃ N : Matrix (Level d S) (Level d S) ℂ, (∀ a b, ‖N a b‖ = ‖M a b‖) ∧ ∀ X Y,
      localProbe π S N X Y = if agrees Sᶜ X Y then
        M (restrict S X) (restrict S Y) * sign (onRegion π Sᶜ) (changes π S X Y) X else 0 := by
  refine ⟨fun a b => M a b * sign (onRegion π S) (changes π S (extend S a) (extend S b)) (extend S a),
    fun a b => by simp [norm_mul, sign_norm], ?_⟩
  intro X Y
  by_cases he : agrees Sᶜ X Y
  · have hc := changes_congr π S (restrict_extend S (restrict S X)) (restrict_extend S (restrict S Y))
    have hs := sign_split π S (changes π S X Y) X (extend S (restrict S X))
      ((agrees_iff_restrict ..).mpr (restrict_extend S _).symm)
    simp only [localProbe, ite_eq_left he, hc, hs]
    rw [mul_assoc, ← mul_assoc (sign (onRegion π S) _ _), sign_sq, one_mul]
  · simp [localProbe, he]

theorem localProbe_coeff_le (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K))
    (M : Matrix (Level d S) (Level d S) ℂ) (h : ‖localProbe π S M‖ ≤ 1) (a b : Level d S) :
    ‖M a b‖ ≤ 1 := by
  let X := extend S a
  let Y := extend S b
  have ho : agrees Sᶜ X Y := by
    intro k hk
    simp [X,Y,extend, Finset.mem_compl.mp hk]
  have hl := (Matrix.norm_apply_le_l2_opNorm (localProbe π S M) X Y).trans h
  simpa [localProbe, ho, X, Y, norm_mul, sign_norm] using hl

private theorem write_eq_iff (S : Finset (Fin K)) (X Y : Config d) (b : Level d S) :
    write S (extend S b) X = Y ↔ restrict S Y = b ∧ agrees Sᶜ X Y := by
  constructor
  · rintro rfl
    constructor
    · funext k; simp [restrict, write, extend]
    · intro k hk; simp [write, Finset.mem_compl.mp hk]
  · rintro ⟨hb,ho⟩
    funext k
    by_cases hk : k ∈ S
    · simpa [write, extend, hk, restrict] using (congrFun hb ⟨k,hk⟩).symm
    · simpa [write, hk] using ho k (Finset.mem_compl.mpr hk)

/-- Expansion into the signed occupation matrix units on the region. -/
theorem probe_eq_sum (π : (k : Fin K) → d k → Bool) (S : Finset (Fin K))
    (M : Matrix (Level d S) (Level d S) ℂ) :
    localProbe π S M = ∑ p : Level d S × Level d S,
      M p.1 p.2 • unit π S (extend S p.1) (extend S p.2) := by
  ext X Y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (restrict S X, restrict S Y)]
  · have he := changes_congr π S (restrict_extend S (restrict S X)) (restrict_extend S (restrict S Y))
    simp only [localProbe, unit, agrees_iff_restrict S X, restrict_extend, write_eq_iff, true_and, he]
    by_cases h : agrees Sᶜ X Y <;> simp [h]
  · rintro ⟨a,b⟩ _ hn
    have h : ¬(agrees S X (extend S a) ∧ write S (extend S b) X = Y) := by
      rintro ⟨ha,hb⟩
      exact hn (Prod.ext (by simpa using ((agrees_iff_restrict ..).mp ha).symm)
        ((write_eq_iff S X Y b).mp hb).1.symm)
    simp [unit,h]
  · simp

/-- Matrix on a larger region, diagonal on every additional cell. -/
def expand (S T : Finset (Fin K)) (M : Matrix (Level d S) (Level d S) ℂ) :
    Matrix (Level d T) (Level d T) ℂ :=
  fun a b => if agrees (T \ S) (extend T a) (extend T b) then
    M (restrict S (extend T a)) (restrict S (extend T b)) else 0

theorem expand_stable {S T : Finset (Fin K)} {M : Matrix (Level d S) (Level d S) ℂ}
    {a b : Level d T} (h : expand S T M a b ≠ 0) :
    agrees (T \ S) (extend T a) (extend T b) := by
  by_contra hn; simp [expand, hn] at h

private theorem changes_enlarge (π : (k : Fin K) → d k → Bool)
    {S T : Finset (Fin K)} (hST : S ⊆ T) {X Y : Config d} (he : agrees (T \ S) X Y) :
    changes π T X Y = changes π S X Y := by
  ext k
  by_cases hs : k ∈ S
  · simp [changes, hs, hST hs]
  · by_cases ht : k ∈ T
    · simp [changes, hs, ht, he k (Finset.mem_sdiff.mpr ⟨ht,hs⟩)]
    · simp [changes, hs, ht]

theorem expand_odd (π : (k : Fin K) → d k → Bool) {S T : Finset (Fin K)}
    (hST : S ⊆ T) {M : Matrix (Level d S) (Level d S) ℂ} (ho : IsOdd π S M) :
    IsOdd π T (expand S T M) := by
  intro a b hn
  have he := expand_stable hn
  have hm : M (restrict S (extend T a)) (restrict S (extend T b)) ≠ 0 := by simpa [expand, he] using hn
  rw [changes_enlarge π hST he, ← changes_congr π S (restrict_extend S _) (restrict_extend S _)]
  exact ho _ _ hm

theorem probe_expand (π : (k : Fin K) → d k → Bool) {S T : Finset (Fin K)} (hST : S ⊆ T)
    (M : Matrix (Level d S) (Level d S) ℂ) : localProbe π S M = localProbe π T (expand S T M) := by
  ext X Y
  have hr (Z : Config d) : restrict S (extend T (restrict T Z)) = restrict S Z :=
    restrict_eq_of_subset hST (restrict_extend T _)
  have he : agrees (T \ S) (extend T (restrict T X)) (extend T (restrict T Y)) ↔ agrees (T \ S) X Y := by
    have hx (Z : Config d) := restrict_eq_of_subset (Finset.sdiff_subset : T \ S ⊆ T)
      (restrict_extend T (restrict T Z))
    simp only [agrees_iff_restrict, hx]
  have hsplit : agrees Sᶜ X Y ↔ agrees Tᶜ X Y ∧ agrees (T \ S) X Y := by
    constructor
    · intro h
      exact ⟨fun k hk => h k (Finset.mem_compl.mpr fun hs => Finset.mem_compl.mp hk (hST hs)),
        fun k hk => h k (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hk).2)⟩
    · rintro ⟨h₁,h₂⟩ k hk
      by_cases ht : k ∈ T
      · exact h₂ k (Finset.mem_sdiff.mpr ⟨ht,Finset.mem_compl.mp hk⟩)
      · exact h₁ k (Finset.mem_compl.mpr ht)
  by_cases h₁ : agrees Tᶜ X Y <;> by_cases h₂ : agrees (T \ S) X Y <;>
    simp [localProbe, expand, hsplit, h₁, h₂, he, hr, changes_enlarge π hST]

end FermionDephasing.Proofs.Renyi1.Supported
