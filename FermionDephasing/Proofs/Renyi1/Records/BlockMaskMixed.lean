import FermionDephasing.Proofs.Renyi1.Records.BlockMask
import FermionDephasing.Proofs.Renyi1.Records.BlockMaskMoments

/-! The shared-mask entropy estimate for the concrete operator made from
finite independent records. -/

noncomputable section
open Matrix Renyi1
open scoped Matrix

namespace FermionDephasing.Proofs.Renyi1.BlockRecords

variable {M : ℕ} {σ : Type} {β : Fin M → Type}
  [∀ k, Fintype (β k)] [∀ k, Nonempty (β k)]
variable (R : BlockRecords (Fin M) β) (branch : (k : Fin M) → σ → β k → σ)
variable (base : σ → Fin M → Matrix (R.Space []) (R.Space []) ℂ) (mass : σ → ℝ)

open Classical in
/-- Born weights of the branch projections. A mass-zero state uses one
deterministic outcome in its conditional probability distribution. -/
def branchProbability (k : Fin M) (φ : σ) (x : β k) : ℝ :=
  if mass φ = 0 then
    if x = Classical.choice (inferInstance : Nonempty (β k)) then 1 else 0
  else mass (branch k φ x) / mass φ

omit [∀ k, Fintype (β k)] in
private theorem prob_nonneg (hm : ∀ ψ, 0 ≤ mass ψ) (k : Fin M) (φ : σ) (x : β k) :
    0 ≤ branchProbability branch mass k φ x := by
  classical
  unfold branchProbability
  split
  · split <;> norm_num
  · exact div_nonneg (hm _) (hm _)

theorem branchProbability_total (hs : ∀ k φ, ∑ x, mass (branch k φ x) = mass φ) (k : Fin M) (φ : σ) :
    ∑ x, branchProbability branch mass k φ x = 1 := by
  classical
  by_cases h : mass φ = 0
  · simp [branchProbability, h]
  · simp only [branchProbability, ite_eq_right h, ← Finset.sum_div, hs, div_self h]

omit [∀ k, Nonempty (β k)] in
private theorem row_zero (hm : ∀ ψ, 0 ≤ mass ψ)
    (hs : ∀ k φ, ∑ x, mass (branch k φ x) = mass φ)
    (hz : ∀ φ j, mass φ = 0 → base φ j = 0)
    (L : List (Fin M)) (φ : σ) (j : Fin M) (hφ : mass φ = 0) :
    R.row branch base L φ j = 0 := by
  induction L generalizing φ with
  | nil => exact hz φ j hφ
  | cons k L ih =>
    have null (x) : mass (branch k φ x) = 0 :=
      le_antisymm ((Finset.single_le_sum (fun a _ => hm (branch k φ a)) (Finset.mem_univ x)).trans_eq
        ((hs k φ).trans hφ)) (hm _)
    by_cases hk : k = j
    · simp [row, hk, ih φ hφ]
    · simp [row, hk, fun x => ih (branch k φ x) (null x)]

/-- Shared-mask bound in the mixed-state proof. A terminal entropy row input
is only needed for unrecorded conditional states. Arbitrary reference
matrices and zero-probability branches are covered. -/
theorem mixedMask (J : Finset (Fin M)) {ε : ℝ} (hε₁ : ε ≤ 1)
    (c : (k : Fin M) → β k → β k → ℂ) (δ : Fin M → ℝ)
    (hδ : ∀ k, 0 < δ k) (hscale : ∀ k, ε * (Fintype.card (β k) : ℝ)^2 ≤ δ k)
    (overlap : ∀ k x y, δ k ≤ ‖c k x y‖)
    (iso : ∀ k L x, (R.insert k L x)ᴴ * R.insert k L x = 1)
    (gram : ∀ k L x y, (R.insert k L x)ᴴ * R.insert k L y = c k x y • 1)
    (hm : ∀ φ, 0 ≤ mass φ) (hs : ∀ k φ, ∑ x, mass (branch k φ x) = mass φ)
    (hz : ∀ φ j, mass φ = 0 → base φ j = 0)
    (comm : ∀ k l φ x y, branch k (branch l φ y) x = branch l (branch k φ x) y)
    (add : ∀ k j φ, k ≠ j → (∑ x, base (branch k φ x) j) = base φ j)
    (H : σ → ℝ) (hH : ∀ φ, 0 ≤ H φ)
    (hcond : ∀ k φ, ∑ x, branchProbability branch mass k φ x * H (branch k φ x) ≤ H φ)
    (hrow : ∀ (T : Finset (Fin M)) φ,
      (∑ j ∈ T, (traceNorm (base φ j) / mass φ)^2) ≤ 1 + 2*√(2*(T.card : ℝ)*H φ))
    (r : Fin M → ℝ) (hr : ∀ k, 0 ≤ r k ∧ r k < ε)
    (ψ : σ) (hψ : mass ψ = 1) :
    (∑ j ∈ J, maskWeight J.toList r ε j * traceNorm (R.row branch base J.toList ψ j)^2) ≤
      1 + 2*√(2*(∑ j ∈ J, r j)*H ψ) := by
  classical
  let p := branchProbability branch mass
  let Q := fun L φ j => traceNorm (R.row branch base L φ j) / mass φ
  have hp (k φ x) : 0 ≤ p k φ x := prob_nonneg branch mass hm k φ x
  have hprob (k φ) : ∑ x, p k φ x = 1 := branchProbability_total branch mass hs k φ
  have hQ (L φ j) : 0 ≤ Q L φ j := div_nonneg (rectangularTraceNorm_nonneg _) (hm _)
  have step (L φ k j) (hkj : k ≠ j) (u : ℝ) (hu : 0 ≤ u) (huε : u < ε) :
      Q (k::L) φ j * √(1-u^2/ε^2) ≤
        (1-u)*(∑ x, p k φ x * Q L (branch k φ x) j) + u*Q L φ j := by
    have hu₁ := sub_nonneg.mpr (huε.le.trans hε₁)
    by_cases hφ : mass φ = 0
    · have hn : 0 ≤ (1-u)*(∑ x, p k φ x * Q L (branch k φ x) j) :=
        mul_nonneg hu₁ (Finset.sum_nonneg fun x _ => mul_nonneg (hp k φ x) (hQ L (branch k φ x) j))
      simpa only [Q, hφ, div_zero, zero_mul, mul_zero, add_zero] using hn
    have avg : (∑ x, p k φ x * Q L (branch k φ x) j) * mass φ =
        ∑ x, traceNorm (R.row branch base L (branch k φ x) j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [p, Q, branchProbability]
      rw [ite_eq_right hφ]
      by_cases hx : mass (branch k φ x) = 0
      · rw [R.row_zero branch base mass hm hs hz _ _ _ hx]
        simp [hx]
      · field_simp
    have raw := R.erasureStep branch base L φ k j hkj comm add (c k) (iso k L) (gram k L)
      (hδ k) hu huε (hscale k) (overlap k)
    rw [← avg] at raw
    let S := ∑ x, p k φ x * Q L (branch k φ x) j
    calc
      _ = (traceNorm (R.row branch base (k::L) φ j) * √(1-u^2/ε^2)) / mass φ := by
        dsimp only [Q]; ring
      _ ≤ ((1-u)*(S*mass φ) + u*traceNorm (R.row branch base L φ j))/mass φ :=
        div_le_div_of_nonneg_right raw (hm φ)
      _ = (1-u)*S + u * Q L φ j := by
        change _ = (1-u)*S + u * (_ / mass φ)
        field_simp
  let joint := maskExpectation p branch r (fun T φ => ∑ j ∈ T, Q [] φ j ^ 2) J.toList J ψ
  have mask : (∑ j ∈ J, maskWeight J.toList r ε j * traceNorm (R.row branch base J.toList ψ j)^2) ≤
      joint := by
    simpa only [Q,hψ,div_one,joint] using sharedMaskExpectation Q p branch hε₁ hp hprob hQ
      (fun L φ k => by change _ / _ = _ / _; rw [R.row_self branch base L φ k (iso k L)])
      step J.toList J r (fun k _ => hr k) ψ
  have v := maskEntropyRow p branch r hp hprob (fun k => ⟨(hr k).1, (hr k).2.le.trans hε₁⟩)
    H hH hcond (Q []) (fun T φ => hrow T φ) J ψ
  exact mask.trans v

end FermionDephasing.Proofs.Renyi1.BlockRecords
