import FermionDephasing.Proofs.Renyi2.PhysicalChannels
import FermionDephasing.Proofs.Renyi2.NambuTail
import FermionDephasing.Proofs.Renyi2.MajoranaTailBlocks
import FermionDephasing.Proofs.Renyi2.TailGeometry

/-! The measured Majorana tail and its relation to the normalized Nambu
block. All exterior comparisons discard coincident endpoints. -/
noncomputable section
open Matrix Filter Topology Renyi2 Renyi2.Slater
open FermionDephasing.Proofs.Renyi2.Nambu FermionDephasing.Proofs.TailGeometry
namespace FermionDephasing.Proofs.Hirsch

variable {V : ℕ}

private def meanBlock (g : ℝ) (ψ : Config V → ℂ) (i j : Fin V) : ℝ :=
  ∑ s, law g ψ s * blockWeight (filteredCovariance (field g s) ψ) i j

private theorem field_average (D : Fin V → Fin V → ℕ) (R : ℕ) (g : ℝ) (ψ : Config V → ℂ) :
    finiteExterior D R (meanBlock g ψ) =
      2 * meanExterior (fun a b => D a.1 b.1) R (law g ψ) (field g) ψ := by
  change finiteExterior D R (fun i j => ∑ s, law g ψ s * blockWeight (filteredCovariance (field g s) ψ) i j) = _
  rw [finiteExterior_sum]
  simp only [block_exterior,meanExterior,Finset.mul_sum,mul_left_comm]

theorem average_exterior {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (D : Fin V → Fin V → ℕ) (hD : ∀ i, D i i = 0) (R : ℕ) :
    finiteExterior D R (axisAverage g ψ) = (2 * Real.exp (2*g)) *
      meanExterior (fun a b => D a.1 b.1) R (law g ψ) (field g) ψ := by
  have h (i j : Fin V) (hij : i ≠ j) : axisAverage g ψ i j = Real.exp (2*g) * meanBlock g ψ i j := by
    simpa only [meanBlock,blockWeight,component,Complex.sq_norm] using averaged_formula hg ψ hn hij
  rw [exterior_congr D hD R h,exterior_smul,field_average]
  ring

private theorem exterior_mono_offsite (D : Fin V → Fin V → ℕ) (hD : ∀ i, D i i = 0)
    (R : ℕ) {f g : Fin V → Fin V → ℝ} (hab : ∀ i j, i ≠ j → f i j ≤ g i j) :
    finiteExterior D R f ≤ finiteExterior D R g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases he : i = j
  · simp [he,hD]
  · split_ifs <;> simp [hab i j he]

theorem axis_exterior {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (D : Fin V → Fin V → ℕ) (hD : ∀ i, D i i = 0) (R : ℕ) (a b : Bool) :
    (1-Real.exp (-g))^2 * finiteExterior D R (axisAverage g ψ) ≤
        finiteExterior D R (majoranaPair g ψ a b) ∧
      finiteExterior D R (majoranaPair g ψ a b) ≤
        (1+Real.exp (-g))^2 * finiteExterior D R (axisAverage g ψ) := by
  rw [← exterior_smul,← exterior_smul]
  exact ⟨exterior_mono_offsite D hD R fun i j hij => (axis_comparison hg ψ hn a b hij).1,
    exterior_mono_offsite D hD R fun i j hij => (axis_comparison hg ψ hn a b hij).2⟩

variable {d orb : ℕ} [NeZero orb] {g β : ℝ} {T₀ : ℕ → ℝ}
variable (ψ : (n : ℕ) → Config (Fintype.card (Lattice d orb n)) → ℂ)
variable (hn : ∀ n, mass (ψ n) = 1) (hp : ∀ n, IsPureGaussian (ψ n))
variable (hβ : 0 < β)
variable (hlim : ∀ R, 0 < R → Tendsto (fun n =>
  finiteExterior (@euclideanModeDist d orb n) R (bareWeight (ψ n))) atTop (𝓝 (T₀ R)))
variable (hbare : PowerTail T₀ β)
omit [NeZero orb] in
private theorem euclidean_self (n : ℕ) (i : Modes d orb n) : euclideanModeDist i i = 0 := by
  simp [euclideanModeDist,euclideanCellDist]

include hn hp hβ hlim hbare

theorem average_eventual (hg : 0 ≤ g) :
    FinitePowerTail (fun n R => finiteExterior (@euclideanModeDist d orb n) R (axisAverage g (ψ n))) β := by
  let idx := fun (n : ℕ) (a : Modes d orb n × Bool) => a.1
  have he (n R : ℕ) : finiteExterior (@euclideanModeDist d orb n) R (bareWeight (ψ n)) =
      tailNorm (fun i j => euclideanModeDist (idx n i) (idx n j)) R (covariance (ψ n))^2 :=
    bare_exterior _ (euclidean_self _) _ _
  have hc := clean_box_bounds idx (fun n => covariance (ψ n)) hβ.le
    (fun R hR => by simpa only [he] using hlim R hR) hbare
  obtain ⟨c,C,hc',hC,ht⟩ := meanExterior_eventual ψ (fun n => law g (ψ n)) (fun _ => field g) hn hp
    (fun n s => (law_pos _ (hn n) s).le) (fun n => law_total hg _ (hn n))
    (Real.arcosh_nonneg (Real.one_le_exp hg)) (fun _ => field_bound hg) hβ hc
  have hbox : FinitePowerTail (fun n R => finiteExterior (@modeDist d orb n) R (meanBlock g (ψ n))) β := by
    refine ⟨2*c,2*C,by positivity,by positivity,?_⟩
    filter_upwards [ht] with R hR
    filter_upwards [hR] with n hh
    rw [field_average]
    constructor <;> rw [mul_assoc] <;> gcongr
    · exact hh.1
    · exact hh.2
  obtain ⟨l,u,hl,hu,he⟩ := observed_euclidean_bounds (fun n (i : Modes d orb n) => i)
    (fun n => meanBlock g (ψ n)) (fun n i j => Finset.sum_nonneg fun s _ =>
      mul_nonneg (law_pos _ (hn n) s).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hβ.le hbox
  refine ⟨Real.exp (2*g)*l,Real.exp (2*g)*u,by positivity,by positivity,?_⟩
  filter_upwards [he] with R hR
  filter_upwards [hR] with n hh
  have eq : finiteExterior (@euclideanModeDist d orb n) R (axisAverage g (ψ n)) =
      Real.exp (2*g) * finiteExterior (@euclideanModeDist d orb n) R (meanBlock g (ψ n)) := by
    rw [average_exterior hg _ (hn n) _ (euclidean_self _) _,field_average]
    ring
  rw [eq]
  exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh.1 (Real.exp_pos _).le,
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh.2 (Real.exp_pos _).le⟩

end FermionDephasing.Proofs.Hirsch
