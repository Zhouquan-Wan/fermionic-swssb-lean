import FermionDephasing.Proofs.Fock

/-! Onsite fermion-odd probes shared by the correlator bounds. -/

noncomputable section
open Matrix Renyi1
namespace FermionDephasing.Proofs

/-- General odd operator of one fermionic mode in the occupation basis. -/
def onsiteOddProbe {V : ℕ} (α β : Fin V → ℂ) (i : Fin V) : Matrix (Config V) (Config V) ℂ :=
  α i • annih i + β i • (annih i)ᴴ

end FermionDephasing.Proofs
