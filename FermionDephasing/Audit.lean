import FermionDephasing
import FermionDephasing.Audit.GeneralizedRenyi1

open FermionDephasing

run_cmd do
  Audit.check
    #[``generalizedRenyi1, ``onsiteRenyi1_odd, ``onsiteRenyi1_hopping,
      ``renyiTwoSpectrum, ``gaussianTail, ``gaussianCellLimit, ``gaussianRapidTail]
    #[]
    (some `FermionDephasing)
