import AdS5CFT4.SUSY.ChargePrimaryMatrix
import AdS5CFT4.SUSY.AllChargeStringSquare

/-! # First genuinely three-channel SG×R⁴ interference
For twist eight the 2222, 2233 and 2244 projectors contain the actual
twist-four and twist-six descendants. Compare their independent OPE
residues to the closed all-charge projection; no diagonal basis or
explicit eigenvectors of a three-by-three interaction matrix. -/
namespace AdS5CFT4.SUSY.BlockJet

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

theorem twist8_sg: primary sCoef 0 2 0= -1/49 ∧ primary sCoef 1 2 0=1/7 ∧ primary sCoef 2 2 0= -4/21:=by decide +kernel
theorem twist8_r: primary cCoef 0 2 0= -1000/11 ∧ primary cCoef 1 2 0=8000/11 ∧ primary cCoef 2 2 0= -12000/11:=by decide +kernel

/-- All three charge rows of the measured projector; ratios cancel their
common single-particle normalization, the measured free Gram remains in
'StringTowers.observed'. -/
theorem twist8_cut {r:ℕ}(h:r≤2):
    2*(((primary sCoef r 2 0)/(primary cCoef r 2 0):ℚ):ℝ)*StringTowers.observed 2 r=
    StringTowers.single 2 (r+2):=by
  rw [StringTowers.taken_square h]
  interval_cases r <;>
    norm_num [twist8_sg.1,twist8_sg.2.1,twist8_sg.2.2,twist8_r.1,twist8_r.2.1,twist8_r.2.2,
      StringTowers.single,StringTowers.square,StringTowers.κ,StringTowers.k3,StringTowers.k5]

#print axioms twist8_sg
#print axioms twist8_cut
end AdS5CFT4.SUSY.BlockJet
