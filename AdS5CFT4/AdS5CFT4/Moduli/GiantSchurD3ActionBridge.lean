import AdS5CFT4.Moduli.GiantSchurInstantonOverlap
import AdS5CFT4.Moduli.D3GiantEuclideanAction
open Real MeasureTheory
namespace AdS5CFT4.Moduli.GiantSchurInstantonOverlap
noncomputable section
open AdS5CFT4.Moduli.D3GiantEuclideanCalibration (p physical_actions)
def sphereAction(N J:ℕ):ℝ:=(N:ℝ)*(∫ u in 0..((J:ℝ)/N),p (-1) ((J:ℝ)/N) u)
def dualAction(N J:ℕ):ℝ:=(N:ℝ)*(∫ u in 0..((J:ℝ)/N),p 1 ((J:ℝ)/N) u)
/-- Exact bounds relate the actual finite-N normalized trace/column-hook
Gram overlap to the sum of the two independently calibrated radial D3
segment actions. The measured Schur Gram input is the U(N) free ensemble. -/
theorem actual_D3_Schur_exponent{N J:ℕ}(hJ:0<J)(hJN:J<N):
 sphereAction N J+dualAction N J-h ((J:ℝ)/N)/2≤ -log (overlap N J) ∧
 -log (overlap N J)≤sphereAction N J+dualAction N J+log (J:ℝ)/2:=by
 have np:0<(N:ℝ):=by exact_mod_cast hJ.trans hJN
 have jp:0<(J:ℝ)/N:=by positivity
 have j1:(J:ℝ)/N<1:=(div_lt_iff₀ np).mpr (by simpa only [one_mul] using (show (J:ℝ)<N by exact_mod_cast hJN))
 obtain ⟨a,b⟩:=physical_actions (N:=(N:ℝ)) jp j1
 exact physical_bridge hJ hJN (sphereAction N J) (dualAction N J) a b
#print axioms actual_D3_Schur_exponent
end
end AdS5CFT4.Moduli.GiantSchurInstantonOverlap
