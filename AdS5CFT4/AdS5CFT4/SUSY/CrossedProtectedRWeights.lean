import AdS5CFT4.SUSY.LightconeStressNormalization
import AdS5CFT4.SUSY.RChannelStressCrossCoefficients
import AdS5CFT4.Protected.MixedBFEqualPairOPE
import AdS5CFT4.Protected.Mixed22ppRelativeAction
import AdS5CFT4.Protected.MixedEqualPairRAngular
import AdS5CFT4.Protected.RCurrentNormalization

/-! Actual selected three protected 2222 exchanges in the same
unit-lightcone normalization. The scalar comes from the measured
canonical BF cubic product and its true 20' projector. The current
uses the measured unit plane-generator C_J and all fifteen
generators; the vector Ward charge-to-three-point coefficient
1/area(S³) is the physical Ward input, with second radial vertex
oriented from the current at zero towards the insertion at e.
Its Euclidean conformal-frame vector V(0;e,∞)=−e fixes the odd
spin sign relative to the unit-positive DO angular polynomial.
No other half- or semishort exchanges are silently included. -/
noncomputable section
namespace AdS5CFT4.SUSY.LightconeTwistTwo
open Real Finset Matrix RChannel FreeCurrents
open AdS5CFT4.Protected.MixedQuartic.RelativeAction
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
open AdS5CFT4.Protected.Witten.RCurrent
open scoped Matrix

def bulkScale(N:ℕ):ℝ:=(N:ℝ)^2/(8*π^2)
def scalarWeight(N:ℕ):ℝ:=
 normalizedCubicProduct (S222 (bulkScale N)) (S2pp (bulkScale N) 2) 0

theorem scalarWeight_read(N:ℕ)(hn:0<N):scalarWeight N=8/(N:ℝ)^2:=by
 unfold scalarWeight
 rw [actual_cubic_product,scalar_equal (by unfold bulkScale;positivity)]
 norm_num [bulkScale,AdS5CFT4.Protected.Witten.MixedExchange.charge]
 have H:(N:ℝ)≠0:=by exact_mod_cast hn.ne'
 field_simp [H,pi_ne_zero] <;>ring

/-- Current angular spin-one read from two oppositely oriented
Euclidean unit radial vectors in the actual DO angular convention. -/
theorem vector_orientation(u v:Fin 4→ℝ)(r:ℝ)(z w:ℂ)
 (dot:2*(r:ℂ)*(∑ i:Fin 4,(u i*v i:ℝ):ℂ)=z+w):
 ((r*(∑ i:Fin 4,u i*(-v i)):ℝ):ℂ)= -Blocks.angular 1 z w/2:=by
 have E:(∑ i:Fin 4,u i*(-v i))= -(∑ i:Fin 4,u i*v i):=by
  simp [Finset.sum_neg_distrib]
 rw [E]
 push_cast at dot ⊢
 unfold Blocks.angular
 norm_num [Finset.sum_range_succ]
 linear_combination -dot/2

/-- Physical Ward normalizing factor before multiplying the actual
fifteen-plane angular numerator; DO angular projection supplies 1/2. -/
def currentWardWeight(N:ℕ):ℝ:=1/((2*π^2)^2*freeCJ (N^2))/2

theorem currentWardWeight_read(N:ℕ)(hn:0<N):
 currentWardWeight N=1/(6*(N:ℝ)^2):=by
 unfold currentWardWeight freeCJ
 push_cast
 have H:(N:ℝ)≠0:=by exact_mod_cast hn.ne'
 field_simp [H,pi_ne_zero] <;>ring

/-- Y00=−2, Y10=6(σ−τ), Y11=−12[(σ+τ)/2−1/6].
The exact scalar projector and fifteen-plane sum measure these
three physical angular functions, with the signed odd spin
fixed by the vector radial orientation. -/
def physicalOPE(N:ℕ):I6→ℝ:=
 ![-stressWeight N/2,-4*currentWardWeight N/6,-scalarWeight N/12,0,0,0]

def directLog(N:ℕ):I6→ℝ:=
 ![A 2*physicalOPE N 0,A 1*physicalOPE N 1,A 0*physicalOPE N 2,0,0,0]

theorem direct_log_read(N:ℕ)(hn:0<N):
 directLog N=(-2/(3*(N:ℝ)^2)) • (![1,1,1,0,0,0]:I6→ℝ):=by
 funext i
 fin_cases i <;>
  norm_num [directLog,physicalOPE,log_weights.1,log_weights.2.1,log_weights.2.2,
    stressWeight_read N hn,currentWardWeight_read N hn,scalarWeight_read N hn]
 <;>ring

theorem protected_invariant:
 M13 *ᵥ (![1,1,1,0,0,0]:I6→ℝ)=![1,1,1,0,0,0]:=by
 funext i;fin_cases i <;>norm_num [M13,mulVec,dotProduct,Fin.sum_univ_succ]

theorem crossed_log_read(N:ℕ)(hn:0<N):
 M13 *ᵥ directLog N=directLog N:=by
 rw [direct_log_read N hn,Matrix.mulVec_smul,protected_invariant]

theorem ward_corner:
 wvec 0 1=(-1/12:ℝ) • (![1,1,1,0,0,0]:I6→ℝ):=by
 funext i;fin_cases i <;>norm_num [wvec,lab,wardCoeff]

theorem physical_log_corner(N:ℕ)(hn:0<N):
 M13 *ᵥ directLog N=(8/(N:ℝ)^2) • wvec 0 1:=by
 rw [crossed_log_read N hn,direct_log_read N hn,ward_corner,smul_smul]
 congr 1
 ring

#print axioms scalarWeight_read
#print axioms vector_orientation
#print axioms currentWardWeight_read
#print axioms direct_log_read
#print axioms physical_log_corner
end AdS5CFT4.SUSY.LightconeTwistTwo
