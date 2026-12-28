import AdS5CFT4.Protected.TauMarginalWick
import AdS5CFT4.Protected.TauGaugeAction
import AdS5CFT4.Protected.TauBulkResponse
/-! The free, actual finite-colour normal-ordered gauge representative
of the two marginal source components; compare independently with
the quantized classical IIB tree response. The real Euclidean
axion source has coefficient −i, so the separated bilinear
correlator uses (−i)^2, not the conjugate polynomial norm.
Contact terms and full interacting short-multiplet completion
and protection are not consequences of this Gaussian theorem. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau
open AdS5CFT4.Gauge AdS5CFT4.Gauge.FreeVector AdS5CFT4.Gauge.Anomaly
open Complex Real
open scoped ComplexConjugate
def axionCorr(N:ℕ)(b:ℝ)(r:Point):ℂ:=
 (-Complex.I)^2/(8*(π:ℂ))^2*measuredDensity (adjointDim N) (physicalF b r) true true
def dilatonCorr(N:ℕ)(b:ℝ)(r:Point):ℂ:=
 1/(8*(π:ℂ))^2*measuredDensity (adjointDim N) (physicalF b r) false false
def mixedCorr(N:ℕ)(b:ℝ)(r:Point):ℂ:=
 -Complex.I/(8*(π:ℂ))^2*measuredDensity (adjointDim N) (physicalF b r) true false
def mixedReverse(N:ℕ)(b:ℝ)(r:Point):ℂ:=
 -Complex.I/(8*(π:ℂ))^2*measuredDensity (adjointDim N) (physicalF b r) false true
def freeCoefficient(N:ℕ)(b:ℝ):ℝ:=3*((N:ℝ)^2-1)/(π^4*b^2)
theorem free_real_read(N:ℕ)(hN:0<N)(b:ℝ)(hb:b≠0)(r:Point)(hr:rSquare r≠0):
 axionCorr N b r=(freeCoefficient N b:ℂ)/(rSquare r:ℂ)^4 ∧
 dilatonCorr N b r=(freeCoefficient N b:ℂ)/(rSquare r:ℂ)^4 ∧
 mixedCorr N b r=0 ∧ mixedReverse N b r=0:=by
 obtain ⟨A,B,C,D⟩:=actual_SU_seed N hN b r hr
 unfold axionCorr dilatonCorr mixedCorr mixedReverse freeCoefficient
 rw [A,B,C,D]
 unfold Fscale coupling
 push_cast
 have H:(b:ℂ)≠0:=by exact_mod_cast hb
 have R:(rSquare r:ℂ)≠0:=by exact_mod_cast hr
 have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 constructor
 · rw [show (-Complex.I)^2=(Complex.I)^2 by ring,Complex.I_sq] 
   field_simp [H,R,P] <;>ring
 constructor
 · field_simp [H,R,P] <;>ring
 · simp
def complexCorr(N:ℕ)(b:ℝ)(r:Point):ℂ:=
 (axionCorr N b r+dilatonCorr N b r+Complex.I*mixedCorr N b r-Complex.I*mixedReverse N b r)/4
def sameCorr(N:ℕ)(b:ℝ)(r:Point):ℂ:=
 (axionCorr N b r-dilatonCorr N b r-Complex.I*mixedCorr N b r-Complex.I*mixedReverse N b r)/4
theorem free_zamolodchikov(N:ℕ)(hN:0<N)(b:ℝ)(hb:b≠0)(r:Point)(hr:rSquare r≠0):
 complexCorr N b r=3*((N:ℂ)^2-1)/(2*(π:ℂ)^4*(b:ℂ)^2*(rSquare r:ℂ)^4) ∧
 sameCorr N b r=0:=by
 obtain ⟨A,B,C,D⟩:=free_real_read N hN b hb r hr
 unfold complexCorr sameCorr
 rw [A,B,C,D]
 unfold freeCoefficient
 push_cast
 have H:(b:ℂ)≠0:=by exact_mod_cast hb
 have R:(rSquare r:ℂ)≠0:=by exact_mod_cast hr
 have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 constructor
 · field_simp [H,R,P] <;>ring
 · ring
theorem real_coefficient_difference{gs α L G10 G5 b r:ℝ}
 (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hb:0<b)(hr:0<r)(N:ℕ)
 (quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
 scalarResponseCoefficient L G10 b 0-freeCoefficient N b=3/(π^4*b^2):=by
 rw [marginal_real_coefficient hg ha hL h10 h5 hb hr N quantized iib eh]
 unfold freeCoefficient
 field_simp [Real.pi_ne_zero,hb.ne'] <;>ring
end AdS5CFT4.Protected.Tau
#print axioms AdS5CFT4.Protected.Tau.free_real_read
#print axioms AdS5CFT4.Protected.Tau.free_zamolodchikov
#print axioms AdS5CFT4.Protected.Tau.real_coefficient_difference
