import AdS5CFT4.SUSY.ClassicalWeylOddJets
/-! Actual selected original MW gaugino Dirac and Yukawa
operator covariance and the original Grassmann bilinear
density with conformal volume. The spin-frame connection's
actual 3/2 gradient term cancels the derivative of exp(-3u/2).
No commuting substitution for odd fields or quantum measure
statement. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalWeyl
open IIBSpin ClassicalSYM AdS5CFT4.Gauge AdS5CFT4.Moduli.CoulombDilaton
variable {N:ℕ}{K:Type*}
def curvedOddSpace(u:Smooth)(B:Connection N Smooth)(ψ:Odd N K):Odd N K:=
 b u • ∑μ:Space,spinAct (smoothGamma μ) (oddCov B μ ψ+spinAct (spinConnS u μ) ψ)
def curvedOddDirac(u:Smooth)(B:Connection N Smooth)(Y:Scalars N)(ψ:Odd N K):Odd N K:=
 curvedOddSpace u B ψ+flatOddYukawa (scales u Y) ψ
lemma spinScale_gradient_sum(u:Smooth)(ψ:Odd N K):
 (∑μ:Space,spinAct (smoothGamma μ) (continuum.partialD μ (spinScale u) • ψ))=
 -(spinScale u*lconst (3/2:ℂ)) • spinAct (slashS u) ψ:=by
 calc
  _=∑μ:Space,-(spinScale u*lconst (3/2:ℂ)) •
     spinAct (v u μ • smoothGamma μ) ψ:=by
    apply Finset.sum_congr rfl
    intro μ _
    rw [actual_spinScale_deriv,spin_scaleR,spin_scaleL,smul_smul]
    module
  _=_:=by rw [←Finset.smul_sum,←spin_sumL];rfl
lemma actual_connection_sum(u:Smooth)(T:Scalar4)(H:RealRead u T)(ψ:Odd N K):
 (∑μ:Space,spinAct (smoothGamma μ) (spinAct (spinConnS u μ) (spinScale u • ψ)))=
 (spinScale u*lconst (3/2:ℂ)) • spinAct (slashS u) ψ:=by
 simp_rw [spin_mul,spin_scaleR,←Finset.smul_sum,←spin_sumL]
 rw [actual_smooth_spin_contract u T H,spin_scaleL,smul_smul]
theorem actual_curved_oddSpace(u:Smooth)(T:Scalar4)(H:RealRead u T)
 (B:Connection N Smooth)(ψ:Odd N K):
 curvedOddSpace u B (spinScale u • ψ)=(b u*spinScale u) • flatOddSpace B ψ:=by
 unfold curvedOddSpace
 simp only [actual_oddCov_product,spin_addR,Finset.sum_add_distrib]
 rw [spinScale_gradient_sum,actual_connection_sum u T H]
 have A:(∑μ:Space,spinAct (smoothGamma μ) (spinScale u • oddCov B μ ψ))=
   spinScale u • flatOddSpace B ψ:=by
  simp_rw [spin_scaleR,←Finset.smul_sum]
  rfl
 rw [A]
 module
theorem actual_curved_yukawa(u:Smooth)(Y:Scalars N)(ψ:Odd N K):
 flatOddYukawa (scales u Y) (spinScale u • ψ)=
 (b u*spinScale u) • flatOddYukawa Y ψ:=by
 unfold flatOddYukawa scales
 simp_rw [adjoint_even_scale,adjoint_smul,spin_scaleR,smul_smul,←Finset.smul_sum]
theorem actual_conformal_Dirac(u:Smooth)(T:Scalar4)(H:RealRead u T)
 (B:Connection N Smooth)(Y:Scalars N)(ψ:Odd N K):
 curvedOddDirac u B Y (spinScale u • ψ)=
 (b u*spinScale u) • flatOddDirac B Y ψ:=by
 rw [curvedOddDirac,actual_curved_oddSpace u T H,actual_curved_yukawa,flatOddDirac,smul_add]
lemma actual_original_fermion_density(B:Connection N Smooth)(Y:Scalars N)(ψ:Odd N K):
 ClassicalSYM.density (pack B Y) ψ (reducedJet continuum ψ)=
 half Smooth • spinPair (spinCharge Smooth) ψ (flatOddDirac B Y ψ):=by
 rw [←actual_original_Dirac,←actual_euler_dirac]
 rfl
def curvedOddDensity(u:Smooth)(B:Connection N Smooth)(Y:Scalars N)(ψ:Odd N K):Grass Smooth (CoeffOdd Smooth K):=
 (a u)^4 • (half Smooth • spinPair (spinCharge Smooth) ψ (curvedOddDirac u B Y ψ))
/-- Exact original finite-color gaugino kinetic plus Yukawa
density invariant under the physical local Weyl transfer.
The original exterior carrier is retained. -/
theorem actual_fermion_action(u:Smooth)(T:Scalar4)(H:RealRead u T)
 (B:Connection N Smooth)(Y:Scalars N)(ψ:Odd N K):
 curvedOddDensity u B Y (spinScale u • ψ)=
 ClassicalSYM.density (pack B Y) ψ (reducedJet continuum ψ):=by
 rw [curvedOddDensity,actual_conformal_Dirac u T H,spinPair_smul_left,spinPair_smul_right,
  actual_original_fermion_density]
 simp only [smul_smul]
 have E:(a u)^4*(half Smooth*(spinScale u*(b u*spinScale u)))=half Smooth:=by
  calc _=half Smooth*((a u)^4*b u*(spinScale u)^2):=by ring
       _=_:=by rw [spinScale_square,show (a u)^4*b u*(b u)^3=(a u)^4*(b u)^4 by ring,inverse_powers,mul_one]
 rw [E]
#print axioms actual_curved_oddSpace
#print axioms actual_curved_yukawa
#print axioms actual_conformal_Dirac
#print axioms actual_fermion_action
end AdS5CFT4.SUSY.ClassicalWeyl
