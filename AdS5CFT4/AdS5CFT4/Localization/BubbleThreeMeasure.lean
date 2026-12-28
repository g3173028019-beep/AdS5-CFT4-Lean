import AdS5CFT4.Localization.BubbleThreeWeights
import AdS5CFT4.Localization.BubbleCircle
/-! Physical massless p=3 → ±1 bubbling multiplicity from the three
actual fixed orbits. In the fused triple fundamental prescription it
multiplies each original screened magnetic pole measure before
integration. Independently compare with the genuine cube of the
electric character under the single Cartan measure. -/
open Real MeasureTheory Finset UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups BigOperators
noncomputable section
namespace AdS5CFT4.Localization.BubbleThree
open BubbleCircle MagneticUnshifted MinusculeMagnet InstantonRadial

def screenedDensity(r s:ℝ)(u:ℂ)(x:cartan 2):ℝ:=
  rho (high r) u x*(χ (-1) (exp (s*gap x):ℂ) 1).re
def screened(r s:ℝ)(u:ℂ):ℝ:=
  ∫x:cartan 2,screenedDensity r s u x ∂gaussianCartan 2
theorem screened_point(r s:ℝ)(u:ℂ)(x:cartan 2):
    screenedDensity r s u x=3*rho (high r) u x:=by
  rw [screenedDensity,massless_index _ (exp_pos _)]
  simp;ring
theorem screened_integrable(r s:ℝ)(u:ℂ):
    Integrable (screenedDensity r s u) (gaussianCartan 2):=by
  rw [show screenedDensity r s u=(fun x↦3*rho (high r) u x) by funext x;exact screened_point r s u x]
  exact ((MagneticPositivity.actual_integrable (high r) u).2).const_mul _
theorem screened_measured(r s:ℝ)(u:ℂ):screened r s u=3*raw (high r) u:=by
  unfold screened raw
  simp_rw [screened_point]
  rw [integral_const_mul]
lemma root_char(t:ℝ)(x:cartan 2):
    char t x=exp ((t/2)*gap x)+exp ((-t/2)*gap x):=by
  unfold char
  rw [show t*traceFree x 0=(t/2)*gap x by linear_combination t/2*trace0 x,
      show t*traceFree x 1=(-t/2)*gap x by linear_combination t/2*trace1 x]
theorem cube_weights(t:ℝ)(x:cartan 2):
    char t x^3=exp ((t*(3/2))*gap x)+exp ((t*(-3/2))*gap x)+
      3*exp ((t*(1/2))*gap x)+3*exp ((t*(-1/2))*gap x):=by
  rw [root_char]
  have A:exp ((t/2)*gap x)^3=exp ((t*(3/2))*gap x):=by
    rw [←Real.exp_natCast_mul]
    congr 1;norm_num;ring
  have B:exp ((-t/2)*gap x)^3=exp ((t*(-3/2))*gap x):=by
    rw [←Real.exp_natCast_mul]
    congr 1;norm_num;ring
  have C:exp ((t/2)*gap x)*exp ((-t/2)*gap x)=1:=by
    rw [←exp_add,show (t/2)*gap x+(-t/2)*gap x=0 by ring,exp_zero]
  rw [←A,←B,show t*(1/2)=t/2 by ring,show t*(-1/2)=-t/2 by ring]
  linear_combination 3*(exp ((t/2)*gap x)+exp ((-t/2)*gap x))*C

def electricCube(t:ℝ):ℝ:=
  (∫x:cartan 2,weylWeight x*char t x^3 ∂gaussianCartan 2)/(8*partition 2)
theorem cube_integral(t:ℝ):
    electricCube t=(U (t*(3/2))+U (t*(-3/2))+3*U (t*(1/2))+3*U (t*(-1/2)))/(8*partition 2):=by
  have E (x:cartan 2):weylWeight x*char t x^3=
      (weylWeight x*exp ((t*(3/2))*gap x)+weylWeight x*exp ((t*(-3/2))*gap x))+
      3*(weylWeight x*exp ((t*(1/2))*gap x))+3*(weylWeight x*exp ((t*(-1/2))*gap x)):=by
    rw [cube_weights];ring
  unfold electricCube U
  simp_rw [E]
  have I0:Integrable (fun x:cartan 2↦weylWeight x*exp ((t*(3/2))*gap x)) (gaussianCartan 2):=U_i _
  have I1:Integrable (fun x:cartan 2↦weylWeight x*exp ((t*(-3/2))*gap x)) (gaussianCartan 2):=U_i _
  have I2:Integrable (fun x:cartan 2↦3*(weylWeight x*exp ((t*(1/2))*gap x))) (gaussianCartan 2):=(U_i _).const_mul _
  have I3:Integrable (fun x:cartan 2↦3*(weylWeight x*exp ((t*(-1/2))*gap x))) (gaussianCartan 2):=(U_i _).const_mul _
  have K3:=integral_add ((I0.add I1).add I2) I3
  have K2:=integral_add (I0.add I1) I2
  have K1:=integral_add I0 I1
  simp only [Pi.add_apply] at K3 K2 K1
  rw [K3,K2,K1,integral_const_mul,integral_const_mul]

def fused(τ:ℍ):ℝ:=
  (raw (high (3/2)) (z τ)+raw (high (-3/2)) (z τ)+
    screened (1/2) (sqrt (π/τ.im)) (z τ)+screened (-1/2) (sqrt (π/τ.im)) (z τ))/(8*partition 2)
theorem actual_fused(τ:ℍ):fused τ=electricCube (sqrt (π/(ModularGroup.S • τ).im)):=by
  have P:sqrt (π/(ModularGroup.S • τ).im)=‖z τ‖:=by
    rw [DyonicCircle.S_parameter,←phase_norm,sqrt_sq (norm_nonneg _)]
  rw [P,fused,screened_measured,screened_measured]
  simp_rw [orbit]
  rw [cube_integral]
#print axioms screened_integrable
#print axioms screened_measured
#print axioms actual_fused
end AdS5CFT4.Localization.BubbleThree
