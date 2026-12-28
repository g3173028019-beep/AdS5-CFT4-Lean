import AdS5CFT4.Protected.IIBExternalHarmonicNorm
/-! Independent measured angular gradient term in the quadratic
external G3 action. The actual ambient derivative of the selected
null homogeneous polynomial is projected orthogonally onto the round
unit tangent space. Its norm integral yields k(k+4) times the already
measured field norm, without assuming global integration by parts or
using the eigenvalue as a definition of the mass coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open InternalTwo Finset Complex Real MeasureTheory
open scoped BigOperators ComplexConjugate
def ambientPol:Pol:=fun i=>polar i/2
def ambientLinear(x:Chart6):ℂ:=linC ambientPol x
def ambientField(k:ℕ)(x:Chart6):ℂ:=ambientLinear x^k
def gradient(k:ℕ)(s:RoundFive.S):Axis→ℂ:=fun i=>pd6 (ambientField k) (sphereCart s) i
def normalComponent(x:Chart6)(g:Axis→ℂ):ℂ:=∑i:Axis,(x i:ℂ)*g i
def tangentGradient(k:ℕ)(s:RoundFive.S)(i:Axis):ℂ:=gradient k s i-(sphereCart s i:ℂ)*normalComponent (sphereCart s) (gradient k s)
lemma gradient_read(n:ℕ)(s:RoundFive.S)(i:Axis):gradient (n+1) s i=((n:ℂ)+1)*ambientField n (sphereCart s)*ambientPol i:=by
 unfold gradient pd6 ambientField ambientLinear
 rw [((linC ambientPol).hasFDerivAt (x:=sphereCart s) |>.pow (n+1)).fderiv]
 simp [nsmul_eq_mul,linC_basis]
lemma real6_real(s:RoundFive.S)(i:Axis):((sphereCart s i:ℝ):ℂ)=RoundFive.real6 s i:=by
 unfold sphereCart RoundFive.real6
 fin_cases i <;>simp
lemma ambient_read(s:RoundFive.S):ambientLinear (sphereCart s)=RoundFive.harmonic polar s/2:=by
 unfold ambientLinear ambientPol RoundFive.harmonic RoundFive.scalar
 rw [linC_read]
 simp_rw [real6_real]
 rw [Finset.sum_div]
 apply sum_congr rfl;intro i _;ring
lemma ambient_field_read(n:ℕ)(s:RoundFive.S):ambientField n (sphereCart s)=selectedGlobal n s:=by unfold ambientField selectedGlobal;rw [ambient_read]
lemma radial_gradient_read(n:ℕ)(s:RoundFive.S):
 normalComponent (sphereCart s) (gradient (n+1) s)=((n:ℂ)+1)*selectedGlobal (n+1) s:=by
 unfold normalComponent
 simp_rw [gradient_read]
 have E(i:Axis):(sphereCart s i:ℂ)*(((n:ℂ)+1)*ambientField n (sphereCart s)*ambientPol i)=
   ((n:ℂ)+1)*ambientField n (sphereCart s)*(ambientPol i*(sphereCart s i:ℂ)):=by ring
 simp_rw [E,←mul_sum]
 rw [←linC_read,←show ambientLinear (sphereCart s)=linC ambientPol (sphereCart s) from rfl]
 unfold ambientField
 rw [mul_assoc,←pow_succ]
 exact congrArg (((n:ℂ)+1)*·) (ambient_field_read (n+1) s)
lemma polar_half_norm:(∑i:Axis,normSq (ambientPol i))=1/2:=by
 norm_num [ambientPol,polar,Fin.sum_univ_succ,normSq_apply,Complex.div_re,Complex.div_im,Complex.normSq_ofNat]
lemma ambient_gradient_norm(n:ℕ)(s:RoundFive.S):
 (∑i:Axis,normSq (gradient (n+1) s i))=(((n:ℝ)+1)^2/2)*normSq (selectedGlobal n s):=by
 simp_rw [gradient_read,normSq_mul,←mul_sum,ambient_field_read]
 rw [polar_half_norm,show ((n:ℂ)+1)=(((n:ℝ)+1:ℝ):ℂ) by push_cast;rfl,normSq_ofReal]
 ring
lemma real_projection_norm(x:Chart6)(g:Axis→ℂ)(hx:q6 x=1):
 (∑i:Axis,normSq (g i-(x i:ℂ)*normalComponent x g))=
 (∑i:Axis,normSq (g i))-normSq (normalComponent x g):=by
 let R:=normalComponent x g
 have E(i:Axis):normSq (g i-(x i:ℂ)*R)=normSq (g i)+(x i)^2*normSq R-2*x i*(g i*conj R).re:=by
   rw [normSq_sub,normSq_mul,normSq_ofReal,map_mul,Complex.conj_ofReal]
   simp [Complex.mul_re];ring
 have W:(∑i:Axis,x i*(g i*conj R).re)=normSq R:=by
   calc _= (∑i:Axis,((x i:ℂ)*g i*conj R).re):=by
            apply sum_congr rfl;intro i _;simp [Complex.mul_re];ring
        _=((∑i:Axis,(x i:ℂ)*g i)*conj R).re:=by rw [←Complex.re_sum,←sum_mul]
        _=normSq R:=by
          change (R*conj R).re=_
          rw [mul_comm,←normSq_eq_conj_mul_self];simp
 change (∑i:Axis,normSq (g i-(x i:ℂ)*R))= (∑i:Axis,normSq (g i))-normSq R
 simp_rw [E]
 rw [sum_sub_distrib,sum_add_distrib,←sum_mul]
 have A:(∑i:Axis,2*x i*(g i*conj R).re)=2*normSq R:=by simp_rw [mul_assoc,←mul_sum,W]
 rw [show (∑i:Axis,x i^2)=1 from hx,A];ring
/-- Actual pointwise gradient norm in the induced Euclidean tangent
space, before integration. -/
theorem tangent_norm_read(n:ℕ)(s:RoundFive.S):
 (∑i:Axis,normSq (tangentGradient (n+1) s i))=
 (((n:ℝ)+1)^2/2)*normSq (selectedGlobal n s)-((n:ℝ)+1)^2*normSq (selectedGlobal (n+1) s):=by
 unfold tangentGradient
 rw [real_projection_norm _ _ (sphere_unit_norm s),ambient_gradient_norm,radial_gradient_read,normSq_mul]
 rw [show ((n:ℂ)+1)=(((n:ℝ)+1:ℝ):ℂ) by push_cast;rfl,normSq_ofReal]
 ring
lemma selected_cont(n:ℕ):Continuous (fun s:RoundFive.S=>normSq (selectedGlobal n s)):=by
 unfold selectedGlobal RoundFive.harmonic RoundFive.scalar RoundFive.real6
 fun_prop
lemma selected_integrable(n:ℕ):Integrable (fun s:RoundFive.S=>normSq (selectedGlobal n s)) RoundFive.angular:=by
 letI:CompactSpace RoundFive.S:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:RoundFive.T) 1)
 exact (selected_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
def gradientIntegral(k:ℕ):ℝ:=∫s:RoundFive.S,∑i:Axis,normSq (tangentGradient k s i) ∂RoundFive.angular
/-- Independently measured scalar angular derivative coefficient.
This yields the KK mass term in the original external two-form action. -/
theorem measured_gradient_eigen(n:ℕ):gradientIntegral (n+1)=((n:ℝ)+1)*((n:ℝ)+5)*externalAngularNorm (n+1):=by
 unfold gradientIntegral
 simp_rw [tangent_norm_read]
 rw [integral_sub ((selected_integrable n).const_mul _) ((selected_integrable (n+1)).const_mul _),integral_const_mul,integral_const_mul]
 change (((n:ℝ)+1)^2/2)*externalAngularNorm n-((n:ℝ)+1)^2*externalAngularNorm (n+1)=_
 rw [external_measured_norm,external_measured_norm]
 push_cast;simp only [pow_succ]
 field_simp [show (4:ℝ)^n≠0 by positivity,show ((n:ℝ)+1)≠0 by positivity,show ((n:ℝ)+2)≠0 by positivity,show ((n:ℝ)+3)≠0 by positivity] <;>ring
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.tangent_norm_read
#print axioms AdS5CFT4.Protected.KK.ThreeForm.measured_gradient_eigen
