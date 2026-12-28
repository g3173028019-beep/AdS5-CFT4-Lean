import AdS5CFT4.SUSY.AdSDiracKernelClifford
import AdS5CFT4.Protected.DilatinoSourceMoments
/-! Real, not integer, spinor source exponent p=Δ+1/2. Previous
integer dilatino results assume p≥4; the actual odd component is
L¹ already for p>5/2 (Δ>2), from one half-power rather than a full
power of the radial denominator. General already checked 4d scalar
radial mass and complex dilation DCT are reused. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurKK
open AdS5CFT4.Protected.Witten
open MeasureTheory Matrix Finset Real Filter
open scoped Topology
def spinSourceC(p:ℝ):ℝ:=(p-1)*(p-2)/π^2
def oddSpinShape(p:ℝ)(i:Fin 4)(u:E4):ℝ:=u i*kernelShape 4 p u
theorem oddSpin_integrable{p:ℝ}(h:5/2<p)(i:Fin 4):Integrable (oddSpinShape p i):=by
 have K:((4:ℕ):ℝ)/2<p-1/2:=by norm_num;linarith
 apply (kernelShape_integrable 4 K).mono'
 · apply Measurable.aestronglyMeasurable
   unfold oddSpinShape kernelShape;fun_prop
 filter_upwards with u
 have D:0<1+‖u‖^2:=by positivity
 have A:|u i|≤‖u‖:=PiLp.norm_apply_le u i
 have B:|u i|≤ Real.sqrt (1+‖u‖^2):=by
  apply Real.le_sqrt_of_sq_le
  nlinarith only [A,abs_nonneg (u i),norm_nonneg u,sq_nonneg (‖u‖-|u i|)]
 unfold oddSpinShape kernelShape
 rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos D _)]
 calc _≤Real.sqrt (1+‖u‖^2)*(1+‖u‖^2)^(-p):=
       mul_le_mul_of_nonneg_right B (Real.rpow_nonneg D.le _)
      _=_:=by rw [Real.sqrt_eq_rpow,←Real.rpow_add D];congr 1;ring
theorem oddSpin_integral(p:ℝ)(i:Fin 4):(∫u:E4,oddSpinShape p i u)=0:=by
 let J:E4≃ₗᵢ[ℝ] E4:=LinearIsometryEquiv.neg ℝ
 have H:=J.measurePreserving.integral_comp J.toHomeomorph.measurableEmbedding (oddSpinShape p i)
 change (∫u:E4,oddSpinShape p i (-u))=∫u:E4,oddSpinShape p i u at H
 have E(u:E4):oddSpinShape p i (-u)= -oddSpinShape p i u:=by
  unfold oddSpinShape kernelShape
  simp [PiLp.neg_apply]
 simp_rw [E,integral_neg] at H
 linarith
theorem spinSource_even_mass{p:ℝ}(h:2<p):(∫u:E4,spinSourceC p*kernelShape 4 p u)=1:=by
 rw [integral_const_mul]
 change spinSourceC p*kernelMass 4 p=1
 rw [mass_four h]
 unfold spinSourceC
 field_simp [pi_ne_zero,show p-1≠0 by linarith,show p-2≠0 by linarith]
def spinSourceShape(p:ℝ)(j k:Spin)(u:E4):ℂ:=
 -((Γ 0*sourceProj) j k*((spinSourceC p*kernelShape 4 p u:ℝ):ℂ)+
   ∑i:Fin 4,(Γ i.succ*sourceProj) j k*((spinSourceC p*oddSpinShape p i u:ℝ):ℂ))
theorem spinSourceShape_L1{p:ℝ}(h:5/2<p)(j k:Spin):Integrable (spinSourceShape p j k):=by
 have A:Integrable (fun u:E4=>(Γ 0*sourceProj) j k*((spinSourceC p*kernelShape 4 p u:ℝ):ℂ)):=
   ((kernelShape_integrable 4 (by norm_num;linarith)).const_mul _).ofReal.const_mul _
 have B(i:Fin 4):Integrable (fun u:E4=>(Γ i.succ*sourceProj) j k*((spinSourceC p*oddSpinShape p i u:ℝ):ℂ)):=
   ((oddSpin_integrable h i).const_mul _).ofReal.const_mul _
 exact (A.add (integrable_finsetSum Finset.univ (fun i _=>B i))).neg
theorem spinSourceShape_mass{p:ℝ}(h:5/2<p)(j k:Spin):
 (∫u:E4,spinSourceShape p j k u)=sourceProj j k:=by
 have A:Integrable (fun u:E4=>(Γ 0*sourceProj) j k*((spinSourceC p*kernelShape 4 p u:ℝ):ℂ)):=
   ((kernelShape_integrable 4 (by norm_num;linarith)).const_mul _).ofReal.const_mul _
 have B(i:Fin 4):Integrable (fun u:E4=>(Γ i.succ*sourceProj) j k*((spinSourceC p*oddSpinShape p i u:ℝ):ℂ)):=
   ((oddSpin_integrable h i).const_mul _).ofReal.const_mul _
 unfold spinSourceShape
 rw [integral_neg,integral_add A (integrable_finsetSum _ (fun i _=>B i)),integral_finsetSum _ (fun i _=>B i),integral_const_mul]
 have E:(∫u:E4,((spinSourceC p*kernelShape 4 p u:ℝ):ℂ))=1:=by
  rw [integral_complex_ofReal,spinSource_even_mass (by linarith),Complex.ofReal_one]
 have O(i:Fin 4):(∫u:E4,(Γ i.succ*sourceProj) j k*((spinSourceC p*oddSpinShape p i u:ℝ):ℂ))=0:=by
  rw [integral_const_mul,integral_complex_ofReal,integral_const_mul,oddSpin_integral,mul_zero,Complex.ofReal_zero,mul_zero]
 rw [E]
 simp only [O,sum_const_zero,mul_one,add_zero,sourceProj_radial,Matrix.neg_apply,neg_neg]
theorem spinSourceShape_recovers{p:ℝ}(h:5/2<p)(j k:Spin)(x:E4){f:E4→ℝ}
 (hf:Continuous f){M:ℝ}(bd:∀u,‖f u‖≤M):
 Tendsto (fun z:ℝ=>∫y:E4,((z⁻¹^4:ℝ):ℂ)*spinSourceShape p j k (z⁻¹ • (x-y))*(f y:ℂ))
   (𝓝[>] 0) (𝓝 (sourceProj j k*(f x:ℂ))) :=by
 have H:=AdS5CFT4.Protected.Dilatino.complex_shape_source (spinSourceShape_L1 h j k) x hf bd
 rw [spinSourceShape_mass h j k] at H
 exact H
#print axioms oddSpin_integrable
#print axioms oddSpin_integral
#print axioms spinSource_even_mass
#print axioms spinSourceShape_mass
#print axioms spinSourceShape_recovers
end AdS5CFT4.SUSY.SchurKK
