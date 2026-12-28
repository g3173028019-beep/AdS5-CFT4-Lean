import AdS5CFT4.Gauge.CartanChiralHodge
/-! Why the selected cross-flavor response is a true first variation
on a finite-charge STU background: perturb A¹ and A³ by η while
the distinct A² electric field remains fixed. The original diagonal
Cartan gauge kinetic stress/scalar sources have no linear contribution
in η because each perturbed field is zero at background. The CP
odd response to A¹ is linear, while the extra source in A² is truly
O(η²), and the A³ source vanishes by the repeated radial leg.
No implicit arbitrary backreaction truncation is made at finite B. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanChiral
open Real AdS5CFT4.Moduli.STU
def scaleForm (η:ℝ) (F:Two):Two:=fun i j=>η*F i j
def metric5 (U V W:ℝ) (i j:Idx):ℝ:=metric U V W (slot i) (slot j)
def fieldNorm (U V W:ℝ) (F:Two):ℝ:=
  ∑i:Idx,∑j:Idx,F i j*raiseTwo U V W F i j
def stressSource (U V W χ:ℝ) (F:Two) (i j:Idx):ℝ:=
  exp (-2*χ)*
    ((∑a:Idx,∑b:Idx,F i a*inv5 U V W a b*F j b)-metric5 U V W i j*fieldNorm U V W F/4)
theorem fieldNorm_scale (U V W η:ℝ) (F:Two):
    fieldNorm U V W (scaleForm η F)=η^2*fieldNorm U V W F:=by
  unfold fieldNorm
  simp_rw [raiseTwo_actual]
  norm_num [scaleForm,Fin.sum_univ_succ]
  ring
theorem stressSource_scale (U V W χ η:ℝ) (F:Two) (i j:Idx):
    stressSource U V W χ (scaleForm η F) i j=η^2*stressSource U V W χ F i j:=by
  unfold stressSource
  rw [fieldNorm_scale]
  norm_num [scaleForm,Fin.sum_univ_succ]
  ring
theorem Maxwell_scale (U V W χ η:ℝ) (F:Two):
    originalMaxwell U V W χ (scaleForm η F)=η^2*originalMaxwell U V W χ F:=by
  change -(rawWeight U V W χ)/4*fieldNorm U V W (scaleForm η F)=
      η^2*(-(rawWeight U V W χ)/4*fieldNorm U V W F)
  rw [fieldNorm_scale]
  ring
theorem no_linear_stress (U V W χ₁ χ₂ χ₃:ℝ) (F₁ F₂ F₃:Two) (i j:Idx):
    HasDerivAt (fun η:ℝ=>stressSource U V W χ₁ (scaleForm η F₁) i j+
        stressSource U V W χ₂ F₂ i j+stressSource U V W χ₃ (scaleForm η F₃) i j) 0 0:=by
  simp_rw [stressSource_scale]
  apply ((((hasDerivAt_pow 2 (0:ℝ)).mul_const (stressSource U V W χ₁ F₁ i j)).add_const
    (stressSource U V W χ₂ F₂ i j)).fun_add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const (stressSource U V W χ₃ F₃ i j))).congr_deriv
  norm_num
theorem no_linear_gauge_scalar_source (U V W χ₁ χ₂ χ₃:ℝ) (F₁ F₂ F₃:Two):
    HasDerivAt (fun η:ℝ=>originalMaxwell U V W χ₁ (scaleForm η F₁)+
      originalMaxwell U V W χ₂ F₂+originalMaxwell U V W χ₃ (scaleForm η F₃)) 0 0:=by
  simp_rw [Maxwell_scale]
  apply ((((hasDerivAt_pow 2 (0:ℝ)).mul_const (originalMaxwell U V W χ₁ F₁)).add_const
    (originalMaxwell U V W χ₂ F₂)).fun_add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const (originalMaxwell U V W χ₃ F₃))).congr_deriv
  norm_num
theorem other_electric_CS_first_variation (p B:ℝ) (i:Idx):
    HasDerivAt (fun η=>wedgeSlots (responseForm (η*p) 0) (magneticForm (η*B)) i) 0 0:=by
  simp_rw [response_magnetic_wedge_second_order]
  simpa using ((hasDerivAt_pow 2 (0:ℝ)).mul_const (wedgeSlots (responseForm p 0) (magneticForm B) i))
theorem magnetic_no_CS_source (η p e:ℝ) (i:Idx):
    wedgeSlots (responseForm (η*p) 0) (electricForm e) i=0:=response_electric_wedge_zero _ _ _
#print axioms no_linear_stress
#print axioms no_linear_gauge_scalar_source
#print axioms other_electric_CS_first_variation
end AdS5CFT4.Gauge.CartanChiral
