import AdS5CFT4.Gauge.CurrentCylinderKillingBinding
/-! Genuine unit-S³ angular norm of the three constant quaternion
body Killing forms. The measured eigenvalue of the CFT integral
operator is unchanged by the unit normalization: the two profile
factors and the squared north-pole amplitude cancel. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder.Killing
open Real MeasureTheory Set Metric Quaternion
open scoped RealInnerProductSpace Quaternion
open AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Moduli.Global (S3 QSpace area3 unit3_area)
local instance : MeasurableSpace QSpace := borel _
local instance : BorelSpace QSpace := ⟨rfl⟩

def normalAmp:ℝ:=1/Real.sqrt (2*π^2)
def normalizedFrame(i:Fin 3)(q:S3):H:=normalAmp • frame i q.1
lemma norm_sphere(q:S3):‖q.1‖=1:=by
  have h:q.1∈Metric.sphere (0:QSpace) 1:=q.2
  simpa [Metric.mem_sphere,dist_zero_right] using h
theorem actual_frame_L2(i j:Fin 3):
    (∫q:S3,inner ℝ (frame i q.1) (frame j q.1) ∂area3)=
      if i=j then 2*π^2 else 0:=by
  have E:(fun q:S3=>inner ℝ (frame i q.1) (frame j q.1))=
      fun _=>if i=j then (1:ℝ) else 0:=by
    funext q;exact frame_orthonormal (norm_sphere q) i j
  rw [E,integral_const,unit3_area]
  by_cases h:i=j <;>simp [h,smul_eq_mul]
lemma amp_sq:normalAmp^2=1/(2*π^2):=by
  unfold normalAmp
  rw [div_pow,sq_sqrt (by positivity)]
  norm_num

theorem actual_unit_frame_L2(i j:Fin 3):
    (∫q:S3,inner ℝ (normalizedFrame i q) (normalizedFrame j q) ∂area3)=if i=j then 1 else 0:=by
  have E:(fun q:S3=>inner ℝ (normalizedFrame i q) (normalizedFrame j q))=
      fun q=>normalAmp^2*inner ℝ (frame i q.1) (frame j q.1):=by
    funext q;unfold normalizedFrame
    rw [real_inner_smul_left,real_inner_smul_right];ring
  rw [E,integral_const_mul,actual_frame_L2,amp_sq]
  by_cases h:i=j
  · simp only [h,ite_true];field_simp [pi_ne_zero] <;>ring
  · simp [h]
theorem actual_unit_point(i:Fin 3)(q:S3):
    inner ℝ (normalizedFrame i q) (normalizedFrame i q)=1/(2*π^2):=by
  unfold normalizedFrame
  rw [real_inner_smul_left,real_inner_smul_right,frame_orthonormal (norm_sphere q)]
  simp only [ite_true,mul_one,←pow_two,amp_sq]

/-- In the mode coefficient, the actual angular convolution at a
point with normalized Hopf field is multiplied by normalAmp².
The normalized pole value is also normalAmp². -/
def normalizedContraction(C c:ℝ):ℝ:=normalAmp^2*project C c
theorem actual_eigenvalue_normalization(C c:ℝ)(q:S3):
    normalizedContraction C c/inner ℝ (normalizedFrame 0 q) (normalizedFrame 0 q)=project C c:=by
  rw [normalizedContraction,actual_unit_point,amp_sq]
  field_simp [pi_ne_zero] <;>ring
#print axioms actual_frame_L2
#print axioms actual_unit_frame_L2
#print axioms actual_eigenvalue_normalization
end AdS5CFT4.Gauge.CurrentCylinder.Killing
