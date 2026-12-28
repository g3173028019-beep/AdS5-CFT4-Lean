import AdS5CFT4.Moduli.LLMHalfPlaneFields
/-! Weighted planar displacement moments of the original LLM Poisson
kernel. The comparison halfplane is selected by the *Poisson mass*
rather than Euclidean area; its moment is the sharp causal bound. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Causal
open Real Set MeasureTheory Filter
open HalfPlane (tail tail_meas distance distance_sq distance_pos cartesian_tail)

def mass(E:Set ℂ)(y:ℝ):ℝ:=∫p in E,K y p
def reMoment(E:Set ℂ)(y:ℝ):ℝ:=∫p in E,p.re*K y p
def imMoment(E:Set ℂ)(y:ℝ):ℝ:=∫p in E,p.im*K y p

theorem im_kernel_eq(y:ℝ)(p:ℂ):p.im*K y p= -y^2*VX p.re p.im y:=by
  rw [K_components];unfold green VX;ring
theorem re_kernel_eq(y:ℝ)(p:ℂ):p.re*K y p=y^2*VY p.re p.im y:=by
  rw [K_components];unfold green VY;ring
theorem im_integrable {y:ℝ}(yp:0<y):Integrable (fun p:ℂ=>p.im*K y p):=by
  simp_rw [im_kernel_eq]
  exact (connection_kernels yp).1.const_mul _
theorem re_integrable {y:ℝ}(yp:0<y):Integrable (fun p:ℂ=>p.re*K y p):=by
  simp_rw [re_kernel_eq]
  exact (connection_kernels yp).2.const_mul _
theorem positive_K {y:ℝ}(yp:0<y)(p:ℂ):0<K y p:=by
  rw [K_components];exact green_pos _ _ yp

theorem halfplane_mass {y:ℝ}(yp:0<y)(q:ℝ):
    mass (tail q) y=1/2-q/(2*distance q y):=by
  unfold mass
  rw [cartesian_tail _ (K_int yp)]
  simp_rw [K_components]
  change (∫v in Ioi q,∫u:ℝ,green u v y)=_
  simp_rw [HalfPlane.slice_green yp]
  exact HalfPlane.green_tail yp q

theorem halfplane_moment {y:ℝ}(yp:0<y)(q:ℝ):
    imMoment (tail q) y=y^2/(2*distance q y):=by
  unfold imMoment
  simp_rw [im_kernel_eq,integral_const_mul]
  rw [cartesian_tail _ (connection_kernels yp).1]
  change -(y^2)*(∫v in Ioi q,∫u:ℝ,VX u v y)=_
  simp_rw [HalfPlane.slice_VX yp]
  change -(y^2)*(∫v in Ioi q,HalfPlane.vxRow y v)=_
  rw [HalfPlane.vx_tail yp]
  ring

def threshold(y f:ℝ):ℝ:=y*(1-2*f)/(2*sqrt (f*(1-f)))
theorem matching_threshold {y f:ℝ}(yp:0<y)(fp:0<f)(fl:f<1):
    mass (tail (threshold y f)) y=f ∧
      imMoment (tail (threshold y f)) y=y*sqrt (f*(1-f)):=by
  let d:=sqrt (f*(1-f))
  have dp:0<d:=sqrt_pos.mpr (by positivity)
  have ds:d^2=f*(1-f):=sq_sqrt (by positivity)
  have E:distance (threshold y f) y=y/(2*d):=by
    apply (sq_eq_sq₀ (distance_pos yp _).le (by positivity)).mp
    rw [distance_sq]
    unfold threshold
    change (y*(1-2*f)/(2*d))^2+y^2=(y/(2*d))^2
    field_simp [dp.ne']
    nlinarith [ds]
  constructor
  · rw [halfplane_mass yp,E]
    unfold threshold
    change 1/2-(y*(1-2*f)/(2*d))/(2*(y/(2*d)))=f
    field_simp [yp.ne',dp.ne'] <;>ring
  · rw [halfplane_moment yp,E]
    change y^2/(2*(y/(2*d)))=y*d
    field_simp [yp.ne',dp.ne'] <;>ring

#print axioms halfplane_mass
#print axioms halfplane_moment
#print axioms matching_threshold
end AdS5CFT4.Moduli.LLM.Causal
