import AdS5CFT4.Perturbative.MHVBoxParameter
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The finite six-dimensional on-shell box is the Wilson exchange

The four-parameter simplex groups into two real edge parameters and one
radial mixing parameter. At m=0 its Jacobian cancels the radial propagator.
The remaining two-dimensional box period is integrated with the true
log-odds change of variables; absolute convergence holds separately for
each positive ratio (no square subtraction needed to define the integral). -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Box
open Real Set MeasureTheory Function Wilson Filter
open scoped Interval Topology
set_option linter.unusedSimpArgs false

def edgeBox (s t x : ℝ) := ∫y in (0:ℝ)..1,(disc s t x y)⁻¹
def box6zero (s t : ℝ) :=∫x in Ioo (0:ℝ) 1,edgeBox s t x
def speed (h z : ℝ) :=xcoord h z*(1-xcoord h z)

theorem speed_pos (h z : ℝ) : 0<speed h z:=by
  have X : xcoord h z∈Ioo 0 1:=x_range h ▸ mem_range_self z
  unfold speed;exact mul_pos X.1 (sub_pos.mpr X.2)
theorem injective (h : ℝ) : Function.Injective (xcoord h):=by
  intro x y q;unfold xcoord at q
  have H:=(div_eq_div_iff (by positivity) (by positivity)).mp q
  apply Real.exp_injective;apply mul_right_cancel₀ (exp_ne_zero h);linear_combination H

theorem parameter_gain {s t : ℝ} (S : 0<s) (T : 0<t) (z : ℝ) :
    let h:=log (t/s)
    (s+t)*(speed h z*edgeBox s t (xcoord h z))=oneEdge h z :=by
  let h:=log (t/s);let x:=xcoord h z
  have E : t=s*exp h:=by dsimp [h];rw [exp_log (div_pos T S)];field_simp
  change (s+t)*(speed h z*edgeBox s t x)=oneEdge h z
  unfold oneEdge edgeBox;rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro y _
  have H:=normalize s (exp h) x y S.ne'
  rw [←E] at H
  change (s+t)*(x*(1-x)*(s*(1-x)*(1-y)+t*x*y)⁻¹)=_
  calc _=(s+t)*x*(1-x)/((1-x)*(1-y)*s+x*y*t):=by ring_nf
       _=_:=H

theorem finite_integrable {s t : ℝ} (S : 0<s) (T : 0<t) : IntegrableOn (edgeBox s t) (Ioo 0 1):=by
  let h:=log (t/s)
  have R : xcoord h '' univ=Ioo 0 1:=by rw [Set.image_univ,x_range]
  rw [←R];apply (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun z _=>(x_jet h z).hasDerivWithinAt) (injective h).injOn (edgeBox s t)).mpr
  rw [integrableOn_univ]
  have E : (fun z : ℝ=>|speed h z| • edgeBox s t (xcoord h z))=fun z=>(s+t)⁻¹*oneEdge h z:=by
    funext z;rw [abs_of_pos (speed_pos _ _),smul_eq_mul,←parameter_gain S T];dsimp only [h];field_simp
  change Integrable (fun z : ℝ=>|speed h z| • edgeBox s t (xcoord h z))
  rw [E]
  exact (one_integrable h).const_mul _

theorem genuine_box6 {s t : ℝ} (S : 0<s) (T : 0<t) :
    (s+t)*box6zero s t=∫z,oneEdge (log (t/s)) z :=by
  let h:=log (t/s)
  have R : xcoord h '' univ=Ioo 0 1:=by rw [Set.image_univ,x_range]
  unfold box6zero;rw [←R,integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun z _=>(x_jet h z).hasDerivWithinAt) (injective h).injOn,MeasureTheory.setIntegral_univ,
      ←MeasureTheory.integral_const_mul]
  apply integral_congr_ae;apply Eventually.of_forall;intro z
  change (s+t)*(|speed h z| • edgeBox s t (xcoord h z))=_
  rw [abs_of_pos (speed_pos _ _),smul_eq_mul];exact parameter_gain S T z

theorem finite_box_shape {s t : ℝ} (S : 0<s) (T : 0<t) :
    (s+t)*box6zero s t-2*box6zero 1 1=log (t/s)^2/2:=by
  rw [genuine_box6 S T,show (2:ℝ)=1+1 by norm_num,genuine_box6 (by norm_num) (by norm_num)]
  norm_num
  exact full_exchange (log (t/s))

end AdS5CFT4.Perturbative.FourCusp.Box
#print axioms AdS5CFT4.Perturbative.FourCusp.Box.finite_integrable
#print axioms AdS5CFT4.Perturbative.FourCusp.Box.finite_box_shape
