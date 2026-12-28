import AdS5CFT4.Perturbative.SphereKobaNielsenComplex
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Genuine differentiation under the integral with a margin
to all boundaries of the absolute-convergence tube. A logarithmic
world-sheet insertion is bounded by two nearby real Koba–Nielsen
kernels; no formal interchange of divergent series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Sphere
open Real MeasureTheory Set Filter Metric
open scoped Topology

def complexIntegral(a b:ℂ):ℂ:=∫z:ℂ,complexKN a b z
def insA(a b z:ℂ):ℂ:=(Real.log (‖z‖^2):ℂ)*complexKN a b z

theorem point_jet(a b z:ℂ)(h0:z≠0):
    HasDerivAt (fun w=>complexKN w b z) (insA a b z) a:=by
  let X:ℝ:=‖z‖^2
  have hX:0<X:=sq_pos_of_pos (norm_pos_iff.mpr h0)
  have H:((X:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr hX.ne'
  have E(w:ℂ):complexKN w b z=Complex.exp ((Real.log X:ℂ)*(w-1))*
      ((‖z-1‖^2:ℝ):ℂ)^(b-1):=by
    unfold complexKN
    change (X:ℂ)^(w-1)*_=_
    rw [Complex.cpow_def_of_ne_zero H,←Complex.ofReal_log hX.le]
  simp_rw [E]
  have D:=((hasDerivAt_id a).sub_const (1:ℂ)).const_mul (Real.log X:ℂ)
  have J:=D.cexp.mul_const (((‖z-1‖^2:ℝ):ℂ)^(b-1))
  convert J using 1
  all_goals (simp [insA,E,X] <;> ring)

theorem log_power_bound(X t p q d:ℝ)(hX:0<X)(hd:0<d)
    (hlo:p≤t-d)(hhi:t+d≤q):
    |Real.log X| *X^t≤(X^p+X^q)/d:=by
  by_cases h:X≤1
  · have L:|Real.log X|≤X^(-d)/d:=by
      rw [abs_of_nonpos (Real.log_nonpos hX.le h)]
      simpa only [neg_div,neg_neg] using neg_le_neg (Real.neg_rpow_div_le_log hX.le hd)
    calc |Real.log X| *X^t ≤ (X^(-d)/d)*X^t:=mul_le_mul_of_nonneg_right L (by positivity)
      _=X^(t-d)/d:=by rw [show t-d= -d+t by ring,Real.rpow_add hX];ring
      _≤X^p/d:=(div_le_div_iff_of_pos_right hd).2 (Real.rpow_le_rpow_of_exponent_ge hX h hlo)
      _≤_:=by apply (div_le_div_iff_of_pos_right hd).2; linarith [Real.rpow_nonneg hX.le p,Real.rpow_nonneg hX.le q]
  · have H:1≤X:=le_of_not_ge h
    have L:|Real.log X|≤X^d/d:=by
      rw [abs_of_nonneg (Real.log_nonneg H)]
      exact Real.log_le_rpow_div hX.le hd
    calc |Real.log X| *X^t ≤ (X^d/d)*X^t:=mul_le_mul_of_nonneg_right L (by positivity)
      _=X^(t+d)/d:=by rw [show t+d=d+t by ring,Real.rpow_add hX];ring
      _≤X^q/d:=(div_le_div_iff_of_pos_right hd).2 (Real.rpow_le_rpow_of_exponent_le H hhi)
      _≤_:=by apply (div_le_div_iff_of_pos_right hd).2; linarith [Real.rpow_nonneg hX.le p,Real.rpow_nonneg hX.le q]

theorem local_insertion_bound(a b w z:ℂ)(d:ℝ)(hd:0<d)
    (hw:‖w-a‖<d)(h0:z≠0)(h1:z≠1):
    ‖insA w b z‖≤(knKernel (a.re-2*d) b.re z+knKernel (a.re+2*d) b.re z)/d:=by
  have W:|w.re-a.re|<d:=by
    exact (show |w.re-a.re|≤‖w-a‖ from by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w-a)).trans_lt hw
  have L:=log_power_bound (‖z‖^2) (w.re-1) (a.re-2*d-1) (a.re+2*d-1) d
    (sq_pos_of_pos (norm_pos_iff.mpr h0)) hd (by linarith [(abs_lt.mp W).1]) (by linarith [(abs_lt.mp W).2])
  rw [insA,norm_mul,Complex.norm_real,Real.norm_eq_abs,complex_norm w b z h0 h1]
  unfold knKernel
  rw [←mul_assoc]
  calc _≤(((‖z‖^2)^(a.re-2*d-1)+(‖z‖^2)^(a.re+2*d-1))/d)*((‖z-1‖^2)^(b.re-1)):=
        mul_le_mul_of_nonneg_right L (by positivity)
       _=_:=by ring

theorem measured_complex_derivative(a b:ℂ)(ha:0<a.re)(hb:0<b.re)(hs:a.re+b.re<1):
    Integrable (insA a b) ∧
    HasDerivAt (fun w=>complexIntegral w b) (∫z:ℂ,insA a b z) a:=by
  let d:=min a.re (1-a.re-b.re)/4
  have hd:0<d:=div_pos (lt_min ha (by linarith)) (by norm_num)
  have hlow:0<a.re-2*d:=by unfold d;linarith [min_le_left a.re (1-a.re-b.re)]
  have hhigh:a.re+2*d+b.re<1:=by unfold d;linarith [min_le_right a.re (1-a.re-b.re)]
  have L:Integrable (knKernel (a.re-2*d) b.re):=kn_absolute _ _ hlow hb (by linarith)
  have H:Integrable (knKernel (a.re+2*d) b.re):=kn_absolute _ _ (by linarith) hb hhigh
  have B:Integrable (fun z:ℂ=>(knKernel (a.re-2*d) b.re z+knKernel (a.re+2*d) b.re z)/d):=
    (L.add H).div_const d
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun w z=>complexKN w b z) (F':=fun w z=>insA w b z)
    (bound:=fun z=>(knKernel (a.re-2*d) b.re z+knKernel (a.re+2*d) b.re z)/d)
    (ball_mem_nhds a hd) ?_ ((complex_absolute_iff a b).2 ⟨ha,hb,hs⟩) ?_ ?_ B ?_
  · exact Filter.Eventually.of_forall (fun w=>(complexKN_measurable w b).aestronglyMeasurable)
  · apply Measurable.aestronglyMeasurable
    unfold insA
    exact (by fun_prop : Measurable (fun z:ℂ=>(Real.log (‖z‖^2):ℂ))).mul (complexKN_measurable a b)
  · filter_upwards [volume.ae_ne (0:ℂ),volume.ae_ne (1:ℂ)] with z h0 h1 w hw
    exact local_insertion_bound a b w z d hd (by simpa [mem_ball,dist_eq_norm] using hw) h0 h1
  · filter_upwards [volume.ae_ne (0:ℂ)] with z h0 w _
    exact point_jet w b z h0
#print axioms local_insertion_bound
#print axioms measured_complex_derivative
end AdS5CFT4.Perturbative.Sphere
