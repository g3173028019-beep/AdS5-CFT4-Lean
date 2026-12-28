import AdS5CFT4.Moduli.D3MagneticKernel
/-! Genuine orbital kernel of a W root in the selected
orthogonal linear-scalar background X^I=b x, X^J=M:
M²+b²x² replaces the constant mass in that coordinate.
The independent one-dimensional Mehler PDE is verified
with the time parameter of the original W quadratic
operator; a scalar gradient is not another 2d Landau plane.
-/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real Filter MeasureTheory Set
open scoped Topology
def oscAmp(b t:ℝ):ℝ:=sqrt (amp (2*b) t)
def oscWidth(b t:ℝ):ℝ:=width (2*b) t
def oscCross(b t:ℝ):ℝ:=b/sinh (2*b*t)
def oscKernel(b t x y:ℝ):ℝ:=
    oscAmp b t*exp (-oscWidth b t*(x^2+y^2)+oscCross b t*x*y)
theorem actual_osc_amp_width {b t:ℝ}(bp:0<b)(tp:0<t):
    0<oscAmp b t ∧ 0<oscWidth b t∧
    HasDerivAt (oscAmp b) (-2*oscWidth b t*oscAmp b t) t ∧
    HasDerivAt (oscWidth b) (b^2-4*(oscWidth b t)^2) t:=by
  obtain ⟨P,Q,A,W⟩:=amp_width (show 0<2*b by positivity) tp
  refine ⟨sqrt_pos.mpr P,Q,?_,?_⟩
  · unfold oscAmp oscWidth
    apply (A.sqrt P.ne').congr_deriv
    have sq:=sq_sqrt P.le
    field_simp [(sqrt_pos.mpr P).ne']
    rw [sq]
    ring
  · unfold oscWidth
    apply W.congr_deriv
    ring
theorem actual_osc_cross_jet {b t:ℝ}(bp:0<b)(tp:0<t):
    HasDerivAt (oscCross b) (-4*oscWidth b t*oscCross b t) t:=by
  unfold oscCross oscWidth width
  have sh:sinh (2*b*t)≠0:=(sinh_pos_iff.mpr (by positivity:0<2*b*t)).ne'
  apply (((hasDerivAt_const t b).div (((hasDerivAt_id t).const_mul (2*b)).sinh) sh)).congr_deriv
  simp only [id_eq]
  field_simp [sh] <;>ring
theorem osc_width_cross_square {b t:ℝ}(bp:0<b)(tp:0<t):
    (oscCross b t)^2=4*(oscWidth b t)^2-b^2:=by
  unfold oscWidth oscCross width
  have sh:sinh (2*b*t)≠0:=(sinh_pos_iff.mpr (by positivity:0<2*b*t)).ne'
  rw [show (2*b)*cosh ((2*b)*t)/(4*sinh ((2*b)*t))=b*cosh (2*b*t)/(2*sinh (2*b*t)) by ring]
  have R:=cosh_sq_sub_sinh_sq (2*b*t)
  generalize he:sinh (2*b*t)=S at sh R ⊢
  generalize hc:cosh (2*b*t)=C at R ⊢
  field_simp [sh]
  linear_combination -4*R
theorem osc_dx(b t x y:ℝ):
    HasDerivAt (fun z=>oscKernel b t z y)
      ((-2*oscWidth b t*x+oscCross b t*y)*oscKernel b t x y) x:=by
  unfold oscKernel
  have H:=(((((hasDerivAt_pow 2 x).add_const (y^2)).const_mul (-oscWidth b t)).fun_add
    (((hasDerivAt_id x).const_mul (oscCross b t)).mul_const y)).exp).const_mul (oscAmp b t)
  apply H.congr_deriv
  simp only [id_eq]
  ring
theorem osc_dxx(b t x y:ℝ):
    deriv (deriv (fun z=>oscKernel b t z y)) x=
      (-2*oscWidth b t+(-2*oscWidth b t*x+oscCross b t*y)^2)*oscKernel b t x y:=by
  have E:deriv (fun z=>oscKernel b t z y)=
    (fun z=>(-2*oscWidth b t*z+oscCross b t*y)*oscKernel b t z y):=
      funext (fun z=>(osc_dx b t z y).deriv)
  rw [E]
  have j:=(((hasDerivAt_id x).const_mul (-2*oscWidth b t)).add_const (oscCross b t*y)).fun_mul (osc_dx b t x y)
  have E:=j.deriv
  change deriv (fun z=>(-2*oscWidth b t*z+oscCross b t*y)*oscKernel b t z y) x=_ at E
  rw [E]
  simp only [id_eq]
  ring
theorem true_oscillator_heat_PDE {b t:ℝ}(bp:0<b)(tp:0<t)(x y:ℝ):
    deriv (fun s=>oscKernel b s x y) t=
      deriv (deriv (fun z=>oscKernel b t z y)) x-b^2*x^2*oscKernel b t x y:=by
  obtain ⟨_,_,A,W⟩:=actual_osc_amp_width bp tp
  have j:=A.fun_mul ((((W.neg).mul_const (x^2+y^2)).fun_add
    (((actual_osc_cross_jet bp tp).mul_const x).mul_const y)).exp)
  have ej:HasDerivAt (fun s=>oscKernel b s x y) _ t:=j
  rw [ej.deriv,osc_dxx]
  unfold oscKernel
  have E:=osc_width_cross_square bp tp
  linear_combination -(y^2*oscAmp b t*exp (-oscWidth b t*(x^2+y^2)+oscCross b t*x*y))*E
#print axioms true_oscillator_heat_PDE
end AdS5CFT4.Moduli.Schwinger
