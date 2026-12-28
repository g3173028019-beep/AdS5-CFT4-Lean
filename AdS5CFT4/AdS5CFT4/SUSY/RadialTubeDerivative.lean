import AdS5CFT4.SUSY.RadialTubeCells
import Mathlib.Analysis.Calculus.SmoothSeries
/-! Genuine separately holomorphic complex-time/angle continuation of
all mixed radial jets in Re t>|Im θ|. The derivative interchange is
justified by an actual uniform summable neighborhood majorant at every
interior point. It is not Lorentzian continuation beyond the OPE tube. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialAngular
open Real Complex Filter Set PositiveCrossing RadialSpectralInverse Metric
open scoped Topology Classical

lemma tube_time_cell_deriv{ι:Type*}(d:ι→AngularDatum)(m n:ℕ)(t θ:ℂ)(p:AngularCell ι):
    HasDerivAt (fun z=>tubeCell d m n z θ p) (tubeCell d (m+1) n t θ p) t:=by
  unfold tubeCell
  have D:=((hasDerivAt_id t).const_mul (-(tubeEnergy d p:ℂ))).cexp
  convert (D.const_mul ((tubeReference d p:ℂ)*(-(tubeEnergy d p:ℂ))^m)).mul_const (angularJet p.2 n θ) using 1
  · funext z;rfl
  · simp only [id_eq,mul_one,pow_succ]
    ring

lemma tube_angle_cell_deriv{ι:Type*}(d:ι→AngularDatum)(m n:ℕ)(t θ:ℂ)(p:AngularCell ι):
    HasDerivAt (fun z=>tubeCell d m n t z p) (tubeCell d m (n+1) t θ p) θ:=
  (actual_angular_jet_deriv p.2 n θ).const_mul _

lemma time_ball_margin(t θ z:ℂ)(a:ℝ)(A:2*a=t.re-|θ.im|)(Z:z∈ball t a):
    a≤z.re-|θ.im|:=by
  have M:‖z-t‖<a:=by simpa [mem_ball,dist_eq_norm] using Z
  have K:|z.re-t.re|≤‖z-t‖:=by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z-t)
  have F:=neg_le_abs (z.re-t.re)
  linarith

lemma angle_ball_margin(t θ z:ℂ)(a:ℝ)(A:2*a=t.re-|θ.im|)(Z:z∈ball θ a):
    a≤t.re-|z.im|:=by
  have M:‖z-θ‖<a:=by simpa [mem_ball,dist_eq_norm] using Z
  have K:|z.im-θ.im|≤‖z-θ‖:=by simpa [Complex.sub_im] using Complex.abs_im_le_norm (z-θ)
  have F:|z.im|≤|z.im-θ.im|+|θ.im|:=by
    simpa only [sub_add_cancel] using abs_add_le (z.im-θ.im) θ.im
  linarith

theorem actual_tube_time_derivative{ι:Type*}(d:ι→AngularDatum)(D:SpinSupport d)
    (R:Summable (tubeReference d))(m n:ℕ)(t θ:ℂ)(H:|θ.im|<t.re):
    HasDerivAt (fun z=>tubeJet d m n z θ) (tubeJet d (m+1) n t θ) t:=by
  let a:ℝ:=(t.re-|θ.im|)/2
  have A:0<a:=by dsimp [a];linarith
  have A2:2*a=t.re-|θ.im|:=by dsimp [a];ring
  have M:t∈ball t a:=mem_ball_self A
  exact hasDerivAt_tsum_of_isPreconnected (t:=ball t a) (y₀:=t)
    (g:=fun p z=>tubeCell d m n z θ p) (g':=fun p z=>tubeCell d (m+1) n z θ p)
    (R.mul_right (momentBound ((m+1)+n) a)) isOpen_ball (convex_ball t a).isPreconnected
    (fun p z _=>tube_time_cell_deriv d m n z θ p)
    (fun p z hz=>actual_tube_jet_major d D (m+1) n z θ a A (time_ball_margin t θ z a A2 hz) p)
    M (actual_tube_jet_summable d D R m n t θ H).of_norm M

theorem actual_tube_angle_derivative{ι:Type*}(d:ι→AngularDatum)(D:SpinSupport d)
    (R:Summable (tubeReference d))(m n:ℕ)(t θ:ℂ)(H:|θ.im|<t.re):
    HasDerivAt (fun z=>tubeJet d m n t z) (tubeJet d m (n+1) t θ) θ:=by
  let a:ℝ:=(t.re-|θ.im|)/2
  have A:0<a:=by dsimp [a];linarith
  have A2:2*a=t.re-|θ.im|:=by dsimp [a];ring
  have M:θ∈ball θ a:=mem_ball_self A
  exact hasDerivAt_tsum_of_isPreconnected (t:=ball θ a) (y₀:=θ)
    (g:=fun p z=>tubeCell d m n t z p) (g':=fun p z=>tubeCell d m (n+1) t z p)
    (R.mul_right (momentBound (m+(n+1)) a)) isOpen_ball (convex_ball θ a).isPreconnected
    (fun p z _=>tube_angle_cell_deriv d m n t z p)
    (fun p z hz=>actual_tube_jet_major d D m (n+1) t z a A (angle_ball_margin t θ z a A2 hz) p)
    M (actual_tube_jet_summable d D R m n t θ H).of_norm M

#print axioms actual_tube_time_derivative
#print axioms actual_tube_angle_derivative
end AdS5CFT4.SUSY.RadialAngular
