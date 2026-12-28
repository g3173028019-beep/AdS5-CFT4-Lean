import AdS5CFT4.Gauge.AxionScreenGroundTransform
/-! Integrate the actual pointwise positive transform on every interior
cutoff. Keep genuine finite boundary work, derive a universal quadratic-form
inequality for arbitrary regular profiles, not a polynomial ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionScreen
open Real Set Filter MeasureTheory
open scoped Topology Interval

def energy(f d:ℝ→ℝ)(u:ℝ):ℝ:=p u*(d u)^2
def normDensity(f:ℝ→ℝ)(u:ℝ):ℝ:=w u*(f u)^2

def domain: Set ℝ:=Ioo 0 1
structure Regular (f d:ℝ→ℝ):Prop where
  actual_deriv:∀u∈domain,HasDerivAt f (d u) u
  derivative_cont:ContinuousOn d domain
  uv:∃c:ℝ,Tendsto (fun u=>f u/u^4) (𝓝[>] (0:ℝ)) (𝓝 c)
  horizon:∃c:ℝ,Tendsto f (𝓝[<] (1:ℝ)) (𝓝 c)
  finite_energy:IntegrableOn (energy f d) domain
  finite_norm:IntegrableOn (normDensity f) domain
  positive_norm:0<∫u in domain,normDensity f u

theorem f_cont {f d:ℝ→ℝ}(R:Regular f d):ContinuousOn f domain:=
  fun u hu=>(R.actual_deriv u hu).continuousAt.continuousWithinAt

theorem p_cont:ContinuousOn p domain:=by
  unfold p;exact (continuous_const.sub (continuous_id.pow 4)).continuousOn.div (continuous_id.pow 3).continuousOn
    (fun u hu=>by change u^3≠0;exact pow_ne_zero _ hu.1.ne')
theorem w_cont:ContinuousOn w domain:=by
  unfold w;exact continuous_const.continuousOn.div (continuous_id.pow 3).continuousOn (fun u hu=>by change u^3≠0;exact pow_ne_zero _ hu.1.ne')

theorem energy_cont {f d:ℝ→ℝ}(R:Regular f d):ContinuousOn (energy f d) domain:=
  p_cont.mul (R.derivative_cont.pow 2)
theorem norm_cont {f d:ℝ→ℝ}(R:Regular f d):ContinuousOn (normDensity f) domain:=
  w_cont.mul ((f_cont R).pow 2)

theorem work_cont {f d:ℝ→ℝ}(R:Regular f d):ContinuousOn (workDeriv f d) domain:=by
  have Jc:Continuous J:=by unfold J H P DP;fun_prop
  have Gc:Continuous G:=by unfold G P;fun_prop
  have DJc:Continuous DJ:=by unfold DJ H DH DP DDP P;fun_prop
  have DGc:Continuous DG:=by unfold DG H DP P;fun_prop
  have F:=f_cont R
  have D:=R.derivative_cont
  have Z:∀u∈domain,G u≠0:=fun u hu=>(G_positive hu.1 hu.2.le).ne'
  unfold workDeriv
  exact (((DJc.continuousOn.mul Gc.continuousOn).sub (Jc.continuousOn.mul DGc.continuousOn)).div
      (Gc.pow 2).continuousOn (fun u hu=>pow_ne_zero _ (Z u hu))).mul (F.pow 2) |>.add
      ((Jc.continuousOn.div Gc.continuousOn Z).mul ((continuous_const.continuousOn.mul F).mul D))

theorem cutoff_lower {f d:ℝ→ℝ}(R:Regular f d){a b:ℝ}(a0:0<a)(ab:a≤b)(b1:b<1):
    (23/2)*(∫u in a..b,normDensity f u)+boundaryWork f b-boundaryWork f a≤∫u in a..b, energy f d u:=by
  have S:Icc a b⊆domain:=fun u hu=>⟨a0.trans_le hu.1,hu.2.trans_lt b1⟩
  have N:=((norm_cont R).mono S).intervalIntegrable_of_Icc ab (μ:=volume)
  have W:=((work_cont R).mono S).intervalIntegrable_of_Icc ab (μ:=volume)
  have E:=((energy_cont R).mono S).intervalIntegrable_of_Icc ab (μ:=volume)
  have J:∀u∈Icc a b,HasDerivAt (boundaryWork f) (workDeriv f d u) u:=fun u hu=>
    work_jet (S hu).1 (S hu).2 (R.actual_deriv u (S hu))
  have B:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (fun u hu=>J u (by simpa [uIcc_of_le ab] using hu)) W
  have M:=intervalIntegral.integral_mono_on ab ((N.const_mul (23/2)).add W) E
    (fun u hu=>by simpa [normDensity,energy,mul_assoc] using local_lower (S hu).1 (S hu).2 f d)
  rw [intervalIntegral.integral_add (N.const_mul (23/2)) W,intervalIntegral.integral_const_mul,B] at M
  linarith
#print axioms cutoff_lower
end AdS5CFT4.Gauge.AxionScreen
