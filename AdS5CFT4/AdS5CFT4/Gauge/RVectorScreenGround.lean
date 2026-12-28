import AdS5CFT4.Gauge.RVectorScreenEquation
import AdS5CFT4.Gauge.AxionScreenRayleigh
/-! Universal lower form estimate for the true vector radial operator.
We reuse only the earlier generic interval-cutoff convergence theorem.
Here p=(1-u⁴)/u, w=1/u, and a new positive transform is based on
p₀=(1-u²)/u and the actual reference profile u². -/
noncomputable section
namespace AdS5CFT4.Gauge.RVectorScreen
open Real Set Filter MeasureTheory
open scoped Topology Interval

def p0(u:ℝ):ℝ:=(1-u^2)/u
def work(f:ℝ→ℝ)(u:ℝ):ℝ:=2*(1/u^2-1)*(f u)^2
def workD(f d:ℝ→ℝ)(u:ℝ):ℝ:= -4/u^3*(f u)^2+4*(1/u^2-1)*f u*d u

theorem work_jet {f d:ℝ→ℝ}{u:ℝ}(hu:0<u)(F:HasDerivAt f (d u) u):
    HasDerivAt (work f) (workD f d u) u:=by
  have A:=(((hasDerivAt_id' u).pow 2).inv (pow_ne_zero _ hu.ne')).sub_const 1
  have B:HasDerivAt (fun t:ℝ=>1/t^2-1) (-2/u^3) u:=by
    convert A using 1
    · funext t;simp [one_div]
    · change -2/u^3 = -(2*u^(2-1)*1)/(u^2)^2
      field_simp [hu.ne'] <;>ring
  convert (B.mul (F.pow 2)).const_mul 2 using 1
  · funext t;change 2*(1/t^2-1)*(f t)^2=2*((1/t^2-1)*(f t)^2);ring
  · unfold workD
    change _=2*((-2/u^3)*(f u)^2+(1/u^2-1)*(2*(f u)^(2-1)*d u))
    norm_num <;>ring

theorem local_identity {u:ℝ}(hu:0<u)(a b:ℝ):
    p u*b^2-4*w u*a^2 =
    p0 u*(b-2/u*a)^2+(p u-p0 u)*b^2+
      (-4/u^3*a^2+4*(1/u^2-1)*a*b):=by
  unfold p p0 w
  field_simp [hu.ne'] <;>ring

theorem p0_nonneg {u:ℝ}(hu:0<u)(h1:u<1):0≤p0 u:=by
  unfold p0
  apply div_nonneg _ hu.le
  nlinarith [mul_nonneg hu.le (sub_nonneg.mpr h1.le)]

theorem extra_positive {u:ℝ}(hu:0<u)(h1:u<1):0≤p u-p0 u:=by
  have E:p u-p0 u=u*(1-u^2):=by
    unfold p p0;field_simp [hu.ne'] <;>ring
  rw [E]
  exact mul_nonneg hu.le (by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr h1.le)])

def energy(f d:ℝ→ℝ)(u:ℝ):ℝ:=p u*(d u)^2
def normDensity(f:ℝ→ℝ)(u:ℝ):ℝ:=w u*(f u)^2
abbrev domain:Set ℝ:=AxionScreen.domain

theorem local_lower {u:ℝ}(hu:0<u)(h1:u<1)(f d:ℝ→ℝ):
    4*normDensity f u+workD f d u≤energy f d u:=by
  have E:=local_identity hu (f u) (d u)
  have A:=mul_nonneg (p0_nonneg hu h1) (sq_nonneg (d u-2/u*f u))
  have B:=mul_nonneg (extra_positive hu h1) (sq_nonneg (d u))
  unfold normDensity workD energy
  linarith

structure Regular (f d:ℝ→ℝ):Prop where
  actual_deriv:∀u∈domain,HasDerivAt f (d u) u
  derivative_cont:ContinuousOn d domain
  uv:∃c:ℝ,Tendsto (fun u=>f u/u^2) (𝓝[>] (0:ℝ)) (𝓝 c)
  horizon:∃c:ℝ,Tendsto f (𝓝[<] (1:ℝ)) (𝓝 c)
  finite_energy:IntegrableOn (energy f d) domain
  finite_norm:IntegrableOn (normDensity f) domain
  positive_norm:0<∫u in domain,normDensity f u

theorem f_cont {f d:ℝ→ℝ}(R:Regular f d):ContinuousOn f domain:=
  fun u hu=>(R.actual_deriv u hu).continuousAt.continuousWithinAt
theorem p_cont:ContinuousOn p domain:=by
  unfold p;exact (continuous_const.sub (continuous_id.pow 4)).continuousOn.div continuousOn_id
    (fun u hu=>hu.1.ne')
theorem w_cont:ContinuousOn w domain:=by
  unfold w;exact continuous_const.continuousOn.div continuousOn_id (fun u hu=>hu.1.ne')
theorem energy_cont {f d:ℝ→ℝ}(R:Regular f d):ContinuousOn (energy f d) domain:=
  p_cont.mul (R.derivative_cont.pow 2)
theorem norm_cont {f d:ℝ→ℝ}(R:Regular f d):ContinuousOn (normDensity f) domain:=
  w_cont.mul ((f_cont R).pow 2)

theorem work_cont {f d:ℝ→ℝ}(R:Regular f d):ContinuousOn (workD f d) domain:=by
  have F:=f_cont R
  have U:∀u∈domain,u≠0:=fun u hu=>hu.1.ne'
  have A:ContinuousOn (fun u:ℝ=> -4/u^3) domain:=
    continuous_const.continuousOn.div (continuous_id.pow 3).continuousOn (fun u hu=>by change u^3≠0;exact pow_ne_zero _ (U u hu))
  have B:ContinuousOn (fun u:ℝ=>1/u^2-1) domain:=
    (continuous_const.continuousOn.div (continuous_id.pow 2).continuousOn (fun u hu=>by change u^2≠0;exact pow_ne_zero _ (U u hu))).sub continuous_const.continuousOn
  exact (A.mul (F.pow 2)).add (((continuous_const.continuousOn.mul B).mul F).mul R.derivative_cont)

theorem cutoff_lower {f d:ℝ→ℝ}(R:Regular f d){a b:ℝ}(ha:0<a)(ab:a≤b)(hb:b<1):
    4*(∫u in a..b,normDensity f u)+work f b-work f a≤∫u in a..b,energy f d u:=by
  have S:Icc a b⊆domain:=fun u hu=>⟨ha.trans_le hu.1,hu.2.trans_lt hb⟩
  have N:=((norm_cont R).mono S).intervalIntegrable_of_Icc ab (μ:=volume)
  have W:=((work_cont R).mono S).intervalIntegrable_of_Icc ab (μ:=volume)
  have E:=((energy_cont R).mono S).intervalIntegrable_of_Icc ab (μ:=volume)
  have J:∀u∈Icc a b,HasDerivAt (work f) (workD f d u) u:=fun u hu=>
    work_jet (S hu).1 (R.actual_deriv u (S hu))
  have B:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (fun u hu=>J u (by simpa [uIcc_of_le ab] using hu)) W
  have M:=intervalIntegral.integral_mono_on ab ((N.const_mul 4).add W) E
    (fun u hu=>local_lower (S hu).1 (S hu).2 f d)
  rw [intervalIntegral.integral_add (N.const_mul 4) W,intervalIntegral.integral_const_mul,B] at M
  linarith

theorem work_lower {f:ℝ→ℝ}{c:ℝ}(F:Tendsto (fun u=>f u/u^2) (𝓝[>] (0:ℝ)) (𝓝 c)):
    Tendsto (work f) (𝓝[>] 0) (𝓝 0):=by
  have U:=AxionScreen.ε_limit
  have P: Tendsto (fun u:ℝ=>2*(1-u^2)) (𝓝[>] 0) (𝓝 2):=by
    simpa using ((U.pow 2).const_sub 1).const_mul 2
  have E: Tendsto (fun u=>2*(1-u^2)*(f u/u^2)^2*u^2) (𝓝[>] 0) (𝓝 0):=by
    simpa using ((P.mul (F.pow 2)).mul (U.pow 2))
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with u (hu:0<u)
  unfold work
  field_simp [hu.ne'] <;>ring

theorem work_upper {f:ℝ→ℝ}{c:ℝ}(F:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 c)):
    Tendsto (work f) (𝓝[<] 1) (𝓝 0):=by
  have U:Tendsto (fun u:ℝ=>u) (𝓝[<] 1) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=((tendsto_const_nhds (x:=(1:ℝ))).div (U.pow 2) (by norm_num)).sub_const 1
  have E: Tendsto (fun u=>2*(1/u^2-1)*(f u)^2) (𝓝[<] 1) (𝓝 0):=by
    simpa using (A.const_mul 2).mul (F.pow 2)
  exact E

theorem universal_lower {f d:ℝ→ℝ}(R:Regular f d):
    4*(∫u in domain,normDensity f u)≤∫u in domain,energy f d u:=by
  obtain ⟨c,U⟩:=R.uv;obtain ⟨h,V⟩:=R.horizon
  have A:=work_lower U
  have B:=(work_upper V).comp AxionScreen.left_of_one
  have C:=((AxionScreen.cutoff_limit R.finite_norm).const_mul 4).add B |>.sub A
  have L:Tendsto (fun t=>(4:ℝ)*(∫u in t..1-t,normDensity f u)+work f (1-t)-work f t)
      (𝓝[>] (0:ℝ)) (𝓝 (4*(∫u in domain,normDensity f u))):=by simpa [Function.comp_def] using C
  apply le_of_tendsto_of_tendsto L (AxionScreen.cutoff_limit R.finite_energy)
  filter_upwards [AxionScreen.small_cutoff] with t ht
  exact cutoff_lower R ht.1 (by linarith [ht.2]) (by linarith [ht.1])
#print axioms local_identity
#print axioms work_jet
#print axioms cutoff_lower
#print axioms universal_lower
end AdS5CFT4.Gauge.RVectorScreen
