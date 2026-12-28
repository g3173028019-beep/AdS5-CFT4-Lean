import AdS5CFT4.Perturbative.O6SigmaBackground

/-! The literal quadratic coefficient of the constrained
sphere derivative Gram about a great-circle background.
Use the punctured small-amplitude limit of actual measured
Gram, not a postulated curvature operator. The temporal
branch is k=0; the spatial branch gives four transverse
−k² curvature terms and one distinguished tangent. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Sigma
open Real Set Filter
open scoped Topology

theorem radius_cont(y:V5):Continuous (fun e=>radius e y):=by unfold radius;fun_prop
theorem radius_zero(y:V5):radius 0 y=1:=by simp [radius]

theorem radial_rational(e:ℝ)(y:V5)(A:0<1-e^2*norm5 y):
    radius e y-1= -(e^2*norm5 y)/(radius e y+1):=by
  have H:0<radius e y:=sqrt_pos.2 A
  apply (eq_div_iff (by positivity:radius e y+1≠0)).2
  have B:(radius e y)^2=1-e^2*norm5 y:=sq_sqrt A.le
  linear_combination B

def regularHessian(e k:ℝ)(y v:V5):ℝ:=
  norm5 v-k^2*transverse4 y-
    2*k*v 0*e*norm5 y/(radius e y+1)+
    2*k*e*dot5 y v*y 0/radius e y+
    e^2*(dot5 y v)^2/(radius e y)^2

theorem actual_quotient(e k t:ℝ)(y v:V5)(A:0<1-e^2*norm5 y)(E:e≠0):
    (gram (tangent e k t y v) (tangent e k t y v)-k^2-2*k*e*v 0)/e^2=
      regularHessian e k y v:=by
  rw [tangent_gram_expansion e k t y v A]
  calc
    _=(2*k*e*(v 0*(radius e y-1)-radialJet e y v*y 0)+
        e^2*(norm5 v-k^2*transverse4 y)+(radialJet e y v)^2)/e^2:=by ring
    _=_:=by
      rw [radial_rational e y A]
      unfold regularHessian radialJet
      have B:0<radius e y:=sqrt_pos.2 A
      field_simp [E,B.ne',show radius e y+1≠0 by positivity]
      <;>ring

theorem regular_cont_at_zero(k:ℝ)(y v:V5):ContinuousAt (fun e=>regularHessian e k y v) 0:=by
  have R:Continuous (fun e=>radius e y):=radius_cont y
  have A:ContinuousAt (fun e=>2*k*v 0*e*norm5 y/(radius e y+1)) 0:=
    (by fun_prop : ContinuousAt (fun e=>2*k*v 0*e*norm5 y) 0).div
      (R.add continuous_const).continuousAt (by simp [radius_zero])
  have B:ContinuousAt (fun e=>2*k*e*dot5 y v*y 0/radius e y) 0:=
    (by fun_prop : ContinuousAt (fun e=>2*k*e*dot5 y v*y 0) 0).div
      R.continuousAt (by simp [radius_zero])
  have C:ContinuousAt (fun e=>e^2*(dot5 y v)^2/(radius e y)^2) 0:=
    (by fun_prop : ContinuousAt (fun e=>e^2*(dot5 y v)^2) 0).div
      (R.pow 2).continuousAt (by simp [radius_zero])
  exact (((continuousAt_const.sub A).add B).add C)

theorem actual_curvature_hessian(k t:ℝ)(y v:V5):
    Tendsto (fun e=>(gram (tangent e k t y v) (tangent e k t y v)-k^2-2*k*e*v 0)/e^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (norm5 v-k^2*transverse4 y)):=by
  have J:=regular_cont_at_zero k y v
  have H:regularHessian 0 k y v=norm5 v-k^2*transverse4 y:=by simp [regularHessian,radius_zero]
  have K:Tendsto (fun e=>regularHessian e k y v) (𝓝[≠] (0:ℝ))
      (𝓝 (norm5 v-k^2*transverse4 y)):=by
    rw [←H];exact J.tendsto.mono_left nhdsWithin_le_nhds
  apply K.congr'
  have C:Continuous (fun e:ℝ=>1-e^2*norm5 y):=by fun_prop
  have L:Tendsto (fun e:ℝ=>1-e^2*norm5 y) (𝓝 (0:ℝ)) (𝓝 1):=by
    simpa using C.tendsto 0
  have P:∀ᶠ e:ℝ in 𝓝[≠] 0,0<1-e^2*norm5 y:=
    (L.eventually_const_lt zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [P,self_mem_nhdsWithin] with e A E
  exact (actual_quotient e k t y v A E).symm

theorem time_space_actual_quad(k t:ℝ)(y vt vx:V5):
    Tendsto (fun e=>((gram (tangent e 0 t y vt) (tangent e 0 t y vt))+
      gram (tangent e k t y vx) (tangent e k t y vx)-k^2-2*k*e*vx 0)/e^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (norm5 vt+norm5 vx-k^2*transverse4 y)):=by
  have A:=actual_curvature_hessian 0 t y vt
  simp only [zero_pow (by decide:2≠0),zero_mul,sub_zero] at A
  have B:=actual_curvature_hessian k t y vx
  have H:=A.add B
  convert H using 1
  · funext e;rw [←add_div];congr 1;ring
  · ring

#print axioms actual_curvature_hessian
#print axioms time_space_actual_quad
end AdS5CFT4.Perturbative.O6Sigma
