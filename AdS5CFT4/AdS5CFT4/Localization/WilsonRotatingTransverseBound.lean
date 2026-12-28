import AdS5CFT4.Localization.WilsonRotatingTransversePhysical
/-! No exponentially decaying Dirichlet bound state in the selected
real internal half-line channel. A true Wronskian argument uses
the independently verified decaying Jost profile. The scope is
C2 solutions with both field and derivative tending to zero,
not a general spectral-theory completeness assertion. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WilsonRotating

theorem decayD_lim{a:ℝ}(A:0<a):Tendsto (decayerD a) atTop (𝓝 0):=by
  have H:=tanh_lim (by norm_num:0<(1:ℝ))
  simp only [one_mul] at H
  have Q:Tendsto q atTop (𝓝 0):=by unfold q;simpa using (H.pow 2).const_sub 1
  have T:Tendsto (fun x:ℝ=>-a*x) atTop atBot:=by
    simpa [Function.comp_def,neg_mul] using tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos A).2 tendsto_id)
  unfold decayerD
  simpa only [mul_zero,neg_mul,Function.comp_apply] using (Q.sub ((H.const_add a).const_mul a)).mul (tendsto_exp_atBot.comp T)

theorem decay_positive{a x:ℝ}(A:0<a)(X:0≤x):0<decayer a x:=by
  unfold decayer
  have T:0≤tanh x:=by rw [tanh_eq_sinh_div_cosh];exact div_nonneg (sinh_nonneg_iff.mpr X) (cosh_pos _).le
  exact mul_pos (by linarith) (exp_pos _)

def Wronskian(a:ℝ)(f:ℝ→ℝ)(x:ℝ):ℝ:=deriv f x*decayer a x-f x*decayerD a x

theorem wronskian_zero_deriv{a:ℝ}{f:ℝ→ℝ}
    (F:Differentiable ℝ f)(G:Differentiable ℝ (deriv f))
    (ODE:∀x:ℝ,0<x→-(deriv (deriv f) x)+potential x*f x=(1-a^2)*f x)
    {x:ℝ}(X:0<x):HasDerivAt (Wronskian a f) 0 x:=by
  have H:=(((G x).hasDerivAt).mul (decay_first a x)).sub (((F x).hasDerivAt).mul (decay_second a x))
  have E:deriv (deriv f) x=(potential x-(1-a^2))*f x:=by linarith [ODE x X]
  rw [E] at H
  convert H using 1 <;> first | rfl | ring

theorem no_decaying_dirichlet{a:ℝ}(A:0<a){f:ℝ→ℝ}
    (F:Differentiable ℝ f)(G:Differentiable ℝ (deriv f))
    (ODE:∀x:ℝ,0<x→-(deriv (deriv f) x)+potential x*f x=(1-a^2)*f x)
    (D:f 0=0)(L:Tendsto f atTop (𝓝 0))(L':Tendsto (deriv f) atTop (𝓝 0)):
    ∀x:ℝ,0≤x→f x=0:=by
  have Wlim:Tendsto (Wronskian a f) atTop (𝓝 0):=by
    unfold Wronskian
    simpa using (L'.mul (actual_decaying a A)).sub (L.mul (decayD_lim A))
  have Wdiff:DifferentiableOn ℝ (Wronskian a f) (Ioi 0):=
    fun t T=>(wronskian_zero_deriv F G ODE T).differentiableAt.differentiableWithinAt
  have Wder:EqOn (deriv (Wronskian a f)) 0 (Ioi 0):=
    fun t T=>(wronskian_zero_deriv F G ODE T).deriv
  have Wconst(x y:ℝ)(X:0<x)(Y:0<y):Wronskian a f x=Wronskian a f y:=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi Wdiff Wder X Y
  have W0(x:ℝ)(X:0<x):Wronskian a f x=0:=by
    have H:Tendsto (Wronskian a f) atTop (𝓝 (Wronskian a f x)):=by
      refine (tendsto_const_nhds (x:=Wronskian a f x) (f:=atTop)).congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with y Y
      exact Wconst x y X Y
    exact tendsto_nhds_unique H Wlim
  let g:ℝ→ℝ:=fun x=>f x/decayer a x
  have gD(x:ℝ)(X:0<x):HasDerivAt g 0 x:=by
    have H:=((F x).hasDerivAt).div (decay_first a x) (decay_positive A X.le).ne'
    change HasDerivAt g (Wronskian a f x/(decayer a x)^2) x at H
    rw [W0 x X,zero_div] at H
    exact H
  have gd:DifferentiableOn ℝ g (Ioi 0):=fun t T=>(gD t T).differentiableAt.differentiableWithinAt
  have gd0:EqOn (deriv g) 0 (Ioi 0):=fun t T=>(gD t T).deriv
  have gConst(x y:ℝ)(X:0<x)(Y:0<y):g x=g y:=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi gd gd0 X Y
  have gLim:Tendsto g (𝓝[>]0) (𝓝 0):=by
    have H:ContinuousAt g 0:=(F 0).continuousAt.div (decay_first a 0).continuousAt (decay_positive A le_rfl).ne'
    have E:g 0=0:=by unfold g;rw [D,zero_div]
    have I:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rw [E] at I
    exact I
  intro x X
  rcases X.eq_or_lt with Z|P
  · rw [←Z,D]
  · have H:Tendsto g (𝓝[>]0) (𝓝 (g x)):=by
      refine (tendsto_const_nhds (x:=g x) (f:=𝓝[>] (0:ℝ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t T
      exact gConst x t P T
    have R:g x=0:=tendsto_nhds_unique H gLim
    exact (div_eq_zero_iff).mp R |>.resolve_right (decay_positive A P.le).ne'

#print axioms no_decaying_dirichlet
end AdS5CFT4.Localization.WilsonRotating
