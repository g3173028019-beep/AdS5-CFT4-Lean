import Mathlib
/-! # Actual classical equal-mass wall radial profile
m>0, f(x)=1/(1+e^{-mx}). Literal first and second derivatives,
both asymptotic vacua, and actual whole-line integrability
of f²(1−f)² via the finite-cutoff primitive. This is the
first-order wall profile, not a fitted tension integral.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.N1StarWall
def profile(m x:ℝ):ℝ:=1/(1+exp (-m*x))
def speed(m x:ℝ):ℝ:=m*profile m x*(1-profile m x)
def shape(m x:ℝ):ℝ:=profile m x^2*(1-profile m x)^2
def primitive(m x:ℝ):ℝ:=profile m x^2/2-profile m x^3/3

theorem profile_range(m x:ℝ):0<profile m x ∧ profile m x<1:=by
  unfold profile
  have E:=exp_pos (-m*x)
  exact ⟨by positivity,(div_lt_iff₀ (by positivity : 0<1+exp (-m*x))).mpr (by linarith)⟩
theorem profile_D(m x:ℝ):HasDerivAt (profile m) (speed m x) x:=by
  have I:=hasDerivAt_id' x
  have A:=((I.const_mul (-m)).exp).const_add 1
  have B:(1+exp (-m*x))≠0:=by positivity
  have H:= (hasDerivAt_const x (1:ℝ)).fun_div A B
  apply H.congr_deriv
  unfold speed profile
  field_simp [B] <;>ring
theorem speed_D(m x:ℝ):
    HasDerivAt (speed m) (m^2*profile m x*(1-profile m x)*(1-2*profile m x)) x:=by
  have F:=profile_D m x
  apply (((F.const_mul m).fun_mul (F.const_sub 1))).congr_deriv
  unfold speed
  ring

theorem profile_right{m:ℝ}(M:0 < m):Tendsto (profile m) atTop (𝓝 1):=by
  have T:Tendsto (fun x:ℝ↦exp (-m*x)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos M)).mpr tendsto_id)
  have H:=tendsto_const_nhds (x:=(1:ℝ)) |>.div (T.const_add 1) (by norm_num : (1:ℝ)+0≠0)
  change Tendsto (fun x:ℝ↦1/(1+exp (-m*x))) atTop (𝓝 1)
  convert H using 1 <;> simp [Pi.div_apply]
theorem profile_left{m:ℝ}(M:0 < m):Tendsto (profile m) atBot (𝓝 0):=by
  have T:Tendsto (fun x:ℝ↦exp (-m*x)) atBot atTop:=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_neg (neg_neg_of_pos M)).mpr tendsto_id)
  have U:Tendsto (fun x:ℝ↦1+exp (-m*x)) atBot atTop:=tendsto_atTop_mono (fun x↦by linarith) T
  exact (tendsto_const_nhds (x:=(1:ℝ))).div_atTop U
theorem prim_D(m x:ℝ):HasDerivAt (primitive m) (m*shape m x) x:=by
  have F:=profile_D m x
  apply (((F.pow 2).div_const 2).fun_sub ((F.pow 3).div_const 3)).congr_deriv
  unfold speed shape
  ring
theorem prim_right{m:ℝ}(M:0 < m):Tendsto (primitive m) atTop (𝓝 (1/6)):=by
  have P:=profile_right M
  have E:=((P.pow 2).div_const 2).sub ((P.pow 3).div_const 3)
  convert E using 1 <;>first | rfl | norm_num
theorem prim_left{m:ℝ}(M:0 < m):Tendsto (primitive m) atBot (𝓝 0):=by
  have P:=profile_left M
  convert ((P.pow 2).div_const 2).sub ((P.pow 3).div_const 3) using 1 <;>first | rfl | norm_num
theorem shape_cont(m:ℝ):Continuous (shape m):=by
  have H:Continuous (profile m):=continuous_iff_continuousAt.mpr fun x↦(profile_D m x).continuousAt
  unfold shape
  exact (H.pow 2).mul ((continuous_const.sub H).pow 2)
theorem primitive_integrable{m:ℝ}(M:0 < m):Integrable (fun x↦m*shape m x):=by
  have C:Continuous (fun x↦m*shape m x):=continuous_const.mul (shape_cont m)
  have E:∀x:ℝ,‖m*shape m x‖=m*shape m x:=fun x↦
    Real.norm_of_nonneg (mul_nonneg M.le (by unfold shape;positivity))
  have J:∀s:ℝ,(∫x in -s..s,‖m*shape m x‖)=primitive m s-primitive m (-s):=by
    intro s
    simp_rw [E]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _↦prim_D m x) (C.intervalIntegrable _ _)
  apply integrable_of_intervalIntegral_norm_tendsto (a:=fun s:ℝ↦ -s) (b:=id) (l:=atTop)
    (1/6) (fun s↦(C.intervalIntegrable _ _).1) tendsto_neg_atTop_atBot tendsto_id
  change Tendsto (fun s:ℝ↦∫x in -s..s,‖m*shape m x‖) atTop _
  simp_rw [J]
  simpa only [sub_zero,Function.comp_apply,id_eq] using
    ((prim_right M).sub ((prim_left M).comp tendsto_neg_atTop_atBot))
theorem shape_integrable{m:ℝ}(M:0 < m):Integrable (shape m):=by
  have H:=(primitive_integrable M).const_mul (1/m)
  have E: (fun x↦(1/m)*(m*shape m x))=shape m:=by
    funext x;field_simp [M.ne']
  rwa [E] at H
theorem actual_area{m:ℝ}(M:0 < m):(∫x,shape m x)=1/(6*m):=by
  have E:=integral_of_hasDerivAt_of_tendsto (prim_D m) (primitive_integrable M) (prim_left M) (prim_right M)
  rw [integral_const_mul,sub_zero] at E
  apply (eq_div_iff (by positivity : 6*m≠0)).mpr
  nlinarith
#print axioms profile_D
#print axioms speed_D
#print axioms primitive_integrable
#print axioms actual_area
end AdS5CFT4.Localization.N1StarWall
