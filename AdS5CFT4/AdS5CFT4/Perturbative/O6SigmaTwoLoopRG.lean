import AdS5CFT4.Perturbative.O6SigmaRG

/-! The two-loop truncated O(6) RG invariant, deriving actual
logarithmic power of g from the independently specified beta
coefficient. The one-loop coefficient has its measured shell
derivation; beta1=1/π² is an explicit two-loop sigma-model
renormalization input (Alday–Maldacena 0708.0672v3 Eq.7.4).
The GKP effective matching t=1/(2g) at a unit order scale is
an additional physical input (Basso–Korchemsky 0901.4945 §5).
The overall matching factor and mass-to-RG-scale ratio are
not assumed or computed by this truncated flow. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Sigma
open Real Filter
open scoped Topology

def beta1:ℝ:=1/π^2
def coord2(t:ℝ):ℝ:=π/(2*t)+(log t-log (1+t/(2*π)))/4

theorem coord_derivative {t:ℝ}(T:0<t):
    HasDerivAt coord2 (-(beta0*t^2+beta1*t^3)⁻¹) t:=by
  have A:0<2*π:=by positivity
  have B:0<1+t/(2*π):=by positivity
  have H:=((hasDerivAt_id t).const_mul 2).inv (by positivity:(2*t:ℝ)≠0)
  have D1:HasDerivAt (fun z:ℝ=>π/(2*z)) (-(π*2)/(2*t)^2) t:=by
    convert H.const_mul π using 1 <;>simp [div_eq_mul_inv] <;>ring
  have D2:=hasDerivAt_log T.ne'
  have D3:HasDerivAt (fun z:ℝ=>1+z/(2*π)) (1/(2*π)) t:=by
    simpa using ((hasDerivAt_id t).div_const (2*π)).const_add 1
  have D4:=D3.log B.ne'
  unfold coord2
  convert D1.add ((D2.sub D4).div_const 4) using 1
  unfold beta0 beta1
  have C:0<(2/π)*t^2+(1/π^2)*t^3:=by positivity
  field_simp [pi_ne_zero,T.ne',A.ne',B.ne',C.ne'] <;>ring

def twoScale(μ t:ℝ):ℝ:=μ*exp (-coord2 t)

theorem actual_invariant {μ:ℝ}(M:0<μ){t:ℝ→ℝ}(T:0<t μ)
    (D:HasDerivAt t (-(beta0*(t μ)^2+beta1*(t μ)^3)/μ) μ):
    HasDerivAt (fun z=>twoScale z (t z)) 0 μ:=by
  let C:=beta0*(t μ)^2+beta1*(t μ)^3
  have P:0<C:=by unfold C beta0 beta1;positivity
  have H:HasDerivAt (fun z=>coord2 (t z)) (1/μ) μ:=by
    convert (coord_derivative T).comp μ D using 1
    · rfl
    · change 1/μ= -C⁻¹*(-C/μ)
      field_simp [M.ne',P.ne'] <;>ring
  have A:=H.neg.exp
  unfold twoScale
  convert (hasDerivAt_id μ).mul A using 1
  all_goals first | rfl | (try simp only [id,neg_div,one_mul];field_simp [M.ne'] <;>ring)

theorem coord_at_g {g:ℝ}(G:0<g):
    coord2 (1/(2*g))=π*g-(log (2*g)+log (1+1/(4*π*g)))/4:=by
  unfold coord2
  have A:0<2*g:=by positivity
  rw [Real.log_div one_ne_zero A.ne',Real.log_one,zero_sub]
  have H:(1/(2*g))/(2*π)=1/(4*π*g):=by field_simp [G.ne',pi_ne_zero] <;>ring
  rw [H]
  field_simp [G.ne',pi_ne_zero] <;>ring

theorem exact_twoScale_ratio {g μ:ℝ}(G:0<g)(M:0<μ):
    twoScale μ (1/(2*g))/(μ*exp (-π*g+log (2*g)/4))=
      exp (log (1+1/(4*π*g))/4):=by
  unfold twoScale
  rw [coord_at_g G]
  have H:-(π*g-(log (2*g)+log (1+1/(4*π*g)))/4)=
      (-π*g+log (2*g)/4)+log (1+1/(4*π*g))/4:=by ring
  rw [H,exp_add]
  field_simp [M.ne',(exp_pos _).ne'] <;>ring

theorem asymptotic_power {μ:ℝ}(M:0<μ):
    Tendsto (fun g=>twoScale μ (1/(2*g))/(μ*exp (-π*g+log (2*g)/4)))
      atTop (𝓝 1):=by
  have A:Tendsto (fun g:ℝ=>4*π*g) atTop atTop:=tendsto_id.const_mul_atTop (by positivity)
  have B:Tendsto (fun g:ℝ=>1/(4*π*g)) atTop (𝓝 0):=by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp A
  have C:Tendsto (fun g:ℝ=>1+1/(4*π*g)) atTop (𝓝 1):=by
    simpa using B.const_add 1
  have H:=((continuousAt_log (by norm_num: (1:ℝ)≠0)).tendsto.comp C).div_const 4
  have J:=Real.continuous_exp.continuousAt.tendsto.comp H
  have K:Tendsto (fun g:ℝ=>exp (log (1+1/(4*π*g))/4)) atTop (𝓝 1):=by
    simpa [Function.comp_def] using J
  apply K.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  exact (exact_twoScale_ratio G M).symm

#print axioms actual_invariant
#print axioms exact_twoScale_ratio
#print axioms asymptotic_power
end AdS5CFT4.Perturbative.O6Sigma
