import AdS5CFT4.Moduli.D3SymmetricThermalUV
/-! Genuine singular UV limit of the original radial EL on the
selected exact two-term profile. This fixes a particular inhomogeneous
coefficient, not a restriction on all embeddings or other falloffs. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3SymmetricThermal
open Real Set Filter
open scoped Topology ContDiff

def uvTrial(k c z:ℝ):ℝ:=z*uvR k c (z^4)

theorem uv_trial_derivative(k c z:ℝ):
    HasDerivAt (uvTrial k c) (uvW k c (z^4)) z:=by
  unfold uvTrial uvR uvW
  have D:HasDerivAt (fun t:ℝ=>k*t+c*t^5) (k+5*c*z^4) z:=by
    convert ((hasDerivAt_id' z).const_mul k).add (((hasDerivAt_id' z).pow 5).const_mul c) using 1 <;> norm_num <;> ring
  convert D using 1
  funext t;ring

theorem uvP_smooth{k:ℝ}(hk:0<k)(c:ℝ):ContDiffAt ℝ 2 (uvP k c) 0:=by
  have A:0<uvR k c 0^4+k^2:=by positivity
  have B:0<(1+(1-(0:ℝ))*uvW k c 0^2):=by simp [uvW];positivity
  have F:uvF k c 0≠0:=by rw [uvF_zero];positivity
  unfold uvP uvA uvF uvR uvW
  fun_prop (disch:=first | exact A.ne' | exact B.ne' | exact F | positivity | norm_num)

theorem uvP_diff_near{k:ℝ}(hk:0<k)(c:ℝ):
    ∀ᶠ s:ℝ in 𝓝 0,DifferentiableAt ℝ (uvP k c) s:=by
  have A:∀ s:ℝ,0<uvR k c s^4+k^2:=fun s=>by positivity
  have C:ContinuousAt (fun s:ℝ=>1+(1-s)*uvW k c s^2) 0:=by unfold uvW;fun_prop
  have B:0<1+(1-(0:ℝ))*uvW k c 0^2:=by simp [uvW];positivity
  have E:∀ᶠ s:ℝ in 𝓝 0,0<1+(1-s)*uvW k c s^2:=C (lt_mem_nhds B)
  filter_upwards [E] with s hs
  have AF:uvF k c s≠0:=by unfold uvF;exact (sqrt_pos.mpr hs).ne'
  unfold uvP uvA uvF uvR uvW
  fun_prop (disch:=first | exact (A s).ne' | exact hs.ne' | exact AF | positivity)

theorem uv_fourth_right:Tendsto (fun z:ℝ=>z^4) (𝓝[>] 0) (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have C:ContinuousAt (fun z:ℝ=>z^4) 0:=by fun_prop
    have H := C.continuousWithinAt (s:=Ioi (0:ℝ))
    change Tendsto (fun z:ℝ=>z^4) (𝓝[>] 0) (𝓝 ((0:ℝ)^4)) at H
    simpa using H
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (pow_pos (show 0<z from hz) 4 : 0<z^4)

theorem uv_actual_residual_identity{k c z:ℝ}(hz:0<z)
    (D:DifferentiableAt ℝ (uvP k c) (z^4)):
    (deriv (fun t=>momentum t (uvTrial k c t) (uvW k c (t^4)) k) z-
      force z (uvTrial k c z) (uvW k c (z^4)) k)/z=
      -2*uvP k c (z^4)/z^4+4*deriv (uvP k c) (z^4)-uvG k c (z^4)/z^4:=by
  have Z:=hasDerivAt_pow 4 z
  have P:=D.hasDerivAt.comp z Z
  have Q:=P.div (hasDerivAt_pow 2 z) (pow_ne_zero 2 hz.ne')
  have E:(fun t=>momentum t (uvTrial k c t) (uvW k c (t^4)) k)=ᶠ[𝓝 z]
      (fun t=>uvP k c (t^4)/t^2):=by
    filter_upwards [lt_mem_nhds hz] with t ht
    exact (uv_actual_PG ht k c).1
  have DD:HasDerivAt (fun t=>momentum t (uvTrial k c t) (uvW k c (t^4)) k) _ z:=
    Q.congr_of_eventuallyEq E
  rw [DD.deriv,show force z (uvTrial k c z) (uvW k c (z^4)) k=uvG k c (z^4)/z^3 from (uv_actual_PG hz k c).2]
  simp only [Function.comp_apply]
  field_simp [hz.ne'] <;>ring

theorem uv_actual_residual_limit{k:ℝ}(hk:0<k)(c:ℝ):
    Tendsto (fun z=>(deriv (fun t=>momentum t (uvTrial k c t) (uvW k c (t^4)) k) z-
      force z (uvTrial k c z) (uvW k c (z^4)) k)/z) (𝓝[>] 0)
      (𝓝 (2*k*(6*c-k)/(1+k^2))) :=by
  obtain ⟨P0,G0,P,G⟩:=uv_regular_jets hk c
  have Lp:Tendsto (fun s=>uvP k c s/s) (𝓝[>] 0) (𝓝 (k*(6*c+k^3)/(2*(1+k^2)))):=by
    simpa [P0,div_eq_mul_inv,mul_comm] using P.tendsto_slope_zero_right
  have Lg:Tendsto (fun s=>uvG k c s/s) (𝓝[>] 0) (𝓝 (k*(-6*c+k^3+2*k)/(1+k^2))) :=by
    simpa [G0,div_eq_mul_inv,mul_comm] using G.tendsto_slope_zero_right
  have Cp:ContinuousAt (deriv (uvP k c)) 0:=
    ((uvP_smooth hk c).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have Ld:Tendsto (deriv (uvP k c)) (𝓝[>] 0) (𝓝 (k*(6*c+k^3)/(2*(1+k^2)))):=by
    rw [←P.deriv];exact Cp.continuousWithinAt
  have L:=((Lp.comp uv_fourth_right).const_mul (-2)).add ((Ld.comp uv_fourth_right).const_mul 4)
  have LL:=L.sub (Lg.comp uv_fourth_right)
  have lim:-2*(k*(6*c+k^3)/(2*(1+k^2)))+4*(k*(6*c+k^3)/(2*(1+k^2)))-
      k*(-6*c+k^3+2*k)/(1+k^2)=2*k*(6*c-k)/(1+k^2):=by field_simp [show 1+k^2≠0 by positivity];ring
  rw [lim] at LL
  apply LL.congr'
  have D:∀ᶠ z:ℝ in 𝓝[>] 0,DifferentiableAt ℝ (uvP k c) (z^4):=
    uv_fourth_right.eventually ((uvP_diff_near hk c).filter_mono nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,D] with z hz hd
  rw [uv_actual_residual_identity hz hd]
  simp [Function.comp_def,div_eq_mul_inv,mul_assoc]

theorem uv_selected_EL_coefficient{k c:ℝ}(hk:0<k)
    (E:∀z∈Ioo (0:ℝ) 1,deriv (fun t=>momentum t (uvTrial k c t) (uvW k c (t^4)) k) z=
      force z (uvTrial k c z) (uvW k c (z^4)) k): c=k/6:=by
  have L:=uv_actual_residual_limit hk c
  have H:(fun z=>(deriv (fun t=>momentum t (uvTrial k c t) (uvW k c (t^4)) k) z-
      force z (uvTrial k c z) (uvW k c (z^4)) k)/z)=ᶠ[𝓝[>] 0] (fun _=>0):=by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num: (0:ℝ)<1)] with z hz
    rw [E z hz,sub_self,zero_div]
  have eq:=tendsto_nhds_unique (L.congr' H) (tendsto_const_nhds)
  have A:1+k^2≠0:=by positivity
  simp [div_eq_zero_iff,A,hk.ne'] at eq
  linarith

#print axioms uv_actual_residual_limit
#print axioms uv_selected_EL_coefficient
end AdS5CFT4.Moduli.D3SymmetricThermal
