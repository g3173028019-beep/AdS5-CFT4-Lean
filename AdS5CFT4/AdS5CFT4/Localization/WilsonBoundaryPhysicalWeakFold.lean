import AdS5CFT4.Localization.WilsonBoundaryPhysicalWeakWeight
/-! Weak physical roots escape as 1/g, not the mirror roots.
The exact half-turn fold removes every odd Fourier power;
the first surviving actual coefficient consequently has g⁴. -/
noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z w z_ne z_cont circle_int)
open CurvatureNotebookBessel (z_half w_half circle_shift_integral)
open SchurGas (circle)
local notation "posZero" => 𝓝[>] (0:ℝ)

def weakFold(g:ℝ)(x:ℂ)(t:ℝ):ℂ:=z t^2/(x^2-z t^2)*L g t

lemma L_half(g t:ℝ):L g (t+1/2)=L g t:=by
  unfold L logReal
  rw [w_half,Complex.neg_re,mul_neg,BoundaryFlavor.sinhc_even]

lemma weakFold_exact(g:ℝ){x:ℂ}(X:1<‖x‖)(t:ℝ):
    weakFold g x t=(density g x t+density g x (t+1/2))/2:=by
  have U:=offCircle X.ne' t
  have V:=offCircle X.ne' (t+1/2)
  rw [z_half,sub_neg_eq_add] at V
  have W:x^2-z t^2≠0:=by rw [show x^2-z t^2=(x-z t)*(x+z t) by ring];exact mul_ne_zero U V
  unfold weakFold density
  rw [L_half,z_half,sub_neg_eq_add]
  field_simp [U,V,W]
  ring

lemma weakFold_binding(g:ℝ){x:ℂ}(X:1<‖x‖):
    P g x=∫t,weakFold g x t ∂circle:=by
  have J:Integrable (fun t=>density g x (t+1/2)) circle:=circle_int _ ((density_cont g X.ne').comp (continuous_id.add continuous_const))
  unfold P
  simp_rw [weakFold_exact g X]
  rw [integral_div,integral_add (density_int g X.ne') J,circle_shift_integral _ (density_periodic g x)]
  ring

def weakH(s:ℝ):ℝ:=1/(4*Real.sin (angle s))
lemma weakH_pos{s:ℝ}(A:s∈Ioo 0 (1/4)):0<weakH s:=by unfold weakH;positivity [pSin_pos A]

lemma g_radius_exact{g s:ℝ}(G:0<g)(A:s∈Ioo 0 (1/4)):
    g*pRadius g s=weakH s+Real.sqrt (g^2+weakH s^2):=by
  have J:g*pDelta g s=weakH s:=by unfold pDelta weakH;field_simp [G.ne',(pSin_pos A).ne']
  have H:g*B (pDelta g s)=Real.sqrt (g^2+weakH s^2):=by
    apply (sq_eq_sq₀ (mul_nonneg G.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).1
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_add,mul_one,←mul_pow,J]
  unfold pRadius
  rw [mul_add,J,H]

lemma g_radius_lower{g s:ℝ}(G:0<g)(A:s∈Ioo 0 (1/4)):weakH s≤g*pRadius g s:=by rw [g_radius_exact G A];linarith [Real.sqrt_nonneg (g^2+weakH s^2)]

lemma g_radius_limit{s:ℝ}(A:s∈Ioo 0 (1/4)):
    Tendsto (fun g=>g*pRadius g s) posZero (𝓝 (2*weakH s)):=by
  have D:Tendsto (fun g:ℝ=>g) posZero (𝓝 0):=nhdsWithin_le_nhds
  have H:=(Real.continuous_sqrt.continuousAt.tendsto.comp ((D.pow 2).add_const (weakH s^2))).const_add (weakH s)
  rw [zero_pow (by norm_num:2≠0),zero_add,Real.sqrt_sq (weakH_pos A).le,←two_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  exact (g_radius_exact G A).symm

def weakX(s:ℝ):ℂ:=(2*weakH s:ℝ)*z s
lemma weakX_ne{s:ℝ}(A:s∈Ioo 0 (1/4)):weakX s≠0:=by unfold weakX;exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) (weakH_pos A)).ne') (z_ne s)

lemma g_root_limit{s:ℝ}(A:s∈Ioo 0 (1/4)):
    Tendsto (fun g:ℝ=>(g:ℂ)*pPlus g s) posZero (𝓝 (weakX s)):=by
  have H:= (Complex.continuous_ofReal.continuousAt.tendsto.comp (g_radius_limit A)).mul_const (z s)
  apply H.congr
  intro g
  unfold pPlus radialX
  change ((g*pRadius g s:ℝ):ℂ)*z s=_
  push_cast
  ring

def weakDen(g s t:ℝ):ℂ:=((g:ℂ)*pPlus g s)^2-(g:ℂ)^2*z t^2
def weakDensity(g s t:ℝ):ℂ:=z t^2/weakDen g s t*(weakWeight g t:ℂ)

lemma weak_den_bound{g s:ℝ}(G:0<g)(A:s∈Ioo 0 (1/4))(H:g≤weakH s/2)(t:ℝ):
    weakH s^2/2≤‖weakDen g s t‖:=by
  have L:0<weakH s:=weakH_pos A
  have R:0<pRadius g s:=zero_lt_one.trans (pRadius_gt G A)
  have J:‖((g:ℂ)*pPlus g s)^2‖=(g*pRadius g s)^2:=by
    rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G]
    unfold pPlus
    rw [radial_norm R.le]
  have K:‖(g:ℂ)^2*z t^2‖=g^2:=by rw [norm_mul,norm_pow,norm_pow,z_norm,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G]
  have M:=norm_sub_norm_le (((g:ℂ)*pPlus g s)^2) ((g:ℂ)^2*z t^2)
  rw [J,K] at M
  have N:weakH s^2≤(g*pRadius g s)^2:=pow_le_pow_left₀ L.le (g_radius_lower G A) 2
  have Q:g^2≤(weakH s/2)^2:=pow_le_pow_left₀ G.le H 2
  unfold weakDen
  nlinarith

lemma weak_binding{g s:ℝ}(G:0<g)(A:s∈Ioo 0 (1/4)):
    P g (pPlus g s)/(g:ℂ)^4=∫t,weakDensity g s t ∂circle:=by
  rw [weakFold_binding g (pPlus_norm G A),←integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall (fun t=>by
    have X:pPlus g s-z t≠0:=offCircle (pPlus_norm G A).ne' t
    have Y:pPlus g s+z t≠0:=by
      have J:=offCircle (pPlus_norm G A).ne' (t+1/2)
      rwa [z_half,sub_neg_eq_add] at J
    have K:pPlus g s^2-z t^2≠0:=by rw [show pPlus g s^2-z t^2=(pPlus g s-z t)*(pPlus g s+z t) by ring];exact mul_ne_zero X Y
    have N:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
    unfold weakFold weakDensity weakDen L weakWeight
    rw [show ((g:ℂ)*pPlus g s)^2-(g:ℂ)^2*z t^2=(g:ℂ)^2*(pPlus g s^2-z t^2) by ring]
    push_cast
    field_simp [N,K]
    <;>ring)

#print axioms g_root_limit
#print axioms weak_den_bound
#print axioms weak_binding
end AdS5CFT4.Localization.BoundaryDressing
