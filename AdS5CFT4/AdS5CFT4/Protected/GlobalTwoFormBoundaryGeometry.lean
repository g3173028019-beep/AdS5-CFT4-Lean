import AdS5CFT4.Protected.GlobalTwoFormOriginSmooth
import AdS5CFT4.Protected.GlobalTwoFormPhysical
/-! Selected actual normal-mode endpoint geometry. The Cartesian
smooth extension agrees component-by-component with the global
coframe field, with the actual radius derivative d(tanρ)/dρ.
At the boundary the original tangential response has power cos^mρ
and no cos^(-m) source. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm
open Real Complex Filter
open AdS4CFT3.OneLoop.Frame
open scoped Quaternion Topology

theorem true_radius_deriv(r:ℝ)(A:0<r)(B:r<Real.pi/2):
 HasDerivAt bScale (aScale r ^ 2) r:=by
 have H:Real.cos r≠0:=(cos_positive r A B).ne'
 have D:HasDerivAt bScale _ r:=((Real.hasDerivAt_sin r).div (Real.hasDerivAt_cos r) H)
 convert D using 1
 unfold aScale
 field_simp [H]
 linear_combination -(Real.sin_sq_add_cos_sq r)

lemma amp_global(m:ℕ)(r:ℝ)(A:0<r)(B:r<Real.pi/2)(q:H)(hq:‖q‖=1):
 amp m (bScale r•q)=Real.cos r^(m+2):=by
 unfold amp
 rw [norm_radius _ (b_positive r A B) q hq,←original_metric_identity r A B,
   Real.sqrt_sq (a_positive r A B).le]
 unfold aScale
 simp
lemma amp_pair(m:ℕ)(r:ℝ)(A:0<r)(B:r<Real.pi/2)(q:H)(hq:‖q‖=1):
 amp m (bScale r•q)*bScale r^2=hp m r:=by
 rw [amp_global m r A B q hq]
 unfold hp bScale
 rw [pow_add]
 field_simp [(cos_positive r A B).ne'] <;>ring

lemma cartSpace_linear_left(m:ℕ)(y v w:H)(s:ℝ):
 cartSpace m y (s•v) w=s*cartSpace m y v w:=by
 have E:=dtheta_scale s 1 v w
 have T:=theta_scale 1 s y v
 simp only [one_smul,mul_one,one_mul] at E T
 unfold cartSpace
 rw [E,T,real_inner_smul_right]
 ring

theorem origin_full_read(m:ℕ)(r:ℝ)(A:0<r)(B:r<Real.pi/2)(q:H)(hq:‖q‖=1)(i j:Fin 3):
 (-I*(cartTime m (bScale r•q) (bScale r•frame i q):ℂ))=
    coeffF m r*(if i=0 then 1 else 0) ∧
 (cartSpace m (bScale r•q) ((aScale r^2)•q) (bScale r•frame i q):ℂ)=
    coeffG m r*(if i=0 then 1 else 0) ∧
 (cartSpace m (bScale r•q) (bScale r•frame i q) (bScale r•frame j q):ℂ)=
    coeffH m r*(eps i j 0:ℂ):=by
 constructor
 · rw [cart_time_pullback m _ q hq i,amp_pair m r A B q hq,coeffF]
   split_ifs <;>simp
 constructor
 · rw [cartSpace_linear_left,cart_radial_pullback m _ (b_positive r A B) q hq i,
       original_metric_identity r A B,coeffG]
   have E:=amp_pair m r A B q hq
   have Z:bScale r≠0:=(b_positive r A B).ne'
   have H:(1+bScale r^2:ℝ)≠0:=by positivity
   split_ifs <;>push_cast <;>field_simp [show (bScale r:ℂ)≠0 by exact_mod_cast Z,
     show (1+(bScale r:ℂ)^2)≠0 by exact_mod_cast H] <;>try ring
   exact_mod_cast (by linear_combination -E :
      -(bScale r^2*amp m (bScale r•q))= -hp m r)
 · rw [cart_angular_pullback m _ q hq i j,amp_pair m r A B q hq,coeffH]
   push_cast;ring

def uvH(m:ℕ)(x:ℝ):ℝ:=(1-x^2)*x^m
def uvG(m:ℕ)(x:ℝ):ℝ:= -sqrt (1-x^2)*x^(m+1)
theorem true_UV_coords(m:ℕ)(r:ℝ)(A:0<r)(B:r<Real.pi/2):
 coeffH m r=(uvH m (Real.cos r):ℂ)∧coeffG m r=(uvG m (Real.cos r):ℂ):=by
 have H:Real.sin r^2=1-Real.cos r^2:=by linarith [Real.sin_sq_add_cos_sq r]
 constructor
 · simp [coeffH,hp,uvH,H]
 · unfold coeffG hp bScale uvG
   rw [←H,sqrt_sq (sin_positive r A B).le]
   push_cast
   rw [pow_succ]
   field_simp [show (Real.sin r:ℂ)≠0 by exact_mod_cast (sin_positive r A B).ne',
      show (Real.cos r:ℂ)≠0 by exact_mod_cast (cos_positive r A B).ne'] <;>ring

theorem actual_UV_response(m:ℕ):
 Tendsto (fun x:ℝ=>uvH m x/x^m) (𝓝[Set.Ioi 0] 0) (𝓝 1)∧
 Tendsto (fun x:ℝ=>uvG m x/x^(m+1)) (𝓝[Set.Ioi 0] 0) (𝓝 (-1)):=by
 have E:∀ᶠ x:ℝ in 𝓝[Set.Ioi 0] 0,0<x:=self_mem_nhdsWithin
 constructor
 · have L:Tendsto (fun x:ℝ=>1-x^2) (𝓝[Set.Ioi 0] 0) (𝓝 1):=by
     have H:Continuous (fun x:ℝ=>1-x^2):=by fun_prop
     have C:ContinuousWithinAt (fun x:ℝ=>1-x^2) (Set.Ioi 0) 0:=
       H.continuousAt.continuousWithinAt
     unfold ContinuousWithinAt at C
     simpa using C
   apply L.congr'
   filter_upwards [E] with x H
   simp [uvH,show x^m≠0 by positivity]
 · have L:Tendsto (fun x:ℝ=> -sqrt (1-x^2)) (𝓝[Set.Ioi 0] 0) (𝓝 (-1)):=by
     have H:Continuous (fun x:ℝ=> -sqrt (1-x^2)):=by fun_prop
     have C:ContinuousWithinAt (fun x:ℝ=> -sqrt (1-x^2)) (Set.Ioi 0) 0:=
       H.continuousAt.continuousWithinAt
     unfold ContinuousWithinAt at C
     simpa using C
   apply L.congr'
   filter_upwards [E] with x H
   unfold uvG
   field_simp [show x^(m+1)≠0 by positivity]

#print axioms origin_full_read
#print axioms actual_UV_response
end AdS5CFT4.Protected.GlobalTwoForm
