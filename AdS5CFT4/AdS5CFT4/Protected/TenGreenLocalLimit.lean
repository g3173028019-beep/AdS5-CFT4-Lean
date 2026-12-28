import AdS5CFT4.Protected.TenGreenLocalScale
import AdS5CFT4.Protected.TenGreenLocalFlat
/-! Fixed σ>0 local scaling, including the first curvature
correction. The small parameter h=(k+2)^−1 comes from the
actual scalar spectrum shift, not a fitted mass. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local
open Real Filter Set
open scoped Topology

lemma scale_zero_right{σ:ℝ}(hσ:0<σ):
 Tendsto (fun h:ℝ=>σ*h) (𝓝[>] 0) (𝓝[>] 0):=by
 apply tendsto_nhdsWithin_iff.mpr
 constructor
 · have T:Tendsto (fun h:ℝ=>σ*h) (𝓝 0) (𝓝 (σ*0)):= (continuous_const.mul continuous_id).continuousAt
   rw [mul_zero] at T
   exact T.mono_left nhdsWithin_le_nhds
 · filter_upwards [self_mem_nhdsWithin] with h hh
   exact mul_pos hσ (show 0<h from hh)

lemma A_ratio{σ:ℝ}(hσ:0<σ):
 Tendsto (fun h:ℝ=>(A σ h-σ)/h^2) (𝓝[>] 0) (𝓝 (σ^3/6)):=by
 have T:=(sinh_ratio.comp (scale_zero_right hσ)).const_mul (σ^3)
 rw [show σ^3*(1/6:ℝ)=σ^3/6 by ring] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with h hh
 have H:0<h:=hh
 unfold A
 simp only [Function.comp_apply]
 field_simp [hσ.ne',H.ne'] <;>ring

lemma B_ratio{σ:ℝ}(hσ:0<σ):
 Tendsto (fun h:ℝ=>(B σ h-1)/h^2) (𝓝[>] 0) (𝓝 (σ^2/2)):=by
 have T:=(cosh_ratio.comp (scale_zero_right hσ)).const_mul (σ^2)
 rw [show σ^2*(1/2:ℝ)=σ^2/2 by ring] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with h hh
 have H:0<h:=hh
 unfold B
 simp only [Function.comp_apply]
 field_simp [hσ.ne',H.ne'] <;>ring

lemma A_lead{σ:ℝ}(hσ:0<σ):Tendsto (A σ) (𝓝[>] 0) (𝓝 σ):=by
 have H:Tendsto (fun h:ℝ=>h) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 have T:=((A_ratio hσ).mul (H.pow 2)).add_const σ
 rw [zero_pow (by decide:2≠0),mul_zero,zero_add] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with h hh
 field_simp [(show 0<h from hh).ne'] <;>ring

lemma B_lead{σ:ℝ}(hσ:0<σ):Tendsto (B σ) (𝓝[>] 0) (𝓝 1):=by
 have H:Tendsto (fun h:ℝ=>h) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 have T:=((B_ratio hσ).mul (H.pow 2)).add_const 1
 rw [zero_pow (by decide:2≠0),mul_zero,zero_add] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with h hh
 field_simp [(show 0<h from hh).ne'] <;>ring

theorem real_local_limit{σ:ℝ}(hσ:0<σ):
 Tendsto (scaled σ) (𝓝[>] 0) (𝓝 (flat σ)):=by
 apply ((A_lead hσ).add (B_lead hσ) |>.const_mul (exp (-σ))).div
     (((A_lead hσ).pow 3).const_mul (8*π^2)) (by positivity)

lemma scaled_difference{σ h:ℝ}(hσ:0<σ)(hh:0<h):
 (scaled σ h-flat σ)/h^2=
 exp (-σ)*((A σ h-σ)/h^2*(σ^3-(σ+1)*((A σ h)^2+A σ h*σ+σ^2))+
   (B σ h-1)/h^2*σ^3)/(8*π^2*(A σ h)^3*σ^3):=by
 have HA:0<A σ h:=by unfold A;exact div_pos (sinh_pos_iff.mpr (mul_pos hσ hh)) hh
 unfold flat scaled
 field_simp [pi_ne_zero,hσ.ne',hh.ne',HA.ne'] <;>ring

theorem real_curvature_limit{σ:ℝ}(hσ:0<σ):
 Tendsto (fun h:ℝ=>(scaled σ h-flat σ)/h^2) (𝓝[>] 0) (𝓝 (-exp (-σ)/(24*π^2))) :=by
 let L:=𝓝[>] (0:ℝ)
 have E:=A_lead hσ
 have W:Tendsto (fun h=>σ^3-(σ+1)*((A σ h)^2+A σ h*σ+σ^2)) L
  (𝓝 (σ^3-(σ+1)*(σ^2+σ*σ+σ^2))):=
   tendsto_const_nhds.sub (((E.pow 2).add (E.mul_const σ) |>.add_const (σ^2)).const_mul (σ+1))
 have D:0<8*π^2*σ^3*σ^3:=by positivity
 have T:=(((A_ratio hσ).mul W).add ((B_ratio hσ).mul_const (σ^3))).const_mul (exp (-σ))
 have Q:=T.div (((E.pow 3).const_mul (8*π^2)).mul_const (σ^3)) D.ne'
 have V:exp (-σ)*(σ^3/6*(σ^3-(σ+1)*(σ^2+σ*σ+σ^2))+σ^2/2*σ^3)/
   (8*π^2*σ^3*σ^3)= -exp (-σ)/(24*π^2):=by
   field_simp [hσ.ne',pi_ne_zero] <;>ring
 rw [V] at Q
 apply Q.congr'
 filter_upwards [self_mem_nhdsWithin] with h hh
 exact (scaled_difference hσ (show 0<h from hh)).symm

theorem actual_KK_flat{σ:ℝ}(hσ:0<σ):
 Tendsto (fun k:ℕ=>canonical k (σ*invCharge k)/((k:ℝ)+2)^3) atTop (𝓝 (flat σ)):=by
 simp_rw [actual_scaled _ hσ]
 exact (real_local_limit hσ).comp inv_charge_limit

theorem actual_KK_curvature{σ:ℝ}(hσ:0<σ):
 Tendsto (fun k:ℕ=>((k:ℝ)+2)^2*(canonical k (σ*invCharge k)/((k:ℝ)+2)^3-flat σ))
 atTop (𝓝 (-exp (-σ)/(24*π^2))):=by
 have T:=(real_curvature_limit hσ).comp inv_charge_limit
 apply T.congr
 intro k
 rw [Function.comp_apply,actual_scaled k hσ,invCharge]
 field_simp [show (k:ℝ)+2≠0 by positivity] <;>ring

#print axioms actual_KK_flat
#print axioms actual_KK_curvature
end AdS5CFT4.Protected.TenGreen.Local
