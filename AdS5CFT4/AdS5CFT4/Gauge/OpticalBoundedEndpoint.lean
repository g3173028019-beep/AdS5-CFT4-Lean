import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace AdS5CFT4.Gauge.OpticalEndpoint
open Real Set Filter
open scoped Topology
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

theorem short_norm_from_left{K a b:ℝ}(kp:0≤K)(ab:a≤b)(short:(b-a)*K≤1/2){w:ℝ→E}
    (D:∀x∈Icc a b,DifferentiableAt ℝ w x)(B:∀x∈Icc a b,‖deriv w x‖≤K*‖w x‖):‖w b‖≤2*‖w a‖:=by
  have C:ContinuousOn (fun x=>‖w x‖) (Icc a b):=
    continuous_norm.comp_continuousOn (fun x hx=>(D x hx).continuousAt.continuousWithinAt)
  obtain ⟨m,hm,maxm⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab) C
  have V:‖w m-w a‖≤(K*‖w m‖)*‖m-a‖:=by
    apply Convex.norm_image_sub_le_of_norm_deriv_le D (fun x hx=>(B x hx).trans (mul_le_mul_of_nonneg_left (maxm hx) kp)) (convex_Icc a b) (left_mem_Icc.mpr ab) hm
  have M:‖m-a‖≤b-a:=by rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hm.1)];linarith [hm.2]
  have P:=V.trans (mul_le_mul_of_nonneg_left M (mul_nonneg kp (norm_nonneg _)))
  have Q:‖w m‖≤‖w m-w a‖+‖w a‖:=by simpa only [sub_add_cancel] using norm_add_le (w m-w a) (w a)
  have J:(b-a)*K*‖w m‖≤‖w m‖/2:=by nlinarith [mul_le_mul_of_nonneg_right short (norm_nonneg (w m))]
  have R:‖w m‖≤2*‖w a‖:=by nlinarith only [P,Q,J]
  exact (maxm (right_mem_Icc.mpr ab)).trans R

theorem bounded_endpoint_zero{K d:ℝ}(kp:0≤K)(dp:0<d){w:ℝ→E}
    (D:∀x∈Ioo 0 d,DifferentiableAt ℝ w x)(B:∀x∈Ioo 0 d,‖deriv w x‖≤K*‖w x‖)
    (L:Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0)):
    ∃ε>0,ε≤d∧∀x∈Ioo 0 ε,w x=0:=by
  let ε:=min d (1/(2*(K+1)))
  have ep:0<ε:=lt_min dp (by positivity)
  have ed:ε≤d:=min_le_left ..
  have es:ε*K≤1/2:=by
    have T:=mul_le_mul_of_nonneg_right (min_le_right d (1/(2*(K+1)))) kp
    have P:0<2*(K+1):=by positivity
    rw [show 1/(2*(K+1))*K=K/(2*(K+1)) by ring] at T
    exact T.trans ((div_le_iff₀ P).mpr (by linarith))
  refine ⟨ε,ep,ed,?_⟩
  intro x hx
  have C:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),‖w x‖≤2*‖w t‖:=by
    filter_upwards [Ioo_mem_nhdsGT hx.1] with t ht
    have S:Icc t x⊆Ioo 0 d:=fun y hy=>⟨ht.1.trans_le hy.1,hy.2.trans_lt (hx.2.trans_le ed)⟩
    have T:(x-t)*K≤1/2:=(mul_le_mul_of_nonneg_right (by linarith [hx.2,ht.1]) kp).trans es
    exact short_norm_from_left kp ht.2.le T (fun z hz=>D z (S hz)) (fun z hz=>B z (S hz))
  have N:=L.norm.const_mul 2
  simp only [norm_zero,mul_zero] at N
  exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds N C) (norm_nonneg _))
#print axioms bounded_endpoint_zero
end AdS5CFT4.Gauge.OpticalEndpoint
