import AdS5CFT4.Perturbative.GKPLongitudinalFoldRegular
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! True local L² domain of the two independent static-gauge
longitudinal zero-frequency waves at a fold. The divergent 1/σ
solution does not belong to the ordinary physical L² space;
the measured regular σ² wave does. Do not identify this local
domain with the source's analytically shifted periodic determinant. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set Filter MeasureTheory
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

theorem inverse_pole_not_L2(f:ℝ→ℝ){a:ℝ}(A:a≠0)
    (H:Tendsto (fun x=>x*f x) (𝓝[>] 0) (𝓝 a)){d:ℝ}(D:0<d):
    ¬IntegrableOn (fun x=>f x^2) (Ioo (0:ℝ) d) :=by
  intro J
  let c:=|a|/2
  have C:0<c:=div_pos (abs_pos.mpr A) (by norm_num)
  have T:Tendsto (fun x=>|x*f x|) (𝓝[>] 0) (𝓝 |a|):=
    continuous_abs.continuousAt.tendsto.comp H
  have E:=T.eventually (Ioi_mem_nhds (show c < |a| by unfold c;linarith [abs_pos.mpr A]))
  obtain ⟨e,E0,P⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp E
  let l:=min d e
  have L:0<l:=lt_min D E0
  have K:IntegrableOn (fun x=>f x^2) (Ioo 0 l):=J.mono_set (Ioo_subset_Ioo le_rfl (min_le_left _ _))
  have N:IntegrableOn (fun x:ℝ=>x^(-2:ℝ)) (Ioo 0 l):=by
    apply (K.const_mul ((c^2)⁻¹)).mono'
    · exact (show Measurable (fun x:ℝ=>x^(-2:ℝ)) by fun_prop).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x X
      have V:c < |x*f x|:=by
        -- use the selected smaller interval to obtain a uniform pole bound
        exact P ⟨X.1,X.2.trans_le (min_le_right d e)⟩
      change c < |x*f x| at V
      have W:c^2≤(x*f x)^2:=by
        rw [←sq_abs (x*f x)]
        exact pow_le_pow_left₀ C.le V.le _
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg X.1.le _),Real.rpow_neg X.1.le,Real.rpow_two]
      field_simp [(sq_pos_of_pos X.1).ne',(sq_pos_of_pos C).ne']
      exact (div_le_iff₀ (sq_pos_of_pos X.1)).mpr (by simpa [mul_pow,mul_comm] using W)
  have F: -1<(-2:ℝ):=(intervalIntegral.integrableOn_Ioo_rpow_iff L).mp N
  norm_num at F

theorem regular_tends_zero(p:Modulus):
    Tendsto (longRegular p) (𝓝[>] 0) (𝓝 0):=by
  have X:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have E: Tendsto (fun x=> (longRegular p x/x^2)*x^2) (𝓝[>] 0) (𝓝 ((1/3:ℝ)*0^2)):=
    (actual_long_regular_scaled_limit p).mul (X.pow 2)
  rw [zero_pow (by decide:2≠0),mul_zero] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x X
  field_simp [(show 0<x from X).ne']

theorem actual_regular_local_L2(p:Modulus):
    ∃d>0,IntegrableOn (fun x=>longRegular p x^2) (Ioo (0:ℝ) d):=by
  obtain ⟨d,D,H⟩:=fold_neighborhood p
  have E:∀ᶠ x in 𝓝[>] (0:ℝ),|longRegular p x| < 1:=by
    have A:∀ᶠ x in 𝓝[>] (0:ℝ),longRegular p x∈Metric.ball (0:ℝ) 1:=
      (regular_tends_zero p).eventually (Metric.ball_mem_nhds (0:ℝ) (show (0:ℝ)<1 by norm_num))
    simpa [Metric.mem_ball,Real.dist_eq] using A
  obtain ⟨e,E0,B⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp E
  let δ:=min d e
  have G:0<δ:=lt_min D E0
  refine ⟨δ,G,?_⟩
  have V:ContinuousOn (fun x=>longRegular p x^2) (Ioo 0 δ):=by
    intro x X
    exact ((actual_long_regular_jet p D H ⟨X.1,X.2.trans_le (min_le_left _ _)⟩).pow 2).continuousAt.continuousWithinAt
  have F:IsFiniteMeasure (volume.restrict (Ioo 0 δ)):=Real.isFiniteMeasure_restrict_Ioo _ _
  apply (integrable_const (1:ℝ)).mono' (V.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x X
  have A:|longRegular p x| < 1:=B ⟨X.1,X.2.trans_le (min_le_right _ _)⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
  exact (pow_le_one₀ (abs_nonneg _) A.le)

def longCombo(p:Modulus)(a b x:ℝ):ℝ:=a*foldQ p x+b*longRegular p x

theorem combo_pole_limit(p:Modulus)(a b:ℝ):
    Tendsto (fun x=>x*longCombo p a b x) (𝓝[>] 0) (𝓝 a):=by
  have X:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have H: Tendsto (fun x=>a*(x*foldQ p x)+b*(x*longRegular p x))
      (𝓝[>] 0) (𝓝 (a*1+b*(0*0))):=
    ((fold_quotient_limit p).const_mul a).add ((X.mul (regular_tends_zero p)).const_mul b)
  simp only [mul_one,mul_zero,add_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun x=>by unfold longCombo;ring)

theorem actual_local_normalizable_subspace(p:Modulus):
    ∃d>0,∀a b:ℝ,IntegrableOn (fun x=>longCombo p a b x^2) (Ioo 0 d) ↔ a=0:=by
  obtain ⟨d,D,H⟩:=actual_regular_local_L2 p
  refine ⟨d,D,fun a b=>?_⟩
  constructor
  · intro J
    by_contra A
    exact inverse_pole_not_L2 (longCombo p a b) A (combo_pole_limit p a b) D J
  · rintro rfl
    have E:(fun x=>longCombo p 0 b x^2)=fun x=>b^2*longRegular p x^2:=by
      funext x;unfold longCombo;ring
    rw [E]
    exact H.const_mul _

#print axioms inverse_pole_not_L2
#print axioms actual_local_normalizable_subspace
end AdS5CFT4.Perturbative.GKP.Lame
