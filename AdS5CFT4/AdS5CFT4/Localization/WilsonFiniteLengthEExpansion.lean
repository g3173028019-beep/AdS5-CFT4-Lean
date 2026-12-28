import AdS5CFT4.Localization.WilsonFiniteLengthELimit
/-! Actual logarithmic asymptotic of E, using its independently
measured derivative and the true K asymptotic, then the mean value
theorem on each finite positive interval. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength
local notation "posZero" => 𝓝[>] (0:ℝ)

def subE(d:ℝ):ℝ:=E d-1+d*Real.log d/4
def subJet(d:ℝ):ℝ:=(K d-E d)/(2*(1-d))+(Real.log d+1)/4

lemma mul_log_limit:Tendsto (fun d:ℝ=>d*Real.log d) posZero (𝓝 0):=by
  have H:=tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one
  simpa only [Real.rpow_one,mul_comm] using H

lemma subE_zero:subE 0=0:=by simp [subE,E_zero]

lemma subE_right:Tendsto subE posZero (𝓝 0):=by
  unfold subE
  have H:=(E_limit.sub_const 1).add (mul_log_limit.div_const 4)
  simpa using H

lemma subE_deriv{d:ℝ}(D:0<d)(D1:d<1):HasDerivAt subE (subJet d) d:=by
  have H:HasDerivAt (fun v:ℝ=>v*Real.log v) (Real.log d+1) d:=by
    have J:HasDerivAt (fun v:ℝ=>v*Real.log v) (1*Real.log d+d*d⁻¹) d:=
      (hasDerivAt_id' d).mul (Real.hasDerivAt_log D.ne')
    rw [one_mul,mul_inv_cancel₀ D.ne'] at J
    exact J
  unfold subE subJet
  exact ((E_deriv D D1).sub_const 1).add (H.div_const 4)

lemma subJet_limit:Tendsto subJet posZero (𝓝 (Real.log 4/2-1/4)):=by
  have D:Tendsto (fun d:ℝ=>d) posZero (𝓝 0):=nhdsWithin_le_nhds
  have H:=((K_log_limit.sub E_limit).sub (mul_log_limit.div_const 2)).div
    (show Tendsto (fun d:ℝ=>2*(1-d)) posZero (𝓝 (2*(1-0):ℝ)) from (tendsto_const_nhds.sub D).const_mul 2) (by norm_num)
  have T:=H.add_const (1/4:ℝ)
  have J:((Real.log 4-1-0/2)/(2*(1-0))+(1/4:ℝ))=Real.log 4/2-1/4:=by ring
  rw [J] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with d D D1
  unfold subJet
  change (K d+Real.log d/2-E d-d*Real.log d/2)/(2*(1-d))+1/4=_
  have U:d<1:=D1
  field_simp [show 1-d≠0 by linarith]
  ring

lemma subE_cont_interval{d:ℝ}(D:0<d)(D1:d<1):ContinuousOn subE (Icc 0 d):=by
  intro t T
  by_cases H:t=0
  · subst t
    have J:ContinuousWithinAt subE (Ioi 0) 0:=by
      rw [ContinuousWithinAt,subE_zero]
      exact subE_right
    exact (continuousWithinAt_Ioi_iff_Ici.mp J).mono Icc_subset_Ici_self
  · exact (subE_deriv (lt_of_le_of_ne T.1 (Ne.symm H)) (T.2.trans_lt D1)).continuousAt.continuousWithinAt

lemma subE_slope:Tendsto (fun d:ℝ=>subE d/d) posZero (𝓝 (Real.log 4/2-1/4)):=by
  rw [Metric.tendsto_nhds]
  intro e he
  have H:=Metric.tendsto_nhds.mp subJet_limit e he
  rw [eventually_nhdsWithin_iff] at H
  obtain ⟨R,RP,HR⟩:=Metric.eventually_nhds_iff.mp H
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min RP (by norm_num : (0:ℝ)<1)))] with d D U
  have D':0<d:=D
  have U':d<(min R 1):=U
  obtain ⟨c,C,HC⟩:=exists_hasDerivAt_eq_slope subE subJet D' (subE_cont_interval D' (U'.trans_le (min_le_right _ _)))
    (fun t T=>subE_deriv T.1 (T.2.trans (U'.trans_le (min_le_right _ _))))
  rw [subE_zero,sub_zero,sub_zero] at HC
  have L:dist c (0:ℝ)<R:=by
    rw [Real.dist_eq,sub_zero,abs_of_pos C.1]
    exact C.2.trans (U'.trans_le (min_le_left _ _))
  rw [←HC]
  exact HR L C.1

theorem E_log_cancel:
    Tendsto (fun d:ℝ=>(E d-1)/d-K d/2) posZero (𝓝 (-1/4)):=by
  have H:=subE_slope.sub (K_log_limit.div_const 2)
  rw [show (Real.log 4/2-1/4)-(Real.log 4/2)= -(1/4:ℝ) by ring] at H
  rw [show (-1/4:ℝ)= -(1/4:ℝ) by ring]
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with d D
  show subE d/d-(K d+Real.log d/2)/2=_
  unfold subE
  have D':0<d:=D
  field_simp [D'.ne']
  ring

#print axioms E_log_cancel
end AdS5CFT4.Localization.WilsonFiniteLength
