import AdS5CFT4.Gauge.RNOffCartanRadial
import AdS5CFT4.Gauge.RNOffCartanHardy
import AdS5CFT4.Gauge.RNScalarLogTrial
/-! Upgrade the exact frozen-throat Hardy bound to the actual physical
extremal RN coefficients in a sufficiently small but nonzero exterior
band. No global exterior stability or QNM claim. The selected mode has
a positive Hardy margin unlike the charge-two BF-violating scalar. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffCartan
open Real Set MeasureTheory intervalIntegral
open scoped Interval Topology
open AdS5CFT4.Gauge.RNScalar

def weightedB(L H u:ℝ):ℝ:=u/L*throatB L H u
def weightedWell(L H a u:ℝ):ℝ:=u/L*diagonalCharge^2*(throatC L H a u)^2/throatB L H u
theorem weighted_continuous {L H a:ℝ}(lp:0<L)(hp:0<H):
    ContinuousOn (weightedB L H) (Ioi (0:ℝ))∧
      ContinuousOn (weightedWell L H a) (Ioi (0:ℝ)):=by
  have U:ContinuousOn (fun u:ℝ=>u/L) (Ioi (0:ℝ)):=(continuous_id.div_const L).continuousOn
  have B:ContinuousOn (throatB L H) (Ioi (0:ℝ)):=throatB_continuous lp
  have C:ContinuousOn (throatC L H a) (Ioi (0:ℝ)):=throatC_continuous lp hp
  refine ⟨U.mul B,?_⟩
  unfold weightedWell
  exact (((U.const_mul diagonalCharge^2).mul (C.pow 2))).div B
    (fun u hu=>(B_positive lp hp hu).ne')
theorem horizon_weight_ratio {L H a:ℝ}(lp:0<L)(hp:0<H)(ext:a^2*L^2=6*H^6):
    weightedWell L H a H=(2/9)*weightedB L H H:=by
  have A:=actual_vector_BF lp hp ext
  unfold vectorBeta at A
  have B:(throatB L H H)≠0:=(B_positive lp hp hp).ne'
  have E:diagonalCharge^2*(throatC L H a H)^2/throatB L H H=(2/9)*throatB L H H:=by
    field_simp [B] at A ⊢
    linarith
  unfold weightedWell weightedB
  calc
    _=H/L*(diagonalCharge^2*(throatC L H a H)^2/throatB L H H):=by ring
    _=_:=by rw [E];ring

theorem actual_small_band_bounds {L H a:ℝ}(lp:0<L)(hp:0<H)(ext:a^2*L^2=6*H^6):
    ∃δ:ℝ,0<δ∧∀u:ℝ,H<u→u-H<δ→
      (99/100)*weightedB L H H≤weightedB L H u∧
      weightedWell L H a u≤(2/9+1/100)*weightedB L H H:=by
  let K:=weightedB L H H
  have kp:0<K:=mul_pos (div_pos hp lp) (B_positive lp hp hp)
  obtain ⟨CB,CW⟩:=weighted_continuous (a:=a) lp hp
  have h1:ContinuousAt (weightedB L H) H:=CB.continuousAt (Ioi_mem_nhds hp)
  have h2:ContinuousAt (weightedWell L H a) H:=CW.continuousAt (Ioi_mem_nhds hp)
  obtain ⟨δ1,d1,P⟩:=Metric.continuousAt_iff.mp h1 (K/100) (by positivity)
  obtain ⟨δ2,d2,Q⟩:=Metric.continuousAt_iff.mp h2 (K/100) (by positivity)
  refine ⟨min δ1 δ2,lt_min d1 d2,?_⟩
  intro u hu hδ
  have d:dist u H=u-H:=by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hu)]
  have p:=P (show dist u H<δ1 by rw [d];exact hδ.trans_le (min_le_left _ _))
  have q:=Q (show dist u H<δ2 by rw [d];exact hδ.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at p q
  have pl:-(K/100)<weightedB L H u-K:=(abs_lt.mp p).1
  have qu:weightedWell L H a u-weightedWell L H a H<K/100:=(abs_lt.mp q).2
  rw [horizon_weight_ratio lp hp ext] at qu
  dsimp [K] at pl qu
  constructor <;>linarith

theorem actual_near_horizon_no_negative_trial {L H a:ℝ}(lp:0<L)(hp:0<H)
    (ext:a^2*L^2=6*H^6):
    ∃δ:ℝ,0<δ∧∀lo hi:ℝ,0<lo→lo≤hi→hi<δ→∀f:ℝ→ℝ,
      ContDiff ℝ 1 f→f lo=0→f hi=0→
      0≤∫r in lo..hi,radialVector L H a (H+r) (f r) 0 (deriv f r) 0:=by
  obtain ⟨δ,dp,bounds⟩:=actual_small_band_bounds lp hp ext
  refine ⟨δ,dp,?_⟩
  intro lo hi lop leq hid f hf flo fhi
  let K:=weightedB L H H
  have kp:0<K:=mul_pos (div_pos hp lp) (B_positive lp hp hp)
  let c:ℝ:=(2/9+1/100)/(99/100)
  have cle:c≤1/4:=by norm_num [c]
  have non:0≤∫r in lo..hi,(r^2*(deriv f r)^2-c*f r^2):=by
    rw [actual_hardy_exact hf lo hi c flo fhi]
    apply intervalIntegral.integral_nonneg leq
    intro r _
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr cle) (sq_nonneg _))
  let Lw:ℝ→ℝ:=fun r=>(99/100)*K*(r^2*(deriv f r)^2-c*f r^2)
  let Rw:ℝ→ℝ:=fun r=>weightedB L H (H+r)*(r^2*(deriv f r)^2)-
    weightedWell L H a (H+r)*f r^2
  have intL:IntervalIntegrable Lw volume lo hi:=by
    have d:Continuous (deriv f):=(contDiff_one_iff_deriv.mp hf).2
    have v:Continuous f:=hf.continuous
    apply Continuous.intervalIntegrable
    unfold Lw
    fun_prop
  have U:ContinuousOn (fun r:ℝ=>H+r) (Icc lo hi):=(continuous_const.add continuous_id).continuousOn
  have maps:MapsTo (fun r:ℝ=>H+r) (Icc lo hi) (Ioi (0:ℝ)):=by
    intro r hr
    change 0<H+r
    exact add_pos hp (lop.trans_le hr.1)
  obtain ⟨CB,CW⟩:=weighted_continuous (a:=a) lp hp
  have BC:ContinuousOn (fun r:ℝ=>weightedB L H (H+r)) (Icc lo hi):=CB.comp U maps
  have WC:ContinuousOn (fun r:ℝ=>weightedWell L H a (H+r)) (Icc lo hi):=CW.comp U maps
  have intR:IntervalIntegrable Rw volume lo hi:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le leq]
    unfold Rw
    have d:ContinuousOn (deriv f) (Icc lo hi):=(contDiff_one_iff_deriv.mp hf).2.continuousOn
    have v:ContinuousOn f (Icc lo hi):=hf.continuous.continuousOn
    fun_prop
  have LL:0≤∫r in lo..hi,Lw r:=by
    unfold Lw
    rw [intervalIntegral.integral_const_mul]
    exact mul_nonneg (by positivity) non
  have I: (∫r in lo..hi,Lw r) ≤ ∫r in lo..hi,Rw r:=by
    apply intervalIntegral.integral_mono_on leq intL intR
    intro r hr
    have ru:0<r:=lop.trans_le hr.1
    have Hup:H<H+r:=by linarith
    have Hbound:H+r-H<δ:=by linarith [hr.2]
    obtain ⟨B,W⟩:=bounds (H+r) Hup Hbound
    have E:=mul_le_mul_of_nonneg_right B (mul_nonneg (sq_nonneg r) (sq_nonneg (deriv f r)))
    have J:=mul_le_mul_of_nonneg_right W (sq_nonneg (f r))
    unfold Lw Rw c K
    convert sub_le_sub E J using 1 <;> ring
  have original:(∫r in lo..hi,radialVector L H a (H+r) (f r) 0 (deriv f r) 0)=
      ∫r in lo..hi,Rw r:=by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le leq] at hr
    have ru:0<r:=lop.trans_le hr.1
    rw [actual_vector_throat lp hp (by linarith : H<H+r) ext]
    unfold radialThroat Rw weightedB weightedWell
    ring
  rw [original]
  exact LL.trans I
#print axioms actual_small_band_bounds
#print axioms actual_near_horizon_no_negative_trial
end AdS5CFT4.Gauge.RNOffCartan
