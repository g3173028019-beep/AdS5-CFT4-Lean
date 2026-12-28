import AdS5CFT4.Moduli.D3EllipsoidBallUVKernel
import Mathlib.Topology.Order.LeftRight
/-! Finite vacuum-subtracted trial area: the UV cutoff is removed
first at fixed ball radius, then the small-radius limit is taken
through an actual integrable normalized unit-interval kernel. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Set MeasureTheory
open scoped Topology Interval

theorem read_limit {L:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0):
    Tendsto (varianceRead L a) (𝓝[>]0) (𝓝 (-axisVariance a/L^8)):=
  physical_B_var_limit Lp an az

theorem areaBz_limit {L:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0):
    Tendsto (areaBz L a) (𝓝[>]0) (𝓝 1):=by
  have I:Tendsto (fun z:ℝ=>z) (𝓝[>]0) (𝓝 0):=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have T:=((read_limit Lp an az).mul (I.pow 4)).add_const 1
  simp at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z zp
  simp only [varianceRead]
  field_simp [(show (0:ℝ)<z from zp).ne']
  ring

theorem posScaleLimit {c:ℝ}(cp:0<c):
    Tendsto (fun t:ℝ=>c*t) (𝓝[>]0) (𝓝[>]0):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have I:Tendsto (fun z:ℝ=>z) (𝓝[>]0) (𝓝 0):=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    simpa using I.const_mul c
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t tp
    exact mul_pos cp tp

theorem kernel_t_cont {L R:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)(Rp:0<R):
    ContinuousOn (UVKernel L a R) (Icc 0 1):=by
  intro t ht
  by_cases h:t=0
  · subst t
    have A:ContinuousWithinAt (UVKernel L a R) (Ioi 0) 0:=by
      unfold ContinuousWithinAt
      have B: Tendsto (fun t=>areaBz L a (R*t)) (𝓝[>]0) (𝓝 1):=
        (areaBz_limit Lp an az).comp (posScaleLimit Rp)
      have H: Tendsto (fun t=>varianceRead L a (R*t)) (𝓝[>]0) (𝓝 (-axisVariance a/L^8)):=
        (read_limit Lp an az).comp (posScaleLimit Rp)
      have U:Continuous unitWeight:=by unfold unitWeight;fun_prop
      have T: Tendsto (fun t:ℝ=>t) (𝓝[>]0) (𝓝 0):=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      have N:=((B.mul ((T.pow 2).const_sub 1)).add (T.pow 2)).sqrt.add_const 1
      have E: Tendsto (fun t=>sqrt (areaBz L a (R*t)*(1-t^2)+t^2)+1) (𝓝[>]0) (𝓝 2):=by
        norm_num at N ⊢
        exact N
      have V:=((U.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul H).div E (by norm_num: (2:ℝ)≠0)
      rw [show UVKernel L a R 0=0 by simp [UVKernel,unitWeight] ]
      change Tendsto (fun t:ℝ=>t*(sqrt (1-t^2))^3*varianceRead L a (R*t)/
        (sqrt (areaBz L a (R*t)*(1-t^2)+t^2)+1)) (𝓝[>]0) (𝓝 0)
      simpa [unitWeight,Pi.div_def] using V
    exact (continuousWithinAt_Ioi_iff_Ici.mp A).mono Icc_subset_Ici_self
  · have tp:0<t:=lt_of_le_of_ne ht.1 (Ne.symm h)
    have z:0<R*t:=by positivity
    have B:=areaBz_cont Lp an az z
    have H:ContinuousAt (varianceRead L a) (R*t):=by unfold varianceRead;fun_prop (disch := first | assumption | positivity)
    have K:ContinuousAt (fun x=>UVKernel L a R x) t:=by
      unfold UVKernel unitWeight
      fun_prop (disch := positivity)
    exact K.continuousWithinAt

theorem kernel_measurable {L R:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)(Rp:0<R):
    AEStronglyMeasurable (UVKernel L a R) (volume.restrict (Icc 0 1)) :=
  (kernel_t_cont Lp an az Rp).aestronglyMeasurable measurableSet_Icc

theorem kernel_R_limit {L t:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)(tp:0<t):
    Tendsto (fun R=>UVKernel L a R t) (𝓝[>]0)
      (𝓝 (unitWeight t*(-axisVariance a/L^8)/2)):=by
  have C: Tendsto (fun R:ℝ=>R*t) (𝓝[>]0) (𝓝[>]0):=by
    simpa only [mul_comm] using posScaleLimit tp
  have B: Tendsto (fun R=>areaBz L a (R*t)) (𝓝[>]0) (𝓝 1):=(areaBz_limit Lp an az).comp C
  have H: Tendsto (fun R=>varianceRead L a (R*t)) (𝓝[>]0) (𝓝 (-axisVariance a/L^8)):=(read_limit Lp an az).comp C
  have N:=((B.mul_const (1-t^2)).add_const (t^2)).sqrt.add_const 1
  have E:Tendsto (fun R=>sqrt (areaBz L a (R*t)*(1-t^2)+t^2)+1) (𝓝[>]0) (𝓝 2):=by
    norm_num at N ⊢
    exact N
  exact (H.const_mul (unitWeight t)).div E (by norm_num)

theorem kernel_uniform_bound {L:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0):
    ∀ᶠ R in 𝓝[>]0,∀ t∈Ioc (0:ℝ) 1,‖UVKernel L a R t‖≤ |axisVariance a/L^8|+1:=by
  let c:ℝ:= -axisVariance a/L^8
  have E:∀ᶠ z in 𝓝[>]0,dist (varianceRead L a z) c<1:=
    (read_limit Lp an az).eventually (Metric.ball_mem_nhds c zero_lt_one)
  obtain ⟨δ,dp,hd⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp E
  filter_upwards [Ioo_mem_nhdsGT dp] with R hr
  intro t ht
  have z:R*t∈Ioo 0 δ:=⟨mul_pos hr.1 ht.1,lt_of_le_of_lt (by nlinarith [hr.1,ht.2]) hr.2⟩
  have C:=hd z
  change dist (varianceRead L a (R*t)) c<1 at C
  rw [Real.dist_eq] at C
  have V:|varianceRead L a (R*t)|≤|c|+1:=by
    have T:=abs_add_le (varianceRead L a (R*t)-c) c
    rw [sub_add_cancel] at T
    linarith
  have A:0≤unitWeight t:=by unfold unitWeight;positivity [ht.1]
  have B:unitWeight t≤1:=by
    have E:sqrt (1-t^2)≤1:=by rw [sqrt_le_one];nlinarith
    have P:sqrt (1-t^2)^3≤1:=by
      have F:=pow_le_pow_left₀ (sqrt_nonneg _) E 3
      simpa using F
    unfold unitWeight
    nlinarith [mul_le_mul_of_nonneg_left P ht.1.le,ht.2]
  have D:0<sqrt (areaBz L a (R*t)*(1-t^2)+t^2)+1:=by positivity
  rw [Real.norm_eq_abs,UVKernel,abs_div,abs_mul,abs_of_nonneg A,abs_of_pos D]
  apply (div_le_iff₀ D).mpr
  have K:=mul_le_mul_of_nonneg_right B (abs_nonneg (varianceRead L a (R*t)))
  have q:|c|=|axisVariance a/L^8|:=by unfold c;rw [neg_div,abs_neg]
  rw [q] at V
  have M:0≤|axisVariance a/L^8|+1:=by positivity
  nlinarith [mul_nonneg M (sqrt_nonneg (areaBz L a (R*t)*(1-t^2)+t^2))]

#print axioms kernel_t_cont
#print axioms kernel_R_limit
#print axioms kernel_uniform_bound
end AdS5CFT4.Moduli.Ellipsoid
