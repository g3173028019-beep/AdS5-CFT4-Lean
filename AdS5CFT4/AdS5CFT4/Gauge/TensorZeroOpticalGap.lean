import AdS5CFT4.Gauge.TensorStaticUnique
/-! The optical separation diverges at the horizon only logarithmically
in the compactified band. Its true untruncated triangular gap is
dominated by an integrable log function uniformly in the lower tip.
This controls the zero-frequency Volterra kernel without dividing
by a vanishing frequency. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.ShearVolterra (clip)
open scoped Topology
def logGapBound (y:ℝ):ℝ:= -Real.log (1-y)
def opticalOffset (B:Band) (y:ℝ):ℝ:=T (rad B y)-logGapBound y
theorem rad_linear_band (B:Band) {y:ℝ} (h:y∈Icc (0:ℝ) 1):
    rad B y=B.a+width B*y:=by
  unfold rad
  rw [show (clip y:ℝ)=y from congrArg Subtype.val (projIcc_of_mem zero_le_one h)]
theorem band_speed_bound (B:Band) {y:ℝ} (h:y∈Ioo (0:ℝ) 1):
    speed B y≤1/(1-y):=by
  have r:=rad_interior B h.2
  have f:=bpos ⟨r.1.le,r.2⟩
  have A:rad B y^4≤rad B y:=by
    have D:(rad B y)^3≤1:=pow_le_one₀ r.1.le r.2.le
    calc _=rad B y^3*rad B y:=by ring
      _≤_:=mul_le_of_le_one_left r.1.le D
  have E:width B*(1-y)=1-rad B y:=by rw [rad_linear_band B (Ioo_subset_Icc_self h)];unfold width;ring
  unfold speed
  apply (div_le_div_iff₀ f (sub_pos.mpr h.2)).mpr
  rw [E,one_mul];unfold black;linarith
theorem opticalOffset_d (B:Band) {y:ℝ} (h:y∈Ioo (0:ℝ) 1):
    HasDerivAt (opticalOffset B) (speed B y-1/(1-y)) y:=by
  have r:=rad_interior B h.2
  have T0:HasDerivAt (fun t=>T (rad B t)) (speed B y) y:=by
    apply ((dT ⟨by linarith [r.1],r.2⟩).comp y (rad_deriv B h)).congr_deriv
    unfold speed;ring
  have L:=(((hasDerivAt_id' y).const_sub 1).log (sub_ne_zero.mpr h.2.ne')).neg
  have L0:HasDerivAt logGapBound (1/(1-y)) y:=by
    unfold logGapBound;apply L.congr_deriv;ring
  exact T0.sub L0
theorem opticalOffset_cont (B:Band) {y:ℝ} (h:y<1):ContinuousAt (opticalOffset B) y:=by
  have r:=rad_interior B h
  unfold opticalOffset logGapBound
  exact ((dT ⟨by linarith [r.1],r.2⟩).continuousAt.comp (rad_cont B).continuousAt).sub
    (((continuous_const.sub continuous_id).continuousAt.log (sub_ne_zero.mpr h.ne')).neg)
theorem logGap_nonneg {y:ℝ} (h:y∈Icc (0:ℝ) 1):0≤logGapBound y:=by
  unfold logGapBound
  by_cases e:y=1
  · simp [e]
  · exact neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr h.2) (by linarith [h.1]))
theorem optical_gap_log_bound (B:Band) {t y:ℝ} (ht:t∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) (p:t≤y) (e:y<1):
    0≤T (rad B y)-T (rad B t) ∧ T (rad B y)-T (rad B t)≤logGapBound y:=by
  have M:AntitoneOn (opticalOffset B) (Icc (0:ℝ) y):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro x hx;exact (opticalOffset_cont B (hx.2.trans_lt e)).continuousWithinAt
    · intro x hx;rw [interior_Icc] at hx;exact (opticalOffset_d B ⟨hx.1,hx.2.trans e⟩).differentiableAt.differentiableWithinAt
    · intro x hx;rw [interior_Icc] at hx
      have q:x∈Ioo (0:ℝ) 1:=⟨hx.1,hx.2.trans e⟩
      rw [(opticalOffset_d B q).deriv];exact sub_nonpos.mpr (band_speed_bound B q)
  have H:=M (show t∈Icc (0:ℝ) y from ⟨ht.1,p⟩) (show y∈Icc (0:ℝ) y from ⟨hy.1,le_rfl⟩) p
  have A:=gap_nonneg B ht hy p e
  unfold opticalGap at A
  unfold opticalOffset at H
  exact ⟨by linarith,by linarith [logGap_nonneg ht]⟩
theorem logGap_integrable : IntervalIntegrable logGapBound volume 0 1:=by
  have I:IntervalIntegrable Real.log volume (1-1) (1-0):=intervalIntegral.intervalIntegrable_log'
  unfold logGapBound
  have X:IntervalIntegrable (-(fun x:ℝ=>Real.log (1-x))) volume 0 1:=by
    simpa only [sub_self,sub_zero] using (I.comp_sub_left 1).neg.symm
  convert X using 1
theorem logGap_integral : (∫y in (0:ℝ)..1,logGapBound y)=1:=by
  unfold logGapBound
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,integral_log]
  norm_num
#print axioms optical_gap_log_bound
#print axioms logGap_integrable
end AdS5CFT4.Gauge.TensorMomentum.Static
