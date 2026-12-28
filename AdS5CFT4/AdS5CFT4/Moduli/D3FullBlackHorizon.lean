import AdS5CFT4.Moduli.D3FullBlackDirectRicci
import AdS5CFT4.Moduli.D3BlackThermal
/-! Actual Euclidean tip cone of the asymptotically flat D3
rather than its decoupled near-horizon approximation. Its
time is the original asymptotically normalized Minkowski t.
The no-cone period follows from the integrated physical
proper radial distance and circumference. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real Filter Set MeasureTheory
open scoped Topology Interval
def tipR (h s:ℝ):ℝ:=h+s^2
def tipQ (h s:ℝ):ℝ:=(tipR h s+h)*((tipR h s)^2+h^2)/(tipR h s)^4
def tipW (C h s:ℝ):ℝ:=sqrt (H C (tipR h s))
theorem tipR_pos {h:ℝ}(hp:0<h)(s:ℝ):0<tipR h s:=by unfold tipR;positivity
theorem tipQ_pos {h:ℝ}(hp:0<h)(s:ℝ):0<tipQ h s:=by
  unfold tipQ;positivity [tipR_pos hp s]
theorem tipW_pos {C h:ℝ}(Cp:0<C)(hp:0<h)(s:ℝ):0<tipW C h s:=by
  unfold tipW H;positivity [tipR_pos hp s]
theorem tip_real_f {h:ℝ}(hp:0<h)(s:ℝ):
    blackf (h^4) (tipR h s)=s^2*tipQ h s:=by
  unfold blackf tipQ
  field_simp [(tipR_pos hp s).ne'];unfold tipR;ring
theorem Q_zero {h:ℝ}(hp:0<h):tipQ h 0=4/h:=by
  simp [tipQ,tipR]
  field_simp [hp.ne'] <;>ring
theorem tipR_jet (h s:ℝ):HasDerivAt (tipR h) (2*s) s:=by
  unfold tipR
  apply ((hasDerivAt_pow 2 s).const_add h).congr_deriv
  norm_num
def radialElement(C h s:ℝ):ℝ:=
  sqrt (tipW C h s*(deriv (tipR h) s)^2/blackf (h^4) (tipR h s))
def regularRadial(C h s:ℝ):ℝ:=sqrt (4*tipW C h s/tipQ h s)
theorem actual_radial_regular {C h s:ℝ}(hp:0<h)(hs:s≠0):
    radialElement C h s=regularRadial C h s:=by
  unfold radialElement regularRadial
  rw [(tipR_jet h s).deriv,tip_real_f hp]
  congr 1
  field_simp [hs,(tipQ_pos hp s).ne'] <;>ring
theorem tipR_cont(h:ℝ):Continuous (tipR h):=continuous_const.add (continuous_id.pow 2)
theorem tipQ_cont {h:ℝ}(hp:0<h):Continuous (tipQ h):=by
  unfold tipQ
  exact (((tipR_cont h).add continuous_const).mul (((tipR_cont h).pow 2).add continuous_const)).div
    ((tipR_cont h).pow 4) (fun s=>pow_ne_zero 4 (tipR_pos hp s).ne')
theorem tipW_cont {C h:ℝ}(hp:0<h):Continuous (tipW C h):=by
  unfold tipW H
  exact (continuous_const.add (continuous_const.div ((tipR_cont h).pow 4)
    (fun s=>pow_ne_zero 4 (tipR_pos hp s).ne'))).sqrt
theorem regularRadial_cont {C h:ℝ}(hp:0<h):Continuous (regularRadial C h):=by
  unfold regularRadial
  exact ((continuous_const.mul (tipW_cont hp)).div (tipQ_cont hp) (fun s=>(tipQ_pos hp s).ne')).sqrt
def properRadius(C h s:ℝ):ℝ:=∫ t in (0:ℝ)..s,radialElement C h t
def circumference(C h β s:ℝ):ℝ:=β*sqrt (blackf (h^4) (tipR h s)/tipW C h s)
theorem actual_radius_tangent {C h:ℝ}(hp:0<h):
    Tendsto (fun s=>properRadius C h s/s) (𝓝[>] 0) (𝓝 (regularRadial C h 0)):=by
  have hc:=regularRadial_cont (C:=C) hp
  have k:HasDerivAt (fun s=>∫t in (0:ℝ)..s,regularRadial C h t) (regularRadial C h 0) 0:=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have t:=k.tendsto_slope_zero_right
  simp only [zero_add,intervalIntegral.integral_same,sub_zero,smul_eq_mul] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have E:properRadius C h s=∫ t in (0:ℝ)..s,regularRadial C h t:=
    intervalIntegral.integral_congr_Ioo_of_le hs.le (fun t ht=>actual_radial_regular hp ht.1.ne')
  rw [E];ring
theorem actual_cone_raw {C h:ℝ}(Cp:0<C)(hp:0<h)(β:ℝ):
    Tendsto (fun s=>circumference C h β s/properRadius C h s) (𝓝[>] 0)
      (𝓝 (β*sqrt (tipQ h 0/tipW C h 0)/regularRadial C h 0)):=by
  have A:Continuous (fun s=>sqrt (tipQ h s/tipW C h s)):=
    ((tipQ_cont hp).div (tipW_cont hp) (fun s=>(tipW_pos Cp hp s).ne')).sqrt
  have rp:0<regularRadial C h 0:=by unfold regularRadial;positivity [tipW_pos Cp hp 0,tipQ_pos hp 0]
  have l: Tendsto (fun s=>β*sqrt (tipQ h s/tipW C h s)) (𝓝[>] 0)
      (𝓝 (β*sqrt (tipQ h 0/tipW C h 0))):=
    tendsto_const_nhds.mul A.continuousAt.continuousWithinAt
  apply (l.div (actual_radius_tangent hp) rp.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0<s at hs
  simp only [Pi.div_apply]
  unfold circumference
  rw [tip_real_f hp,show s^2*tipQ h s/tipW C h s=s^2*(tipQ h s/tipW C h s) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq hs.le]
  field_simp [hs.ne'] <;>ring
theorem cone_factor {C h:ℝ}(Cp:0<C)(hp:0<h):
    sqrt (tipQ h 0/tipW C h 0)/regularRadial C h 0=2/(h*sqrt (H C h)):=by
  have q:=tipQ_pos hp 0
  have w:=tipW_pos Cp hp 0
  unfold regularRadial
  have E:sqrt (4*tipW C h 0/tipQ h 0)=2*sqrt (tipW C h 0/tipQ h 0):=by
    rw [show 4*tipW C h 0/tipQ h 0=4*(tipW C h 0/tipQ h 0) by ring,
      sqrt_mul (by norm_num:0≤(4:ℝ)),show sqrt 4=2 by norm_num]
  rw [E,sqrt_div q.le,sqrt_div w.le]
  have e₁:0<sqrt (tipQ h 0):=sqrt_pos.mpr q
  have e₂:0<sqrt (tipW C h 0):=sqrt_pos.mpr w
  rw [show sqrt (tipQ h 0)/sqrt (tipW C h 0)/(2*(sqrt (tipW C h 0)/sqrt (tipQ h 0)))=
    (sqrt (tipQ h 0))^2/(2*(sqrt (tipW C h 0))^2) by field_simp [e₁.ne',e₂.ne'] <;>ring,
    sq_sqrt q.le,sq_sqrt w.le,Q_zero hp]
  have W0:tipW C h 0=sqrt (H C h):=by simp [tipW,tipR]
  rw [W0]
  have W:0<sqrt (H C h):=by unfold H;positivity
  field_simp [hp.ne',W.ne'] <;>ring
theorem actual_no_cone_period {C h:ℝ}(Cp:0<C)(hp:0<h)(β:ℝ):
    Tendsto (fun s=>circumference C h β s/properRadius C h s) (𝓝[>] 0) (𝓝 (2*π))↔
      β=π*h*sqrt (H C h):=by
  have l:=actual_cone_raw Cp hp β
  rw [show β*sqrt (tipQ h 0/tipW C h 0)/regularRadial C h 0=
    β*(sqrt (tipQ h 0/tipW C h 0)/regularRadial C h 0) by ring,cone_factor Cp hp] at l
  have w:0<sqrt (H C h):=by unfold H;positivity
  constructor
  · intro e
    have eq:=tendsto_nhds_unique l e
    field_simp [hp.ne',w.ne'] at eq
    linarith
  · intro e
    rw [show β*(2/(h*sqrt (H C h)))=2*π by rw [e];field_simp [hp.ne',w.ne'] <;>ring] at l
    exact l
#print axioms actual_radius_tangent
#print axioms actual_no_cone_period
end AdS5CFT4.Moduli.FullBlackD3
