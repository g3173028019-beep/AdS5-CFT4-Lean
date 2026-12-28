import AdS5CFT4.Gauge.StripTomographyAbelMeasure
import AdS5CFT4.Gauge.StripTomographyWidth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Recover the spatial radial metric coefficient from measured
connected-strip widths. The double Abel primitive is finite
and has a genuine derivative. Equal width data on all turning
depths determine H uniquely wherever the smooth positive
connected branch is available. Physical turning radii are
independently calibrated by the entropy slope. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripTomography
open Real Set Filter MeasureTheory
open scoped ENNReal Topology

theorem g_nonnegative(H:ℝ→ℝ)(Hpos:∀z,0≤H z)(t:ℝ)(tp:0<t):0≤g H t:=by
  unfold g
  exact mul_nonneg (rpow_nonneg tp.le _) (Hpos _)
theorem g_measurable(H:ℝ→ℝ)(M:Measurable H):Measurable (g H):=by unfold g;fun_prop
theorem g_continuousAt(H:ℝ→ℝ)(C:Continuous H){t:ℝ}(tp:0<t):ContinuousAt (g H) t:=by
  unfold g
  have A:ContinuousAt (fun x:ℝ=>x^(-(1/3:ℝ))) t:=by fun_prop (disch:=exact Or.inl tp.ne')
  have B:ContinuousAt (fun x:ℝ=>x^(1/6:ℝ)) t:=by fun_prop (disch:=exact Or.inl tp.ne')
  exact A.mul (C.continuousAt.comp B)

def data(H:ℝ→ℝ)(s:ℝ):ℝ≥0∞:=if 0<s then ENNReal.ofReal (3*length H (s^(1/6:ℝ))) else 0
def readback(H:ℝ→ℝ)(s:ℝ):ℝ:=(transform (data H) s).toReal

theorem abel_cast {G:ℝ→ℝ}(P:∀t>0,0≤G t){s:ℝ}
    (I:IntegrableOn (fun t=>G t/sqrt (s-t)) (Ioo 0 s)):
    transform (fun t=>ENNReal.ofReal (G t)) s=ENNReal.ofReal (abel G s):=by
  unfold transform abel
  have N:0≤ᵐ[volume.restrict (Ioo 0 s)] (fun t=>G t/sqrt (s-t)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact div_nonneg (P t ht.1) (sqrt_nonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal I N,←lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro t
  by_cases H:t∈Ioo (0:ℝ) s
  · rw [kernel,if_pos H,indicator_of_mem H,←ENNReal.ofReal_mul (by positivity)]
    congr 1;ring
  · rw [kernel,if_neg H,indicator_of_notMem H,zero_mul]

theorem actual_width_data(H:ℝ→ℝ)(P:∀z,0≤H z)
    (I:∀s>0,IntegrableOn (fun t=>g H t/sqrt (s-t)) (Ioo 0 s)):
    transform (fun t=>ENNReal.ofReal (g H t))=data H:=by
  funext s
  unfold data
  split_ifs with hs
  · rw [abel_cast (g_nonnegative H P) (I s hs)]
    have Z:0<s^(1/6:ℝ):=rpow_pos_of_pos hs _
    have S:(s^(1/6:ℝ))^6=s:=by rw [←rpow_natCast,←rpow_mul hs.le];norm_num
    have A:=actual_abel_width H Z
    rw [S] at A
    rw [A]
  · unfold transform
    have K:∀t:ℝ,kernel s t=0:=by
      intro t
      unfold kernel
      split_ifs with H
      · exact (hs (H.1.trans H.2)).elim
      · rfl
    simp [K]

theorem actual_readback_primitive(H:ℝ→ℝ)(M:Measurable H)(P:∀z,0≤H z)
    (I:∀s>0,IntegrableOn (fun t=>g H t/sqrt (s-t)) (Ioo 0 s))
    {s:ℝ}(sp:0<s)(J:IntegrableOn (g H) (Ioo 0 s)):
    readback H s=π*(∫t in (0:ℝ)..s,g H t):=by
  have Gmeas:Measurable (fun t=>ENNReal.ofReal (g H t)):=ENNReal.measurable_ofReal.comp (g_measurable H M)
  have N:0≤ᵐ[volume.restrict (Ioo 0 s)] (g H):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact g_nonnegative H P t ht.1
  have Q:0≤∫t in Ioo (0:ℝ) s,g H t:=integral_nonneg_of_ae N
  unfold readback
  rw [←actual_width_data H P I,genuine_double_abel _ Gmeas,
    ←ofReal_integral_eq_lintegral_ofReal J N,←ENNReal.ofReal_mul pi_pos.le,ENNReal.toReal_ofReal (mul_nonneg pi_pos.le Q)]
  rw [intervalIntegral.integral_of_le sp.le,integral_Ioc_eq_integral_Ioo]

theorem genuine_inverse_derivative(H:ℝ→ℝ)(C:Continuous H)(P:∀z,0≤H z)
    (I:∀s>0,IntegrableOn (fun t=>g H t/sqrt (s-t)) (Ioo 0 s))
    (J:∀s>0,IntegrableOn (g H) (Ioo 0 s)){s:ℝ}(sp:0<s):
    HasDerivAt (readback H) (π*g H s) s:=by
  have I0:IntervalIntegrable (g H) volume 0 s:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le sp.le,integrableOn_Ioc_iff_integrableOn_Ioo]
    exact J s sp
  have E:=intervalIntegral.integral_hasDerivAt_right I0
    (g_measurable H C.measurable).aestronglyMeasurable.stronglyMeasurableAtFilter (g_continuousAt H C sp)
  apply (E.const_mul π).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds sp] with u up
  exact actual_readback_primitive H C.measurable P I up (J u up)

theorem actual_reconstructed_H(H:ℝ→ℝ)(C:Continuous H)(P:∀z,0≤H z)
    (I:∀s>0,IntegrableOn (fun t=>g H t/sqrt (s-t)) (Ioo 0 s))
    (J:∀s>0,IntegrableOn (g H) (Ioo 0 s)){z:ℝ}(zp:0<z):
    H z=z^2/π*deriv (readback H) (z^6):=by
  rw [(genuine_inverse_derivative H C P I J (pow_pos zp _)).deriv]
  unfold g
  rw [←Real.rpow_natCast_mul zp.le,←Real.rpow_natCast_mul zp.le]
  norm_num [Real.rpow_neg zp.le,Real.rpow_ofNat]
  field_simp [zp.ne',pi_ne_zero]

theorem unique_from_widths {H K:ℝ→ℝ}(HC:Continuous H)(HP:∀z,0≤H z)
    (HI:∀s>0,IntegrableOn (fun t=>g H t/sqrt (s-t)) (Ioo 0 s))(HJ:∀s>0,IntegrableOn (g H) (Ioo 0 s))
    (KC:Continuous K)(KP:∀z,0≤K z)
    (KI:∀s>0,IntegrableOn (fun t=>g K t/sqrt (s-t)) (Ioo 0 s))(KJ:∀s>0,IntegrableOn (g K) (Ioo 0 s))
    (same:∀z>0,length H z=length K z):
    ∀z>0,H z=K z:=by
  have D:data H=data K:=by
    funext s;unfold data
    split_ifs with hs
    · rw [same _ (rpow_pos_of_pos hs _)]
    · rfl
  have E:readback H=readback K:=by funext s;unfold readback;rw [D]
  intro z zp
  rw [actual_reconstructed_H H HC HP HI HJ zp,actual_reconstructed_H K KC KP KI KJ zp,E]

/-- The absolute entropy-slope calibration of the turning
area radius: for unit transverse area p/(4G5)=L³/(4G5 Z³).
This fixes Z directly in the measured boundary dictionary. -/
theorem slope_identifies_radius {L G Z K:ℝ}(lp:0<L)(gp:0<G)(Zp:0<Z)(Kp:0<K)
    (E:L^3/(4*G*Z^3)=L^3/(4*G*K^3)):Z=K:=by
  field_simp [lp.ne',gp.ne',Zp.ne',Kp.ne'] at E
  by_contra! H
  rcases lt_or_gt_of_ne H with H|H
  · have M:=pow_lt_pow_left₀ H Zp.le (by norm_num:3≠0)
    nlinarith [sq_pos_of_pos lp,mul_pos (pow_pos lp 3) gp]
  · have M:=pow_lt_pow_left₀ H Kp.le (by norm_num:3≠0)
    nlinarith [sq_pos_of_pos lp,mul_pos (pow_pos lp 3) gp]

#print axioms actual_reconstructed_H
#print axioms unique_from_widths
#print axioms slope_identifies_radius
end AdS5CFT4.Gauge.StripTomography
