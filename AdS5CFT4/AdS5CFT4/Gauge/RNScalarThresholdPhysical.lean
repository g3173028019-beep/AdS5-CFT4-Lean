import AdS5CFT4.Gauge.RNScalarThresholdInfimum
import AdS5CFT4.Gauge.RNScalarThresholdNegative
import AdS5CFT4.Gauge.RNScalarSTUInverse
/-! Actual global unique compact static-form threshold for the BF 20'
equal-STU charged scalar. It is a genuine strict positivity-to-negative
crossing for the entire stated trial class, at positive T and finite
chemical potential. The infimum at the crossing need not yet be
attained: a source-free normalizable static solution requires a
separate compactness/regularity proof, not only form sign. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar.Threshold
open Real Set AdS5CFT4.Gauge.RNScalar AdS5CFT4.Moduli.Charge

theorem actual_unique_threshold {L H a:ℝ}(lp:0<L)(hp:0<H)(ext:a^2*L^2=6*H^6):
    ∃! e:ℝ,e∈Ioo (1/8) 2 ∧ bottom e=0:=by
  obtain ⟨E,hE,t,T⟩:=actual_negative_endpoint lp hp ext
  obtain ⟨e,he,_⟩:=unique_threshold_of_actual_negative hE.1 hE.2 ⟨t,T⟩
  refine ⟨e,⟨⟨he.1.1,he.1.2.trans hE.2⟩,he.2⟩,?_⟩
  intro q hq
  rcases lt_trichotomy q e with h|rfl|h
  · have A:=bottom_mono (e1:=q) (e2:=e) (by linarith [hq.1.1]) h.le (he.1.2.trans hE.2)
    rw [hq.2,he.2] at A
    linarith
  · rfl
  · have A:=bottom_mono (e1:=e) (e2:=q) (by linarith [he.1.1]) h.le hq.1.2
    rw [hq.2,he.2] at A
    linarith

theorem all_below_threshold_positive {e ecrit:ℝ}(e0:0≤e)(le:e<ecrit)(ec2:ecrit<2)(zero:bottom ecrit=0)(t:Trial):
    (ecrit-e)/2*normMass t≤form e t ∧ 0<form e t:=by
  have M:=bottom_mono e0 le.le ec2
  rw [zero,zero_add] at M
  have D:=M.trans (bottom_le_trial e0 (le.trans ec2) t)
  unfold rayleigh at D
  have A:=(le_div_iff₀ (normMass_positive t)).mp D
  exact ⟨A,(mul_pos (by linarith) (normMass_positive t)).trans_le A⟩

theorem above_threshold_negative {e ecrit:ℝ}(ec0:0≤ecrit)(he:ecrit<e)(e2:e<2)(zero:bottom ecrit=0):
    ∃t:Trial,form e t<0:=by
  have M:=bottom_mono ec0 he.le e2
  rw [zero] at M
  have N:bottom e<0:=by linarith
  obtain ⟨R,⟨t,rfl⟩,h⟩:=exists_lt_of_csInf_lt (range_nonempty e) N
  unfold rayleigh at h
  have A:=mul_neg_of_neg_of_pos h (normMass_positive t)
  refine ⟨t,?_⟩
  simpa only [div_mul_cancel₀ _ (normMass_positive t).ne'] using A

theorem at_threshold_approximation {ec:ℝ}(ec0:0≤ec)(ec2:ec<2)(zero:bottom ec=0):
    (∀t:Trial,0≤form ec t) ∧ ∀ε>0,∃t:Trial,0≤rayleigh ec t ∧ rayleigh ec t<ε:=by
  have P(t:Trial):0≤rayleigh ec t:=by
    rw [←zero];exact bottom_le_trial ec0 ec2 t
  refine ⟨?_,?_⟩
  · intro t
    have R:=mul_nonneg (P t) (normMass_positive t).le
    unfold rayleigh at R
    simpa [div_mul_cancel₀ _ (normMass_positive t).ne'] using R
  · intro ε ep
    have D:bottom ec<ε:=zero.trans_lt ep
    obtain ⟨_,⟨t,rfl⟩,h⟩:=exists_lt_of_csInf_lt (range_nonempty ec) D
    exact ⟨t,P t,h⟩

def chargeAt (L H e:ℝ):ℝ:=sqrt (3*H^6*e/L^2)
theorem chargeAt_value {L H e:ℝ}(lp:0<L)(hp:0<H)(e0:0≤e):
    eCharge L H (chargeAt L H e)=e:=by
  unfold eCharge chargeAt
  rw [Real.sq_sqrt (by positivity)]
  field_simp [lp.ne',hp.ne']
theorem chargeAt_formula {L H e:ℝ}(lp:0<L)(hp:0<H)(e0:0≤e):
    chargeAt L H e=H^3/L*sqrt (3*e):=by
  unfold chargeAt
  rw [show 3*H^6*e/L^2=(H^3/L)^2*(3*e) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

theorem temperature_in_e {L H a:ℝ}(lp:0<L)(hp:0<H):
    Tcharged L H a=H/(π*L^2)*gap (eCharge L H a):=by
  unfold Tcharged gap eCharge
  field_simp [Real.pi_ne_zero,lp.ne',hp.ne'] <;>ring

theorem chemical_temperature_ratio {L H e:ℝ}(lp:0<L)(hp:0<H)(e0:0≤e)(e2:e<2):
    chemR L H (chargeAt L H e)/Tcharged L H (chargeAt L H e)=π*sqrt (3*e)/gap e:=by
  rw [temperature_in_e lp hp,chargeAt_value lp hp e0,chargeAt_formula lp hp e0]
  unfold chemR
  have G:gap e≠0:=(show 0<gap e by unfold gap;linarith).ne'
  field_simp [Real.pi_ne_zero,lp.ne',hp.ne',G] <;>ring

theorem actual_positiveT_threshold {L H a:ℝ}(lp:0<L)(hp:0<H)(ext:a^2*L^2=6*H^6):
    ∃ec:ℝ,ec∈Ioo (1/8) 2 ∧ bottom ec=0 ∧
      0<Tcharged L H (chargeAt L H ec) ∧
      eCharge L H (chargeAt L H ec)=ec ∧
      chemR L H (chargeAt L H ec)/Tcharged L H (chargeAt L H ec)=π*sqrt (3*ec)/gap ec ∧
      ∃M q h:ℝ,0<M ∧ 0≤q ∧ 0<h ∧ rnRadius q h=H ∧ rnA L M q=chargeAt L H ec ∧
        AdS5CFT4.Moduli.STU.D (equalQ q) M h=0:=by
  obtain ⟨ec,⟨ecR,Z⟩,_⟩:=actual_unique_threshold lp hp ext
  have E0:0≤ec:=by linarith [ecR.1]
  have E2:ec<2:=ecR.2
  have V:=chargeAt_value lp hp E0
  have G:0<gap ec:=by unfold gap;linarith
  have tp:0<Tcharged L H (chargeAt L H ec):=by
    rw [temperature_in_e lp hp,V];positivity
  refine ⟨ec,ecR,Z,tp,V,chemical_temperature_ratio lp hp E0 E2,
    inverseM L H (chargeAt L H ec),inverseQ L H (chargeAt L H ec),inverseH L H (chargeAt L H ec),?_⟩
  exact inverse_horizon lp hp (Real.sqrt_nonneg _)

#print axioms actual_unique_threshold
#print axioms all_below_threshold_positive
#print axioms above_threshold_negative
#print axioms at_threshold_approximation
#print axioms actual_positiveT_threshold
end AdS5CFT4.Gauge.RNScalar.Threshold
