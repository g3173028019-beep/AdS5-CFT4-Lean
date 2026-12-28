import AdS5CFT4.Gauge.KerrKGBFLocal
/-! Genuine finite-cutoff radial integral of the canonical K energy,
with all other gradient components arbitrary. The real radial
boundary work is computed rather than assumed absent. Positivity
on the Dirichlet/compact slice class follows; other BF quantizations
or a nonzero UV term require separate renormalized boundary analysis.
This is not a proof of existence or dynamical stability of every
Kerr scalar mode. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrKGEnergy
open Real MeasureTheory Set
open AdS5CFT4.Moduli.EqualSpin
open scoped Interval

def charge(L u w m a b:ℝ)(φ:ℝ→ℝ)(p:ℝ→Covector):ℝ:=
    ∫x in a..b,Kenergy L u w x m (φ x) (p x)
def correctedCharge(L u w m a b:ℝ)(φ:ℝ→ℝ)(p:ℝ→Covector):ℝ:=
    charge L u w m a b φ p+L^2*(work u w φ b-work u w φ a)

theorem exact_radial_charge {L u w m a b:ℝ}(hl:0<L)(up:0<u)(d:0<nonext u w)
    (ha:u<a)(ab:a≤b)(φ:ℝ→ℝ)(p:ℝ→Covector)
    (diff:∀x∈Icc a b,DifferentiableAt ℝ φ x)
    (jet:∀x∈Icc a b,p x 1=deriv φ x)
    (ie:IntervalIntegrable (fun x=>Kenergy L u w x m (φ x) (p x)) volume a b)
    (iw:IntervalIntegrable (workD u w φ) volume a b):
    correctedCharge L u w m a b φ p=∫x in a..b,improved L u w x m (φ x) (p x):=by
  have H:∀x∈uIcc a b,HasDerivAt (work u w φ) (workD u w φ x) x:=by
    intro x hx
    rw [uIcc_of_le ab] at hx
    exact actual_work_jet u w (lt_of_lt_of_le (up.trans ha) hx.1) φ (diff x hx)
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt H iw
  unfold correctedCharge charge
  rw [←J,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add ie (iw.const_mul _)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ab] at hx
  exact true_BF_local hl up d (lt_of_lt_of_le ha hx.1) φ (p x) (jet x hx)

theorem actual_corrected_positive {L u w m a b:ℝ}(hl:0<L)(up:0<u)(d:0<nonext u w)
    (ha:u<a)(ab:a≤b)(hw:w^2≤1)(hm:0≤m+4/L^2)(φ:ℝ→ℝ)(p:ℝ→Covector)
    (diff:∀x∈Icc a b,DifferentiableAt ℝ φ x)
    (jet:∀x∈Icc a b,p x 1=deriv φ x)
    (ie:IntervalIntegrable (fun x=>Kenergy L u w x m (φ x) (p x)) volume a b)
    (iw:IntervalIntegrable (workD u w φ) volume a b):
    0 ≤ correctedCharge L u w m a b φ p:=by
  rw [exact_radial_charge hl up d ha ab φ p diff jet ie iw]
  exact intervalIntegral.integral_nonneg ab (fun x hx=>improved_nonnegative hl up d (lt_of_lt_of_le ha hx.1) hw hm _ _)

theorem actual_twentyprime_compact_positive {L u w a b:ℝ}(hl:0<L)(up:0<u)(d:0<nonext u w)
    (ha:u<a)(ab:a≤b)(hw:w^2≤1)(φ:ℝ→ℝ)(p:ℝ→Covector)
    (diff:∀x∈Icc a b,DifferentiableAt ℝ φ x)
    (jet:∀x∈Icc a b,p x 1=deriv φ x)
    (ie:IntervalIntegrable (fun x=>Kenergy L u w x (-4/L^2) (φ x) (p x)) volume a b)
    (iw:IntervalIntegrable (workD u w φ) volume a b)
    (left:φ a=0)(right:φ b=0):
    0 ≤ charge L u w (-4/L^2) a b φ p:=by
  have H:=actual_corrected_positive hl up d ha ab hw (m:= -4/L^2)
    (by ring_nf;exact le_rfl) φ p diff jet ie iw
  simpa [correctedCharge,work,left,right] using H

/-- Local negative K-energy jets occur when K is spacelike. This is
strict failure of pointwise positivity, not construction of any
superradiant mode nor a global instability. -/
def negativeJet(L w:ℝ):Covector:=![-w/L,0,1,0,0]
theorem actual_negative_jet {L u w x:ℝ}(hl:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)
    (hK:0<generatorNorm u w x)(m:ℝ):
    Kenergy L u w x m 0 (negativeJet L w)<0:=by
  rw [true_energy hl up d hx]
  have hp:=squashing_positive up d (x:=x)
  have hN:0<N2 u w x:=div_pos (exterior_positive up d hx) hp
  have xx:=lt_trans up hx
  have H:0>fiber L u w x-(delta L u w x)^2/N2 u w x:=by
    rw [actual_fiber_coefficient hl up d hx]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hK) (by positivity)
  have V:0<volumeDensity L x/2:=by unfold volumeDensity;positivity
  simpa [negativeJet,corot,radial,horiz,neg_div] using mul_neg_of_pos_of_neg V H
#print axioms exact_radial_charge
#print axioms actual_corrected_positive
#print axioms actual_twentyprime_compact_positive
#print axioms actual_negative_jet
end AdS5CFT4.Gauge.KerrKGEnergy
