import AdS5CFT4.Gauge.HoleographicEntropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Actual adjacent boundary strip overlaps: ordered left/right
endpoints and overlap, with widths w_b and previous right
shift δ=R_b−R_a, give intersection width w_b−δ. The selected
entropy difference is not merely replaced by a differential.
A real MVT/FTC bound controls the per-cell error and is
sufficient for a uniform partition continuum limit. The
smooth Lipschitz and ordered-overlap inputs are explicit. -/
noncomputable section
namespace AdS5CFT4.Gauge.Holeography
open Real Set MeasureTheory
open scoped BigOperators

def overlapWidth(L R a b:ℝ):ℝ:=min R b-max L a
theorem actual_overlap_ordered {La Lb Ra Rb:ℝ}(l:La≤Lb)(r:Ra≤Rb)(overlap:Lb≤Ra):
    overlapWidth Lb Ra La Rb=(Rb-Lb)-(Rb-Ra)∧0≤overlapWidth Lb Ra La Rb:=by
  unfold overlapWidth
  rw [min_eq_left r,max_eq_left l]
  exact ⟨by ring,sub_nonneg.mpr overlap⟩

theorem real_entropy_difference {S P:ℝ→ℝ}{K w δ:ℝ}
    (hk:0≤K)(dp:∀u,HasDerivAt S (P u) u)(Lip:∀x y,|P x-P y|≤K* |x-y|)
    (d0:0≤δ):
    |S w-S (w-δ)-P w*δ|≤K*δ^2:=by
  by_cases dz:δ=0
  · simp [dz,hk]
  have dpos:0<δ:=lt_of_le_of_ne d0 (Ne.symm dz)
  have C:Continuous S:=continuous_iff_continuousAt.mpr (fun u=>(dp u).continuousAt)
  obtain ⟨c,hc,H⟩:=exists_hasDerivAt_eq_slope S P (show w-δ<w by linarith)
    C.continuousOn (fun x _=>dp x)
  have M:S w-S (w-δ)=P c*δ:=by
    rw [show w-(w-δ)=δ by ring] at H
    linear_combination -((eq_div_iff dz).mp H)
  rw [M,←sub_mul,abs_mul,abs_of_nonneg d0]
  have F:|c-w|≤δ:=by rw [abs_of_nonpos (by linarith [hc.2]:c-w≤0)];linarith [hc.1]
  calc
    |P c-P w| * δ≤(K* |c-w|)*δ:=mul_le_mul_of_nonneg_right (Lip c w) d0
    _≤(K*δ)*δ:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left F hk) d0
    _=K*δ^2:=by ring

theorem actual_right_step {R J:ℝ→ℝ}{M a b:ℝ}(order:a≤b)
    (Dr:∀t,HasDerivAt R (J t) t)(C:Continuous J)
    (B:∀t∈Icc a b,0≤J t∧J t≤M):
    R b-R a=(∫t in a..b,J t)∧0≤R b-R a∧R b-R a≤M*(b-a):=by
  have E:∫t in a..b,J t=R b-R a:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=R) (fun t _=>Dr t) (C.intervalIntegrable a b)
  refine ⟨E.symm,?_ ,?_⟩
  · rw [←E]
    exact intervalIntegral.integral_nonneg order (fun t ht=>(B t ht).1)
  · rw [←E]
    have H:∫t in a..b,J t≤∫t in a..b,M:=by
      apply intervalIntegral.integral_mono_on order (C.intervalIntegrable a b) intervalIntegrable_const
      exact fun t ht=>(B t ht).2
    simpa [intervalIntegral.integral_const,mul_comm] using H

theorem actual_step_bound {S P R J w:ℝ→ℝ}{Ks Kw M a b:ℝ}
    (hs:0≤Ks)(hw:0≤Kw)(hm:0≤M)(order:a≤b)
    (DS:∀u,HasDerivAt S (P u) u)(DP:Continuous P)
    (DR:∀q,HasDerivAt R (J q) q)(DJ:Continuous J)(DW:Continuous w)
    (Lips:∀x y,|P x-P y|≤Ks* |x-y|)
    (Lipw:∀x y,|w x-w y|≤Kw* |x-y|)
    (bounded:∀t∈Icc a b,0≤J t∧J t≤M):
    |(S (w b)-S (w b-(R b-R a)))-(∫t in a..b,P (w t)*J t)|≤
      (Ks*M^2+Ks*Kw*M)*(b-a)^2:=by
  let δ:=R b-R a
  obtain ⟨D,d0,dB⟩:=actual_right_step order DR DJ bounded
  have Taylor:=real_entropy_difference hs DS Lips d0 (w:=w b)
  have M1:|S (w b)-S (w b-δ)-P (w b)*δ|≤Ks*(M*(b-a))^2:=by
    exact Taylor.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d0 dB _) hs)
  have H: P (w b)*δ-(∫t in a..b,P (w t)*J t)=
      ∫t in a..b,(P (w b)-P (w t))*J t:=by
    change P (w b)*(R b-R a)-_=_
    rw [D,←intervalIntegral.integral_const_mul]
    have A:IntervalIntegrable (fun t=>P (w b)*J t) volume a b:=(continuous_const.mul DJ).intervalIntegrable a b
    have B:IntervalIntegrable (fun t=>P (w t)*J t) volume a b:=((DP.comp DW).mul DJ).intervalIntegrable a b
    have I:=intervalIntegral.integral_sub A B
    rw [←I]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have N:|P (w b)*δ-(∫t in a..b,P (w t)*J t)|≤Ks*Kw*M*(b-a)^2:=by
    rw [H]
    have H0:‖∫t in a..b,(P (w b)-P (w t))*J t‖≤(Ks*Kw*M*(b-a))* |b-a|:=by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le order] at ht
      have U:t∈Icc a b:=⟨ht.1.le,ht.2⟩
      have v:|b-t|≤b-a:=by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)];linarith [ht.1]
      have Z:|P (w b)-P (w t)|≤Ks*(Kw*(b-a)):=
        (Lips _ _).trans (mul_le_mul_of_nonneg_left ((Lipw _ _).trans (mul_le_mul_of_nonneg_left v hw)) hs)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (bounded t U).1]
      calc
        _≤(Ks*(Kw*(b-a)))*J t:=mul_le_mul_of_nonneg_right Z (bounded t U).1
        _≤(Ks*(Kw*(b-a)))*M:=mul_le_mul_of_nonneg_left (bounded t U).2 (by positivity)
        _=Ks*Kw*M*(b-a):=by ring
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr order)] at H0
    convert H0 using 1 <;>ring
  have E:(S (w b)-S (w b-δ))-(∫t in a..b,P (w t)*J t)=
      (S (w b)-S (w b-δ)-P (w b)*δ)+(P (w b)*δ-(∫t in a..b,P (w t)*J t)):=by ring
  change |(S (w b)-S (w b-δ))-(∫t in a..b,P (w t)*J t)|≤_
  rw [E]
  calc
    _≤|S (w b)-S (w b-δ)-P (w b)*δ|+|P (w b)*δ-(∫t in a..b,P (w t)*J t)|:=abs_add_le _ _
    _≤Ks*(M*(b-a))^2+Ks*Kw*M*(b-a)^2:=add_le_add M1 N
    _=(Ks*M^2+Ks*Kw*M)*(b-a)^2:=by ring

#print axioms actual_overlap_ordered
#print axioms real_entropy_difference
#print axioms actual_step_bound
end AdS5CFT4.Gauge.Holeography
