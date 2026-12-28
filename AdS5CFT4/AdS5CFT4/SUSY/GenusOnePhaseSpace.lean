import AdS5CFT4.SUSY.StringFlatThreshold
import AdS5CFT4.SUSY.BromwichMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Independent ten-dimensional two-particle cut, SG×R⁴ and R⁴×R⁴
Use the two-body optical measure of Alday–Bissi–Perlmutter,
arXiv:1809.10670 (4.19). Here y=α's/4 and q=ζ(3). The oriented
discontinuity and tensor factors are stripped. The phase-space
weight, the inverse massless graviton denominator, both SG orderings,
and the independent Bromwich line for the 2222 Mellin transform
are kept. The relative ratio is normalization free; the two absolute
answers use the same, explicitly exhibited convention factor. -/
open Real Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace AdS5CFT4.SUSY.StringPhase
open StringFlat FlatLimit

def az:=∫φ in (0:ℝ)..2*π,sin φ^6
def exchange (y θ:ℝ):=3/(3/4*y^3*sin θ^2)
def contact (q:ℝ):=2*q

def phaseT (y q:ℝ):=y^7/120*(∫θ in (0:ℝ)..π,
  sin θ^7*(exchange y θ*contact q+contact q*exchange y θ))*az
def phaseB (y q:ℝ):=y^7/120*(∫θ in (0:ℝ)..π,sin θ^7*(contact q)^2)*az

theorem true_angles:az=5*π/8 ∧ (∫θ in (0:ℝ)..π,sin θ^5)=16/15 ∧
    (∫θ in (0:ℝ)..π,sin θ^7)=32/35:=by
  have P:=integral_sin_pow_even 3
  have Q:=integral_sin_pow_odd 2
  have R:=integral_sin_pow_odd 3
  norm_num [Finset.prod_range_succ] at P Q R
  have I (a b:ℝ):IntervalIntegrable (fun t:ℝ↦sin t ^ 6) volume a b:=(continuous_sin.pow 6).intervalIntegrable ..
  have M: (∫φ in π..2*π,sin φ^6)=(∫φ in (0:ℝ)..π,sin φ^6):=by
    have E:=intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=π) (fun t:ℝ↦sin t^6) π
    simp [sin_add_pi,show π+π=2*π by ring] at E
    simpa only [show ∀ x:ℝ,(-x)^6=x^6 by intro x;ring] using E.symm
  refine ⟨?_,Q,R⟩;unfold az
  rw [← intervalIntegral.integral_add_adjacent_intervals (I 0 π) (I π (2*π)),M,P];ring

theorem phase {y:ℝ}(h:y≠0)(q:ℝ):
    phaseT y q=4*π*q/45*y^4 ∧ phaseB y q=2*π*q^2/105*y^7:=by
  have cancel (θ:ℝ):sin θ^7*(exchange y θ*contact q+contact q*exchange y θ)=
      (16*q/y^3)*sin θ^5:=by
    unfold exchange contact;by_cases z:sin θ=0
    · simp [z]
    · field_simp;ring
  unfold phaseT phaseB
  simp_rw [cancel,show ∀θ:ℝ,sin θ^7*(contact q)^2=(contact q)^2*sin θ^7 from fun _↦mul_comm ..]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,(true_angles).1,
    true_angles.2.1,true_angles.2.2];unfold contact
  constructor <;>field_simp <;>ring

/-- This is the actual 2222 Bromwich transform of the discontinuity,
with the contour kept at Re α=1. In y units its Mellin argument is
2y/α. Integrate the cut (polynomial); local log-scale pieces have no
physical discontinuity. This does not interchange a finite-radius
cut contour with a cut of the finite-radius meromorphic function. -/
def projected (P:ℂ→ℂ)(y:ℝ):ℂ:=∫t:ℝ,brom 6 t*P (2*y/rate t)
theorem contour (y:ℝ):
    projected headT y= -(y:ℂ)^4/720 ∧ projected headB y= -(y:ℂ)^7/3360:=by
  have T (t:ℝ):brom 6 t*headT (2*y/rate t)= -(63/2)*(2*y:ℂ)^4*brom (8+2) t:=by
    unfold headT brom;field_simp [rate_nz t];ring
  have B (t:ℝ):brom 6 t*headB (2*y/rate t)= -(4455/4)*(2*y:ℂ)^7*brom (11+2) t:=by
    unfold headB brom;field_simp [rate_nz t];ring
  unfold projected;simp_rw [T,B,integral_const_mul]
  change -(63/2)*(2*y:ℂ)^4*moment (8+2)=_ ∧ -(4455/4)*(2*y:ℂ)^7*moment (11+2)=_
  rw [bromwich,bromwich];norm_num;constructor <;>ring

/-- Both independent phase-space integrals agree under one shared
absolute conversion. In particular matching one channel fixes the
other; the ratio is 3/14 × q y³ with no fitted constant. -/
theorem optical_match {y:ℝ}(h:y≠0)(q:ℝ):
    (phaseT y q:ℂ)= -(64*(π:ℂ))*q*projected headT y ∧
    (phaseB y q:ℂ)= -(64*(π:ℂ))*q^2*projected headB y ∧
    phaseB y q=3/14*q*y^3*phaseT y q:=by
  rw [(phase h q).1,(phase h q).2,(contour y).1,(contour y).2];push_cast
  exact ⟨by ring,by ring,by ring⟩

#print axioms phase
#print axioms optical_match
end AdS5CFT4.SUSY.StringPhase
