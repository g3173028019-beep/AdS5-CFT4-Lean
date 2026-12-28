import AdS5CFT4.Localization.SusyRenyiFreeField
/-! Ordinary (no supersymmetric chemical-potential constraint)
R-charge-resolved sphere thermal trace, physical SO(2) rotation
of a single complex scalar. Reuse the actual charged free-field
H³ heat winding integrals already evaluated in localization;
the independent new content is arbitrary imaginary rotation ν
unrelated to replica q, and its unprotected nonanalytic moment
structure. The four complex Weyl fields have two ±ν/2 charges
each. Other scalar and vector modes cancel in the normalized ratio.
The cited kernels boson/fermion are negative log Z densities. -/
noncomputable section
namespace AdS5CFT4.Gauge.OrdinaryCharge
open Real Set
open AdS5CFT4.Localization.SusyRenyiFreeField
open AdS5CFT4.Localization.SusyRenyiHeat

theorem boson_even(q ν:ℝ):boson q (-ν)=boson q ν:=by
  have E:(fun n=>bmode (2*π*q) (-ν) n)=(fun n=>bmode (2*π*q) ν n):=by
    funext n;unfold bmode
    rw [show 2*π*((n:ℝ)+1)*(-ν)= -(2*π*((n:ℝ)+1)*ν) by ring,cos_neg]
  unfold boson
  rw [E]

def scalarShift(q ν:ℝ):ℝ:= -(boson q ν-boson q 0)
def weylShift(q ν:ℝ):ℝ:= -(fermion q ν-fermion q 0)
def chargedLog(q ν:ℝ):ℝ:=scalarShift q ν+2*weylShift q (ν/2)+2*weylShift q (-ν/2)
def branch(q ν:ℝ):ℝ:=
  -(q^2+1)*ν^2/(8*π*q^3)+|ν|^3/(6*π*q^3)-ν^4/(16*π*q^3)
theorem actual_complex_scalar {q ν:ℝ}(hq:0<q)(hn:|ν|≤1):
    scalarShift q ν= -(|ν|^2*(1-|ν|)^2)/(12*π*q^3):=by
  have V:boson q ν=boson q (-|ν|):=by
    by_cases H:0≤ν
    · rw [abs_of_nonneg H,boson_even]
    · rw [abs_of_neg (lt_of_not_ge H),neg_neg]
  have W: -|ν|∈Icc (-1:ℝ) 0:=⟨by linarith,neg_nonpos.mpr (abs_nonneg _)⟩
  unfold scalarShift
  rw [V,boson_eval hq W,boson_eval hq (by norm_num : (0:ℝ)∈Icc (-1) 0)]
  unfold B4
  field_simp [hq.ne',pi_ne_zero] <;>ring

theorem actual_single_weyl {q ν:ℝ}(hq:0<q)(hν:ν∈Icc (-(1/2:ℝ)) (1/2)):
    weylShift q ν= -(ν^2*(-2*ν^2+3*q^2+1))/(24*π*q^3):=by
  unfold weylShift
  rw [fermion_eval hq hν,fermion_eval hq (by norm_num : (0:ℝ)∈Icc (-(1/2:ℝ)) (1/2))]
  unfold B4 B2
  field_simp [hq.ne',pi_ne_zero] <;>ring

theorem actual_charge_log {q ν:ℝ}(hq:0<q)(hn:|ν|≤1):
    chargedLog q ν=branch q ν:=by
  have N: -1≤ν∧ν≤1:=abs_le.mp hn
  have V:ν/2∈Icc (-(1/2:ℝ)) (1/2):=⟨by linarith [N.1],by linarith [N.2]⟩
  have W: -ν/2∈Icc (-(1/2:ℝ)) (1/2):=⟨by linarith [N.2],by linarith [N.1]⟩
  unfold chargedLog branch
  rw [actual_complex_scalar hq hn,actual_single_weyl hq V,actual_single_weyl hq W]
  field_simp [hq.ne',pi_ne_zero]
  by_cases H:0≤ν
  · rw [abs_of_nonneg H];ring
  · rw [abs_of_neg (lt_of_not_ge H)];ring

/-- The new ordinary moment family is not constrained by ν=(q−1)u.
At q=1 it still has a nonzero imaginary-holonomy response. -/
theorem true_at_one {ν:ℝ}(hn:|ν|≤1):
    chargedLog 1 ν= -ν^2/(4*π)+|ν|^3/(6*π)-ν^4/(16*π):=by
  rw [actual_charge_log (by norm_num) hn]
  unfold branch;norm_num;ring
#print axioms actual_complex_scalar
#print axioms actual_single_weyl
#print axioms actual_charge_log
#print axioms true_at_one
end AdS5CFT4.Gauge.OrdinaryCharge
