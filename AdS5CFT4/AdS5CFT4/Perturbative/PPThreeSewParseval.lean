import AdS5CFT4.Perturbative.PPThreeSewOverlap
import Mathlib.Analysis.Fourier.AddCircle

/-! True L² embedding of a daughter string into its assigned
parent interval, with actual normalization and complete
Fourier Parseval on the parent circle. Unlike an arbitrary
finite overlap matrix this uses the measured piecewise
supported mode on [0,1], including both interval endpoints
and all integer Fourier modes. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPThreeSew
open Real Set MeasureTheory
open scoped Interval

def embedded(a L:ℝ)(m:ℤ):ℝ→ℂ:=
  indicator (Ioc a (a+L)) (segmentMode a L m)

theorem embedded_meas(a L:ℝ)(m:ℤ):Measurable (embedded a L m):=by
  unfold embedded
  apply Measurable.indicator _ measurableSet_Ioc
  unfold segmentMode mode phase
  fun_prop

theorem norm_segment {a L:ℝ}(P:0< L)(m:ℤ)(s:ℝ):
    ‖segmentMode a L m s‖^2=1/L:=by
  unfold segmentMode
  rw [norm_mul,mode_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_pow,one_pow,sq_sqrt P.le]

theorem norm_embedded {a L:ℝ}(P:0< L)(m:ℤ)(s:ℝ):
    ‖embedded a L m s‖^2=indicator (Ioc a (a+L)) (fun _=>1/L) s:=by
  by_cases H:s∈Ioc a (a+L)
  · rw [embedded,indicator_of_mem H,indicator_of_mem H,norm_segment P]
  · rw [embedded,indicator_of_notMem H,indicator_of_notMem H,norm_zero,zero_pow (by decide:2≠0)]

theorem segment_in_parent {a L:ℝ}(A:0≤ a)(B:a+L≤ 1):Ioc a (a+L) ⊆ Ioc (0:ℝ) 1:=by
  intro s S
  exact ⟨A.trans_lt S.1,S.2.trans B⟩

theorem segment_integral {a L:ℝ}(P:0< L)(A:0≤ a)(B:a+L≤ 1)(f:ℝ→ℂ):
    (∫s in (0:ℝ)..1,indicator (Ioc a (a+L)) f s)=∫s in a..a+L,f s:=by
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by linarith: a≤ a+L),
    integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (segment_in_parent A B)]

theorem norm_embedded_integral {a L:ℝ}(P:0< L)(A:0≤ a)(B:a+L≤ 1)(m:ℤ):
    (∫s in (0:ℝ)..1,‖embedded a L m s‖^2)=1:=by
  simp_rw [norm_embedded P]
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (segment_in_parent A B)]
  rw [←intervalIntegral.integral_of_le (by linarith:a≤ a+L)]
  rw [intervalIntegral.integral_const,show a+L-a=L by ring,smul_eq_mul]
  field_simp [P.ne']

theorem parent_memLp {a L:ℝ}(P:0< L)(A:0≤ a)(B:a+L≤ 1)(m:ℤ):
    MemLp (embedded a L m) 2 ((volume:Measure ℝ).restrict (Ioc 0 1)):=by
  apply (memLp_two_iff_integrable_sq_norm (embedded_meas a L m).aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  rw [←intervalIntegral.integral_of_le zero_le_one,norm_embedded_integral P A B m]
  norm_num

theorem phase_parent_coeff(n:ℤ)(s:ℝ):
    AddCircle.fourier (-n) (s:AddCircle (1:ℝ))=star (mode n s):=by
  rw [AddCircle.fourier_coe_apply,mode,phase_neg]
  unfold phase
  push_cast
  congr 1;ring

set_option maxHeartbeats 300000 in
theorem measured_parent_coeff {a L:ℝ}(P:0< L)(A:0≤ a)(B:a+L≤ 1)(n m:ℤ):
    AddCircle.fourierCoeffOn (a:=(0:ℝ)) (b:=1) zero_lt_one (embedded a L m) n=overlap a L n m:=by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [AddCircle.fourier_coe_apply,sub_zero,div_one,one_smul]
  have W(s:ℝ):Complex.exp (2*π*Complex.I*((-n:ℤ):ℂ)*(s:ℂ))=star (mode n s):=by
    rw [mode,phase_neg]
    unfold phase
    push_cast
    congr 1;ring
  calc
    _=∫s in (0:ℝ)..1,indicator (Ioc a (a+L)) (fun u=>star (mode n u)*segmentMode a L m u) s:=by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      simp only [Complex.ofReal_one,div_one];rw [W,smul_eq_mul]
      unfold embedded
      by_cases H:s∈Ioc a (a+L)
      · rw [indicator_of_mem H,indicator_of_mem H]
      · rw [indicator_of_notMem H,indicator_of_notMem H,mul_zero]
    _=overlap a L n m:=segment_integral P A B _

theorem actual_column_parseval {a L:ℝ}(P:0< L)(A:0≤ a)(B:a+L≤ 1)(m:ℤ):
    HasSum (fun n:ℤ=>‖overlap a L n m‖^2) 1:=by
  have H:=AddCircle.hasSum_sq_fourierCoeffOn zero_lt_one (parent_memLp P A B m)
  simp_rw [measured_parent_coeff P A B,norm_embedded_integral P A B m,sub_zero,inv_one,one_smul] at H
  exact H

theorem local_norm_inner {a L:ℝ}(P:0< L)(n m:ℤ):
    (∫s in a..a+L,star (segmentMode a L n s)*segmentMode a L m s)=
      phase (((m:ℝ)-(n:ℝ))/2)*((sinc (π*((m:ℝ)-(n:ℝ))):ℝ):ℂ):=by
  let F:ℝ→ℂ:=fun s=>star (segmentMode a L n s)*segmentMode a L m s
  have H:=intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) F L a
  rw [show a+L*(0:ℝ)=a by ring,show a+L*1=a+L by ring] at H
  have E(t:ℝ):F (a+L*t)=((1/L:ℝ):ℂ)*phase (((m:ℝ)-(n:ℝ))*t):=by
    unfold F segmentMode mode
    rw [show (a+L*t-a)/L=t by field_simp [P.ne'];ring]
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
    rw [←Complex.star_def,phase_neg,show ((m:ℝ)-(n:ℝ))*t= -((n:ℝ)*t)+(m:ℝ)*t by ring,phase_add]
    have W:((1/sqrt L:ℝ):ℂ)*((1/sqrt L:ℝ):ℂ)=((1/L:ℝ):ℂ):=by
      norm_cast
      rw [←sq,div_pow,one_pow,sq_sqrt P.le]
    rw [←W]
    ring
  change (∫s in a..a+L,F s)=_
  rw [←H]
  simp_rw [E]
  rw [intervalIntegral.integral_const_mul,phase_local_period,Complex.real_smul,←mul_assoc]
  have L0:((L:ℝ):ℂ)*((1/L:ℝ):ℂ)=1:=by norm_cast;field_simp [P.ne']
  rw [L0,one_mul]

theorem local_modes_orthonormal {a L:ℝ}(P:0< L)(n m:ℤ):
    (∫s in a..a+L,star (segmentMode a L n s)*segmentMode a L m s)=if n=m then 1 else 0:=by
  rw [local_norm_inner P]
  by_cases E:n=m
  · subst m;simp [phase,sinc_zero]
  · rw [if_neg E]
    have Z:((m:ℝ)-(n:ℝ))≠0:=sub_ne_zero.mpr (by exact_mod_cast Ne.symm E)
    rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero Z)]
    have W:Real.sin (π*((m:ℝ)-(n:ℝ)))=0:=by
      rw [show π*((m:ℝ)-(n:ℝ))=((m-n:ℤ):ℝ)*π by push_cast;ring]
      exact Real.sin_int_mul_pi _
    rw [W,zero_div,Complex.ofReal_zero,mul_zero]

#print axioms actual_column_parseval
#print axioms local_modes_orthonormal
end AdS5CFT4.Perturbative.PPThreeSew
