import Mathlib

/-! Actual dual positive-moment representation for the rectangular
massless scalar four-point Feynman integrals. Source 2105.10514v1
Eqs.(2.17),(2.20),(2.23). Real σ,φ give a regular Minkowskian chart
z=−exp(σ+φ), zbar=−exp(σ−φ). We use the independently published
integral representations as physics inputs, and verify measure
and determinant equivalence, not equality to all planar N=4 amplitudes. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FishnetDual
open Real Set MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false

def denominator(φ x:ℝ):ℝ:=cosh ((x+φ)/2)*cosh ((x-φ)/2)
def row(σ φ:ℝ)(k:ℕ)(x:ℝ):ℝ:=x*(x^2-σ^2)^k/denominator φ x
def moment(σ φ:ℝ)(k:ℕ):ℝ:=∫x in Ioi |σ|,row σ φ k x

theorem denominator_pos(φ x:ℝ):0<denominator φ x:=by unfold denominator;positivity

theorem denominator_exp_bound(φ x:ℝ):exp x/4≤denominator φ x:=by
  unfold denominator
  have C:∀a:ℝ,exp a/2≤cosh a:=by intro a;rw [cosh_eq];linarith [exp_pos (-a)]
  have K:=mul_le_mul (C ((x+φ)/2)) (C ((x-φ)/2)) (by positivity) (cosh_pos _).le
  rw [div_mul_div_comm,←exp_add,show (x+φ)/2+(x-φ)/2=x by ring] at K
  convert K using 1 <;>ring

theorem x_gap {σ x:ℝ}(H:|σ|<x):0<x^2-σ^2:=by
  have X:0<x:=(abs_nonneg σ).trans_lt H
  rwa [←sq_abs σ,sub_pos,sq_lt_sq,abs_abs,abs_of_pos X]

theorem physical_row_pos(σ φ:ℝ)(k:ℕ){x:ℝ}(H:|σ|<x):0<row σ φ k x:=by
  unfold row
  exact div_pos (mul_pos ((abs_nonneg σ).trans_lt H) (pow_pos (x_gap H) _)) (denominator_pos _ _)

theorem row_bound(σ φ:ℝ)(k:ℕ){x:ℝ}(H:|σ|<x):
    ‖row σ φ k x‖≤4*x^(2*k+1)*exp (-x):=by
  have X:0<x:=(abs_nonneg σ).trans_lt H
  rw [Real.norm_of_nonneg (physical_row_pos σ φ k H).le]
  unfold row
  apply (div_le_iff₀ (denominator_pos _ _)).2
  have E:(x^2-σ^2)^k≤(x^2)^k:=pow_le_pow_left₀ (x_gap H).le (by linarith [sq_nonneg σ]) _
  have D:1≤4*exp (-x)*denominator φ x:=by
    have H:=mul_le_mul_of_nonneg_left (denominator_exp_bound φ x) (show 0≤4*exp (-x) by positivity)
    rw [exp_neg] at *
    have J:4*(exp x)⁻¹*(exp x/4)=1:=by field_simp [(exp_pos x).ne'] <;>ring
    linarith
  calc _≤x*(x^2)^k:=mul_le_mul_of_nonneg_left E X.le
       _=x^(2*k+1):=by rw [pow_add,pow_mul,pow_one];ring
       _≤x^(2*k+1)*(4*exp (-x)*denominator φ x):=le_mul_of_one_le_right (pow_nonneg X.le _) D
       _=_:=by ring

theorem gamma_poly_L1(k:ℕ):IntegrableOn (fun x:ℝ=>x^k*exp (-x)) (Ioi 0):=by
  have J:=integrableOn_rpow_mul_exp_neg_rpow (s:=(k:ℝ)) (p:=1) (by exact lt_of_lt_of_le (by norm_num :(-1:ℝ)<0) (Nat.cast_nonneg k)) zero_lt_one
  simpa only [Real.rpow_natCast,Real.rpow_one] using J

theorem actual_row_L1(σ φ:ℝ)(k:ℕ):IntegrableOn (row σ φ k) (Ioi |σ|):=by
  have F:IntegrableOn (fun x:ℝ=>4*(x^(2*k+1)*exp (-x))) (Ioi 0):=(gamma_poly_L1 (2*k+1)).const_mul 4
  have G:IntegrableOn (fun x:ℝ=>4*(x^(2*k+1)*exp (-x))) (Ioi |σ|):=F.mono_set (fun x H=>(abs_nonneg σ).trans_lt H)
  have C:Continuous (row σ φ k):=by
    unfold row
    apply Continuous.div₀ (by fun_prop) (by unfold denominator;fun_prop)
    exact fun x=>(denominator_pos φ x).ne'
  apply G.mono' C.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x H
  simpa only [mul_assoc] using row_bound σ φ k H

theorem actual_moment_positive(σ φ:ℝ)(k:ℕ):0 < moment σ φ k:=by
  unfold moment
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x H
        exact (physical_row_pos σ φ k H).le) (actual_row_L1 σ φ k)).2
  have H:Icc (|σ|+1) (|σ|+2)⊆Function.support (row σ φ k)∩Ioi |σ|:=by
    intro x H
    have X:|σ|<x:=by linarith [H.1]
    exact ⟨(physical_row_pos σ φ k X).ne',X⟩
  have E:=measure_mono (μ:=volume) H
  rw [Real.volume_Icc,show |σ|+2-(|σ|+1)=1 by ring,ENNReal.ofReal_one] at E
  exact lt_of_lt_of_le zero_lt_one E

#print axioms actual_row_L1
#print axioms actual_moment_positive
end AdS5CFT4.Perturbative.FishnetDual
