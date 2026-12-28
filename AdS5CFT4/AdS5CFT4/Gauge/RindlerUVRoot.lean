import AdS5CFT4.Gauge.RindlerBulkGreen
/-! Branch-correct positive scaling of the two complex logarithms
in the actual small radial root. This identity avoids subtracting
two separately divergent terms in the ultraviolet limit. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex Set Filter
open scoped Topology
theorem positive_scaled_product {a:ℝ}(ap:0<a){Z:ℂ}(A:Z-1≠0)(B:Z+1≠0):
    productRoot Z/(a:ℂ)=Complex.exp ((Complex.log ((Z-1)/(a:ℂ))+Complex.log ((Z+1)/(a:ℂ)))/2):=by
  have an:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ap.ne'
  have L1:Complex.log (Z-1)=(Real.log a:ℂ)+Complex.log ((Z-1)/(a:ℂ)):=by
    rw [←Complex.log_ofReal_mul ap (div_ne_zero A an)]
    congr 1;field_simp [an]
  have L2:Complex.log (Z+1)=(Real.log a:ℂ)+Complex.log ((Z+1)/(a:ℂ)):=by
    rw [←Complex.log_ofReal_mul ap (div_ne_zero B an)]
    congr 1;field_simp [an]
  rw [productRoot,L1,L2,show (((Real.log a:ℂ)+Complex.log ((Z-1)/(a:ℂ)))+
      ((Real.log a:ℂ)+Complex.log ((Z+1)/(a:ℂ))))/2=
        (Real.log a:ℂ)+(Complex.log ((Z-1)/(a:ℂ))+Complex.log ((Z+1)/(a:ℂ)))/2 by ring,
      Complex.exp_add,←Complex.ofReal_exp,Real.exp_log ap]
  field_simp [an]
theorem small_root_product {Z:ℂ}(A:Z-1≠0)(B:Z+1≠0):
    smallRoot Z*(Z+productRoot Z)=1:=by
  unfold smallRoot
  linear_combination -product_root_square A B
theorem scaled_small_root {a:ℝ}(ap:0<a){Z:ℂ}(A:Z-1≠0)(B:Z+1≠0):
    (a:ℂ)*smallRoot Z=(Z/(a:ℂ)+productRoot Z/(a:ℂ))⁻¹:=by
  have E:=small_root_product A B
  have an:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ap.ne'
  have zn:Z+productRoot Z≠0:=by intro H;rw [H,mul_zero] at E;exact zero_ne_one E
  rw [←add_div,inv_div]
  apply (eq_div_iff zn).mpr
  rw [mul_assoc,E,mul_one]
#print axioms positive_scaled_product
#print axioms scaled_small_root
end AdS5CFT4.Gauge.Rindler
