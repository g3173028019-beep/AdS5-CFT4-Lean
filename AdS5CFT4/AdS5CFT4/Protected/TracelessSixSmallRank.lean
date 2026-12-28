import AdS5CFT4.Protected.TracelessSixMixedGram

/-! Selected finite-rank relations in the actual degree-six
multipartition sector. These follow from the independently
measured polynomial null states, not from rank-dependent
Gram matrix entries being manually overwritten. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial

theorem rank2_relation24:double24 2=C (1/2:ℂ)*triple222 2:=by
 have H:=sub_eq_zero.mp absent_two
 unfold spoCoefficient at H
 norm_num at H
 unfold double24 triple222
 rw [H];ring

theorem rank3_relation24:double24 3=C (1/2:ℂ)*triple222 3:=by
 have H:=sub_eq_zero.mp absent_three
 unfold spoCoefficient at H
 norm_num at H
 unfold double24 triple222
 rw [H];ring

theorem rank2_absent33:double33 2=0:=by
 have H:Gaussian.inner (tTrace 2 3) (tTrace 2 3)=0:=by rw [su_norm3 (by norm_num)];norm_num
 have E: tTrace 2 3=0:=(Gaussian.inner_self_zero_iff _).mp H
 rw [double33,E,mul_zero]

theorem rank4_surviving_mixed{N:ℕ}(hN:4≤N):
 Gaussian.inner (tTrace N 2*spo4 N) (double33 N)≠0:=by
 rw [mixed2spo4_33 (by omega)]
 exact mul_ne_zero (by norm_num) (fun H=>nonzero_four hN ((Gaussian.inner_self_zero_iff _).mp H))

#print axioms rank2_relation24
#print axioms rank3_relation24
#print axioms rank2_absent33
#print axioms rank4_surviving_mixed
end AdS5CFT4.Protected.OneBridge
