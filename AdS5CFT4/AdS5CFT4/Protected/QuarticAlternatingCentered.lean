import AdS5CFT4.Protected.QuarticAlternatingProduct

/-! All center-subtractions in the real charge-four trace kept
through the original two derivatives. The diagonal single SPO4
matrix element is read only after projecting the actual differential
output, not by differentiating a constraint imposed before the jets. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr)
open AdS5CFT4.Protected.GiantHHL.Color (alternating)
open scoped Classical
variable {N:ℕ}

lemma alternating_raw_two:alternating (tr N 2)=2*tr N 1^2:=by
 have E:=alternating_single_trace (N:=N) 0
 norm_num [Finset.sum_range_succ,nsmul_eq_mul] at E
 rw [E];ring
lemma alternating_raw_three:alternating (tr N 3)=6*tr N 1*tr N 2:=by
 have E:=alternating_single_trace (N:=N) 1
 norm_num [Finset.sum_range_succ,nsmul_eq_mul] at E
 rw [E];ring
lemma alternating_raw_four:alternating (tr N 4)=8*tr N 1*tr N 3+4*tr N 2^2:=by
 have E:=alternating_single_trace (N:=N) 2
 norm_num [Finset.sum_range_succ,nsmul_eq_mul] at E
 rw [E];ring

lemma cross_raw_11:altCross (tr N 1) (tr N 1)=tr N 2:=by simpa using (cross_trace (N:=N) 0 0)
lemma cross_raw_12:altCross (tr N 1) (tr N 2)=2*tr N 3:=by
 simpa [nsmul_eq_mul] using (cross_trace (N:=N) 0 1)
lemma cross_raw_13:altCross (tr N 1) (tr N 3)=3*tr N 4:=by
 simpa [nsmul_eq_mul] using (cross_trace (N:=N) 0 2)

lemma alternating_raw_13:alternating (tr N 1*tr N 3)=6*tr N 1^2*tr N 2+6*tr N 4:=by
 rw [alternating_product,alternating_trace1,alternating_raw_three,cross_raw_13]
 ring

lemma alternating_raw_11:alternating (tr N 1*tr N 1)=2*tr N 2:=by
 rw [alternating_product,alternating_trace1,cross_raw_11]
 ring

lemma alternating_raw_112:alternating (tr N 1^2*tr N 2)=2*tr N 1^4+2*tr N 2^2+8*tr N 1*tr N 3:=by
 rw [pow_two,alternating_product,alternating_raw_11,alternating_raw_two,cross_product,cross_raw_12]
 ring

lemma alternating_raw_1111:alternating (tr N 1^4)=12*tr N 1^2*tr N 2:=by
 rw [show tr N 1^4=(tr N 1*tr N 1)*(tr N 1*tr N 1) by ring,alternating_product,alternating_raw_11]
 rw [cross_product,cross_symmetric (tr N 1) (tr N 1*tr N 1),cross_product,cross_raw_11]
 ring

lemma centered_four_raw_expansion(hN:0<N):
 tTrace N 4=tr N 4-C (4/(N:ℂ))*(tr N 1*tr N 3)+C (6/(N:ℂ)^2)*(tr N 1^2*tr N 2)-C (3/(N:ℂ)^3)*tr N 1^4:=by
 rw [t4 hN]
 simp only [div_eq_mul_inv,←map_mul,←map_pow,inv_pow]
 ring

theorem true_projected_alt_four(hN:0<N):
 Traceless.project N (alternating (tTrace N 4))=
 C (4+12/(N:ℂ)^2)*double2 N-C (24/(N:ℂ))*tTrace N 4:=by
 conv_lhs => rw [centered_four_raw_expansion hN]
 rw [alternating_sub,alternating_add,alternating_sub,
  alternating_C,alternating_C,alternating_C,alternating_raw_four,alternating_raw_13,alternating_raw_112,alternating_raw_1111]
 have Cp(c:ℂ):Traceless.project N (C c)=C c:=by simp [Traceless.project]
 simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,Cp,show Traceless.project N (tr N 1)=tTrace N 1 by rfl,
  show Traceless.project N (tr N 2)=tTrace N 2 by rfl,show Traceless.project N (tr N 3)=tTrace N 3 by rfl,
  show Traceless.project N (tr N 4)=tTrace N 4 by rfl,trace1_centered hN,zero_pow (by decide:2≠0),zero_pow (by decide:4≠0),
  zero_mul,mul_zero,zero_add,add_zero,sub_zero]
 unfold double2
 rw [show (6:P N)=C (6:ℂ) by exact (map_ofNat C 6).symm,show (2:P N)=C (2:ℂ) by exact (map_ofNat C 2).symm]
 have A:(C (4/(N:ℂ)):P N)*C (6:ℂ)=C (24/(N:ℂ)):=by
  rw [←map_mul];congr 1;ring
 have B:(C (6/(N:ℂ)^2):P N)*C (2:ℂ)=C (12/(N:ℂ)^2):=by
  rw [←map_mul];congr 1;ring
 rw [←mul_assoc (C (4/(N:ℂ))) (C (6:ℂ)),A,←mul_assoc (C (6/(N:ℂ)^2)) (C (2:ℂ)),B]
 ring

#print axioms true_projected_alt_four
end AdS5CFT4.Protected.OneBridge
