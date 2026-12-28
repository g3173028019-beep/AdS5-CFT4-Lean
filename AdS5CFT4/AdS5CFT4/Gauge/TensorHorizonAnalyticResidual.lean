import AdS5CFT4.Gauge.TensorHorizonAnalyticDerivative
import AdS5CFT4.Gauge.TensorHorizonPhysicalUnits
/-! Genuine term-by-term evaluation of the original polynomial
residual. Only convergent series are evaluated, and multiplication
only by the actual finite polynomial coefficients is required. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Complex PowerSeries
open scoped PowerSeries
def SumValue (z:ℂ) (Y:ℂ⟦X⟧) (w:ℂ):Prop:=
  Summable (fun m:ℕ=>coeff m Y*z^m) ∧ seriesValue Y z=w
theorem sv_add {z a b:ℂ} {Y Z:ℂ⟦X⟧} (A:SumValue z Y a) (B:SumValue z Z b):
    SumValue z (Y+Z) (a+b):=by
  have E:(fun m:ℕ=>coeff m (Y+Z)*z^m)=(fun m=>coeff m Y*z^m+coeff m Z*z^m):=by funext m;rw [map_add,add_mul]
  refine ⟨by rw [E];exact A.1.add B.1,?_⟩
  have EA:=A.2;have EB:=B.2
  unfold seriesValue at *
  rw [E,A.1.tsum_add B.1,EA,EB]
theorem sv_sub {z a b:ℂ} {Y Z:ℂ⟦X⟧} (A:SumValue z Y a) (B:SumValue z Z b):
    SumValue z (Y-Z) (a-b):=by
  have E:(fun m:ℕ=>coeff m (Y-Z)*z^m)=(fun m=>coeff m Y*z^m-coeff m Z*z^m):=by funext m;rw [map_sub,sub_mul]
  refine ⟨by rw [E];exact A.1.sub B.1,?_⟩
  have EA:=A.2;have EB:=B.2
  unfold seriesValue at *
  rw [E,A.1.tsum_sub B.1,EA,EB]
theorem sv_C {z a:ℂ} {Y:ℂ⟦X⟧} (c:ℂ) (A:SumValue z Y a):
    SumValue z (C c*Y) (c*a):=by
  have E:(fun m:ℕ=>coeff m (C c*Y)*z^m)=(fun m=>c*(coeff m Y*z^m)):=by funext m;rw [coeff_C_mul,mul_assoc]
  refine ⟨by rw [E];exact A.1.mul_left c,?_⟩
  have EA:=A.2
  unfold seriesValue at *
  rw [E,tsum_mul_left,EA]
theorem sv_X {z a:ℂ} {Y:ℂ⟦X⟧} (A:SumValue z Y a):
    SumValue z (X*Y) (z*a):=by
  have E:(fun m:ℕ=>coeff (m+1) (X*Y)*z^(m+1))=(fun m=>z*(coeff m Y*z^m)):=by
    funext m;rw [coeff_succ_X_mul,pow_succ];ring
  have S:Summable (fun m:ℕ=>coeff (m+1) (X*Y)*z^(m+1)):=by rw [E];exact A.1.mul_left z
  have SA:Summable (fun m:ℕ=>coeff m (X*Y)*z^m):=(summable_nat_add_iff 1).mp S
  refine ⟨SA,?_⟩
  have EA:=A.2
  unfold seriesValue at *
  rw [SA.tsum_eq_zero_add,coeff_zero_X_mul,zero_mul,zero_add,E,tsum_mul_left,EA]
theorem sv_Xpow {z a:ℂ} {Y:ℂ⟦X⟧} (j:ℕ) (A:SumValue z Y a):
    SumValue z (X^j*Y) (z^j*a):=by
  induction j with
  | zero=>simpa only [pow_zero,one_mul] using A
  | succ j IH=>simpa only [pow_succ',mul_assoc] using sv_X IH
theorem residue_value {z a b c q κ:ℂ} {Y:ℂ⟦X⟧}
    (A:SumValue z Y a) (D:SumValue z (derivative Y) b) (DD:SumValue z (derivative (derivative Y)) c):
    SumValue z (residual q κ Y) (P z*c+Q q z*b+R q κ z*a):=by
  have P1:=sv_C (-10) (sv_Xpow 2 DD)
  have P2:=sv_C 10 (sv_Xpow 3 DD)
  have P3:=sv_C 5 (sv_Xpow 4 DD)
  have P4:=sv_Xpow 5 DD
  have Q1:=sv_C (-4-2*q) (sv_X D)
  have Q2:=sv_C 6 (sv_Xpow 2 D)
  have Q3:=sv_C 4 (sv_Xpow 3 D)
  have Q4:=sv_Xpow 4 D
  have R1:=sv_C (3*q-κ) A
  have R2:=sv_C κ (sv_X A)
  have G:=sv_add (sv_add (sv_C 4 (sv_X DD)) (sv_C (4+2*q) D))
      (sv_add (sv_add (sv_add (sv_sub (sv_add P1 P2) P3) P4)
        (sv_add (sv_sub (sv_add Q1 Q2) Q3) Q4)) (sv_add R1 R2))
  unfold residual lowerOp lowP lowQ seriesR
  simp only [add_mul,sub_mul,mul_assoc]
  convert G using 1
  unfold P Q R;ring
theorem actual_local_horizon_solution {n:ℕ} (κ:ℂ) (Y:ℂ⟦X⟧)
    (E:residual (horizonQ n) κ Y=0):
    ∃r:ℝ,0<r ∧ ∀z:ℂ,‖z‖<r→
      HasDerivAt (seriesValue Y) (seriesValue (derivative Y) z) z ∧
      HasDerivAt (seriesValue (derivative Y)) (seriesValue (derivative (derivative Y)) z) z ∧
      P z*seriesValue (derivative (derivative Y)) z+
      Q (horizonQ n) z*seriesValue (derivative Y) z+
      R (horizonQ n) κ z*seriesValue Y z=0:=by
  obtain ⟨D,S,p,s,B⟩:=series_exponential κ Y E
  have ps:0<S:=by linarith
  refine ⟨1/(8*S),by positivity,?_⟩
  intro z hz
  have H:=actual_series_two_derivatives p s B hz
  have T:=mul_lt_mul_of_pos_left hz ps
  have V:S*(1/(8*S))=1/8:=by field_simp [ps.ne']
  rw [V] at T
  have X:SumValue z Y (seriesValue Y z):=⟨value_summable p s B (by linarith),rfl⟩
  have X1:SumValue z (derivative Y) (seriesValue (derivative Y) z):=
    ⟨value_summable (D:=D*S) (S:=2*S) (by positivity) (by linarith) (derivative_bound p s B) (by linarith),rfl⟩
  have X2:SumValue z (derivative (derivative Y)) (seriesValue (derivative (derivative Y)) z):=
    ⟨value_summable (D:=D*S*(2*S)) (S:=2*(2*S)) (by positivity) (by linarith)
      (derivative_bound (D:=D*S) (S:=2*S) (by positivity) (by linarith) (derivative_bound p s B)) (by linarith),rfl⟩
  have Z:=(residue_value (q:=horizonQ n) (κ:=κ) X X1 X2).2
  rw [E] at Z
  have Z0:seriesValue (0:ℂ⟦X⟧) z=0:=by simp [seriesValue]
  rw [Z0] at Z
  exact ⟨H.1,H.2,Z.symm⟩
#print axioms residue_value
#print axioms actual_local_horizon_solution
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

