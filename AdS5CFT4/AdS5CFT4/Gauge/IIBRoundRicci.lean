import AdS5CFT4.Gauge.IIBRoundPatch
/-! Coordinate Ricci of the actual round S5 metric with the same
differentiated Christoffels as the arbitrary external product.
Separated trace contractions keep the dimension-five factors visible:
−3 dp−δ divp+3(p p−δ p²). No use of an unproved constant-curvature
substitution in the coordinate product equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.Round
open Real Matrix
open scoped BigOperators
set_option maxRecDepth 3000
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Moduli.IIB.RR

theorem dp_symm(y:X)(a i:I):dp y a i=dp y i a:=by
  unfold dp δ
  by_cases h:a=i
  · subst i;rfl
  · simp [h,Ne.symm h]
    ring

set_option maxHeartbeats 800000 in
theorem derivative_trace(y:X)(i j:I):
    (∑k:I,(
      (dp y k i*δ k j+dp y k j*δ k i-dp y k k*δ i j)-
      (dp y j i*δ k k+dp y j k*δ k i-dp y j k*δ i k)))=
      -3*dp y i j-δ i j*(∑k:I,dp y k k):=by
  fin_cases i <;>fin_cases j <;>
    simp [Fin.sum_univ_succ,δ,dp] <;>ring

set_option maxHeartbeats 800000 in
theorem gamma_trace_product(y:X)(i j:I):
    (∑k:I,∑l:I,gamma y k k l*gamma y l i j)=
      10*p y i*p y j-5*δ i j*(∑k:I,(p y k)^2):=by
  fin_cases i <;>fin_cases j <;>
    simp [Fin.sum_univ_succ,δ,gamma] <;>ring

set_option maxHeartbeats 800000 in
theorem gamma_cross_product(y:X)(i j:I):
    (∑k:I,∑l:I,gamma y k j l*gamma y l i k)=
      7*p y i*p y j-2*δ i j*(∑k:I,(p y k)^2):=by
  fin_cases i <;>fin_cases j <;>
    simp [Fin.sum_univ_succ,δ,gamma] <;>ring

theorem p_square_sum(y:X):(∑k:I,(p y k)^2)=4/(RR.den y)^2*RR.δdot y y:=by
  unfold RR.δdot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold p
  field_simp [(RR.den_pos y).ne'] <;>ring

theorem dp_sum(y:X):(∑k:I,dp y k k)= -10/RR.den y+4/(RR.den y)^2*RR.δdot y y:=by
  unfold dp RR.δdot
  simp only [δ,if_true,mul_one,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  rw [Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

theorem actual_round_Ricci {L:ℝ}(lp:0<L)(y:X)(i j:I):
    ricci (patch L lp) y i j=(4/L^2)*metric L y i j:=by
  change ricci (patch L lp) y i j=4/L^2*(w L y*δ i j)
  unfold ricci
  simp_rw [actual_round_connPart lp,actual_round_connection lp]
  rw [derivative_trace]
  simp_rw [Finset.sum_sub_distrib]
  rw [gamma_trace_product,gamma_cross_product,p_square_sum,dp_sum]
  unfold p dp w
  have D:(RR.den y)=1+RR.δdot y y:=rfl
  field_simp [(RR.den_pos y).ne',lp.ne']
  rw [D]
  ring

theorem actual_round_internal {L:ℝ}(lp:0<L)(y:X):internalEinstein (patch L lp) y L:=by
  ext i j
  exact actual_round_Ricci lp y i j

#print axioms derivative_trace
#print axioms gamma_trace_product
#print axioms gamma_cross_product
#print axioms actual_round_Ricci
#print axioms actual_round_internal
end AdS5CFT4.Gauge.IIBProduct.Round
