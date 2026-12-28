import AdS5CFT4.Localization.SchurGasLowSeries
/-! # Physical odd-rank theta factor: literal ordinary real series
For r=√q, the source θ₂(q)/θ₃(q) is
2√r · Θ₂(q)/Θ₃(q), where Θ₂=Σq^{n(n+1)},
Θ₃=1+2Σq^{(n+1)²}. All sums are absolutely convergent
and both true denominators positive. This leaves the source
elliptic determinant identity and exact U(1) decoupling as inputs.
-/
noncomputable section
open Filter Real Finset
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
def theta2R(q:ℝ):ℝ:=∑'n:ℕ,q^(n*(n+1))
def theta3R(q:ℝ):ℝ:=1+2*(∑'n:ℕ,q^((n+1)^2))
theorem theta2_sum{q:ℝ}(Q:0<q)(Q1:q<1):Summable (fun n:ℕ↦q^(n*(n+1))):=
  Summable.of_nonneg_of_le (fun _↦by positivity)
    (fun n↦pow_le_pow_of_le_one Q.le Q1.le (by nlinarith : n≤n*(n+1)))
    (summable_geometric_of_lt_one Q.le Q1)
theorem theta3_sum{q:ℝ}(Q:0<q)(Q1:q<1):Summable (fun n:ℕ↦q^((n+1)^2)):=
  Summable.of_nonneg_of_le (fun _↦by positivity)
    (fun n↦pow_le_pow_of_le_one Q.le Q1.le (by nlinarith : n≤(n+1)^2))
    (summable_geometric_of_lt_one Q.le Q1)
theorem theta2_pos{q:ℝ}(Q:0<q)(Q1:q<1):0<theta2R q:=
  (theta2_sum Q Q1).tsum_pos (fun _↦by positivity) 0 (by simp)
theorem theta3_pos{q:ℝ}(Q:0<q):0<theta3R q:=by
  unfold theta3R
  have H:0≤(∑'n:ℕ,q^((n+1)^2)):=tsum_nonneg (fun n:ℕ↦pow_nonneg Q.le ((n+1)^2))
  linarith
theorem theta2_error{q:ℝ}(Q:0<q)(Qh:q≤1/2):
    |theta2R q-(1+q^2)|≤2*q^3:=by
  have Q1:q<1:=by linarith
  have T:(∑'n:ℕ,q^((n+2)*(n+2+1)))≤q^6/(1-q):=by
    have H:Summable (fun n:ℕ↦q^((n+2)*(n+2+1))):=(summable_nat_add_iff 2).mpr (theta2_sum Q Q1)
    have G:Summable (fun n:ℕ↦q^(n+6)):=(summable_nat_add_iff 6).mpr (summable_geometric_of_lt_one Q.le Q1)
    apply (H.tsum_le_tsum (fun n↦pow_le_pow_of_le_one Q.le Q1.le (by nlinarith)) G).trans_eq
    simp_rw [pow_add,tsum_mul_right,tsum_geometric_of_lt_one Q.le Q1];ring
  have J:0≤(∑'n:ℕ,q^((n+2)*(n+2+1))):=tsum_nonneg (fun _↦by positivity)
  have E:1+q^2+(∑'n:ℕ,q^((n+2)*(n+2+1)))=theta2R q:=by
    have H:=(theta2_sum Q Q1).sum_add_tsum_nat_add 2
    simpa [sum_range_succ,theta2R] using H
  have B:q^6/(1-q)≤2*q^3:=by
    apply (div_le_div_of_nonneg_right (pow_le_pow_of_le_one Q.le Q1.le (by decide : 3≤6)) (by linarith)).trans
    rw [div_le_iff₀ (by linarith : 0<1-q)]
    nlinarith [mul_nonneg (pow_nonneg Q.le 3) (show 0≤1-2*q by linarith)]
  rw [abs_le];constructor <;>linarith [pow_nonneg Q.le 3]
theorem theta3_error{q:ℝ}(Q:0<q)(Qh:q≤1/2):
    |theta3R q-(1+2*q)|≤4*q^3:=by
  have Q1:q<1:=by linarith
  have T:(∑'n:ℕ,q^((n+1+1)^2))≤q^4/(1-q):=by
    have H:Summable (fun n:ℕ↦q^((n+1+1)^2)):=(summable_nat_add_iff 1).mpr (theta3_sum Q Q1)
    have G:Summable (fun n:ℕ↦q^(n+4)):=(summable_nat_add_iff 4).mpr (summable_geometric_of_lt_one Q.le Q1)
    apply (H.tsum_le_tsum (fun n↦pow_le_pow_of_le_one Q.le Q1.le (by nlinarith)) G).trans_eq
    simp_rw [pow_add,tsum_mul_right,tsum_geometric_of_lt_one Q.le Q1];ring
  have J:0≤(∑'n:ℕ,q^((n+1+1)^2)):=tsum_nonneg (fun _↦by positivity)
  have E:q+(∑'n:ℕ,q^((n+1+1)^2))=(∑'n:ℕ,q^((n+1)^2)):=by
    have H:=(theta3_sum Q Q1).sum_add_tsum_nat_add 1
    simpa [sum_range_succ] using H
  have B:q^4/(1-q)≤2*q^3:=by
    apply (div_le_div_of_nonneg_right (pow_le_pow_of_le_one Q.le Q1.le (by decide : 3≤4)) (by linarith)).trans
    rw [div_le_iff₀ (by linarith : 0<1-q)]
    nlinarith [mul_nonneg (pow_nonneg Q.le 3) (show 0≤1-2*q by linarith)]
  unfold theta3R;rw [←E,abs_le];constructor <;>linarith [pow_nonneg Q.le 3]

def oddDelta(r:ℝ):ℝ:=2*sqrt r*theta2R (r^2)/theta3R (r^2)
def Uone(q:ℝ):ℝ:=S1 q*theta3R q/theta2R q
def Utwo(q:ℝ):ℝ:=2*(S1 q)^2-S2 q
def SUtwo(q:ℝ):ℝ:=Utwo q/Uone q
theorem physical_rankOne{r:ℝ}(R:0<r)(R1:r<1):
    spectralCanonical 1 r/(sqrt r*oddDelta r)=Uone (r^2):=by
  rw [rankOne,total_scaled R R1]
  unfold oddDelta Uone
  have Q:0<r^2:=sq_pos_of_pos R
  have Q1:r^2<1:=by nlinarith
  have B:theta2R (r^2)≠0:=(theta2_pos Q Q1).ne'
  have C:theta3R (r^2)≠0:=(theta3_pos Q).ne'
  have P:sqrt r≠0:=(sqrt_pos.mpr R).ne'
  field_simp [B,C,P]
  rw [sq_sqrt R.le]
  <;>ring
#print axioms theta2_error
#print axioms theta3_error
#print axioms physical_rankOne
end AdS5CFT4.Localization.SchurGas
