import AdS5CFT4.Gauge.RNHelicalExteriorMatrix
/-! Exact all signed finite k≠0 mode-branch positivity in the
sufficient physical interval q²≤1 (positive temperature).
Full helicity-one stability for 1<q²<2 is not inferred from the
earlier independent extremal AdS2 BF calculation. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelicalExterior
open Real Complex Set
def discr(q k:ℝ):ℝ:=(A q k)^2+4*(b q k)^2
def lamplus(q k:ℝ):ℝ:=(A q k+Real.sqrt (discr q k))/2
def lamminus(q k:ℝ):ℝ:=(A q k-Real.sqrt (discr q k))/2
theorem b_sq(q k:ℝ):(b q k)^2=12*q^2*k^2:=by
  unfold b
  have S:=Real.sq_sqrt (by norm_num:(0:ℝ)≤3)
  linear_combination 4*q^2*k^2*S
theorem discr_nn(q k:ℝ):0≤discr q k:=by unfold discr;positivity
theorem lamsum(q k:ℝ):lamplus q k+lamminus q k=A q k:=by unfold lamplus lamminus;ring
theorem lamprod(q k:ℝ):lamplus q k*lamminus q k= -(b q k)^2:=by
  have E:=Real.sq_sqrt (discr_nn q k)
  unfold discr at E
  unfold lamplus lamminus discr
  linear_combination -E/4
theorem lamroot_plus(q k:ℝ):(lamplus q k)^2-A q k*lamplus q k-(b q k)^2=0:=by
  have E:=lamprod q k
  have F:=lamsum q k
  linear_combination -E+lamplus q k*F
theorem lamroot_minus(q k:ℝ):(lamminus q k)^2-A q k*lamminus q k-(b q k)^2=0:=by
  have E:=lamprod q k
  have F:=lamsum q k
  linear_combination -E+lamminus q k*F
theorem lamgap{q k:ℝ}(hq:q≠0)(hk:k≠0):lamplus q k-lamminus q k>0:=by
  have bb:b q k≠0:=by
    unfold b
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Real.sqrt_ne_zero'.mpr (by norm_num))) hq) hk
  have N:0<discr q k:=by unfold discr;positivity
  unfold lamplus lamminus
  linarith only [Real.sqrt_pos.mpr N]
theorem shifted_det(q k u:ℝ):
    k^2*(k^2+u^2*A q k)-u^4*(b q k)^2=
      k^2*((k-2*q*u^2)^2+8*u^2*(1-q^2+2*q^2*(1-u^2))) :=by
  rw [b_sq];unfold A;ring
theorem shifted_det_pos{q k u:ℝ}(hA:q^2≤1)(hk:k≠0)(hu:u∈exterior):
    0<k^2*(k^2+u^2*A q k)-u^4*(b q k)^2:=by
  have U:u^2<1:=pow_lt_one₀ hu.1.le hu.2 (by norm_num)
  have Q:0<1-q^2+2*q^2*(1-u^2):=by
    by_cases N:q=0
    · simp [N]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hA)
        (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero N)) (sub_pos.mpr U))
  rw [shifted_det]
  exact mul_pos (sq_pos_of_ne_zero hk) (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hu.1)) Q))
theorem lampot_product(q k u:ℝ):
    (k^2+u^2*lamplus q k)*(k^2+u^2*lamminus q k)=
    k^2*(k^2+u^2*A q k)-u^4*(b q k)^2:=by
  have S:=lamsum q k
  have P:=lamprod q k
  linear_combination k^2*u^2*S+u^4*P
theorem lampot_trace(q k u:ℝ):
    (k^2+u^2*lamplus q k)+(k^2+u^2*lamminus q k)=2*k^2+u^2*A q k:=by
  linear_combination u^2*lamsum q k
theorem branch_positive{q k u:ℝ}(hA:q^2≤1)(hk:k≠0)(hu:u∈exterior):
    0<k^2+u^2*lamplus q k ∧ 0<k^2+u^2*lamminus q k:=by
  have Det:=shifted_det_pos hA hk hu
  have k2:=sq_pos_of_ne_zero hk
  have diag:0<k^2+u^2*A q k:=by
    have M:0≤u^4*(b q k)^2:=by positivity
    have N:0<k^2*(k^2+u^2*A q k):=by linarith only [Det,M]
    exact (mul_pos_iff_of_pos_left k2).mp N
  have Trace:0<(k^2+u^2*lamplus q k)+(k^2+u^2*lamminus q k):=by rw [lampot_trace];linarith
  have Prod:0<(k^2+u^2*lamplus q k)*(k^2+u^2*lamminus q k):=by rw [lampot_product];exact Det
  rcases mul_pos_iff.mp Prod with H|H
  · exact H
  · exfalso;linarith [H.1,H.2]
def diagonal(q k c u:ℝ)(s U DU DDU:ℂ):ℂ:=
  base q k u s U DU DDU-(u^2*c:ℝ)*U
theorem left_eigen(q k c u:ℝ)(hc:c^2-A q k*c-(b q k)^2=0)
    (s X DX DDX Y DY DDY:ℂ):
    diagonal q k c u s ((c:ℝ)*X+(b q k:ℝ)*Y)
      ((c:ℝ)*DX+(b q k:ℝ)*DY) ((c:ℝ)*DDX+(b q k:ℝ)*DDY)
      = (c:ℝ)*smfirst q k u s X DX DDX Y+(b q k:ℝ)*smsecond q k u s X Y DY DDY :=by
  have E:((c^2-A q k*c-(b q k)^2:ℝ):ℂ)=0:=by exact_mod_cast hc
  unfold diagonal smfirst smsecond base
  push_cast at *
  linear_combination -(u:ℂ)^2*X*E
#print axioms shifted_det_pos
#print axioms branch_positive
#print axioms left_eigen
end AdS5CFT4.Gauge.RNHelicalExterior
