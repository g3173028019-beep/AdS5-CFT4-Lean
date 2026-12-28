import AdS5CFT4.SUSY.HooftLineDisplacementInvRadius
/-! Selected regular affine transverse jet of the scalar
fluctuation. The cross term in Φ² is exactly b(A+S·x)/r.
Using the true Cartesian derivatives, compute the complete
improvement flux on the physical radius sphere before
integration. The constant term is odd; the gradient term
is proportional to δ−3nn, so vanishes under the measured
sphere average, not pointwise. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.HooftLine
open BoundaryFree (norm3)
def radPoint(r:ℝ)(N:Fin 3→ℝ)(i:Fin 3):ℝ:=r*N i
lemma actual_radius_point {r:ℝ}(h:0<r)(N:Fin 3→ℝ)(hn:dot3 N N=1):
 radius (radPoint r N)=r:=by
 have E:norm3 (radPoint r N)=r^2*dot3 N N:=by
  unfold norm3 dot3 radPoint;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
 rw [radius,E,hn,mul_one,Real.sqrt_sq h.le]
lemma affine_point(A r:ℝ)(S N:Fin 3→ℝ):affine A S (radPoint r N)=A+r*dot3 N S:=by
 unfold affine dot3 radPoint
 rw [Finset.mul_sum]
 congr 1;apply Finset.sum_congr rfl;intro i _;ring
lemma improve_H_read(b A r:ℝ)(hr:0<r)(N S:Fin 3→ℝ)(hn:dot3 N N=1)(i j:Fin 3):
 improveHess b A S (radPoint r N) i j=
 b*(-S i*N j/r^2-S j*N i/r^2+
   (A+r*dot3 N S)*(-kr3 i j+3*N i*N j)/r^3):=by
 unfold improveHess invGrad invHess
 rw [actual_radius_point hr N hn,affine_point]
 unfold radPoint
 field_simp [hr.ne'];ring
def improveNormal(b A r:ℝ)(N S:Fin 3→ℝ)(i:Fin 3):ℝ:=
 r^2*∑j:Fin 3,N j*(kr3 i j*(∑k:Fin 3,improveHess b A S (radPoint r N) k k)-
  improveHess b A S (radPoint r N) i j)
theorem actual_improve_normal(b A r:ℝ)(hr:0<r)(N S:Fin 3→ℝ)(hn:dot3 N N=1)(i:Fin 3):
 improveNormal b A r N S i=b*(S i-3*N i*dot3 N S-2*A/r*N i):=by
 unfold improveNormal
 simp_rw [improve_H_read b A r hr N S hn]
 unfold dot3 at hn ⊢
 fin_cases i <;>simp [kr3,Fin.sum_univ_three] at hn ⊢
 all_goals field_simp [hr.ne']
 all_goals ring_nf at hn ⊢
 · linear_combination b*r*S 0*hn
 · linear_combination b*r*S 1*hn
 · linear_combination b*r*S 2*hn
#print axioms actual_radius_point
#print axioms actual_improve_normal
end AdS5CFT4.SUSY.HooftLine
