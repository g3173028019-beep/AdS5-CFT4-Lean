import AdS5CFT4.Protected.AllBridgeChargeTwoException
import AdS5CFT4.Protected.QuarticOffDiagonalHessian
/-! The actual quadratic creation/annihilation oscillator in the
trace-free color coordinates. The dimension N²−1 appears from the
original projected derivative, not an abstract Fock model. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge.RadialTower
open MvPolynomial Finset
open AdS5CFT4.Protected.OneBridge
open AdS5CFT4.Protected.TraceSplit (tr lap centerDeriv)
open scoped Classical

variable {N:ℕ}

def tower(k:ℕ)(F:P N):P N:=tTrace N 2^k*F
def factor(N t i:ℕ):ℂ:=2*(i+1)*((N:ℂ)^2-1+2*t+2*i)

lemma tower_zero(F:P N):tower 0 F=F:=by simp [tower]
lemma tower_succ(k:ℕ)(F:P N):tower (k+1) F=tTrace N 2*tower k F:=by
 unfold tower
 rw [pow_succ];ring

lemma tower_center(k:ℕ)(F:P N)(H:centerDeriv F=0):centerDeriv (tower k F)=0:=by
 induction k with
 | zero=>simpa [tower_zero] using H
 | succ k ih=>rw [tower_succ,center_mul_rule,ground_tTrace,ih,zero_mul,mul_zero,zero_add]

lemma tower_degree(k:ℕ)(F:P N){t:ℕ}(H:F.IsHomogeneous t):(tower k F).IsHomogeneous (t+2*k):=by
 unfold tower
 rw [add_comm]
 exact ((homogeneous_tTrace N 2).pow k).mul H

lemma cross_euler(hN:0<N)(F:P N){t:ℕ}(H:F.IsHomogeneous t)(G:centerDeriv F=0):
 (∑i:Fin N,∑j:Fin N,pderiv (i,j) (tTrace N 2)*pderiv (j,i) F)=C (2*(t:ℂ))*F:=by
 have E:(∑i:Fin N,∑j:Fin N,X (j,i)*pderiv (j,i) F)=(t:P N)*F:=by
  have K:(∑e:Fin N×Fin N,X e*pderiv e F)=(t:P N)*F:=by simpa [nsmul_eq_mul] using H.sum_X_mul_pderiv
  rw [Fintype.sum_prod_type] at K
  rw [sum_comm]
  exact K
 have J:(∑i:Fin N,∑j:Fin N,deltaPoly j i*pderiv (j,i) F)=centerDeriv F:=by
  unfold centerDeriv
  congr 1
  ext i
  simp [deltaPoly,eq_comm]
 have Q(i j:Fin N):pderiv (i,j) (tTrace N 2)*pderiv (j,i) F=
   2*(X (j,i)*pderiv (j,i) F)-(2*C ((N:ℂ)⁻¹)*tr N 1)*(deltaPoly j i*pderiv (j,i) F):=by
   rw [true_center_trace2_derivative hN,trace_center_X]
   ring
 simp_rw [Q,sum_sub_distrib,←mul_sum]
 rw [E,J,G]
 simp [map_ofNat,map_mul] <;> ring

theorem actual_lap_raise(hN:0<N)(F:P N){t:ℕ}(H:F.IsHomogeneous t)(G:centerDeriv F=0):
 lap (tTrace N 2*F)=C (2*((N:ℂ)^2-1)+4*t)*F+tTrace N 2*lap F:=by
 rw [lap_product,cross_euler hN F H G,measured_lap_trace2_center hN]
 simp only [map_add,map_mul,map_ofNat,map_natCast]
 ring

theorem actual_tower_lower(hN:0<N)(F:P N){t:ℕ}(H:F.IsHomogeneous t)(G:centerDeriv F=0)
 (L:lap F=0)(k:ℕ):
 lap (tower (k+1) F)=C (factor N t k)*tower k F:=by
 induction k with
 | zero=>
    rw [tower_succ,tower_zero,actual_lap_raise hN F H G,L,mul_zero,add_zero]
    have E:2*((N:ℂ)^2-1)+4*t=factor N t 0:=by unfold factor;push_cast;ring
    rw [E]
 | succ k ih=>
    rw [tower_succ,actual_lap_raise hN _ (tower_degree (k+1) F H) (tower_center _ F G),ih,
      tower_succ k]
    unfold factor
    push_cast
    simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,map_natCast,map_one]
    ring

theorem actual_centered_tower_lower(hN:0<N)(F:P N){t:ℕ}(H:F.IsHomogeneous t)
 (G:centerDeriv F=0)(L:lap F=0)(k:ℕ):
 lower2 (tower (k+1) F)=C (factor N t k)*tower k F:=by
 unfold lower2
 rw [tower_center _ F G,actual_tower_lower hN F H G L]
 simp [centerDeriv]

#print axioms actual_lap_raise
#print axioms actual_centered_tower_lower
end AdS5CFT4.Protected.OneBridge.RadialTower
