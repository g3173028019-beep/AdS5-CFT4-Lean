import AdS5CFT4.Moduli.CoulombTenWard
/-! Actual massive longitudinal external polarization and the
parallel internal eaten scalar. Their ten-label difference is
a full gauge-direction insertion plus a controlled residual.
No high-energy approximation in the vector identity. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal
open Gauge ScalarPhoton Real Finset
open scoped BigOperators

def massiveP(E k:ℝ):V4:=![E,0,0,k]
def longPol(m E k:ℝ):V4:=![k/m,0,0,E/m]
def embeddingLong(m E k:ℝ):Cov10:=Sum.elim (lower (longPol m E k)) (fun _=>0)
def goldAxis {N:ℕ}(x:Positions N)(a b:Fin N)(m:ℝ):Cov10:=
    Sum.elim (fun _=>0) (fun I=> -(displacement x a b I)/m)
def residualNull:Cov10:=Sum.elim ![1,0,0,1] (fun _=>0)
def residualScale(m E k:ℝ):ℝ:=(E-k)/m

theorem actual_massive_shell {m E k:ℝ}(shell:E^2-k^2=m^2):
    mdot (massiveP E k) (massiveP E k)= -m^2:=by
  norm_num [mdot,massiveP,eta,Fin.sum_univ_four]
  nlinarith

theorem exact_longitudinal_polarization {m E k:ℝ}(mp:0<m)(shell:E^2-k^2=m^2):
    mdot (massiveP E k) (longPol m E k)=0 ∧ mdot (longPol m E k) (longPol m E k)=1:=by
  constructor
  · norm_num [mdot,massiveP,longPol,eta,Fin.sum_univ_four]
    ring
  · norm_num [mdot,longPol,eta,Fin.sum_univ_four]
    field_simp [mp.ne']
    nlinarith

theorem actual_longitudinal_physical {m E k:ℝ}(mp:0<m)(shell:E^2-k^2=m^2):
    inverseKinetic m (massiveP E k) (longPol m E k)=0:=
  (actual_on_shell_kernel mp (actual_massive_shell shell) _).mpr
    (exact_longitudinal_polarization mp shell).1

theorem exact_long_gold_decomposition {N:ℕ}(x:Positions N)(a b:Fin N)(m E k:ℝ):
    embeddingLong m E k=(1/m) • fullMomentum x a b (massiveP E k)-
      goldAxis x a b m+residualScale m E k • residualNull:=by
  ext i
  cases i with
  | inl μ =>
    fin_cases μ <;>norm_num [embeddingLong,fullMomentum,massiveP,longPol,lower,eta,goldAxis,residualNull,
      residualScale,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;>ring
  | inr I =>
    simp [embeddingLong,fullMomentum,goldAxis,residualNull,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul]
    ring

theorem residual_scale_exact {m E k:ℝ}(mp:0<m)(Ep:0<E)(kp:0≤k)(shell:E^2-k^2=m^2):
    residualScale m E k=m/(E+k):=by
  unfold residualScale
  field_simp [mp.ne',(add_pos_of_pos_of_nonneg Ep kp).ne']
  nlinarith

theorem residual_scale_bound {m E k:ℝ}(mp:0<m)(Ep:0<E)(kp:0≤k)(shell:E^2-k^2=m^2):
    0≤residualScale m E k ∧ residualScale m E k≤m/E:=by
  rw [residual_scale_exact mp Ep kp shell]
  refine ⟨by positivity,?_⟩
  exact div_le_div_of_nonneg_left mp.le Ep (le_add_of_nonneg_right kp)

theorem actual_four_root_cons {N:ℕ}(x:Positions N)(a b c d:Fin N)(p q r s:V4)
    (cons:p+q+r+s=0):
    fullMomentum x a b p+fullMomentum x b c q+fullMomentum x c d r+fullMomentum x d a s=0:=by
  ext i
  cases i with
  | inl μ =>
    have H:=congrFun cons μ
    simp only [Pi.add_apply,Pi.zero_apply] at H
    simp [fullMomentum,lower]
    linear_combination eta μ*H
  | inr I =>
    simp only [fullMomentum,Pi.add_apply,Pi.zero_apply,Sum.elim_inr,displacement]
    ring

#print axioms actual_longitudinal_physical
#print axioms exact_long_gold_decomposition
#print axioms residual_scale_bound
#print axioms actual_four_root_cons
end AdS5CFT4.Moduli.CoulombLongitudinal
