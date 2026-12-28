import AdS5CFT4.Perturbative.KonishiSOvShiftedGeometry

/-! Literal spin-two Konishi bottom integrand of Ekhammar–Georgoudis–
Gromov, arXiv:2611.21843v1 Eq.(7), with zero-based m,n indices:
powers p+2m and p+2n+1 and the actual four signed Q-bilinears.
A polynomial bound on the shifted physical Q-functions is an
explicit input, not a claim of solving their nonlinear gluing. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Real Complex
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

abbrev ShiftedQ:=ℕ→Fin 4→ℝ→ℂ
def qBilinear(Q T:ShiftedQ)(a:ℕ)(u:ℝ):ℂ:=
  Q a 3 u*T a 0 u+Q a 1 u*T a 2 u-Q a 0 u*T a 3 u-Q a 2 u*T a 1 u

def momentWeight(g:ℝ)(p m n a:ℕ)(u:ℝ):ℂ:=
  ((shiftedPlus g a u)⁻¹)^(p+2*m)*
  ((shiftedMinus g a u)⁻¹)^(p+2*n+1)*
  (shiftedPlus g a u-(shiftedPlus g a u)⁻¹)⁻¹*
  (shiftedMinus g a u-(shiftedMinus g a u)⁻¹)⁻¹
def rawMomentKernel(Q T:ShiftedQ)(g:ℝ)(p m n a:ℕ)(u:ℝ):ℂ:=
  momentWeight g p m n a u*qBilinear Q T a u

def invRho(g:ℝ):ℝ:=(shiftFloor g)⁻¹

theorem inverseRho_pos{g:ℝ}(G:0<g):0< invRho g:=by unfold invRho shiftFloor;positivity
theorem inverseRho_lt_one{g:ℝ}(G:0<g):invRho g<1:=by
  unfold invRho shiftFloor
  apply (inv_lt_one₀ (by positivity)).mpr
  have H:0<1/(4*g):=by positivity
  linarith

theorem actual_radius_inv_bound{g:ℝ}(G:0<g){a:ℕ}(A:0<a)(u:ℝ):
    (shiftedRadius g a u)⁻¹ ≤ invRho g:=by
  unfold invRho
  exact inv_anti₀ (by unfold shiftFloor;positivity) (shifted_floor_bound G A u)

theorem actual_denominator_inv_bound{g:ℝ}(G:0<g){a:ℕ}(A:0<a)(u:ℝ):
    ‖(shiftedPlus g a u-(shiftedPlus g a u)⁻¹)⁻¹‖≤2*g ∧
      ‖(shiftedMinus g a u-(shiftedMinus g a u)⁻¹)⁻¹‖≤2*g:=by
  have N:0<(a:ℝ)/(2*g):=by have A0:0<(a:ℝ):=Nat.cast_pos.mpr A;positivity
  have H:=shifted_denominator_lower G A u
  have R:=inv_anti₀ N H
  rw [←norm_inv,inv_div] at R
  have A1:1≤(a:ℝ):=by exact_mod_cast (show 1≤a by omega)
  have B:2*g/(a:ℝ)≤2*g:=div_le_self (by positivity) A1
  refine ⟨R.trans B,?_⟩
  have E:(shiftedMinus g a u-(shiftedMinus g a u)⁻¹)⁻¹=
    conj ((shiftedPlus g a u-(shiftedPlus g a u)⁻¹)⁻¹):=by
    simp only [shiftedMinus,map_inv₀,map_sub]
  rw [E,Complex.norm_conj]
  exact R.trans B

theorem actual_weight_norm_bound{g:ℝ}(G:0<g)(p m n:ℕ){a:ℕ}(A:0<a)(u:ℝ):
    ‖momentWeight g p m n a u‖≤(shiftedRadius g a u)⁻¹^(2*p+2*m+2*n+1)*(2*g)^2:=by
  have D:=actual_denominator_inv_bound G A u
  unfold momentWeight
  rw [norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,norm_inv,norm_inv,(shifted_minus_spec G A u).1]
  change ((shiftedRadius g a u)⁻¹)^(p+2*m)*((shiftedRadius g a u)⁻¹)^(p+2*n+1)*_ * _≤_
  rw [←pow_add]
  rw [show p+2*m+(p+2*n+1)=2*p+2*m+2*n+1 by omega]
  have RR:0≤(shiftedRadius g a u)⁻¹:=inv_nonneg.mpr (norm_nonneg _)
  have T:=mul_le_mul (mul_le_mul_of_nonneg_left D.1
    (pow_nonneg RR (2*p+2*m+2*n+1))) D.2 (norm_nonneg _) (mul_nonneg (pow_nonneg RR _) (by positivity))
  exact T.trans_eq (by ring)

def radiusGrowthCap(g:ℝ):ℝ:=1+6*g
def radiusIntegralCap(g:ℝ):ℝ:=16*g^2*(1+4*g^2)

theorem shifted_total_growth{g:ℝ}(G:0<g){a:ℕ}(A:0<a)(u:ℝ):
    1+|u|+(a:ℝ)≤radiusGrowthCap g*shiftedRadius g a u:=by
  have H:=shifted_norm_growth G A u
  have R:1<shiftedRadius g a u:=(shifted_spec G A u).1
  unfold radiusGrowthCap
  linarith [H.1,H.2]

theorem shifted_integral_rational_bound{g:ℝ}(G:0<g){a:ℕ}(A:0<a)(u:ℝ):
    (shiftedRadius g a u)⁻¹^4≤radiusIntegralCap g/((a:ℝ)^2*(1+u^2)):=by
  let r:=shiftedRadius g a u
  have R:1<r:=(shifted_spec G A u).1
  have R0:0<r:=by linarith
  have A0:0<(a:ℝ):=Nat.cast_pos.mpr A
  have H:=shifted_norm_growth G A u
  change |u|≤2*g*r ∧ (a:ℝ)≤4*g*r at H
  have U:u^2≤(2*g*r)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) H.1 _
  have V:(a:ℝ)^2≤(4*g*r)^2:=pow_le_pow_left₀ A0.le H.2 _
  have W:1+u^2≤(1+4*g^2)*r^2:=by nlinarith [mul_nonneg (show 0≤r^2-1 by nlinarith) (sq_nonneg g)]
  have P:=mul_le_mul V W (by positivity) (by positivity)
  unfold radiusIntegralCap
  change r⁻¹^4≤16*g^2*(1+4*g^2)/((a:ℝ)^2*(1+u^2))
  rw [inv_pow]
  apply (le_div_iff₀ (show 0<(a:ℝ)^2*(1+u^2) by positivity)).mpr
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ (pow_pos R0 _)).mpr (P.trans_eq (by ring))

def momentCap(g C:ℝ)(d:ℕ):ℝ:=(2*g)^2*C*(radiusGrowthCap g)^d*radiusIntegralCap g

theorem actual_raw_moment_envelope(Q T:ShiftedQ){g C:ℝ}(G:0<g)(C0:0≤C)(d p m n:ℕ)
    (H:d+4≤m+n)
    {a:ℕ}(A:0<a)(u:ℝ)
    (P:‖qBilinear Q T a u‖≤C*(1+|u|+(a:ℝ))^d):
    ‖rawMomentKernel Q T g p m n a u‖≤
      momentCap g C d*(invRho g)^(m+n)/((a:ℝ)^2*(1+u^2)):=by
  let r:=shiftedRadius g a u
  let k:=2*p+2*m+2*n+1
  let L:=m+n
  have R:1<r:=(shifted_spec G A u).1
  have R0:0<r:=by linarith
  have S:0<r⁻¹:=inv_pos.mpr R0
  have S1:r⁻¹ ≤1:=inv_le_one_of_one_le₀ R.le
  have Hk:d+L+4≤k:=by unfold k L;omega
  have Bk:r⁻¹^k≤r⁻¹^(d+L+4):=pow_le_pow_of_le_one S.le S1 Hk
  have B:=actual_weight_norm_bound G p m n A u
  have C1:=pow_le_pow_left₀ (show 0≤1+|u|+(a:ℝ) by positivity) (shifted_total_growth G A u) d
  have D:‖qBilinear Q T a u‖≤C*(radiusGrowthCap g*r)^d:=P.trans (mul_le_mul_of_nonneg_left C1 C0)
  have E:r⁻¹^(d+L+4)*r^d=r⁻¹^L*r⁻¹^4:=by
    rw [pow_add,pow_add,inv_pow]
    field_simp [pow_ne_zero _ R0.ne'] <;>ring
  unfold rawMomentKernel
  rw [norm_mul]
  calc
    _≤(r⁻¹^k*(2*g)^2)*(C*(radiusGrowthCap g*r)^d):=
      mul_le_mul B D (norm_nonneg _) (by positivity)
    _≤(r⁻¹^(d+L+4)*(2*g)^2)*(C*(radiusGrowthCap g*r)^d):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Bk (sq_nonneg _)) (by positivity [show 0≤radiusGrowthCap g by unfold radiusGrowthCap;positivity])
    _=(2*g)^2*C*(radiusGrowthCap g)^d*(r⁻¹^L*r⁻¹^4):=by rw [mul_pow,←E];ring
    _≤(2*g)^2*C*(radiusGrowthCap g)^d*((invRho g)^L*(radiusIntegralCap g/((a:ℝ)^2*(1+u^2)))):=by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul (pow_le_pow_left₀ S.le (actual_radius_inv_bound G A u) L)
          (shifted_integral_rational_bound G A u) (pow_nonneg S.le _) (pow_nonneg (inverseRho_pos G).le _)
      · positivity [show 0≤radiusGrowthCap g by unfold radiusGrowthCap;positivity]
    _=_:=by unfold momentCap L;ring

#print axioms actual_raw_moment_envelope
end AdS5CFT4.Perturbative.KonishiSOv
