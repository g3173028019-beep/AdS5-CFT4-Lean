import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! Finite radial probe D3 in the original black-D3 near-throat
background. Time and a spatial worldvolume coordinate have metric
−r²f/L², r²/L², while g_rr=L²/(r²f). The local electric DBI
determinant and the independent static F1 optical metric are measured,
including the redshift at the actual finite radius, not at infinity. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalSchwinger
open Real Matrix MeasureTheory
open scoped Interval

structure Params where
  L : ℝ
  T : ℝ
  H : ℝ
  R : ℝ
  Lp : 0<L
  Tp : 0<T
  Hp : 0<H
  HR : H<R
variable (P:Params)
def b(r:ℝ):ℝ:=r^2/P.L^2
def f(r:ℝ):ℝ:=1-P.H^4/r^4
def A(r:ℝ):ℝ:=sqrt (r^4-P.H^4)
def opt(r:ℝ):ℝ:=A P r/P.L^2
def critical:ℝ:=P.T*opt P P.R
theorem radius_pos{r:ℝ}(h:P.H<r):0<r:=lt_trans P.Hp h
theorem Apos{r:ℝ}(h:P.H<r):0<A P r:=by
  have E:P.H^4<r^4:=(pow_lt_pow_left₀ h P.Hp.le (by decide:4≠0))
  unfold A
  exact sqrt_pos.mpr (sub_pos.mpr E)
theorem optPos{r:ℝ}(h:P.H<r):0<opt P r:=by unfold opt;positivity [Apos P h,P.Lp]
theorem fsquare{r:ℝ}(h:P.H<r):b P r^2*f P r=opt P r^2:=by
  have rp:=radius_pos P h
  unfold b f opt A
  rw [div_pow,div_pow,sq_sqrt (sub_nonneg.mpr ((pow_lt_pow_left₀ h P.Hp.le (by decide:4≠0)).le))]
  field_simp [rp.ne',P.Lp.ne'] <;>ring
theorem fPos{r:ℝ}(h:P.H<r):0<f P r:=by
  have bP:0<b P r^2:=by unfold b;positivity [radius_pos P h,P.Lp]
  exact (mul_pos_iff_of_pos_left bP).mp (by rw [fsquare P h];positivity [optPos P h])

def electric(E:ℝ):Matrix (Fin 2⊕Fin 2) (Fin 2⊕Fin 2) ℝ:=
  Matrix.fromBlocks !![-b P P.R*f P P.R,E/P.T;-E/P.T,b P P.R] 0 0
    !![b P P.R,0;0,b P P.R]

theorem DBI_det(E:ℝ):
    -(electric P E).det=(b P P.R)^2*((opt P P.R)^2-(E/P.T)^2):=by
  unfold electric
  rw [det_fromBlocks_zero₂₁,det_fin_two_of,det_fin_two_of]
  have F:=fsquare P P.HR
  linear_combination (b P P.R)^2*F

theorem actual_DBI_threshold{E:ℝ}(E0:0≤E):
    0≤ -(electric P E).det ↔ E≤critical P:=by
  rw [DBI_det,mul_nonneg_iff_of_pos_left (by unfold b;positivity [radius_pos P P.HR,P.Lp]),sub_nonneg,
    sq_le_sq₀ (div_nonneg E0 P.Tp.le) (optPos P P.HR).le]
  unfold critical
  rw [mul_comm]
  exact div_le_iff₀ P.Tp

def staticMetric(r:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=!![-b P r*f P r,0,0;0,b P r,0;0,0,1/(b P r*f P r)]
def tangent(x' r':ℝ):Matrix (Fin 2) (Fin 3) ℝ:=!![1,0,0;0,x',r']
def induced(r x' r':ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  tangent x' r' * staticMetric P r * (tangent x' r')ᵀ
def speed(r x' r':ℝ):ℝ:=sqrt (-(induced P r x' r').det)

theorem actual_gram{r:ℝ}(h:P.H<r)(x' r':ℝ):
    -(induced P r x' r').det=opt P r^2*x'^2+r'^2:=by
  have bp:0<b P r:=by unfold b;positivity [P.Lp,radius_pos P h]
  have fp:=fPos P h
  have E:induced P r x' r'=!![-b P r*f P r,0;0,b P r*x'^2+r'^2/(b P r*f P r)]:=by
    ext i j
    fin_cases i <;>fin_cases j <;>norm_num [induced,tangent,staticMetric,Matrix.mul_apply,Fin.sum_univ_three,diagonal] <;>ring
  rw [E,det_fin_two_of,←fsquare P h]
  field_simp [bp.ne',fp.ne'] <;>ring

theorem actual_speed{r:ℝ}(h:P.H<r)(x' r':ℝ):
    speed P r x' r'=sqrt (opt P r^2*x'^2+r'^2):=by rw [speed,actual_gram P h]

theorem straight_actual{r:ℝ}(h:P.H<r):speed P r 0 1=1:=by
  rw [actual_speed P h]
  norm_num

def isolatedMass:ℝ:=P.T*(∫r in P.H..P.R,speed P r 0 1)

theorem mass_at_temperature:
    isolatedMass P=P.T*(P.R-P.H):=by
  unfold isolatedMass
  have E:(∫r in P.H..P.R,speed P r 0 1)=∫r in P.H..P.R,(1:ℝ):=by
    simp only [intervalIntegral.integral_of_le P.HR.le,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r R
    exact straight_actual P R.1
  rw [E,intervalIntegral.integral_const]
  simp

#print axioms actual_DBI_threshold
#print axioms actual_gram
#print axioms mass_at_temperature
end AdS5CFT4.Moduli.ThermalSchwinger
