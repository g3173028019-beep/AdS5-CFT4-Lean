import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
/-! Spacelike noncommutative D3 background (Maldacena--Russo,
hep-th/9908134v3 Eq. (2.7), (3.1)), in their rescaled x coordinates.
K=α'R², β=a², z=K u² and γ=β/K. The two Buscher T-duality rules
are physical inputs; all torus metric, coordinate shift, B and dilaton
entries are reconstructed here rather than postulating the MR deformation.
Only the classical NS sector is claimed in this leaf. -/
noncomputable section
namespace AdS5CFT4.Gauge.NCD3
open Real Matrix
abbrev M2:=Matrix (Fin 2) (Fin 2) ℝ
def flatPlane(z:ℝ):M2:=!![z,0;0,z]
def firstDual(z:ℝ):M2:=!![z,0;0,1/z]
def shift(γ:ℝ):M2:=!![1,γ;0,1]
def shifted(z γ:ℝ):M2:=(shift γ)ᵀ*firstDual z*shift γ
def buscherMetric(G:M2):M2:=
  !![G 0 0-(G 0 1)^2/G 1 1,0;0,1/G 1 1]
def buscherB(G:M2):M2:=!![0,G 0 1/G 1 1;-G 0 1/G 1 1,0]
def hfun(β u:ℝ):ℝ:=1/(1+β^2*u^4)
def closedPlane(K β u:ℝ):M2:=flatPlane (K*u^2*hfun β u)
def nsB(K β u:ℝ):M2:=!![0,K*β*u^4*hfun β u;-K*β*u^4*hfun β u,0]
def closedgs(gs β u:ℝ):ℝ:=gs*sqrt (hfun β u)
theorem hpos(β u:ℝ):0<hfun β u:=by unfold hfun;positivity
theorem h_identity(β u:ℝ):hfun β u*(1+β^2*u^4)=1:=by
  unfold hfun;field_simp [show (1+β^2*u^4:ℝ)≠0 by positivity]
theorem shifted_actual(z γ:ℝ):
    shifted z γ=!![z,z*γ;z*γ,1/z+z*γ^2]:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [shifted,shift,firstDual,Matrix.mul_apply,Fin.sum_univ_two] <;>ring
theorem original_tsT {K u:ℝ}(kp:0<K)(up:0<u)(β:ℝ):
    buscherMetric (shifted (K*u^2) (β/K))=closedPlane K β u ∧
    buscherB (shifted (K*u^2) (β/K))=nsB K β u:=by
  have z:0<K*u^2:=by positivity
  have A:0<1/(K*u^2)+K*u^2*(β/K)^2:=by positivity
  have B:0<1+β^2*u^4:=by positivity
  rw [shifted_actual]
  constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
    norm_num [buscherMetric,buscherB,closedPlane,flatPlane,nsB,hfun] <;>
    field_simp [kp.ne',up.ne',z.ne',A.ne',B.ne'] <;>ring
theorem original_dilaton {K u:ℝ}(kp:0<K)(up:0<u)(β gs:ℝ)(gp:0<gs):
    gs/sqrt (K*u^2)/sqrt (shifted (K*u^2) (β/K) 1 1)=closedgs gs β u:=by
  have A:0<1/(K*u^2)+K*u^2*(β/K)^2:=by positivity
  rw [shifted_actual]
  change gs/sqrt (K*u^2)/sqrt (1/(K*u^2)+K*u^2*(β/K)^2)=closedgs gs β u
  have z:0<K*u^2:=by positivity
  have Z:K*u^2*(1/(K*u^2)+K*u^2*(β/K)^2)=1+β^2*u^4:=by
    field_simp [kp.ne',up.ne'] <;>ring
  unfold closedgs hfun
  rw [div_div,←sqrt_mul z.le,Z,sqrt_div (by norm_num),sqrt_one,div_eq_mul_inv,one_div]
theorem deformation_reversible {K u:ℝ}(kp:0<K)(up:0<u):
    closedPlane K 0 u=flatPlane (K*u^2) ∧ nsB K 0 u=0 ∧ ∀gs,closedgs gs 0 u=gs:=by
  simp [closedPlane,nsB,hfun,closedgs]
  ext i j;fin_cases i <;>fin_cases j <;>norm_num
#print axioms original_tsT
#print axioms original_dilaton
end AdS5CFT4.Gauge.NCD3
