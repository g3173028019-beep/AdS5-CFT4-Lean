import AdS5CFT4.Localization.PilchWarnerRadial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # Selected straight F1 worldsheet on the PW infrared mass flow
Physical background input: Buchel--Russo--Zarembo, arXiv:1301.1597,
eqs. (3.4)--(3.8), on the internal θ=π/2, φ=0 locus, with
the external metric in Einstein frame, e^(−φ)=c. Set L=1,
keep physical mass M>0 explicit. The pullback of the two-form
is zero. The following actually constructs the induced two
metric and dilaton weight and proves cancellation of p(c).
This is not an assumption about generic surfaces elsewhere on S⁵.
-/
open Real Matrix
noncomputable section
namespace AdS5CFT4.Localization.PilchWarnerString
open PilchWarnerRadial

def gap(c:ℝ):ℝ:=c^2-1
def ext(M c:ℝ):ℝ:=sqrt c*p c*M^2/gap c
def rad(c:ℝ):ℝ:=sqrt c/(p c*gap c^2)
def phi(c:ℝ):ℝ:= -log c
def metric(M c:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  Matrix.diagonal ![ext M c,ext M c,rad c]
def tangents(v:ℝ):Matrix (Fin 3) (Fin 2) ℝ:=
  !![1,0;0,v;0,1]
def induced(M c v:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  (tangents v)ᵀ*metric M c*tangents v
def physical(M c v:ℝ):ℝ:=exp (phi c/2)*sqrt (induced M c v).det
def straight(M c:ℝ):ℝ:=M/(gap c*sqrt (gap c))

theorem gap_pos {c:ℝ}(C:1<c):0<gap c:=by
  unfold gap
  nlinarith only [sq_nonneg (c-1),C]

theorem ext_pos {M c:ℝ}(H:0<M)(C:1<c):0<ext M c:=by
  unfold ext
  exact div_pos (mul_pos (mul_pos (sqrt_pos.2 (by linarith)) (positive C)) (sq_pos_of_pos H)) (gap_pos C)

theorem rad_pos {c:ℝ}(C:1<c):0<rad c:=by
  unfold rad
  exact div_pos (sqrt_pos.2 (by linarith)) (mul_pos (positive C) (sq_pos_of_pos (gap_pos C)))

theorem gram(M c v:ℝ):induced M c v=!![ext M c,0;0,rad c+ext M c*v^2]:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [induced,tangents,metric,Matrix.mul_apply,Fin.sum_univ_succ,pow_two] <;>ring

theorem determinant(M c v:ℝ):
    (induced M c v).det=ext M c*(rad c+ext M c*v^2):=by
  rw [gram,Matrix.det_fin_two]
  simp

theorem dilaton_square {c:ℝ}(C:1<c):exp (phi c/2)^2=1/c:=by
  unfold phi
  rw [pow_two,←exp_add,show -log c/2+-log c/2 = -log c by ring,exp_neg,exp_log (by linarith :0<c)]
  simp [one_div]

theorem straight_density {M c:ℝ}(H:0<M)(C:1<c):
    physical M c 0=straight M c:=by
  have G:=gap_pos C
  have P:=positive C
  have S:0<sqrt (gap c):=sqrt_pos.2 G
  have E:=ext_pos H C
  have R:=rad_pos C
  unfold physical straight
  rw [determinant]
  simp only [zero_pow (by decide:2≠0),mul_zero,add_zero]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,dilaton_square C,sq_sqrt (mul_pos E R).le,div_pow,mul_pow,sq_sqrt G.le]
  unfold ext rad
  field_simp [G.ne',P.ne',show c≠0 by linarith] <;> rw [sq_sqrt (by linarith :0≤c)] <;>ring

theorem invariant_graph_minimal {M c:ℝ}(H:0<M)(C:1<c)(v:ℝ):
    straight M c≤physical M c v:=by
  rw [←straight_density H C]
  unfold physical
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply sqrt_le_sqrt
  rw [determinant,determinant]
  simp only [zero_pow (by decide:2≠0),mul_zero,add_zero]
  apply mul_le_mul_of_nonneg_left _ (ext_pos H C).le
  exact le_add_of_nonneg_right (mul_nonneg (ext_pos H C).le (sq_nonneg v))

#print axioms gram
#print axioms straight_density
#print axioms invariant_graph_minimal
end AdS5CFT4.Localization.PilchWarnerString
