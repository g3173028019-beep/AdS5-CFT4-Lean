import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
/-! Janik--Peschanski hep-th/0512162v2 Eqs.(31),(35)--(38).
x=Δ(s) v⁴, v=z/τ^(s/4). Work 0<x<1, 0<s<4.
Literal logarithmic branch and actual normalized radial coframe rates.
L=1; x is dimensionless. This is the leading asymptotic family,
not the complete finite-τ Einstein solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.JP
open Real
open scoped BigOperators
abbrev Rates:=Fin 4→ℝ
def delta(s:ℝ):ℝ:=sqrt ((3*s^2-8*s+8)/24)
def b(s:ℝ)(i:Fin 4):ℝ:= ![-2,2*s-2,2-s,2-s] i
def A(x:ℝ):ℝ:=(log (1+x)+log (1-x))/2
def m(s x:ℝ):ℝ:=(log (1+x)-log (1-x))/(4*delta s)
def profile(s x:ℝ)(i:Fin 4):ℝ:=A x+b s i*m s x
def w(s:ℝ)(i:Fin 4):ℝ:=b s i/delta s
def H(s x:ℝ)(i:Fin 4):ℝ:=(-1-x^2+w s i*x)/(1-x^2)
def DH(s x:ℝ)(i:Fin 4):ℝ:=4*x*(w s i*(1+x^2)-4*x)/(1-x^2)^2
theorem delta_pos(s:ℝ):0<delta s:=by
  unfold delta
  apply sqrt_pos.2
  nlinarith [sq_nonneg (s-4/3)]
theorem delta_square(s:ℝ):delta s^2=(3*s^2-8*s+8)/24:=by
  unfold delta
  exact sq_sqrt (by nlinarith [sq_nonneg (s-4/3)])
theorem sum_w(s:ℝ):∑i:Fin 4,w s i=0:=by
  unfold w b
  norm_num [Fin.sum_univ_succ]
  ring
theorem sum_w2(s:ℝ):∑i:Fin 4,w s i^2=48:=by
  unfold w b
  norm_num [Fin.sum_univ_succ]
  field_simp [(delta_pos s).ne']
  rw [delta_square]
  ring
theorem actual_A_jet{x:ℝ}(xp:0<x)(x1:x<1):HasDerivAt A (-x/(1-x^2)) x:=by
  unfold A
  apply (((((hasDerivAt_id' x).const_add 1).log (by linarith)).add
    (((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr x1).ne')).div_const 2).congr_deriv
  field_simp [show (1+x:ℝ)≠0 by linarith,sub_ne_zero.mpr x1.ne',show 1-x^2≠0 by nlinarith]
  <;>ring
theorem actual_m_jet{s x:ℝ}(xp:0<x)(x1:x<1):HasDerivAt (m s) (1/(2*delta s*(1-x^2))) x:=by
  unfold m
  apply (((((hasDerivAt_id' x).const_add 1).log (by linarith)).sub
    (((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr x1).ne')).div_const (4*delta s)).congr_deriv
  field_simp [(delta_pos s).ne',show (1+x:ℝ)≠0 by linarith,sub_ne_zero.mpr x1.ne',show 1-x^2≠0 by nlinarith]
  <;>ring
theorem actual_profile_jet{s x:ℝ}(xp:0<x)(x1:x<1)(i:Fin 4):
    HasDerivAt (fun y=>profile s y i) ((-x+w s i/2)/(1-x^2)) x:=by
  unfold profile
  apply ((actual_A_jet xp x1).add ((actual_m_jet xp x1).const_mul (b s i))).congr_deriv
  unfold w
  field_simp [(delta_pos s).ne',show 1-x^2≠0 by nlinarith]
/-- Coordinate one-form coframe on actual frozen leading metric:
g_ii=η_i (exp(a_i/2)/v)^2 with dx/dr=4x, r=log v. -/
def frameScale(s x:ℝ)(i:Fin 4):ℝ:=exp (profile s x i/2-log (x/delta s)/4)
theorem frameScale_pos(s x:ℝ)(i:Fin 4):0<frameScale s x i:=exp_pos _
theorem actual_frame_jet{s x:ℝ}(xp:0<x)(x1:x<1)(i:Fin 4):
    HasDerivAt (fun y=>frameScale s y i) (frameScale s x i*H s x i/(4*x)) x:=by
  have D:=(((hasDerivAt_id' x).div_const (delta s)).log (div_pos xp (delta_pos s)).ne').div_const 4
  unfold frameScale H
  apply (((actual_profile_jet xp x1 i).div_const 2).sub D).exp.congr_deriv
  simp only [Pi.sub_apply]
  have N:1-x^2≠0:=by nlinarith
  field_simp [xp.ne',(delta_pos s).ne',N]
  <;>ring
theorem actual_H_jet{s x:ℝ}(xp:0<x)(x1:x<1)(i:Fin 4):
    HasDerivAt (fun y=>H s y i) (DH s x i/(4*x)) x:=by
  unfold H DH
  have N:1-x^2≠0:=by nlinarith
  have D:=((hasDerivAt_pow 2 x).const_sub (-1)).add ((hasDerivAt_id' x).const_mul (w s i))
  have Q:=((hasDerivAt_pow 2 x).const_sub 1)
  apply (D.div Q N).congr_deriv
  norm_num
  field_simp [N,xp.ne']
  <;>ring
theorem actual_linear_constraint(s x:ℝ):
    (4-3*s)*profile s x 0+(s-4)*profile s x 1+2*s*profile s x 2=0:=by
  norm_num [profile,b]
  ring
#print axioms actual_frame_jet
#print axioms actual_H_jet
#print axioms actual_linear_constraint
end AdS5CFT4.Gauge.JP
