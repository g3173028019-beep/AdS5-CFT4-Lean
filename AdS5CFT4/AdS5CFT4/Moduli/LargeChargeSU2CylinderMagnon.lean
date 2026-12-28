import Mathlib
noncomputable section
namespace AdS5CFT4.Moduli.LargeChargeSU2Cylinder
open Real Matrix
open scoped BigOperators
abbrev M2:=Matrix (Fin 2) (Fin 2) ℝ
def D(z:ℝ):M2:= !![z,0;0,-z]
def X(x y w:ℝ):M2:= !![x,y;w,-x]
def comm (z:ℝ)(x:M2):M2:=D z*x-x*D z

theorem actual_trace(z b:ℝ):Matrix.trace (D z*D b)=2*z*b:=by
  norm_num [Matrix.trace,D,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
 
def bulk(L z b dz db:ℝ):ℝ:=Matrix.trace (D db*D dz)+Matrix.trace (D b*D z)/L^2
theorem actual_bulk(L z b dz db:ℝ):bulk L z b dz db=2*db*dz+2*b*z/L^2:=by rw [bulk,actual_trace,actual_trace]
theorem actual_kinetic_variation(L z b dz db:ℝ):HasDerivAt (bulk L z b dz) (2*dz) db:=by
  have E:(bulk L z b dz)=(fun u=>2*u*dz+2*b*z/L^2):=by funext u;rw [actual_bulk]
  rw [E]
  apply ((((hasDerivAt_id db).const_mul 2).mul_const dz).add_const (2*b*z/L^2)).congr_deriv
  ring
/-- Original endpoint insertion inside common 2 L³/gYM² prefactor. -/
def source(L lam z:ℝ):ℝ:= -lam/(2*L^3)*log (Matrix.trace (D z*D z))
theorem actual_source_variation {L z:ℝ}(hL:0<L)(hz:0<z)(lam:ℝ):
    HasDerivAt (source L lam) (-lam/(L^3*z)) z:=by
  have E:source L lam=(fun w=>-lam/(2*L^3)*log (2*w*w)):=by
    funext w;unfold source;rw [actual_trace]
  rw [E]
  have H:HasDerivAt (fun w:ℝ=>2*w*w) (4*z) z:=by
    apply (((hasDerivAt_id z).const_mul 2).mul (hasDerivAt_id z)).congr_deriv
    simp only [id_eq]
    ring
  apply ((H.log (by positivity)).const_mul (-lam/(2*L^3))).congr_deriv
  field_simp [hL.ne',hz.ne'] <;> ring

def left(L c u t:ℝ):ℝ:=c*exp ((t-u)/L)
def right(L c u t:ℝ):ℝ:=c*exp (-(t-u)/L)
theorem actual_branches(L c u t:ℝ):
    HasDerivAt (left L c u) (left L c u t/L) t ∧
    HasDerivAt (right L c u) (-right L c u t/L) t:=by
  constructor
  · apply (((((hasDerivAt_id t).sub_const u).div_const L).exp).const_mul c).congr_deriv
    unfold left;simp only [id_eq];ring
  · apply ((((((hasDerivAt_id t).sub_const u).neg).div_const L).exp).const_mul c).congr_deriv
    unfold right;simp only [id_eq,Pi.neg_apply,Pi.sub_apply];ring
/-- At t=u take smooth extensions of the true left/right branches. -/
theorem actual_jump(L c u:ℝ):
    deriv (right L c u) u-deriv (left L c u) u= -2*c/L:=by
  rw [(actual_branches L c u u).2.deriv,(actual_branches L c u u).1.deriv]
  simp [right,left] <;>ring

def productBetween(L c d t1 t2:ℝ):ℝ:=c*d*exp ((t1-t2)/L)
theorem actual_between {L c d t t1 t2:ℝ}(hL:0<L):
    left L c t2 t*right L d t1 t=productBetween L c d t1 t2:=by
  unfold left right productBetween
  calc
    _=c*d*(exp ((t-t2)/L)*exp (-(t-t1)/L)):=by ring
    _=_:=by rw [←Real.exp_add,show (t-t2)/L+(-(t-t1)/L)=(t1-t2)/L by ring]
/-- Vary z at t1: bar-z amplitude d jumps, original kinetic factor two. -/
def residual(L lam c d t1 t2:ℝ):ℝ:=
    2*(-2*d/L)+lam/(L^3*left L c t2 t1)
theorem actual_action_stationary {L c d t1 t2:ℝ}(hL:0<L)(hc:0<c)(lam:ℝ):
    residual L lam c d t1 t2=0↔productBetween L c d t1 t2=lam/(4*L^2):=by
  have U:0<left L c t2 t1:=by unfold left;positivity
  have E:residual L lam c d t1 t2=(lam-4*L^2*productBetween L c d t1 t2)/(L^3*left L c t2 t1):=by
    unfold residual productBetween left
    field_simp [hL.ne',hc.ne',Real.exp_ne_zero _] <;> ring
  rw [E,div_eq_zero_iff,or_iff_left (by positivity: L^3*left L c t2 t1≠0)]
  constructor
  · intro H;apply (eq_div_iff (by positivity:4*L^2≠0)).2;linarith
  · intro H;have H':productBetween L c d t1 t2*(4*L^2)=lam:=(eq_div_iff (by positivity)).1 H;linarith

theorem alternative_product_not_stationary {L c d t1 t2 lam:ℝ}(hL:0<L)(hc:0<c)(hlam:0<lam)
    (alternateExpression:productBetween L c d t1 t2=lam/(2*L^2)):
    residual L lam c d t1 t2≠0:=by
  intro H
  have C:=(actual_action_stationary hL hc lam).1 H
  rw [alternateExpression] at C
  field_simp [hL.ne'] at C
  linarith
#print axioms actual_source_variation
#print axioms actual_jump
#print axioms actual_action_stationary
#print axioms alternative_product_not_stationary
end AdS5CFT4.Moduli.LargeChargeSU2Cylinder
