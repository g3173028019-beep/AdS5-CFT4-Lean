import AdS5CFT4.Moduli.RGWallNEC
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Actual static RT strip graph in warp-value radial coordinate a=A(u).
P(a)=du/da>0 is the radial lapse, not a new field equation. The
original induced Gram determines the cyclic x momentum and the
selected turning-branch slope. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.StripC
open Real Matrix
open scoped Matrix

def warpMetric(a P:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  Matrix.diagonal ![-exp (2*a),exp (2*a),exp (2*a),exp (2*a),P^2]
def graphTangent(p:ℝ):Matrix (Fin 3) (Fin 5) ℝ:=
  !![0,p,0,0,1;0,0,1,0,0;0,0,0,1,0]
def gram(a P p:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  graphTangent p*warpMetric a P*(graphTangent p)ᵀ
def density(a P p:ℝ):ℝ:=sqrt (gram a P p).det
theorem gram_exact(a P p:ℝ):
    gram a P p=Matrix.diagonal ![P^2+exp (2*a)*p^2,exp (2*a),exp (2*a)]:=by
  ext i j
  unfold gram warpMetric
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  fin_cases i <;>fin_cases j <;>norm_num [graphTangent,Matrix.diagonal_apply,Fin.ext_iff] <;>ring
theorem density_exact(a P p:ℝ):density a P p=exp (2*a)*sqrt (P^2+exp (2*a)*p^2):=by
  rw [density,gram_exact,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]
  rw [show (P^2+exp (2*a)*p^2)*(exp (2*a)*exp (2*a))=(exp (2*a))^2*(P^2+exp (2*a)*p^2) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (exp_pos _).le]
theorem momentum(a P p:ℝ)(hp:0<P):
    HasDerivAt (density a P) (exp (4*a)*p/sqrt (P^2+exp (2*a)*p^2)) p:=by
  rw [funext (density_exact a P)]
  have hp':0<P^2+exp (2*a)*p^2:=by positivity
  have J:=((((hasDerivAt_pow 2 p).const_mul (exp (2*a))).const_add (P^2)).sqrt hp'.ne').const_mul (exp (2*a))
  apply J.congr_deriv
  have E:exp (4*a)=exp (2*a)*exp (2*a):=by rw [←exp_add];congr 1;ring
  rw [E]
  field_simp [(sqrt_pos.mpr hp').ne'] <;>ring

def slope(a Astar P:ℝ):ℝ:=P*exp (-a)/sqrt (exp (6*(a-Astar))-1)
theorem selected_momentum {a Astar P:ℝ}(hp:0<P)(h:Astar<a):
    deriv (density a P) (slope a Astar P)=exp (3*Astar):=by
  let q:=exp (3*(a-Astar))
  have qp:1<q:=by dsimp only [q];apply one_lt_exp_iff.mpr;linarith
  have pp:0<q^2-1:=by nlinarith
  have e:exp (6*(a-Astar))=q^2:=by dsimp [q];rw [pow_two,←exp_add];congr 1;ring
  have E:exp (2*a)*exp (-a)^2=1:=by rw [pow_two,←mul_assoc,←exp_add,←exp_add];simp;ring
  have root:sqrt (P^2+exp (2*a)*(P*exp (-a)/sqrt (q^2-1))^2)=P*q/sqrt (q^2-1):=by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [div_pow,mul_pow,div_pow,mul_pow,sq_sqrt pp.le]
    have H:exp (2*a)*(P^2*exp (-a)^2)=P^2:=by rw [←mul_left_comm,E,mul_one]
    rw [←mul_div_assoc,H]
    field_simp [pp.ne'];ring
  rw [(momentum a P _ hp).deriv,slope,e,root]
  have F:exp (4*a)*exp (-a)=exp (3*Astar)*q:=by
    dsimp [q];rw [←exp_add,←exp_add];congr 1;ring
  field_simp [hp.ne',(sqrt_pos.mpr pp).ne',(lt_trans zero_lt_one qp).ne']
  rw [F,mul_comm]

#print axioms density_exact
#print axioms selected_momentum
end AdS5CFT4.Moduli.RGWall.StripC
