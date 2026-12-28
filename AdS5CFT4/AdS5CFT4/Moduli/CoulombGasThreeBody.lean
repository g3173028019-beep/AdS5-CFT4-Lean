import AdS5CFT4.Moduli.D3Harmonic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace AdS5CFT4.Moduli.GasThreeBody
open Real Filter Finset
open scoped Topology BigOperators InnerProductSpace

/-- One actual coordinate of the weighted kinetic, conjugated by exp W.
W' and p' are genuine first derivatives, not formal independent symbols. -/
def weightedKinetic(W F:ℝ→ℝ)(t:ℝ):ℝ:= -(deriv (deriv F) t+2*deriv W t*deriv F t)/2
theorem actual_similarity (W W' p p':ℝ→ℝ)(t w2 p2:ℝ)
  (hW:∀s,HasDerivAt W (W' s) s)(hp:∀s,HasDerivAt p (p' s) s)
  (h2W:HasDerivAt W' w2 t)(h2p:HasDerivAt p' p2 t):
  exp (W t)*weightedKinetic W (fun s=>exp (-W s)*p s) t=
    -p2/2+((W' t)^2+w2)*p t/2:=by
  have F(s:ℝ):HasDerivAt (fun s=>exp (-W s)*p s) (exp (-W s)*(p' s-W' s*p s)) s:=by
    apply ((((hW s).neg.exp).mul (hp s))).congr_deriv;simp only [Pi.neg_apply];ring
  have E:deriv (fun s=>exp (-W s)*p s)=fun s=>exp (-W s)*(p' s-W' s*p s):=funext (fun s=>(F s).deriv)
  have D:=((hW t).neg.exp).mul (h2p.sub (h2W.mul (hp t)))
  unfold weightedKinetic
  rw [E,(hW t).deriv]
  have DD:HasDerivAt (fun s=>exp (-W s)*(p' s-W' s*p s)) (exp (-W t)*(-W' t)*(p' t-W' t*p t)+exp (-W t)*(p2-(w2*p t+W' t*p' t))) t:=by
    convert D using 1 <;> rfl
  rw [DD.deriv]
  have Z:exp (W t)*exp (-W t)=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
  calc _=(exp (W t)*exp (-W t))*(-p2/2+((W' t)^2+w2)*p t/2):=by ring
       _=_:=by rw [Z,one_mul]

def logPair(u:D3Transverse):ℝ:=log (transverseSq u)/2
def grad(u:D3Transverse)(i:Fin 6):ℝ:=u i/transverseSq u
def hessDiag(u:D3Transverse)(i:Fin 6):ℝ:=1/transverseSq u-2*(u i)^2/(transverseSq u)^2
lemma pair_log_jet {u:D3Transverse}(un:u≠0)(i:Fin 6):
  HasDerivAt (fun t:ℝ=>logPair (u+t • transverseAxis i)) (grad u i) 0:=by
  unfold logPair grad
  have S:=sq_directional u (transverseAxis i)
  rw [dot_axis] at S
  apply ((S.log (by simpa using (transverseSq_pos un).ne')).div_const 2).congr_deriv
  simp only [zero_smul,add_zero];field_simp [(transverseSq_pos un).ne'] <;>ring
lemma pair_gradient_jet {u:D3Transverse}(un:u≠0)(i:Fin 6):
   HasDerivAt (fun t:ℝ=>grad (u+t • transverseAxis i) i) (hessDiag u i) 0:=by
  have S:=sq_directional u (transverseAxis i)
  rw [dot_axis] at S
  have U:HasDerivAt (fun t:ℝ=>(u+t • transverseAxis i) i) 1 0:=by
    have E:(fun t:ℝ=>(u+t • transverseAxis i) i)=fun t=>u i+t:=by
      funext t;change u i+t*(if i=i then 1 else 0)=_;simp
    rw [E];exact (hasDerivAt_id (0:ℝ)).const_add _
  unfold grad hessDiag
  apply (U.div S (by simpa using (transverseSq_pos un).ne')).congr_deriv
  simp only [zero_smul,add_zero]
  field_simp [(transverseSq_pos un).ne'] <;>ring
lemma actual_pair_laplacian {u:D3Transverse}(un:u≠0):
    (∑i:Fin 6,hessDiag u i)=4/transverseSq u:=by
  unfold hessDiag
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←sum_div,←mul_sum]
  change 6*(1/transverseSq u)-2*transverseSq u/(transverseSq u)^2=_
  field_simp [(transverseSq_pos un).ne'] <;>ring
lemma dot_inner (u v:D3Transverse):transverseDot u v=inner ℝ u v:=by
  rw [PiLp.inner_apply];simp [transverseDot,Real.inner_apply,mul_comm]
lemma grad_square_sum {u:D3Transverse}(un:u≠0):
    (∑i:Fin 6,(grad u i)^2)=1/transverseSq u:=by
  unfold grad
  simp only [div_pow,←sum_div];change transverseSq u/(transverseSq u)^2=_
  field_simp [(transverseSq_pos un).ne']
lemma grad_cross_sum (u v:D3Transverse):
    (∑i:Fin 6,grad u i*grad v i)=transverseDot u v/(transverseSq u*transverseSq v):=by
  unfold grad transverseDot
  simp only [div_mul_div_comm,←sum_div]

def triAngle(u v:D3Transverse):ℝ:=
  transverseDot u v/(transverseSq u*transverseSq v)-
  transverseDot u (v-u)/(transverseSq u*transverseSq (v-u))+
  transverseDot v (v-u)/(transverseSq v*transverseSq (v-u))
theorem actual_triangle_term {u v:D3Transverse}(un:u≠0)(vn:v≠0)(wn:v-u≠0):
   triAngle u v=2*(transverseSq u*transverseSq v-(transverseDot u v)^2)/
      (transverseSq u*transverseSq v*transverseSq (v-u)):=by
  have E:transverseDot u (v-u)=transverseDot u v-transverseSq u:=by
    rw [dot_inner,dot_inner,inner_sub_right,real_inner_self_eq_norm_sq,←transverseSq_norm]
  have F:transverseDot v (v-u)=transverseSq v-transverseDot u v:=by
    rw [dot_inner,dot_inner,inner_sub_right,real_inner_self_eq_norm_sq,←transverseSq_norm,real_inner_comm u v]
  have G:transverseSq (v-u)=transverseSq u+transverseSq v-2*transverseDot u v:=by
    rw [transverseSq_norm,transverseSq_norm,transverseSq_norm,dot_inner,norm_sub_sq_real,real_inner_comm v u];ring
  unfold triAngle
  rw [E,F]
  field_simp [(transverseSq_pos un).ne',(transverseSq_pos vn).ne',(transverseSq_pos wn).ne']
  rw [G];ring

theorem triangle_nonnegative {u v:D3Transverse}(un:u≠0)(vn:v≠0)(wn:v-u≠0):0≤triAngle u v:=by
  rw [actual_triangle_term un vn wn]
  have A:=pow_le_pow_left₀ (abs_nonneg (inner ℝ u v)) (abs_real_inner_le_norm u v) 2
  rw [sq_abs,mul_pow,←transverseSq_norm,←transverseSq_norm,←dot_inner] at A
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr A)) (by positivity [transverseSq_pos un,transverseSq_pos vn,transverseSq_pos wn])

def pairSum(u v:D3Transverse):ℝ:=1/transverseSq u+1/transverseSq v+1/transverseSq (v-u)
def driftSq(u v:D3Transverse):ℝ:=
  ∑i:Fin 6,((grad u i+grad v i)^2+(-grad u i+grad (v-u) i)^2+(-grad v i-grad (v-u) i)^2)
lemma actual_drift_square {u v:D3Transverse}(un:u≠0)(vn:v≠0)(wn:v-u≠0):
    driftSq u v=2*(pairSum u v+triAngle u v):=by
  unfold driftSq
  have P(i:Fin 6):(grad u i+grad v i)^2+(-grad u i+grad (v-u) i)^2+(-grad v i-grad (v-u) i)^2=
      2*((grad u i)^2+(grad v i)^2+(grad (v-u) i)^2+grad u i*grad v i-grad u i*grad (v-u) i+grad v i*grad (v-u) i):=by ring
  simp_rw [P]
  rw [←mul_sum]
  simp only [sum_add_distrib,sum_sub_distrib,grad_square_sum un,grad_square_sum vn,grad_square_sum wn,grad_cross_sum]
  unfold pairSum triAngle;ring

/-- Actual three-center log-Jacobian model gradient: vertex 0 gets g(u)+g(v),
vertex 1 gets −g(u)+g(w), vertex 2 gets −g(v)−g(w); each pair's Laplace
occurs twice, since both endpoints are differentiated. -/
def effectivePotential(u v:D3Transverse):ℝ:=
  ((∑i:Fin 6,hessDiag u i)+(∑i:Fin 6,hessDiag v i)+(∑i:Fin 6,hessDiag (v-u) i))+driftSq u v/2

theorem actual_three_body_potential {u v:D3Transverse}(un:u≠0)(vn:v≠0)(wn:v-u≠0):
  effectivePotential u v=5*pairSum u v+triAngle u v:=by
  unfold effectivePotential
  rw [actual_pair_laplacian un,actual_pair_laplacian vn,actual_pair_laplacian wn,actual_drift_square un vn wn]
  unfold pairSum;ring

theorem strict_nonpair_orthogonal {u v:D3Transverse}(un:u≠0)(vn:v≠0)(wn:v-u≠0)(h:transverseDot u v=0):
  5*pairSum u v<effectivePotential u v:=by
  rw [actual_three_body_potential un vn wn,actual_triangle_term un vn wn,h]
  simp only [zero_pow (by decide:2≠0),sub_zero]
  exact lt_add_of_pos_right _ (by positivity [transverseSq_pos un,transverseSq_pos vn,transverseSq_pos wn])
#print axioms actual_similarity
#print axioms pair_log_jet
#print axioms pair_gradient_jet
#print axioms actual_three_body_potential
#print axioms strict_nonpair_orthogonal
end AdS5CFT4.Moduli.GasThreeBody
