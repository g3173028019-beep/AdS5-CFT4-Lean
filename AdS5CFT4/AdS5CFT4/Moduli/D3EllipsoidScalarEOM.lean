import AdS5CFT4.Moduli.D3EllipsoidJets
import Mathlib.LinearAlgebra.Matrix.Trace
/-! Actual diagonal SL(6)/SO(6) scalar kinetic and potential, with
constraint ∑b_i=0. The second proper derivatives of the confocal
D3 geometry obey the coupled 5d equations from the independently
specified SL6 action (Cvetič et al. hep-th/0003103).
No arbitrary ten-dimensional consistent truncation is claimed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Finset Matrix
open scoped BigOperators Topology
def W2 (a:R6)(r:ℝ):ℝ:=∑i:Fin 6,eig a r i^2
def WRate (L:ℝ)(a:R6)(r:ℝ):ℝ:=(W a r^2/3-2*W2 a r)/L
def KT (p:R6):ℝ:=∑i:Fin 6,p i^2
def T (v:R6):Matrix (Fin 6) (Fin 6) ℝ:=diagonal (fun i=>exp (v i))
def Tinv (v:R6):Matrix (Fin 6) (Fin 6) ℝ:=diagonal (fun i=>exp (-v i))
def Tvel (v p:R6):Matrix (Fin 6) (Fin 6) ℝ:=diagonal (fun i=>exp (v i)*p i)
def actionKinetic (v p:R6):ℝ:=trace (Tinv v*Tvel v p*Tinv v*Tvel v p)/4
def actionPotential (L:ℝ)(v:R6):ℝ:=(trace (T v*T v)-(trace (T v))^2/2)/L^2
def vExp (v:R6):ℝ:=∑i:Fin 6,exp (v i)
def vGrad (L:ℝ)(v:R6)(i:Fin 6):ℝ:=
    (2*(exp (v i))^2-vExp v*exp (v i))/L^2
def potentialAt (L:ℝ)(a:R6)(r:ℝ):ℝ:=actionPotential L (b a r)
theorem actual_matrix_inverse (v:R6):T v*Tinv v=1:=by
  unfold T Tinv
  rw [diagonal_mul_diagonal]
  have h(i:Fin 6):exp (v i)*exp (-v i)=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
  simp [h]
theorem actual_matrix_jet {v:ℝ→R6}{p:R6}{t:ℝ}
    (h:∀i,HasDerivAt (fun x=>v x i) (p i) t)(i j:Fin 6):
    HasDerivAt (fun x=>T (v x) i j) (Tvel (v t) p i j) t:=by
  simp only [T,Tvel,diagonal_apply]
  split_ifs with hij
  · exact (h i).exp
  · exact hasDerivAt_const _ _
theorem actual_kinetic (v p:R6):actionKinetic v p=KT p/4:=by
  have e(i:Fin 6):exp (-v i)*exp (v i)=1:=by rw [←exp_add,neg_add_cancel,exp_zero]
  unfold actionKinetic Tinv Tvel KT
  simp only [diagonal_mul_diagonal,trace,diag_diagonal]
  congr 1;apply sum_congr rfl;intro i _
  calc _=(exp (-v i)*exp (v i))^2*p i^2:=by ring
    _=_:=by rw [e];ring
theorem potential_readout {r:ℝ}{a:R6}(an:∀i,0≤a i)(rp:0<r)(L:ℝ):
    potentialAt L a r=(W2 a r-(W a r)^2/2)/L^2:=by
  unfold potentialAt actionPotential T W W2
  simp [diagonal_mul_diagonal,trace,diagonal_apply,eig_exp an rp,pow_two]
theorem W_proper {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r):
    properD L a (W a) r=WRate L a r:=by
  rw [actual_W_proper lp an rp]
  unfold WRate bRate W2
  simp only [←mul_div_assoc,←sum_div]
  have E:(∑i:Fin 6,eig a r i*(W a r/3-2*eig a r i))=W a r^2/3-2*(∑i:Fin 6,eig a r i^2):=by
    simp only [mul_sub,sum_sub_distrib]
    rw [←sum_mul]
    have F:(∑i:Fin 6,eig a r i*(2*eig a r i))=2*(∑i:Fin 6,eig a r i^2):=by
      rw [mul_sum];apply sum_congr rfl;intro i _;ring
    rw [F];change W a r*(W a r/3)-_=_
    ring
  rw [E]
theorem actual_second_A {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r):
    properD L a (properD L a (A L a)) r=WRate L a r/(6*L):=by
  have eq:properD L a (A L a)=ᶠ[𝓝 r] ARate L a:=by
    filter_upwards [eventually_gt_nhds rp] with x hx using actual_A_proper lp an hx
  have h:HasDerivAt (W a) _ r:=HasDerivAt.fun_sum (u:=(univ:Finset (Fin 6))) (fun i _=>eig_jet an rp i)
  change HasDerivAt (W a) _ r at h
  change properRate L a r*deriv (properD L a (A L a)) r=_
  rw [eq.deriv_eq]
  change properRate L a r*deriv (fun x=>W a x/(6*L)) r=_
  rw [(h.div_const (6*L)).deriv,←h.deriv,←mul_div_assoc,←properD,W_proper lp an rp]
theorem actual_second_b {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r)(i:Fin 6):
    properD L a (properD L a (fun x=>b a x i)) r=
      (WRate L a r/3-2*eig a r i*bRate L a r i)/L:=by
  have eq:properD L a (fun x=>b a x i)=ᶠ[𝓝 r] (fun x=>bRate L a x i):=by
    filter_upwards [eventually_gt_nhds rp] with x hx using actual_b_proper lp an hx i
  have h:HasDerivAt (W a) _ r:=HasDerivAt.fun_sum (u:=(univ:Finset (Fin 6))) (fun i _=>eig_jet an rp i)
  have j:=eig_jet an rp i
  change properRate L a r*deriv (properD L a (fun x=>b a x i)) r=_
  rw [eq.deriv_eq]
  change properRate L a r*deriv (fun x=>(W a x/3-2*eig a x i)/L) r=_
  rw [(((h.div_const 3).fun_sub (j.const_mul 2)).div_const L).deriv,←h.deriv,←j.deriv]
  have g:=W_proper lp an rp
  have k:=actual_eig_proper lp an rp i
  unfold properD at g k
  rw [←mul_div_assoc,mul_sub,←mul_div_assoc,g,show
    properRate L a r*(2*deriv (fun x=>eig a x i) r)=2*(properRate L a r*deriv (fun x=>eig a x i) r) by ring,k]
  ring
theorem sum_b_rate_sq (L:ℝ)(a:R6)(r:ℝ):
    KT (bRate L a r)=(4*W2 a r-2*(W a r)^2/3)/L^2:=by
  unfold KT bRate
  simp only [div_pow,←sum_div]
  congr 1
  have e(i:Fin 6):(W a r/3-2*eig a r i)^2=(W a r/3)^2-(4*W a r/3)*eig a r i+4*eig a r i^2:=by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,W2]
  change 6*(W a r/3)^2-(4*W a r/3)*W a r+4*W2 a r=_
  unfold W2
  ring
theorem sum_v_grad {r:ℝ}{a:R6}(an:∀i,0≤a i)(rp:0<r)(L:ℝ):
    (∑i:Fin 6,vGrad L (b a r) i)=(2*W2 a r-(W a r)^2)/L^2:=by
  unfold vGrad
  have e:vExp (b a r)=W a r:=by unfold vExp W;simp_rw [eig_exp an rp]
  simp_rw [e,eig_exp an rp,←sum_div,sum_sub_distrib,←mul_sum]
  change (2*W2 a r-W a r*W a r)/L^2=_
  ring
/-- Proper radial Einstein constraints from the diagonal action
R − Tr(T⁻¹dT T⁻¹dT)/4 − V. Both equations use actual second jets. -/
theorem actual_Einstein_constraints {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r):
    properD L a (properD L a (A L a)) r=
      -KT (fun i=>properD L a (fun x=>b a x i) r)/12 ∧
    (properD L a (A L a) r)^2=
      KT (fun i=>properD L a (fun x=>b a x i) r)/48-potentialAt L a r/12:=by
  simp_rw [actual_b_proper lp an rp]
  rw [actual_second_A lp an rp,actual_A_proper lp an rp,sum_b_rate_sq,potential_readout an rp]
  unfold WRate ARate
  constructor <;>field_simp [lp.ne'] <;>ring
/-- Trace-free scalar EL system; the subtractive projection is not
dropped even when none of the six semiaxes coincide. -/
theorem actual_scalar_equations {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r)(i:Fin 6):
    properD L a (properD L a (fun x=>b a x i)) r+
      4*properD L a (A L a) r*properD L a (fun x=>b a x i) r=
      2*vGrad L (b a r) i-(∑j:Fin 6,vGrad L (b a r) j)/3:=by
  rw [actual_second_b lp an rp,actual_A_proper lp an rp,actual_b_proper lp an rp,sum_v_grad an rp]
  have e:vExp (b a r)=W a r:=by unfold vExp W;simp_rw [eig_exp an rp]
  unfold vGrad WRate ARate bRate
  rw [e,eig_exp an rp]
  field_simp [lp.ne'] <;>ring
#print axioms actual_matrix_inverse
#print axioms actual_matrix_jet
#print axioms actual_kinetic
#print axioms actual_second_A
#print axioms actual_second_b
#print axioms actual_Einstein_constraints
#print axioms actual_scalar_equations
end AdS5CFT4.Moduli.Ellipsoid
