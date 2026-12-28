import AdS5CFT4.Gauge.STULongConstraintClosure
/-! First variation of the true contracted Bianchi identity.
The nonlinear geometric identity is standard differential
geometry input. At a background solution E(0)=0 the terms
δΓ·E(0) vanish by actual ordinary product differentiation;
the residual derivative must have zero background divergence
when the linear matter equations hold. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
def divMixed(G: J1)(E:Mat)(D:J1)(b:N):ℝ:=
  (∑a:N,D a a b)+∑a:N,∑c:N,(G a a c*E c b-G c a b*E a c)
theorem actual_lin_div(G E:ℝ→Mat)(Γ:ℝ→J1)(D:ℝ→J1)(b:N)
    (E0:∀a b,E 0 a b=0)
    (EJ:∀a b,HasDerivAt (fun ε=>E ε a b) (G 0 a b) 0)
    (ΓJ:∀a b c,DifferentiableAt ℝ (fun ε=>Γ ε a b c) 0)
    (DJ:J1)(Djet:∀a i j,HasDerivAt (fun ε=>D ε a i j) (DJ a i j) 0):
    HasDerivAt (fun ε=>divMixed (Γ ε) (E ε) (D ε) b) (divMixed (Γ 0) (G 0) DJ b) 0:=by
  have C (a c:N):HasDerivAt (fun ε=>Γ ε a a c*E ε c b-Γ ε c a b*E ε a c)
      (Γ 0 a a c*G 0 c b-Γ 0 c a b*G 0 a c) 0:=by
    apply (((ΓJ a a c).hasDerivAt.mul (EJ c b)).sub ((ΓJ c a b).hasDerivAt.mul (EJ a c))).congr_deriv
    simp [E0] <;>ring
  have F (a:N):HasDerivAt (fun ε=>∑c:N,(Γ ε a a c*E ε c b-Γ ε c a b*E ε a c))
      (∑c:N,(Γ 0 a a c*G 0 c b-Γ 0 c a b*G 0 a c)) 0:=
    HasDerivAt.fun_sum (fun c _=>C a c)
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun a _=>Djet a a b)).add
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun a _=>F a))
theorem actual_lin_matter_div(P:ℝ→MatterJet)(b:N)
    (B0:BEquation (P 0)=0)(BJ:HasDerivAt (fun ε=>BEquation (P ε)) 0 0)
    (X0:∀i,XEquation (P 0) i=0)(XJ:∀i,HasDerivAt (fun ε=>XEquation (P ε) i) 0 0)
    (Q0:∀i,QEquation (P 0) i=0)(QJ:∀i,HasDerivAt (fun ε=>QEquation (P ε) i) 0 0)
    (dB:DifferentiableAt ℝ (fun ε=>(P ε).B1 b) 0)
    (dX:∀i,DifferentiableAt ℝ (fun ε=>(P ε).X1 i b) 0)
    (dQ:∀i,DifferentiableAt ℝ (fun ε=>(P ε).Q1 i b) 0):
    HasDerivAt (fun ε=>totalDiv (P ε) b) 0 0:=by
  have B:HasDerivAt (fun ε=>6*BEquation (P ε)*(P ε).B1 b) 0 0:=by
    apply (((BJ.const_mul 6).mul dB.hasDerivAt)).congr_deriv
    simp [B0]
  have X (i:N):HasDerivAt (fun ε=>XEquation (P ε) i*(P ε).X1 i b) 0 0:=by
    apply ((XJ i).mul (dX i).hasDerivAt).congr_deriv
    simp [X0]
  have Q (i:N):HasDerivAt (fun ε=>QEquation (P ε) i*(P ε).Q1 i b) 0 0:=by
    apply ((QJ i).mul (dQ i).hasDerivAt).congr_deriv
    simp [Q0]
  have R:=((B.add ((HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>X i)).div_const 2)).add
    ((HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>Q i)).div_const 2))
  convert R using 1
  · funext ε;simp only [Pi.add_apply];exact full_matter_identity (P ε) b
  · simp
-- Here the scalar divergence computed at the real normal event
-- represents the same covariant component in the coordinate chart.
-- That standard tensor-coordinate transformation and commute of
-- C² derivatives are made explicit inputs to Djet at the call-site.
theorem linearized_Bianchi_closes{L M:ℝ→ℝ}{a:ℝ}
    (e:HasDerivAt L a 0)(m:HasDerivAt M 0 0)
    (geometric:∀ε,L ε= -M ε):a=0:=by
  have F:L=(-M):=funext geometric
  rw [F] at e
  have Q:HasDerivAt (-M) (-(0:ℝ)) 0:=m.neg
  simpa using e.unique Q
#print axioms actual_lin_div
#print axioms actual_lin_matter_div
#print axioms linearized_Bianchi_closes
end AdS5CFT4.Gauge.STULongDual
