import AdS5CFT4.Gauge.STULongSigmaWard
/-! True divergence of the full trace-reversed-to-Einstein source.
The three scalar trace constraint removes precisely the projector
piece. Combined with the geometric contracted Bianchi identity,
the matter equations force the longitudinal Einstein residual to
have zero covariant divergence. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
structure MatterJet where
  L : ℝ
  B : ℝ
  x : V
  B1 : V
  X1 : N→V
  Q1 : N→V
  B2 : Hess
  X2 : N→Hess
  Q2 : N→Hess
  Bsym : ∀a b,B2 a b=B2 b a
  Xsym : ∀i a b,X2 i a b=X2 i b a
  Qsym : ∀i a b,Q2 i a b=Q2 i b a
  constrained : ∀a,∑i:N,X1 i a=0
def GY(P:MatterJet)(i a:N):ℝ:=Y P.B (P.x i)*(-4*P.B1 a+2*P.X1 i a)
def GU(P:MatterJet)(i a:N):ℝ:=U P.L P.B (P.x i)*(-4*P.B1 a-P.X1 i a)
theorem actual_GY(P:MatterJet)(i a:N):
    HasDerivAt (fun ε:ℝ=>Y (P.B+ε*P.B1 a) (P.x i+ε*P.X1 i a)) (GY P i a) 0:=
  Yvar P.B (P.x i) (P.B1 a) (P.X1 i a)
theorem actual_GU(P:MatterJet)(i a:N):
    HasDerivAt (fun ε:ℝ=>U P.L (P.B+ε*P.B1 a) (P.x i+ε*P.X1 i a)) (GU P i a) 0:=
  Uvar P.L P.B (P.x i) (P.B1 a) (P.X1 i a)
def totalDiv(P:MatterJet)(b:N):ℝ:=
  divW 12 0 P.B1 P.B2 b+
    (∑i:N,divW 1 0 (P.X1 i) (P.X2 i) b)+
    (∑i:N,divW (Y P.B (P.x i)) (GY P i) (P.Q1 i) (P.Q2 i) b)+
    (∑i:N,GU P i b)/2
def sigForce(P:MatterJet)(i:N):ℝ:=
  Y P.B (P.x i)*norm (P.Q1 i)+U P.L P.B (P.x i)
def sigProject(P:MatterJet)(i:N):ℝ:=sigForce P i-(∑j:N,sigForce P j)/3
def BEquation(P:MatterJet):ℝ:=boxη P.B2-
  (∑i:N,(U P.L P.B (P.x i)/3-Y P.B (P.x i)*norm (P.Q1 i)/6))
def XEquation(P:MatterJet)(i:N):ℝ:=boxη (P.X2 i)-sigProject P i
def QEquation(P:MatterJet)(i:N):ℝ:=dotη (GY P i) (P.Q1 i)+Y P.B (P.x i)*boxη (P.Q2 i)
theorem full_matter_identity(P:MatterJet)(b:N):
    totalDiv P b=6*BEquation P*P.B1 b+
      (∑i:N,XEquation P i*P.X1 i b)/2+(∑i:N,QEquation P i*P.Q1 i b)/2:=by
  unfold totalDiv
  rw [actual_conservation_identity 12 0 P.B1 P.B2 P.Bsym b]
  have X (i:N):divW 1 0 (P.X1 i) (P.X2 i) b=
       boxη (P.X2 i)*P.X1 i b/2:=by
    rw [actual_conservation_identity 1 0 _ _ (P.Xsym i) b]
    simp [dotη] <;>ring
  have Q (i:N):divW (Y P.B (P.x i)) (GY P i) (P.Q1 i) (P.Q2 i) b=
       QEquation P i*P.Q1 i b/2-GY P i b*norm (P.Q1 i)/4:=
    actual_conservation_identity _ _ _ _ (P.Qsym i) b
  simp_rw [X,Q]
  have C:=P.constrained b
  simp only [Fin.sum_univ_three] at C ⊢
  unfold BEquation XEquation sigProject sigForce GY GU
  simp only [Fin.sum_univ_three,dotη,Pi.zero_apply,mul_zero,zero_mul,add_zero,zero_add]
  have C1:=congrArg (fun t:ℝ=>-((sigForce P 0+sigForce P 1+sigForce P 2)/6)*t) C
  unfold sigForce at C1
  linear_combination C1
theorem on_shell_matter_divergence(P:MatterJet)(B:BEquation P=0)(X:∀i,XEquation P i=0)(Q:∀i,QEquation P i=0)(b:N):
    totalDiv P b=0:=by
  rw [full_matter_identity];simp [B,X,Q]
#print axioms full_matter_identity
#print axioms on_shell_matter_divergence
end AdS5CFT4.Gauge.STULongDual
