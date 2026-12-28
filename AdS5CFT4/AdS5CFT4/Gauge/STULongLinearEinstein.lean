import AdS5CFT4.Gauge.STULongSigmaVariations
/-! All six linearized 3D trace-reversed Einstein source entries
in the dual longitudinal system. At an arbitrary base-normal event
the background electric axions have spatial gradients q_i,
while the breathing and two independent logarithmic scalars
have general background gradients. The metric perturbation
enters the potential term and all three matter gradients. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
abbrev T2:=N→N→ℝ
def m0(a c:N):ℝ:=δ a c*η a
def eZ(i:N):ℝ:=if i=2 then 1 else 0
structure Background where
  L : ℝ
  B : ℝ
  x : V
  b : V
  dx : N→V
  q : V
structure LinearPert where
  h : T2
  db : ℝ
  dx : V
  gb : V
  gx : N→V
  gt : N→V
def Stress(P:Background)(V0:LinearPert)(ε:ℝ)(a c:N):ℝ:=
  6*(P.b a+ε*V0.gb a)*(P.b c+ε*V0.gb c)+
  (∑i:N, (P.dx i a+ε*V0.gx i a)*(P.dx i c+ε*V0.gx i c)/2)+
  (∑i:N,Y (P.B+ε*V0.db) (P.x i+ε*V0.dx i)*
    (P.q i*eZ a+ε*V0.gt i a)*(P.q i*eZ c+ε*V0.gt i c)/2)-
  (∑i:N,U P.L (P.B+ε*V0.db) (P.x i+ε*V0.dx i))*(m0 a c+ε*V0.h a c)
def δStress(P:Background)(V0:LinearPert)(a c:N):ℝ:=
  6*(P.b a*V0.gb c+V0.gb a*P.b c)+
  (∑i:N,(P.dx i a*V0.gx i c+V0.gx i a*P.dx i c)/2)+
  (∑i:N,Y P.B (P.x i)/2*((-4*V0.db+2*V0.dx i)*P.q i^2*eZ a*eZ c+
    P.q i*(eZ a*V0.gt i c+V0.gt i a*eZ c)))-
  (∑i:N,U P.L P.B (P.x i)*(-4*V0.db-V0.dx i))*m0 a c-
  (∑i:N,U P.L P.B (P.x i))*V0.h a c
theorem actual_δStress(P:Background)(V0:LinearPert)(a c:N):
    HasDerivAt (fun ε=>Stress P V0 ε a c) (δStress P V0 a c) 0:=by
  have S(i:N):HasDerivAt (fun ε:ℝ=>(P.dx i a+ε*V0.gx i a)*(P.dx i c+ε*V0.gx i c)/2)
      ((P.dx i a*V0.gx i c+V0.gx i a*P.dx i c)/2) 0:=by
    apply ((((hasDerivAt_id' (0:ℝ)).mul_const (V0.gx i a)).const_add (P.dx i a)).mul
      (((hasDerivAt_id' (0:ℝ)).mul_const (V0.gx i c)).const_add (P.dx i c)) |>.div_const 2).congr_deriv
    simp <;>ring
  have T(i:N):HasDerivAt (fun ε:ℝ=>Y (P.B+ε*V0.db) (P.x i+ε*V0.dx i)*
      (P.q i*eZ a+ε*V0.gt i a)*(P.q i*eZ c+ε*V0.gt i c)/2)
      (Y P.B (P.x i)/2*((-4*V0.db+2*V0.dx i)*P.q i^2*eZ a*eZ c+
        P.q i*(eZ a*V0.gt i c+V0.gt i a*eZ c))) 0:=by
    have A:=((hasDerivAt_id' (0:ℝ)).mul_const (V0.gt i a)).const_add (P.q i*eZ a)
    have C:=((hasDerivAt_id' (0:ℝ)).mul_const (V0.gt i c)).const_add (P.q i*eZ c)
    apply (((Yvar P.B (P.x i) V0.db (V0.dx i)).mul A |>.mul C).div_const 2).congr_deriv
    simp <;>ring
  have R:=(((hasDerivAt_id' (0:ℝ)).mul_const (V0.gb a)).const_add (P.b a)).mul
      (((hasDerivAt_id' (0:ℝ)).mul_const (V0.gb c)).const_add (P.b c)) |>.const_mul 6
  have Uj:=(((Uvar P.L P.B (P.x 0) V0.db (V0.dx 0)).add
    (Uvar P.L P.B (P.x 1) V0.db (V0.dx 1))).add (Uvar P.L P.B (P.x 2) V0.db (V0.dx 2))).mul
      (((hasDerivAt_id' (0:ℝ)).mul_const (V0.h a c)).const_add (m0 a c))
  unfold Stress δStress
  simp only [Fin.sum_univ_three]
  convert (((R.add (((S 0).add (S 1)).add (S 2))).add (((T 0).add (T 1)).add (T 2))).sub Uj) using 1
  · funext t;simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply];ring
  · simp [Pi.add_apply,Pi.mul_apply];ring
#print axioms actual_δStress
end AdS5CFT4.Gauge.STULongDual
