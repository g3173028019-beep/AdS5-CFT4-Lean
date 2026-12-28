import AdS5CFT4.Gauge.STULongLinearSystem
import AdS5CFT4.Gauge.STULongCoordinateRicci
/-! True radial-gauge metric and full coordinate Einstein source at
an exterior event of arbitrary unequal-charge background.
No use of the normal-frame curvature shortcut in radial coordinates. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
def staticG(M:Base)(a b:N):ℝ:=
  if a=0 ∧ b=0 then -M.A else if a=1 ∧ b=1 then M.D else if a=2 ∧ b=2 then M.C else 0
def staticJ(M:Base)(a b:N):ℝ:=
  if a=0 ∧ b=0 then -1/M.A else if a=1 ∧ b=1 then 1/M.D else if a=2 ∧ b=2 then 1/M.C else 0
def staticH(M:Base)(P:Pert)(a b:N):ℝ:=
  if a=0 ∧ b=0 then -M.A*P.tt else if a=2 ∧ b=2 then M.C*P.zz
  else if (a=0 ∧ b=2)∨(a=2 ∧ b=0) then P.tz else 0
def staticInv(M:Base)(P:Pert)(ε:ℝ)(a b:N):ℝ:=
  if a=0 ∧ b=0 then invTT M P ε else if a=1 ∧ b=1 then 1/M.D
  else if a=2 ∧ b=2 then invZZ M P ε
  else if (a=0 ∧ b=2)∨(a=2 ∧ b=0) then invTZ M P ε else 0
def staticInvVar(M:Base)(P:Pert)(a b:N):ℝ:=
  if a=0 ∧ b=0 then P.tt/M.A else if a=2 ∧ b=2 then -P.zz/M.C
  else if (a=0 ∧ b=2)∨(a=2 ∧ b=0) then P.tz/(M.A*M.C) else 0
theorem static_inverse_value(M:Base)(P:Pert)(a b:N):
    staticInv M P 0 a b=staticJ M a b:=by
  fin_cases a <;>fin_cases b <;>norm_num [staticInv,staticJ,invTT,invTZ,invZZ,ratio_zero]
theorem static_inverse_jet(M:Base)(P:Pert)(a b:N):
    HasDerivAt (fun ε=>staticInv M P ε a b) (staticInvVar M P a b) 0:=by
  fin_cases a <;>fin_cases b <;>norm_num [staticInv,staticInvVar]
  all_goals first | exact invTT_jet M P | exact invTZ_jet M P | exact invZZ_jet M P | exact hasDerivAt_const _ _
theorem static_inverse_entries(M:Base)(P:Pert){ε:ℝ}(hn:detRatio M P ε≠0)(a b:N):
    (∑k:N,(staticG M a k+ε*staticH M P a k)*staticInv M P ε k b)=δ a b:=by
  have E:=inverse_actual M P hn
  fin_cases a <;>fin_cases b <;>
    norm_num [staticG,staticH,staticInv,δ,Fin.sum_univ_three] at ⊢
  all_goals first
    | linear_combination E.1
    | linear_combination E.2.1
    | linear_combination E.2.2.1
    | linear_combination E.2.2.2
    | field_simp [M.Dpos.ne']
def coordStress(P:Background)(V0:LinearPert)(g:Mat)(ε:ℝ)(a c:N):ℝ:=
  Stress P V0 ε a c-
    (∑i:N,U P.L (P.B+ε*V0.db) (P.x i+ε*V0.dx i))*(g a c-m0 a c)
def coordδStress(P:Background)(V0:LinearPert)(g:Mat)(a c:N):ℝ:=
  δStress P V0 a c-
    (∑i:N,U P.L P.B (P.x i)*(-4*V0.db-V0.dx i))*(g a c-m0 a c)
theorem actual_coord_stress(P:Background)(V0:LinearPert)(g:Mat)(ε:ℝ)(a c:N):
    coordStress P V0 g ε a c=
      6*(P.b a+ε*V0.gb a)*(P.b c+ε*V0.gb c)+
      (∑i:N,(P.dx i a+ε*V0.gx i a)*(P.dx i c+ε*V0.gx i c)/2)+
      (∑i:N,Y (P.B+ε*V0.db) (P.x i+ε*V0.dx i)*
        (P.q i*eZ a+ε*V0.gt i a)*(P.q i*eZ c+ε*V0.gt i c)/2)-
      (∑i:N,U P.L (P.B+ε*V0.db) (P.x i+ε*V0.dx i))*(g a c+ε*V0.h a c):=by
  unfold coordStress Stress;ring
theorem coord_stress_jet(P:Background)(V0:LinearPert)(g:Mat)(a c:N):
    HasDerivAt (fun ε=>coordStress P V0 g ε a c) (coordδStress P V0 g a c) 0:=by
  have E:HasDerivAt (fun ε=>∑i:N,U P.L (P.B+ε*V0.db) (P.x i+ε*V0.dx i))
      (∑i:N,U P.L P.B (P.x i)*(-4*V0.db-V0.dx i)) 0:=
    HasDerivAt.fun_sum (fun i _=>Uvar P.L P.B (P.x i) V0.db (V0.dx i))
  exact (actual_δStress P V0 a c).sub (E.mul_const (g a c-m0 a c))
def exactStaticResidual(M:Base)(W:Pert)(P:Background)(V0:LinearPert)(d e:J1)(G H:J2)(ε:ℝ)(a c:N):ℝ:=
  ric3 (staticInv M W ε) (firstPath d e ε) (secondPath G H ε) a c-coordStress P V0 (staticG M) ε a c
def staticLinearRows(M:Base)(W:Pert)(P:Background)(V0:LinearPert)(d e:J1)(G H:J2)(a c:N):ℝ:=
  coordLinRic (staticJ M) (staticInvVar M W) d e G H a c-coordδStress P V0 (staticG M) a c
theorem exact_static_Einstein_jet(M:Base)(W:Pert)(P:Background)(V0:LinearPert)(d e:J1)(G H:J2)(a c:N):
    HasDerivAt (fun ε=>exactStaticResidual M W P V0 d e G H ε a c)
      (staticLinearRows M W P V0 d e G H a c) 0:=
  (actual_coord_Ricci (staticInv M W) (staticJ M) (staticInvVar M W) d e G H a c
      (static_inverse_value M W) (static_inverse_jet M W)).sub (coord_stress_jet P V0 (staticG M) a c)
#print axioms static_inverse_entries
#print axioms actual_coord_stress
#print axioms exact_static_Einstein_jet
end AdS5CFT4.Gauge.STULongDual
