import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
/-! Exact 3D Lorentzian Maxwell dualization for the longitudinal
5D STU truncation. Three physical electric backgrounds become
spatial axion gradients. The dual action sign follows from the
first-order parent density, not direct substitution in Maxwell F². -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
abbrev N:=Fin 3
abbrev V:=N→ℝ
def η(i:N):ℝ:=if i=0 then -1 else 1
def δ(i j:N):ℝ:=if i=j then 1 else 0
def F(E G B:ℝ)(i j:N):ℝ:=
  if i=0 ∧ j=1 then E else if i=1 ∧ j=0 then -E
  else if i=0 ∧ j=2 then G else if i=2 ∧ j=0 then -G
  else if i=1 ∧ j=2 then B else if i=2 ∧ j=1 then -B else 0
def fsq(F0:N→N→ℝ):ℝ:=∑i:N,∑j:N,η i*η j*(F0 i j)^2
def norm(θ:V):ℝ:= -θ 0^2+θ 1^2+θ 2^2
theorem fsq_actual(E G B:ℝ):fsq (F E G B)=2*(-E^2-G^2+B^2):=by
  norm_num [fsq,F,η,Fin.sum_univ_three];ring
def coupling(B X:ℝ):ℝ:=exp (4*B-2*X)
def dualF(Z:ℝ)(θ:V):N→N→ℝ:=F (θ 2/Z) (-θ 1/Z) (-θ 0/Z)
def parentDensity(Z:ℝ)(θ:V)(E G B:ℝ):ℝ:=
  -Z/4*fsq (F E G B)-θ 0*B+θ 1*G-θ 2*E
def dualDensity(Z:ℝ)(θ:V):ℝ:= -norm θ/(2*Z)
theorem actual_parent_square{Z:ℝ}(hz:Z≠0)(θ:V)(E G B:ℝ):
    parentDensity Z θ E G B=dualDensity Z θ+
      Z/2*((E-θ 2/Z)^2+(G+θ 1/Z)^2-(B+θ 0/Z)^2):=by
  unfold parentDensity dualDensity norm
  rw [fsq_actual];field_simp [hz];ring
theorem physical_maxwell_variation(Z:ℝ)(θ:V)(E G B e g b:ℝ):
    HasDerivAt (fun ε:ℝ=>parentDensity Z θ (E+ε*e) (G+ε*g) (B+ε*b))
      ((Z*E-θ 2)*e+(Z*G+θ 1)*g+(-Z*B-θ 0)*b) 0:=by
  unfold parentDensity
  simp_rw [fsq_actual]
  have E0:=((hasDerivAt_id' (0:ℝ)).mul_const e).const_add E
  have G0:=((hasDerivAt_id' (0:ℝ)).mul_const g).const_add G
  have B0:=((hasDerivAt_id' (0:ℝ)).mul_const b).const_add B
  apply (((((((E0.pow 2).neg.sub (G0.pow 2)).add (B0.pow 2)).const_mul 2).const_mul (-Z/4)).sub
      (B0.const_mul (θ 0))).add (G0.const_mul (θ 1)) |>.sub (E0.const_mul (θ 2))).congr_deriv
  simp;ring
theorem physical_stationary_iff{Z:ℝ}(hz:Z≠0)(θ:V)(E G B:ℝ):
    (∀e g b,deriv (fun ε:ℝ=>parentDensity Z θ (E+ε*e) (G+ε*g) (B+ε*b)) 0=0)↔
    E=θ 2/Z ∧ G= -θ 1/Z ∧ B= -θ 0/Z:=by
  simp_rw [(physical_maxwell_variation Z θ E G B _ _ _).deriv]
  constructor
  · intro H
    have A:=H 1 0 0;have C:=H 0 1 0;have D:=H 0 0 1
    simp at A C D
    refine ⟨(eq_div_iff hz).mpr ?_,(eq_div_iff hz).mpr ?_,(eq_div_iff hz).mpr ?_⟩ <;>linarith
  · rintro ⟨rfl,rfl,rfl⟩ e g b
    field_simp [hz];ring
theorem actual_dual_on_shell{Z:ℝ}(hz:Z≠0)(θ:V):
    parentDensity Z θ (θ 2/Z) (-θ 1/Z) (-θ 0/Z)=dualDensity Z θ:=by
  rw [actual_parent_square hz];ring
theorem dual_fsq{Z:ℝ}(hz:Z≠0)(θ:V):fsq (dualF Z θ)= -2*norm θ/Z^2:=by
  unfold dualF norm;rw [fsq_actual];field_simp [hz];ring
def ff(F0:N→N→ℝ)(i j:N):ℝ:=∑k:N,η k*F0 i k*F0 j k
theorem actual_dual_tensor{Z:ℝ}(hz:Z≠0)(θ:V)(i j:N):
    ff (dualF Z θ) i j=(θ i*θ j-δ i j*η i*norm θ)/Z^2:=by
  fin_cases i <;>fin_cases j <;>
    norm_num [ff,dualF,F,η,δ,norm,Fin.sum_univ_three] <;>field_simp [hz] <;>ring
theorem actual_dual_trace_reversed{Z:ℝ}(hz:Z≠0)(θ:V)(i j:N):
    Z/2*(ff (dualF Z θ) i j-δ i j*η i*fsq (dualF Z θ)/2)=θ i*θ j/(2*Z):=by
  rw [actual_dual_tensor hz,dual_fsq hz];field_simp [hz];ring
#print axioms physical_stationary_iff
#print axioms actual_dual_trace_reversed
end AdS5CFT4.Gauge.STULongDual
