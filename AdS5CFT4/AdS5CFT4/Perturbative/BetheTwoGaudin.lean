import AdS5CFT4.Perturbative.BetheTwoPhaseJet
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual two-by-two Bethe phase Jacobian in momentum
coordinates, evaluated at opposite on-shell roots. Because
both phase functions equal one at this point, the derivative
of their local logarithmic phases is exactly their derivative
divided by i, with no choice of a global logarithm branch. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheTwo
open Complex Matrix
open scoped Matrix
open AdS5CFT4.Perturbative.ThreeMagnon (scatter)

def rowPhase(L:ℕ)(u v t s:ℂ):ℂ:=
  (phaseMove u t)^L*scatter (phaseMove u t) (phaseMove v s)

theorem on_shell_row(J:ℕ)(z:ℂ)(Z:z≠0)(N:z≠1)(per:z^(J+1)=1):
    rowPhase (J+2) z z⁻¹ 0 0=1:=by
  unfold rowPhase
  rw [move_zero,move_zero,contact_opposite z Z N,show J+2=J+1+1 by omega,pow_succ,per,one_mul,mul_inv_cancel₀ Z]

theorem row_left_jet(J:ℕ)(z:ℂ)(Z:z≠0)(N:z≠1)(per:z^(J+1)=1):
    HasDerivAt (fun t=>rowPhase (J+2) z z⁻¹ t 0) (I*((J:ℂ)+3/2)) 0:=by
  have H:=((move_jet z).pow (J+2)).mul (scatter_left_jet z Z N)
  unfold rowPhase
  simp only [move_zero]
  convert H using 1
  simp only [Pi.pow_apply,move_zero,contact_opposite z Z N]
  rw [show J+2-1=J+1 by omega,per,show z^(J+2)=z by rw [show J+2=J+1+1 by omega,pow_succ,per,one_mul]]
  push_cast
  field_simp [Z] <;> ring

theorem row_right_jet(J:ℕ)(z:ℂ)(Z:z≠0)(N:z≠1)(per:z^(J+1)=1):
    HasDerivAt (fun s=>rowPhase (J+2) z z⁻¹ 0 s) (I/2) 0:=by
  have H:=(scatter_right_jet z Z N).const_mul (z^(J+2))
  unfold rowPhase
  simp only [move_zero]
  convert H using 1
  rw [show z^(J+2)=z by rw [show J+2=J+1+1 by omega,pow_succ,per,one_mul]]
  field_simp [Z] <;> ring

def measuredGaudin(J:ℕ)(z:ℂ):Matrix (Fin 2) (Fin 2) ℂ :=
  !![deriv (fun t=>rowPhase (J+2) z z⁻¹ t 0) 0/I,
    deriv (fun s=>rowPhase (J+2) z z⁻¹ 0 s) 0/I;
    deriv (fun t=>rowPhase (J+2) z⁻¹ z 0 t) 0/I,
    deriv (fun s=>rowPhase (J+2) z⁻¹ z s 0) 0/I]

theorem measured_gaudin_entries(J:ℕ)(z:ℂ)(Z:z≠0)(N:z≠1)(per:z^(J+1)=1):
    measuredGaudin J z=!![(J:ℂ)+3/2,1/2;1/2,(J:ℂ)+3/2]:=by
  have Z2:z⁻¹≠0:=inv_ne_zero Z
  have N2:z⁻¹≠1:=by simpa using N
  have P2:(z⁻¹)^(J+1)=1:=by rw [inv_pow,per,inv_one]
  have A:deriv (fun t=>rowPhase (J+2) z z⁻¹ t 0) 0=I*((J:ℂ)+3/2):=(row_left_jet J z Z N per).deriv
  have B:deriv (fun t=>rowPhase (J+2) z z⁻¹ 0 t) 0=I/2:=(row_right_jet J z Z N per).deriv
  have C:deriv (fun t=>rowPhase (J+2) z⁻¹ z 0 t) 0=I/2:=by
    simpa only [inv_inv] using (row_right_jet J z⁻¹ Z2 N2 P2).deriv
  have E:deriv (fun t=>rowPhase (J+2) z⁻¹ z t 0) 0=I*((J:ℂ)+3/2):=by
    simpa only [inv_inv] using (row_left_jet J z⁻¹ Z2 N2 P2).deriv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [measuredGaudin,A,B,C,E] <;> field_simp [I_ne_zero] <;> simp [I_sq]

theorem gaudin_norm_matches(J:ℕ)(z:ℂ)(h:‖z‖=1)(per:z^(J+1)=1)(nz:z^2≠1):
    det (measuredGaudin J z)=(siteNorm J z:ℂ):=by
  have Z:z≠0:=by intro E;rw [E,norm_zero] at h;norm_num at h
  have N:z≠1:=by intro E;apply nz;simp [E]
  rw [measured_gaudin_entries J z Z N per,det_fin_two,true_periodic_norm J z h per nz]
  push_cast
  simp
  ring
#print axioms measured_gaudin_entries
#print axioms gaudin_norm_matches
end AdS5CFT4.Perturbative.BetheTwo
