import AdS5CFT4.Moduli.SU2MonopolePhaseHamiltonian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Explicit periodic Fourier eigenwaves of the chosen adjoint
phase coordinate. This is a collective-coordinate truncation;
the periodic domain condition is not deduced from the whole
nonperturbative monopole Hilbert space. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole.Phase
open Real Matrix
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot)
open scoped Matrix

def boundaryRotation (n:Vec)(χ:ℝ):Color 2:=
    (Real.cos (χ/2):ℂ) • 1+(2*Complex.I*(Real.sin (χ/2):ℂ)) • colour n

theorem unit_color_square(n:Vec)(nn:D3BornInfeld.sq n=1):
    colour n*colour n=(1/4:ℂ) • (1:Color 2):=by
  ext i j
  have H:n 0^2+n 1^2+n 2^2=1:=by simpa [D3BornInfeld.sq,dot,pow_two] using nn
  fin_cases i <;>fin_cases j <;>apply Complex.ext <;>
    norm_num [colour,SUSY.pauli,Matrix.mul_apply,Matrix.smul_apply,Fin.sum_univ_two,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Matrix.one_apply] <;>
      nlinarith [H]

theorem actual_rotation_group(n:Vec)(nn:D3BornInfeld.sq n=1)(χ ψ:ℝ):
    boundaryRotation n χ*boundaryRotation n ψ=boundaryRotation n (χ+ψ):=by
  unfold boundaryRotation
  rw [show (χ+ψ)/2=χ/2+ψ/2 by ring,Real.cos_add,Real.sin_add]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,
    unit_color_square n nn,smul_smul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
  match_scalars <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem boundary_rotation_end(n:Vec):boundaryRotation n (2*π)= -(1:Color 2):=by
  unfold boundaryRotation
  rw [show (2*π)/2=π by ring]
  simp

theorem adjoint_boundary_center(n:Vec)(A:Color 2):
    boundaryRotation n (2*π)*A*(boundaryRotation n (2*π))ᴴ=A:=by
  rw [boundary_rotation_end]
  simp

def phaseWave(p:ℤ)(χ:ℝ):ℂ:=Complex.exp (Complex.I*(p:ℂ)*(χ:ℂ))

theorem phase_wave_periodic(p:ℤ)(χ:ℝ):
    phaseWave p (χ+2*π)=phaseWave p χ:=by
  unfold phaseWave
  push_cast
  rw [show Complex.I*(p:ℂ)*((χ:ℂ)+2*(π:ℂ))=
      Complex.I*(p:ℂ)*(χ:ℂ)+(p:ℂ)*(2*(π:ℂ)*Complex.I) by ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem actual_fourier_momentum(p:ℤ)(χ:ℝ):
    -Complex.I*deriv (phaseWave p) χ=(p:ℂ)*phaseWave p χ:=by
  have D:HasDerivAt (phaseWave p) (Complex.I*(p:ℂ)*phaseWave p χ) χ:=by
    unfold phaseWave
    have H:=((hasDerivAt_id χ).ofReal_comp.const_mul (Complex.I*(p:ℂ))).cexp
    apply H.congr_deriv
    simp only [id_eq,Complex.ofReal_one,mul_one]
    ring
  rw [D.deriv]
  linear_combination -(p:ℂ)*phaseWave p χ*Complex.I_mul_I

#print axioms adjoint_boundary_center
#print axioms phase_wave_periodic
#print axioms actual_fourier_momentum
end AdS5CFT4.Moduli.SU2Monopole.Phase
