import AdS5CFT4.SUSY.JanusGauginoGradient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Original Janus scalar-gradient squares and rescaled variables,
GW 0804.2907 (2.83)-(2.88). The post-integration-by-parts mass
contribution is source input. The finite-colour trace square is
proved with its actual noncommuting matrix order. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Janus
open Matrix Real
abbrev CMat(n:ℕ):=Matrix (Fin n) (Fin n) ℂ
def rawX{n:ℕ}(ψ p:ℝ)(X DX:CMat n):CMat n:=DX-(slopeX ψ p:ℂ) • X
def rawY{n:ℕ}(ψ p:ℝ)(Y DY:CMat n):CMat n:=DY+(slopeY ψ p:ℂ) • Y
def rescaledX{n:ℕ}(ψ p:ℝ)(X DX:CMat n):CMat n:=(cos ψ:ℂ) • DX-(p*sin ψ:ℂ) • X
def rescaledY{n:ℕ}(ψ p:ℝ)(Y DY:CMat n):CMat n:=(sin ψ:ℂ) • DY+(p*cos ψ:ℂ) • Y
lemma rescaled_X_read{n:ℕ}(ψ p:ℝ)(X DX:CMat n)(h:cos ψ≠0):
 (cos ψ:ℂ)⁻¹ • rescaledX ψ p X DX=rawX ψ p X DX:=by
 unfold rescaledX rawX slopeX
 rw [smul_sub,smul_smul,smul_smul]
 have H:(cos ψ:ℂ)≠0:=by exact_mod_cast h
 rw [inv_mul_cancel₀ H,one_smul]
 congr 1
 congr 1
 push_cast
 field_simp [H]
lemma rescaled_Y_read{n:ℕ}(ψ p:ℝ)(Y DY:CMat n)(h:sin ψ≠0):
 (sin ψ:ℂ)⁻¹ • rescaledY ψ p Y DY=rawY ψ p Y DY:=by
 unfold rescaledY rawY slopeY
 rw [smul_add,smul_smul,smul_smul]
 have H:(sin ψ:ℂ)≠0:=by exact_mod_cast h
 rw [inv_mul_cancel₀ H,one_smul]
 congr 1
 congr 1
 push_cast
 field_simp [H]
theorem actual_X_square{n:ℕ}(ψ p k:ℝ)(X DX:CMat n):
 (k:ℂ)*trace (DX*DX)+((k/2:ℝ):ℂ)*
   trace ((-4*slopeX ψ p:ℂ) • (X*DX)+(2*(slopeX ψ p:ℂ)^2) • (X*X))=
 (k:ℂ)*trace (rawX ψ p X DX*rawX ψ p X DX):=by
 unfold rawX
 simp only [sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_mul_assoc,mul_smul_comm,smul_smul,smul_eq_mul]
 rw [Matrix.trace_mul_comm DX X]
 push_cast
 ring
theorem actual_Y_square{n:ℕ}(ψ p k:ℝ)(Y DY:CMat n):
 (k:ℂ)*trace (DY*DY)+((k/2:ℝ):ℂ)*
   trace ((4*slopeY ψ p:ℂ) • (Y*DY)+(2*(slopeY ψ p:ℂ)^2) • (Y*Y))=
 (k:ℂ)*trace (rawY ψ p Y DY*rawY ψ p Y DY):=by
 unfold rawY
 simp only [add_mul,mul_add,Matrix.trace_add,Matrix.trace_smul,smul_mul_assoc,mul_smul_comm,smul_smul,smul_eq_mul]
 rw [Matrix.trace_mul_comm DY Y]
 push_cast
 ring
theorem actual_rescaled_square{n:ℕ}(ψ p k:ℝ)(X DX Y DY:CMat n)(C:cos ψ≠0)(S:sin ψ≠0):
 (k:ℂ)*(trace (rawX ψ p X DX*rawX ψ p X DX)+trace (rawY ψ p Y DY*rawY ψ p Y DY))=
 (k/(cos ψ)^2:ℝ)*trace (rescaledX ψ p X DX*rescaledX ψ p X DX)+
 (k/(sin ψ)^2:ℝ)*trace (rescaledY ψ p Y DY*rescaledY ψ p Y DY):=by
 rw [←rescaled_X_read ψ p X DX C,←rescaled_Y_read ψ p Y DY S]
 simp [smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.trace_smul,smul_eq_mul]
 push_cast
 have H:(cos ψ:ℂ)≠0:=by exact_mod_cast C
 have J:(sin ψ:ℂ)≠0:=by exact_mod_cast S
 field_simp [H,J] <;>ring
#print axioms actual_X_square
#print axioms actual_Y_square
#print axioms actual_rescaled_square
end AdS5CFT4.SUSY.IIBSpin.Janus
