import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic
/-! Actual finite basis of the charge-two real symmetric traceless 20′ plane of the
SL(6)/SO(6) scalar matrix T=exp X. J is the sum of the three SO(2)
generators. X=s diag(1,−1)+t σ_x in the first two-plane anticommutes
with J. Actual matrix commutator and norm determine charge and kinetic normalization; exponential congruence follows in the independent leaf. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
abbrev M6:=Matrix (Fin 6) (Fin 6) ℂ
def J:M6:=!![0,1,0,0,0,0; -1,0,0,0,0,0; 0,0,0,1,0,0; 0,0,-1,0,0,0; 0,0,0,0,0,1; 0,0,0,0,-1,0]
def S:M6:=!![1,0,0,0,0,0; 0,-1,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0]
def B:M6:=!![0,1,0,0,0,0; 1,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0]
def mode(s t:ℂ):M6:=s • S+t • B
theorem complex_structure:J*J= -1:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [J,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
theorem mode_trace(s t:ℂ):(mode s t).trace=0:=by
  norm_num [mode,S,B,Matrix.trace,Fin.sum_univ_succ,Matrix.smul_apply] <;> ring
theorem mode_symmetric(s t:ℂ):(mode s t)ᵀ=mode s t:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [mode,S,B,Matrix.transpose_apply,Matrix.smul_apply]
theorem mode_real(s t:ℝ):(mode s t)ᴴ=mode s t:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [mode,S,B,Matrix.conjTranspose_apply,Matrix.smul_apply]
theorem mode_square_trace(s t:ℂ):((mode s t)^2).trace=2*(s^2+t^2):=by
  norm_num [mode,S,B,pow_two,Matrix.mul_apply,Matrix.trace,Fin.sum_univ_succ,Matrix.smul_apply]
  ring
theorem mode_anti(s t:ℂ):J*mode s t= -(mode s t*J):=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [mode,S,B,J,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.smul_apply] <;>ring
theorem true_mode_charge(s t:ℂ):J*mode s t-mode s t*J=mode (2*t) (-2*s):=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [mode,S,B,J,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.smul_apply] <;>ring
#print axioms mode_square_trace
#print axioms mode_anti
#print axioms true_mode_charge
end AdS5CFT4.Gauge.RNScalar
