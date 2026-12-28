import AdS5CFT4.Protected.RectangleCenteredQuadraticNorm
/-! Bind the centered eigenvalue insertion to the original
tracefree matrix polynomial, and read the actual finite-rank
departure from the effective-rank U(N) heavy-state relation. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangleWinding.Centered
open Matrix Real Complex

def tracelessPart(N:ℕ)(X:Matrix (Fin N) (Fin N) ℂ):Matrix (Fin N) (Fin N) ℂ:=
 X-(X.trace/(N:ℂ))•1

theorem literal_trace_zero{N:ℕ}(hN:0<N)(X:Matrix (Fin N) (Fin N) ℂ):
 (tracelessPart N X).trace=0:=by
 unfold tracelessPart
 rw [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,Fintype.card_fin]
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

theorem literal_centered_square{N:ℕ}(hN:0<N)(X:Matrix (Fin N) (Fin N) ℂ):
 ((tracelessPart N X)*(tracelessPart N X)).trace=(X*X).trace-X.trace^2/(N:ℂ):=by
 unfold tracelessPart
 simp only [sub_mul,mul_sub,Matrix.trace_sub,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,
   Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,Fintype.card_fin]
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

theorem measured_vacuum(n:ℕ):measuredCentered n 0=2*(((n:ℂ)+2)^2-1):=by
 have H:=actual_rank_shift_difference n 0
 simpa [sub_eq_zero] using H

theorem actual_strict_rank_difference(n K:ℕ)(hK:0<K):
 (measuredCentered n K).re>2*(((n:ℝ)+2+K)^2-1):=by
 have H:=actual_rank_shift_difference n K
 have X:2*(((n:ℂ)+2+K)^2-1)=(2*(((n:ℝ)+2+K)^2-1):ℝ):=by push_cast <;>ring
 have Y:2*(K:ℂ)^2/((n:ℂ)+2)^2=(2*(K:ℝ)^2/((n:ℝ)+2)^2:ℝ):=by push_cast <;>ring
 rw [X,Y] at H
 have E:(measuredCentered n K).re-2*(((n:ℝ)+2+K)^2-1)=2*(K:ℝ)^2/((n:ℝ)+2)^2:=by
   simpa only [Complex.sub_re,Complex.ofReal_re] using congrArg Complex.re H
 have P:0<2*(K:ℝ)^2/((n:ℝ)+2)^2:=by
   have h:0<(K:ℝ):=by exact_mod_cast hK
   positivity
 linarith

#print axioms literal_trace_zero
#print axioms literal_centered_square
#print axioms measured_vacuum
#print axioms actual_strict_rank_difference
end AdS5CFT4.Protected.RectangleWinding.Centered
