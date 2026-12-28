import AdS5CFT4.SUSY.N4YukawaFlowGram
/-! The actual one-loop 1PI Yukawa matrix contraction is
a product of the six-axis Clifford sandwich and the measured
finite-colour adjoint sandwich, not a trace-only read. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwoLoop
open Matrix BigOperators AdS5CFT4.Perturbative.QuarticAdjoint
open scoped Matrix Kronecker
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

lemma yukawa_triple(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)(g:ℝ)
 (s t:SixAxis)(a b:ι):
 Yukawa B g t b*(Yukawa B g s a)ᴴ*Yukawa B g t b=
 (g:ℂ)^3 • ((rho t*(rho s)ᴴ*rho t) ⊗ₖ (colorYukawa B b*colorYukawa B a*colorYukawa B b)):=by
 rw [Ydagger B herm]
 unfold Yukawa
 simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←Matrix.mul_kronecker_mul]
 rw [pow_succ,pow_two,mul_assoc (g:ℂ) (g:ℂ) (g:ℂ)]
lemma separated_yukawa_sums(R:SixAxis→Matrix (Fin 4) (Fin 4) ℂ)(C:ι→Matrix ι ι ℂ):
 (∑s:SixAxis,∑a:ι,R s ⊗ₖ C a)=(∑s:SixAxis,R s) ⊗ₖ (∑a:ι,C a):=by
 ext ⟨i,b⟩ ⟨j,c⟩
 simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.mul_sum,Finset.sum_mul]
 rw [Finset.sum_comm]
def Ytriple(B:TraceBasis N ι)(g:ℝ)(s:SixAxis)(a:ι):YMat ι:=
 ∑t:SixAxis,∑b:ι,Yukawa B g t b*(Yukawa B g s a)ᴴ*Yukawa B g t b
theorem actual_Ytriple(h:0<N)(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)
 (g:ℝ)(s:SixAxis)(a:ι):Ytriple B g s a=(-2*(g:ℂ)^2*(N:ℂ)) • Yukawa B g s a:=by
 unfold Ytriple
 simp only [yukawa_triple B herm,←Finset.smul_sum]
 rw [separated_yukawa_sums,rho_sum_sandwich,actual_color_sandwich h B]
 unfold Yukawa
 ext ⟨i,b⟩ ⟨j,c⟩
 simp only [Matrix.smul_apply,Matrix.kronecker_apply,smul_eq_mul]
 ring
#print axioms yukawa_triple
#print axioms actual_Ytriple
end AdS5CFT4.SUSY.TwoLoop
