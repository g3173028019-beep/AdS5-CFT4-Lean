import AdS5CFT4.Protected.BKSDirichletMeasuredCubic
import AdS5CFT4.Protected.BKSTotalGaussTracePacket
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D4)
open scoped Classical BigOperators
variable {N:ℕ}
lemma dirichlet_inner_neg(F G:Poly 2 N):Gaussian.inner (-F) G= -Gaussian.inner F G:=by
 have Z:Gaussian.inner (0:Poly 2 N) G=0:=by simp [Gaussian.inner_coeff]
 simpa only [zero_sub,Z] using AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left (0:Poly 2 N) F G
theorem actual_BKS_D4_gauss_Gram(F:Poly 2 N)(h:∀u v:Fin N,totalGauss u v F=0):
 Gaussian.inner (D4 F) F= -2*((∑i:Fin N,∑j:Fin N,Gaussian.inner (cubicLowRead 0 i j F) (cubicLowRead 0 i j F))+(∑i:Fin N,∑j:Fin N,Gaussian.inner (cubicLowRead 1 i j F) (cubicLowRead 1 i j F))):=by
 rw [actual_BKS_D4_gauss_direct F h,actual_bksDirect_cubicAdjacency,actual_bksDirect_cubicAdjacency]
 have T: -2*(cubicAdjacency 0 F+cubicAdjacency 1 F)= -(2•(cubicAdjacency 0 F+cubicAdjacency 1 F)):=by simp only [nsmul_eq_mul];ring
 rw [T,dirichlet_inner_neg,inner_nsmul_actual,AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,actual_cubic_Gram,actual_cubic_Gram]
 norm_num <;>ring
def bksCubicEnergy(c:Fin 2)(F:Poly 2 N):ℝ:=∑i:Fin N,∑j:Fin N,(Gaussian.inner (cubicLowRead c i j F) (cubicLowRead c i j F)).re
lemma cubicEnergy_nonneg(c:Fin 2)(F:Poly 2 N):0≤bksCubicEnergy c F:=by unfold bksCubicEnergy;exact sum_nonneg (fun i _=>sum_nonneg (fun j _=>AdS5CFT4.Perturbative.HolomorphicFterm.gaussian_nonneg _))
theorem actual_BKS_D4_gauss_re(F:Poly 2 N)(h:∀u v:Fin N,totalGauss u v F=0):
 (Gaussian.inner (D4 F) F).re= -2*(bksCubicEnergy 0 F+bksCubicEnergy 1 F):=by
 rw [actual_BKS_D4_gauss_Gram F h]
 have T(z:ℂ):((-2:ℂ)*z).re=(-2:ℝ)*z.re:=by norm_num [Complex.mul_re]
 rw [T,Complex.add_re]
 simp only [Complex.re_sum,bksCubicEnergy]
theorem actual_BKS_D4_gauss_nonpos(F:Poly 2 N)(h:∀u v:Fin N,totalGauss u v F=0):(Gaussian.inner (D4 F) F).re≤0:=by
 rw [actual_BKS_D4_gauss_re F h];linarith [cubicEnergy_nonneg 0 F,cubicEnergy_nonneg 1 F]
theorem actual_BKS_D4_trace_packet{ι:Type*}[Fintype ι](b:Bool)(c:ι→ℂ)(words:ι→List (List (Fin 2))):
 let F:=∑i:ι,C (c i)*gaugeMultiTrace N b (words i)
 (Gaussian.inner (D4 F) F).re= -2*(bksCubicEnergy 0 F+bksCubicEnergy 1 F) ∧ (Gaussian.inner (D4 F) F).re≤0:=by
 let F:=∑i:ι,C (c i)*gaugeMultiTrace N b (words i)
 have H(u v:Fin N):totalGauss u v F=0:=actual_gauss_trace_packet b c words u v
 exact ⟨actual_BKS_D4_gauss_re F H,actual_BKS_D4_gauss_nonpos F H⟩
#print axioms actual_BKS_D4_gauss_Gram
#print axioms actual_BKS_D4_gauss_nonpos
#print axioms actual_BKS_D4_trace_packet
end AdS5CFT4.Protected.TwoLoopBPS
