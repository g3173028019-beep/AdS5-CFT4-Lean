import AdS5CFT4.SUSY.N4YukawaFlowSandwich
/-! Schienbein, Staub, Steudtner, Svirina,
arXiv:1809.06797 / Nucl.Phys.B 939 (2019), Eqs.(5.5),(5.6),(5.11):
the general one-loop matrix Yukawa beta, without its common
(4π)^{-2} factor. κ=1/2 for four actual Weyl flavours. Fix the
scalar/flavour tensor and allow the common Yukawa coefficient y
to differ from g; then derive the matrix flow, not only β_g=0
on the supersymmetric line. General perturbative RGE input. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwoLoop
open Matrix BigOperators AdS5CFT4.Perturbative.QuarticAdjoint
open scoped Matrix
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def YscalarCorrection(B:TraceBasis N ι)(y:ℝ)(s:SixAxis)(a:ι):YMat ι:=
 ∑t:SixAxis,∑b:ι,Y2S B y s t a b • Yukawa B y t b
theorem actual_scalar_correction(h:0<N)(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)
 (y:ℝ)(s:SixAxis)(a:ι):
 YscalarCorrection B y s a=(4*(y:ℂ)^2*(N:ℂ)) • Yukawa B y s a:=by
 unfold YscalarCorrection
 simp_rw [actual_Y2S h B herm,ite_smul,zero_smul]
 have H(t:SixAxis):(∑b:ι,if s=t ∧ a=b then (4*(y:ℂ)^2*(N:ℂ)) • Yukawa B y t b else 0)=
   if s=t then (4*(y:ℂ)^2*(N:ℂ)) • Yukawa B y t a else 0:=by
  by_cases E:s=t <;>simp [E]
 simp_rw [H]
 simp

def YukawaBeta1(B:TraceBasis N ι)(g y:ℝ)(s:SixAxis)(a:ι):YMat ι:=
 (1/2:ℂ) • (Y2R B y*Yukawa B y s a+Yukawa B y s a*Y2L B y)+
 (2:ℂ) • Ytriple B y s a+YscalarCorrection B y s a-
 (3*(g:ℂ)^2) • (C2F B*Yukawa B y s a+Yukawa B y s a*C2F B)

theorem actual_Yukawa_flow(h:0<N)(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)
 (g y:ℝ)(s:SixAxis)(a:ι):
 YukawaBeta1 B g y s a=(6*(N:ℂ)*((y:ℂ)^2-(g:ℂ)^2)) • Yukawa B y s a:=by
 unfold YukawaBeta1
 rw [actual_Y2R h B herm,actual_Y2L h B herm,actual_Ytriple h B herm,
    actual_scalar_correction h B herm]
 unfold C2F
 simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
 module
theorem actual_SUSY_Yukawa_fixed(h:0<N)(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)
 (g:ℝ)(s:SixAxis)(a:ι):YukawaBeta1 B g g s a=0:=by
 rw [actual_Yukawa_flow h B herm,sub_self,mul_zero,zero_smul]
#print axioms actual_scalar_correction
#print axioms actual_Yukawa_flow
#print axioms actual_SUSY_Yukawa_fixed
end AdS5CFT4.SUSY.TwoLoop
