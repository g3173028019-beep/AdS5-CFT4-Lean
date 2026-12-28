import AdS5CFT4.SUSY.N4TwoLoopYukawa
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! Apply the standard general two-loop gauge beta function with
its physical scheme/input made explicit. Luo, Wang, Xiao,
arXiv:hep-ph/0211440v3, Eqs.(2),(30),(31): real scalars, complex
two-component Weyl fermions κ=1/2, interaction
−1/2(Y^a_jk ψ_j ζ ψ_k φ_a+h.c.). The already measured Yukawa
tensor gives Y4 rather than inserting its value into the
generic gauge formula. This is not a derivation of the loop
integrals, the all-loop beta theorem, or nonperturbative SYM. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwoLoop
open Matrix BigOperators AdS5CFT4.Perturbative.QuarticAdjoint
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def indexF(B:TraceBasis N ι)(a:ι):ℂ:=
 ∑f:Fin 4,(colorYukawa B a*colorYukawa B a).trace
def indexS(B:TraceBasis N ι)(a:ι):ℂ:=
 ∑s:SixAxis,(colorYukawa B a*colorYukawa B a).trace
theorem actual_indexF(h:0<N)(B:TraceBasis N ι)(a:ι):indexF B a=4*(N:ℂ):=by
 simp [indexF,colorYukawa_trace_sq h B,nsmul_eq_mul]
theorem actual_indexS(h:0<N)(B:TraceBasis N ι)(a:ι):indexS B a=6*(N:ℂ):=by
 simp [indexS,colorYukawa_trace_sq h B,nsmul_eq_mul]

def genericB0(CA SF SS:ℂ):ℂ:=(11/3)*CA-(4/3)*(1/2)*SF-(1/6)*SS
def genericB1(CA CF CS SF SS:ℂ):ℂ:=(34/3)*CA^2-(1/2)*(4*CF+(20/3)*CA)*SF-
 (2*CS+CA/3)*SS
def betaThroughTwoLoops(g CA CF CS SF SS y:ℂ):ℂ:=
 -g^3/(4*(Real.pi:ℂ))^2*(genericB0 CA SF SS+(2*(1/2))/(4*(Real.pi:ℂ))^2*y)-
 g^5/(4*(Real.pi:ℂ))^4*genericB1 CA CF CS SF SS

theorem measured_B0(h:0<N)(B:TraceBasis N ι)(a:ι):
 genericB0 (N:ℂ) (indexF B a) (indexS B a)=0:=by
 rw [actual_indexF h B,actual_indexS h B]
 unfold genericB0;ring
theorem measured_B1_matter(h:0<N)(B:TraceBasis N ι)(a:ι):
 genericB1 (N:ℂ) (N:ℂ) (N:ℂ) (indexF B a) (indexS B a)= -24*(N:ℂ)^2:=by
 rw [actual_indexF h B,actual_indexS h B]
 unfold genericB1;ring
theorem actual_two_loop_beta_zero(h:1<N)(B:TraceBasis N ι)(herm:∀a,(B.T a)ᴴ=B.T a)
 (a:ι)(g:ℝ):
 betaThroughTwoLoops (g:ℂ) (N:ℂ) (N:ℂ) (N:ℂ) (indexF B a) (indexS B a) (Y4 B g)=0:=by
 unfold betaThroughTwoLoops
 rw [measured_B0 (by omega : 0<N) B a,measured_B1_matter (by omega : 0<N) B a,
     actual_N4_Y4 h B herm g]
 have pi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 field_simp
 <;>ring
#print axioms measured_B0
#print axioms measured_B1_matter
#print axioms actual_two_loop_beta_zero
end AdS5CFT4.SUSY.TwoLoop
