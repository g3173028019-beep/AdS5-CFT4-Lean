import AdS5CFT4.Protected.QuarterMixedEuler
import AdS5CFT4.Protected.QuarterMixedGram
/-! Actual finite-rank nonextremal mixed protected/nonprotected
quartic three-point structure, with two X bridges to each heavy
state and two Y bridges between them. The light source is the
literal raw double trace (Tr X²)²; the two heavy states are
center-free. Centered light normalization is kept separate. -/
noncomputable section
namespace AdS5CFT4.Protected.QuarterMixed
open Matrix Finset MvPolynomial Complex
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.Quarter AdS5CFT4.Protected
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped ComplexConjugate

def swapE{N:ℕ}(e:Edge N):Edge N:=(e.2,e.1)
def lapSource{N:ℕ}(F:P N):ℂ:=
 ∑e:Edge N,∑g:Edge N,actualQuartet e (swapE e) g (swapE g) F (Dpoly N)
def crossedSource{N:ℕ}(F:P N):ℂ:=
 ∑e:Edge N,∑f:Edge N,actualQuartet e f e f F (Dpoly N)
def doubleSource{N:ℕ}(F:P N):ℂ:=2*lapSource F+4*crossedSource F

lemma actual_lap_hess{N:ℕ}(F:P N): (∑e:Edge N,Hx e (swapE e) F)=lapX F:=by
 rw [Fintype.sum_prod_type];rfl

theorem actual_lap_source{N:ℕ}(F:P N):lapSource F=Gaussian.inner (lapX F) (lapX (Dpoly N)):=by
 unfold lapSource
 simp_rw [actual_quartet_sameY _ _ _ _ F (Dpoly N) (desc_hessian_shared _ _),←inner_sum_left]
 rw [←inner_sum_right,actual_lap_hess,actual_lap_hess]

theorem actual_crossed_source{N:ℕ}(F:P N):crossedSource F=2*Gaussian.inner F (Dpoly N):=by
 unfold crossedSource
 simp_rw [actual_quartet_sameY _ _ _ _ F (Dpoly N) (desc_hessian_shared _ _)]
 exact true_crossed_hessian F

/-- Literal polarization of the physical light polynomial:
u²v² carries 2 Tr(A²)Tr(B²)+4(TrAB)². In the measured
Wick triangle A represents the conjugate-transposed bridge
matrix, hence AB pairs identical original color entries. -/
theorem actual_light_polarization{N:ℕ}(A B:Mat (Fin N) ℂ)(u v:ℂ):
 (((u•A+v•B)*(u•A+v•B)).trace)^2=
 u^4*((A*A).trace)^2+4*u^3*v*(A*A).trace*(A*B).trace+
 u^2*v^2*(2*(A*A).trace*(B*B).trace+4*((A*B).trace)^2)+
 4*u*v^3*(A*B).trace*(B*B).trace+v^4*((B*B).trace)^2:=by
 simp only [mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
 rw [Matrix.trace_mul_comm B A]
 ring

theorem physical_mixed_PD(N:ℕ)(hN:0<N):
 doubleSource (physicalP N)=16*(N:ℂ)*((N:ℂ)^2-1)*((N:ℂ)^2-4):=by
 unfold doubleSource
 rw [actual_lap_source,actual_crossed_source,actual_PD_orthogonal,
   actual_P_lap N hN.ne',actual_D_lap N hN.ne',inner_scalarL,inner_scalarR,actual_Ytwo_norm N hN]
 simp only [map_mul,map_pow,map_sub,map_ofNat,map_natCast]
 ring

theorem actual_selected_raw_OPE_square(N:ℕ)(hN:3≤N):
 (normSq (doubleSource (physicalP N))) /
 ((Gaussian.inner (physicalP N) (physicalP N)).re*
  (Gaussian.inner (Dpoly N) (Dpoly N)).re*
  (Gaussian.inner (TraceSplit.tr N 2*TraceSplit.tr N 2) (TraceSplit.tr N 2*TraceSplit.tr N 2)).re)=
 16*((N:ℝ)^2-4)/(9*(N:ℝ)^2*((N:ℝ)^2+2)):=by
 rw [physical_mixed_PD N (by omega),actual_norm N (by omega),actual_D_norm,OneBridge.raw_double_norm]
 have A:(3:ℝ)≤(N:ℝ):=by exact_mod_cast hN
 have B:(N:ℝ)^2-1≠0:=ne_of_gt (by nlinarith [sq_nonneg ((N:ℝ)-3)])
 have C:(N:ℝ)^2-4≠0:=ne_of_gt (by nlinarith [sq_nonneg ((N:ℝ)-3)])
 have M:16*(N:ℂ)*((N:ℂ)^2-1)*((N:ℂ)^2-4)=
   ((16*(N:ℝ)*((N:ℝ)^2-1)*((N:ℝ)^2-4):ℝ):ℂ):=by push_cast;rfl
 have P0:6*((N:ℂ)^2-1)*((N:ℂ)^2-4)=((6*((N:ℝ)^2-1)*((N:ℝ)^2-4):ℝ):ℂ):=by push_cast;rfl
 have D0:3*(N:ℂ)^2*((N:ℂ)^2-1)=((3*(N:ℝ)^2*((N:ℝ)^2-1):ℝ):ℂ):=by push_cast;rfl
 have L0:8*(N:ℂ)^2*((N:ℂ)^2+2)=((8*(N:ℝ)^2*((N:ℝ)^2+2):ℝ):ℂ):=by push_cast;rfl
 rw [M,P0,D0,L0,normSq_ofReal,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re]
 field_simp [B,C,show (N:ℝ)≠0 by positivity,show (N:ℝ)^2+2≠0 by positivity]
 ring

#print axioms actual_light_polarization
#print axioms physical_mixed_PD
#print axioms actual_selected_raw_OPE_square
end AdS5CFT4.Protected.QuarterMixed
