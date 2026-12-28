import AdS5CFT4.Protected.TracelessFlavorTrace
import AdS5CFT4.Protected.JointGaussianTrace

/-! Actual finite-rank centered N=4 one-bridge nonextremal Gaussian
three-point family. Every occurrence of X,Y,Z is projected by the
orthogonal trace subtraction in the original three independent
complex matrix measures. Summing all positions on the long and short
cycles gives the exact SU(N) Gram combination rather than the raw
U(N) coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset MeasureTheory
open AdS5CFT4.Protected.FlavorWick (actual_sum_erase)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open scoped ComplexConjugate Classical
variable {N:ℕ}

def projectVertex (A:PM N):PM N:=A-(C ((N:ℂ)⁻¹)*Matrix.trace A) • 1
lemma eval_projectVertex(z:ZLabel N→ℂ)(A:PM N):
 (eval z).mapMatrix (projectVertex A)=tracelessPart ((eval z).mapMatrix A):=by
 have H:eval z (Matrix.trace A)=Matrix.trace ((eval z).mapMatrix A):=by rw [AddMonoidHom.map_trace];rfl
 ext i j
 by_cases h:i=j
 · subst j;simp [projectVertex,tracelessPart,H,div_eq_mul_inv,mul_comm]
 · simp [projectVertex,tracelessPart,Matrix.one_apply_ne h]

def centeredShortL(r:ℕ)(w:Joint N):ℂ:=Matrix.trace (tracelessPart (readMatrix N w.2)*(centeredFlavor w.1 false)^r)
def centeredShortR(q:ℕ)(w:Joint N):ℂ:=Matrix.trace ((tracelessPart (readMatrix N w.2))ᴴ*(centeredFlavor w.1 true)^q)
def centeredDensity(r q:ℕ)(w:Joint N):ℂ:=
 conj (Matrix.trace ((centeredFlavor w.1 false+centeredFlavor w.1 true)^(r+q)))*centeredShortL r w*centeredShortR q w

lemma actual_density(r q:ℕ)(w:Joint N):
 centeredDensity r q w=jointPolyDensity (outgoing N (r+q)) (projectVertex ((tFlavor N false)^r)) (projectVertex ((tFlavor N true)^q)) w:=by
 unfold centeredDensity centeredShortL centeredShortR jointPolyDensity
 rw [eval_outgoing,eval_projectVertex,eval_projectVertex,map_pow,map_pow,eval_tFlavor,eval_tFlavor,adjoint_center,trace_move_center,trace_move_center]

theorem centered_L1(N r q:ℕ):Integrable (centeredDensity (N:=N) r q) (jointLaw N):=by
 rw [funext (actual_density (N:=N) r q)]
 exact joint_poly_L1 _ _ _

lemma vertex_projection_pair(hN:0<N)(r q:ℕ):
 Matrix.trace (projectVertex ((tFlavor N false)^r)*projectVertex ((tFlavor N true)^q))=incoming N r q:=by
 apply MvPolynomial.funext;intro z
 rw [eval_incoming,AddMonoidHom.map_trace]
 change Matrix.trace ((eval z).mapMatrix (projectVertex ((tFlavor N false)^r)*projectVertex ((tFlavor N true)^q)))=_
 rw [map_mul,eval_projectVertex,eval_projectVertex,map_pow,map_pow,eval_tFlavor,eval_tFlavor,trace_projector_pair hN]

def measuredSU(N r q:ℕ):ℂ:=((r:ℂ)+1)*((q:ℂ)+1)*∫w,centeredDensity (N:=N) r q w ∂jointLaw N

theorem exact_SU(hN:0<N)(r q:ℕ):
 measuredSU N r q=((r:ℂ)+1)*((q:ℂ)+1)*
 (Gaussian.inner (tTrace N (r+q)) (tTrace N (r+q))-
 Gaussian.inner (tTrace N (r+q)) (tTrace N r*tTrace N q)/(N:ℂ)):=by
 unfold measuredSU
 simp_rw [actual_density]
 rw [measured_joint_poly,vertex_projection_pair hN,outgoing,actual_sum_erase,erase_incoming]
 rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right, show C ((N:ℂ)⁻¹)*tTrace N r*tTrace N q=C ((N:ℂ)⁻¹)*(tTrace N r*tTrace N q) by ring,inner_scalarR]
 ring

#print axioms centered_L1
#print axioms exact_SU
end AdS5CFT4.Protected.OneBridge
