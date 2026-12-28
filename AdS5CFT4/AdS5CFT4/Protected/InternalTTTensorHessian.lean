import AdS5CFT4.Protected.InternalTTRoughCovector
import AdS5CFT4.Protected.InternalTTTensorContractions
/-! Literal covariant Hessian of the symmetric rank-one angular
tensor. The two cross-gradient terms are retained, including
all three Christoffel terms for the differentiated rank-two
tensor. No scalar-harmonic Laplacian is inserted in its place. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm

def covTensor(L:ℝ)(a i k:Idx)(y:Chart):ℂ:=
 partDeriv (tensor i k) y a-
 (∑j:Idx,gamma L a i j y*tensor j k y)-
 (∑j:Idx,gamma L a k j y*tensor i j y)

theorem tensor_pd(a i k:Idx)(y:Chart):
 partDeriv (tensor i k) y a=omega i y*partDeriv (omega k) y a+
  omega k y*partDeriv (omega i) y a:=by
 unfold tensor
 exact pd_mul (omega i) (omega k) y a (omega_smooth i y) (omega_smooth k y)

lemma actual_tensor_cov(L:ℝ)(a i k:Idx)(y:Chart):
 covTensor L a i k y=covOmega L a i y*omega k y+omega i y*covOmega L a k y:=by
 unfold covTensor
 rw [tensor_pd]
 unfold tensor
 have A:(∑j:Idx,gamma L a i j y*(omega j y*omega k y))=
  (∑j:Idx,gamma L a i j y*omega j y)*omega k y:=by
   rw [sum_mul];apply sum_congr rfl;intro j _;ring
 have B:(∑j:Idx,gamma L a k j y*(omega i y*omega j y))=
  omega i y*(∑j:Idx,gamma L a k j y*omega j y):=by
   rw [mul_sum];apply sum_congr rfl;intro j _;ring
 rw [A,B]
 unfold covOmega
 ring

lemma covOmega_smooth{L:ℝ}(hL:0<L)(j i:Idx)(y:Chart):
 DifferentiableAt ℝ (covOmega L j i) y:=by
 rw [show covOmega L j i=dOmega j i by funext y;exact actual_covOmega hL j i y]
 exact dOmega_smooth j i y

def cov2Tensor(L:ℝ)(b a i k:Idx)(y:Chart):ℂ:=
 partDeriv (covTensor L a i k) y b-
 (∑j:Idx,gamma L b a j y*covTensor L j i k y)-
 (∑j:Idx,gamma L b i j y*covTensor L a j k y)-
 (∑j:Idx,gamma L b k j y*covTensor L a i j y)

lemma split_contraction(c f g:Idx→ℂ)(u v:ℂ):
 (∑j:Idx,c j*(f j*u+v*g j))=
 (∑j:Idx,c j*f j)*u+v*(∑j:Idx,c j*g j):=by
 rw [sum_mul,mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro j _;ring

theorem actual_cov2Tensor{L:ℝ}(hL:0<L)(b a i k:Idx)(y:Chart):
 cov2Tensor L b a i k y=
 cov2Omega L b a i y*omega k y+omega i y*cov2Omega L b a k y+
 covOmega L a i y*covOmega L b k y+covOmega L b i y*covOmega L a k y:=by
 unfold cov2Tensor
 have E:covTensor L a i k=fun z=>covOmega L a i z*omega k z+omega i z*covOmega L a k z:=by
   funext z;exact actual_tensor_cov L a i k z
 rw [E]
 rw [pd_add (fun z=>covOmega L a i z*omega k z) (fun z=>omega i z*covOmega L a k z) y b
   ((covOmega_smooth hL a i y).mul (omega_smooth k y)) ((omega_smooth i y).mul (covOmega_smooth hL a k y)),
  pd_mul (covOmega L a i) (omega k) y b (covOmega_smooth hL a i y) (omega_smooth k y),
  pd_mul (omega i) (covOmega L a k) y b (omega_smooth i y) (covOmega_smooth hL a k y)]
 simp_rw [actual_tensor_cov]
 rw [split_contraction (fun j=>gamma L b a j y) (fun j=>covOmega L j i y) (fun j=>covOmega L j k y) (omega k y) (omega i y)]
 have F:(∑j:Idx,gamma L b i j y*(covOmega L a j y*omega k y+omega j y*covOmega L a k y))=
  (∑j:Idx,gamma L b i j y*covOmega L a j y)*omega k y+
    (∑j:Idx,gamma L b i j y*omega j y)*covOmega L a k y:=by
   rw [sum_mul,sum_mul,←sum_add_distrib];apply sum_congr rfl;intro j _;ring
 have G:(∑j:Idx,gamma L b k j y*(covOmega L a i y*omega j y+omega i y*covOmega L a j y))=
  covOmega L a i y*(∑j:Idx,gamma L b k j y*omega j y)+
  omega i y*(∑j:Idx,gamma L b k j y*covOmega L a j y):=by
   rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro j _;ring
 rw [F,G]
 unfold cov2Omega
 change _=
   (partDeriv (covOmega L a i) y b-_ - _)*omega k y+
    omega i y*(partDeriv (covOmega L a k) y b-_ - _)+
    covOmega L a i y*(partDeriv (omega k) y b-∑j:Idx,gamma L b k j y*omega j y)+
    (partDeriv (omega i) y b-∑j:Idx,gamma L b i j y*omega j y)*covOmega L a k y
 ring

def tensorRough(L:ℝ)(i k:Idx)(y:Chart):ℂ:=
 ∑a:Idx,∑b:Idx,inverse L a b y*cov2Tensor L a b i k y

theorem actual_rough_tensor{L:ℝ}(hL:0<L)(i k:Idx)(y:Chart):
 tensorRough L i k y= -(10/(L:ℂ)^2)*tensor i k y:=by
 unfold tensorRough
 simp_rw [actual_cov2Tensor hL]
 have E: (∑a:Idx,∑b:Idx,inverse L a b y*
   (cov2Omega L a b i y*omega k y+omega i y*cov2Omega L a b k y+
    covOmega L b i y*covOmega L a k y+covOmega L a i y*covOmega L b k y))=
   roughOmega L i y*omega k y+omega i y*roughOmega L k y+
   crossDerivative L k i y+crossDerivative L i k y:=by
   unfold roughOmega crossDerivative
   simp_rw [sum_mul,mul_sum,←sum_add_distrib]
   apply sum_congr rfl;intro a _
   apply sum_congr rfl;intro b _
   ring
 rw [E,actual_rough_omega hL,actual_rough_omega hL,actual_cross_derivative hL,actual_cross_derivative hL]
 unfold tensor
 ring

#print axioms actual_cov2Tensor
#print axioms actual_rough_tensor
end AdS5CFT4.Protected.KK.InternalTT
