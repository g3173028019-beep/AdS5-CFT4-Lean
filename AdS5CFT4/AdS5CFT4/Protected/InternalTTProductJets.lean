import AdS5CFT4.Protected.InternalTTScalarRough
/-! Actual scalar multiplication of the internal TT tensor and both
covariant jets. The true product rules retain all connection and
cross-gradient terms; no abstract eigenfunction multiplication is
postulated. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm

def scaledTensor(f:Chart→ℂ)(i k:Idx)(y:Chart):ℂ:=f y*tensor i k y
def scaledCov(L:ℝ)(f:Chart→ℂ)(a i k:Idx)(y:Chart):ℂ:=
 partDeriv (scaledTensor f i k) y a-
 (∑j:Idx,gamma L a i j y*scaledTensor f j k y)-
 (∑j:Idx,gamma L a k j y*scaledTensor f i j y)
def scaledCov2(L:ℝ)(f:Chart→ℂ)(b a i k:Idx)(y:Chart):ℂ:=
 partDeriv (scaledCov L f a i k) y b-
 (∑j:Idx,gamma L b a j y*scaledCov L f j i k y)-
 (∑j:Idx,gamma L b i j y*scaledCov L f a j k y)-
 (∑j:Idx,gamma L b k j y*scaledCov L f a i j y)

lemma tensor_smooth(i k:Idx)(y:Chart):DifferentiableAt ℝ (tensor i k) y:=by
 unfold tensor;exact (omega_smooth i y).mul (omega_smooth k y)
lemma covTensor_smooth{L:ℝ}(hL:0<L)(a i k:Idx)(y:Chart):DifferentiableAt ℝ (covTensor L a i k) y:=by
 rw [show covTensor L a i k=fun y=>covOmega L a i y*omega k y+omega i y*covOmega L a k y by
   funext y;exact actual_tensor_cov L a i k y]
 exact ((covOmega_smooth hL a i y).mul (omega_smooth k y)).add
   ((omega_smooth i y).mul (covOmega_smooth hL a k y))

theorem actual_scaled_cov(L:ℝ)(f:Chart→ℂ)(D:∀y,DifferentiableAt ℝ f y)(a i k:Idx)(y:Chart):
 scaledCov L f a i k y=partDeriv f y a*tensor i k y+f y*covTensor L a i k y:=by
 unfold scaledCov scaledTensor
 rw [pd_mul f (tensor i k) y a (D y) (tensor_smooth i k y)]
 have A:(∑j:Idx,gamma L a i j y*(f y*tensor j k y))=
  f y*(∑j:Idx,gamma L a i j y*tensor j k y):=by
  rw [mul_sum];apply sum_congr rfl;intro j _;ring
 have B:(∑j:Idx,gamma L a k j y*(f y*tensor i j y))=
  f y*(∑j:Idx,gamma L a k j y*tensor i j y):=by
  rw [mul_sum];apply sum_congr rfl;intro j _;ring
 rw [A,B]
 unfold covTensor
 ring

theorem actual_scaled_cov2{L:ℝ}(hL:0<L)(f:Chart→ℂ)(D:∀y,DifferentiableAt ℝ f y)
 (D2:∀a y,DifferentiableAt ℝ (fun z=>partDeriv f z a) y)(b a i k:Idx)(y:Chart):
 scaledCov2 L f b a i k y=
 scalarHess L f b a y*tensor i k y+partDeriv f y a*covTensor L b i k y+
 partDeriv f y b*covTensor L a i k y+f y*cov2Tensor L b a i k y:=by
 unfold scaledCov2
 have E:scaledCov L f a i k=fun z=>partDeriv f z a*tensor i k z+f z*covTensor L a i k z:=by
   funext z;exact actual_scaled_cov L f D a i k z
 rw [E]
 rw [pd_add (fun z=>partDeriv f z a*tensor i k z) (fun z=>f z*covTensor L a i k z) y b
       ((D2 a y).mul (tensor_smooth i k y)) ((D y).mul (covTensor_smooth hL a i k y)),
     pd_mul (fun z=>partDeriv f z a) (tensor i k) y b (D2 a y) (tensor_smooth i k y),
     pd_mul f (covTensor L a i k) y b (D y) (covTensor_smooth hL a i k y)]
 simp_rw [actual_scaled_cov L f D]
 have A:(∑j:Idx,gamma L b a j y*(partDeriv f y j*tensor i k y+f y*covTensor L j i k y))=
   (∑j:Idx,gamma L b a j y*partDeriv f y j)*tensor i k y+
   f y*(∑j:Idx,gamma L b a j y*covTensor L j i k y):=
    split_contraction _ _ _ _ _
 have B:(∑j:Idx,gamma L b i j y*(partDeriv f y a*tensor j k y+f y*covTensor L a j k y))=
   partDeriv f y a*(∑j:Idx,gamma L b i j y*tensor j k y)+
   f y*(∑j:Idx,gamma L b i j y*covTensor L a j k y):=by
   rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro j _;ring
 have C:(∑j:Idx,gamma L b k j y*(partDeriv f y a*tensor i j y+f y*covTensor L a i j y))=
   partDeriv f y a*(∑j:Idx,gamma L b k j y*tensor i j y)+
   f y*(∑j:Idx,gamma L b k j y*covTensor L a i j y):=by
   rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro j _;ring
 rw [A,B,C]
 unfold scalarHess cov2Tensor
 -- Leave the differentiated covTensor term intact; expand only the other copy.
 have F:covTensor L b i k y=partDeriv (tensor i k) y b-
    (∑j:Idx,gamma L b i j y*tensor j k y)-
    (∑j:Idx,gamma L b k j y*tensor i j y):=rfl
 rw [F]
 ring

def scaledTensorTrace(L:ℝ)(f:Chart→ℂ)(y:Chart):ℂ:=
 ∑i:Idx,∑j:Idx,inverse L i j y*scaledTensor f i j y
def scaledTensorDiv(L:ℝ)(f:Chart→ℂ)(k:Idx)(y:Chart):ℂ:=
 ∑i:Idx,∑j:Idx,inverse L i j y*scaledCov L f i j k y
def scaledTensorRough(L:ℝ)(f:Chart→ℂ)(i k:Idx)(y:Chart):ℂ:=
 ∑a:Idx,∑b:Idx,inverse L a b y*scaledCov2 L f a b i k y
def mixedGradient(L:ℝ)(f:Chart→ℂ)(i k:Idx)(y:Chart):ℂ:=
 ∑a:Idx,∑b:Idx,inverse L a b y*partDeriv f y a*covTensor L b i k y

theorem scaled_rough_product{L:ℝ}(hL:0<L)(f:Chart→ℂ)(D:∀y,DifferentiableAt ℝ f y)
 (D2:∀a y,DifferentiableAt ℝ (fun z=>partDeriv f z a) y)(i k:Idx)(y:Chart):
 scaledTensorRough L f i k y=scalarRough L f y*tensor i k y+
  2*mixedGradient L f i k y+f y*tensorRough L i k y:=by
 unfold scaledTensorRough scalarRough mixedGradient tensorRough
 rw [inverse_trace,inverse_trace,inverse_contract,inverse_trace]
 simp_rw [actual_scaled_cov2 hL f D D2]
 simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
 ring

#print axioms actual_scaled_cov
#print axioms actual_scaled_cov2
#print axioms scaled_rough_product
end AdS5CFT4.Protected.KK.InternalTT
