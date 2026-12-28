import AdS5CFT4.Protected.InternalTTProductJets
/-! Explicit highest-weight tensor for every k≥3: multiply the
true null Killing tensor by the actual degree k−2 scalar harmonic.
Trace, transversality and rough eigenvalue are genuine differentiated
chart statements. The k=2 seed is the separately checked old mode. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm
open AdS5CFT4.Moduli.IIB.RR

lemma selectedY_smooth(n:ℕ)(y:Chart):DifferentiableAt ℝ (selectedY n) y:=smooth_term n n y

theorem actual_mixed_gradient{L:ℝ}(hL:0<L)(n:ℕ)(i k:Idx)(y:Chart):
 mixedGradient L (selectedY (n+1)) i k y=
 -2*((n:ℂ)+1)/(L:ℂ)^2*selectedY (n+1) y*tensor i k y:=by
 unfold mixedGradient
 simp_rw [actual_tensor_cov]
 have E:(∑a:Idx,∑b:Idx,inverse L a b y*partDeriv (selectedY (n+1)) y a*
    (covOmega L b i y*omega k y+omega i y*covOmega L b k y))=
  (∑a:Idx,∑b:Idx,inverse L a b y*partDeriv (selectedY (n+1)) y a*covOmega L b i y)*omega k y+
  omega i y*(∑a:Idx,∑b:Idx,inverse L a b y*partDeriv (selectedY (n+1)) y a*covOmega L b k y):=by
   simp_rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
   apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring
 rw [E,actual_scalar_covOmega hL,actual_scalar_covOmega hL]
 unfold tensor
 ring

theorem higher_tt_trace(L:ℝ)(f:Chart→ℂ)(y:Chart):scaledTensorTrace L f y=0:=by
 unfold scaledTensorTrace scaledTensor
 have E:(∑i:Idx,∑j:Idx,inverse L i j y*(f y*tensor i j y))=f y*tensorTrace L y:=by
    unfold tensorTrace
    simp_rw [mul_sum]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
 rw [E,true_tensor_trace,mul_zero]

theorem higher_tt_div{L:ℝ}(hL:0<L)(n:ℕ)(k:Idx)(y:Chart):
 scaledTensorDiv L (selectedY (n+1)) k y=0:=by
 unfold scaledTensorDiv
 simp_rw [actual_scaled_cov L (selectedY (n+1)) (selectedY_smooth _)]
 have E:(∑i:Idx,∑j:Idx,inverse L i j y*
    (partDeriv (selectedY (n+1)) y i*tensor j k y+selectedY (n+1) y*covTensor L i j k y))=
  (∑i:Idx,∑j:Idx,inverse L i j y*partDeriv (selectedY (n+1)) y i*omega j y)*omega k y+
  selectedY (n+1) y*tensorDiv L k y:=by
   unfold tensorDiv tensor
   simp_rw [sum_mul,mul_sum,←sum_add_distrib]
   apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
 rw [E,scalar_omega_orthogonal,true_tensor_div hL,zero_mul,mul_zero,add_zero]

theorem higher_tt_rough{L:ℝ}(hL:0<L)(n:ℕ)(i k:Idx)(y:Chart):
 scaledTensorRough L (selectedY (n+1)) i k y=
 -(((n+3:ℕ):ℂ)*((n+7:ℕ):ℂ)-2)/(L:ℂ)^2*scaledTensor (selectedY (n+1)) i k y:=by
 rw [scaled_rough_product hL (selectedY (n+1)) (selectedY_smooth _) (selected_gradient_smooth n),
     actual_scalar_rough hL,actual_mixed_gradient hL,actual_rough_tensor hL]
 unfold scaledTensor
 push_cast
 ring

lemma selected_at_coordE(n:ℕ):selectedY n (coordE 0)=(1/2:ℂ)^n:=by
 unfold selectedY term invPower
 norm_num [numerator,denominator,zc,coordE,Fin.sum_univ_five]

def selectedTT(k:ℕ)(i j:Idx)(y:Chart):ℂ:=scaledTensor (selectedY (k-2)) i j y

theorem selected_TT_base(k:ℕ):selectedTT k 2 2 (coordE 0)=(1/2:ℂ)^(k-2):=by
 rw [selectedTT,scaledTensor,selected_at_coordE,tensor_nonzero,mul_one]

theorem selected_tt_all_grades{L:ℝ}(hL:0<L)(k:ℕ)(K:2≤k):
 selectedTT k 2 2 (coordE 0)≠0∧
 ∀y:Chart,scaledTensorTrace L (selectedY (k-2)) y=0∧
 (∀i:Idx,scaledTensorDiv L (selectedY (k-2)) i y=0)∧
 (∀i j:Idx,selectedTT k i j y=selectedTT k j i y∧
   scaledTensorRough L (selectedY (k-2)) i j y=
     -((k:ℂ)*((k:ℂ)+4)-2)/(L:ℂ)^2*selectedTT k i j y):=by
 refine ⟨by rw [selected_TT_base];exact pow_ne_zero _ (by norm_num),fun y=>⟨higher_tt_trace _ _ _,?_,?_⟩⟩
 · intro i
   by_cases H:k=2
   · subst k
     have f:selectedY 0=(fun _:Chart=>(1:ℂ)):=by funext y;simp [selectedY,term,invPower]
     have E:scaledTensor (selectedY (2-2))=tensor:=by
       funext i j z;simp [scaledTensor,f]
     unfold scaledTensorDiv scaledCov
     rw [E]
     exact true_tensor_div hL i y
   · obtain ⟨n,rfl⟩:∃n,k=n+3:=⟨k-3,by omega⟩
     rw [show n+3-2=n+1 by omega]
     exact higher_tt_div hL n i y
 · intro i j
   constructor
   · unfold selectedTT scaledTensor
     rw [tensor_symm i j]
   · by_cases H:k=2
     · subst k
       have f:selectedY 0=(fun _:Chart=>(1:ℂ)):=by funext y;simp [selectedY,term,invPower]
       have E:scaledTensor (selectedY (2-2))=tensor:=by
         funext i j z;simp [scaledTensor,f]
       have F:scaledCov L (selectedY (2-2))=covTensor L:=by
         funext a i j z;unfold scaledCov covTensor;rw [E]
       unfold scaledTensorRough scaledCov2 selectedTT
       rw [F,E]
       norm_num
       simpa only [tensorRough,cov2Tensor,neg_div] using actual_rough_tensor hL i j y
     · obtain ⟨n,rfl⟩:∃n,k=n+3:=⟨k-3,by omega⟩
       rw [show n+3-2=n+1 by omega]
       unfold selectedTT
       rw [show n+3-2=n+1 by omega,higher_tt_rough hL]
       push_cast
       ring

#print axioms higher_tt_rough
#print axioms selected_tt_all_grades
end AdS5CFT4.Protected.KK.InternalTT
