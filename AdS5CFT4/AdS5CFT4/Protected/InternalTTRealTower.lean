import AdS5CFT4.Protected.InternalTTAllHigherModes
/-! Genuine real internal tensor modes extracted from the complex
highest-weight family. Real projection commutes with the original
real Frechet derivatives and every round real Christoffel / metric
contraction. Their nonzero real seed and all differentiated TT
conditions therefore hold in the same physical chart. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm
open AdS5CFT4.Moduli.IIB.RR
open scoped ComplexConjugate

def realify(z:ℂ):ℂ:=((z.re:ℝ):ℂ)
def realOp:ℂ→L[ℝ]ℂ:=Complex.ofRealCLM.comp Complex.reCLM
lemma realify_add(x y:ℂ):realify (x+y)=realify x+realify y:=realOp.map_add _ _
lemma realify_sub(x y:ℂ):realify (x-y)=realify x-realify y:=realOp.map_sub _ _
lemma realify_sum{α:Type*}[Fintype α](f:α→ℂ):realify (∑i:α,f i)=∑i:α,realify (f i):=map_sum realOp f univ
lemma realify_zero:realify 0=0:=by simp [realify]

lemma realify_mul_real(c z:ℂ)(H:conj c=c):realify (c*z)=c*realify z:=by
 have T:=congrArg Complex.im H
 simp only [Complex.conj_im] at T
 have U:c.im=0:=by linarith
 apply Complex.ext <;>simp [realify,Complex.mul_re,Complex.mul_im,U]

lemma pd_realify(f:Chart→ℂ)(y:Chart)(a:Idx)(D:DifferentiableAt ℝ f y):
 partDeriv (fun z=>realify (f z)) y a=realify (partDeriv f y a):=by
 unfold partDeriv
 change fderiv ℝ (realOp∘f) y (basis a)=_
 rw [(realOp.hasFDerivAt.comp y D.hasFDerivAt).fderiv]
 rfl

lemma delta_conj(i j:Idx):conj (delta i j)=delta i j:=by unfold delta;split_ifs <;>simp
lemma inverse_conj(L:ℝ)(i j:Idx)(y:Chart):conj (inverse L i j y)=inverse L i j y:=by
 unfold inverse
 simp [map_div₀,map_pow,map_mul,den_real,delta_conj,show conj (4:ℂ)=4 from map_natCast _ 4]
lemma gamma_conj{L:ℝ}(hL:0<L)(a i j:Idx)(y:Chart):conj (gamma L a i j y)=gamma L a i j y:=by
 rw [actual_gamma hL]
 unfold conn invPower zc
 simp [map_inv₀,map_pow,map_mul,delta_conj,den_real,show conj (2:ℂ)=2 from map_natCast _ 2]

def realTensor(f:Chart→ℂ)(i j:Idx)(y:Chart):ℂ:=realify (scaledTensor f i j y)
def realCov(L:ℝ)(f:Chart→ℂ)(a i j:Idx)(y:Chart):ℂ:=
 partDeriv (realTensor f i j) y a-
   (∑c:Idx,gamma L a i c y*realTensor f c j y)-
   (∑c:Idx,gamma L a j c y*realTensor f i c y)
def realCov2(L:ℝ)(f:Chart→ℂ)(b a i j:Idx)(y:Chart):ℂ:=
 partDeriv (realCov L f a i j) y b-
  (∑c:Idx,gamma L b a c y*realCov L f c i j y)-
  (∑c:Idx,gamma L b i c y*realCov L f a c j y)-
  (∑c:Idx,gamma L b j c y*realCov L f a i c y)

theorem actual_real_cov{L:ℝ}(hL:0<L)(f:Chart→ℂ)(D:∀y,DifferentiableAt ℝ f y)
 (a i j:Idx)(y:Chart):
 realCov L f a i j y=realify (scaledCov L f a i j y):=by
 unfold realCov realTensor scaledCov
 have E : DifferentiableAt ℝ (scaledTensor f i j) y := (D y).mul (tensor_smooth i j y)
 rw [pd_realify _ _ _ E]
 simp_rw [realify_sub,realify_sum,realify_mul_real _ _ (gamma_conj hL _ _ _ _)]

lemma scaledCov_smooth{L:ℝ}(hL:0<L)(f:Chart→ℂ)(D:∀y,DifferentiableAt ℝ f y)
 (D2:∀a y,DifferentiableAt ℝ (fun z=>partDeriv f z a) y)(a i j:Idx)(y:Chart):
 DifferentiableAt ℝ (scaledCov L f a i j) y:=by
 rw [show scaledCov L f a i j=fun z=>partDeriv f z a*tensor i j z+f z*covTensor L a i j z from
  funext (actual_scaled_cov L f D a i j)]
 exact ((D2 a y).mul (tensor_smooth i j y)).add ((D y).mul (covTensor_smooth hL a i j y))

theorem actual_real_cov2{L:ℝ}(hL:0<L)(f:Chart→ℂ)(D:∀y,DifferentiableAt ℝ f y)
 (D2:∀a y,DifferentiableAt ℝ (fun z=>partDeriv f z a) y)(b a i j:Idx)(y:Chart):
 realCov2 L f b a i j y=realify (scaledCov2 L f b a i j y):=by
 unfold realCov2 scaledCov2
 have H:realCov L f a i j=fun z=>realify (scaledCov L f a i j z):=
   funext (actual_real_cov hL f D a i j)
 rw [H,pd_realify _ _ _ (scaledCov_smooth hL f D D2 a i j y)]
 simp_rw [actual_real_cov hL f D,realify_sub,realify_sum,realify_mul_real _ _ (gamma_conj hL _ _ _ _)]

def realTrace(L:ℝ)(f:Chart→ℂ)(y:Chart):ℂ:=∑i:Idx,∑j:Idx,inverse L i j y*realTensor f i j y
def realDiv(L:ℝ)(f:Chart→ℂ)(k:Idx)(y:Chart):ℂ:=∑i:Idx,∑j:Idx,inverse L i j y*realCov L f i j k y
def realRough(L:ℝ)(f:Chart→ℂ)(i k:Idx)(y:Chart):ℂ:=∑a:Idx,∑b:Idx,inverse L a b y*realCov2 L f a b i k y

lemma real_trace_read(L:ℝ)(f:Chart→ℂ)(y:Chart):
 realTrace L f y=realify (scaledTensorTrace L f y):=by
 unfold realTrace scaledTensorTrace
 simp_rw [realify_sum,realify_mul_real _ _ (inverse_conj _ _ _ _)]
 rfl
lemma real_div_read{L:ℝ}(hL:0<L)(f:Chart→ℂ)(D:∀y,DifferentiableAt ℝ f y)(k:Idx)(y:Chart):
 realDiv L f k y=realify (scaledTensorDiv L f k y):=by
 unfold realDiv scaledTensorDiv
 simp_rw [actual_real_cov hL f D,realify_sum,realify_mul_real _ _ (inverse_conj _ _ _ _)]
lemma real_rough_read{L:ℝ}(hL:0<L)(f:Chart→ℂ)(D:∀y,DifferentiableAt ℝ f y)
 (D2:∀a y,DifferentiableAt ℝ (fun z=>partDeriv f z a) y)(i k:Idx)(y:Chart):
 realRough L f i k y=realify (scaledTensorRough L f i k y):=by
 unfold realRough scaledTensorRough
 simp_rw [actual_real_cov2 hL f D D2,realify_sum,realify_mul_real _ _ (inverse_conj _ _ _ _)]

lemma any_selected_gradient_smooth(n:ℕ)(i:Idx)(y:Chart):
 DifferentiableAt ℝ (fun z=>partDeriv (selectedY n) z i) y:=by
 cases n with
 | zero=>
   have H:selectedY 0=(fun _:Chart=>(1:ℂ)):=by funext z;simp [selectedY,term,invPower]
   simp_rw [H]
   simp [partDeriv]
 | succ n=>exact selected_gradient_smooth n i y

theorem actual_real_tower_base(k:ℕ):
 realTensor (selectedY (k-2)) 2 2 (coordE 0)=(((1/2:ℝ)^(k-2)):ℂ):=by
 change realify (selectedTT k 2 2 (coordE 0))=_
 rw [selected_TT_base]
 have H:((1/2:ℂ)^(k-2))=(((1/2:ℝ)^(k-2)):ℂ):=by push_cast;rfl
 rw [H]
 unfold realify
 simp only [← Complex.ofReal_pow, Complex.ofReal_re]

theorem actual_real_tt_tower{L:ℝ}(hL:0<L)(k:ℕ)(K:2≤k):
 realTensor (selectedY (k-2)) 2 2 (coordE 0)≠0 ∧
 ∀y:Chart,realTrace L (selectedY (k-2)) y=0∧
 (∀i:Idx,realDiv L (selectedY (k-2)) i y=0)∧
 (∀i j:Idx,realTensor (selectedY (k-2)) i j y=realTensor (selectedY (k-2)) j i y∧
  realRough L (selectedY (k-2)) i j y=
    -((k:ℂ)*((k:ℂ)+4)-2)/(L:ℂ)^2*realTensor (selectedY (k-2)) i j y):=by
 obtain ⟨B,H⟩:=selected_tt_all_grades hL k K
 refine ⟨?_,fun y=>⟨?_,?_,?_⟩⟩
 · rw [actual_real_tower_base]
   exact_mod_cast (show (1/2:ℝ)^(k-2)≠0 by positivity)
 · rw [real_trace_read,(H y).1,realify_zero]
 · intro i
   rw [real_div_read hL _ (selectedY_smooth _),(H y).2.1,realify_zero]
 · intro i j
   constructor
   · change realify (selectedTT k i j y)=realify (selectedTT k j i y)
     rw [((H y).2.2 i j).1]
   · rw [real_rough_read hL _ (selectedY_smooth _) (any_selected_gradient_smooth _),
         ((H y).2.2 i j).2,realify_mul_real]
     · rfl
     · simp [map_div₀,map_mul,map_sub,map_add,map_pow,Complex.conj_ofReal,show conj (2:ℂ)=2 from map_natCast _ 2,show conj (4:ℂ)=4 from map_natCast _ 4]
#print axioms actual_real_cov2
#print axioms actual_real_tt_tower
end AdS5CFT4.Protected.KK.InternalTT
