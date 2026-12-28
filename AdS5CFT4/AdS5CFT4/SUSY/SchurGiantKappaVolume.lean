import AdS5CFT4.SUSY.SchurD3KappaParallel
/-! Spherical D3 giant at the center of global AdS, at fixed
latitude s=sinθ>0, c=cosθ, φdot=1/L. Original physical orientation
from SUSY and Goliath hep-th/0008015 Eq88–90 (their Γ^t has raised
time index; here GALower 0 is the actual lower-time gamma).
The S3 tangent frame is orthonormal on the unit sphere, so physical
worldvolume spatial vielbeins are Ls. Classical F=0 only. -/
noncomputable section
open Matrix BigOperators Real
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin
def giantMetric(L c s:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
 Matrix.diagonal ![-1+c^2,(L*s)^2,(L*s)^2,(L*s)^2]
def giantTimeGamma(c:ℝ)(P:M):M32:=GALower 0+(c:ℂ) • oddS P
def giantSpaceGamma(L s:ℝ)(T:M):M32:=((L*s:ℝ):ℂ) • oddS T
def giantVol(L c s:ℝ)(P U V W:M):M32:=
 giantTimeGamma c P*giantSpaceGamma L s U*giantSpaceGamma L s V*giantSpaceGamma L s W
def giantKappa(L c s:ℝ)(P U V W:M):M32:=
 (Complex.I/(√(-Matrix.det (giantMetric L c s)):ℝ)) • giantVol L c s P U V W
theorem giant_metric_det(L c s:ℝ)(h:c^2+s^2=1):
 Matrix.det (giantMetric L c s)= -(L^6*s^8):=by
 rw [giantMetric,Matrix.det_diagonal]
 norm_num [Fin.prod_univ_succ]
 linear_combination (L^6*s^6)*h
theorem giant_metric_volume{L c s:ℝ}(hL:0<L)(hs:0<s)(h:c^2+s^2=1):
 √(-Matrix.det (giantMetric L c s))=L^3*s^4:=by
 rw [giant_metric_det L c s h,neg_neg,
     show L^6*s^8=(L^3*s^4)^2 by ring,Real.sqrt_sq (by positivity)]
lemma es_odd(A B:M):evenS A*oddS B=oddS (A*B):=es A B
lemma giant_space_word(L s:ℝ)(U V W:M):
 giantSpaceGamma L s U*giantSpaceGamma L s V*giantSpaceGamma L s W=
 ((L*s:ℝ):ℂ)^3 • oddS (U*V*W):=by
 unfold giantSpaceGamma
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,ss,es_odd]
 congr 1;ring
theorem giant_normalized{L c s:ℝ}(hL:0<L)(hs:0<s)(h:c^2+s^2=1)(P U V W:M):
 giantKappa L c s P U V W=
 (Complex.I/(s:ℂ)) • (giantTimeGamma c P*oddS (U*V*W)):=by
 rw [giantKappa,giant_metric_volume hL hs h,giantVol]
 rw [show giantTimeGamma c P*giantSpaceGamma L s U*giantSpaceGamma L s V*giantSpaceGamma L s W=
       giantTimeGamma c P*(giantSpaceGamma L s U*giantSpaceGamma L s V*giantSpaceGamma L s W) by noncomm_ring,
     giant_space_word,mul_smul_comm,smul_smul]
 congr 1
 push_cast
 field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne',show (s:ℂ)≠0 by exact_mod_cast hs.ne'] <;>ring
/-- The actual positive-chirality block. Sphere-volume orientation
T P U V W=1 with T²=P²=1 gives U V W=P T, so no arbitrary 3-gamma
matrix is assigned to the worldvolume. -/
lemma oriented_triple(T P U V W:M)(hT:T*T=1)(hP:P*P=1)(hVol:T*P*U*V*W=1):
 U*V*W=P*T:=by
 calc
  _=(P*T)*(T*P)*(U*V*W):=by rw [show (P*T)*(T*P)=P*(T*T)*P by noncomm_ring,hT,mul_one,hP,one_mul]
  _=(P*T)*(T*P*U*V*W):=by noncomm_ring
  _=_:=by rw [hVol,mul_one]
lemma AdSodd_Sodd_block(A B:M):
 (oddA A*oddS B).submatrix Sum.inl Sum.inl=(-Complex.I) • (B ⊗ₖ A):=by
 unfold oddA oddS
 rw [Matrix.fromBlocks_multiply]
 simp only [zero_mul,zero_add,add_zero,mul_smul_comm]
 change (-Complex.I) • (aK A*sK B)=_
 rw [aKsK_read]
lemma Sodd_Sodd_block(A B:M):
 (oddS A*oddS B).submatrix Sum.inl Sum.inl=(A*B)⊗ₖ (1:M):=by
 rw [ss];rfl
theorem giant_positive_block{L c s:ℝ}(hL:0<L)(hs:0<s)(h:c^2+s^2=1)
 (T P U V W:M)(hT:T*T=1)(hP:P*P=1)(hVol:T*P*U*V*W=1):
 (giantKappa L c s P U V W).submatrix Sum.inl Sum.inl=
 (1/(s:ℂ)) • ((P*T)⊗ₖ (gLower 0))+
 (Complex.I*(c:ℂ)/(s:ℂ)) • sK T:=by
 rw [giant_normalized hL hs h,oriented_triple T P U V W hT hP hVol,giantTimeGamma,
     GALower_odd,add_mul,smul_mul_assoc]
 change (Complex.I/(s:ℂ)) • ((oddA (gLower 0)*oddS (P*T)).submatrix Sum.inl Sum.inl+
   (c:ℂ) • (oddS P*oddS (P*T)).submatrix Sum.inl Sum.inl)=_
 rw [AdSodd_Sodd_block,Sodd_Sodd_block]
 rw [show P*(P*T)=T by rw [←mul_assoc,hP,one_mul]]
 simp only [smul_add,smul_smul,sK]
 have E:Complex.I/(s:ℂ)*(-Complex.I)=1/(s:ℂ):=by
  field_simp [show (s:ℂ)≠0 by exact_mod_cast hs.ne']
  rw [pow_two,Complex.I_mul_I,neg_neg]
 rw [E]
 module
#print axioms giant_metric_det
#print axioms giant_normalized
#print axioms oriented_triple
#print axioms giant_positive_block
end AdS5CFT4.SUSY.IIBSpin
