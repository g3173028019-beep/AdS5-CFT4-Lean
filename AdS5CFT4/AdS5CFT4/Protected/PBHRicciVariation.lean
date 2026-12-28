import AdS5CFT4.Protected.PBHWeylConnection

/-! Actual coordinate Ricci variation in a normal boundary
chart at the point (all first derivatives of g₀ vanish there;
σ remains an arbitrary C² local function). Existence of normal
coordinates and tensoriality of the standard coordinate Ricci
formula are separate standard geometric inputs when reading
this as a general covariant statement. No global geometry or
FG Einstein expansion assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.PBH
open Real Matrix Finset
open scoped BigOperators
structure GammaRegular(D:LocalFG) where
  G:X→B→B→B→B→ℝ
  actual:∀x d k i j,HasDerivAt (fun t=>gamma D (shift x d t) k i j) (G x d k i j) 0

def Normal(D:LocalFG)(x:X):Prop:=∀d i j,dg₀ D x d i j=0
lemma normal_gamma(D:LocalFG)(x:X)(hn:Normal D x)(k i j:B):gamma D x k i j=0:=by unfold Normal at hn;unfold gamma lowGamma;simp [hn]
lemma normal_hess(D:LocalFG)(S:HessRegular D)(x:X)(hn:Normal D x)(i j:B):covHess D S x i j=S.hess x i j:=by unfold Normal at hn;unfold covHess lowGamma;simp [hn]
lemma wGamma_coord(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(K:GammaRegular D)(t:ℝ)(x:X)(d k i j:B):
    Dx (fun y=>wGamma D t y k i j) x d=K.G x d k i j+t*Cjet D H S x d k i j:=by
  unfold Dx
  simp_rw [actual_weyl_connection]
  exact ((K.actual x d k i j).add ((actual_connectionDelta_spatial D H S x d k i j).const_mul t)).deriv

def ricci(Γ:X→B→B→B→ℝ)(x:X)(i j:B):ℝ:=∑k:B,(
    Dx (fun y=>Γ y k i j) x k-Dx (fun y=>Γ y k i k) x j+
    ∑l:B,(Γ x k k l*Γ x l i j-Γ x k j l*Γ x l i k))
def ricciVariation(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(x:X)(i j:B):ℝ:=∑k:B,
    (Cjet D H S x k k i j-Cjet D H S x j k i k)
def ricciQuad(D:LocalFG)(x:X)(i j:B):ℝ:=∑k:B,∑l:B,
    (connectionDelta D x k k l*connectionDelta D x l i j-connectionDelta D x k j l*connectionDelta D x l i k)
lemma gamma_coord(D:LocalFG)(K:GammaRegular D)(x:X)(d k i j:B):
    Dx (fun y=>gamma D y k i j) x d=K.G x d k i j:=(K.actual x d k i j).deriv

theorem actual_normal_Ricci_polynomial(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(K:GammaRegular D)(t:ℝ)(x:X)(hn:Normal D x)(i j:B):
    ricci (wGamma D t) x i j=ricci (gamma D) x i j+t*ricciVariation D H S x i j+t^2*ricciQuad D x i j:=by
  unfold ricci ricciVariation ricciQuad
  simp_rw [wGamma_coord D H S K,gamma_coord D K,actual_weyl_connection,normal_gamma D x hn]
  simp only [zero_add,zero_mul,sub_zero,Finset.sum_const_zero,add_zero]
  rw [Finset.mul_sum,Finset.mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro k _
  rw [Finset.mul_sum]
  have E:(∑l:B,(t*connectionDelta D x k k l*(t*connectionDelta D x l i j)-t*connectionDelta D x k j l*(t*connectionDelta D x l i k)))=
    ∑l:B,t^2*(connectionDelta D x k k l*connectionDelta D x l i j-connectionDelta D x k j l*connectionDelta D x l i k):=by
    apply sum_congr rfl;intro l _;ring
  rw [E];ring

theorem actual_normal_Ricci_jet(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(K:GammaRegular D)(x:X)(hn:Normal D x)(i j:B):
    HasDerivAt (fun t=>ricci (wGamma D t) x i j) (ricciVariation D H S x i j) 0:=by
  simp_rw [actual_normal_Ricci_polynomial D H S K _ x hn i j]
  convert (((hasDerivAt_id (0:ℝ)).mul_const (ricciVariation D H S x i j)).const_add (ricci (gamma D) x i j)).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const (ricciQuad D x i j)) using 1
  · rfl
  · simp

def divGrad(D:LocalFG)(H:GradRegular D)(x:X):ℝ:=∑k:B,H.G 0 x k k
lemma normal_gradLower(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(x:X)(hn:Normal D x)(d i:B):
    (∑k:B,g₀ D x i k*H.G 0 x k d)=S.hess x d i:=by
  unfold Normal at hn
  simpa [hn] using grad_derivative_read D H S x d i
lemma Cjet_normal(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(x:X)(hn:Normal D x)(d k i j:B):
    Cjet D H S x d k i j=delta k j*S.hess x d i+delta k i*S.hess x d j-g₀ D x i j*H.G 0 x k d:=by unfold Normal at hn;simp [Cjet,hn]

theorem normal_Ricci_coefficient(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(x:X)(hn:Normal D x)(i j:B):
    ricciVariation D H S x i j= -2*S.hess x i j-g₀ D x i j*divGrad D H x:=by
  have A:(∑k:B,Cjet D H S x k k i j)=S.hess x j i+S.hess x i j-g₀ D x i j*divGrad D H x:=by
    simp_rw [Cjet_normal D H S x hn,delta]
    rw [sum_sub_distrib,sum_add_distrib,←Finset.mul_sum]
    simp [divGrad]
  have B₁:(∑k:B,Cjet D H S x j k i k)=4*S.hess x j i:=by
    simp_rw [Cjet_normal D H S x hn,delta]
    rw [sum_sub_distrib,sum_add_distrib,normal_gradLower D H S x hn j i]
    simp
  unfold ricciVariation
  rw [sum_sub_distrib,A,B₁,S.symmetric x j i]
  ring
#print axioms actual_normal_Ricci_jet
#print axioms normal_Ricci_coefficient
end AdS5CFT4.Protected.PBH
