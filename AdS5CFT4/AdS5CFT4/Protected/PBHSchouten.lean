import AdS5CFT4.Protected.PBHRicciVariation

/-! True normal-chart Weyl variation of scalar curvature and
Schouten tensor in four dimensions. All scalar contractions
use the actual inverse family, not just Ricci variation with
indices improperly held fixed. Interpret in arbitrary coordinates
via standard tensor covariance; local normal-chart hypothesis is
explicit. The result −∇∇σ matches the independently measured
PBH transformation of g_(2) when Einstein g_(2)=−P is input. -/
noncomputable section
namespace AdS5CFT4.Protected.PBH
open Real Matrix Finset Filter
open scoped BigOperators Topology
lemma raised_normal_grad(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(x:X)(hn:Normal D x)(k d:B):
    (∑i:B,inv₀ D x k i*S.hess x d i)=H.G 0 x k d:=by
  simp_rw [←normal_gradLower D H S x hn d]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _=(∑j:B,(∑i:B,inv₀ D x k i*g₀ D x i j)*H.G 0 x j d):=by
      apply sum_congr rfl;intro j _;rw [Finset.sum_mul];apply sum_congr rfl;intro i _;ring
    _=_:=by simp_rw [inv_left];simp
lemma trace_hess_normal(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(x:X)(hn:Normal D x):
    (∑i:B,∑j:B,inv₀ D x i j*S.hess x i j)=divGrad D H x:=by unfold divGrad;simp_rw [raised_normal_grad D H S x hn]
lemma trace_metric(D:LocalFG)(x:X):(∑i:B,∑j:B,inv₀ D x i j*g₀ D x i j)=4:=by
  have E:∀i:B,(∑j:B,inv₀ D x i j*g₀ D x i j)=1:=by
    intro i
    simp_rw [show ∀j:B,g₀ D x i j=g₀ D x j i from fun j=>D.symmetric 0 x i j,inv_left];simp
  simp_rw [E];norm_num
lemma trace_RicciVariation(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(x:X)(hn:Normal D x):
    (∑i:B,∑j:B,inv₀ D x i j*ricciVariation D H S x i j)=-6*divGrad D H x:=by
  simp_rw [normal_Ricci_coefficient D H S x hn]
  calc
    _= -2*(∑i:B,∑j:B,inv₀ D x i j*S.hess x i j)-divGrad D H x*(∑i:B,∑j:B,inv₀ D x i j*g₀ D x i j):=by
      simp only [Finset.mul_sum,←sum_sub_distrib]
      apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
    _=_:=by rw [trace_hess_normal D H S x hn,trace_metric];ring

def scalar₀(D:LocalFG)(x:X):ℝ:=∑i:B,∑j:B,inv₀ D x i j*ricci (gamma D) x i j
def wScalar(D:LocalFG)(t:ℝ)(x:X):ℝ:=∑i:B,∑j:B,wInverse D t x i j*ricci (wGamma D t) x i j
lemma wInv_timeJet(D:LocalFG)(x:X)(i j:B):
    HasDerivAt (fun t=>wInverse D t x i j) (-2*D.sigma x*inv₀ D x i j) 0:=by
  unfold wInverse
  convert ((((hasDerivAt_id (0:ℝ)).const_mul (-2)).mul_const (D.sigma x)).exp).mul_const (inv₀ D x i j) using 1 <;>simp <;>ring
lemma wMetric_timeJet(D:LocalFG)(x:X)(i j:B):
    HasDerivAt (fun t=>wMetric D t x i j) (2*D.sigma x*g₀ D x i j) 0:=by
  unfold wMetric
  convert ((((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (D.sigma x)).exp).mul_const (g₀ D x i j) using 1 <;>simp <;>ring

set_option maxHeartbeats 500000 in
theorem actual_scalarW_jet(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(K:GammaRegular D)(x:X)(hn:Normal D x):
    HasDerivAt (fun t=>wScalar D t x) (-2*D.sigma x*scalar₀ D x-6*divGrad D H x) 0:=by
  have A(i j:B):HasDerivAt (fun t=>wInverse D t x i j*ricci (wGamma D t) x i j)
      ((-2*D.sigma x*inv₀ D x i j)*ricci (gamma D) x i j+inv₀ D x i j*ricciVariation D H S x i j) 0:=by
    have R:ricci (wGamma D 0) x i j=ricci (gamma D) x i j:=by rw [actual_normal_Ricci_polynomial D H S K 0 x hn i j];ring
    have W:wInverse D 0 x i j=inv₀ D x i j:=by simp [wInverse]
    have F:(fun t=>wInverse D t x i j*ricci (wGamma D t) x i j)=(fun t=>wInverse D t x i j)*(fun t=>ricci (wGamma D t) x i j):=by
      funext t;rw [Pi.mul_apply]
    rw [F]
    have T:=(wInv_timeJet D x i j).mul (actual_normal_Ricci_jet D H S K x hn i j)
    rw [R,W] at T
    exact T
  have J:=HasDerivAt.fun_sum (u:=univ) (fun (i:B) _=>HasDerivAt.fun_sum (u:=univ) (fun (j:B) _=>A i j))
  have E:(∑i:B,∑j:B,((-2*D.sigma x*inv₀ D x i j)*ricci (gamma D) x i j+inv₀ D x i j*ricciVariation D H S x i j))=
      -2*D.sigma x*scalar₀ D x+(∑i:B,∑j:B,inv₀ D x i j*ricciVariation D H S x i j):=by
    unfold scalar₀
    simp only [Finset.mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  rw [E,trace_RicciVariation D H S x hn] at J
  convert J using 1 <;>simp [wScalar,sub_eq_add_neg] <;>ring

def wSchouten(D:LocalFG)(t:ℝ)(x:X)(i j:B):ℝ:=(ricci (wGamma D t) x i j-wScalar D t x/6*wMetric D t x i j)/2
lemma scalarW_zero(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(K:GammaRegular D)(x:X)(hn:Normal D x):
    wScalar D 0 x=scalar₀ D x:=by
  unfold wScalar scalar₀
  simp [wInverse,actual_normal_Ricci_polynomial D H S K 0 x hn]
theorem actual_Schouten_Weyl(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(K:GammaRegular D)(x:X)(hn:Normal D x)(i j:B):
    HasDerivAt (fun t=>wSchouten D t x i j) (-covHess D S x i j) 0:=by
  have A:=actual_normal_Ricci_jet D H S K x hn i j
  have B:=(actual_scalarW_jet D H S K x hn).div_const 6
  have C:=wMetric_timeJet D x i j
  have J:=(A.sub (B.mul C)).div_const 2
  convert J using 1
  · funext t;rfl
  · rw [normal_hess D S x hn,normal_Ricci_coefficient D H S x hn,scalarW_zero D H S K x hn]
    simp [wMetric];ring

theorem actual_PBH_Schouten_consistency(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(K:GammaRegular D)(E:FGLimit D)
    (L:ℝ)(hL:0<L)(x:X)(hn:Normal D x)(i j:B):
    Tendsto (fun z:ℝ=>(Lie D L z x (tang i) (tang j)/warp L z-2*D.sigma x*D.g 0 x i j)/z^2)
      (𝓝[>] 0) (𝓝 (deriv (fun t=> -(wSchouten D t x i j)) 0)):=by
  have V:deriv (fun t=>-(wSchouten D t x i j)) 0=covHess D S x i j:=by
    have F:(fun t=>-(wSchouten D t x i j))= -(fun t=>wSchouten D t x i j):=by funext t;rw [Pi.neg_apply]
    rw [F,((actual_Schouten_Weyl D H S K x hn i j).neg).deriv,neg_neg]
  rw [V]
  exact actual_PBH_Hessian D H S E L hL x i j
#print axioms trace_RicciVariation
#print axioms actual_scalarW_jet
#print axioms actual_Schouten_Weyl
#print axioms actual_PBH_Schouten_consistency
end AdS5CFT4.Protected.PBH
