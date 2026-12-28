import AdS5CFT4.Gauge.IIBLinearTTContract
/-! Commuting the differentiated TT divergence with full Riemann
curvature. Two independent curvature terms survive: actual
background Ricci rotation and Riemann tidal contraction. On an
Einstein background the first is scalar and precisely canceled
by the RR source variation in the KK tensor equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear
open Matrix Real
open scoped BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]

theorem sum_four_exchange(f:ι→ι→ι→ι→ℝ):
    (∑k:ι,∑l:ι,∑p:ι,∑q:ι,f k l p q)=∑p:ι,∑q:ι,∑k:ι,∑l:ι,f k l p q:=by
  calc
    _ = ∑k:ι,∑p:ι,∑l:ι,∑q:ι,f k l p q :=by
      apply Finset.sum_congr rfl;intro k _;exact Finset.sum_comm
    _ = ∑p:ι,∑k:ι,∑l:ι,∑q:ι,f k l p q :=Finset.sum_comm
    _ = ∑p:ι,∑k:ι,∑q:ι,∑l:ι,f k l p q :=by
      apply Finset.sum_congr rfl;intro p _
      apply Finset.sum_congr rfl;intro k _;exact Finset.sum_comm
    _ = _ :=by
      apply Finset.sum_congr rfl;intro p _;exact Finset.sum_comm

theorem sum_four_inner_exchange(f:ι→ι→ι→ι→ℝ):
    (∑k:ι,∑l:ι,∑p:ι,∑q:ι,f k l p q)=∑k:ι,∑q:ι,∑l:ι,∑p:ι,f k l p q:=by
  apply Finset.sum_congr rfl;intro k _
  calc
    _=∑l:ι,∑q:ι,∑p:ι,f k l p q:=by
      apply Finset.sum_congr rfl;intro l _;exact Finset.sum_comm
    _=_:=Finset.sum_comm

def ricciRotate(G H:Mat ι)(E:DDMat ι)(i j:ι):ℝ:=
  ∑p:ι,∑q:ι,G⁻¹ p q*ricciJet G 0 E q i*H p j

def curvatureTidal(G H:Mat ι)(E:DDMat ι)(i j:ι):ℝ:=
  ∑k:ι,∑q:ι,lowerRiemann E i k j q*(G⁻¹*H*G⁻¹) k q

theorem first_curvature_contraction(G H:Mat ι)(E:DDMat ι)
    (symE:∀a b i j,E a b i j=E a b j i)
    (mixedE:∀a b i j,E a b i j=E b a i j)(i j:ι):
    contract G (fun k l=>∑p:ι,normalRiemann G E p l k i*H p j)= -ricciRotate G H E i j:=by
  simp only [contract,ricciRotate,Riemann_raised,Finset.sum_mul,Finset.mul_sum]
  simp only [lower_curvature_Ricci G E symE,Finset.sum_mul,Finset.mul_sum]
  rw [sum_four_exchange,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro p _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro q _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro k _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro l _
  rw [Riemann_first_anti E symE mixedE q l k i]
  ring

theorem second_curvature_contraction(G H:Mat ι)(E:DDMat ι)
    (symI:∀p q,G⁻¹ p q=G⁻¹ q p)
    (symE:∀a b i j,E a b i j=E a b j i)
    (mixedE:∀a b i j,E a b i j=E b a i j)(i j:ι):
    contract G (fun k l=>∑p:ι,normalRiemann G E p j k i*H l p)=curvatureTidal G H E i j:=by
  simp only [contract,curvatureTidal,Riemann_raised,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [sum_four_inner_exchange]
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro q _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro l _
  apply Finset.sum_congr rfl;intro p _
  rw [Riemann_pairs E symE mixedE q j k i,
    Riemann_first_anti E symE mixedE k i q j,Riemann_last_anti E i k q j]
  ring

theorem curvatureTidal_sym(G H:Mat ι)(E:DDMat ι)(g:G.IsSymm)(h:H.IsSymm)
    (symE:∀a b i j,E a b i j=E a b j i)
    (mixedE:∀a b i j,E a b i j=E b a i j)(i j:ι):
    curvatureTidal G H E i j=curvatureTidal G H E j i:=by
  have A:(G⁻¹*H*G⁻¹).IsSymm:=by
    unfold Matrix.IsSymm
    simp only [Matrix.transpose_mul,Matrix.transpose_nonsing_inv,show Gᵀ=G from g,show Hᵀ=H from h,mul_assoc]
  unfold curvatureTidal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro q _
  apply Finset.sum_congr rfl;intro k _
  rw [Riemann_pairs E symE mixedE i k j q]
  exact congrArg (fun x:ℝ=>lowerRiemann E j q i k*x) (congrArg (fun A:Mat ι=>A k q) A).symm

theorem rotate_Einstein(G H:Mat ι)(E:DDMat ι)(gn:G.det≠0)
    (lambda:ℝ)(einstein:∀q i,ricciJet G 0 E q i=lambda*G q i)(i j:ι):
    ricciRotate G H E i j=lambda*H i j:=by
  unfold ricciRotate
  simp_rw [einstein]
  have A(p:ι):(∑q:ι,G⁻¹ p q*(lambda*G q i)*H p j)=lambda*(G⁻¹*G) p i*H p j:=by
    simp only [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro q _;ring
  simp_rw [A,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr gn),Matrix.one_apply]
  simp [mul_ite,ite_mul,Finset.sum_ite_eq',eq_comm]

theorem commute_TT_divergence(G H:Mat ι)(E F:DDMat ι)
    (symI:∀p q,G⁻¹ p q=G⁻¹ q p)
    (symE:∀a b i j,E a b i j=E a b j i)(mixedE:∀a b i j,E a b i j=E b a i j)
    (mixedF:∀a b i j,F a b i j=F b a i j)
    (div:∀a j,divDerivative G (normalHessian G H E F) a j=0)(i j:ι):
    contract G (fun k l=>normalHessian G H E F k i l j)=
      ricciRotate G H E i j-curvatureTidal G H E i j:=by
  have J:contract G (fun k l=>normalHessian G H E F k i l j)-
      divDerivative G (normalHessian G H E F) i j=
      contract G (fun k l=>normalHessian G H E F k i l j-normalHessian G H E F i k l j):=by
    rw [contract_sub];rfl
  rw [div,sub_zero] at J
  rw [J]
  simp_rw [hessian_commutator G H E F mixedF]
  have K:(fun k l=> -(∑p:ι,(normalRiemann G E p l k i*H p j+
      normalRiemann G E p j k i*H l p)))=fun k l=>
      0-((∑p:ι,normalRiemann G E p l k i*H p j)+(∑p:ι,normalRiemann G E p j k i*H l p)):=by
    funext k l;rw [Finset.sum_add_distrib,zero_sub]
  rw [K,contract_sub,contract_add,first_curvature_contraction G H E symE mixedE,
    second_curvature_contraction G H E symI symE mixedE]
  simp [contract] <;>ring

#print axioms first_curvature_contraction
#print axioms second_curvature_contraction
#print axioms curvatureTidal_sym
#print axioms rotate_Einstein
#print axioms commute_TT_divergence
end AdS5CFT4.Gauge.IIBLinear
