import AdS5CFT4.Gauge.IIBLinearNormalRicci
/-! Covariant Palatini contraction at a normal coordinate point with
arbitrary background curvature. The normal-coordinate covariant
Hessian includes the derivative of the actual connection; replacing
it by the ordinary second partial derivative would miss curvature.
The inverse variation term is absorbed into the Hessian using
genuine finite matrix multiplication, not omitted as a flat-space
approximation. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear
open Matrix Real
open scoped BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def normalC(G:Mat ι)(E:DDMat ι)(a p b i:ι):ℝ:=gamma G (E a) p b i

theorem normalC_sym(G:Mat ι)(E:DDMat ι)
    (sym:∀a b i j,E a b i j=E a b j i)(a p b i:ι):
    normalC G E a p b i=normalC G E a p i b:=by
  unfold normalC gamma
  apply Finset.sum_congr rfl
  intro l _
  unfold low
  rw [sym a l b i]
  ring

def normalHessian(G H:Mat ι)(E F:DDMat ι):DDMat ι:=
  fun a b i j=>F a b i j-∑p:ι,(normalC G E a p b i*H p j+normalC G E a p b j*H i p)

theorem hessian_low(G H:Mat ι)(E F:DDMat ι)
    (symE:∀a b i j,E a b i j=E a b j i)(symH:∀i j,H i j=H j i)(a l i j:ι):
    low (normalHessian G H E F a) l i j=
      low (F a) l i j-∑p:ι,H l p*normalC G E a p i j:=by
  unfold low normalHessian
  have K:(∑p:ι,(normalC G E a p i l*H p j+normalC G E a p i j*H l p))+
      (∑p:ι,(normalC G E a p j l*H p i+normalC G E a p j i*H l p))-
      (∑p:ι,(normalC G E a p l i*H p j+normalC G E a p l j*H i p))=
      2*∑p:ι,H l p*normalC G E a p i j:=by
    rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [normalC_sym G E symE a p i l,normalC_sym G E symE a p j l,
      normalC_sym G E symE a p j i,symH p i]
    ring
  linear_combination -K/2

theorem inverse_correction(G H:Mat ι)(E:DDMat ι)(a k i j:ι):
    (∑l:ι,invVariation G H k l*low (E a) l i j)=
      -(∑l:ι,G⁻¹ k l*(∑p:ι,H l p*normalC G E a p i j)):=by
  let v:ι→ℝ:=fun l=>low (E a) l i j
  have Q: invVariation G H *ᵥ v= -(G⁻¹ *ᵥ (H *ᵥ (G⁻¹ *ᵥ v))) :=by
    simp [invVariation,Matrix.mulVec_mulVec,Matrix.neg_mulVec,mul_assoc]
  exact congrFun Q k

theorem covariant_linearGammaPart(G H:Mat ι)(E F:DDMat ι)
    (symE:∀a b i j,E a b i j=E a b j i)(symH:∀i j,H i j=H j i)(a k i j:ι):
    linearGammaPart G H E F a k i j=
      ∑l:ι,G⁻¹ k l*low (normalHessian G H E F a) l i j:=by
  unfold linearGammaPart
  simp_rw [hessian_low G H E F symE symH a]
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [inverse_correction]
  ring

theorem covariant_linearRicci(G H:Mat ι)(E F:DDMat ι)
    (symE:∀a b i j,E a b i j=E a b j i)(symH:∀i j,H i j=H j i)(i j:ι):
    linearRicci G H E F i j=
      ∑k:ι,∑l:ι,G⁻¹ k l*(low (normalHessian G H E F k) l i j-
        low (normalHessian G H E F j) l i k):=by
  unfold linearRicci
  simp_rw [covariant_linearGammaPart G H E F symE symH]
  simp only [mul_sub,Finset.sum_sub_distrib]

def normalRiemann(G:Mat ι)(E:DDMat ι)(p i a b:ι):ℝ:=
  normalC G E a p b i-normalC G E b p a i

theorem hessian_commutator(G H:Mat ι)(E F:DDMat ι)
    (mixed:∀a b i j,F a b i j=F b a i j)(a b i j:ι):
    normalHessian G H E F a b i j-normalHessian G H E F b a i j=
       -(∑p:ι,(normalRiemann G E p i a b*H p j+normalRiemann G E p j a b*H i p)):=by
  unfold normalHessian normalRiemann
  rw [mixed a b i j]
  have K:(∑p:ι,(normalC G E a p b i*H p j+normalC G E a p b j*H i p))-
      (∑p:ι,(normalC G E b p a i*H p j+normalC G E b p a j*H i p))=
      ∑p:ι,((normalC G E a p b i-normalC G E b p a i)*H p j+
        (normalC G E a p b j-normalC G E b p a j)*H i p):=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro p _;ring
  linear_combination -K

#print axioms covariant_linearRicci
#print axioms hessian_commutator
end AdS5CFT4.Gauge.IIBLinear
