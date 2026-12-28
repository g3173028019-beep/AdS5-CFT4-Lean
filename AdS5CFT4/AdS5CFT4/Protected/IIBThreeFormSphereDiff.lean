import AdS5CFT4.Protected.IIBThreeFormProduct
/-! The same S⁵ scalar Laplace equation needed in the complex 3-form
reduction, expressed as the literal curved-coordinate divergence of
the gradient. All angular Hodge factors and insertion signs are
retained; this proves the relation d* dY=√g ΔY d^5y in exactly the
stereographic chart used by the ten-dimensional ansatz. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex
open scoped BigOperators
lemma singleton_grad(Y:Chart→ℂ)(y:Chart)(i:Idx):
 d5 (yField Y) y {i}=partDeriv Y y i:=by simp [d5,before,yField,Finset.filter_singleton]
theorem singleton_complement : ∀i:Idx,(univ.erase i:Slot)ᶜ={i}:=by decide
theorem singleton_sign : ∀i:Idx,before (univ:Slot) i=i.val ∧ signS ({i}:Slot)=(-1:ℤ)^i.val:=by decide
lemma sphere_grad_coeff{L:ℝ}(hL:0<L)(Y:Chart→ℂ)(y:Chart)(i:Idx):
 starFieldS L 1 (d5 (yField Y)) y (univ.erase i)=
 (signS ({i}:Slot):ℂ)*(((sScale L y)^3:ℝ):ℂ)*partDeriv Y y i:=by
 unfold starFieldS starS hScale
 rw [singleton_complement,singleton_grad]
 have h:(sScale L y)≠0:=(positive_s hL y).ne'
 have H:sScale L y^5/(sScale L y^2)^1=sScale L y^3:=by field_simp [h]
 rw [H];ring
def divDensity(L:ℝ)(Y:Chart→ℂ)(y:Chart):ℂ:=
 ∑i:Idx,partDeriv (fun z=>(((sScale L z)^3:ℝ):ℂ)*partDeriv Y z i) y i
theorem true_sphere_lap{L:ℝ}(hL:0<L)(Y:Chart→ℂ)(y:Chart)
 (h:∀i:Idx,DifferentiableAt ℝ (fun z=>(((sScale L z)^3:ℝ):ℂ)*partDeriv Y z i) y):
 d5 (starFieldS L 1 (d5 (yField Y))) y univ=divDensity L Y y:=by
 unfold d5 divDensity
 apply sum_congr rfl;intro i hi
 have E:(fun z=>starFieldS L 1 (d5 (yField Y)) z (univ.erase i))=
   fun z=>(signS ({i}:Slot):ℂ)*((((sScale L z)^3:ℝ):ℂ)*partDeriv Y z i):=by
   funext z;rw [sphere_grad_coeff hL];ring
 change (-1:ℂ)^before (univ:Slot) i*partDeriv (fun z=>starFieldS L 1 (d5 (yField Y)) z (univ.erase i)) y i=_
 rw [E]
 have D:partDeriv (fun z=>(signS ({i}:Slot):ℂ)*((((sScale L z)^3:ℝ):ℂ)*partDeriv Y z i)) y i=
   (signS ({i}:Slot):ℂ)*partDeriv (fun z=>(((sScale L z)^3:ℝ):ℂ)*partDeriv Y z i) y i:=by
   have F:=fderiv_const_mul (h i) (signS ({i}:Slot):ℂ)
   unfold partDeriv at F ⊢
   rw [F];rfl
 rw [D,(singleton_sign i).1,←mul_assoc,show (-1:ℂ)^i.val*(signS ({i}:Slot):ℂ)=1 by
   rw [(singleton_sign i).2];push_cast;fin_cases i <;>norm_num,one_mul]
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.true_sphere_lap
