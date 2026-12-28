import AdS5CFT4.Protected.IIBInternalScalarMass
import AdS5CFT4.Protected.IIBThreeFormRadial
import AdS5CFT4.Protected.IIBThreeFormSphereDiff
import AdS5CFT4.Protected.IIBThreeFormHarmonicJets
/-! Actual Lorentzian scalar Laplace density in Poincare AdS5 for
the internal two-form reduction. The scalar radial indicial relation
is derived from the very same coordinate exterior derivative and
metric Hodge, not substituted by the earlier graviton spectrum. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Real Complex Filter Set
open scoped BigOperators Topology
def lorSign(i:Idx):ℂ:=if i=0 then -1 else 1
lemma a_single_sign(i:Idx):(signA ({i}:Slot):ℂ)=(-1:ℂ)^i.val*lorSign i:=by
 unfold signA lorSign
 have E:sort5 ({i}:Slot) ({i}:Slot)ᶜ=(-1:ℤ)^i.val:=(singleton_sign i).2
 rw [E];push_cast;split_ifs <;>simp_all
lemma a_grad_coeff(L:ℝ)(phi:Chart→ℂ)(x:Chart)(i:Idx):
 starFieldA L 1 (d5 (scalarForm phi)) x (univ.erase i)=
 (signA ({i}:Slot):ℂ)*(((aScale L x)^3:ℝ):ℂ)*partDeriv phi x i:=by
 unfold starFieldA starA hScale scalarForm
 rw [singleton_complement,singleton_grad]
 have E:(aScale L x)^5/((aScale L x)^2)^1=(aScale L x)^3:=by
   by_cases h:aScale L x=0
   · simp [h]
   · field_simp [h]
 rw [E];ring
def lorDiv(L:ℝ)(phi:Chart→ℂ)(x:Chart):ℂ:=
 ∑i:Idx,lorSign i*partDeriv (fun y=>(((aScale L y)^3:ℝ):ℂ)*partDeriv phi y i) x i
theorem actual_lor_box(L:ℝ)(phi:Chart→ℂ)(x:Chart)
 (h:∀i:Idx,DifferentiableAt ℝ (fun z=>(((aScale L z)^3:ℝ):ℂ)*partDeriv phi z i) x):
 d5 (starFieldA L 1 (d5 (scalarForm phi))) x univ=lorDiv L phi x:=by
 unfold d5 lorDiv
 apply sum_congr rfl;intro i hi
 change (-1:ℂ)^before (univ:Slot) i*partDeriv (fun z=>starFieldA L 1 (d5 (scalarForm phi)) z (univ.erase i)) x i=_
 have E:(fun z=>starFieldA L 1 (d5 (scalarForm phi)) z (univ.erase i))=
   fun z=>(signA ({i}:Slot):ℂ)*((((aScale L z)^3:ℝ):ℂ)*partDeriv phi z i):=by
   funext z;rw [a_grad_coeff];ring
 rw [E]
 have H:=pd_const (signA ({i}:Slot):ℂ) (fun z=>(((aScale L z)^3:ℝ):ℂ)*partDeriv phi z i) x i (h i)
 rw [H,(singleton_sign i).1,←mul_assoc,a_single_sign,←mul_assoc,←pow_add]
 have A:(-1:ℂ)^(i.val+i.val)=1:=by fin_cases i <;>norm_num
 rw [A,one_mul]
def scalarPower(d:ℝ)(x:Chart):ℂ:=((x 4)^d:ℝ)
lemma pd_scalarPower(d:ℝ)(x:Chart)(hx:0<x 4)(i:Idx):
 partDeriv (scalarPower d) x i=if i=4 then ((d*(x 4)^(d-1):ℝ):ℂ) else 0:=by
 have H:isBoundary ({0,1}:Slot):=by decide
 have E:(fun y=>radialMode d (fun _=>1) y ({0,1}:Slot))=scalarPower d:=by funext y;simp [radialMode,H,scalarPower]
 rw [←E,radial_deriv d (fun _=>1) x hx _ i,if_pos H,mul_one]
lemma weighted_power(L d:ℝ)(y:Chart)(hy:0<y 4)(i:Idx):
 (((aScale L y)^3:ℝ):ℂ)*partDeriv (scalarPower d) y i=
 if i=4 then ((L^3*d:ℝ):ℂ)*scalarPower (d-4) y else 0:=by
 rw [pd_scalarPower d y hy i]
 by_cases E:i=4
 · simp only [E,if_true]
   unfold aScale scalarPower
   have H:(y 4)^(d-1)=(y 4)^(d-4)*(y 4)^3:=by
     rw [←Real.rpow_natCast,←Real.rpow_add hy]
     congr 1 <;>norm_num <;>ring
   rw [H];push_cast;field_simp [(show (y 4:ℂ)≠0 by exact_mod_cast hy.ne')] <;>ring
 · simp [E]
lemma weighted_eventual(L d:ℝ)(x:Chart)(hx:0<x 4)(i:Idx):
 (fun y=>(((aScale L y)^3:ℝ):ℂ)*partDeriv (scalarPower d) y i)=ᶠ[𝓝 x]
 fun y=>if i=4 then ((L^3*d:ℝ):ℂ)*scalarPower (d-4) y else 0:=by
 have H:∀ᶠ y:Chart in 𝓝 x,0<y 4:=(continuous_apply 4).continuousAt.eventually (lt_mem_nhds hx)
 filter_upwards [H] with y hy;exact weighted_power L d y hy i
lemma scalarPower_smooth(d:ℝ)(x:Chart)(hx:0<x 4):
 DifferentiableAt ℝ (scalarPower d) x:=by unfold scalarPower;fun_prop (disch:=exact hx.ne')
lemma weighted_smooth(L d:ℝ)(x:Chart)(hx:0<x 4)(i:Idx):
 DifferentiableAt ℝ (fun y=>(((aScale L y)^3:ℝ):ℂ)*partDeriv (scalarPower d) y i) x:=by
 apply DifferentiableAt.congr_of_eventuallyEq _ (weighted_eventual L d x hx i)
 by_cases h:i=4
 · simp only [h,ite_true]
   exact (scalarPower_smooth _ _ hx).const_mul _
 · simp [h]
lemma radial_density(L d:ℝ)(x:Chart)(hx:0<x 4):
 lorDiv L (scalarPower d) x=(L^3*d*(d-4)*(x 4)^(d-5):ℝ):=by
 unfold lorDiv
 have E(i:Idx):partDeriv (fun y=>(((aScale L y)^3:ℝ):ℂ)*partDeriv (scalarPower d) y i) x i=
   if i=4 then (L^3*d*(d-4)*(x 4)^(d-5):ℝ) else 0:=by
   have F:=(weighted_eventual L d x hx i).fderiv_eq (𝕜:=ℝ)
   unfold partDeriv at F ⊢
   rw [F]
   by_cases h:i=4
   · simp only [h,ite_true]
     change partDeriv (fun y=>((L^3*d:ℝ):ℂ)*scalarPower (d-4) y) x 4=_
     rw [pd_const _ _ _ _ (scalarPower_smooth _ _ hx),pd_scalarPower (d-4) x hx 4,if_pos rfl]
     norm_num;push_cast
     rw [show d-4-1=d-5 by ring]
     ring
   · simp [h]
 simp_rw [E]
 rw [sum_eq_single 4]
 · norm_num [lorSign]
 · intro i hi hn;simp [hn]
 · simp
theorem actual_scalar_indicial{L:ℝ}(hL:0<L)(d mu:ℝ)(x:Chart)(hx:0<x 4)
 (eqn:d5 (starFieldA L 1 (d5 (scalarForm (scalarPower d)))) x univ=
 (scalarMass mu L:ℂ)*starFieldA L 0 (scalarForm (scalarPower d)) x univ):
 d*(d-4)=L^2*scalarMass mu L:=by
 rw [actual_lor_box L _ x (fun i=>weighted_smooth L d x hx i),radial_density L d x hx,scalar_top] at eqn
 unfold scalarPower aScale at eqn
 have E:(x 4)^d=(x 4)^(d-5)*(x 4)^5:=by
   rw [←Real.rpow_natCast,←Real.rpow_add hx]
   congr 1 <;>norm_num <;>ring
 rw [E] at eqn
 have A:(L^3*d*(d-4)*(x 4)^(d-5))=scalarMass mu L*((L/x 4)^5*((x 4)^(d-5)*(x 4)^5)):=by exact_mod_cast eqn
 have B:(L/x 4)^5*((x 4)^(d-5)*(x 4)^5)=L^5*(x 4)^(d-5):=by field_simp [hx.ne'] <;>ring
 rw [B] at A
 have C:L^3*(x 4)^(d-5)≠0:=mul_ne_zero (pow_ne_zero _ hL.ne') (rpow_pos_of_pos hx _).ne'
 apply mul_right_cancel₀ C
 linear_combination A
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.actual_lor_box
#print axioms AdS5CFT4.Protected.KK.ThreeForm.actual_scalar_indicial
