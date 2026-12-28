import AdS5CFT4.Localization.TwistedBetheSU2Jacobian
import AdS5CFT4.Localization.BetheAffineDerivative
/-! All finite-color directional derivatives of the actual exponentiated
elliptic Bethe equations, on a regular Bethe root. This gives the
weight-Laplacian color block and multiplier direction, with no choice
of global logarithm or asserted nondegenerate Bethe residue. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.TwistedBethe
open DefectIndexTheta
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def allRow(τ:ℂ)(δ:Fin 3→ℂ)(u:ι→ℂ)(p:ι):ℂ:=∏q:ι,kernel τ δ (u q-u p)
def allBA(τ:ℂ)(δ:Fin 3→ℂ)(u:ι→ℂ)(w:ℂ)(p:ι):ℂ:=exp2 w/allRow τ δ u p
def regularAll(τ:ℂ)(δ:Fin 3→ℂ)(u:ι→ℂ):Prop:=∀p q,nonpole τ δ (u q-u p)
def tangent(u v:ι→ℂ)(t:ℂ):ι→ℂ:=fun p↦u p+t*v p
def lap(τ:ℂ)(δ:Fin 3→ℂ)(u v:ι→ℂ)(p:ι):ℂ:=
  ∑q:ι,L τ δ (u q-u p)*(v p-v q)
theorem allrow_ne {τ:ℂ}{δ:Fin 3→ℂ}{u:ι→ℂ}(R:regularAll τ δ u)(p:ι):
    allRow τ δ u p≠0:=by
  unfold allRow
  exact prod_ne_zero_iff.mpr (fun q _↦nonpole_ne (R p q))

theorem one_pair_derivative {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(u v:ι→ℂ)(p q:ι)(R:regularAll τ δ u):
    HasDerivAt (fun t:ℂ↦kernel τ δ (tangent u v t q-tangent u v t p))
      (deriv (kernel τ δ) (u q-u p)*(v q-v p)) 0:=by
  have H: (fun t:ℂ↦kernel τ δ (tangent u v t q-tangent u v t p))=
    fun t:ℂ↦kernel τ δ (u q-u p+t*(v q-v p)):=by
    funext t;unfold tangent;congr 1;ring
  rw [H]
  exact affine_chain _ _ _ _ (kernelD T δ (u q-u p) (R p q))

theorem actual_row_derivative {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(u v:ι→ℂ)(p:ι)(R:regularAll τ δ u):
    HasDerivAt (fun t:ℂ↦allRow τ δ (tangent u v t) p)
      (allRow τ δ u p*(∑q:ι,L τ δ (u q-u p)*(v q-v p))) 0:=by
  have D:=HasDerivAt.fun_finsetProd (u:=univ) (fun q _↦one_pair_derivative T δ u v p q R)
  convert D using 1
  · rfl
  unfold tangent
  simp only [zero_mul,add_zero,smul_eq_mul]
  rw [mul_sum]
  apply sum_congr rfl;intro q _
  unfold allRow L
  rw [←prod_erase_mul univ _ (mem_univ q)]
  field_simp [nonpole_ne (R p q)] <;>ring

theorem actual_BA_derivative {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(u v:ι→ℂ)(p:ι)(w h:ℂ)
    (R:regularAll τ δ u)(W:exp2 w=allRow τ δ u p):
    HasDerivAt (fun t:ℂ↦allBA τ δ (tangent u v t) (w+t*h) p)
      (2*(Real.pi:ℂ)*I*h+lap τ δ u v p) 0:=by
  have D:=actual_row_derivative T δ u v p R
  have F:HasDerivAt (fun t:ℂ↦exp2 (w+t*h)) (2*(Real.pi:ℂ)*I*exp2 w*h) 0:=
    affine_chain _ _ _ _ (expD w)
  have E:allRow τ δ (tangent u v 0) p=allRow τ δ u p:=by
    congr 1
    funext q
    unfold tangent
    rw [zero_mul,add_zero]
  have G:=F.fun_div D (by rw [E];exact allrow_ne R p)
  convert G using 1
  · rfl
  rw [E,zero_mul,add_zero,W]
  unfold lap
  have S:(∑q:ι,L τ δ (u q-u p)*(v q-v p))=-(∑q:ι,L τ δ (u q-u p)*(v p-v q)):=by
    rw [←sum_neg_distrib]
    apply sum_congr rfl;intro q _;ring
  rw [S]
  field_simp [allrow_ne R p] <;>ring

theorem center_null (τ:ℂ)(δ:Fin 3→ℂ)(u:ι→ℂ)(c:ℂ)(p:ι):
    lap τ δ u (fun _↦c) p=0:=by simp [lap]

theorem lap_total_zero {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(u v:ι→ℂ)(R:regularAll τ δ u):
    (∑p:ι,lap τ δ u v p)=0:=by
  unfold lap
  have H:(∑p:ι,∑q:ι,L τ δ (u q-u p)*(v p-v q))=
      -(∑p:ι,∑q:ι,L τ δ (u q-u p)*(v p-v q)):=by
    calc
      _=(∑p:ι,∑q:ι,L τ δ (u p-u q)*(v q-v p)):=sum_comm
      _=_:=by
        simp only [←sum_neg_distrib]
        apply sum_congr rfl;intro p _
        apply sum_congr rfl;intro q _
        rw [show u p-u q=-(u q-u p) by ring,L_even T δ _ (R p q)]
        ring
  linear_combination H/2
#print axioms actual_BA_derivative
#print axioms lap_total_zero
end AdS5CFT4.Localization.TwistedBethe
