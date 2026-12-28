import AdS5CFT4.Protected.TwoFormActionMetric
import AdS5CFT4.Protected.TwoFormBoundaryPolarization
/-! Radial primitive of the actual five-dimensional derivative pair.
Arbitrary differentiable complex boundary coefficient profiles are
inserted into the original real Poincare field and exterior derivative.
For these homogeneous tangential profiles, the radial integration by
parts boundary form is literally the already checked Lorentzian wedge.
No generic bulk integration theorem is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.Action
open Finset Complex BoundaryPolarization
open scoped BigOperators ComplexConjugate
abbrev Profile:=ℝ→Coeff
def radial(B:Profile):Field:=fun x I=>if isBoundary I then B (x 4) I else 0
def dot(B:Profile)(z:ℝ):Coeff:=fun I=>deriv (fun t=>B t I) z
def regular(B:Profile)(z:ℝ):Prop:=∀I:Slot,DifferentiableAt ℝ (fun t=>B t I) z
lemma radial_diff(B:Profile)(x:Chart)(K:Slot)(i:Idx)(H:regular B (x 4)):
 partDeriv (fun y=>radial B y K) x i=if isBoundary K then if i=4 then dot B (x 4) K else 0 else 0:=by
 by_cases h:isBoundary K
 · simp only [radial,h,ite_true]
   unfold partDeriv dot
   let p:Chart→L[ℝ]ℝ:=ContinuousLinearMap.proj 4
   have Hp:HasDerivAt (fun t=>B t K) (deriv (fun t=>B t K) (x 4)) (p x):=by simpa [p] using (H K).hasDerivAt
   have E:=Hp.hasFDerivAt.comp x p.hasFDerivAt
   change fderiv ℝ ((fun t=>B t K)∘p) x (basis i)=_
   rw [E.fderiv]
   by_cases hi:i=4
   · simp [p,basis,hi]
   · simp [p,basis,hi,Ne.symm hi]
 · simp [radial,h,partDeriv]
lemma radial_curl(B:Profile)(x:Chart)(I:Slot)(h:isBoundary I)(H:regular B (x 4)):
 d5 (radial B) x Iᶜ=dot B (x 4) (boundaryOther I):=by
 obtain ⟨A,E⟩:=boundary_insert I h
 unfold d5
 rw [sum_eq_single 4]
 · rw [radial_diff B x _ _ H,if_pos (show isBoundary (Iᶜ.erase 4) from (boundary_complement I h).1),if_pos rfl,E]
   norm_num [boundaryOther]
 · intro i hi ne;rw [radial_diff B x _ _ H];simp [ne]
 · intro hn;exact (hn A).elim
set_option maxRecDepth 6000 in
lemma radial_sign:∀I:Slot,isBoundary I→sort5 I Iᶜ=sort5 I (boundaryOther I):=by decide +kernel
lemma radial_wedge(B C:Profile)(x:Chart)(H:regular C (x 4)):
 wedge23 (fun I=>conj (radial B x I)) (d5 (radial C) x)=hermitianWedge (B (x 4)) (dot C (x 4)):=by
 unfold wedge23 hermitianWedge wedgePair
 have E(I:Slot):(if I.card=2 then (sort5 I Iᶜ:ℂ)*conj (radial B x I)*d5 (radial C) x Iᶜ else 0)=
   if isBoundary I then (sort5 I (boundaryOther I):ℂ)*conj (B (x 4) I)*dot C (x 4) (boundaryOther I) else 0:=by
   by_cases b:isBoundary I
   · rw [if_pos b.1,if_pos b,radial_curl C x I b H,radial_sign I b]
     simp [radial,b]
   · simp [radial,b]
 simp_rw [E,←sum_filter]
 rw [←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
 rfl
/-- The volume-weighted original M derivative term has exactly the
radial wedge coefficient, including sign and absence of L/z. -/
theorem actual_radial_pair{L:ℝ}(hL:0<L)(B C:Profile)(x:Chart)(hx:0<x 4)(H:regular C (x 4)):
 pair (aScale L x) 2 (radial B x) (massOp L (radial C) x)=
 -Complex.I*hermitianWedge (B (x 4)) (dot C (x 4)):=by
 change pair (aScale L x) 2 (radial B x) (Istar (aScale L x) (d5 (radial C) x))=_
 rw [physical_wedge (positive_a hL hx).ne',radial_wedge B C x H]
lemma hasDeriv_conjugate(f:ℝ→ℂ)(z:ℝ)(H:DifferentiableAt ℝ f z):
 HasDerivAt (fun t=>conj (f t)) (conj (deriv f z)) z:=by
 have A:=((Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp z H.hasDerivAt.hasFDerivAt).hasDerivAt
 convert A using 1
 · funext t;rfl
 · simp
/-- Actual derivative of the boundary primitive, so no discarded
radial total derivative or assumed Green identity. -/
theorem wedge_product_deriv(B C:Profile)(z:ℝ)(hB:regular B z)(hC:regular C z):
 HasDerivAt (fun t=>hermitianWedge (B t) (C t))
   (hermitianWedge (dot B z) (C z)+hermitianWedge (B z) (dot C z)) z:=by
 unfold hermitianWedge wedgePair
 rw [←sum_add_distrib]
 apply HasDerivAt.fun_sum
 intro I _
 have H:=((hasDeriv_conjugate (fun t=>B t I.1) z (hB I.1)).const_mul (wedgeSign I:ℂ)).mul (hC (other I).1).hasDerivAt
 convert H using 1 <;>rfl
/-- Local radial Hermitian Green identity for the original M pair. -/
theorem actual_green_boundary{L:ℝ}(hL:0<L)(B C:Profile)(x:Chart)(hx:0<x 4)(hB:regular B (x 4))(hC:regular C (x 4)):
 pair (aScale L x) 2 (radial B x) (massOp L (radial C) x)-
 conj (pair (aScale L x) 2 (radial C x) (massOp L (radial B) x))=
 -Complex.I*deriv (fun t=>hermitianWedge (B t) (C t)) (x 4):=by
 rw [actual_radial_pair hL B C x hx hC,actual_radial_pair hL C B x hx hB,(wedge_product_deriv B C (x 4) hB hC).deriv]
 have X:conj (hermitianWedge (C (x 4)) (dot B (x 4)))=hermitianWedge (dot B (x 4)) (C (x 4)):=by
   unfold hermitianWedge wedgePair
   rw [map_sum,←Equiv.sum_comp other (fun I:BSlot=>(wedgeSign I:ℂ)*conj (dot B (x 4) I.1)*C (x 4) (other I).1)]
   apply sum_congr rfl;intro I _
   rw [other_sign,twice_other]
   simp;ring
 rw [map_mul,map_neg,Complex.conj_I,X]
 ring
end AdS5CFT4.Protected.KK.ThreeForm.Action
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.actual_radial_pair
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.actual_green_boundary
