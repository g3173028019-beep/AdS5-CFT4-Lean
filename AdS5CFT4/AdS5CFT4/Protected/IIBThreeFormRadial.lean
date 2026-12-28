import AdS5CFT4.Protected.IIBThreeFormMass
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Actual zero-boundary-momentum coordinate profiles for the signed
first-order AdS5 2-form operator. The boundary chirality is the
Lorentzian four-dimensional two-form Hodge star; its square is
negative and the chiral complex eigenvalues are ±i. Both falloffs
come from the true d and curved Hodge, not a postulated indicial
quadratic. Only the standard boundary scaling dictionary is external. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Real Complex
open scoped BigOperators
def isBoundary(I:Slot):Prop:=I.card=2 ∧ (4:Idx)∉I
instance(I:Slot):Decidable (isBoundary I):=by unfold isBoundary;infer_instance
def boundaryOther(I:Slot):Slot:=Iᶜ.erase 4
def boundaryStar(v:Coeff):Coeff:=fun I=>(signA Iᶜ:ℂ)*v (boundaryOther I)
set_option maxRecDepth 5000 in
theorem boundary_complement : ∀I:Slot,isBoundary I→isBoundary (boundaryOther I) ∧ boundaryOther (boundaryOther I)=I ∧
 signA Iᶜ*signA (boundaryOther I)ᶜ= -1:=by decide
set_option maxRecDepth 5000 in
theorem boundary_insert : ∀I:Slot,isBoundary I→(4:Idx)∈Iᶜ ∧ before Iᶜ 4=2:=by decide
theorem boundary_square(v:Coeff)(I:Slot)(h:isBoundary I):boundaryStar (boundaryStar v) I= -v I:=by
 obtain ⟨_,E,H⟩:=boundary_complement I h
 unfold boundaryStar
 rw [E,←mul_assoc,show (signA Iᶜ:ℂ)*(signA (boundaryOther I)ᶜ:ℂ)= -1 by exact_mod_cast H]
 ring
def radialMode(d:ℝ)(v:Coeff):Field:=fun x I=>
 if isBoundary I then ((x 4)^d:ℝ)*v I else 0
lemma radial_deriv(d:ℝ)(v:Coeff)(x:Chart)(hx:0<x 4)(K:Slot)(i:Idx):
 partDeriv (fun y=>radialMode d v y K) x i=
 if isBoundary K then if i=4 then ((d*(x 4)^(d-1):ℝ):ℂ)*v K else 0 else 0:=by
 by_cases h:isBoundary K
 · simp only [radialMode,h,ite_true]
   unfold partDeriv
   let p:Chart→L[ℝ] ℝ:=ContinuousLinearMap.proj 4
   have E:=((Real.hasDerivAt_rpow_const (x:=x 4) (p:=d) (Or.inl hx.ne')).comp_hasFDerivAt x p.hasFDerivAt)
   have F:=Complex.ofRealCLM.hasFDerivAt.comp x E
   have G:=F.mul_const (v K)
   change (fderiv ℝ (fun y=> (Complex.ofRealCLM ∘ (fun z:ℝ=>z^d) ∘ p) y*v K) x) (basis i)=_
   rw [G.fderiv]
   by_cases hi:i=4
   · simp [p,basis,hi];ring
   · simp [p,basis,hi,Ne.symm hi]
 · simp [radialMode,h,partDeriv]
lemma radial_d(d:ℝ)(v:Coeff)(x:Chart)(hx:0<x 4)(I:Slot)(h:isBoundary I):
 d5 (radialMode d v) x Iᶜ=((d*(x 4)^(d-1):ℝ):ℂ)*v (boundaryOther I):=by
 obtain ⟨A,E⟩:=boundary_insert I h
 unfold d5
 rw [sum_eq_single 4]
 · rw [radial_deriv d v x hx,if_pos (show isBoundary (Iᶜ.erase 4) from (boundary_complement I h).1),if_pos rfl,E]
   norm_num [boundaryOther]
 · intro i hi ne;rw [radial_deriv d v x hx];simp [ne]
 · intro hn;exact (hn A).elim
lemma radial_d_no(d:ℝ)(v:Coeff)(x:Chart)(hx:0<x 4)(I:Slot)(h:(4:Idx)∈I):
 d5 (radialMode d v) x Iᶜ=0:=by
 unfold d5
 apply sum_eq_zero;intro i hi
 have ne:i≠4:=by intro e;subst i;exact (show (4:Idx)∉I by simpa using hi) h
 rw [radial_deriv d v x hx];simp [ne]
/-- True orthogonal-frame Hodge factor applied to the actual
coordinate radial derivative; d/L rather than d−2/L is the signed
eigenvalue of this coordinate two-form. -/
theorem radial_mass{L:ℝ}(hL:0<L)(d:ℝ)(v:Coeff)(x:Chart)(hx:0<x 4)(I:Slot)(h:isBoundary I):
 massOp L (radialMode d v) x I=
 (d/L:ℝ)*((x 4)^d:ℝ)*(Complex.I*boundaryStar v I):=by
 have scale:hScale (aScale L x) 3=(x 4)/L:=by unfold hScale aScale;field_simp [hL.ne',hx.ne']
 unfold massOp cscale starFieldA starA
 rw [scale,radial_d d v x hx I h]
 unfold boundaryStar
 have E:x 4*((x 4)^(d-1))=(x 4)^d:=by
   calc _=(x 4)^(1:ℝ)*(x 4)^(d-1):=by rw [Real.rpow_one]
    _=(x 4)^(1+(d-1)):=(Real.rpow_add hx _ _).symm
    _=_:=by congr 1;ring
 push_cast
 have E':(x 4:ℂ)*((x 4)^(d-1):ℝ)=((x 4)^d:ℝ):=by exact_mod_cast E
 linear_combination ((d:ℂ)/(L:ℂ)*Complex.I*(signA Iᶜ:ℂ)*v (boundaryOther I))*E'
theorem no_radial_slot{L:ℝ}(hL:0<L)(d:ℝ)(v:Coeff)(x:Chart)(hx:0<x 4)(I:Slot)(h:(4:Idx)∈I):
 massOp L (radialMode d v) x I=0:=by
 unfold massOp cscale starFieldA starA
 rw [radial_d_no d v x hx I h];ring
theorem chiral_mass{L:ℝ}(hL:0<L)(e:ℝ)(d:ℝ)(v:Coeff)(x:Chart)(hx:0<x 4)(I:Slot)(h:isBoundary I)
 (chirality:Complex.I*boundaryStar v I=(e:ℂ)*v I):
 massOp L (radialMode d v) x I=(d*e/L:ℝ)*radialMode d v x I:=by
 rw [radial_mass hL d v x hx I h,chirality,radialMode,if_pos h]
 push_cast;ring
/-- Nonzero chiral modes have the real signed radial powers ±mL.
In standard quantization the two-form conformal dimension is
2+|mL|. This last formula uses the usual AdS/CFT source/response
boundary weight for a covariant rank-two tensor, explicitly not a
statement of nonperturbative protection. -/
theorem radial_rates{L:ℝ}(hL:0<L)(m e d:ℝ)(he:e=1∨e= -1)(v:Coeff)(x:Chart)(hx:0<x 4)
 (I:Slot)(h:isBoundary I)(hn:v I≠0)(ch:Complex.I*boundaryStar v I=(e:ℂ)*v I)
 (mode:massOp L (radialMode d v) x I=(m:ℂ)*radialMode d v x I):
 d=m*L∨d= -m*L:=by
 rw [chiral_mass hL e d v x hx I h ch] at mode
 have nz:radialMode d v x I≠0:=by
   rw [radialMode,if_pos h];exact mul_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos hx d).ne') hn
 have R:=mul_right_cancel₀ nz mode
 have M:d*e/L=m:=by exact_mod_cast R
 rcases he with he|he
 · rw [he,mul_one] at M;left;exact (div_eq_iff hL.ne').mp M
 · rw [he,mul_neg_one] at M;right;have A: -d=m*L:=(div_eq_iff hL.ne').mp M;linarith
def standardDimension(m L:ℝ):ℝ:=2+|m*L|
theorem dimensions(k:ℕ)(m L:ℝ)(h:m*L= -(k:ℝ)∨m*L=(k:ℝ)+4):
 standardDimension m L=(k:ℝ)+2∨standardDimension m L=(k:ℝ)+6:=by
 unfold standardDimension
 rcases h with h|h
 · left;rw [h,abs_neg,abs_of_nonneg (by positivity)];ring
 · right;rw [h,abs_of_nonneg (by positivity)];ring
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.radial_mass
#print axioms AdS5CFT4.Protected.KK.ThreeForm.radial_rates
#print axioms AdS5CFT4.Protected.KK.ThreeForm.dimensions
