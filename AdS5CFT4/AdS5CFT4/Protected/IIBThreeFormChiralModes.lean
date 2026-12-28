import AdS5CFT4.Protected.IIBThreeFormRadial
/-! Nonempty actual local radial eigenmode families for both signed
KK branches and both boundary chiralities. The two distinct
falloffs arise by explicit complex Hodge projectors on the 4d
antisymmetric tensor, with radial components checked separately. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex
open scoped BigOperators
def chirPlus(v:Coeff):Coeff:=fun I=>(v I+Complex.I*boundaryStar v I)/2
def chirMinus(v:Coeff):Coeff:=fun I=>(v I-Complex.I*boundaryStar v I)/2
theorem plus_eigen(v:Coeff)(I:Slot)(h:isBoundary I):
 Complex.I*boundaryStar (chirPlus v) I=chirPlus v I:=by
 have S:=boundary_square v I h
 unfold boundaryStar at S
 unfold chirPlus boundaryStar
 have H:Complex.I*Complex.I= -1:=Complex.I_mul_I
 linear_combination (-(1:ℂ)/2)*S+
  (signA Iᶜ:ℂ)*(signA (boundaryOther I)ᶜ:ℂ)*v (boundaryOther (boundaryOther I))/2*H
theorem minus_eigen(v:Coeff)(I:Slot)(h:isBoundary I):
 Complex.I*boundaryStar (chirMinus v) I= -(chirMinus v I):=by
 have S:=boundary_square v I h
 unfold boundaryStar at S
 unfold chirMinus boundaryStar
 have H:Complex.I*Complex.I= -1:=Complex.I_mul_I
 linear_combination (1:ℂ)/2*S-
  (signA Iᶜ:ℂ)*(signA (boundaryOther I)ᶜ:ℂ)*v (boundaryOther (boundaryOther I))/2*H
def sample:Coeff:=fun I=>if I=({0,1}:Slot) then 1 else 0
lemma sample_boundary:isBoundary ({0,1}:Slot):=by decide
lemma sample_other:boundaryOther ({0,1}:Slot)=({2,3}:Slot):=by decide
theorem sample_nonzero:
 chirPlus sample ({0,1}:Slot)=(1:ℂ)/2 ∧ chirMinus sample ({0,1}:Slot)=(1:ℂ)/2:=by
 unfold chirPlus chirMinus boundaryStar sample
 rw [sample_other]
 have N:({2,3}:Slot)≠({0,1}:Slot):=by decide
 simp [N]
theorem plus_mode{L:ℝ}(hL:0<L)(m:ℝ)(v:Coeff)(x:Chart)(hx:0<x 4)(I:Slot)(hi:I.card=2):
 massOp L (radialMode (m*L) (chirPlus v)) x I=(m:ℂ)*radialMode (m*L) (chirPlus v) x I:=by
 by_cases A:(4:Idx)∈I
 · rw [no_radial_slot hL _ _ _ hx I A,radialMode,if_neg (by intro E;exact E.2 A),mul_zero]
 · have B:isBoundary I:=⟨hi,A⟩
   rw [chiral_mass hL 1 (m*L) _ x hx I B (by rw [plus_eigen v I B];norm_num)]
   have H:(m*L*1/L:ℝ)=m:=by field_simp [hL.ne']
   rw [H]
theorem minus_mode{L:ℝ}(hL:0<L)(m:ℝ)(v:Coeff)(x:Chart)(hx:0<x 4)(I:Slot)(hi:I.card=2):
 massOp L (radialMode (-m*L) (chirMinus v)) x I=(m:ℂ)*radialMode (-m*L) (chirMinus v) x I:=by
 by_cases A:(4:Idx)∈I
 · rw [no_radial_slot hL _ _ _ hx I A,radialMode,if_neg (by intro E;exact E.2 A),mul_zero]
 · have B:isBoundary I:=⟨hi,A⟩
   rw [chiral_mass hL (-1) (-m*L) _ x hx I B (by rw [minus_eigen v I B];norm_num)]
   have H:(-m*L*(-1)/L:ℝ)=m:=by field_simp [hL.ne']
   rw [H]
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.plus_mode
#print axioms AdS5CFT4.Protected.KK.ThreeForm.minus_mode
