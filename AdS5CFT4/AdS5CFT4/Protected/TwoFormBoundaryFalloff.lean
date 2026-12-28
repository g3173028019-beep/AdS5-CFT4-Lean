import AdS5CFT4.Protected.TwoFormBoundaryVariation
import AdS5CFT4.Protected.TwoFormBoundarySelectedPair
/-! The light signed branch mL=−k has + chirality source z^(−k)
and − chirality response z^k. These are the actual independently
solved radial eigenmodes, not scalar boundary exponents substituted
for a one-derivative two-form action. For the checked variational
boundary term, the source-response cross pairing is exactly cutoff
independent. A selected nonzero physical cross polarization fixes
its sign with the negative branch's diagonal action coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.Action
open Complex BoundaryPolarization
open scoped ComplexConjugate
def lightData(k:ℕ)(z:ℝ)(v w:Coeff):Coeff:=fun I=>
 ((z^(-(k:ℝ)):ℝ):ℂ)*chirPlus v I+((z^(k:ℝ):ℝ):ℂ)*chirMinus w I
lemma star_add_coeff(v w:Coeff)(I:Slot):boundaryStar (fun K=>v K+w K) I=boundaryStar v I+boundaryStar w I:=by unfold boundaryStar;ring
lemma star_scale_coeff(v:Coeff)(c:ℂ)(I:Slot):boundaryStar (fun K=>c*v K) I=c*boundaryStar v I:=by unfold boundaryStar;ring
lemma light_plus(k:ℕ)(z:ℝ)(v w:Coeff)(I:BSlot):
 chirPlus (lightData k z v w) I.1=((z^(-(k:ℝ)):ℝ):ℂ)*chirPlus v I.1:=by
 unfold chirPlus lightData boundaryStar
 -- Here use eigen identities in the actual two-slot boundary frame.
 have P:=plus_eigen v I.1 I.2
 have M:=minus_eigen w I.1 I.2
 unfold boundaryStar at P M
 -- Preserve the same original chiral projectors in the linear terms.
 change (((z^(-(k:ℝ)):ℝ):ℂ)*chirPlus v I.1+((z^(k:ℝ):ℝ):ℂ)*chirMinus w I.1+
   Complex.I*((signA I.1ᶜ:ℂ)*(((z^(-(k:ℝ)):ℝ):ℂ)*chirPlus v (boundaryOther I.1)+((z^(k:ℝ):ℝ):ℂ)*chirMinus w (boundaryOther I.1))))/2=
    ((z^(-(k:ℝ)):ℝ):ℂ)*chirPlus v I.1
 linear_combination (((z^(-(k:ℝ)):ℝ):ℂ)/2)*P+(((z^(k:ℝ):ℝ):ℂ)/2)*M
lemma light_minus(k:ℕ)(z:ℝ)(v w:Coeff)(I:BSlot):
 chirMinus (lightData k z v w) I.1=((z^(k:ℝ):ℝ):ℂ)*chirMinus w I.1:=by
 have H:=projectors_sum (lightData k z v w) I.1
 rw [light_plus k z v w I] at H
 unfold lightData at H ⊢
 linear_combination H
lemma hermitian_congr(B C D E:Coeff)(H:∀I:BSlot,B I.1=D I.1)(K:∀I:BSlot,C I.1=E I.1):
 hermitianWedge B C=hermitianWedge D E:=by
 unfold hermitianWedge
 have L:wedgePair (fun I=>conj (B I)) C=wedgePair (fun I=>conj (D I)) C:=
   pair_congr_left _ _ _ (fun I=>congrArg (fun x:ℂ=>conj x) (H I))
 rw [L,pair_congr_right _ _ _ K]
lemma hermitian_scales(B C:Coeff)(a b:ℂ):hermitianWedge (fun I=>a*B I) (fun I=>b*C I)=conj a*b*hermitianWedge B C:=by
 unfold hermitianWedge
 simp_rw [map_mul]
 rw [pair_left_scale,pair_right_scale]
 ring
lemma radial_power_cancel(k:ℕ){z:ℝ}(hz:0<z):
 ((z^(-(k:ℝ)):ℝ):ℂ)*((z^(k:ℝ):ℝ):ℂ)=1:=by
 rw [←Complex.ofReal_mul,Real.rpow_neg hz.le,inv_mul_cancel₀ (Real.rpow_pos_of_pos hz _).ne',Complex.ofReal_one]
theorem light_actual_boundary_pair(k:ℕ){z:ℝ}(hz:0<z)(v w dv dw:Coeff):
 theta (lightData k z v w) (lightData k z dv dw)+
 deriv (fun t=>chiralCounter (line (lightData k z v w) (lightData k z dv dw) t)) 0=
 Complex.I*(hermitianWedge (chirPlus dv) (chirMinus w)-hermitianWedge (chirMinus w) (chirPlus dv)):=by
 rw [plus_source_variation]
 rw [hermitian_congr _ _ (fun I=>((z^(-(k:ℝ)):ℝ):ℂ)*chirPlus dv I) (fun I=>((z^(k:ℝ):ℝ):ℂ)*chirMinus w I) (light_plus k z dv dw) (light_minus k z v w),
   hermitian_congr _ _ (fun I=>((z^(k:ℝ):ℝ):ℂ)*chirMinus w I) (fun I=>((z^(-(k:ℝ)):ℝ):ℂ)*chirPlus dv I) (light_minus k z v w) (light_plus k z dv dw)]
 rw [hermitian_scales,hermitian_scales]
 simp only [Complex.conj_ofReal]
 have R:((z^(k:ℝ):ℝ):ℂ)*((z^(-(k:ℝ)):ℝ):ℂ)=1:=by rw [mul_comm,radial_power_cancel k hz]
 rw [radial_power_cancel k hz,R]
 simp
/-- Signed canonical source response of the physically normalized
light branch, on the same nonzero chiral sample. The coefficient
is positive before the boundary-to-bulk integral is evaluated. -/
theorem light_selected_canonical{L G10 G5 z:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)(hz:0<z)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)(k:ℕ):
 -((externalKinetic L G10 k*(plusMass k L-minusMass k L):ℝ):ℂ)*
  (theta (lightData k z sample sample) (lightData k z sample sample)+
   deriv (fun t=>chiralCounter (line (lightData k z sample sample) (lightData k z sample sample) t)) 0)=
 ((L^3/(8*Real.pi*G5*(4:ℝ)^k*((k:ℝ)+1)):ℝ):ℂ):=by
 have H:hermitianWedge (chirMinus sample) (chirPlus sample)= -Complex.I/2:=by
   rw [←hermitian_flip (chirPlus sample) (chirMinus sample),opposite_sample_pair]
   norm_num [map_ofNat,Complex.conj_I]
 rw [light_actual_boundary_pair k hz,opposite_sample_pair,H]
 rw [physical_diagonal_coefficient hL h10 h5 eh]
 linear_combination -((L^3/(8*Real.pi*G5*(4:ℝ)^k*((k:ℝ)+1)):ℝ):ℂ)*Complex.I_mul_I
end AdS5CFT4.Protected.KK.ThreeForm.Action
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.light_actual_boundary_pair
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.light_selected_canonical
