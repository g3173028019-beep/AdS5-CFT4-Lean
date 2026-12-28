import AdS5CFT4.Perturbative.DualHiggsBoxL1

/-! Actual finite special conformal transformation on the Higgs mass
regulator and four-dimensional loop measure, as composition of the
verified inversion and ordinary physical translation. The mass
coordinates transform, so a fixed equal-mass slice is not an invariant
subspace in general. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual.Higgs
open Real MeasureTheory
open scoped RealInnerProductSpace

def translate(b:E4)(a:Region):Region:=(a.1+b,a.2)
def sct(b:E4)(a:Region):Region:=inv5 (translate b (inv5 a))
def sctDen(b:E4)(a:Region):ℝ:=1+2*(inner ℝ a.1 b) + ‖b‖^2*radius a

theorem gap_translate(b:E4)(a d:Region):gap (translate b a) (translate b d)=gap a d:=by
  unfold gap translate
  simp [add_sub_add_right_eq_sub]

theorem prop_translate(b:E4)(a:Region)(x:E4):
    prop (translate b a) (x+b)=prop a x:=by
  unfold prop
  change (gap (translate b (loop x)) (translate b a))⁻¹=_
  rw [gap_translate]

theorem density_translate(b:E4)(q:Quad)(x:E4):
    density (translate b ∘ q) (x+b)=density q x:=by
  unfold density numerator kernel
  simp only [Function.comp_apply,gap_translate,prop_translate]

theorem value_translate(b:E4)(q:Quad):value (translate b ∘ q)=value q:=by
  unfold value
  rw [←integral_add_right_eq_self (density (translate b ∘ q)) b]
  simp_rw [density_translate]

theorem inv_mass(a:Region)(M:a.2≠0):(inv5 a).2≠0:=
  div_ne_zero M (radius_pos a M).ne'

theorem sct_preserves_mass(b:E4)(a:Region)(M:a.2≠0):(sct b a).2≠0:=
  inv_mass _ (inv_mass a M)

theorem actual_sct_value(b:E4)(q:Quad)(M:∀i,(q i).2≠0):
    value (sct b ∘ q)=value q:=by
  change value (inv5 ∘ (translate b ∘ (inv5 ∘ q)))=value q
  calc
    _=value (translate b ∘ (inv5 ∘ q)):=actual_higgs_box_invariance (translate b ∘ (inv5 ∘ q))
      (fun i=>radius_pos _ (inv_mass (q i) (M i)))
    _=value (inv5 ∘ q):=value_translate b _
    _=_:=actual_higgs_box_invariance q (fun i=>radius_pos _ (M i))

theorem translated_radius(b:E4)(a:Region)(M:a.2≠0):
    radius (translate b (inv5 a))=sctDen b a/radius a:=by
  have A:=radius_pos a M
  unfold translate inv5
  change ‖(radius a)⁻¹•a.1+b‖^2+(a.2/radius a)^2=_
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr A),
    real_inner_smul_left]
  unfold sctDen
  field_simp [A.ne']
  unfold radius
  ring

theorem denominator_pos(b:E4)(a:Region)(M:a.2≠0):0<sctDen b a:=by
  have P:=radius_pos (translate b (inv5 a)) (inv_mass a M)
  rw [translated_radius b a M] at P
  simpa using (lt_div_iff₀ (radius_pos a M)).mp P

theorem actual_sct_mass(b:E4)(a:Region)(M:a.2≠0):
    (sct b a).2=a.2/sctDen b a:=by
  have A:=radius_pos a M
  have D:=denominator_pos b a M
  unfold sct inv5
  change (a.2/radius a)/radius (translate b (inv5 a))=_
  rw [translated_radius b a M]
  field_simp [A.ne',D.ne']

theorem actual_sct_position(b:E4)(a:Region)(M:a.2≠0):
    (sct b a).1=(sctDen b a)⁻¹•(a.1+(radius a)•b):=by
  have A:=radius_pos a M
  have D:=denominator_pos b a M
  unfold sct
  change (radius (translate b (inv5 a)))⁻¹•((radius a)⁻¹•a.1+b)=_
  rw [translated_radius b a M,inv_div,smul_add,smul_add,smul_smul,smul_smul]
  have E:radius a/sctDen b a*(radius a)⁻¹=(sctDen b a)⁻¹:=by field_simp [A.ne',D.ne']
  rw [E]
  rw [show radius a/sctDen b a=(sctDen b a)⁻¹*radius a by ring]

#print axioms actual_sct_value
#print axioms actual_sct_mass
#print axioms actual_sct_position
end AdS5CFT4.Perturbative.Dual.Higgs
