import AdS5CFT4.Protected.DilatinoAngularNorm

/-! Canonical unit angular normalization for the actual two selected
monogenic dilatino towers, not a fitted five-dimensional action
coefficient. Multiplying the original norm-2 seed mode by
√[(k+1)(k+2)]/2 yields the same measured π³ angular norm for each k.
The remaining original dilatino quadratic field convention is an
independent choice in the physical source dictionary. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino
open AdS5CFT4.SUSY.SphereSpin AdS5CFT4.SUSY.SpinBilinear AdS5CFT4.SUSY.IIBSpin AdS5CFT4.Protected.RoundFive Matrix MeasureTheory Complex Real
open scoped BigOperators
lemma upper_chiral_pair(v:Spin6→ℂ)(h:χ *ᵥv=v):
    pair (upperV v) (upperV v) (1:M)=pair v v (1:Mat6):=by
  have E(i:AdS5CFT4.SUSY.SchurKK.Spin):v (Sum.inr i)=0:=by
    have J:=congrFun h (Sum.inr i)
    simp [χ,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply] at J
    linear_combination -J/2
  simp [pair,upperV,E,Fintype.sum_sum_type,Matrix.one_apply,ite_mul,mul_ite]
def unitScale(k:ℕ):ℝ:=sqrt (((k:ℝ)+1)*((k:ℝ)+2))/2
def scaledHeavy(k:ℕ)(s:S):V4:=(unitScale k:ℂ) • upperV (spinor k (real6 s))
def scaledLight(k:ℕ)(s:S):V4:=(unitScale k:ℂ) • upperV (posMode k (real6 s))
lemma scale_sq(k:ℕ):unitScale k^2=((k:ℝ)+1)*((k:ℝ)+2)/4:=by
  unfold unitScale;rw [div_pow,sq_sqrt (by positivity)];norm_num
lemma scale_pair(k:ℕ)(v:V4):pair ((unitScale k:ℂ) • v) ((unitScale k:ℂ) • v) (1:M)=
    ((unitScale k^2:ℝ):ℂ)*pair v v (1:M):=by
  rw [pair_left_smul,pair_right_smul]
  simp;push_cast;ring
theorem canonical_heavy_angular(k:ℕ):
   (∫s:S,pair (scaledHeavy k s) (scaledHeavy k s) (1:M) ∂angular)=(π:ℂ)^3:=by
  unfold scaledHeavy
  simp_rw [scale_pair,upper_chiral_pair _ (eigenspinor_chiral k _)]
  rw [integral_const_mul,heavy_angular_norm,scale_sq];push_cast
  field_simp [show ((k:ℂ)+1)≠0 by exact_mod_cast (show 0<(k:ℝ)+1 by positivity).ne',show ((k:ℂ)+2)≠0 by exact_mod_cast (show 0<(k:ℝ)+2 by positivity).ne'] <;>ring
theorem canonical_light_angular(k:ℕ):
   (∫s:S,pair (scaledLight k s) (scaledLight k s) (1:M) ∂angular)=(π:ℂ)^3:=by
  unfold scaledLight
  simp_rw [scale_pair,upper_chiral_pair _ (pos_chiral k _)]
  rw [integral_const_mul,light_angular_norm,scale_sq];push_cast
  field_simp [show ((k:ℂ)+1)≠0 by exact_mod_cast (show 0<(k:ℝ)+1 by positivity).ne',show ((k:ℂ)+2)≠0 by exact_mod_cast (show 0<(k:ℝ)+2 by positivity).ne'] <;>ring
#print axioms canonical_heavy_angular
#print axioms canonical_light_angular
end AdS5CFT4.Protected.Dilatino
