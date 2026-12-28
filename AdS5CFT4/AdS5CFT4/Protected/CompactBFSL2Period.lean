import AdS5CFT4.Protected.CompactBFRepresentative
import AdS5CFT4.Protected.TauModularMetric

/-! Arbitrary *constant* upper-half-plane axiodilaton in the selected
compact B,C sector. Use the canonical Einstein-frame G3 kinetic
norm |dC−τ dB|²/Im τ with ordinary compact field units. This is
the physical two-derivative IIB input; no nonconstant τ coupling
or quantum SL(2,Z) assertion. Real field coefficients, unlike
integer string charges, are arbitrary. The original Mathlib modular
action is used. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.CompactBF
open Matrix Complex UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

def period(p q:ℝ)(τ:ℍ):ℂ:=Complex.ofReal p-Complex.ofReal q*(τ:ℂ)
def kinFactor(p q:ℝ)(τ:ℍ):ℝ:=normSq (period p q τ)/τ.im
lemma determinant_real(M:SL(2,ℤ)):(M 0 0:ℝ)*(M 1 1:ℝ)-(M 0 1:ℝ)*(M 1 0:ℝ)=1:=by
 have D:M 0 0*M 1 1-M 0 1*M 1 0=1:=by simpa only [Matrix.det_fin_two] using M.det_coe
 exact_mod_cast D
lemma actual_real_period(M:SL(2,ℤ))(τ:ℍ)(p q:ℝ):
 period ((M 0 0:ℝ)*p+(M 0 1:ℝ)*q) ((M 1 0:ℝ)*p+(M 1 1:ℝ)*q) (M • τ)=period p q τ/denom M τ:=by
 let a:ℂ:=M 0 0;let b:ℂ:=M 0 1;let c:ℂ:=M 1 0;let d:ℂ:=M 1 1
 have hdet:a*d-b*c=1:=by unfold a b c d;exact_mod_cast determinant_real M
 have hd:c*(τ:ℂ)+d≠0:=by simpa only [ModularGroup.denom_apply,Complex.ofReal_intCast] using denom_ne_zero (M:GL (Fin 2) ℝ) τ
 have frac:((M • τ:ℍ):ℂ)=(a*(τ:ℂ)+b)/(c*(τ:ℂ)+d):=by rw [UpperHalfPlane.coe_specialLinearGroup_apply];simp [a,b,c,d]
 unfold period
 rw [frac,ModularGroup.denom_apply]
 push_cast
 change a*(p:ℂ)+b*(q:ℂ)-(c*(p:ℂ)+d*(q:ℂ))*((a*(τ:ℂ)+b)/(c*(τ:ℂ)+d))=((p:ℂ)-(q:ℂ)*(τ:ℂ))/(c*(τ:ℂ)+d)
 field_simp [hd];linear_combination ((p:ℂ)-(q:ℂ)*(τ:ℂ))*hdet

theorem kinetic_factor_covariant(M:SL(2,ℤ))(τ:ℍ)(p q:ℝ):
 kinFactor ((M 0 0:ℝ)*p+(M 0 1:ℝ)*q) ((M 1 0:ℝ)*p+(M 1 1:ℝ)*q) (M • τ)=kinFactor p q τ:=by
 unfold kinFactor
 rw [actual_real_period,normSq_div,ModularGroup.im_smul_eq_div_normSq]
 have H:normSq (denom M τ)≠0:=(normSq_pos.mpr (denom_ne_zero _ _)).ne'
 field_simp [H,τ.im_pos.ne']
lemma actual_real_kinetic_factor(τ:ℍ)(p q:ℝ):kinFactor p q τ=(p-τ.re*q)^2/τ.im+τ.im*q^2:=by
 unfold kinFactor period
 simp [normSq_apply,Complex.mul_re,Complex.mul_im]
 field_simp [τ.im_pos.ne'] <;>ring
lemma factor_nonnegative(τ:ℍ)(p q:ℝ):0≤kinFactor p q τ:=by unfold kinFactor;exact div_nonneg (normSq_nonneg _) τ.im_pos.le
lemma factor_zero(τ:ℍ)(p q:ℝ):kinFactor p q τ=0↔p=0∧q=0:=by
 rw [actual_real_kinetic_factor]
 have H:0≤(p-τ.re*q)^2/τ.im:=by positivity
 have J:0≤τ.im*q^2:=by positivity
 constructor
 · intro E
   have Q:τ.im*q^2=0:=by linarith
   have Z₂:q^2=0:=(mul_eq_zero.mp Q).resolve_left τ.im_pos.ne'
   have Z:q=0:=by nlinarith
   subst q
   have E':p^2/τ.im=0:=by simpa using E
   have P:p^2=0:= (div_eq_zero_iff.mp E').resolve_right τ.im_pos.ne'
   exact ⟨by nlinarith,rfl⟩
 · rintro ⟨rfl,rfl⟩;simp
#print axioms kinetic_factor_covariant
#print axioms actual_real_kinetic_factor
end AdS5CFT4.Protected.KK.ThreeForm.CompactBF
