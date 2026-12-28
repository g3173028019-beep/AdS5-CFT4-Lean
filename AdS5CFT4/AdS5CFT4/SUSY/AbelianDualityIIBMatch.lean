import AdS5CFT4.SUSY.AbelianDualityMatter
import AdS5CFT4.SUSY.ModularSpinPhase
/-! The independently measured four-dimensional canonically
normalized photon phase and opposite-helicity conjugate.
Only now compare the actual Q phase squared with the prior
independent physical IIB compensating spin phase, in a
shared integer-matrix and upper-half-plane convention. This
matches the numerical phase/sign choice, not an identification
of the full bulk and boundary Hilbert spaces. -/
noncomputable section
open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.SUSY.AbelianDual
def normalizedMinus(y:ℝ)(E B:V)(i j:Ix):ℂ:=(Real.sqrt y:ℂ)*chiralFormMinus E B i j
theorem actual_chiral_reality(y:ℝ)(E B:V)(i j:Ix):
 normalizedMinus y E B i j=star (normalizedPlus y E B i j):=by
 unfold normalizedMinus normalizedPlus chiralFormMinus chiralFormPlus
 simp [Complex.star_def,map_mul,map_sub,map_div,Complex.conj_I]
theorem actual_normalized_minus(M:SL)(x:ℝ){y:ℝ}(h:0<y)(E B:V)(i j:Ix):
 normalizedMinus (newY M x y) (newE M x y E B) (newB M x y E B) i j=
 (emPhase M x y)⁻¹*normalizedMinus y E B i j:=by
 rw [actual_chiral_reality,actual_normalized_plus M x h,star_mul,←actual_chiral_reality]
 have U:=actual_phase_unit M x h
 have E:=unit_phase_product (emPhase M x y) U
 have Z:emPhase M x y≠0:=by intro h;rw [h,norm_zero] at U;norm_num at U
 have F:star (emPhase M x y)=(emPhase M x y)⁻¹:=eq_inv_of_mul_eq_one_left E
 rw [F];ring
def realSL(M:SL(2,ℤ)):SL where
 a:=(M 0 0:ℤ)
 b:=(M 0 1:ℤ)
 c:=(M 1 0:ℤ)
 d:=(M 1 1:ℤ)
 det_one:=by
  have H:=M.det_coe
  rw [Matrix.det_fin_two] at H
  exact_mod_cast H
lemma phaseDen_matches(M:SL(2,ℤ))(τ:ℍ):phaseDen (realSL M) τ.re τ.im=denom M τ:=by
 unfold phaseDen reDen imDen realSL UpperHalfPlane.denom
 change (((M 1 0:ℤ):ℝ)*τ.re+((M 1 1:ℤ):ℝ):ℝ)+Complex.I*((((M 1 0:ℤ):ℝ)*τ.im:ℝ):ℂ)=
  (((M 1 0:ℤ):ℝ):ℂ)*(τ:ℂ)+(((M 1 1:ℤ):ℝ):ℂ)
 apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im] <;>ring
theorem actual_phase_matches(M:SL(2,ℤ))(τ:ℍ):
 emPhase (realSL M) τ.re τ.im=IIBSpin.unitPhase (denom M τ):=by
 unfold emPhase IIBSpin.unitPhase
 rw [←phaseDen_matches M τ,Complex.norm_def,phaseDen_normSq]
theorem physical_supercharge_phase_matches(M:SL(2,ℤ))(τ:ℍ)(v:ℂ)
 (hv:v^2=emPhase (realSL M) τ.re τ.im):
 (v⁻¹)^2=IIBSpin.modularSpinSq M τ:=by
 rw [IIBSpin.modularSpinSq,inv_pow,hv,actual_phase_matches]
#print axioms actual_normalized_minus
#print axioms actual_phase_matches
#print axioms physical_supercharge_phase_matches
end AdS5CFT4.SUSY.AbelianDual
