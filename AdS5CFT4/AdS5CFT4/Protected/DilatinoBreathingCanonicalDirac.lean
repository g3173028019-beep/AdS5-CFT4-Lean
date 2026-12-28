import AdS5CFT4.Protected.DilatinoBreathingVertex
/-! Actual breathing-dependent dilatino equation after the genuinely
required fermion normalization. The nonconstant radial U contributes
the verified warp spin connection. The literal derivative of
ψ=e^(5U/6)χ cancels it exactly, leaving the separately measured
sphere and RR mass coefficients; no derivative coupling is dropped. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino.Breathing
open Matrix Real Finset AdS5CFT4.SUSY.IIBSpin
open scoped BigOperators

def warpCorrection(Ap Up U:ℝ):M32:=
 diracWarp (-5*U/3) (Ap-5*Up/3) Up-(extScale U:ℂ) • diracWarp 0 Ap 0

theorem actual_warp_correction(Ap Up U:ℝ):
 warpCorrection Ap Up U=((-(5*Up/6)*extScale U:ℝ):ℂ) • GA 4:=by
 unfold warpCorrection
 rw [breathing_connection_shift,dirac_warp_exact]
 unfold extScale
 norm_num
 push_cast
 module

def rescaledJet(U Up:ℝ)(v:V4)(A:Fin 5→V4)(i:Fin 5):V4:=
 (spinScale U:ℂ) • A i+
 if i=4 then ((5*Up/6*spinScale U:ℝ):ℂ) • v else 0

lemma right_tens_scale(c:ℂ)(u v:V4):right (tens u (c • v))=c • right (tens u v):=by
 ext p;cases p<;>simp [right,tens];ring

lemma right_tens_add(u v w:V4):right (tens u (v+w))=right (tens u v)+right (tens u w):=by
 ext p;cases p<;>simp [right,tens];ring

lemma right_tens_zero(u:V4):right (tens u 0)=0:=by
 ext p;cases p<;>simp [right,tens]

theorem actual_rescaled_external(U Up:ℝ)(u v:V4)(A:Fin 5→V4):
 (∑i,GA i *ᵥ right (tens u (rescaledJet U Up v A i)))=
 (spinScale U:ℂ) • (∑i,GA i *ᵥ right (tens u (A i)))+
 ((5*Up/6*spinScale U:ℝ):ℂ) • (GA 4 *ᵥ right (tens u v)):=by
 have E(i:Fin 5):GA i *ᵥ right (tens u (rescaledJet U Up v A i))=
   (spinScale U:ℂ) • (GA i *ᵥ right (tens u (A i)))+
   (if i=4 then ((5*Up/6*spinScale U:ℝ):ℂ) • (GA i *ᵥ right (tens u v)) else 0):=by
   unfold rescaledJet
   rw [right_tens_add,Matrix.mulVec_add,right_tens_scale,Matrix.mulVec_smul]
   by_cases H:i=4 <;>simp [H,right_tens_zero,right_tens_scale,Matrix.mulVec_smul]
 simp_rw [E,Finset.sum_add_distrib,←Finset.smul_sum]
 rw [Finset.sum_ite_eq']
 simp

/-- Original operator after inserting physical spinor ψ=e^(5U/6)χ,
the true radial derivative, and the actual warp connection shift.
The base Einstein spinor jets A already contain its intrinsic
unwarped external coframe connection. -/
def canonicalRaw(L U Up Ap:ℝ)(u v:V4)(A S:Fin 5→V4):V32:=
 warpedDilatino L U u ((spinScale U:ℂ) • v) (rescaledJet U Up v A) S+
 warpCorrection Ap Up U *ᵥ right (tens u ((spinScale U:ℂ) • v))

theorem canonical_raw_exact(L U Up Ap:ℝ)(u v:V4)(A S:Fin 5→V4):
 canonicalRaw L U Up Ap u v A S=(spinScale U:ℂ) • warpedDilatino L U u v A S:=by
 unfold canonicalRaw warpedDilatino
 rw [actual_rescaled_external,actual_warp_correction]
 simp_rw [right_tens_scale,Matrix.mulVec_smul,←Finset.smul_sum,Matrix.smul_mulVec]
 push_cast
 module

theorem canonical_light_eom{L:ℝ}(hL:0<L)(U Up Ap:ℝ)(k:ℕ)(v:V4)(A:Fin 5→V4):
 canonicalRaw L U Up Ap (lightU k) v A (lightS k)=0 ↔ dA A-(lightMassAt k L U:ℂ) • v=0:=by
 rw [canonical_raw_exact,smul_eq_zero,actual_light_mass hL]
 have E:(spinScale U:ℂ)≠0:=by exact_mod_cast (Real.exp_pos _).ne'
 simp [E]

theorem canonical_heavy_eom{L:ℝ}(hL:0<L)(U Up Ap:ℝ)(k:ℕ)(v:V4)(A:Fin 5→V4):
 canonicalRaw L U Up Ap (heavyU k) v A (heavyS k)=0 ↔ dA A-(heavyMassAt k L U:ℂ) • v=0:=by
 rw [canonical_raw_exact,smul_eq_zero,actual_heavy_mass hL]
 have E:(spinScale U:ℂ)≠0:=by exact_mod_cast (Real.exp_pos _).ne'
 simp [E]

#print axioms actual_warp_correction
#print axioms canonical_raw_exact
#print axioms canonical_light_eom
#print axioms canonical_heavy_eom
end AdS5CFT4.Protected.Dilatino.Breathing
