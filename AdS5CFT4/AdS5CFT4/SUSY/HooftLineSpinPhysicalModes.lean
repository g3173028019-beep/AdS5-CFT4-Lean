import AdS5CFT4.SUSY.HooftLineSpinPhysical
import AdS5CFT4.SUSY.HooftLineSpinSpectrum
/-! Actual original gaugino angular matrix acts on a spin-weight
seed f(u)v as the first-order operator already derived from the
curved Pauli frame. The opposite spin chirality is Yv, and has
the opposite first factor. This is a local complex root-mode
calculation; Majorana reality pairs opposite roots. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.HooftSpin
open Dyon AdS5CFT4.SUSY.HooftLine
lemma iZ_read:Complex.I • Z=Y*spinCh:=by
 rw [spinCh,mul_smul_comm,←mul_assoc,spaceSq 2 (by decide),one_mul]
lemma ch_flip(v:V32)(s:ℝ)(e:spinCh*ᵥv=(s:ℂ) • v):
 spinCh*ᵥ(Y*ᵥv)=((-s:ℝ):ℂ) • (Y*ᵥv):=by
 rw [Matrix.mulVec_mulVec,ch_Y_anti,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,e,Matrix.mulVec_smul]
 simp only [Complex.ofReal_neg,neg_smul]
theorem actual_weight_factor(p m u:ℝ)(s f d:ℝ)(v:V32)
 (e:spinCh*ᵥv=(s:ℂ) • v):
 ang p m u ((f:ℂ) • v) ((d:ℂ) • v)=
 ((spinA u*d+(spinB u+s*spinC p m u)*f:ℝ):ℂ) • (Y*ᵥv):=by
 have ZV:Complex.I • (Z*ᵥv)=(s:ℂ) • (Y*ᵥv):=by
  rw [←Matrix.smul_mulVec,iZ_read,←Matrix.mulVec_mulVec,e,Matrix.mulVec_smul]
 unfold ang
 simp only [Matrix.mulVec_smul,smul_smul,Complex.ofReal_add,Complex.ofReal_mul]
 rw [show Complex.I*(spinC p m u:ℂ)*(f:ℂ)=(spinC p m u:ℂ)*(f:ℂ)*Complex.I by ring,←smul_smul ((spinC p m u:ℂ)*(f:ℂ)) Complex.I,ZV]
 simp only [smul_smul]
 module
theorem actual_weight_square(p m s:ℝ){f:ℝ→ℝ}{u df ddf:ℝ}
 (h:0<u)(k:u<1)(D:HasDerivAt f df u)(DD:HasDerivAt (deriv f) ddf u)
 (v:V32)(e:spinCh*ᵥv=(s:ℂ) • v):
 ang p m u ((spinFirst s p m f u:ℂ) • (Y*ᵥv))
  (((deriv (spinFirst s p m f) u:ℝ):ℂ) • (Y*ᵥv))=
 ((spinFirst (-s) p m (spinFirst s p m f) u:ℝ):ℂ) • v:=by
 have F:=ch_flip v s e
 rw [actual_weight_factor p m u (-s) _ _ _ F,Matrix.mulVec_mulVec,spaceSq 2 (by decide),Matrix.one_mulVec]
 rfl
#print axioms ch_flip
#print axioms actual_weight_factor
#print axioms actual_weight_square
end AdS5CFT4.SUSY.IIBSpin.HooftSpin
