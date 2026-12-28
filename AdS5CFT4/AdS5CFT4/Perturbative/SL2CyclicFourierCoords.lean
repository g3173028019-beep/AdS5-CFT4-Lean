import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! Actual cyclic one-loop SL(2) coordinate polynomials for L physical
spin-j=1/2 divided jets. Use the genuine invertible discrete Fourier
change of the actual commuting site variables, not a count guessed
from Bethe roots. The total lowering operator is treated independently. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Cyclic
open Complex Finset MvPolynomial AddChar
open scoped ZMod
set_option backward.isDefEq.respectTransparency false
abbrev SitePoly(L:ℕ):Type:=MvPolynomial (ZMod L) ℂ
variable (L:ℕ) [NeZero L]

def modeVar(k:ZMod L):SitePoly L:=ZMod.dft (X:ZMod L→SitePoly L) k
def inverseVar(k:ZMod L):SitePoly L:=ZMod.dft.symm (X:ZMod L→SitePoly L) k
def toModes:SitePoly L→ₐ[ℂ]SitePoly L:=MvPolynomial.aeval (modeVar L)
def fromModes:SitePoly L→ₐ[ℂ]SitePoly L:=MvPolynomial.aeval (inverseVar L)

theorem mapped_inverse(k:ZMod L):toModes L (inverseVar L k)=X k:=by
  unfold toModes inverseVar
  rw [ZMod.invDFT_apply,map_smul,map_sum]
  simp only [map_smul,MvPolynomial.aeval_X]
  have H:=congrFun (ZMod.dft.symm_apply_apply (X:ZMod L→SitePoly L)) k
  rw [ZMod.invDFT_apply] at H
  exact H
theorem mapped_forward(k:ZMod L):fromModes L (modeVar L k)=X k:=by
  unfold fromModes modeVar
  rw [ZMod.dft_apply,map_sum]
  simp only [map_smul,MvPolynomial.aeval_X]
  exact congrFun (ZMod.dft.apply_symm_apply (X:ZMod L→SitePoly L)) k
theorem mode_inverse_hom:(toModes L).comp (fromModes L)=AlgHom.id ℂ (SitePoly L):=by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply,fromModes,MvPolynomial.aeval_X,AlgHom.id_apply]
  exact mapped_inverse L k
theorem inverse_mode_hom:(fromModes L).comp (toModes L)=AlgHom.id ℂ (SitePoly L):=by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply,toModes,MvPolynomial.aeval_X,AlgHom.id_apply]
  exact mapped_forward L k
def fourierPolyEquiv:SitePoly L≃ₐ[ℂ]SitePoly L:=
  AlgEquiv.ofAlgHom (toModes L) (fromModes L) (mode_inverse_hom L) (inverse_mode_hom L)

def rotate:SitePoly L→ₐ[ℂ]SitePoly L:=MvPolynomial.rename (fun j:ZMod L=>j+1)
def phaseScale:SitePoly L→ₐ[ℂ]SitePoly L:=
  MvPolynomial.aeval (fun k:ZMod L=>ZMod.stdAddChar k • X k)

theorem phase_shift_identity (k j:ZMod L):
    ZMod.stdAddChar (-(j*k))=ZMod.stdAddChar k*ZMod.stdAddChar (-((j+1)*k)):=by
  rw [←AddChar.map_add_eq_mul]
  have E:-(j*k)=k+ -((j+1)*k):=by ring
  rw [E]

theorem cyclic_character_sum {M:Type}[AddCommGroup M][Module ℂ M] (f:ZMod L→M)(k:ZMod L):
    (∑j:ZMod L,ZMod.stdAddChar (-(j*k)) • f (j+1))=
       ∑j:ZMod L,ZMod.stdAddChar k • (ZMod.stdAddChar (-(j*k)) • f j):=by
  refine Fintype.sum_equiv (Equiv.addRight (1:ZMod L)) _ _ ?_
  intro j
  have E:(Equiv.addRight (1:ZMod L)) j=j+1:=rfl
  simp only [E]
  rw [phase_shift_identity L k j,mul_smul]

theorem rotate_mode(k:ZMod L):rotate L (modeVar L k)=ZMod.stdAddChar k • modeVar L k:=by
  unfold rotate modeVar
  rw [ZMod.dft_apply,map_sum]
  simp only [map_smul,MvPolynomial.rename_X]
  rw [smul_sum]
  exact cyclic_character_sum L (X:ZMod L→SitePoly L) k

theorem rotate_mode_hom:(rotate L).comp (toModes L)=(toModes L).comp (phaseScale L):=by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply,toModes,phaseScale,MvPolynomial.aeval_X,map_smul]
  exact rotate_mode L k
theorem actual_rotate_transform(f:SitePoly L):
    rotate L (toModes L f)=toModes L (phaseScale L f):=by
  exact DFunLike.congr_fun (rotate_mode_hom L) f
theorem mode_cyclicity_iff(f:SitePoly L):
    rotate L (toModes L f)=toModes L f↔phaseScale L f=f:=by
  rw [actual_rotate_transform]
  exact (fourierPolyEquiv L).injective.eq_iff
end AdS5CFT4.Perturbative.SL2.Cyclic
#print axioms AdS5CFT4.Perturbative.SL2.Cyclic.fourierPolyEquiv
#print axioms AdS5CFT4.Perturbative.SL2.Cyclic.mode_cyclicity_iff
