import AdS5CFT4.Perturbative.SL2CyclicModeSupport
import Mathlib.RingTheory.MvPolynomial.Basic
/-! Actual complete vector-space basis of the cyclic primary
coordinate space in fixed degree. This is a kinematic basis statement,
not completeness/orthogonality of the interacting Bethe eigenvectors. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Cyclic
open Finset MvPolynomial Finsupp
set_option backward.isDefEq.respectTransparency false
variable (L:ℕ)[NeZero L]
abbrev GoodMode(n:ℕ):Type:={e:ZMod L→₀ℕ//e.degree=n ∧ e 0=0 ∧ weight L e=0}

theorem hom_support_iff(f:SitePoly L)(n:ℕ):f.IsHomogeneous n↔
    ∀e:ZMod L→₀ℕ,f.coeff e≠0→e.degree=n:=by
  unfold MvPolynomial.IsHomogeneous MvPolynomial.IsWeightedHomogeneous
  simp only [Finsupp.degree_eq_weight_one,Pi.one_def]
theorem physical_support(f:SitePoly L)(n:ℕ):
    ((toModes L f).IsHomogeneous n ∧ lowering L (toModes L f)=0 ∧
      rotate L (toModes L f)=toModes L f) ↔
    ∀e:ZMod L→₀ℕ,f.coeff e≠0→(e.degree=n∧e 0=0∧weight L e=0):=by
  rw [mode_homogeneity_iff,hom_support_iff,physical_primary_iff,primary_support_iff,
    mode_cyclicity_iff,phase_support_iff]
  aesop

def PhysicalPrimary(n:ℕ):Submodule ℂ (SitePoly L) where
  carrier:={f|f.IsHomogeneous n∧lowering L f=0∧rotate L f=f}
  zero_mem':=by simp [lowering,isHomogeneous_zero]
  add_mem':=by
    intro f g F G
    exact ⟨F.1.add G.1,by rw [lower_add,F.2.1,G.2.1,add_zero],
      by rw [map_add,F.2.2,G.2.2]⟩
  smul_mem':=by
    intro c f F
    exact ⟨(homogeneousSubmodule (ZMod L) ℂ n).smul_mem c F.1,
      by rw [lower_smul,F.2.1,smul_zero],by rw [map_smul,F.2.2]⟩

def modeVector(n:ℕ)(e:GoodMode L n):SitePoly L:=toModes L (monomial e.val 1)
theorem modeVector_mem(n:ℕ)(e:GoodMode L n):modeVector L n e∈PhysicalPrimary L n:=by
  apply (physical_support L (monomial e.val 1) n).mpr
  intro d D
  have E:d=e.val:=by
    by_contra H
    apply D
    simp [coeff_monomial,H,Ne.symm H]
  subst d
  exact e.property

theorem modeVector_independent(n:ℕ):LinearIndependent ℂ (modeVector L n):=by
  have H:LinearIndependent ℂ (fun e:GoodMode L n=>monomial e.val (1:ℂ)):=
    ((MvPolynomial.basisMonomials (ZMod L) ℂ).linearIndependent.comp
      (fun e:GoodMode L n=>e.val) Subtype.val_injective)
  exact H.map' (fourierPolyEquiv L).toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr (fourierPolyEquiv L).injective)

theorem physical_span(n:ℕ):Submodule.span ℂ (Set.range (modeVector L n))=PhysicalPrimary L n:=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨e,rfl⟩
    exact modeVector_mem L n e
  · intro f F
    let g:=fromModes L f
    have G:toModes L g=f:=DFunLike.congr_fun (mode_inverse_hom L) f
    have E:∀e:ZMod L→₀ℕ,g.coeff e≠0→e.degree=n∧e 0=0∧weight L e=0:=by
      apply (physical_support L g n).mp
      rw [G]
      exact F
    have B:f=∑e∈g.support,toModes L (monomial e (g.coeff e)):=by
      rw [←map_sum,←g.as_sum,G]
    rw [B]
    apply Submodule.sum_mem
    intro e P
    have M:monomial e (g.coeff e)=g.coeff e • monomial e 1:=by rw [smul_monomial,smul_eq_mul,mul_one]
    rw [M,map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨e,E e (MvPolynomial.mem_support_iff.mp P)⟩,rfl⟩
end AdS5CFT4.Perturbative.SL2.Cyclic
#print axioms AdS5CFT4.Perturbative.SL2.Cyclic.modeVector_independent
#print axioms AdS5CFT4.Perturbative.SL2.Cyclic.physical_span
