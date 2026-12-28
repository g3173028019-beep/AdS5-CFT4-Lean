import AdS5CFT4.Protected.TauG3IntegratedModes
import AdS5CFT4.Protected.TauG3ProductBilinear

/-! The physical D3 background normalization of the selected
τ × external-complex-two-form × external-complex-two-form
kinetic vertex. Retain the independent IIB G3 action coefficient,
actual L⁴ two-form scaling and measured L⁵ sphere volume from the
verified quadratic reduction; the signed first-order mode kinetic
coefficient is the independently derived mass gap times that
coefficient. These are local bulk kinetic/vertex normalizations,
not the normalization of a full three-point boundary correlator. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauCubic
open Real Complex
open Action

def massGap(k:ℕ)(L:ℝ):ℝ:=plusMass k L-minusMass k L
def kinetic(L G10:ℝ)(k:ℕ):ℝ:=externalKinetic L G10 k*massGap k L

/-- The linear disk cubic is twice the original |G|² coefficient
in this complex normalization. Both on-shell first-order fields
are normalized by sqrt of their common positive kinetic factor. -/
def diskCoupling(L G10:ℝ)(k:ℕ)(m:ℝ):ℝ:=
 2*externalKinetic L G10 k*(m*m+eigenvalue k L)/kinetic L G10 k

lemma kinetic_pos{L G10:ℝ}(hL:0<L)(h10:0<G10)(k:ℕ):0<kinetic L G10 k:=by
 exact signed_action_prefactor_positive hL h10 k

theorem disk_couplings{L G10:ℝ}(hL:0<L)(h10:0<G10)(k:ℕ):
 diskCoupling L G10 k (plusMass k L)=2*plusMass k L ∧
 diskCoupling L G10 k (minusMass k L)= -2*minusMass k L:=by
 have K:externalKinetic L G10 k≠0:=(external_kinetic_positive hL h10 k).ne'
 have D:massGap k L≠0:=by unfold massGap;rw [root_gap hL];positivity
 unfold diskCoupling kinetic
 rw [(same_branch_factor hL k).1,(same_branch_factor hL k).2]
 unfold massGap at D ⊢
 constructor <;>field_simp [K,D] <;>ring

/-- Absolute canonical real scalar normalization:
the Einstein action factor is 1/(16πG5) and its disk metric
at the origin is −2 |dw|². -/
def scalarScale(G5:ℝ):ℝ:=sqrt (4*Real.pi*G5)
theorem scalar_kinetic_absolute{G5:ℝ}(h5:0<G5)(a b:ℝ):
 -(2/(16*Real.pi*G5))*(scalarScale G5)^2*(a^2+b^2)= -(a^2+b^2)/2:=by
 unfold scalarScale
 rw [Real.sq_sqrt (by positivity)]
 field_simp [Real.pi_ne_zero,h5.ne']
 ring

def absVertex(L G10 G5:ℝ)(k:ℕ)(m:ℝ):ℝ:=diskCoupling L G10 k m*scalarScale G5

theorem absolute_read{L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)(k:ℕ):
 absVertex L G10 G5 k (plusMass k L)=2*plusMass k L*sqrt (4*Real.pi*G5) ∧
 absVertex L G10 G5 k (minusMass k L)= -2*minusMass k L*sqrt (4*Real.pi*G5):=by
 unfold absVertex scalarScale
 rw [(disk_couplings hL h10 k).1,(disk_couplings hL h10 k).2]
 exact ⟨rfl,rfl⟩

theorem unit_fields_kinetic{L G10:ℝ}(hL:0<L)(h10:0<G10)(k:ℕ):
 kinetic L G10 k*(sqrt (kinetic L G10 k))⁻¹^2=1:=by
 rw [inv_pow,Real.sq_sqrt (kinetic_pos hL h10 k).le,mul_inv_cancel₀ (kinetic_pos hL h10 k).ne']

#print axioms disk_couplings
#print axioms scalar_kinetic_absolute
#print axioms absolute_read
#print axioms unit_fields_kinetic
end AdS5CFT4.Protected.KK.ThreeForm.TauCubic
