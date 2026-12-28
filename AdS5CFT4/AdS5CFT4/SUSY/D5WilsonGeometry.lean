import AdS5CFT4.SUSY.D5WilsonKappa
import AdS5CFT4.Localization.D5Wrapped
/-! Actual normalized geometric electric D5 κ on a nondegenerate
polar and AdS2 chart. Reuses Localization's true wrapped electric
determinant, not another variational/DBI/flux computation.
The angular KSE rotor is verified by genuine real derivative
against source Eq.2.9 (at u=0). Source harmonic-mode reduction
and physical IIB κ law remain the stated inputs.
-/
noncomputable section
open Matrix BigOperators Real Set
namespace AdS5CFT4.SUSY.D5Wilson
open AdS5CFT4.Localization.D5Flux

theorem polar_jet(θ:ℝ)(v:V):
 HasDerivAt (fun α:ℝ=>rot α v) ((-1/2:ℂ) • B (rot θ v)) θ:=by
 have H:HasDerivAt (fun α:ℝ=>α/2) (1/2:ℝ) θ:=by simpa using (hasDerivAt_id θ).div_const 2
 have C:=H.cos.ofReal_comp
 have S:=H.sin.ofReal_comp
 convert (C.smul_const v).sub (S.smul_const (B v)) using 1
 · rfl
 · unfold rot cHalf sHalf
   rw [map_sub,map_smul,map_smul,B2]
   push_cast
   module

def geomScale(a b θ α γ δ:ℝ):ℝ:=sqrt (a*b)*(sin θ)^4*jac α γ δ
/-- The source Lorentzian normalized volume form multiplies
both Clifford terms by this actual coordinate measure. -/
def physicalKappa(a b θ α γ δ β:ℝ)(v:V):V:=
 (((√(-(wrapped a b (β*sqrt (a*b)) θ α γ δ).det))⁻¹:ℝ):ℂ) •
  ((geomScale a b θ α γ δ:ℂ) • sourceRaw β v)
theorem true_normalization{a b θ α γ δ β:ℝ}(ha:0<a)(hb:0<b)
 (hθ:0<θ)(hθπ:θ<π)(hj:0<jac α γ δ)(hβ:|β|<1)(v:V):
 physicalKappa a b θ α γ δ β v=kappa β v:=by
 have E:β∈Icc (-1:ℝ) 1:=by
  rcases abs_lt.mp hβ with ⟨h1,h2⟩
  exact ⟨h1.le,h2.le⟩
 have G:0<geomScale a b θ α γ δ:=by
  unfold geomScale
  exact mul_pos (mul_pos (sqrt_pos.mpr (mul_pos ha hb)) (pow_pos (sin_pos_of_pos_of_lt_pi hθ hθπ) _)) hj
 have GN:(geomScale a b θ α γ δ:ℂ)≠0:=by exact_mod_cast G.ne'
 have DN:(electricNorm β:ℂ)≠0:=by exact_mod_cast (norm_pos hβ).ne'
 rw [physicalKappa,wrapped_density ha hb E θ α γ δ hj.le]
 change (((geomScale a b θ α γ δ*electricNorm β)⁻¹:ℝ):ℂ) •
  ((geomScale a b θ α γ δ:ℂ) • sourceRaw β v)=_
 rw [kappa,smul_smul]
 congr 1
 push_cast
 field_simp [GN,DN]

theorem calibrated_physical_D5{a b θ α γ δ β:ℝ}(ha:0<a)(hb:0<b)(hθ:0<θ)(hθπ:θ<π)
 (hj:0<jac α γ δ)(hβ:|β|<1)(v:V)(hv:v≠0)(H:admissible v):
 physicalKappa a b θ α γ δ β (rot θ v)= -(rot θ v)↔
 β=cos θ ∧ gamma01 (tau3 v)= -v:=by
 rw [true_normalization ha hb hθ hθπ hj hβ,actual_D5_projection θ β hθ hθπ hβ v hv H,F1_seed]

#print axioms polar_jet
#print axioms true_normalization
#print axioms calibrated_physical_D5
end AdS5CFT4.SUSY.D5Wilson
