import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Connected Lorentzian F1 joining two uniformly accelerated boundary
lines in a Poincare AdS5 patch. The other two spatial coordinates and
all S5 coordinates are fixed. The two independent worldsheet tangent
rows are actual derivatives of the same smooth embedding, including
the turning region x=0 where a static-gauge graph may fail. -/
noncomputable section
namespace AdS5CFT4.Moduli.AcceleratedPair
open Real Set Matrix
def patch: Set ℝ:=Ioo (-(π/2)) (π/2)
abbrev V:=Fin 3→ℝ
def embed(b τ σ:ℝ):V:=![b*sin τ/cos τ,b*sin σ/cos τ,b*cos σ/cos τ]
def tauTangent(b τ σ:ℝ):V:=
 ![b/(cos τ)^2,b*sin σ*sin τ/(cos τ)^2,b*cos σ*sin τ/(cos τ)^2]
def sigmaTangent(b τ σ:ℝ):V:=
 ![0,b*cos σ/cos τ,-b*sin σ/cos τ]
def mDot(u v:V):ℝ:= -(u 0*v 0)+u 1*v 1+u 2*v 2
def gram(L b τ σ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
 let z:=embed b τ σ 2
 (L^2/z^2) • !![mDot (tauTangent b τ σ) (tauTangent b τ σ),mDot (tauTangent b τ σ) (sigmaTangent b τ σ);
  mDot (sigmaTangent b τ σ) (tauTangent b τ σ),mDot (sigmaTangent b τ σ) (sigmaTangent b τ σ)]
lemma cos_patch{t:ℝ}(h:t∈patch):0<cos t:=cos_pos_of_mem_Ioo h
lemma height_positive{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch):
 0<embed b τ σ 2:=div_pos (mul_pos hb (cos_patch hσ)) (cos_patch hτ)
theorem tau_jet(b τ σ:ℝ)(hτ:τ∈patch)(i:Fin 3):
 HasDerivAt (fun t=>embed b t σ i) (tauTangent b τ σ i) τ:=by
 have C:=Real.hasDerivAt_cos τ
 have N:cos τ≠0:=(cos_patch hτ).ne'
 fin_cases i
 · apply (((Real.hasDerivAt_sin τ).const_mul b).div C N).congr_deriv
   change _=b/(cos τ)^2
   field_simp [N]
   linear_combination b*Real.sin_sq_add_cos_sq τ
 · apply ((hasDerivAt_const τ (b*sin σ)).div C N).congr_deriv
   simp [tauTangent]
 · apply ((hasDerivAt_const τ (b*cos σ)).div C N).congr_deriv
   simp [tauTangent]
theorem sigma_jet(b τ σ:ℝ)(i:Fin 3):
 HasDerivAt (fun s=>embed b τ s i) (sigmaTangent b τ σ i) σ:=by
 fin_cases i
 · exact hasDerivAt_const σ _
 · exact ((Real.hasDerivAt_sin σ).const_mul b).div_const (cos τ)
 · apply (((Real.hasDerivAt_cos σ).const_mul b).div_const (cos τ)).congr_deriv
   simp [mul_neg,sigmaTangent]
theorem actual_surface(b τ σ:ℝ)(hτ:τ∈patch):
 (embed b τ σ 1)^2+(embed b τ σ 2)^2-(embed b τ σ 0)^2=b^2:=by
 have N:cos τ≠0:=(cos_patch hτ).ne'
 unfold embed
 simp
 field_simp [N]
 linear_combination b^2*(Real.sin_sq_add_cos_sq σ-Real.sin_sq_add_cos_sq τ)
lemma tangent_tt(b τ σ:ℝ)(hτ:τ∈patch):
 mDot (tauTangent b τ σ) (tauTangent b τ σ)= -b^2/(cos τ)^2:=by
 have N:cos τ≠0:=(cos_patch hτ).ne'
 unfold mDot tauTangent
 simp
 field_simp [N]
 linear_combination b^2*(sin τ)^2*Real.sin_sq_add_cos_sq σ+b^2*Real.sin_sq_add_cos_sq τ
lemma tangent_ss(b τ σ:ℝ)(hτ:τ∈patch):
 mDot (sigmaTangent b τ σ) (sigmaTangent b τ σ)=b^2/(cos τ)^2:=by
 have N:cos τ≠0:=(cos_patch hτ).ne'
 unfold mDot sigmaTangent
 simp
 field_simp [N]
 linear_combination b^2*Real.sin_sq_add_cos_sq σ
lemma tangent_ts(b τ σ:ℝ)(hτ:τ∈patch):
 mDot (tauTangent b τ σ) (sigmaTangent b τ σ)=0:=by
 have N:cos τ≠0:=(cos_patch hτ).ne'
 unfold mDot tauTangent sigmaTangent
 simp
 field_simp [N]
 <;>ring
lemma mDot_symm(u v:V):mDot u v=mDot v u:=by unfold mDot;ring
theorem actual_induced(L b τ σ:ℝ)(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch):
 gram L b τ σ=!![-L^2/(cos σ)^2,0;0,L^2/(cos σ)^2]:=by
 have T:cos τ≠0:=(cos_patch hτ).ne'
 have S:cos σ≠0:=(cos_patch hσ).ne'
 unfold gram
 dsimp only
 rw [tangent_tt _ _ _ hτ,tangent_ss _ _ _ hτ,tangent_ts _ _ _ hτ,mDot_symm (sigmaTangent b τ σ)]
 rw [tangent_ts _ _ _ hτ]
 apply Matrix.ext
 intro i j
 fin_cases i <;>fin_cases j <;>
   simp [embed,Matrix.smul_apply,smul_eq_mul] <;>field_simp [T,S,hb.ne'] <;>ring
theorem actual_area(L b τ σ:ℝ)(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch):
 sqrt (-(gram L b τ σ).det)=L^2/(cos σ)^2:=by
 rw [actual_induced L b τ σ hb hτ hσ,Matrix.det_fin_two_of]
 simp only [zero_mul,sub_zero]
 have E: -((-L^2/(cos σ)^2)*(L^2/(cos σ)^2))=(L^2/(cos σ)^2)^2:=by ring
 rw [E,Real.sqrt_sq (by positivity)]
#print axioms tau_jet
#print axioms sigma_jet
#print axioms actual_induced
#print axioms actual_area
end AdS5CFT4.Moduli.AcceleratedPair
