import AdS5CFT4.Moduli.AcceleratedPairGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Actual exterior AdS2 Rindler chart for either accelerated branch.
The common boost is an ambient isometry preserving the connected
surface; its norm reads a horizon in the original smooth patch. -/
noncomputable section
namespace AdS5CFT4.Moduli.AcceleratedPair
open Real Matrix
def rindler(b ε η u:ℝ):V:=
 ![b*(sinh η/cosh η)*sinh u,ε*b*(sinh η/cosh η)*cosh u,b/cosh η]
def boostTangent(b ε η u:ℝ):V:=
 ![b*(sinh η/cosh η)*cosh u,ε*b*(sinh η/cosh η)*sinh u,0]
def etaTangent(b ε η u:ℝ):V:=
 ![b*sinh u/(cosh η)^2,ε*b*cosh u/(cosh η)^2,-b*sinh η/(cosh η)^2]
lemma tanh_ratio_jet(η:ℝ):HasDerivAt (fun s=>sinh s/cosh s) (1/(cosh η)^2) η:=by
 have Z:cosh η≠0:=(Real.cosh_pos η).ne'
 apply ((Real.hasDerivAt_sinh η).div (Real.hasDerivAt_cosh η) Z).congr_deriv
 field_simp [Z]
 exact Real.cosh_sq_sub_sinh_sq η
theorem actual_boost_jet(b ε η u:ℝ)(i:Fin 3):
 HasDerivAt (fun s=>rindler b ε η s i) (boostTangent b ε η u i) u:=by
 fin_cases i
 · exact (Real.hasDerivAt_sinh u).const_mul _
 · exact (Real.hasDerivAt_cosh u).const_mul _
 · exact hasDerivAt_const u _
theorem actual_eta_jet(b ε η u:ℝ)(i:Fin 3):
 HasDerivAt (fun s=>rindler b ε s u i) (etaTangent b ε η u i) η:=by
 fin_cases i
 · apply (((tanh_ratio_jet η).const_mul b).mul_const (sinh u)).congr_deriv
   simp [etaTangent]
   ring
 · apply (((tanh_ratio_jet η).const_mul (ε*b)).mul_const (cosh u)).congr_deriv
   simp [etaTangent]
   ring
 · apply ((hasDerivAt_const η b).div (Real.hasDerivAt_cosh η) (Real.cosh_pos η).ne').congr_deriv
   simp [etaTangent]
theorem rindler_surface(b ε η u:ℝ)(e:ε^2=1):
 (rindler b ε η u 1)^2+(rindler b ε η u 2)^2-(rindler b ε η u 0)^2=b^2:=by
 have Z:cosh η≠0:=(Real.cosh_pos η).ne'
 simp [rindler]
 field_simp [Z]
 linear_combination b^2*(sinh η)^2*Real.cosh_sq_sub_sinh_sq u+b^2*(sinh η)^2*(cosh u)^2*e-
   b^2*Real.cosh_sq_sub_sinh_sq η
def exteriorMetric(L b ε η u:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
 (L^2/(rindler b ε η u 2)^2) •
 !![mDot (boostTangent b ε η u) (boostTangent b ε η u),mDot (boostTangent b ε η u) (etaTangent b ε η u);
    mDot (etaTangent b ε η u) (boostTangent b ε η u),mDot (etaTangent b ε η u) (etaTangent b ε η u)]
lemma boost_tt(b ε η u:ℝ)(e:ε^2=1):
 mDot (boostTangent b ε η u) (boostTangent b ε η u)=-(b*sinh η/cosh η)^2:=by
 unfold mDot boostTangent
 simp
 field_simp [(Real.cosh_pos η).ne']
 linear_combination -(b^2*(sinh η)^2)*Real.cosh_sq_sub_sinh_sq u+
   b^2*(sinh η)^2*(sinh u)^2*e
lemma eta_ss(b ε η u:ℝ)(e:ε^2=1):
 mDot (etaTangent b ε η u) (etaTangent b ε η u)=(b/cosh η)^2:=by
 unfold mDot etaTangent
 simp
 field_simp [(Real.cosh_pos η).ne']
 linear_combination b^2*Real.cosh_sq_sub_sinh_sq u-b^2*Real.cosh_sq_sub_sinh_sq η+b^2*(cosh u)^2*e
lemma boost_cross(b ε η u:ℝ)(e:ε^2=1):
 mDot (boostTangent b ε η u) (etaTangent b ε η u)=0:=by
 unfold mDot boostTangent etaTangent
 simp
 field_simp [(Real.cosh_pos η).ne']
 linear_combination b^2*sinh η*sinh u*cosh u*e
theorem actual_exterior_metric(L b ε η u:ℝ)(hb:0<b)(e:ε^2=1):
 exteriorMetric L b ε η u=!![-L^2*(sinh η)^2,0;0,L^2]:=by
 unfold exteriorMetric
 rw [boost_tt _ _ _ _ e,eta_ss _ _ _ _ e,boost_cross _ _ _ _ e,mDot_symm (etaTangent b ε η u),
     boost_cross _ _ _ _ e]
 apply Matrix.ext
 intro i j
 fin_cases i <;>fin_cases j <;>simp [rindler,Matrix.smul_apply,smul_eq_mul] <;>
 field_simp [hb.ne',(Real.cosh_pos η).ne'] <;>ring
def boost(v:V):V:=![v 1,v 0,0]
def boostNorm(L:ℝ)(v:V):ℝ:=L^2/(v 2)^2*mDot (boost v) (boost v)
theorem actual_boost_norm{b τ σ L:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch):
 boostNorm L (embed b τ σ)= -L^2*(b^2-(embed b τ σ 2)^2)/(embed b τ σ 2)^2:=by
 have H:=actual_surface b τ σ hτ
 have Z:embed b τ σ 2≠0:=(height_positive hb hτ hσ).ne'
 unfold boostNorm mDot boost
 simp
 field_simp [Z]
 linear_combination -L^2*H
theorem actual_null_horizon{b τ L:ℝ}(hb:0<b)(hτ:τ∈patch):
 embed b τ τ 2=b ∧ embed b τ (-τ) 2=b ∧
 boostNorm L (embed b τ τ)=0 ∧ boostNorm L (embed b τ (-τ))=0:=by
 have N:cos τ≠0:=(cos_patch hτ).ne'
 have ht: -τ∈patch:=⟨by linarith [hτ.2],by linarith [hτ.1]⟩
 have A:embed b τ τ 2=b:=by simp [embed];field_simp [N]
 have B:embed b τ (-τ) 2=b:=by simp [embed];field_simp [N]
 refine ⟨A,B,?_,?_⟩
 · rw [actual_boost_norm hb hτ hτ,A]
   ring
 · rw [actual_boost_norm hb hτ ht,B]
   ring
#print axioms actual_eta_jet
#print axioms actual_exterior_metric
#print axioms actual_null_horizon
end AdS5CFT4.Moduli.AcceleratedPair
