import AdS5CFT4.Localization.SurfaceBendingHessian
import AdS5CFT4.Localization.SurfaceBendingCoordinate
/-! Original Cartesian translation-source Hessian with the coordinate
measure. The apparently rotating coefficients cancel between DBI and
WZ even at nonzero residue. This isolates the true φ-zero translation
mode in this sector. -/
noncomputable section
open Real Matrix
namespace AdS5CFT4.Localization.SurfaceBending
def coordinateAction(κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=
  sqrt ((coordinateGram κ ε v P).det)-Ccoordinate κ ε v P
theorem coordinate_action_exact(κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(Z:0<v 2):
    coordinateAction κ ε v P=action κ ε (fluct (v 2) (v 3) P)/(v 2)^3:=by
  unfold coordinateAction action area
  rw [coordinate_det κ ε v P Z.ne',C_rescaling κ ε v P Z.ne',actual_C κ ε v P Z.ne']
  rw [show (v 2)^6=((v 2)^3)^2 by ring,Real.sqrt_div' _ (sq_nonneg _),sqrt_sq (by positivity)]
  ring
theorem fluct_norm(z φ:ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(i:Fin 4):
    dotcol (fluct z φ P) i=(scale z i/z)^2*dotcol P i:=by
  have H:=rotate_dot φ (fun b↦P b i) (fun b↦P b i)
  unfold dotcol fluct
  linear_combination (scale z i/z)^2*H
theorem fluct_wedge(z φ:ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(Z:z≠0):
    wedge (fluct z φ P)=wedge P/z:=by
  have H:=rotate_det φ (fun b↦P b 2) (fun b↦P b 3)
  unfold wedge fluct
  simp [scale,Z]
  field_simp [Z]
  linear_combination H
def normalizedHess(κ z:ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=
  (dotcol P 0+dotcol P 1+(dotcol P 2+dotcol P 3/z^2-2*wedge P/z)/c κ)/z^3
theorem physical_first(κ:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(Z:0<v 2):
    HasDerivAt (fun e↦coordinateAction κ e v P) 0 0:=by
  simp_rw [coordinate_action_exact κ _ v P Z]
  simpa using (stationarity κ (fluct (v 2) (v 3) P)).div_const ((v 2)^3)
theorem physical_second(κ:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(Z:0<v 2):
    HasDerivAt (deriv (fun e↦coordinateAction κ e v P)) (normalizedHess κ (v 2) P) 0:=by
  have E:(fun e↦coordinateAction κ e v P)=fun e↦action κ e (fluct (v 2) (v 3) P)/(v 2)^3:=by
    funext e;exact coordinate_action_exact κ e v P Z
  rw [E]
  have J:deriv (fun e↦action κ e (fluct (v 2) (v 3) P)/(v 2)^3)=
      fun e↦deriv (fun t↦action κ t (fluct (v 2) (v 3) P)) e/(v 2)^3:=by
    funext e
    rw [deriv_div_const]
  rw [J]
  convert (actual_action_hessian κ (fluct (v 2) (v 3) P)).div_const ((v 2)^3) using 1
  simp only [fluct_norm,fluct_wedge _ _ _ Z.ne',scale,show (0:Fin 4)≠3 by decide,
    show (1:Fin 4)≠3 by decide,show (2:Fin 4)≠3 by decide,if_false,if_true,div_self Z.ne',one_pow,one_mul]
  unfold normalizedHess
  ring
theorem zero_mode(κ z:ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(Z:z≠0)
    (H:∀a,P a 3=0):
    normalizedHess κ z P=(dotcol P 0+dotcol P 1+dotcol P 2/c κ)/z^3:=by
  have Q:dotcol P 3=0:=by simp [dotcol,H]
  have W:wedge P=0:=by simp [wedge,H]
  simp [normalizedHess,Q,W]
#print axioms coordinate_action_exact
#print axioms physical_second
#print axioms zero_mode
end AdS5CFT4.Localization.SurfaceBending
