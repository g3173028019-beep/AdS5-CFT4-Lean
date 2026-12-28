import AdS5CFT4.Gauge.ThermalBallTrialCutoff
/-! The center t=1 is only a coordinate degeneracy. The same trial
is a smooth Cartesian embedding near the center: write t=√(1−‖y‖²),
so the selected w polynomial is smooth in ‖y‖². At y=0 its physical
spatial tangent map is positive scalar times identity and its depth
gradient vanishes. Thus no conical/cusp contribution is hidden in
the polar endpoint integral. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalBall
open Real AdS5CFT4.Moduli
def shapeSq (u:ℝ):ℝ:= -((1-u)^2+(1-u)^3)/10
def centerScaleRaw (R m ε u:ℝ):ℝ:=R*exp (m*(shapeSq u-shape ε))
def centerScale (R m ε:ℝ) (y:BallSpace):ℝ:=centerScaleRaw R m ε (‖y‖^2)
def centerX (R m ε:ℝ) (y:BallSpace):BallSpace:=centerScale R m ε y • y
def centerZ (R m ε:ℝ) (y:BallSpace):ℝ:=centerScale R m ε y*sqrt (1-‖y‖^2)
theorem shape_sq_identity {u:ℝ} (h:0≤1-u):shape (sqrt (1-u))=shapeSq u:=by
  unfold shape shapeSq
  rw [show (sqrt (1-u))^4=((sqrt (1-u))^2)^2 by ring,
    show (sqrt (1-u))^6=((sqrt (1-u))^2)^3 by ring,sq_sqrt h]
theorem actual_center_chart {R m ε:ℝ} (y:BallSpace) (h:0≤1-‖y‖^2):
    centerScale R m ε y=radius R (cutTrial m ε) (sqrt (1-‖y‖^2)) ∧
    centerZ R m ε y=depthCoord R (cutTrial m ε) (sqrt (1-‖y‖^2)):=by
  have E:=shape_sq_identity h
  unfold centerScale centerScaleRaw radius cutTrial
  have H:R*exp (m*(shapeSq (‖y‖^2)-shape ε))=
    R*exp (m*(shape (sqrt (1-‖y‖^2))-shape ε)):=by rw [E]
  refine ⟨H,?_⟩
  unfold centerZ depthCoord centerScale centerScaleRaw radius
  dsimp only
  rw [E]
theorem normSq_jet_zero:HasFDerivAt (fun y:BallSpace=>‖y‖^2) (0:BallSpace →L[ℝ] ℝ) (0:BallSpace):=by
  simpa using (hasStrictFDerivAt_norm_sq (0:BallSpace)).hasFDerivAt
theorem centerScale_jet_zero (R m ε:ℝ):HasFDerivAt (centerScale R m ε) (0:BallSpace →L[ℝ] ℝ) (0:BallSpace):=by
  have C:DifferentiableAt ℝ (centerScaleRaw R m ε) 0:=by unfold centerScaleRaw shapeSq;fun_prop
  have A:HasFDerivAt (centerScaleRaw R m ε) (ContinuousLinearMap.toSpanSingleton ℝ (deriv (centerScaleRaw R m ε) 0)) 0:=
    C.hasDerivAt.hasFDerivAt
  have B:= (show HasFDerivAt (centerScaleRaw R m ε) (ContinuousLinearMap.toSpanSingleton ℝ (deriv (centerScaleRaw R m ε) 0)) (‖(0:BallSpace)‖^2) by simpa using A).comp (0:BallSpace) normSq_jet_zero
  unfold centerScale
  simpa only [Function.comp_def,ContinuousLinearMap.comp_zero] using B
theorem center_tangents (R m ε:ℝ):
    HasFDerivAt (centerX R m ε) (centerScale R m ε 0 • ContinuousLinearMap.id ℝ BallSpace) (0:BallSpace) ∧
      HasFDerivAt (centerZ R m ε) (0:BallSpace →L[ℝ] ℝ) (0:BallSpace):=by
  have S:=centerScale_jet_zero R m ε
  constructor
  · unfold centerX
    change HasFDerivAt (centerScale R m ε • (id : BallSpace → BallSpace)) _ _
    simpa using S.smul (hasFDerivAt_id (0:BallSpace))
  · have D:HasFDerivAt (fun y:BallSpace=>1-‖y‖^2) (0:BallSpace →L[ℝ] ℝ) (0:BallSpace):=by
      change HasFDerivAt ((fun _:BallSpace=>1) - fun y:BallSpace=>‖y‖^2) _ _
      simpa using (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) (0:BallSpace)).sub normSq_jet_zero
    have C:=D.sqrt (by norm_num :1-‖(0:BallSpace)‖^2≠0)
    unfold centerZ
    change HasFDerivAt (centerScale R m ε * fun y:BallSpace=>sqrt (1-‖y‖^2)) _ _
    simpa using S.mul C
theorem center_non_degenerate {R:ℝ} (hp:0<R) (m ε:ℝ):
    0<centerScale R m ε 0 ∧ Function.Injective (fun y:BallSpace=>centerScale R m ε 0 • y):=by
  have P:0<centerScale R m ε 0:=by unfold centerScale centerScaleRaw;positivity
  refine ⟨P,?_⟩
  intro x y h
  have H:=congrArg (fun z:BallSpace=>(centerScale R m ε 0)⁻¹ • z) h
  simpa [smul_smul,P.ne'] using H
#print axioms actual_center_chart
#print axioms center_tangents
#print axioms center_non_degenerate
end AdS5CFT4.Gauge.ThermalBall
