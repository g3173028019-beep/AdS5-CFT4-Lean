import AdS5CFT4.Moduli.D3VolumeWarpPotential
/-! A genuine nonlinear first-order Hamilton-Jacobi flow for the
fixed-flux breathing potential. This is derived algebraically from
the same potential inferred from the complete metric equations; it
does not postulate supersymmetry of all radial solutions. The original
asymptotically flat D3 solution will provide an independent actual
trajectory of this vector field. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Real
def lowExp(U:ℝ):ℝ:=exp (-8*U/3)
def highExp(U:ℝ):ℝ:=exp (-20*U/3)
theorem lowExp_sq(U:ℝ):lowExp U^2=exp (-16*U/3):=by
  unfold lowExp;rw [←exp_natCast_mul];push_cast;ring_nf
theorem highExp_sq(U:ℝ):highExp U^2=exp (-40*U/3):=by
  unfold highExp;rw [←exp_natCast_mul];push_cast;ring_nf
theorem lowExp_jet(U:ℝ):HasDerivAt lowExp (-8/3*lowExp U) U:=by
  unfold lowExp
  apply (((hasDerivAt_id U).const_mul (-8)).div_const 3).exp.congr_deriv
  simp;ring
theorem highExp_jet(U:ℝ):HasDerivAt highExp (-20/3*highExp U) U:=by
  unfold highExp
  apply (((hasDerivAt_id U).const_mul (-20)).div_const 3).exp.congr_deriv
  simp;ring
def superpotential(L U:ℝ):ℝ:=(-10*lowExp U+4*highExp U)/L
def Uflow(L U:ℝ):ℝ:=(lowExp U-highExp U)/L
def Aflow(L U:ℝ):ℝ:=(5*lowExp U-2*highExp U)/(3*L)
def UflowD(L U:ℝ):ℝ:=(-8/3*lowExp U+20/3*highExp U)/L
def AflowD(L U:ℝ):ℝ:=(-40/3*lowExp U+40/3*highExp U)/(3*L)
theorem Uflow_jet(L U:ℝ):HasDerivAt (Uflow L) (UflowD L U) U:=by
  unfold Uflow UflowD
  apply (((lowExp_jet U).sub (highExp_jet U)).div_const L).congr_deriv
  ring
theorem Aflow_jet(L U:ℝ):HasDerivAt (Aflow L) (AflowD L U) U:=by
  unfold Aflow AflowD
  apply ((((lowExp_jet U).const_mul 5).sub ((highExp_jet U).const_mul 2)).div_const (3*L)).congr_deriv
  ring
theorem superpotential_jet(L U:ℝ):
    HasDerivAt (superpotential L) ((80/3)*Uflow L U) U:=by
  unfold superpotential Uflow
  apply ((((lowExp_jet U).const_mul (-10)).add ((highExp_jet U).const_mul 4)).div_const L).congr_deriv
  ring
theorem superpotential_shape(L U:ℝ):superpotential L U= -6*Aflow L U:=by
  unfold superpotential Aflow;ring
theorem HamiltonJacobi_identity(L U:ℝ):
    volumePotential L U=
      3/160*(deriv (superpotential L) U)^2-(superpotential L U)^2/3:=by
  rw [potential_formula,←lowExp_sq,←highExp_sq,(superpotential_jet L U).deriv]
  unfold Uflow superpotential
  ring

theorem first_order_reduced(L U:ℝ):
    reducedEquations L U (Aflow L U) (Uflow L U)
      (AflowD L U*Uflow L U) (UflowD L U*Uflow L U):=by
  unfold reducedEquations
  refine ⟨?_,?_,?_⟩
  · unfold AflowD Uflow;ring
  · rw [potential_formula,←lowExp_sq,←highExp_sq]
    unfold Aflow Uflow;ring
  · unfold scalarBox scalarForce curvedS fluxScaled
    rw [←lowExp_sq,←highExp_sq]
    unfold UflowD Uflow Aflow;ring

theorem any_actual_first_order_trajectory {L r:ℝ}{A U:ℝ→ℝ}
    (dA:HasDerivAt A (Aflow L (U r)) r)
    (dU:HasDerivAt U (Uflow L (U r)) r):
    HasDerivAt (fun t=>Aflow L (U t)) (AflowD L (U r)*Uflow L (U r)) r∧
    HasDerivAt (fun t=>Uflow L (U t)) (UflowD L (U r)*Uflow L (U r)) r∧
    reducedEquations L (U r) (Aflow L (U r)) (Uflow L (U r))
      (AflowD L (U r)*Uflow L (U r)) (UflowD L (U r)*Uflow L (U r)):=
  ⟨(Aflow_jet L (U r)).comp r dU,(Uflow_jet L (U r)).comp r dU,first_order_reduced L (U r)⟩
#print axioms HamiltonJacobi_identity
#print axioms any_actual_first_order_trajectory
end AdS5CFT4.Moduli.VolumeWarp
