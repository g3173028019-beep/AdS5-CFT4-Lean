import AdS5CFT4.Gauge.KKScalarFiveFormDifference
import AdS5CFT4.Gauge.KKScalarRoundKinetic
import AdS5CFT4.Gauge.KKNonAbelianFrame
/-! Selected scalar RR Einstein source in the true round
IIB uplift. The original Eq.(3) g^{-1}(*₅DT) μ·DY term has
physical tangent components α_j=YᵀX V_j (X symmetric).
The g^{-1}=L factor cancels the actual normalized vertical
frame L^{-1}V_j. Exact oriented ten-dimensional selfdual
stress difference and real S5 angular moments then yield
the independent coefficient 1/16, not the five-form
pseudo-action evaluated at a selfdual field. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli AdS5CFT4.Moduli.IIB.RR Matrix Real MeasureTheory Set
open scoped BigOperators Matrix
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs
    (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

def actualScalarAngularCoeff(L:ℝ)(X:Mat)(y:Vec)(V:T→Vec)(j:T):ℝ:=
    L*dot (L⁻¹•V j) (action X y)
theorem actual_scalar_angular_coeff {L:ℝ}(hL:0<L)(X:Mat)(y:Vec)(V:T→Vec)(j:T):
    actualScalarAngularCoeff L X y V j=dot (V j) (action X y):=by
  unfold actualScalarAngularCoeff
  rw [dot_smul_left,←mul_assoc,mul_inv_cancel₀ hL.ne',one_mul]

theorem actual_scalar_angular_norm {L:ℝ}(hL:0<L)(X:Mat)(hx:Xᵀ=X)(y:Vec)(V:T→Vec)(hf:orthFrame y V):
    (∑j:T,(actualScalarAngularCoeff L X y V j)^2)=
      delta (X*X) y-(delta X y)^2:=by
  have A:=full_Parseval y V hf (action X y)
  rw [Fin.sum_univ_succ] at A
  change (delta X y)^2+(∑j:T,(dot (V j) (action X y))^2)=dot (action X y) (action X y) at A
  have Q:dot (action X y) (action X y)=delta (X*X) y:=by
    have B:=actual_Gram_quadratic X y
    rw [hx] at B
    simpa [dot,action,qNorm,delta,dotProduct,pow_two] using B
  simp_rw [actual_scalar_angular_coeff hL]
  linarith [A,Q]

def physicalRoundScalarFive(L:ℝ)(X:Mat)(y:Vec)(V:T→Vec):Form 5:=
    scalarFullFive (4/L) (actualScalarAngularCoeff L X y V)

theorem physical_round_scalar_selfdual(L:ℝ)(X:Mat)(y:Vec)(V:T→Vec):
    HodgePair (physicalRoundScalarFive L X y V) (physicalRoundScalarFive L X y V):=
  scalar_full_selfdual _ _

theorem actual_scalar_RR_point {L:ℝ}(hL:0<L)(X:Mat)(hx:Xᵀ=X)(y:Vec)(V:T→Vec)(hf:orthFrame y V):
    scalarRRdiag (physicalRoundScalarFive L X y V) 1-
      scalarRRdiag (physicalRoundScalarFive L X y V) 2=
      (1/2)*(delta (X*X) y-(delta X y)^2):=by
  unfold physicalRoundScalarFive
  rw [actual_scalar_RR_difference,actual_scalar_angular_norm hL X hx y V hf]

def physicalScalarRRDiff(L:ℝ)(X:Mat)(ω:FiveSphere)(V:T→Vec):ℝ:=
    scalarRRdiag (physicalRoundScalarFive L X (fluxPoint ω) V) 1-
      scalarRRdiag (physicalRoundScalarFive L X (fluxPoint ω) V) 2

theorem actual_scalar_RR_angular {L:ℝ}(hL:0<L)(X:Mat)(hx:Xᵀ=X)(tr:X.trace=0)
    (V:FiveSphere→T→Vec)(hf:∀ω,orthFrame (fluxPoint ω) (V ω)):
    (∫ω:FiveSphere,physicalScalarRRDiff L X ω (V ω) ∂sphereMeasure)=π^3*(X*X).trace/16:=by
  obtain ⟨m,M,hm,hM,lo,hi⟩:=actual_warp_bounds (1:Mat) (X*X) identity_positive
  obtain ⟨m',M',hm',hM',lo',hi'⟩:=actual_warp_bounds (1:Mat) X identity_positive
  have Q:Integrable (fun ω:FiveSphere=>delta (X*X) (fluxPoint ω)) sphereMeasure:=by
    apply (integrable_const M).mono' (angular_delta_cont (X*X)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω=>by simpa [Real.norm_eq_abs] using hi ω
  have W:Integrable (fun ω:FiveSphere=>(roundQ X ω)^2) sphereMeasure:=by
    apply (integrable_const (M'^2)).mono' ((angular_delta_cont X).pow 2).aestronglyMeasurable
    filter_upwards with ω
    change ‖(roundQ X ω)^2‖≤M'^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hi' ω) _
  have E:(fun ω=>physicalScalarRRDiff L X ω (V ω))=
      fun ω=>(1/2)*(delta (X*X) (fluxPoint ω)-(roundQ X ω)^2):=by
    funext ω
    exact actual_scalar_RR_point hL X hx _ _ (hf ω)
  have J:(∫ω:FiveSphere,delta (X*X) (fluxPoint ω)-(roundQ X ω)^2 ∂sphereMeasure)=
      (∫ω:FiveSphere,delta (X*X) (fluxPoint ω) ∂sphereMeasure)-
      ∫ω:FiveSphere,(roundQ X ω)^2 ∂sphereMeasure:=integral_sub Q W
  rw [E,integral_const_mul,J,actual_round_second_moment X hx,actual_round_fourth_moment X hx tr]
  ring

theorem actual_scalar_RR_average {L:ℝ}(hL:0<L)(X:Mat)(hx:Xᵀ=X)(tr:X.trace=0)
    (V:FiveSphere→T→Vec)(hf:∀ω,orthFrame (fluxPoint ω) (V ω)):
    (∫ω:FiveSphere,physicalScalarRRDiff L X ω (V ω) ∂sphereMeasure)/π^3=(X*X).trace/16:=by
  rw [actual_scalar_RR_angular hL X hx tr V hf]
  field_simp [pi_ne_zero]
  <;>ring
#print axioms actual_scalar_angular_norm
#print axioms physical_round_scalar_selfdual
#print axioms actual_scalar_RR_average
end AdS5CFT4.Gauge.KKNonAbelian
