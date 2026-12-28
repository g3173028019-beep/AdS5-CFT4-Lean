import AdS5CFT4.Gauge.STUSumRuleFG
/-! Bind the FG jets to the literal original Einstein-frame
STU metric and true radial coordinate derivative. Both charge
anisotropy and metric powers originate from the physical harmonic
functions, not from the quoted FG coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUSumRule
open Real AdS5CFT4.Moduli.STU
theorem actual_Harm_P {Q:Charge}{z:ℝ}(zp:0<z):
    P Q z⁻¹=Harm Q (z^2)/z^6:=by
  unfold P B Harm
  field_simp [zp.ne']
  <;>ring
theorem actual_Harm_pos {Q:Charge}{z:ℝ}(zp:0<z)(qp:∀i,0≤Q i):0<Harm Q (z^2):=by
  unfold Harm
  positivity [qp 0,qp 1,qp 2]
theorem root_metric {Q:Charge}{z:ℝ}(zp:0<z)(qp:∀i,0≤Q i):
    rootP Q z⁻¹^2=(Harm Q (z^2))^(1/3:ℝ)/z^2∧
    rootP Q z⁻¹^4=(Harm Q (z^2))^(2/3:ℝ)/z^4:=by
  have Hp:=actual_Harm_pos zp qp
  constructor
  · unfold rootP
    rw [actual_Harm_P zp,←exp_nat_mul,rpow_def_of_pos Hp,log_div Hp.ne' (pow_ne_zero _ zp.ne'),log_pow]
    norm_num
    rw [show 2*((log (Harm Q (z^2))-6*log z)/6)=log (Harm Q (z^2))*(1/3)-2*log z by ring,exp_sub]
    rw [show 2*log z=log (z^2) by rw [log_pow];norm_num,exp_log (pow_pos zp 2)]
  · unfold rootP
    rw [actual_Harm_P zp,←exp_nat_mul,rpow_def_of_pos Hp,log_div Hp.ne' (pow_ne_zero _ zp.ne'),log_pow]
    norm_num
    rw [show 4*((log (Harm Q (z^2))-6*log z)/6)=log (Harm Q (z^2))*(2/3)-4*log z by ring,exp_sub]
    rw [show 4*log z=log (z^4) by rw [log_pow];norm_num,exp_log (pow_pos zp 4)]
theorem actual_discriminant {Q:Charge}{M z:ℝ}(zp:0<z):
    D Q M z⁻¹=(Harm Q (z^2)-M*z^4)/z^6:=by
  unfold D
  rw [actual_Harm_P zp]
  field_simp [zp.ne']
  <;>ring
theorem actual_static_components {Q:Charge}{M z:ℝ}(zp:0<z)(qp:∀i,0≤Q i):
    z^2*xEF Q 1 z⁻¹=(Harm Q (z^2))^(1/3:ℝ)∧
    z^2*fEF Q M 1 z⁻¹=(Harm Q (z^2)-M*z^4)*(Harm Q (z^2))^(-2/3:ℝ)∧
    z^2*(cEF Q z⁻¹)^2/fEF Q M 1 z⁻¹/z^4=(Harm Q (z^2))^(1/3:ℝ)/(Harm Q (z^2)-M*z^4):=by
  have Hp:=actual_Harm_pos zp qp
  have R:=root_metric zp qp
  have F:0<rootP Q z⁻¹:=root_pos _ _
  have E:(Harm Q (z^2))^(2/3:ℝ)≠0:=(rpow_pos_of_pos Hp _).ne'
  have J:(Harm Q (z^2))^(1/3:ℝ)≠0:=(rpow_pos_of_pos Hp _).ne'
  have D4:=actual_discriminant (M:=M) zp (Q:=Q)
  constructor
  · unfold xEF;rw [R.1];norm_num;field_simp [zp.ne']
  constructor
  · unfold fEF
    rw [R.2,D4]
    norm_num
    rw [rpow_neg Hp.le]
    field_simp [zp.ne',E]
    <;>ring
  · have T:(cEF Q z⁻¹)^2=1/(Harm Q (z^2))^(1/3:ℝ):=by
      unfold cEF
      rw [div_pow,R.1]
      field_simp [zp.ne',J]
      <;>ring
    rw [T]
    unfold fEF
    rw [R.2,D4]
    norm_num
    have X:(Harm Q (z^2))^(2/3:ℝ)=((Harm Q (z^2))^(1/3:ℝ))^2:=by
      rw [show (2/3:ℝ)=(1/3)*(2:ℝ) by ring,rpow_mul Hp.le,Real.rpow_two]
    rw [X]
    by_cases N:Harm Q (z^2)-M*z^4=0
    · simp [N]
    · field_simp [zp.ne',J,N] <;>ring
theorem physical_pullback {Q:Charge}{M a b ζ:ℝ}(p:0<ζ)(sp:0<S a b (ζ^2))(qp:∀i,0≤Q i):
    let z:=ζ*S a b (ζ^2)
    ζ^2*xEF Q 1 z⁻¹=space Q a b (ζ^2)∧
    ζ^2*fEF Q M 1 z⁻¹=timeAbs Q M a b (ζ^2)∧
    ζ^2*((cEF Q z⁻¹)^2/fEF Q M 1 z⁻¹/z^4)*(deriv (fun t=>t*S a b (t^2)) ζ)^2=
      radial Q M a b (ζ^2):=by
  dsimp only
  let z:=ζ*S a b (ζ^2)
  have zp:0<z:=mul_pos p sp
  have A:=actual_static_components (M:=M) zp qp
  have E:z^2=Z a b (ζ^2):=by unfold z Z;ring
  have Z0:ζ^2/z^2=1/(S a b (ζ^2))^2:=by unfold z;field_simp [p.ne',sp.ne'] <;>ring
  have R:ζ^2*xEF Q 1 z⁻¹=ζ^2/z^2*(z^2*xEF Q 1 z⁻¹):=by field_simp [zp.ne']
  have T:ζ^2*fEF Q M 1 z⁻¹=ζ^2/z^2*(z^2*fEF Q M 1 z⁻¹):=by field_simp [zp.ne']
  have V:ζ^2*((cEF Q z⁻¹)^2/fEF Q M 1 z⁻¹/z^4)=ζ^2/z^2*(z^2*(cEF Q z⁻¹)^2/fEF Q M 1 z⁻¹/z^4):=by
    calc
      _=(ζ^2/z^2*z^2)*((cEF Q z⁻¹)^2/fEF Q M 1 z⁻¹/z^4):=by rw [div_mul_cancel₀ _ (pow_ne_zero _ zp.ne')]
      _=_:=by ring
  change ζ^2*xEF Q 1 z⁻¹=_∧ζ^2*fEF Q M 1 z⁻¹=_∧ζ^2*((cEF Q z⁻¹)^2/fEF Q M 1 z⁻¹/z^4)*(deriv (fun t=>t*S a b (t^2)) ζ)^2=_
  rw [R,T,V,A.1,A.2.1,A.2.2,Z0,(true_z_jet a b ζ).deriv,show z^4=Z a b (ζ^2)^2 by rw [←E];ring,E]
  simp only [space,timeAbs,radial,disc,h]
  constructor
  · rw [one_div,div_eq_mul_inv,mul_comm]
    exact (div_eq_mul_inv _ _).symm
  · constructor <;>ring
#print axioms actual_static_components
#print axioms physical_pullback
end AdS5CFT4.Gauge.STUSumRule
