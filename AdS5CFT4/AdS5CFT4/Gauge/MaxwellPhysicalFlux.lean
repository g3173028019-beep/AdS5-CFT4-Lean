import AdS5CFT4.Gauge.MaxwellCanonicalWork
/-! Actual source and flux identification at arbitrary momentum, not
a fit to the k=0 homogeneous conductivity. The transverse physical
radial momentum comes from the original raised two-form; longitudinal
electric source follows from the original radial Gauss and constraint
rows without division by k or the lapse. Interpreting the
longitudinal charge as an independent electric-field polarization
uses k≠0. -/
noncomputable section
namespace AdS5CFT4.Gauge.MaxwellStatic
open Real Complex Set Filter
open scoped Topology
open AdS5CFT4.Gauge.ShearSpectral (black bpos)
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency (exterior UP)
open AdS5CFT4.Gauge.TensorMomentum (clock clock_d)
open AdS5CFT4.Gauge.CurrentHorizon (physicalQ physicalK)
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
def EFfield(q:ℂ)(W:ℝ→UP)(s:ℝ):ℂ:=clock q s*(W s).1
def EFderiv(L:Bool)(q:ℂ)(W:ℝ→UP)(s:ℝ):ℂ:=
    clock q s*((aWeight L s:ℂ)*(W s).2+q/(black s:ℂ)*(W s).1)
def EFbalance(L:Bool)(q:ℂ)(W:ℝ→UP)(s:ℝ):ℂ:=
    (weight L s*black s:ℝ)*EFderiv L q W s-
       (weight L s:ℝ)*q*EFfield q W s
theorem actual_EF_jet {L:Bool}{q:ℂ}{k:ℝ}{W:ℝ→UP}(D:Solves L q k W){s:ℝ}(hs:s∈exterior):
    HasDerivAt (EFfield q W) (EFderiv L q W s) s:=by
  have A:HasDerivAt (fun t=>(W t).1) ((aWeight L s:ℂ)*(W s).2) s:=by
    have J:HasDerivAt (fun t=>(W t).1) (canonicalRow L q k s (W s)).1 s:=by
      simpa using (D s hs).hasFDerivAt.fst.hasDerivAt
    exact J
  apply ((clock_d q hs).fun_mul A).congr_deriv
  unfold EFderiv;ring
theorem actual_EF_balance(L:Bool)(q:ℂ)(W:ℝ→UP){s:ℝ}(hs:s∈exterior):
    EFbalance L q W s=clock q s*(W s).2:=by
  have f:0<black s:=bpos ⟨hs.1.le,hs.2⟩
  have w:=weight_pos L hs.1
  unfold EFbalance EFderiv EFfield aWeight
  push_cast
  field_simp [ofReal_ne_zero.mpr f.ne',ofReal_ne_zero.mpr w.ne'] <;>ring
theorem actual_transverse_radial {L H g2 s:ℝ}(hL:0<L)(hH:0<H)(hg:0<g2)(hs:s∈exterior)
    (q k:ℂ)(W:ℝ→UP):
    AdS5CFT4.Gauge.Lightcone.originalDensity L g2 (H/s) (lapse L H (H/s))
      (physicalQ L H q*EFfield q W s) (-(s:ℂ)^2/(H:ℂ)*EFderiv false q W s)
      (I*physicalK L H k*EFfield q W s) .r (.x 0)=
      -((H^2/(L^3*g2):ℝ):ℂ)*clock q s*(W s).2:=by
  have hp:=div_pos hH hs.1
  have V:=AdS5CFT4.Gauge.Lightcone.true_EF_rows hL hp (lapse L H (H/s)) g2
    (physicalQ L H q*EFfield q W s) (-(s:ℂ)^2/(H:ℂ)*EFderiv false q W s)
    (I*physicalK L H k*EFfield q W s)
  rw [V.2.1]
  have f:0<black s:=bpos ⟨hs.1.le,hs.2⟩
  unfold physicalQ EFfield EFderiv aWeight weight lapse black
  simp only [Bool.false_eq_true,if_false]
  push_cast
  have F:(1-(s:ℂ)^4)≠0:=by exact_mod_cast f.ne'
  field_simp [ofReal_ne_zero.mpr hs.1.ne',ofReal_ne_zero.mpr hL.ne',
      ofReal_ne_zero.mpr hH.ne',ofReal_ne_zero.mpr hg.ne',F] <;>ring

/-- The actual longitudinal gauge-invariant source follows from
the original Maxwell constraint and Gauss row for arbitrary
charge and radial-charge derivative, not a hydrodynamic ansatz. -/
theorem actual_longitudinal_electric {L H g2 s:ℝ}(hL:0<L)(hH:0<H)(hg:0<g2)(hs:0<s)
    (q k A D av az E:ℂ)
    (charge:-AdS5CFT4.Gauge.RCurrent.density L g2 (H/s) (lapse L H (H/s)) av az E .r .v=A)
    (constraint:physicalQ L H q*A+I*physicalK L H k*
       (-AdS5CFT4.Gauge.RCurrent.density L g2 (H/s) (lapse L H (H/s)) av az E .r (.x 0))=0)
    (gauss:-(s:ℂ)^2/(H:ℂ)*D= -I*physicalK L H k*
       AdS5CFT4.Gauge.RCurrent.density L g2 (H/s) (lapse L H (H/s)) av az E .v (.x 0)):
    I*physicalK L H k*(L:ℂ)/(g2:ℂ)*E=(s:ℂ)*(q*A-(black s:ℂ)*D):=by
  let r:=H/s
  let F:=lapse L H r
  have hp:0<r:=div_pos hH hs
  have V:=AdS5CFT4.Gauge.RCurrent.maxwell_rows hL hp g2 F av az E
  have C:physicalQ L H q*A+I*physicalK L H k*(-((r/L/g2:ℝ):ℂ)*(E+(F:ℂ)*az))=0:=by
    change physicalQ L H q*A+I*physicalK L H k*(-AdS5CFT4.Gauge.RCurrent.density L g2 r F av az E .r (.x 0))=0 at constraint
    rwa [V.2.1] at constraint
  have G:-(s:ℂ)^2/(H:ℂ)*D= -I*physicalK L H k*((r/L/g2:ℝ):ℂ)*az:=by
    change -(s:ℂ)^2/(H:ℂ)*D= -I*physicalK L H k*AdS5CFT4.Gauge.RCurrent.density L g2 r F av az E .v (.x 0) at gauss
    rw [V.2.2] at gauss
    simpa only [mul_assoc] using gauss
  have Z:I*physicalK L H k*((r/L/g2:ℝ):ℂ)*E=physicalQ L H q*A+(F:ℂ)*(-(s:ℂ)^2/(H:ℂ)*D):=by
    linear_combination -C-(F:ℂ)*G
  have Q:=congrArg (fun z:ℂ=>(L:ℂ)^2/(r:ℂ)*z) Z
  dsimp only [r,F] at Q
  unfold physicalQ physicalK lapse at Q
  unfold physicalK black
  push_cast at Q ⊢
  field_simp [ofReal_ne_zero.mpr hL.ne',ofReal_ne_zero.mpr hH.ne',
      ofReal_ne_zero.mpr hg.ne',ofReal_ne_zero.mpr hs.ne'] at Q ⊢
  first | linear_combination Q | linear_combination (s:ℂ)^2*Q | linear_combination (H:ℂ)^2*Q
theorem actual_charge_source_from_EF {q:ℂ}(W:ℝ→UP){s:ℝ}(hs:s∈exterior):
    (s:ℂ)*(q*EFfield q W s-(black s:ℂ)*EFderiv true q W s)=
       -clock q s*(W s).2:=by
  have H:=actual_EF_balance true q W hs
  unfold EFbalance weight at H
  simp only [if_true] at H
  push_cast at H
  linear_combination -H
#print axioms actual_EF_jet
#print axioms actual_transverse_radial
#print axioms actual_longitudinal_electric
#print axioms actual_charge_source_from_EF
end AdS5CFT4.Gauge.MaxwellStatic
