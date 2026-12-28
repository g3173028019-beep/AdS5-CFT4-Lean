import AdS5CFT4.Gauge.GaugeDressingMetric

/-! Real components of the minimally charged complex scalar, with
ordinary kinetic normalization -1/2[(Dφ₁)²+(Dφ₂)²]. The true original
scalar time term uses the AdS5 Lorentzian volume and inverse,
not a prescribed charge; differentiating with respect to A_t gives
the negative of the canonical Noether charge density. The potential
and spatial gradients are independent of the varied time components.
-/
noncomputable section
namespace AdS5CFT4.Gauge.Dressing
open Real

def dt1 (q A φ2 v1:ℝ):ℝ:=v1+q*A*φ2
def dt2 (q A φ1 v2:ℝ):ℝ:=v2-q*A*φ1
def scalarWeight (L z:ℝ):ℝ:= -volume L z*inv L z 0 0
def scalarTime (L z q A φ1 φ2 v1 v2:ℝ):ℝ:=
  scalarWeight L z/2*((dt1 q A φ2 v1)^2 + (dt2 q A φ1 v2)^2)
def π1 (L z q A φ2 v1:ℝ):ℝ:=scalarWeight L z*dt1 q A φ2 v1
def π2 (L z q A φ1 v2:ℝ):ℝ:=scalarWeight L z*dt2 q A φ1 v2
def charge (q φ1 φ2 p1 p2:ℝ):ℝ:=q*(φ1*p2-φ2*p1)

theorem true_scalar_weight {L z:ℝ}(hL:0<L)(hz:0<z):
    scalarWeight L z=(L/z)^3:=by
  rw [scalarWeight,true_volume hL hz]
  simp [inv,eta]
  field_simp [hL.ne',hz.ne'] <;>ring

theorem scalar_velocity_jet (L z q A φ1 φ2 v1 v2 w1 w2:ℝ):
    HasDerivAt (fun ε:ℝ=>scalarTime L z q A φ1 φ2 (v1+ε*w1) (v2+ε*w2))
      (π1 L z q A φ2 v1*w1+π2 L z q A φ1 v2*w2) 0:=by
  have J1:HasDerivAt (fun ε:ℝ=>dt1 q A φ2 (v1+ε*w1)) w1 0:=by
    unfold dt1
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const w1).const_add v1).add_const (q*A*φ2)
  have J2:HasDerivAt (fun ε:ℝ=>dt2 q A φ1 (v2+ε*w2)) w2 0:=by
    unfold dt2
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const w2).const_add v2).sub_const (q*A*φ1)
  unfold scalarTime
  apply (((J1.pow 2).add (J2.pow 2)).const_mul _).congr_deriv
  simp [π1,π2]
  ring

theorem actual_charge_jet (L z q A φ1 φ2 v1 v2 a:ℝ):
    HasDerivAt (fun ε:ℝ=>scalarTime L z q (A+ε*a) φ1 φ2 v1 v2)
      (-charge q φ1 φ2 (π1 L z q A φ2 v1) (π2 L z q A φ1 v2)*a) 0:=by
  have J1:HasDerivAt (fun ε:ℝ=>dt1 q (A+ε*a) φ2 v1) (q*a*φ2) 0:=by
    unfold dt1
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const a).const_add A).const_mul q).mul_const φ2 |>.const_add v1
  have J2:HasDerivAt (fun ε:ℝ=>dt2 q (A+ε*a) φ1 v2) (-(q*a*φ1)) 0:=by
    unfold dt2
    have D:=((((hasDerivAt_id' (0:ℝ)).mul_const a).const_add A).const_mul q).mul_const φ1
    simpa using D.const_sub v2
  unfold scalarTime
  apply (((J1.pow 2).add (J2.pow 2)).const_mul _).congr_deriv
  simp [charge,π1,π2]
  ring

/-! Variation of A_t and its actual spatial first derivatives
changes F_ta=∂_t A_a−∂_a A_t by −∂_a δA_t. This theorem computes
that first variation before integration by parts. -/
theorem actual_temporal_variation {L z g2:ℝ}(hL:0<L)(hz:0<z)(hg:0<g2)
    (E grad:Vec)(B:Spatial→Spatial→ℝ)(q A φ1 φ2 v1 v2 a:ℝ):
    HasDerivAt (fun ε:ℝ=>action L z g2 (fun i=>E i-ε*grad i) B+
        scalarTime L z q (A+ε*a) φ1 φ2 v1 v2)
      (-(∑i:Spatial,electricMomentum L z g2 E i*grad i)-
        charge q φ1 φ2 (π1 L z q A φ2 v1) (π2 L z q A φ1 v2)*a) 0:=by
  have R:=true_electric_jet hL hz hg E (fun i=> -grad i) B
  simp only [mul_neg,←sub_eq_add_neg,Finset.sum_neg_distrib] at R
  convert R.add (actual_charge_jet L z q A φ1 φ2 v1 v2 a) using 1 <;>ring

#print axioms true_scalar_weight
#print axioms scalar_velocity_jet
#print axioms actual_charge_jet
#print axioms actual_temporal_variation
end AdS5CFT4.Gauge.Dressing
