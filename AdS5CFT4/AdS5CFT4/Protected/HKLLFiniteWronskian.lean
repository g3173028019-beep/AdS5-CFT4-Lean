import AdS5CFT4.Protected.HKLLRealModes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! True finite-cutoff radial spectral overlap for normalizable
Poincare modes, in the KG weight z^-3 from the Lorentzian metric.
This does not assert a delta-normalized infinite-volume continuum. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open Real Set MeasureTheory
open scoped Topology

def pairWeight(d:ℝ)(a b:FourierMode)(z:ℝ):ℝ:=z⁻¹^3*realMode d a z*realMode d b z
def wronskian(d:ℝ)(a b:FourierMode)(z:ℝ):ℝ:=z⁻¹^3*
  (realPrime d a z*realMode d b z-realMode d a z*realPrime d b z)
lemma inverse_cube_jet(z:ℝ)(hz:0<z):HasDerivAt (fun y:ℝ=>y⁻¹^3) (-3/z^4) z:=by
  have H:HasDerivAt (fun y:ℝ=>y⁻¹) (-z⁻¹^2) z:=by
    convert (hasDerivAt_id z).inv hz.ne' using 1
    · rfl
    · simp [div_eq_mul_inv,inv_pow]
  convert H.pow 3 using 1
  norm_num [←inv_pow]
  field_simp [hz.ne'] <;> ring
lemma wronskian_jet(d:ℝ)(hd:3<d)(a b:FourierMode)(z:ℝ)(hz:0<z):
    HasDerivAt (wronskian d a b) ((b.q-a.q)*pairWeight d a b z) z:=by
  have A:=((real_second_jet d hd a z hz).mul (real_jet d hd b z hz))
  have B:=((real_jet d hd a z hz).mul (real_second_jet d hd b z hz))
  have H:=(inverse_cube_jet z hz).mul (A.sub B)
  convert H using 1
  · ext y;rfl
  · unfold pairWeight
    have Aa:=real_mode_ODE d hd a z hz
    have Bb:=real_mode_ODE d hd b z hz
    have AA:realSecond d a z=(3*z*realPrime d a z-(a.q*z^2-d*(d-4))*realMode d a z)/z^2:=by
      apply (eq_div_iff (pow_ne_zero _ hz.ne')).2
      linarith [Aa]
    have BB:realSecond d b z=(3*z*realPrime d b z-(b.q*z^2-d*(d-4))*realMode d b z)/z^2:=by
      apply (eq_div_iff (pow_ne_zero _ hz.ne')).2
      linarith [Bb]
    simp only [Pi.sub_apply,Pi.mul_apply]
    rw [AA,BB]
    field_simp [hz.ne']
    ring
lemma weight_continuous(d:ℝ)(hd:3<d)(a b:FourierMode):
    ContinuousOn (pairWeight d a b) (Ioi 0):=by
  intro z hz
  exact (((inverse_cube_jet z hz).mul (real_jet d hd a z hz)).mul (real_jet d hd b z hz)).continuousAt.continuousWithinAt
theorem actual_finite_overlap(d:ℝ)(hd:3<d)(a b:FourierMode)(ε R:ℝ)(hε:0<ε)(hR:ε<R):
    (b.q-a.q)*(∫z in ε..R,pairWeight d a b z)=wronskian d a b R-wronskian d a b ε:=by
  have U:uIcc ε R⊆Ioi 0:=by
    rw [uIcc_of_le hR.le]
    exact fun z hz=>lt_of_lt_of_le hε hz.1
  have C:ContinuousOn (fun z=>(b.q-a.q)*pairWeight d a b z) (uIcc ε R):=
    (continuousOn_const.mul (weight_continuous d hd a b)).mono U
  rw [←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz=>wronskian_jet d hd a b z (U hz)) C.intervalIntegrable
theorem finite_dirichlet_orthogonal(d:ℝ)(hd:3<d)(a b:FourierMode)(ε R:ℝ)(hε:0<ε)(hR:ε<R)(hq:a.q≠b.q)
    (aε:realMode d a ε=0)(aR:realMode d a R=0)(bε:realMode d b ε=0)(bR:realMode d b R=0):
    (∫z in ε..R,pairWeight d a b z)=0:=by
  have H:=actual_finite_overlap d hd a b ε R hε hR
  simp [wronskian,aε,aR,bε,bR] at H
  exact H.resolve_left (sub_ne_zero.mpr (Ne.symm hq))
#print axioms wronskian_jet
#print axioms actual_finite_overlap
#print axioms finite_dirichlet_orthogonal
end AdS5CFT4.Protected.HKLL
