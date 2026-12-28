import AdS5CFT4.Perturbative.GKPLameEuclideanFloquet

/-! Original one-gap Lamé spectral algebra in the real Euclidean region.
The exact periodic derivative (R'/R)' yields the true identity between
the three measured R moments needed for the determinant variation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set MeasureTheory
open scoped Topology Interval

def euPairSum(p:Modulus)(e:ℝ):ℝ:=
  (p.k^2-e)*(1-e)+(p.k^2-e)*(1+p.k^2-e)+(1-e)*(1+p.k^2-e)

theorem euProduct_cubic_expanded(p:Modulus)(e x:ℝ):
    euSlope p x^2= -4*(euProduct p e x)^3+
      4*(2+2*p.k^2-3*e)*(euProduct p e x)^2-
      4*euPairSum p e*euProduct p e x+4*euCubic p e:=by
  have C:cn p x^2=1-sn p x^2:=by linarith [sn_cn_sq p x]
  have D:dn p x^2=1-p.k^2*sn p x^2:=dn_sq p x
  unfold euSlope euProduct euPairSum euCubic
  simp only [mul_pow,C,D]
  ring

theorem euAccel_expanded(p:Modulus)(e x:ℝ):
    euAccel p x= -6*(euProduct p e x)^2+
      4*(2+2*p.k^2-3*e)*euProduct p e x-2*euPairSum p e:=by
  have C:cn p x^2=1-sn p x^2:=by linarith [sn_cn_sq p x]
  have D:dn p x^2=1-p.k^2*sn p x^2:=dn_sq p x
  unfold euAccel euProduct euPairSum potential
  rw [mul_pow,C,D]
  ring

def euJetRatio(p:Modulus)(e x:ℝ):ℝ:=euSlope p x/euProduct p e x

theorem euRatio_jet(p:Modulus){e:ℝ}(E:e≤0)(x:ℝ):
    HasDerivAt (euJetRatio p e)
      (-2*euProduct p e x+2*euPairSum p e*(euProduct p e x)⁻¹-
        4*euCubic p e*((euProduct p e x)^2)⁻¹) x:=by
  have N:euProduct p e x≠0:=(euProduct_pos p E x).ne'
  have D:HasDerivAt (euJetRatio p e)
      ((euAccel p x*euProduct p e x-euSlope p x^2)/euProduct p e x^2) x:=by
    unfold euJetRatio
    simpa only [pow_two,Pi.div_apply] using (euSlope_jet p x).fun_div (euProduct_jet p e x) N
  convert D using 1
  rw [euProduct_cubic_expanded p e x,euAccel_expanded p e x]
  field_simp [N] <;>ring

theorem euRatio_period(p:Modulus)(e x:ℝ):euJetRatio p e (x+euFullPeriod p)=euJetRatio p e x:=by
  unfold euJetRatio
  rw [euProduct_full_period,euSlope_full_period]

theorem euPeriodic_moment_relation(p:Modulus){e:ℝ}(E:e≤0):
    (∫x in (0:ℝ)..euFullPeriod p,euProduct p e x)=
      euPairSum p e*(∫x in (0:ℝ)..euFullPeriod p,(euProduct p e x)⁻¹)-
      2*euCubic p e*(∫x in (0:ℝ)..euFullPeriod p,((euProduct p e x)^2)⁻¹):=by
  let R:=euProduct p e
  let I:=fun x:ℝ=>(R x)⁻¹
  let J:=fun x:ℝ=>(R x^2)⁻¹
  have A:Continuous R:=euProduct_cont p e
  have B:Continuous I:=euInv_cont p E
  have C:Continuous J:=(A.pow 2).inv₀ (fun x=>pow_ne_zero _ (euProduct_pos p E x).ne')
  have D:Continuous (fun x=>-2*R x+2*euPairSum p e*I x-4*euCubic p e*J x):=
    ((continuous_const.mul A).add (continuous_const.mul B)).sub (continuous_const.mul C)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=euFullPeriod p)
    (fun x _=>euRatio_jet p E x) (D.intervalIntegrable _ _)
  have T:=euRatio_period p e 0
  rw [zero_add] at T
  rw [T,sub_self] at H
  have F:(∫x in (0:ℝ)..euFullPeriod p,-2*R x+2*euPairSum p e*I x-4*euCubic p e*J x)=
      (∫x in (0:ℝ)..euFullPeriod p,-2*R x+2*euPairSum p e*I x)-
      ∫x in (0:ℝ)..euFullPeriod p,4*euCubic p e*J x:=
    intervalIntegral.integral_sub (((continuous_const.mul A).add (continuous_const.mul B)).intervalIntegrable _ _)
      ((continuous_const.mul C).intervalIntegrable _ _)
  have G:(∫x in (0:ℝ)..euFullPeriod p,-2*R x+2*euPairSum p e*I x)=
      (∫x in (0:ℝ)..euFullPeriod p,-2*R x)+(∫x in (0:ℝ)..euFullPeriod p,2*euPairSum p e*I x):=
    intervalIntegral.integral_add ((continuous_const.mul A).intervalIntegrable _ _) ((continuous_const.mul B).intervalIntegrable _ _)
  change (∫x in (0:ℝ)..euFullPeriod p,-2*R x+2*euPairSum p e*I x-4*euCubic p e*J x)=0 at H
  rw [F,G,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
  change (∫x in (0:ℝ)..euFullPeriod p,R x)=euPairSum p e*(∫x in (0:ℝ)..euFullPeriod p,I x)-
    2*euCubic p e*(∫x in (0:ℝ)..euFullPeriod p,J x)

  linarith

#print axioms euRatio_jet
#print axioms euPeriodic_moment_relation
end AdS5CFT4.Perturbative.GKP.Lame
