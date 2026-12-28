import AdS5CFT4.Gauge.CoulombDiskBrokenKinetic
import AdS5CFT4.Gauge.CoulombDiskJostSpectral
/-! Actual original coordinate Proca density for homogeneous
transverse polarization. The mass comes from the earlier measured
DT term, with the original covariant Maxwell divergence. At this
linearized polarization the gauge-CoulombDiskJost.phase scalar equation has no
y derivative and no background F; general longitudinal mixing
and metric/scalar fluctuations are not being reconstructed. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskBroken
open Complex Real Matrix Set Filter
open AdS5CFT4.Moduli.RGWall.Disk.CB (k kpos xc)
open AdS5CFT4.Gauge.CoulombDiskCurrent
open AdS5CFT4.Gauge.CoulombDiskJost
open scoped Topology ComplexConjugate
def massDensity(S K m Q:ℝ→ℝ)(ω:ℝ)(x:CoulombDiskCurrent.Point)(j:CoulombDiskCurrent.Ix):ℝ:=
    volume S x*K (x 0)*m (x 0)*(∑i:CoulombDiskCurrent.Ix,(metric S x)⁻¹ j i*potential Q ω x i)
theorem actual_mass_density {S K m Q:ℝ→ℝ}{x:CoulombDiskCurrent.Point}(hp:0<S (x 0))(ω:ℝ)(j:CoulombDiskCurrent.Ix):
    massDensity S K m Q ω x j=if j=2 then S (x 0)^3*K (x 0)*m (x 0)*Q (x 0)*Real.cos (ω*x 1) else 0:=by
  unfold massDensity
  rw [true_volume hp,true_inverse hp]
  fin_cases j <;>norm_num [Fin.sum_univ_succ,Matrix.diagonal_apply,CoulombDiskCurrent.sign,potential,profile] <;>
    field_simp [hp.ne'] <;>ring
def procaEquation(S K m Q:ℝ→ℝ)(ω:ℝ)(x:CoulombDiskCurrent.Point)(j:CoulombDiskCurrent.Ix):ℝ:=
    equation S K Q ω x j-massDensity S K m Q ω x j
theorem actual_original_proca {L a:ℝ}(hl:0<L)(ha:0<a){x:CoulombDiskCurrent.Point}(hz:0<x 0)
    {Q P:ℝ→ℝ}(dQ:∀z,HasDerivAt Q (P z) z){p2:ℝ}(dP:HasDerivAt P p2 (x 0))(ω:ℝ)(j:CoulombDiskCurrent.Ix):
    procaEquation (radialScale L a) (fun z=>kinetic (xc L a z)) (fun z=>massSq L (xc L a z)) Q ω x j=
      if j=2 then W L a (-1) (x 0)*(p2+logW1 L a (-1) (x 0)*P (x 0)+
      (ω^2-radialScale L a (x 0)^2*massSq L (xc L a (x 0)))*Q (x 0))*Real.cos (ω*x 1) else 0:=by
  have H(z:ℝ):0<radialScale L a z:=by unfold radialScale;positivity
  unfold procaEquation
  rw [actual_equation H (actual_normal_weight L a) dQ dP (actual_W hl ha hz (-1)),
      actual_mass_density (H _) ω]
  split_ifs
  · rw [←actual_normal_weight]
    ring
  · ring
theorem actual_Jost_proca {L a z ω:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(p:ℝ)(M:ω^2=k L a^2*(1+4*p^2)):
    physicalDD L a (-1) p z+(logW1 L a (-1) z:ℂ)*CoulombDiskJost.physicalD L a (-1) p z+
      ((ω^2-radialScale L a z^2*massSq L (xc L a z):ℝ):ℂ)*physicalJost L a (-1) p z=0:=by
  have S:=actual_same_total_potential hl ha hz
  have E:=actual_jost_original_sch hl ha hz p M
  rw [←S] at E
  unfold schV at E
  push_cast at E
  unfold physicalDD CoulombDiskJost.physicalD physicalJost
  push_cast
  linear_combination (rescale L a (-1) z:ℂ)*E
theorem actual_mixed_compact_weight {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    weightCompact L a (-1) z=4*k L a*L*Real.exp (-2*k L a*z)*Real.cosh (k L a*z)^2:=by
  have P:0<Real.sinh (k L a*z):=Real.sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)
  have C:0<Real.cosh (k L a*z):=Real.cosh_pos _
  have E:= (actual_compact_weights hl ha hz).1
  unfold weightCompact at E ⊢
  rw [actual_weight hl ha hz,(explicit_weights hl ha hz).1] at *
  calc
    _=((a/L)/(Real.sinh (k L a*z)*Real.cosh (k L a*z))*
      (1-compactCoord (k L a) z))*Real.cosh (k L a*z)^2:=by
      field_simp [P.ne',C.ne'] <;>ring
    _=_:=by rw [E]
theorem actual_mixed_UV {L a p:ℝ}(hl:0<L)(ha:0<a)(pp:0<p):
    Tendsto (physicalJost L a (-1) p) (𝓝[>] (0:ℝ)) (𝓝 (sourceAmp L a p)):=by
  have D: Tendsto (weightCompact L a (-1)) (𝓝[>] (0:ℝ)) (𝓝 (4*k L a*L)):=by
    have C:ContinuousAt (fun z:ℝ=>4*k L a*L*Real.exp (-2*k L a*z)*Real.cosh (k L a*z)^2) 0:=by fun_prop
    have J:=C.tendsto.mono_left (nhdsWithin_le_nhds :𝓝[>] (0:ℝ)≤𝓝 0)
    simp at J
    apply J.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [neg_mul] using (actual_mixed_compact_weight hl ha hz).symm
  have A:=actual_gauss_Abel pp |>.comp (actual_compact_UV (kpos hl ha))
  have Q:ContinuousAt (CoulombDiskJost.phase (k L a) p) 0:=by unfold CoulombDiskJost.phase;fun_prop
  have B:=Q.tendsto.mono_left (nhdsWithin_le_nhds :𝓝[>] (0:ℝ)≤𝓝 0)
  have E:CoulombDiskJost.phase (k L a) p 0=1:=by simp [CoulombDiskJost.phase]
  rw [E] at B
  have F:=Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp D)
  have V:((Real.sqrt (4*k L a*L):ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity [kpos hl ha])).ne'
  have J:=(B.mul A).div F V
  simp only [one_mul] at J
  have C:Tendsto (fun z=>CoulombDiskJost.phase (k L a) p z*H p (compactCoord (k L a) z)/
              (Real.sqrt (weightCompact L a (-1) z):ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (sourceAmp L a p)):=J.congr (fun _=>rfl)
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (actual_source_factor hl ha hz (-1) p).symm
theorem actual_unit_mixed_UV {L a p:ℝ}(hl:0<L)(ha:0<a)(pp:0<p):
    Tendsto (normalizedMode L a (-1) p) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have E:sourceAmp L a p/sourceAmp L a p=1:=div_self (actual_source_norm hl ha pp).2
  rw [←E]
  exact (actual_mixed_UV hl ha pp).div_const _
#print axioms actual_original_proca
#print axioms actual_Jost_proca
#print axioms actual_unit_mixed_UV
end AdS5CFT4.Gauge.CoulombDiskBroken
