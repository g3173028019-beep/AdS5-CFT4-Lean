import AdS5CFT4.Gauge.ShearSpectralCausal
import AdS5CFT4.Gauge.ShearEuclActualHighQ
import AdS5CFT4.Gauge.ShearRealGlobal
import AdS5CFT4.Gauge.ShearSpectralOPE
/-! Physical shear sum rule, with the precise remaining causal input.
The positive-real-frequency thermal spectral density and the regular
Euclidean thermal shift are both independent actual radial solutions.
The vacuum subtraction is the genuine independent K₂ answer. The
one still external statement is that these two radial solutions are
the Fourier/Laplace transforms of the same causal non-contact L¹ kernel
with finite first absolute time moment. No spectral sum is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral
open Real Filter Set MeasureTheory
open scoped Topology
def trueSpectralExcess (L H G Ω:ℝ):ℝ:=
  if p:0<Ω*L^2/H then
    RealFrequency.spectralPrefactor L H G*(Ω*L^2/H)/‖(RealFrequency.scattering (Ω*L^2/H) p).a‖^2-L^3*Ω^4/(128*G)
  else 0
def staticStress (L H G:ℝ):ℝ:=-(deriv (deriv (OPE.geom (Moduli.Black.pressure L H G))) 0)
def trueEuclideanThermal (L H G Q:ℝ):ℝ:=
  if 0<Q then staticStress L H G+
    Moduli.Black.pressure L H G*(-limUnder (𝓝[>] (0:ℝ)) (Euclidean.equalCutoff (horizonQ L H Q)))
  else staticStress L H G
theorem physical_static (L H G:ℝ):trueEuclideanThermal L H G 0=Moduli.Black.pressure L H G:=by
  simp [trueEuclideanThermal,staticStress,OPE.static_contact]
theorem true_euclidean_high_Q {L H G:ℝ} (l:0<L) (h:0<H):
    Tendsto (trueEuclideanThermal L H G) atTop (𝓝 (11*Moduli.Black.pressure L H G/5)):=by
  have c:0<L^2/H:=by positivity
  have R:Tendsto (horizonQ L H) atTop atTop:=by
    have A:=tendsto_id.const_mul_atTop c
    apply A.congr;intro Q;unfold horizonQ;simp only [id_eq];ring
  have T:=(Euclidean.actual_same_cutoff_high_Q.comp R).const_mul (Moduli.Black.pressure L H G)
  have E:=T.const_add (staticStress L H G)
  have p:staticStress L H G+Moduli.Black.pressure L H G*(6/5)=11*Moduli.Black.pressure L H G/5:=by unfold staticStress;rw [OPE.static_contact];ring
  rw [p] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with Q q;unfold trueEuclideanThermal;rw [if_pos q];rfl
def trueAbel (L H G a:ℝ):ℝ:=2/π*∫ω in Ioi (0:ℝ),Causal.damp a ω*trueSpectralExcess L H G ω/ω
theorem physical_abel_sum {L H G:ℝ} (l:0<L) (h:0<H)
    {k:ℝ→ℝ} (K:Causal.Kernel k) {c:ℝ}
    (euclidean:∀Q≥0,Causal.eucl k c Q=trueEuclideanThermal L H G Q)
    (spectral:∀Ω>0,Causal.rho k Ω=trueSpectralExcess L H G Ω):
    Tendsto (fun q=>trueAbel L H G (1/q)) atTop (𝓝 ((2/5:ℝ)*Moduli.Black.energy L H G)):=by
  have t:=true_euclidean_high_Q (G:=G) l h
  have S:=(Causal.laplace_infty K c).1
  have S':Tendsto (trueEuclideanThermal L H G) atTop (𝓝 c):=by
    apply S.congr';filter_upwards [eventually_ge_atTop (0:ℝ)] with Q q;exact euclidean Q q
  have e:=tendsto_nhds_unique S' t
  have E:=euclidean 0 le_rfl
  rw [(Causal.laplace_infty K c).2,physical_static,e] at E
  have Z:-(∫t,k t ∂Causal.μ)=(2/5:ℝ)*Moduli.Black.energy L H G:=by
    calc _=6*Moduli.Black.pressure L H G/5:=by linarith
      _=_:=by unfold Moduli.Black.energy Moduli.Black.pressure;ring
  have B:=Causal.abel_limit K;rw [Z] at B
  apply B.congr'
  filter_upwards with q
  unfold trueAbel
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω p
  unfold Causal.damped;rw [spectral ω p]
#print axioms true_euclidean_high_Q
#print axioms physical_abel_sum
end AdS5CFT4.Gauge.ShearSpectral

