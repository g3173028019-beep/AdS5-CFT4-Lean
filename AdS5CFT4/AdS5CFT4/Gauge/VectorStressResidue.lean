import AdS5CFT4.Gauge.VectorBoundaryStress
import AdS5CFT4.Gauge.VectorSourcePole
import AdS5CFT4.Gauge.HotShearViscosity

/-! # Kubo viscosity in the residue of the independent momentum-diffusion pole

For a time-space boundary metric source a_v=1, a_x=0, its electric source
is k. The dimensionless Einstein electric coefficient is j=k²H²/L. The
normalizable Brown–York T^vy is the radial charge divided by 16πG. After
changing λ=sL²/H back to s, the pole weight per k² tends to the independently
computed tensor-channel Kubo viscosity. Local regular contact terms do not
alter this residue. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorStress
open Set Filter Real VectorShear VectorSource HotShear
open scoped Topology

def unitMetricJ (L H k : ℝ) := k^2*H^2/L
def physicalS (L H k : ℝ) := H/L^2*VectorSource.star (momentum2 L H k)
def momentumTransfer (L H G k s : ℝ) := unitMetricJ L H k/(16*π*G)*response (s*L^2/H) (momentum2 L H k)
def momentumWeight (L H G k : ℝ) := unitMetricJ L H k/(16*π*G)*(H/L^2)*residue (VectorSource.star (momentum2 L H k)) (momentum2 L H k)

theorem metric_unit (L H k : ℝ) (hH : H≠0) (hL : L≠0) : k*(0+k*1)=(L/H^2)*unitMetricJ L H k := by
  unfold unitMetricJ;field_simp;ring

theorem source_pole_in_physical_units {L H G : ℝ} (hL : 0<L) (hH : 0<H) : ∀ᶠ k : ℝ in 𝓝 0,
    Tendsto (fun s=>(s-physicalS L H k)*momentumTransfer L H G k s)
      (𝓝[≠] (physicalS L H k)) (𝓝 (momentumWeight L H G k)) := by
  have cp : Continuous (momentum2 L H) := by unfold momentum2;fun_prop
  have mp : Tendsto (momentum2 L H) (𝓝 0) (𝓝 0) := by simpa [momentum2] using cp.tendsto 0
  filter_upwards [mp.eventually actual_diffusion_pole] with k h
  let p:=momentum2 L H k
  have d : physicalS L H k*L^2/H=VectorSource.star p := by unfold physicalS; dsimp [p]; field_simp
  have loc : Tendsto (fun s : ℝ=>s*L^2/H) (𝓝[≠] (physicalS L H k)) (𝓝[≠] (VectorSource.star p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [←d];exact (continuous_id.mul_const (L^2)).continuousAt.continuousWithinAt.tendsto.div_const H
    · filter_upwards [self_mem_nhdsWithin] with s hs;change s≠physicalS L H k at hs
      change s*L^2/H≠VectorSource.star p;rw [←d];intro e;apply hs;field_simp [hL.ne',hH.ne'] at e;exact e
  have lim := (h.2.2.2.comp loc).const_mul (unitMetricJ L H k/(16*π*G)*(H/L^2))
  apply lim.congr';filter_upwards with s
  change (unitMetricJ L H k/(16*π*G)*(H/L^2))*((s*L^2/H-VectorSource.star p)*response (s*L^2/H) p)=_
  unfold momentumTransfer; rw [←d];field_simp [hL.ne',hH.ne'];ring

theorem residue_over_k2_is_Kubo {L H G : ℝ} (hL : 0<L) (hH : 0<H) (hG : 0<G) :
    Tendsto (fun k=>momentumWeight L H G k/k^2) (𝓝[≠] 0) (𝓝 (viscosity L H G)) := by
  have cp : Continuous (momentum2 L H) := by unfold momentum2;fun_prop
  have mp : Tendsto (momentum2 L H) (𝓝[≠] 0) (𝓝 0) := by
    simpa [momentum2] using (cp.tendsto 0).mono_left nhdsWithin_le_nhds
  have t := (residue_at_zero_momentum.comp mp).const_mul (area L H/(16*π*G))
  rw [viscosity_value hL hH hG];rw [mul_one] at t;apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk;change k≠0 at hk
  change (area L H/(16*π*G))*residue (VectorSource.star (momentum2 L H k)) (momentum2 L H k)=_
  unfold momentumWeight unitMetricJ area;field_simp [hk,hL.ne',hH.ne',hG.ne',pi_ne_zero] <;> ring

/-- Any differentiable counterterm is in particular continuous, and cannot
manufacture or erase a pole. This allows changes of local contact scheme. -/
theorem contact_invariant {g h : ℂ→ℂ} {a R : ℂ} (pole : Tendsto (fun s=>(s-a)*g s) (𝓝[≠] a) (𝓝 R))
    (hc : ContinuousAt h a) : Tendsto (fun s=>(s-a)*(g s+h s)) (𝓝[≠] a) (𝓝 R) := by
  have t := ((tendsto_id.mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds (x:=a))).mul
    (hc.continuousWithinAt (s:={a}ᶜ)).tendsto
  simpa [mul_add] using pole.add t

#print axioms source_pole_in_physical_units
#print axioms residue_over_k2_is_Kubo
end AdS5CFT4.Gauge.VectorStress
