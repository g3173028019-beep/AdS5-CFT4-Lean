import AdS5CFT4.Localization.DInstantonActionBound
/-! # Uncut boundary action density converges to the actual four-dimensional BPST measure
Finite-z product surfaces contain the angular multipoles as well. The
uniform domination permits integration over all four boundary coordinates
and over the entire five-sphere *before* the UV limit. -/
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DInstantonActionBoundary
open AdS5CFT4.Protected.Witten AdS5CFT4.Moduli DInstantonProduct DInstantonBoundary
open DInstantonActionFlux DInstantonActionBound
abbrev Slice:=E4×FiveSphere
abbrev μ : Measure Slice:=(volume:Measure E4).prod sphereMeasure
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))
def raw (r:ℝ) (a x:E4):=r^4/(A a x r)^4
def density (g c ρ z:ℝ) (a:E4) (ν:FiveSphere) (p:Slice):=flux g c ρ (A a p.1 ρ) (ρ*cosAngle p.2 ν) z
def measured (g c ρ:ℝ) (a:E4) (ν:FiveSphere) (f:E4→ℝ) (z:ℝ):=∫p:Slice,f p.1*density g c ρ z a ν p ∂μ
theorem bpst {r:ℝ} (R:0<r) (a x:E4):raw r a x=(π^2/6)*BPSTDictionary.density r a x:=by
  rw [BPSTDictionary.profile R];unfold raw A;field_simp [pi_ne_zero] <;>ring
theorem mass {r:ℝ} (R:0<r) (a:E4):(∫x:E4,raw r a x)=π^2/6 := by
  simp_rw [bpst R];rw [integral_const_mul,BPSTDictionary.unit_charge R,mul_one]
theorem l1 {r:ℝ} (R:0<r) (a:E4):Integrable (raw r a):=Integrable.of_integral_ne_zero ((mass R a).trans_ne (by positivity))
private theorem measurable_flux (g c ρ z:ℝ) (a:E4) (ν:FiveSphere):Measurable (density g c ρ z a ν) := by
  unfold density DInstantonActionFlux.flux H profile den A cosAngle transverseDot;fun_prop
private theorem zero_cont {g c ρ:ℝ} (G:0<g) (C:0≤c) (R:0<ρ) (a:E4) (ν:FiveSphere) (p:Slice):
    ContinuousAt (fun z ↦density g c ρ z a ν p) 0 := by
  let T:=A a p.1 ρ
  let b:=ρ*cosAngle p.2 ν
  have DK:den T b 0≠0 := by simp [den,T,A];positivity
  have d:ContinuousAt (den T b) 0:=by unfold den;fun_prop
  have cp:ContinuousAt (profile ρ T b) 0:=continuousAt_const.div (d.pow 4) (pow_ne_zero 4 DK)
  have ch:ContinuousAt (H g c ρ T b) 0:=continuousAt_const.add ((continuousAt_const.mul (continuousAt_id.pow 4)).mul cp)
  have hp:H g c ρ T b 0≠0:=(Hpos G C ..).ne'
  exact ((continuousAt_const.mul cp).div ch hp).mul
    (continuousAt_const.sub ((continuousAt_id.mul ((continuousAt_const.mul continuousAt_id).sub continuousAt_const)).div d DK))
theorem weak_uv {g c ρ K:ℝ} (G:0<g) (C:0≤c) (R:0<ρ) (a:E4) (ν:FiveSphere)
    (f:E4→ℝ) (M:Measurable f) (B:∀x,|f x|≤K):
    Tendsto (measured g c ρ a ν f) (𝓝[>] (0:ℝ)) (𝓝 (2*π^5*c/(3*g)*(∫x:E4,f x*BPSTDictionary.density ρ a x))) := by
  let k:=K*(448*c/g)
  have K0:0≤K:=(abs_nonneg _).trans (B a)
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=𝓝[>] (0:ℝ))
    (F:=fun z (p:Slice) ↦f p.1*density g c ρ z a ν p) (f:=fun p:Slice ↦f p.1*density g c ρ 0 a ν p)
    (fun p:Slice ↦k*raw ρ a p.1) (Eventually.of_forall (fun z ↦((M.comp measurable_fst).mul (measurable_flux ..)).aestronglyMeasurable)) ?_
    (((l1 R a).comp_fst sphereMeasure).const_mul k) (Eventually.of_forall (fun p ↦
      (((zero_cont G C R a ν p).tendsto.mono_left nhdsWithin_le_nhds).const_mul (f p.1))))
  · have eqn (p:Slice):f p.1*density g c ρ 0 a ν p=((4*c/g)*(π^2/6))*(f p.1*BPSTDictionary.density ρ a p.1) := by
      rw [density,at_zero];change f p.1*((4*c/g)*raw ρ a p.1)=_;rw [bpst R];ring
    have J:(∫p:Slice,f p.1*BPSTDictionary.density ρ a p.1 ∂μ)=π^3*(∫x:E4,f x*BPSTDictionary.density ρ a x) := by
      have K:=integral_fun_fst (μ:=volume) (ν:=sphereMeasure) (fun x:E4 ↦f x*BPSTDictionary.density ρ a x)
      rw [fiveSphere_area,smul_eq_mul] at K;exact K
    simp_rw [eqn] at H;rw [integral_const_mul,J] at H
    change Tendsto (fun z ↦ ∫p:Slice,f p.1*density g c ρ z a ν p ∂μ) _ _
    convert H using 2 <;>ring
  · filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (show 0<ρ/4 by positivity)).filter_mono nhdsWithin_le_nhds] with z Z L
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_mul]
    have U:=near G C R (le_of_lt Z) L.le (sq_nonneg (dist a p.1)) (cos_le p.2 ν)
    exact (mul_le_mul (B p.1) U (abs_nonneg _) K0).trans_eq (by unfold k raw A;ring)
#print axioms weak_uv
end AdS5CFT4.Localization.DInstantonActionBoundary


