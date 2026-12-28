import AdS5CFT4.Moduli.LLMFluxRingIntegral
import AdS5CFT4.Moduli.D3GlobalProfile

/-! Physical magnetic D3 period of a *connected* black annulus. The
tilded three-sphere collapses at both ends as y goes to zero. The
normalization 4/gₛ is the IIB five-form convention matched to the
separate D3 flux, not a derivation of flux quantization from geometry. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux
open Real Filter MeasureTheory Set
open scoped Topology
def fivePeriod(gs a b y:ℝ):ℝ:=(4/gs)*(∫_:ℝ in 0..2*π,(1:ℝ))*
  Global.area3.real univ*(∫r in a..b,magneticPolar a b y r)
def annularArea(a b:ℝ):ℝ:=∫_:ℂ in annulus a b,(1:ℝ)
theorem true_area {a b:ℝ}(ha:0≤a)(ab:a≤b):annularArea a b=π*(b^2-a^2):=by
  have h:=annulus_radial (fun _↦(1:ℝ)) ha ab
  change annularArea a b=_ at h
  simp only [mul_one,integral_id] at h;rw [h];ring

theorem measured_period {a b:ℝ}(ha:0<a)(ab:a<b)(gs:ℝ):
    Tendsto (fivePeriod gs a b) (𝓝[>] 0) (𝓝 ((4*π^2/gs)*annularArea a b)) ∧
    Tendsto (fun y↦sphereMinus y (ringZ a b a y)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y↦sphereMinus y (ringZ a b b y)) (𝓝[>] 0) (𝓝 0):=by
  obtain ⟨⟨z1,v1⟩,⟨z2,v2⟩⟩:=edges ha ab
  refine ⟨?_,(edge_gauge z1 v1).2,(edge_gauge z2 v2).2⟩
  unfold fivePeriod;rw [Global.unit3_area,true_area ha.le ab.le]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  convert (magnetic_annulus_limit ha ab).const_mul (4/gs*(2*π)*(2*π^2)) using 1
  congr 1;ring

theorem ring_matches_independent_d3 {a b r:ℝ}(ha:0<a)(ab:a<b)(hr:0<r)(gs h:ℝ):
    Tendsto (fivePeriod gs a b) (𝓝[>] 0) (𝓝 (magneticFiveFlux gs h (b^2-a^2) r)):=by
  rw [integrated_five_flux gs h _ hr]
  have lim:=(measured_period ha ab gs).1
  rw [true_area ha.le ab.le] at lim;convert lim using 2;ring

theorem period_quantization_iff {a b gs:ℝ}(ha:0<a)(ab:a<b)(hg:0<gs)(α:ℝ)(N:ℕ):
    Tendsto (fivePeriod gs a b) (𝓝[>] 0) (𝓝 ((2*π)^4*α^2*N)) ↔
    annularArea a b=2*π*(2*π*gs*α^2)*N:=by
  have h:=(measured_period ha ab gs).1
  have unit: (4*π^2/gs)*(2*π*(2*π*gs*α^2)*N)=(2*π)^4*α^2*N:=by field_simp;ring
  constructor
  · intro z;have q:=tendsto_nhds_unique h z
    rw [←unit] at q;exact mul_left_cancel₀ (by positivity) q
  · intro z;simpa only [z,unit] using h

theorem physical_level_band {gs α:ℝ}(hg:0<gs)(hs:0<α){K N:ℕ}(hk:0<K)(hn:0<N):
    let δ:=2*π*gs*α^2
    Tendsto (fivePeriod gs (edge δ K) (edge δ (K+N))) (𝓝[>] 0) (𝓝 ((2*π)^4*α^2*N)):=by
  let δ:=2*π*gs*α^2
  have hd:0<δ:=by unfold δ;positivity
  have lo:0<edge δ K:=by unfold edge;positivity
  have gap:edge δ K<edge δ (K+N):=by unfold edge;apply Real.sqrt_lt_sqrt (by positivity);gcongr;omega
  apply (period_quantization_iff lo gap hg α N).mpr
  rw [true_area lo.le gap.le,edge_sq hd,edge_sq hd];push_cast;dsimp [δ];ring
#print axioms measured_period
#print axioms ring_matches_independent_d3
#print axioms physical_level_band
end AdS5CFT4.Moduli.LLM.Flux
