import AdS5CFT4.Localization.DInstantonActionBoundary
/-! # The second end of the ten-dimensional product chart does not carry action
Use the true integrated finite-z BPS surface flux and an explicit
O((ρ/z)⁴) bound. The plane integration is over all x from the start. -/
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DInstantonActionIR
open AdS5CFT4.Protected.Witten AdS5CFT4.Moduli DInstantonProduct DInstantonBPS
open DInstantonActionFlux DInstantonActionBound DInstantonActionBoundary
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))
def actualSlice (g c ρ:ℝ) (a:E4) (ν:FiveSphere) (f:E4→ℝ) (z:ℝ):=
  ∫p:Slice,f p.1*(deriv (fun w ↦field (point a ρ ν) g c (point p.1 w p.2)) z/
    (z^3*field (point a ρ ν) g c (point p.1 z p.2))) ∂μ
theorem regular {g c ρ z:ℝ} (R:0<ρ) (Z:0<z) (ne:z≠ρ) (a:E4) (ν:FiveSphere) (f:E4→ℝ):
    actualSlice g c ρ a ν f z=measured g c ρ a ν f z := by
  unfold actualSlice measured;apply integral_congr_ae;filter_upwards with p
  have U:cosAngle p.2 ν≤1:=(abs_le.mp (cos_le ..)).2
  have Q:0<den (A a p.1 ρ) (ρ*cosAngle p.2 ν) z:=by
    unfold den A
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne),sq_nonneg (dist a p.1),
      mul_nonneg (mul_nonneg R.le Z.le) (sub_nonneg.mpr U)]
  rw [DInstantonActionFlux.actual _ _ _ _ _ _ _ _ Z.ne' Q.ne'];rfl
theorem estimate {g c ρ z K:ℝ} (G:0<g) (C:0≤c) (R:0<ρ) (Z:4*ρ≤z) (a:E4) (ν:FiveSphere)
    (f:E4→ℝ) (B:∀ x,|f x|≤K) :
    |actualSlice g c ρ a ν f z|≤(K*(448*c/g))*(π^5/6)*(ρ/z)^4 := by
  have zp:0<z:=by linarith
  let k:=K*(448*c/g)*(ρ/z)^4
  have K0:0≤K:=(abs_nonneg _).trans (B a)
  have U (p:Slice):|f p.1*density g c ρ z a ν p|≤k*raw z a p.1 := by
    rw [abs_mul]
    have F:=far G C R Z (sq_nonneg (dist a p.1)) (cos_le p.2 ν)
    exact (mul_le_mul (B p.1) F (abs_nonneg _) K0).trans_eq (by
      unfold k raw A;field_simp [zp.ne'] <;>ring)
  have M:=integral_mono_of_nonneg (μ:=μ) (Eventually.of_forall (fun p ↦abs_nonneg (f p.1*density g c ρ z a ν p)))
      (((l1 zp a).comp_fst sphereMeasure).const_mul k) (Eventually.of_forall U)
  have L:(∫p:Slice,raw z a p.1 ∂μ)=π^3*(π^2/6):=by
    have J:=integral_fun_fst (μ:=volume) (ν:=sphereMeasure) (raw z a)
    rw [fiveSphere_area,smul_eq_mul,mass zp] at J;exact J
  rw [integral_const_mul,L] at M
  rw [regular R zp (by linarith)];unfold measured
  exact (abs_integral_le_integral_abs (μ:=μ)).trans (M.trans_eq (by unfold k;ring))
theorem infinity {g c ρ K:ℝ} (G:0<g) (C:0≤c) (R:0<ρ) (a:E4) (ν:FiveSphere) (f:E4→ℝ) (B:∀x,|f x|≤K):
    Tendsto (actualSlice g c ρ a ν f) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have T:Tendsto (fun z:ℝ ↦ρ/z) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero' (Eventually.of_forall (fun z ↦abs_nonneg _)) ?_
    (by simpa using (T.pow 4).const_mul ((K*(448*c/g))*(π^5/6)))
  filter_upwards [eventually_ge_atTop (4*ρ)] with z Z;exact estimate G C R Z a ν f B
theorem boundary {g c ρ K:ℝ} (G:0<g) (C:0≤c) (R:0<ρ) (a:E4) (ν:FiveSphere)
    (f:E4→ℝ) (M:Measurable f) (B:∀x,|f x|≤K):
    Tendsto (actualSlice g c ρ a ν f) (𝓝[>] 0) (𝓝 (2*π^5*c/(3*g)*(∫x:E4,f x*BPSTDictionary.density ρ a x))) := by
  apply (weak_uv G C R a ν f M B).congr'
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds R).filter_mono nhdsWithin_le_nhds] with z h ne
  exact (regular R h (ne_of_lt ne) a ν f).symm
#print axioms infinity
#print axioms boundary
end AdS5CFT4.Localization.DInstantonActionIR
