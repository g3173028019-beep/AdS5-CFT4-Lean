import AdS5CFT4.Protected.ShearWittenTwoVertices
/-! # Cluster separation of the actual tensor-channel Einstein four-point diagram
Translate one scalar pair to transverse infinity without changing its internal
separation or couplings. At any finite translation the diagram is nonzero;
at infinite translation it vanishes. These two facts together rule out a
constant, purely zero-transfer contribution. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearWitten
open Real Set Filter MeasureTheory Contact ShearSlice EinsteinShear
open scoped Topology
def recenter (b:Pair) (x:Plane):Pair:={b with x:=x}
def escape (X:ℕ→Plane):Prop:=∀ u:Plane,Tendsto (fun n=>d2 u (X n)) atTop atTop
theorem horizontal_escape (b:Pair):escape (fun n=>((n:ℝ)+b.x.1,b.x.2)):=by
  intro u
  have N:Tendsto (fun n:ℕ=>(n:ℝ)+(b.x.1-u.1)) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have D:=tendsto_atTop_add_const_right atTop ((u.2-b.x.2)^2) ((tendsto_pow_atTop (α:=ℝ) (by norm_num : (2:ℕ)≠0)).comp N)
  exact D.congr (by intro n;unfold d2;dsimp;ring)
private lemma mean_upper {p w:ℝ} (hp:0≤p) (hw:0<w):
    mean 5 p w ≤ (∫ t,tag t ∂rayMeasure)/w^5:=by
  unfold mean;rw [←integral_div];apply integral_mono_ae (factorL1 hw hp _) (tag_L1.div_const _)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  change 0<t at ht
  have T:0≤tag t:=by unfold tag;positivity
  have M:0 ≤ massShift p t:=by unfold massShift;positivity
  exact div_le_div_of_nonneg_left T (pow_pos hw _) (pow_le_pow_left₀ hw.le (le_add_of_nonneg_right M) _)
lemma leg_cluster (b:Pair) {X:ℕ→Plane} (h:escape X) {r:ℝ} (hr:0<r) (u:Plane):
    Tendsto (fun n=>(recenter b (X n)).leg r u) atTop (𝓝 0):=by
  let W:=fun n=>r^2+d2 u (X n)
  have Wpos (n:ℕ):0<W n:=by unfold W d2;positivity
  have Wtop:Tendsto W atTop atTop:=tendsto_atTop_add_const_left _ _ (h u)
  have upper:Tendsto (fun n=>(∫ t,tag t ∂rayMeasure)/(W n)^5) atTop (𝓝 0):=
    ((tendsto_pow_atTop (α:=ℝ) (by norm_num : (5:ℕ)≠0)).comp Wtop).const_div_atTop _
  have S:Tendsto (fun n=>mean 5 b.p (W n)) atTop (𝓝 0):=squeeze_zero (fun n=>(mean_pos b.p_pos.le (Wpos n) _).le) (fun n=>mean_upper b.p_pos.le (Wpos n)) upper
  simpa only [mul_zero,Pair.leg,Pair.p,recenter,profile,W] using S.const_mul ((4/π)*r)
lemma wave_cluster (b:Pair) {X:ℕ→Plane} (h:escape X) {z r:ℝ} (hz:0<z) (hr:0<r) (v:Plane):
    Tendsto (fun n=>wave (recenter b (X n)) z r v) atTop (𝓝 0):=by
  have H:=tendsto_integral_of_dominated_convergence (μ:=volume) (fun u:Plane=>prop z r (u-v)*envelope b r)
    (F:=fun n u=>prop z r (u-v)*(recenter b (X n)).leg r u) (f:=fun _:Plane=>0)
    (fun n=>(waveL1 (recenter b (X n)) hz hr v).aestronglyMeasurable) ((translated_L1 hz hr v).mul_const _)
    (fun n=>ae_of_all _ (fun u=>by
      rw [Real.norm_of_nonneg (mul_nonneg (nonnegative hz hr _) ((recenter b (X n)).leg_pos hr _).le)]
      exact mul_le_mul_of_nonneg_left ((recenter b (X n)).leg_bound hr u) (nonnegative hz hr _)))
    (ae_of_all _ (fun u=>by simpa only [mul_zero] using (leg_cluster b h hr u).const_mul (prop z r (u-v))))
  simpa only [integral_zero,wave] using H
lemma plane_cluster (a b:Pair) {X:ℕ→Plane} (h:escape X) {z r:ℝ} (hz:0<z) (hr:0<r):
    Tendsto (fun n=>crossPlane a (recenter b (X n)) z r) atTop (𝓝 0):=by
  simp_rw [plane_eq a _ hz hr]
  have H:=tendsto_integral_of_dominated_convergence (μ:=volume) (fun v:Plane=>a.leg z v*(green z r*envelope b r))
    (F:=fun n v=>a.leg z v*wave (recenter b (X n)) z r v) (f:=fun _:Plane=>0)
    (fun n=>(wave_pair_L1 a (recenter b (X n)) hz hr).aestronglyMeasurable) ((a.leg_L1 hz).mul_const _)
    (fun n=>ae_of_all _ (fun v=>by
      rw [Real.norm_of_nonneg (mul_nonneg (a.leg_pos hz v).le (wave_pos (recenter b (X n)) hz hr v).le)]
      exact mul_le_mul_of_nonneg_left (wave_bound (recenter b (X n)) hz hr v) (a.leg_pos hz v).le))
    (ae_of_all _ (fun v=>by simpa only [mul_zero] using (wave_cluster b h hz hr v).const_mul (a.leg z v)))
  simpa only [integral_zero,wave] using H
theorem cluster (a b:Pair) {X:ℕ→Plane} (h:escape X):
    Tendsto (fun n=>physical a (recenter b (X n))) atTop (𝓝 0):=by
  let B:=fun Z:ℝ×ℝ=>(1/π)*(shapeZ a.p Z.1*(Z.2^2*shapeZ b.p Z.2))
  have H:=tendsto_integral_of_dominated_convergence (μ:=radial) B
    (F:=fun n (Z:ℝ×ℝ)=>crossPlane a (recenter b (X n)) Z.1 Z.2) (f:=fun _:ℝ×ℝ=>0)
    (fun n=>(radialL1 a (recenter b (X n))).aestronglyMeasurable) (((shapeL1 a.p_pos).1.mul_prod (shapeL1 b.p_pos).2).const_mul (1/π))
    (fun n=>positive_radii.mono (fun Z hZ=>by
      rw [Real.norm_of_nonneg (nonvanishing_vertex a (recenter b (X n)) hZ.1 hZ.2).le]
      exact radial_envelope a (recenter b (X n)) hZ.1 hZ.2))
    (positive_radii.mono (fun Z hZ=>plane_cluster a b h hZ.1 hZ.2))
  simp only [integral_zero] at H;simp_rw [actual_vertices_eq];simpa only [mul_zero,recenter,reduced] using H.const_mul (V a.a a.b*V b.a b.b)
theorem different_separations (a b:Pair):∃ n:ℕ,physical a (recenter b ((n:ℝ)+b.x.1,b.x.2))≠physical a b:=by
  by_contra! h
  have H:=cluster a b (horizontal_escape b)
  simp_rw [h] at H
  exact physical_nonzero a b (tendsto_nhds_unique tendsto_const_nhds H)
end AdS5CFT4.Protected.Witten.ShearWitten
#print axioms AdS5CFT4.Protected.Witten.ShearWitten.cluster
#print axioms AdS5CFT4.Protected.Witten.ShearWitten.different_separations
