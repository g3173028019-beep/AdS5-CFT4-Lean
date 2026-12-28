import AdS5CFT4.Gauge.TensorZeroMatch
/-! Original globally glued static canonical field. Both matched
components have common actual seam values, and the checked vector
derivative-join theorem supplies the equation at the seam. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open scoped Topology
def zeroUVChart {k:ℝ} {B:Band} (M:ZeroMatch k B) (s:ℝ):UP:=zeroBoundary M (s/B.a)
def zeroHorChart (k:ℝ) (B:Band) (s:ℝ):UP:=zeroHorPair k B ((s-B.a)/width B)
theorem zeroUVChart_d {k:ℝ} {B:Band} (M:ZeroMatch k B) {s:ℝ} (q:s∈Ioo (0:ℝ) B.a):
    HasDerivAt (zeroUVChart M) (canonicalRow 0 k s (zeroUVChart M s)) s:=by
  have a:0<B.a:=band_a_pos B
  have U:s/B.a∈Ioo (0:ℝ) 1:=⟨div_pos q.1 a,(div_lt_one a).mpr q.2⟩
  have tD:HasDerivAt (fun x:ℝ=>x/B.a) (1/B.a) s:=by simpa using (hasDerivAt_id' s).div_const B.a
  have D:HasDerivAt (zeroUVChart M) _ s:=(zeroBoundary_row M (s/B.a) U).scomp_of_eq s tD (by rfl)
  apply D.congr_deriv
  have r:us B (s/B.a)=s:=by unfold us;field_simp [a.ne']
  change (1/B.a:ℝ)•uvVectorK 0 k B (s/B.a) (zeroBoundary M (s/B.a))=canonicalRow 0 k s (zeroBoundary M (s/B.a))
  unfold uvVectorK canonicalRow;rw [r]
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,Complex.real_smul] <;>push_cast <;>field_simp [ofReal_ne_zero.mpr a.ne'] <;>ring
theorem zeroHorChart_d (k:ℝ) (B:Band) (p:‖zeroTensorOp k B‖<1) {s:ℝ} (q:s∈Ioo B.a 1):
    HasDerivAt (zeroHorChart k B) (canonicalRow 0 k s (zeroHorChart k B s)) s:=by
  have w:0<width B:=width_pos B
  have T:(s-B.a)/width B∈Ioo (0:ℝ) 1:=⟨div_pos (sub_pos.mpr q.1) w,(div_lt_one w).mpr (by unfold width;linarith [q.2])⟩
  have td:HasDerivAt (fun x:ℝ=>(x-B.a)/width B) (1/width B) s:=by
    simpa using ((hasDerivAt_id' s).sub_const B.a).div_const (width B)
  have D:HasDerivAt (zeroHorChart k B) _ s:=(zeroPair_d k B p T).scomp_of_eq s td (by rfl)
  apply D.congr_deriv
  change (1/width B:ℝ)•((width B:ℝ)•canonicalRow 0 k (rad B ((s-B.a)/width B)) (zeroHorPair k B ((s-B.a)/width B)))=_
  rw [horCoord_rad (show s∈Ico B.a 1 from ⟨q.1.le,q.2⟩),smul_smul,one_div_mul_cancel w.ne',one_smul];rfl
theorem zeroUVChart_cont {k:ℝ} {B:Band} (M:ZeroMatch k B) {s:ℝ} (p:0<s):
    ContinuousAt (zeroUVChart M) s:=by
  have R:ContinuousAt (fun x:ℝ=>x/B.a) s:=(continuous_id.div_const _).continuousAt
  have C:ContinuousAt (zeroBoundary M) (s/B.a):=zeroBoundary_cont M (div_pos p (band_a_pos B))
  unfold zeroUVChart
  exact C.comp' (f:=fun x:ℝ=>x/B.a) (x:=s) R
theorem zeroHorChart_cont (k:ℝ) (B:Band):ContinuousOn (zeroHorChart k B) (Ico B.a 1):=by
  have D:Continuous (fun x:ℝ=>(x-B.a)/width B):=(continuous_id.sub continuous_const).div_const _
  exact ((zeroHorPair_cont k B).mono Ico_subset_Icc_self).comp D.continuousOn (fun _ ht=>horCoord ht)
theorem zeroMeet {k:ℝ} {B:Band} (M:ZeroMatch k B):zeroUVChart M B.a=zeroHorChart k B B.a:=by
  unfold zeroUVChart zeroHorChart;rw [div_self (band_a_pos B).ne',sub_self,zero_div];exact M.matching
def zeroGlobal {k:ℝ} {B:Band} (M:ZeroMatch k B) (s:ℝ):UP:=
  if s≤B.a then zeroUVChart M s else zeroHorChart k B s
theorem zeroGlobal_cont {k:ℝ} {B:Band} (M:ZeroMatch k B):ContinuousOn (zeroGlobal M) exterior:=by
  change ContinuousOn ((Iic B.a).piecewise (zeroUVChart M) (zeroHorChart k B)) exterior
  apply ContinuousOn.piecewise
  · intro s hs;have e:s=B.a:=frontier_Iic_subset B.a hs.2;subst s;exact zeroMeet M
  · intro s hs;exact (zeroUVChart_cont M hs.1.1).continuousWithinAt
  · apply (zeroHorChart_cont k B).mono
    intro s hs
    have ge:s∈Ici B.a:=by simpa only [compl_Iic,closure_Ioi] using hs.2
    exact ⟨ge,hs.1.2⟩
theorem zeroGlobal_row {k:ℝ} {B:Band} (M:ZeroMatch k B):Solves 0 k (zeroGlobal M):=by
  have C:=zeroGlobal_cont M
  have G:=kPhysical_cont (q:=(0:ℂ)) (k:=k) C
  have hm:B.a∈exterior:=⟨band_a_pos _,B.ahi⟩
  apply derivative_join hm C G
  · intro s hs
    have e:zeroGlobal M s=zeroUVChart M s:=if_pos hs.2.le
    change HasDerivAt (zeroGlobal M) (canonicalRow 0 k s (zeroGlobal M s)) s
    rw [e];apply (zeroUVChart_d M hs).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs.2] with t ht;exact if_pos ht.le
  · intro s hs
    have e:zeroGlobal M s=zeroHorChart k B s:=if_neg hs.1.not_ge
    change HasDerivAt (zeroGlobal M) (canonicalRow 0 k s (zeroGlobal M s)) s
    rw [e];apply (zeroHorChart_d k B M.contract hs).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs.1] with t ht;exact if_neg (not_le.mpr ht)
theorem zeroGlobal_source {k:ℝ} {B:Band} (M:ZeroMatch k B):
    Tendsto (fun s=>(zeroGlobal M s).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  apply ((zeroBoundary_source M).comp (uv_ratio_filter B)).congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos B))] with s p
  unfold zeroGlobal;rw [if_pos p.le];rfl
theorem zeroGlobal_horizon {k:ℝ} {B:Band} (M:ZeroMatch k B):
    Tendsto (zeroGlobal M) (𝓝[<] (1:ℝ)) (𝓝 (1,0)):=by
  have H:=((zeroHorPair_cont k B) 1 (by norm_num)).tendsto
  rw [zeroHorPair_tip k B M.contract] at H
  apply (H.comp (Euclidean.coord_horizon_within B)).congr'
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s p
  unfold zeroGlobal;rw [if_neg p.not_ge];rfl
#print axioms zeroGlobal_row
#print axioms zeroGlobal_horizon
end AdS5CFT4.Gauge.TensorMomentum.Static
