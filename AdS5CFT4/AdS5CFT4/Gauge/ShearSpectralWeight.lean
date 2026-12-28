import AdS5CFT4.Gauge.ShearSpectralInverse
/-! # Global and pointwise-controlled finite-temperature perturbation
q=Qz_h is the large physical Euclidean frequency in horizon units.
The uniform control is by x on the *entire* optical half line. It
covers the region x≈q and the actual horizon, not just fixed x. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral
open Set Filter Real
open scoped Topology
theorem ratio_limits :
    Tendsto (fun s=>s/T s) (𝓝[>] 0) (𝓝 1) ∧ Tendsto k (𝓝[>] 0) (𝓝 (3/5)):=by
  have s:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have nei:∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo (0:ℝ) 1:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with t hp hi;exact ⟨hp,hi⟩
  have u:Tendsto (fun t:ℝ=>1/(5*black t)) (𝓝[>] 0) (𝓝 (1/5)):=by
    have c:ContinuousAt (fun t:ℝ=>1/(5*black t)) 0:=by unfold black;fun_prop (disch:=norm_num)
    simpa [black] using c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have a:Tendsto (fun t:ℝ=>(T t-t)/t^5) (𝓝[>] 0) (𝓝 (1/5)):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    · filter_upwards [nei] with t h;exact (le_div_iff₀ (pow_pos h.1 _)).mpr (by convert (deviation h).1 using 1 <;>ring)
    · filter_upwards [nei] with t h;apply (div_le_iff₀ (pow_pos h.1 _)).mpr;convert (deviation h).2 using 1 <;>ring
  have r:Tendsto (fun t:ℝ=>1+t^4*((T t-t)/t^5)) (𝓝[>] 0) (𝓝 1):=by simpa using (((s.pow 4).mul a).const_add 1)
  have v:Tendsto (fun t:ℝ=>t/T t) (𝓝[>] 0) (𝓝 1):=by
    have v:=r.inv₀ one_ne_zero;rw [inv_one] at v;apply v.congr'
    filter_upwards [nei] with t h;field_simp [h.1.ne',(h.1.trans_le (T_ge h)).ne'];ring
  refine ⟨v,?_⟩
  have v2:=v.pow 2
  have q:=(a.mul v2).mul ((v.const_add 1).add v2)
  norm_num at q;apply q.congr';filter_upwards [nei] with t h;exact (factors h).symm
def w0 (x:ℝ):=1/x^3
def wt (q x:ℝ):=1/(y q x)^3
def Z (q x:ℝ):=q^4*(wt q x-w0 x)
def lowerW (q x:ℝ):=Z q x*(w0 x/wt q x)
theorem profiles {q x:ℝ} (hq:0<q) (hx:0<x):let s:=σ (x/q)
    Z q x=x*k s ∧ w0 x/wt q x=(s/T s)^3:=by
  dsimp only
  obtain ⟨hs,e⟩:=inverse_spec (div_pos hx hq)
  have et:T (σ (x/q))≠0:=by rw [e];positivity
  unfold Z wt w0 y k;rw [e];constructor <;>field_simp [hx.ne',hq.ne',hs.1.ne'] <;>ring
theorem weights {q x:ℝ} (hq:0<q) (hx:0<x):0≤lowerW q x ∧ lowerW q x≤Z q x ∧ Z q x≤16*x:=by
  have h:=(inverse_spec (div_pos hx hq)).1
  have k0:=global_k h;obtain ⟨a,b⟩:=profiles hq hx
  have f:0≤σ (x/q)/T (σ (x/q)):=div_nonneg h.1.le (h.1.trans_le (T_ge h)).le
  have f1:σ (x/q)/T (σ (x/q))≤1:=(div_le_one (h.1.trans_le (T_ge h))).mpr (T_ge h)
  rw [lowerW,b,a];exact ⟨mul_nonneg (mul_nonneg hx.le k0.1) (pow_nonneg f _), mul_le_of_le_one_right (mul_nonneg hx.le k0.1) (pow_le_one₀ f f1),by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr k0.2)]⟩
private theorem q_zero {x:ℝ} (hx:0<x):Tendsto (fun q:ℝ=>σ (x/q)) atTop (𝓝[>] 0):=by
  have a:Tendsto (fun q:ℝ=>x/q) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul x
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply squeeze_zero' _ _ a
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with q p;exact (inverse_bound (div_pos hx p)).1.le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with q p;exact (inverse_bound (div_pos hx p)).2
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q p;exact (inverse_bound (div_pos hx p)).1
theorem limits {x:ℝ} (hx:0<x):Tendsto (fun q=>Z q x) atTop (𝓝 (3/5*x)) ∧ Tendsto (fun q=>lowerW q x) atTop (𝓝 (3/5*x)):=by
  obtain ⟨a,b⟩:=ratio_limits
  have e:=q_zero hx
  have s:Tendsto (fun q=>Z q x) atTop (𝓝 (3/5*x)):=by
    have n:=(b.comp e).const_mul x;rw [mul_comm x] at n;apply n.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q p;exact (profiles p hx).1.symm
  have c:=(s.mul ((a.comp e).pow 3));norm_num at c
  refine ⟨s,c.congr' ?_⟩;filter_upwards [eventually_gt_atTop (0:ℝ)] with q p;unfold lowerW;rw [(profiles p hx).2]
#print axioms weights
#print axioms limits
end AdS5CFT4.Gauge.ShearSpectral
