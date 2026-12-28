import AdS5CFT4.Gauge.MagneticWaveCharts
/-! # No assumed regular seed at the magnetic horizon
The only potentially 0/0 inhomogeneous EF seed is continuously extended
using the actual C¹ horizon mass. This packages coefficients for the whole
closed exterior, rather than introducing independent near-horizon wave data. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.Compact
open MagneticHot ShearVolterra Set Filter Real
open scoped Topology
def src (c:Channel) (m:Warp) (x:ℝ):=(1-k c m 0/k c m (rho x))/(1-x)
theorem source_edge {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel):
    Edge (src c m) 1 (deriv (k c m) 0/k c m 0):=by
  constructor
  · intro x hx;have r:=rho_pos hx.1 hx.2;obtain ⟨_,z,w⟩:=bg.positive _ r;obtain ⟨_,Z,W⟩:=bg.jets _ r
    exact (((continuousAt_const.sub (continuousAt_const.div ((kj c Z W).continuousAt.comp (rhoAt hx.1)) (kpos c z w).ne')).div
      (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hx.2.ne')).continuousWithinAt)
  constructor
  · have M:=(mass_edge bg H u c).2.1
    have I:Tendsto (fun x:ℝ=>k c m 0/k c m (rho x)) (𝓝[>] 0) (𝓝 0):=by
      have E:=((tendsto_const_nhds (x:=k c m 0)).mul ((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).pow 3)).div M (kUVpos c u).ne'
      norm_num at E;apply E.congr';filter_upwards [self_mem_nhdsWithin] with x hx
      change k c m 0*x^3/ma c m x=k c m 0/k c m (rho x)
      unfold ma;field_simp [(show 0<x from hx).ne']
    have D:=((tendsto_const_nhds (x:=(1:ℝ))).sub I).div ((tendsto_const_nhds (x:=(1:ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))) (by norm_num:(1:ℝ)-0≠0)
    simp only [sub_zero,div_one] at D;apply D.congr';filter_upwards with x;rfl
  · have k0:=kpos c H.positive.1 H.positive.2.1
    have d0:HasDerivAt (k c m) (deriv (k c m) 0) 0:=((kj c H.regular.2.1 H.regular.2.2).differentiableAt (by decide)).hasDerivAt
    have dr:HasDerivAt rho (-1) 1:=by unfold rho;simpa using (hasDerivAt_log (one_ne_zero:(1:ℝ)≠0)).fun_neg
    have dq:HasDerivAt (fun x=>k c m (rho x)) (deriv (k c m) 0*(-1)) 1:=by
      apply HasDerivAt.comp_of_eq _ d0 dr;norm_num [rho]
    have G:=((hasDerivAt_const (1:ℝ) (k c m 0)).fun_div dq (by simpa [rho] using k0.ne')).tendsto_slope
    have E:=G.mono_left (nhdsWithin_mono _ (show Iio (1:ℝ)⊆({1}:Set ℝ)ᶜ from fun x h=>h.ne))
    convert E.congr' (f₂:=src c m) ?_ using 1
    · congr 1;simp [rho];field_simp [k0.ne'] <;>ring
    · filter_upwards with x;rw [slope_def_field];change (k c m 0/k c m (rho x)-k c m 0/k c m (rho 1))/(x-1)=(1-k c m 0/k c m (rho x))/(1-x)
      rw [show rho 1=0 by norm_num [rho],div_self k0.ne',show 1-x= -(x-1) by ring,div_neg_eq_neg_div];ring
structure Coeff where
  L:CReal
  M:CReal
  S:CReal
  lp:∀x,0<L x
  mp:∀x,0<M x
def coeff {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel):Coeff where
  L:=compactify (lapse_edge bg H u)
  M:=compactify (mass_edge bg H u c)
  S:=compactify (source_edge bg H u c)
  lp:=fun x=>edge_pos _ u.npos H.positive.2.2 (fun t h=>div_pos (mul_pos h.1 (bg.positive _ (rho_pos h.1 h.2)).1) (sub_pos.mpr h.2)) x
  mp:=fun x=>edge_pos _ (kUVpos c u) (kpos c H.positive.1 H.positive.2.1) (fun t h=>by
    obtain ⟨_,z,w⟩:=bg.positive _ (rho_pos h.1 h.2)
    exact mul_pos (pow_pos h.1 _) (kpos c z w)) x
#print axioms source_edge
#print axioms coeff
end AdS5CFT4.Gauge.MagneticShear.Compact
