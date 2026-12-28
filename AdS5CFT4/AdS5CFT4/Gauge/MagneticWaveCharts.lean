import AdS5CFT4.Gauge.MagneticHotStationary
import AdS5CFT4.Gauge.HotShearVolterra
import Mathlib.Topology.Order.ExtendFrom
/-! # Compactifying a general hot magnetic exterior without picking its profiles
x=e^(−r): x=0 is the UV and x=1 the nonextremal horizon. The weighted
mass M=x³K and lapse L=x n/(1−x) extend as *strictly positive continuous*
functions across both ends. The horizon value of L is the actual lapse slope. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.Compact
open MagneticHot ShearVolterra Set Filter Real
open scoped Topology
abbrev CReal:=C(Seg,ℝ)
def rho (x:ℝ):= -log x
def Edge (f:ℝ→ℝ) (a b:ℝ):Prop:=ContinuousOn f (Ioo 0 1) ∧ Tendsto f (𝓝[>] 0) (𝓝 a) ∧ Tendsto f (𝓝[<] 1) (𝓝 b)
def compactify {f:ℝ→ℝ} {a b:ℝ} (h:Edge f a b):CReal:=
  ⟨fun x=>extendFrom (Ioo 0 1) f x,continuousOn_iff_continuous_domRestrict.mp (continuousOn_Icc_extendFrom_Ioo h.1 h.2.1 h.2.2)⟩
theorem at_edge {f:ℝ→ℝ} {a b:ℝ} (h:Edge f a b):
    compactify h ⟨0,by constructor <;>norm_num⟩=a ∧ compactify h ⟨1,by constructor <;>norm_num⟩=b:=by
  have l:(0:ℝ)∈closure (Ioo (0:ℝ) 1):=by rw [closure_Ioo (by norm_num: (0:ℝ)≠1)];constructor <;>norm_num
  have r:(1:ℝ)∈closure (Ioo (0:ℝ) 1):=by rw [closure_Ioo (by norm_num:(0:ℝ)≠1)];constructor <;>norm_num
  exact ⟨extendFrom_eq l (h.2.1.mono_left <| nhdsWithin_mono _ Ioo_subset_Ioi_self),
    extendFrom_eq r (h.2.2.mono_left <| nhdsWithin_mono _ Ioo_subset_Iio_self)⟩
theorem at_internal {f:ℝ→ℝ} {a b:ℝ} (h:Edge f a b) (x:Seg) (p:0<(x:ℝ)) (q:(x:ℝ)<1):
    compactify h x=f x:=extendFrom_extends h.1 _ ⟨p,q⟩
theorem edge_pos {f:ℝ→ℝ} {a b:ℝ} (h:Edge f a b) (A:0<a) (B:0<b) (P:∀x∈Ioo 0 1,0<f x) (x:Seg):
    0<compactify h x:=by
  rcases x with ⟨x,hx⟩;rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with e|e|m
  · subst x;rw [(at_edge h).1];exact A
  · subst x;rw [(at_edge h).2];exact B
  · rw [at_internal h _ m.1 m.2];exact P x m
lemma rho_pos {x:ℝ} (hx:0<x) (h:x<1):0<rho x:=neg_pos.mpr (log_neg hx h)
lemma rho0:Tendsto rho (𝓝[>] 0) atTop:=tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
lemma rho1:ContinuousAt rho 1:=by apply ContinuousAt.neg;exact continuousAt_log one_ne_zero
lemma rhoAt {x:ℝ} (p:0<x):ContinuousAt rho x:=(continuousAt_log p.ne').neg
lemma expR {x:ℝ} (p:0<x):exp (rho x)=x⁻¹:=by rw [rho,exp_neg,exp_log p]

def ma (c:Channel) (m:Warp) (x:ℝ):=x^3*k c m (rho x)
def la (m:Warp) (x:ℝ):=x*m.n (rho x)/(1-x)
theorem mass_edge {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel):Edge (ma c m) (kUV c u) (k c m 0):=by
  constructor
  · intro x hx;obtain ⟨_,z,w⟩:=bg.jets _ (rho_pos hx.1 hx.2)
    exact ((continuousAt_id.pow 3).mul ((kj c z w).continuousAt.comp (rhoAt hx.1))).continuousWithinAt
  constructor
  · apply ((kUVlimit c u).comp rho0).congr';filter_upwards [self_mem_nhdsWithin] with x hx
    change k c m (rho x)/(exp (rho x))^3=ma c m x;rw [expR hx];simp [ma,div_eq_mul_inv];ring
  · have C:ContinuousAt (ma c m) 1:=by
      have K:ContinuousAt (k c m) (rho 1):=by simpa [rho] using (kj c H.regular.2.1 H.regular.2.2).continuousAt
      exact (continuousAt_id.pow 3).mul (K.comp rho1)
    simpa [ma,rho] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
private lemma rho_slope:Tendsto (fun x=>rho x/(1-x)) (𝓝[<] 1) (𝓝 1):=by
  have D:HasDerivAt rho (-1) 1:=by unfold rho;simpa using (hasDerivAt_log (one_ne_zero:(1:ℝ)≠0)).fun_neg
  have S:=D.tendsto_slope.mono_left (nhdsWithin_mono _ (show Iio (1:ℝ)⊆({1}:Set ℝ)ᶜ from fun x h=>h.ne))
  apply (S.neg).congr';filter_upwards with x;rw [slope_def_field];simp only [rho,log_one,neg_zero,sub_zero,show 1-x= -(x-1) by ring,div_neg_eq_neg_div,neg_div,neg_neg]
theorem lapse_edge {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m):Edge (la m) u.n (deriv m.n 0):=by
  constructor
  · intro x hx;obtain ⟨n,_,_⟩:=bg.jets _ (rho_pos hx.1 hx.2)
    exact ((continuousAt_id.mul (n.continuousAt.comp (rhoAt hx.1))).div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hx.2.ne')).continuousWithinAt
  constructor
  · have S: Tendsto (fun x=>x*m.n (rho x)) (𝓝[>] 0) (𝓝 u.n):=by
      apply (u.lapse.comp rho0).congr';filter_upwards [self_mem_nhdsWithin] with x hx
      change m.n (rho x)/exp (rho x)=x*m.n (rho x);rw [expR hx];simp;ring
    have E:=S.div ((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_id.mono_left nhdsWithin_le_nhds)) (by norm_num:1-(0:ℝ)≠0)
    simp only [sub_zero,div_one] at E;apply E.congr';filter_upwards with x;rfl
  · have J:HasDerivAt m.n (deriv m.n 0) 0:=(H.regular.1.differentiableAt (by decide)).hasDerivAt
    have S:Tendsto (fun r=>m.n r/r) (𝓝[>] 0) (𝓝 (deriv m.n 0)):=by
      apply (J.tendsto_slope.mono_left <| nhdsWithin_mono _ (show Ioi (0:ℝ)⊆({0}:Set ℝ)ᶜ from fun x h=>h.ne')).congr'
      filter_upwards with r;rw [slope_def_field,H.zero,sub_zero,sub_zero]
    have L:Tendsto rho (𝓝[<] 1) (𝓝[>] 0):=by
      apply tendsto_nhdsWithin_iff.mpr;constructor
      · simpa [rho] using rho1.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
      · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with t ht hp;exact rho_pos hp ht
    have V:=((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).mul (S.comp L)).mul rho_slope
    apply (show Tendsto _ _ (𝓝 (deriv m.n 0)) by simpa using V).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with x hx hp
    have nz:rho x≠0:=(rho_pos hp hx).ne'
    change x*(m.n (rho x)/rho x)*(rho x/(1-x))=la m x
    unfold la;field_simp [nz]
#print axioms mass_edge
#print axioms lapse_edge
end AdS5CFT4.Gauge.MagneticShear.Compact
