import AdS5CFT4.Gauge.HYBrownYork
import AdS5CFT4.Gauge.HYEinsteinJet
/-! # Boundary intrinsic curvature and the unshifted physical stress readout
At the fixed-radius surface strip the radial index from the five-metric.
Its zeroth-order connection is identically zero in the boundary directions.
We compute its order-ε² Ricci and the induced Γᵛ_xy from the genuine
rest-frame metric jets. The intrinsic counterterm drops out *after* the
physical r² rescaling, not by setting the cutoff curvature to zero. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.BY
open EJ Real Set Filter Row
open scoped Topology
def sum4 (f:Nat→ℝ):=f 0+f 2+f 3+f 4
def bf (t:ℝ):EJ.Base:=⟨1/t,t,Fc t,0,0⟩
def gi0 (t:ℝ) (i j:Nat):ℝ:=if i=0 ∧ j=0 then -t^2/(1-t^4) else if 2 ≤ i ∧ 2 ≤ j then t^2*EJ.δ i j else 0
def ig1 (z t:ℝ) (a i j:Nat):ℝ:=if min i j=0 ∧ 2 ≤ max i j ∧ 2 ≤ a then -t^6*EJ.M z a (max i j)/(1-t^4) else 0
def γ1 (z t:ℝ) (k i j:Nat):=sum4 (fun a=>gi0 t k a*low (bf t) z a i j 1)
def dγ2 (z t:ℝ) (e k i j:Nat):=sum4 (fun a=>gi0 t k a*dlow (bf t) z e a i j 2+ig1 z t e k a*low (bf t) z a i j 1)
def intrinsic (z t:ℝ):=sum4 (fun k=>dγ2 z t k k 2 3-dγ2 z t 3 k 2 k+
  sum4 (fun a=>γ1 z t k 2 3*γ1 z t a k a-γ1 z t k 2 a*γ1 z t a 3 k))
def shape (z t:ℝ):= -(2*(z^2+z)-(z-1)^2*t^4)/(2*(1-t^4))
theorem true_shift (z:ℝ) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):
    sum4 (fun a=>gi0 t 0 a*low (bf t) z a 2 3 2)=connV z t:=by
  have nn:1-t^4≠0:=sub_ne_zero.mpr (pow_lt_one₀ h.1.le h.2 (n:=4) (by decide)).ne'
  norm_num [sum4,EJ.sum5,gi0,low,dg,bf,EJ.M,MM,MS,S,diagB,edge,connV]
  field_simp [nn,h.1.ne'] <;>ring
set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
theorem actual_intrinsic (z:ℝ) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):
    intrinsic z t=t^4*shape z t:=by
  have nn:1-t^4≠0:=sub_ne_zero.mpr (pow_lt_one₀ h.1.le h.2 (n:=4) (by decide)).ne'
  norm_num [intrinsic,sum4,EJ.sum5,dγ2,γ1,ig1,gi0,low,dlow,dg,ddg,bf,δ,EJ.M,MM,MMt,MS,S,SS,diagB,edge,shape]
  field_simp [nn,h.1.ne'] <;>ring
def brownYork (z c t:ℝ):=cutoff z t+c*intrinsic z t/t^2
theorem full_cutoff_limit (z c:ℝ):Tendsto (brownYork z c) (𝓝[>] 0)
    (𝓝 (probe z (transport shear2) (transport mixed) (transport vortex2))):=by
  have T:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have C:ContinuousAt (shape z) 0:=by unfold shape;fun_prop (disch:=norm_num)
  have q:=((T.pow 2).mul (C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))).const_mul c
  simp only [zero_pow (by decide:2≠0),zero_mul,mul_zero] at q;have a:=(limit z).add q;simp only [add_zero] at a;apply a.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (by norm_num:(0:ℝ)<1))] with t h k
  change 0<t at h;unfold brownYork;rw [actual_intrinsic z ⟨h,k⟩];field_simp [h.ne']
#print axioms true_shift
#print axioms actual_intrinsic
#print axioms full_cutoff_limit
end AdS5CFT4.Gauge.FluidGravity.BY
