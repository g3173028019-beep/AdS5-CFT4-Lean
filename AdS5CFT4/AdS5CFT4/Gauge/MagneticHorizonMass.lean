import AdS5CFT4.Gauge.MagneticWaveOriginal
import Mathlib.Analysis.Calculus.LHopital
/-! # Genuine regular radial mass at the magnetic horizon
The proper-distance coordinate r itself is degenerate in ingoing EF time.
We extract the nondegenerate R=r² mass jet from the *individual Einstein
rows*, not by assuming an even Taylor expansion at the bolt. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.HorizonMass
open MagneticHot MagneticWall Set Filter Real
open Channel
open scoped Topology ContDiff
def strength (c:Channel) (m:Warp) (B r:ℝ):=match c with
  | .parallel=>12+properMass m B r/2 | .transverse=>12-properMass m B r/2
def slopeLog (c:Channel) (m:Warp) (r:ℝ):=match c with
  | .parallel=>3*lnD m.z r | .transverse=>lnD m.z r+2*lnD m.w r
def massFlux (c:Channel) (m:Warp) (r:ℝ):=volume4 m r*slopeLog c m r
private theorem rows {m:Warp} {B r:ℝ} (h:OnShell m B) (p:0<r):
    deriv (lnD m.z) r=4+properMass m B r/6-theta m r*lnD m.z r ∧
    deriv (lnD m.w) r=4-properMass m B r/3-theta m r*lnD m.w r:=by
  obtain ⟨n,z,w⟩:=h.positive r p
  have E (i:Ax):acceleration m r i+theta m r*slopes m r i=
      4-(if isPlane (some i) then properMass m B r/3 else -properMass m B r/6):=by
    have Z:=h.Einstein r p (some i) (some i)
    have T:(∑a:Ax,slopes m r a)=theta m r:=by simp [slopes,theta,Fin.sum_univ_four];ring
    rw [ricci_ff,T,stress_mixed w] at Z;simp only [ite_true,grid,diag] at Z
    have N:factors m r i≠0:=by fin_cases i <;>simp [factors,n.ne',z.ne',w.ne']
    apply mul_right_cancel₀ (b:=factors m r i) N;linear_combination -Z
  have z:=E 1;have w:=E 2;norm_num [isPlane,acceleration,slopes] at z w;constructor <;>linarith
theorem fluxD {m:Warp} {B r:ℝ} (h:OnShell m B) (p:0<r) (c:Channel):
    HasDerivAt (massFlux c m) (volume4 m r*strength c m B r) r:=by
  obtain ⟨_,z,w⟩:=h.positive r p;obtain ⟨_,Z,W⟩:=h.jets r p
  obtain ⟨A,D⟩:=rows h p;have a:=(dj z Z).hasDerivAt;have b:=(dj w W).hasDerivAt
  cases c
  · apply ((volume_jet h p).fun_mul (a.const_mul 3)).congr_deriv
    rw [A];simp [strength];ring
  · apply ((volume_jet h p).fun_mul (a.fun_add (b.const_mul 2))).congr_deriv
    rw [A,D];simp [strength];ring
theorem kD {m:Warp} {B r:ℝ} (h:OnShell m B) (p:0<r) (c:Channel):
    HasDerivAt (k c m) (k c m r*slopeLog c m r) r:=by
  obtain ⟨_,z,w⟩:=h.positive r p;obtain ⟨_,Z,W⟩:=h.jets r p
  cases c
  · apply ((jet z Z).fun_pow 3).congr_deriv;simp [k,slopeLog];ring
  · apply ((jet z Z).fun_mul ((jet w W).fun_pow 2)).congr_deriv;simp [k,slopeLog];ring
def area0 (m:Warp):=m.z 0*m.w 0^2
theorem lapse_limit {m:Warp} (H:Horizon m):Tendsto (fun r=>m.n r/r) (𝓝[>] 0) (𝓝 (deriv m.n 0)):=by
  have D:=(H.regular.1.differentiableAt (by decide)).hasDerivAt
  apply (D.tendsto_slope.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ)⊆({0}:Set ℝ)ᶜ from fun t h=>h.ne'))).congr'
  filter_upwards with t;rw [slope_def_field,H.zero,sub_zero,sub_zero]
theorem volume_limit {m:Warp} (H:Horizon m):Tendsto (fun r=>volume4 m r/r) (𝓝[>] 0) (𝓝 (deriv m.n 0*area0 m)):=by
  apply ((lapse_limit H).mul ((H.regular.2.1.continuousAt.mul (H.regular.2.2.continuousAt.pow 2)).tendsto.mono_left nhdsWithin_le_nhds)).congr'
  filter_upwards with r;change m.n r/r*(m.z r*m.w r^2)=volume4 m r/r;unfold volume4;ring
private theorem contLog {f:ℝ→ℝ} (c:ContDiffAt ℝ 1 f 0) (p:0<f 0):ContinuousAt (lnD f) 0:=by
  have D:ContDiffAt ℝ 0 (deriv f) 0:=(c.fderiv_right (by decide)).clm_apply (g:=fun _=>(1:ℝ)) contDiffAt_const
  exact D.continuousAt.div c.continuousAt p.ne'
private theorem strCont {m:Warp} (H:Horizon m) (c:Channel) (B:ℝ):ContinuousAt (strength c m B) 0:=by
  have M:ContinuousAt (properMass m B) 0:=(continuousAt_const.div (H.regular.2.2.continuousAt.pow 2) (pow_ne_zero _ H.positive.2.1.ne')).pow 2
  cases c;exact continuousAt_const.add (M.div_const _);exact continuousAt_const.sub (M.div_const _)
theorem flux0 {m:Warp} (H:Horizon m) (c:Channel):Tendsto (massFlux c m) (𝓝[>] 0) (𝓝 0):=by
  have V:ContinuousAt (volume4 m) 0:=(H.regular.1.continuousAt.mul H.regular.2.1.continuousAt).mul (H.regular.2.2.continuousAt.pow 2)
  have R:ContinuousAt (slopeLog c m) 0:=by cases c;exact (contLog H.regular.2.1 H.positive.1).const_mul _;exact (contLog H.regular.2.1 H.positive.1).add ((contLog H.regular.2.2 H.positive.2.1).const_mul _)
  have M:ContinuousAt (massFlux c m) 0:=V.mul R
  simpa [massFlux,volume4,H.zero] using M.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem flux2 {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (c:Channel):
    Tendsto (fun r=>massFlux c m r/r^2) (𝓝[>] 0) (𝓝 (deriv m.n 0*area0 m*strength c m B 0/2)):=by
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) zero_lt_one (fun r p=>fluxD bg p.1 c)
    (g':=fun r=>2*r) (fun r _=>(by convert (hasDerivAt_id' r).fun_pow 2 using 1 <;>simp)) (fun r p=>by have:=p.1;change 2*r≠0;positivity)
    (flux0 H c) (by simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).pow 2)
  apply (((volume_limit H).mul ((strCont H c B).tendsto.mono_left nhdsWithin_le_nhds)).div_const 2).congr'
  filter_upwards with r;change volume4 m r/r*strength c m B r/2=volume4 m r*strength c m B r/(2*r);ring
theorem radial_mass_jet {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (c:Channel):
    Tendsto (fun r=>deriv (k c m) r/r) (𝓝[>] 0) (𝓝 (k c m 0*strength c m B 0/2)):=by
  have p:0<deriv m.n 0*area0 m:=mul_pos H.positive.2.2 (mul_pos H.positive.1 (sq_pos_of_pos H.positive.2.1))
  have K:=(kj c H.regular.2.1 H.regular.2.2).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have lim:=K.mul ((flux2 bg H c).div (volume_limit H) p.ne')
  have areaNZ:area0 m≠0:=(mul_pos H.positive.1 (sq_pos_of_pos H.positive.2.1)).ne'
  have val:k c m 0*((deriv m.n 0*area0 m*strength c m B 0/2)/(deriv m.n 0*area0 m))=k c m 0*strength c m B 0/2:=by field_simp [H.positive.2.2.ne',areaNZ] <;>ring
  rw [val] at lim;apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨n,z,w⟩:=bg.positive r hr;have v:volume4 m r≠0:=(mul_pos (mul_pos n z) (sq_pos_of_pos w)).ne'
  change k c m r*(massFlux c m r/r^2/(volume4 m r/r))=deriv (k c m) r/r
  rw [(kD bg hr c).deriv];unfold massFlux;field_simp [v,(show 0<r from hr).ne']
#print axioms radial_mass_jet
end AdS5CFT4.Gauge.MagneticShear.HorizonMass
