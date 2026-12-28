import AdS5CFT4.Gauge.MagneticShearMetric
import AdS5CFT4.Gauge.MagneticHotEnthalpy
/-! # Exact extrinsic readout of the two shear channels
An off-diagonal source in a normalized boundary orthonormal frame is
(q∞/w∞) H. This factor and the different mixed-index stress conversion
are needed; suppressing them would incorrectly make the magnetic viscosity
dependent on a coordinate rescaling. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear
open MagneticHot VectorKomar Real Filter
open Channel
open scoped Topology

def fibre (c:Channel) (m:Warp):ℝ→ℝ:=match c with | .parallel => m.z | .transverse => m.w
def third (c:Channel) (m:Warp):ℝ→ℝ:=match c with | .parallel => m.w | .transverse => m.z
def k (c:Channel) (m:Warp) (r:ℝ):ℝ:=match c with
  | .parallel => (m.z r)^3
  | .transverse => m.z r*(m.w r)^2
def qUV {m:Warp} (c:Channel) (u:UV m):=match c with | .parallel => u.z | .transverse => u.w
def kUV {m:Warp} (c:Channel) (u:UV m):=match c with | .parallel => u.z^3 | .transverse => u.z*u.w^2
theorem tree_coupling (c:Channel) (m:Warp) {r:ℝ} (w:m.w r≠0):
    (fibre c m r)^3*third c m r/m.w r=k c m r:=by cases c <;>simp [fibre,third,k,w] <;>field_simp [w] <;>ring
theorem kpos (c:Channel) {m:Warp} {r:ℝ} (z:0<m.z r) (w:0<m.w r):0<k c m r:=by cases c <;>simp [k] <;>positivity
theorem kj (c:Channel) {m:Warp} {r:ℝ} {v:ℕ} (z:ContDiffAt ℝ v m.z r) (w:ContDiffAt ℝ v m.w r):ContDiffAt ℝ v (k c m) r:=by
  cases c;exact z.pow _;exact z.mul (w.pow _)
theorem kUVpos (c:Channel) {m:Warp} (u:UV m):0<kUV c u:=by
  have a:=u.zpos;have b:=u.wpos;cases c <;>simp [kUV] <;>positivity
theorem kUVlimit (c:Channel) {m:Warp} (u:UV m):Tendsto (fun r=>k c m r/(exp r)^3) atTop (𝓝 (kUV c u)):=by
  cases c
  · apply (u.longitudinal.pow 3).congr';exact Eventually.of_forall fun r=>by change (m.z r/exp r)^3=(m.z r)^3/(exp r)^3;ring
  · apply (u.longitudinal.mul (u.transverse.pow 2)).congr';exact Eventually.of_forall fun r=>by
      change (m.z r/exp r)*(m.w r/exp r)^2=m.z r*m.w r^2/(exp r)^3;ring

def radialK (c:Channel) (m:Warp) (H:ℝ→ℝ) (r:ℝ):=
  (∑a:J,inverse (m.n r) (m.w r) (third c m r) (fibre c m r) (H r) (some 2) a*
    deriv (fun t=>metric (m.n t) (m.w t) (third c m t) (fibre c m t) (H t) a none) r)/2
theorem raised_second {m:Warp} {B r:ℝ} (bg:OnShell m B) (pr:0<r) (c:Channel) {H:ℝ→ℝ} {v:ℝ} (h:HasDerivAt H v r):
    radialK c m H r=(fibre c m r)^2*v/(2*(m.w r)^2):=by
  have pt (t:ℝ) (a:J):metric (m.n t) (m.w t) (third c m t) (fibre c m t) (H t) a none=
      match a with | none => (fibre c m t)^2 | some i => if i=2 then (fibre c m t)^2*H t else 0:=by
    cases a with
    | none => simp [metric,prTwo,θ]
    | some i => by_cases e:i=2 <;>simp [metric,prTwo,θ,basisV,e]
  obtain ⟨n,z,w⟩:=bg.positive r pr;obtain ⟨_,Z,W⟩:=bg.jets r pr
  have fh:DifferentiableAt ℝ (fibre c m) r:=by cases c;exact Z.differentiableAt (by decide);exact W.differentiableAt (by decide)
  have fd:HasDerivAt (fun t=>fibre c m t^2) _ r:=fh.hasDerivAt.pow 2
  unfold radialK;simp_rw [pt]
  norm_num [Fintype.sum_option,Fin.sum_univ_four,inverse,baseInv,low,fd.deriv,(fd.fun_mul h).deriv]
  field_simp [w.ne'] <;>ring

def flux (m:Warp) (c:Channel) (H:ℝ→ℝ) (r:ℝ):=m.n r*k c m r*deriv H r
theorem physical_momentum {m:Warp} {B r:ℝ} (bg:OnShell m B) (pr:0<r) (c:Channel) {H:ℝ→ℝ} (h:DifferentiableAt ℝ H r):
    2*volume4 m r*radialK c m H r=flux m c H r:=by
  rw [raised_second bg pr c h.hasDerivAt];unfold flux volume4
  have w:0<m.w r:=(bg.positive r pr).2.2
  cases c <;>simp [fibre,k] <;> field_simp [w.ne'] <;>ring

#print axioms kUVlimit
#print axioms physical_momentum
end AdS5CFT4.Gauge.MagneticShear
