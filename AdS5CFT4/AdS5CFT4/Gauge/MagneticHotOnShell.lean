import AdS5CFT4.Gauge.MagneticShearOriginal
import AdS5CFT4.Gauge.MagneticHotViscosity
/-! # The constructed stationary shear actually solves the original mixed Einstein equation
This closes the wave-to-membrane step. The exterior itself is an explicit
assumption; the sourced shear, the integration constant, both endpoints and
the original Brown–York response are then derived. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear
open MagneticHot Set Filter
open scoped Topology ContDiff
def stationary (c:Channel) (m:Warp) (E t r:ℝ):=E*t+profile c m E r
private lemma smooth_profile {m:Warp} {B:ℝ} (bg:OnShell m B) (c:Channel) (E:ℝ):
    ContDiffOn ℝ 2 (profile c m E) (Ioi 0):=by
  rw [show (2:ℕ∞ω)=1+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r hr=>(profile_jet bg hr c E).differentiableAt.differentiableWithinAt,by simp,?_⟩
  have C:ContDiffOn ℝ 1 (rate c m E) (Ioi 0):=by
    intro r hr;obtain ⟨n,z,w⟩:=bg.positive r hr;obtain ⟨N,Z,W⟩:=bg.jets r hr
    exact ((contDiffAt_const.div (N.mul (kj c Z W)) (mul_pos n (kpos c z w)).ne').of_le (by decide)).contDiffWithinAt
  exact C.congr (fun r hr=>(profile_jet bg hr c E).deriv)
private lemma stationary_r {m:Warp} {B r:ℝ} (bg:OnShell m B) (pr:0<r) (c:Channel) (E t:ℝ):
    HasDerivAt (stationary c m E t) (rate c m E r) r:=(profile_jet bg pr c E).const_add _
private lemma stationary_t (m:Warp) (c:Channel) (E r:ℝ):deriv (fun t=>stationary c m E t r)=fun _=>E:=by
  funext t;exact (by simpa [stationary] using (((hasDerivAt_id' t).const_mul E).add_const (profile c m E r)).deriv)

private theorem logK {m:Warp} {B r:ℝ} (bg:OnShell m B) (pr:0<r) (c:Channel):
    deriv (k c m) r/k c m r=3*deriv (fibre c m) r/fibre c m r+
      deriv (third c m) r/third c m r-deriv m.w r/m.w r:=by
  obtain ⟨_,z,w⟩:=bg.positive r pr;obtain ⟨_,Z,W⟩:=bg.jets r pr
  have Z':=(Z.differentiableAt (by decide)).hasDerivAt;have W':=(W.differentiableAt (by decide)).hasDerivAt
  cases c
  · change deriv (fun r=>m.z r^3) r/_=_;rw [(Z'.fun_pow 3).deriv];simp [fibre,third,k];field_simp [z.ne',w.ne'] <;>ring
  · change deriv (fun r=>m.z r*m.w r^2) r/_=_;rw [(Z'.fun_mul (W'.fun_pow 2)).deriv];simp [fibre,third,k];field_simp [z.ne',w.ne'] <;>ring

theorem stationary_original {m:Warp} {B r:ℝ} (bg:OnShell m B) (pr:0<r) (c:Channel) (E t:ℝ):
    originalRicci (point c m (stationary c m E) t r) (dConnection c m (stationary c m E) t r)=0:=by
  obtain ⟨n,z,w⟩:=bg.positive r pr;obtain ⟨N,Z,W⟩:=bg.jets r pr
  have sr:ContDiffAt ℝ 2 (stationary c m E t) r:=contDiffAt_const.add ((smooth_profile bg c E).contDiffAt (Ioi_mem_nhds pr))
  have st:ContDiffAt ℝ 2 (fun t=>stationary c m E t r) t:=((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
  rw [physical_Ricci bg pr c (stationary c m E) t sr st]
  unfold wave;rw [stationary_t,deriv_const];simp only [zero_div]
  have F:(fun s=>deriv (stationary c m E t) s)=ᶠ[𝓝 r] (rate c m E):=(eventually_gt_nhds pr).mono (fun y hy=>(stationary_r bg hy c E t).deriv)
  rw [F.deriv_eq];change _*(0-deriv (rate c m E) r-(deriv m.n r/m.n r+3*deriv (fibre c m) r/fibre c m r+
    deriv (third c m) r/third c m r-deriv m.w r/m.w r)*deriv (stationary c m E t) r)=0
  rw [(stationary_r bg pr c E t).deriv,show (deriv m.n r/m.n r+3*deriv (fibre c m) r/fibre c m r+
    deriv (third c m) r/third c m r-deriv m.w r/m.w r)=deriv m.n r/m.n r+deriv (k c m) r/k c m r by rw [logK bg pr c];ring]
  have K:=(kj c Z W).differentiableAt (by decide)
  have J:=((hasDerivAt_const r (E*k c m 0)).fun_div ((N.differentiableAt (by decide)).hasDerivAt.fun_mul K.hasDerivAt) (mul_pos n (kpos c z w)).ne').deriv
  unfold rate;rw [J];field_simp [n.ne',(kpos c z w).ne'] <;>ring
#print axioms stationary_original
end AdS5CFT4.Gauge.MagneticShear
