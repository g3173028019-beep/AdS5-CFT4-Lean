import AdS5CFT4.Gauge.MagneticWeakAreal
/-! # Exact log-radius reduction of the hot magnetic Einstein equation
t=4 log(u/H). Choosing H>0 so the horizon has areal coordinate H,
P=4A ∂ₜlog(Z/W) with A=UZW²/u and C=uZ/W². The equation is now
(A ∂ₜ log(Z/W))'=B² C/32. On the actual neutral AdS5 brane
A=H⁴(eᵗ−1) and C=1. This dimension-specific 32 is derived. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.WeakB
open MagneticHot AdS5CFT4.Moduli.Black Real Set Filter
open scoped Topology
def radius (H t:ℝ):=H*exp (t/4)
def factor (H:ℝ) (U Z W:ℝ→ℝ) (t:ℝ):=let v:=radius H t;U v*Z v*(W v)^2/v
def source (H:ℝ) (Z W:ℝ→ℝ) (t:ℝ):=let v:=radius H t;v*Z v/(W v)^2
def logWarp (H:ℝ) (Z W:ℝ→ℝ) (t:ℝ):=deformation Z W (radius H t)
def charge (H:ℝ) (U Z W:ℝ→ℝ) (t:ℝ):=momentum U Z W (radius H t)/4
theorem radiusD (H t:ℝ):HasDerivAt (radius H) (radius H t/4) t:=by
  apply ((((hasDerivAt_id' t).div_const 4).exp).const_mul H).congr_deriv;unfold radius;ring
theorem charge_eq {H t:ℝ} (hH:0<H) (U Z W:ℝ→ℝ) (j:DifferentiableAt ℝ (deformation Z W) (radius H t)):
    charge H U Z W t=factor H U Z W t*deriv (logWarp H Z W) t:=by
  have d:HasDerivAt (logWarp H Z W) _ t:=j.hasDerivAt.comp t (radiusD H t)
  have n:radius H t≠0:=(mul_pos hH (exp_pos _)).ne'
  rw [d.deriv];unfold factor charge momentum;field_simp [n] <;>ring
theorem original {m:Warp} {B H r t:ℝ} (bg:OnShell m B) (M:Areal m) (pr:0<r) (atR:M.u r=radius H t):
    HasDerivAt (charge H M.U M.Z M.W) (B^2*source H M.Z M.W t/32) t:=by
  have d:=exact_row bg M pr;rw [atR] at d
  apply ((d.comp t (radiusD H t)).div_const 4).congr_deriv;unfold source;ring
theorem neutral {H:ℝ} (hH:0<H) (t:ℝ):
    factor H (lapse 1 H) id id t=H^4*(exp t-1) ∧ source H id id t=1:=by
  have h:radius H t≠0:=(mul_pos hH (exp_pos _)).ne'
  have E:radius H t^4=H^4*exp t:=by
    rw [radius,mul_pow,←Real.exp_natCast_mul];congr 2;push_cast;ring
  constructor
  · unfold factor;simp only [id_eq,lapse,one_pow,div_one]
    field_simp [h];linear_combination E
  · unfold source;simp only [id_eq];field_simp [h] <;>ring
#print axioms original
#print axioms neutral
end AdS5CFT4.Gauge.MagneticShear.WeakB
