import AdS5CFT4.Gauge.MagneticHotFirstIntegrals
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! # Finite-temperature physical frame and strict horizon anisotropy
The Euclidean time period is fixed from the measured circumference/proper
distance. The entropy is the determinant area. Both retain all three
independent ultraviolet coordinate normalizations. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticHot
open MagneticWall Real Set Filter Matrix
open scoped ContDiff Topology Matrix
structure UV (m:Warp) where
  n:ℝ
  z:ℝ
  w:ℝ
  npos:0<n
  zpos:0<z
  wpos:0<w
  lapse:Tendsto (fun r=>m.n r/exp r) atTop (𝓝 n)
  longitudinal:Tendsto (fun r=>m.z r/exp r) atTop (𝓝 z)
  transverse:Tendsto (fun r=>m.w r/exp r) atTop (𝓝 w)
def area (m:Warp):=sqrt ((Matrix.diagonal (![m.z 0^2,m.w 0^2,m.w 0^2]:Fin 3→ℝ)).det)
def temp (m:Warp) (u:UV m):=deriv m.n 0/(2*π*u.n)
def entropy (m:Warp) (u:UV m) (G:ℝ):=area m/(4*G*u.z*u.w^2)
theorem harea {m:Warp} (H:Horizon m):area m=m.z 0*(m.w 0)^2:=by
  obtain ⟨z,w,_⟩:=H.positive
  unfold area;rw [Matrix.det_diagonal,Fin.prod_univ_three]
  change sqrt ((m.z 0)^2*(m.w 0)^2*(m.w 0)^2)=_
  rw [show (m.z 0)^2*(m.w 0)^2*(m.w 0)^2=(m.z 0*(m.w 0)^2)^2 by ring,sqrt_sq (by positivity)]
theorem no_cone {m:Warp} (H:Horizon m) (u:UV m) (β:ℝ):
    Tendsto (fun r=>β*m.n r/(u.n*r)) (𝓝[>] 0) (𝓝 (2*π)) ↔ β*temp m u=1:=by
  have J:HasDerivAt m.n (deriv m.n 0) 0:=(H.regular.1.differentiableAt (by decide)).hasDerivAt
  have lim:Tendsto (fun r=>m.n r/r) (𝓝[>] 0) (𝓝 (deriv m.n 0)):=by
    apply (J.tendsto_slope.mono_left <| nhdsWithin_mono _ (show Ioi (0:ℝ)⊆({0}:Set ℝ)ᶜ from fun x hx=>hx.ne')).congr'
    filter_upwards with r;simp [slope_def_field,H.zero]
  have B:Tendsto (fun r=>β*m.n r/(u.n*r)) (𝓝[>] 0) (𝓝 ((β/u.n)*deriv m.n 0)):=by
    apply (lim.const_mul (β/u.n)).congr';filter_upwards with r;ring
  constructor
  · intro E;have e:=tendsto_nhds_unique B E
    unfold temp;field_simp [pi_ne_zero,u.npos.ne'] at e ⊢;linear_combination e
  · intro e;have K:β/u.n*deriv m.n 0=2*π:=by unfold temp at e;field_simp [pi_ne_zero,u.npos.ne'] at e ⊢;linear_combination e
    simpa [K] using B

def shape (m:Warp) (r:ℝ):=m.z r/m.w r
theorem shape_jet {m:Warp} {B r:ℝ} (h:OnShell m B) (p:0<r):
    HasDerivAt (shape m) (anis m r/(m.n r*m.w r^3)) r:=by
  obtain ⟨n,z,w⟩:=h.positive r p;obtain ⟨_,Z,W⟩:=h.jets r p
  have Z1:HasDerivAt m.z (deriv m.z r) r:=(Z.differentiableAt (by decide)).hasDerivAt
  have W1:HasDerivAt m.w (deriv m.w r) r:=(W.differentiableAt (by decide)).hasDerivAt
  apply (Z1.div W1 w.ne').congr_deriv
  unfold anis;field_simp [w.ne',n.ne'] <;>ring
theorem shape_strict {m:Warp} {B:ℝ} (h:OnShell m B) (H:Horizon m) (b:B≠0):
    StrictMonoOn (shape m) (Ici 0):=by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro t ht;change 0≤t at ht;rcases ht.eq_or_lt with s|p
    · subst t;exact (H.regular.2.1.continuousAt.div H.regular.2.2.continuousAt H.positive.2.1.ne').continuousWithinAt
    · exact (shape_jet h p).continuousAt.continuousWithinAt
  · intro t ht;rw [interior_Ici] at ht;rw [(shape_jet h ht).deriv]
    obtain ⟨n,_,w⟩:=h.positive t ht;exact div_pos (anis_pos h H b ht) (by positivity)

theorem directional {m:Warp} {B:ℝ} (h:OnShell m B) (H:Horizon m) (b:B≠0) (u:UV m):
    0<(shape m 0/(u.z/u.w))^2 ∧ (shape m 0/(u.z/u.w))^2<1:=by
  have m0:0<shape m 0:=div_pos H.positive.1 H.positive.2.1
  have inf:0<u.z/u.w:=div_pos u.zpos u.wpos
  have V:Tendsto (shape m) atTop (𝓝 (u.z/u.w)):=by
    apply (u.longitudinal.div u.transverse u.wpos.ne').congr'
    exact Eventually.of_forall fun t=>by change (m.z t/exp t)/(m.w t/exp t)=m.z t/m.w t;field_simp [(exp_pos t).ne']
  have m1:shape m 1≤u.z/u.w:=le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=shape m 1)) V (by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    exact (shape_strict h H b).monotoneOn (show (0:ℝ)≤1 by norm_num) (show 0≤r by linarith) hr)
  have m2:shape m 0<shape m 1:=shape_strict h H b (show (0:ℝ)≤0 from le_rfl) (show (0:ℝ)≤1 by norm_num) zero_lt_one
  exact ⟨sq_pos_of_pos (div_pos m0 inf),(sq_lt_one_iff₀ (div_pos m0 inf).le).mpr ((div_lt_one inf).mpr (m2.trans_le m1))⟩
#print axioms no_cone
#print axioms directional
end AdS5CFT4.Gauge.MagneticHot
