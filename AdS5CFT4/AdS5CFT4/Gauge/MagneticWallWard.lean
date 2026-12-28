import AdS5CFT4.Gauge.MagneticWallBrownYork
import AdS5CFT4.Moduli.D3Newton
import AdS5CFT4.Protected.RCurrentNormalization
/-! # Finite magnetic stress and source Weyl anomaly
λ is the coefficient of ρ times the induced Maxwell tensor; κ is an
arbitrary finite counterterm. Only λ=−1/2 yields finite individual mixed
components. The trace stays unchanged even by the finite-scheme shift.
In the normalized UV coordinate frame B_phys=B/w, with w determined by
the global solution, not set equal to one. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Filter Set Matrix
open scoped Topology
theorem frame_mass {B w:ℝ} (b:B≠0) (p:0<w) (h:Tendsto (fun t=>W B t/exp (2*t)) atTop (𝓝 w)):
    Tendsto (fun t=>M0 t*exp (4*t)) atTop (𝓝 ((B/w)^2)):=by
  have d:=((tendsto_const_nhds (x:=B)).div h p.ne').pow 2
  apply d.congr';exact Eventually.of_forall (fun t=>by
    change (B/(W B t/exp (2*t)))^2=M0 t*exp (4*t)
    rw [←flux b,show exp (4*t)=exp (2*t)^2 by rw [pow_two,←exp_add];congr 1;ring]
    field_simp [(W_pos b t).ne',(exp_pos (2*t)).ne'] <;>ring)
def traceRatio (t:ℝ):=(A0 t+V0 t-2)/M0 t
def parallelFF (ell κ t:ℝ):=traceRatio t+ren t-κ/2+(-1/4-ell/2)*t
def transverseFF (ell κ t:ℝ):=2*traceRatio t-ren t+κ/2+(1/4+ell/2)*t
theorem actual_row {B:ℝ} (b:B≠0) (G ell κ t:ℝ) (i:Ax):cutoff B G ell κ t i i=
    (M0 t*exp (4*t))/(8*π*G)*(if planes i then transverseFF ell κ t else parallelFF ell κ t):=by
  unfold cutoff;rw [bare b];simp [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,local_maxwell b]
  fin_cases i <;>norm_num [slope,planes,parallelFF,transverseFF,ren,zeta,traceRatio] <;>
    field_simp [(magnetic_positive t).ne'] <;>ring
theorem finite_rows {B G w:ℝ} (b:B≠0) (p:0<w) (wUV:Tendsto (fun t=>W B t/exp (2*t)) atTop (𝓝 w))
    (κ:ℝ):∃C:ℝ,∀i:Ax,Tendsto (fun t=>cutoff B G (-1/2) κ t i i) atTop
      (𝓝 ((B/w)^2/(8*π*G)*(if planes i then -C-1/12+κ/2 else C-1/24-κ/2))):=by
  obtain ⟨C,h⟩:=increment;refine ⟨C,?_⟩;intro i;simp_rw [actual_row b]
  have fluxlim:=(frame_mass b p wUV).div_const (8*π*G)
  have tr:Tendsto traceRatio atTop (𝓝 (-(1/24:ℝ))):=trace_finite
  apply fluxlim.mul
  by_cases q:planes i
  · simp only [if_pos q];convert (((tr.const_mul 2).sub h).add_const (κ/2)) using 1
    · funext t;unfold transverseFF;ring
    · congr 1;ring
  · simp only [if_neg q];convert ((tr.add h).sub_const (κ/2)) using 1
    · funext t;unfold parallelFF;ring
    · congr 1;ring

theorem only_subtraction {B G w ell:ℝ} (b:B≠0) (g:0<G) (p:0<w)
    (wUV:Tendsto (fun t=>W B t/exp (2*t)) atTop (𝓝 w)) (κ:ℝ):
    (∃a:ℝ,Tendsto (fun t=>cutoff B G ell κ t 0 0) atTop (𝓝 a)) ↔ ell= -1/2:=by
  obtain ⟨C,h⟩:=increment
  have tr:Tendsto traceRatio atTop (𝓝 (-(1/24:ℝ))):=trace_finite
  constructor
  · rintro ⟨a,h0⟩
    have divT:=(tr.add h |>.sub_const (κ/2)).div_atTop (tendsto_id : Tendsto (fun u:ℝ=>u) atTop atTop)
    have L:Tendsto (fun t=>cutoff B G ell κ t 0 0/t) atTop (𝓝 ((B/w)^2/(8*π*G)*(-1/4-ell/2))):=by
      apply ((((frame_mass b p wUV).div_const (8*π*G)).mul (by simpa using divT.add_const (-1/4-ell/2)))).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht;rw [actual_row b];norm_num [planes,parallelFF];field_simp [ht.ne'] <;>ring
    have e:=tendsto_nhds_unique L (h0.div_atTop tendsto_id)
    have n:(B/w)^2/(8*π*G)≠0:=div_ne_zero (pow_ne_zero _ (div_ne_zero b p.ne')) (by positivity)
    rcases mul_eq_zero.mp e with e|e;exact (n e).elim;linarith
  · rintro rfl;obtain ⟨C,h⟩:=finite_rows (G:=G) b p wUV κ;exact ⟨_,h 0⟩

theorem magnetic_trace {B G w:ℝ} (b:B≠0) (p:0<w) (wUV:Tendsto (fun t=>W B t/exp (2*t)) atTop (𝓝 w))
    (ell κ:ℝ):Tendsto (fun t=>(cutoff B G ell κ t).trace) atTop (𝓝 (-((B/w)^2)/(32*π*G))):=by
  have q:=((frame_mass b p wUV).mul trace_finite).mul_const (6/(8*π*G))
  simp_rw [trace_cutoff b];convert q using 1
  · funext t;field_simp [(magnetic_positive t).ne'] <;>ring
  · congr 1;ring

theorem D3_trace {gs α G10 G r B w:ℝ} (hg:0<gs) (hα:0<α) (h10:0<G10) (h5:0<G) (hr:0<r) (N:ℕ)
    (q:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (1^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4) (red:AdS5CFT4.Moduli.EHZeroModeMatches 1 G10 G)
    (b:B≠0) (p:0<w) (wu:Tendsto (fun t=>W B t/exp (2*t)) atTop (𝓝 w)) (ell κ:ℝ):
    Tendsto (fun t=>(cutoff B G ell κ t).trace) atTop (𝓝 (-((N:ℝ)^2)*(B/w)^2/(16*π^2))):=by
  have h:=AdS5CFT4.Moduli.D3_five_newton_factor hg hα (by norm_num:0<(1:ℝ)) h10 h5 hr N q iib red
  have Z: -((B/w)^2)/(32*π*G)= -((N:ℝ)^2)*(B/w)^2/(16*π^2):=by
    field_simp [h5.ne',pi_ne_zero,b,p.ne'] at h ⊢
    nlinarith
  rw [←Z];exact magnetic_trace b p wu _ _
#print axioms only_subtraction
#print axioms magnetic_trace
#print axioms D3_trace
end AdS5CFT4.Gauge.MagneticWall.Flow
