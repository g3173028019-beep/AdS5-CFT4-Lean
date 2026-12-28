import AdS5CFT4.Gauge.GPPZInertKG
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual normalizable inert tower, radial quadratic action measure,
orthogonality and explicit massless lowest mode. The new physical
σ norm has Jacobi weight v(1−v); the GPPZ TT weight is different.
Finite-cutoff changes of variable and genuine endpoint source
coefficients are checked. No global self-adjoint completion /
full active-scalar mixed spectrum is inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZInert
open Real Set Filter MeasureTheory
open AdS5CFT4.Moduli.RGWall.GPPZ
open scoped Topology Interval

@[fun_prop] theorem F_cont(n:ℕ):Continuous (F n):=continuous_iff_continuousAt.mpr fun v=>(F_jet n v).continuousAt

theorem bounded_IR(n:ℕ)(L:ℝ):Tendsto (η n L) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have C:Continuous (η n L):=by unfold η gap Z;fun_prop
  have E:η n L 0=1:=by simp [η,gap,Z,IR_pol]
  rw [←E];exact C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem source_free {L:ℝ}(hl:0<L)(n:ℕ):
    Tendsto (fun u=>η n L u/Z L u^3) atTop (𝓝 (F n 1)):=by
  have T:Tendsto (gap L) atTop (𝓝 1):=by unfold gap;simpa using tendsto_const_nhds.sub ((z_UV hl).pow 2)
  apply ((F_cont n).continuousAt.tendsto.comp T).congr'
  filter_upwards with u
  unfold η;change F n (gap L u)=_
  field_simp [(z_pos L u).ne']

def weight(v:ℝ):ℝ:=v*(1-v)
def jweight(v:ℝ):ℝ:=v^2*(1-v)^2
def lam(n:ℕ):ℝ:=(n:ℝ)*((n:ℝ)+3)
def flux(n:ℕ)(v:ℝ):ℝ:=jweight v*F1 n v

theorem flux_jet(n:ℕ)(v:ℝ):HasDerivAt (flux n) (-lam n*weight v*F n v) v:=by
  have H:=((((hasDerivAt_id' v).pow 2).mul (((hasDerivAt_id' v).const_sub 1).pow 2)).mul (F1_jet n v))
  unfold flux jweight
  apply H.congr_deriv
  unfold lam weight
  norm_num
  linear_combination v*(1-v)*actual_poly n v

def wronskian(n m:ℕ)(v:ℝ):ℝ:=flux n v*F m v-F n v*flux m v
theorem wronskian_jet(n m:ℕ)(v:ℝ):
    HasDerivAt (wronskian n m) ((lam m-lam n)*(weight v*F n v*F m v)) v:=by
  apply (((flux_jet n v).mul (F_jet m v)).sub ((F_jet n v).mul (flux_jet m v))).congr_deriv
  unfold flux
  ring
theorem orthogonality {n m:ℕ}(ne:n≠m):
    (∫v in (0:ℝ)..1,weight v*F n v*F m v)=0:=by
  have C:Continuous (fun v=>weight v*F n v*F m v):=by unfold weight;fun_prop (disch:=exact F_cont _)
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _=>wronskian_jet n m v)
    ((C.const_mul (lam m-lam n)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h
  simp [wronskian,flux,jweight] at h
  have nz:lam m-lam n≠0:=by
    intro E
    have e:(m:ℝ)≠n:=by exact_mod_cast ne.symm
    have p:0<(m:ℝ)+n+3:=by positivity
    have fact:((m:ℝ)-n)*((m:ℝ)+n+3)=0:=by unfold lam at E;linear_combination E
    exact e (sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right p.ne'))
  exact h.resolve_left nz

def innerDensity (L:ℝ)(n m:ℕ)(v:ℝ):ℝ:=L/2*weight v*F n v*F m v

theorem measured_inner {L u:ℝ}(hl:0<L)(hu:0<u)(n m:ℕ):
    exp (2*warp L u)*η n L u*η m L u =
      innerDensity L n m (gap L u)*(2*Z L u^2/L):=by
  rw [(Tensor.exp_warp hl hu).2]
  unfold η innerDensity weight
  have E:1-gap L u=Z L u^2:=by unfold gap;ring
  rw [E]
  field_simp [hl.ne',(z_pos L u).ne'] <;>ring

theorem cutoff_inner {L a b:ℝ}(hl:0<L)(ha:0<a)(hab:a≤b)(n m:ℕ):
    (∫u in a..b,exp (2*warp L u)*η n L u*η m L u)=∫v in gap L a..gap L b,innerDensity L n m v:=by
  have C:Continuous (innerDensity L n m):=by unfold innerDensity weight;fun_prop (disch:=exact F_cont _)
  have D:Continuous (fun u=>2*Z L u^2/L):=by unfold Z;fun_prop
  rw [←intervalIntegral.integral_comp_mul_deriv (fun u _=>gap_jet L u) D.continuousOn C]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hab] at hu
  exact measured_inner hl (ha.trans_le hu.1) n m

theorem positive_norm {L:ℝ}(hl:0<L)(n:ℕ):
    0<∫v in (0:ℝ)..1,innerDensity L n n v:=by
  have C:Continuous (innerDensity L n n):=by unfold innerDensity weight;fun_prop (disch:=exact F_cont _)
  apply intervalIntegral.integral_pos zero_lt_one C.continuousOn
  · intro v hv
    unfold innerDensity weight
    have A:0≤L/2*(v*(1-v)):=by positivity [hv.1,hv.2]
    nlinarith [mul_nonneg A (sq_nonneg (F n v))]
  · have E:∀ᶠ v in 𝓝 (0:ℝ),0<F n v:=by
      have T:ContinuousAt (F n) 0:=(F_cont n).continuousAt
      apply T.tendsto.eventually
      rw [IR_pol]
      exact eventually_gt_nhds zero_lt_one
    obtain ⟨δ,hd,D⟩:=Metric.eventually_nhds_iff.mp E
    let v:=min (δ/2) (1/2)
    have vp:0<v:=lt_min (by positivity) (by norm_num)
    have vl:v<1:=by dsimp [v];have :=min_le_right (δ/2) (1/2:ℝ);linarith
    have vd:v<δ:=by dsimp [v];have :=min_le_left (δ/2) (1/2:ℝ);linarith
    have P:=D (show dist v 0<δ by rw [Real.dist_eq,sub_zero,abs_of_pos vp];exact vd)
    refine ⟨v,⟨vp.le,vl.le⟩,?_⟩
    unfold innerDensity weight;positivity

theorem zero_pol(v:ℝ):F 0 v=1:=by
  unfold F pol ROptics.polynomial
  simp [ROptics.coeff]

theorem zero_mode(L u:ℝ):mass2 0 L=0 ∧ η 0 L u=Z L u^3:=by
  simp [mass2,η,zero_pol]
theorem zero_norm(L:ℝ):
    (∫v in (0:ℝ)..1,innerDensity L 0 0 v)=L/12:=by
  unfold innerDensity weight
  simp_rw [zero_pol,mul_one]
  rw [intervalIntegral.integral_const_mul]
  have E:(fun v:ℝ=>v*(1-v))=fun v=>v-v^2:=by funext v;ring
  rw [E,intervalIntegral.integral_sub (f:=fun v:ℝ=>v) (continuous_id.intervalIntegrable _ _) (continuous_pow 2 |>.intervalIntegrable _ _)]
  have H1:(∫v in (0:ℝ)..1,v)=1/2:=by
    simpa using (integral_pow (n:=1) (a:=(0:ℝ)) (b:=1))
  have H2:(∫v in (0:ℝ)..1,v^2)=1/3:=by rw [integral_pow];norm_num
  rw [H1,H2];ring
#print axioms bounded_IR
#print axioms source_free
#print axioms orthogonality
#print axioms cutoff_inner
#print axioms zero_norm
end AdS5CFT4.Gauge.GPPZInert
