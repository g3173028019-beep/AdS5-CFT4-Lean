import AdS5CFT4.Gauge.GPPZVectorTransverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! The transverse gauge kinetic norm actually has radial weight 1,
rather than the TT weight e^{2A}. Pull the actual vector formula
through the physical radial compactification; positive finite norm
and a concrete absolute lowest-mode kinetic weight follow. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZVector
open Real MeasureTheory Filter Set AdS5CFT4.Moduli.RGWall.GPPZ
open scoped Interval Topology

def env(n:ℕ)(v:ℝ):ℝ:= -2*(Tensor.p n).eval v+(1-v)*(Tensor.p n).derivative.eval v
def normDensity(n:ℕ)(L v:ℝ):ℝ:=2/L*v^2*(1-v)*(env n v)^2

theorem actual_vector_density {L u:ℝ}(lp:0<L)(up:0<u)(n:ℕ):
    (vec n L u)^2=normDensity n L (gap L u)*(2*Z L u^2/L):=by
  rw [actual_compact lp up]
  unfold compact normDensity env Tensor.mode1
  have E:1-gap L u=Z L u^2:=by unfold gap;ring
  rw [E]
  ring

theorem cutoff_vector_norm {L a b:ℝ}(lp:0<L)(ap:0<a)(h:a≤b)(n:ℕ):
    (∫u in a..b,(vec n L u)^2)=∫v in gap L a..gap L b,normDensity n L v:=by
  have cf:Continuous (normDensity n L):=by unfold normDensity env;fun_prop
  have cg:Continuous (fun u=>2*Z L u^2/L):=by unfold Z;fun_prop
  rw [←intervalIntegral.integral_comp_mul_deriv (fun u _=>gap_jet L u) cg.continuousOn cf]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le h] at hu
  exact actual_vector_density lp (lt_of_lt_of_le ap hu.1) n

theorem actual_norm_limit {L:ℝ}(lp:0<L)(n:ℕ):
    Tendsto (fun z:ℝ×ℝ=>∫u in z.1..z.2,(vec n L u)^2)
      ((𝓝[>] (0:ℝ))×ˢ atTop) (𝓝 (∫v in (0:ℝ)..1,normDensity n L v)):=by
  let P:=fun v:ℝ=>∫s in (0:ℝ)..v,normDensity n L s
  have c:Continuous (normDensity n L):=by unfold normDensity env;fun_prop
  have pc:Continuous P:=continuous_iff_continuousAt.2 (fun v=>(c.integral_hasStrictDerivAt 0 v).hasDerivAt.continuousAt)
  have A:=((pc.continuousAt.tendsto.comp (Tensor.gap_IR L))).comp
     (tendsto_fst: Tendsto Prod.fst ((𝓝[>] (0:ℝ))×ˢ (atTop:Filter ℝ)) (𝓝[>] (0:ℝ)))
  have B:=((pc.continuousAt.tendsto.comp (Tensor.gap_UV lp))).comp
     (tendsto_snd: Tendsto Prod.snd ((𝓝[>] (0:ℝ))×ˢ (atTop:Filter ℝ)) atTop)
  have T:=B.sub A
  have Z:P 0=0:=by unfold P;simp
  rw [Z,sub_zero] at T
  apply T.congr'
  have tf:Tendsto (fun z:ℝ×ℝ=>z.1) ((𝓝[>] (0:ℝ))×ˢ atTop) (𝓝[>] (0:ℝ)):=tendsto_fst
  have ts:Tendsto (fun z:ℝ×ℝ=>z.2) ((𝓝[>] (0:ℝ))×ˢ atTop) atTop:=tendsto_snd
  have aPos:∀ᶠ z:ℝ×ℝ in ((𝓝[>] (0:ℝ))×ˢ atTop),0<z.1:=tf.eventually self_mem_nhdsWithin
  have aLt:∀ᶠ z:ℝ×ℝ in ((𝓝[>] (0:ℝ))×ˢ atTop),z.1<1:=tf.eventually ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have bGt:∀ᶠ z:ℝ×ℝ in ((𝓝[>] (0:ℝ))×ˢ atTop),1<z.2:=ts.eventually (eventually_gt_atTop 1)
  filter_upwards [aPos,aLt,bGt] with z ap a1 b1
  rw [cutoff_vector_norm lp ap (by linarith : z.1≤z.2)]
  change P (gap L z.2)-P (gap L z.1)=_
  unfold P
  have i:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (c.intervalIntegrable (0:ℝ) (gap L z.1))
    (c.intervalIntegrable (gap L z.1) (gap L z.2))
  linarith only [i]

theorem actual_ground_weight {L:ℝ}(lp:0<L):
    (∫v in (0:ℝ)..1,normDensity 0 L v)=2/(3*L):=by
  have e:(Tensor.p 0)=1:=by
    apply Polynomial.ext
    intro n
    cases n with
    |zero=>rw [Tensor.p_coeff];simp [Tensor.c]
    |succ n=>rw [Tensor.p_coeff,Tensor.c_zero_out (by omega),Polynomial.coeff_one,if_neg (Nat.succ_ne_zero n)]
  have H:normDensity 0 L=(fun v=>8/L*(v^2-v^3)):=by
    funext v;unfold normDensity env;rw [e];simp;ring
  rw [H,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub]
  · rw [integral_pow,integral_pow];norm_num;ring
  · exact (continuous_pow _).intervalIntegrable _ _
  · exact (continuous_pow _).intervalIntegrable _ _
#print axioms actual_norm_limit
#print axioms actual_ground_weight
end AdS5CFT4.Gauge.GPPZVector
