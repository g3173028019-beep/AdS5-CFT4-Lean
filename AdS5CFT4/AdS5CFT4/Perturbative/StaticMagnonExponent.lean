import AdS5CFT4.Perturbative.StaticMagnonEllipticExpansion
import AdS5CFT4.Perturbative.StaticMagnonCharges
/-! # Actual leading finite-size exponential of the p=π branch.
For complementary parameter e→0+, K−E is the dimensionless physical
spin. The limiting coefficient −4 includes the true log 4 constant,
not merely order-of-magnitude or the infinite-volume dispersion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StaticMagnon.Elliptic
open Real Set Filter
open scoped Topology

def k(e:ℝ):ℝ:=Real.sqrt (1-e)
def excess(e:ℝ):ℝ:=E e-(1-k e)*K e
def j(e:ℝ):ℝ:=K e-E e

theorem k_pos {e:ℝ}(Q:e<1):0<k e:=Real.sqrt_pos.mpr (sub_pos.mpr Q)
theorem k_sq {e:ℝ}(Q:e<1):k e^2=1-e:=Real.sq_sqrt (sub_nonneg.mpr Q.le)
theorem k_lim:Tendsto k (𝓝[>] (0:ℝ)) (𝓝 1):=by
  change Tendsto (fun e=>Real.sqrt (1-e)) (𝓝[>] (0:ℝ)) (𝓝 1)
  simpa using (e_lim.const_sub 1).sqrt
theorem eK_lim:Tendsto (fun e=>e*K e) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have H:=(e_lim.mul K_L).add eL_lim
  convert H using 1 <;>first | (funext e;ring) | norm_num

theorem one_minus_k {e:ℝ}(P:0<e)(Q:e<1):(1-k e)/e=1/(1+k e):=by
  have H:=k_sq Q
  field_simp [P.ne',show 1+k e≠0 by linarith [k_pos Q]]
  nlinarith [H]

theorem excess_div_eq {e:ℝ}(P:0<e)(Q:e<1):
    (excess e-1)/e=R e/e-(K e-L e)/2-1/4-e*K e/(2*(1+k e)^2):=by
  have Kp:1+k e≠0:=by linarith [k_pos Q]
  have H:=k_sq Q
  have A:K e/2+e*K e/(2*(1+k e)^2)=K e/(1+k e):=by
    field_simp [Kp]
    linear_combination (K e)*H
  unfold excess
  rw [show (E e-(1-k e)*K e-1)/e=(E e-1)/e-((1-k e)/e)*K e by ring,one_minus_k P Q]
  rw [show 1/(1+k e)*K e=K e/(1+k e) by ring,←A]
  unfold R
  field_simp [P.ne',Kp] <;>ring

theorem excess_div_limit:Tendsto (fun e=>(excess e-1)/e) (𝓝[>] (0:ℝ)) (𝓝 (-1/4)):=by
  have A:=(R_div_lim.sub (K_L.div_const 2)).sub_const (1/4)
  have B:=((k_lim.const_add 1).pow 2).const_mul (2:ℝ)
  have H:=A.sub (eK_lim.div B (by norm_num))
  have J:Tendsto (fun e=>R e/e-(K e-L e)/2-1/4-e*K e/(2*(1+k e)^2)) (𝓝[>] (0:ℝ)) (𝓝 (-1/4)):=by
    convert H using 1 <;>first | rfl | norm_num
  exact J.congr' (small_event.mono (fun e he=>(excess_div_eq he.1 he.2).symm))

theorem j_log_limit:Tendsto (fun e=>j e+1+Real.log e/2) (𝓝[>] (0:ℝ)) (𝓝 (Real.log 4)):=by
  have H:=(K_log_limit.sub E_limit).add_const 1
  convert H using 1 <;>first | (funext e;unfold j;ring) | ring
theorem j_atTop:Tendsto j (𝓝[>] (0:ℝ)) atTop:=by
  apply tendsto_atTop.2
  intro B
  have A:∀ᶠ e:ℝ in 𝓝[>] (0:ℝ),Real.log 4-1 < j e+1+Real.log e/2:=
    j_log_limit.eventually (Ioi_mem_nhds (by linarith))
  have C:∀ᶠ e:ℝ in 𝓝[>] (0:ℝ),Real.log e≤2*(Real.log 4-2-B):=
    tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero _
  filter_upwards [A,C] with e h g
  linarith
theorem exponent_factor_limit:Tendsto (fun e=>e*Real.exp (2*(j e+1))) (𝓝[>] (0:ℝ)) (𝓝 16):=by
  have H:=(j_log_limit.const_mul 2).exp
  rw [←Real.exp_eq_exp_ℝ] at H
  have A:Real.exp (2*Real.log 4)=16:=by
    rw [show 2*Real.log 4=Real.log 4+Real.log 4 by ring,Real.exp_add,Real.exp_log (by norm_num:(0:ℝ)<4)]
    norm_num
  rw [A] at H
  apply H.congr'
  exact small_event.mono (fun e he=>by
    have E:2*(j e+1+Real.log e/2)=Real.log e+2*(j e+1):=by ring
    change Real.exp (2*(j e+1+Real.log e/2))=e*Real.exp (2*(j e+1))
    rw [E,Real.exp_add,Real.exp_log he.1])
theorem exponent_limit:Tendsto (fun e=>(excess e-1)*Real.exp (2*(j e+1))) (𝓝[>] (0:ℝ)) (𝓝 (-4)):=by
  have H:=excess_div_limit.mul exponent_factor_limit
  have A:(-1/4:ℝ)*16= -4:=by norm_num
  rw [A] at H
  apply H.congr'
  exact small_event.mono (fun e he=>by
    change ((excess e-1)/e)*(e*Real.exp (2*(j e+1)))=(excess e-1)*Real.exp (2*(j e+1))
    field_simp [he.1.ne'] <;>ring)

end AdS5CFT4.Perturbative.StaticMagnon.Elliptic

namespace AdS5CFT4.Perturbative.StaticMagnon.Modulus
open Real Filter Set
open scoped Topology
variable (p:Modulus)
def eParam:=1-p.k^2
theorem eParam_pos:0<p.eParam:=by unfold eParam;nlinarith [mul_pos p.pos (sub_pos.mpr p.lt_one)]
theorem eParam_lt_one:p.eParam<1:=by unfold eParam;nlinarith [sq_pos_of_pos p.pos]
theorem eParam_k:Elliptic.k p.eParam=p.k:=by unfold Elliptic.k eParam;rw [sub_sub_cancel,Real.sqrt_sq p.pos.le]
theorem Z_dictionary(q:ℝ):p.Z q=Elliptic.Z p.eParam q:=by
  rw [Z,Pulse.speed,Pulse.radicand,Elliptic.Z,eParam]
  congr 1
  norm_num
  linear_combination -(Real.sin_sq_add_cos_sq q)
theorem K_dictionary:p.K=Elliptic.K p.eParam:=by
  unfold K Elliptic.K
  simp_rw [p.Z_dictionary]
theorem E_dictionary:p.Eell=Elliptic.E p.eParam:=by
  unfold Eell Elliptic.E
  simp_rw [p.Z_dictionary]

theorem physical_readout (T:ℝ)(P:0<T):
    (π/T*(p.energy T-p.spin T)-1)*Real.exp (2+2*π*p.spin T/T)=
      (Elliptic.excess p.eParam-1)*Real.exp (2*(Elliptic.j p.eParam+1)):=by
  rw [p.actual_spin,p.actual_energy,p.K_dictionary,p.E_dictionary,Elliptic.excess,Elliptic.j,p.eParam_k]
  congr 1
  · field_simp [P.ne',Real.pi_ne_zero] <;>ring
  · congr 1
    field_simp [P.ne',Real.pi_ne_zero] <;>ring

/-- For every family of actual finite π-twisted modulus segments with
complementary parameter approaching zero, the physical exponential
correction follows with its full normalization. -/
theorem physical_limit {ι:Type*}{l:Filter ι}(P:ι→Modulus)
    (H:Tendsto (fun i=>(P i).eParam) l (𝓝[>] (0:ℝ)))(T:ℝ)(Tpos:0<T):
    Tendsto (fun i=>(π/T*((P i).energy T-(P i).spin T)-1)*Real.exp (2+2*π*(P i).spin T/T)) l (𝓝 (-4)):=by
  have A:=Elliptic.exponent_limit.comp H
  exact A.congr (fun i=>((P i).physical_readout T Tpos).symm)
end AdS5CFT4.Perturbative.StaticMagnon.Modulus
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Elliptic.exponent_limit
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Elliptic.j_atTop
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Modulus.physical_limit
