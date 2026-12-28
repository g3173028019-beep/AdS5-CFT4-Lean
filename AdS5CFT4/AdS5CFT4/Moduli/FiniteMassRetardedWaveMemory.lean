import AdS5CFT4.Moduli.FiniteMassRetardedRealWave
import AdS5CFT4.Moduli.FiniteMassRetardedLag
/-! Exact identification of the actual traveling-wave endpoint
force with the past convolution in the bounded retarded class. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteMassResponse
open Real Set MeasureTheory Filter
open scoped Topology

theorem exact_past_force {zm A B:ℝ}(zp:0<zm)(T L:ℝ)(F:WaveProfile)
    (ac:Continuous (endpointAcceleration F zm))
    (ab:∀s,|endpointAcceleration F zm s|≤A)(fb:∀s,|F.d2 s|≤B)(t:ℝ):
    actualApplied T L zm F t=forceMemory (mass T L zm) zm (endpointAcceleration F zm) t:=by
  let G:=fun s:ℝ=>Real.exp (s/zm)*F.d2 s
  have jet(s:ℝ):HasDerivAt G (weighted zm (endpointAcceleration F zm) s/zm) s:=by
    have H:=(((hasDerivAt_id' s).div_const zm).exp.mul (F.jet3 s))
    apply H.congr_deriv
    unfold weighted endpointAcceleration
    field_simp [zp.ne']
  have Eexp:Tendsto (fun s:ℝ=>Real.exp (s/zm)) atBot (𝓝 0):=by
    apply Real.tendsto_exp_atBot.comp
    simpa [div_eq_mul_inv] using (tendsto_mul_const_atBot_of_pos (inv_pos.mpr zp)).2 (tendsto_id: Tendsto (fun s:ℝ=>s) atBot atBot)
  have H:Tendsto G atBot (𝓝 0):=by
    apply squeeze_zero_norm' _ (by simpa using Eexp.const_mul B)
    filter_upwards with s
    dsimp [G]
    rw [abs_mul,abs_of_pos (exp_pos _),mul_comm B]
    exact mul_le_mul_of_nonneg_left (fb s) (exp_pos _).le
  have I:IntegrableOn (fun s=>weighted zm (endpointAcceleration F zm) s/zm) (Iic t):=
    (weighted_L1 zp _ ac ab t).div_const _
  have J:=integral_Iic_of_hasDerivAt_of_tendsto' (fun s _=>jet s) I H
  rw [integral_div,sub_zero] at J
  have E:past zm (endpointAcceleration F zm) t=G t*zm:=(div_eq_iff zp.ne').mp J
  rw [endpoint_force_exact T L zp,forceMemory,E]
  dsimp [G]
  calc
    _=mass T L zm*(Real.exp (-t/zm)*Real.exp (t/zm))*F.d2 t:=by rw [←Real.exp_add,show -t/zm+t/zm=0 by ring,exp_zero,mul_one]
    _=_:=by field_simp [zp.ne'] <;> ring

#print axioms exact_past_force
end AdS5CFT4.Moduli.FiniteMassResponse
