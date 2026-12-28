import AdS5CFT4.Moduli.D3FullBlackQuasilocal
/-! Genuine large-cutoff Hamiltonian energy with the flat
isometric spatial reference. The finite redshift and the
radial asymptotic square-root correction are kept until
after the exact subtraction, not discarded before taking
the asymptotically flat boundary limit. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real Filter
open scoped Topology
def totalEnergy (G C B:ℝ):ℝ:=π^2/(16*G)*(5*B+4*C)
theorem f_deficit {B z:ℝ}(zp:0<z)(b:B<z^4):
    z^4*(1-sqrt (blackf B z))=B/(1+sqrt (blackf B z)):=by
  have hp:=blackf_pos zp b
  have eq:=sq_sqrt hp.le
  apply (eq_div_iff (show 1+sqrt (blackf B z)≠0 by positivity)).mpr
  calc _=z^4*(1-(sqrt (blackf B z))^2):=by ring
    _=_:=by rw [eq];unfold blackf;field_simp [zp.ne'];ring
theorem normalized_p {C z:ℝ}(Cp:0<C)(zp:0<z):
    z^4*(z*p C z)=C/(1+C/z^4):=by
  unfold p
  have H:0<1+C/z^4:=by positivity
  field_simp [zp.ne',show z^4+C≠0 by positivity,H.ne'] <;>ring
theorem energy_regular_formula {G L C B z:ℝ}(Gp:0<G)(lp:0<L)(Cp:0<C)(zp:0<z)(b:B<z^4):
    cutoffEnergy G L C B z=
      π^2/(8*G)*sqrt (blackf B z)*(5*B/(1+sqrt (blackf B z))+
        2*C/(1+C/z^4)*sqrt (blackf B z)):=by
  rw [actual_cutoff_energy Gp lp Cp zp b]
  calc _=π^2/(8*G)*sqrt (blackf B z)*
      (5*(z^4*(1-sqrt (blackf B z)))+2*(z^4*(z*p C z))*sqrt (blackf B z)):=by ring
    _=_:=by rw [f_deficit zp b,normalized_p Cp zp];ring
theorem inverse_four_limit(B:ℝ):
    Tendsto (fun z:ℝ=>B/z^4) atTop (𝓝 0):=by
  have t:=((tendsto_inv_atTop_zero:Tendsto (fun z:ℝ=>z⁻¹) atTop (𝓝 0)).pow 4).const_mul B
  simpa [div_eq_mul_inv,inv_pow] using t
theorem true_blackf_limit(B:ℝ):Tendsto (blackf B) atTop (𝓝 1):=by
  unfold blackf
  simpa using tendsto_const_nhds.sub (inverse_four_limit B)
theorem exact_total_energy_limit {G L C B:ℝ}(Gp:0<G)(lp:0<L)(Cp:0<C):
    Tendsto (cutoffEnergy G L C B) atTop (𝓝 (totalEnergy G C B)):=by
  have v:Tendsto (fun z=>sqrt (blackf B z)) atTop (𝓝 1):=by
    simpa [Function.comp_def] using continuous_sqrt.continuousAt.tendsto.comp (true_blackf_limit B)
  have q:Tendsto (fun z=>5*B/(1+sqrt (blackf B z))) atTop (𝓝 (5*B/2)):=by
    have Q0 := (tendsto_const_nhds (x:=5*B)).div (tendsto_const_nhds.add v) (by norm_num:1+(1:ℝ)≠0)
    change Tendsto (fun z=>5*B/(1+sqrt (blackf B z))) atTop (𝓝 (5*B/(1+1))) at Q0
    norm_num at Q0 ⊢
    exact Q0
  have w:Tendsto (fun z:ℝ=>2*C/(1+C/z^4)) atTop (𝓝 (2*C)):=by
    have W0:=(tendsto_const_nhds (x:=2*C)).div
      (tendsto_const_nhds.add (inverse_four_limit C)) (by norm_num:1+(0:ℝ)≠0)
    change Tendsto (fun z:ℝ=>2*C/(1+C/z^4)) atTop (𝓝 (2*C/(1+0))) at W0
    simpa using W0
  have t:=((tendsto_const_nhds (x:=π^2/(8*G))).mul v).mul (q.add (w.mul v))
  have eq:π^2/(8*G)*1*(5*B/2+2*C*1)=totalEnergy G C B:=by unfold totalEnergy;ring
  rw [eq] at t
  apply t.congr'
  have p:Tendsto (fun z:ℝ=>z^4) atTop atTop:=tendsto_pow_atTop (by decide)
  filter_upwards [eventually_gt_atTop (0:ℝ),p.eventually (eventually_gt_atTop B)] with z zp hz
  exact (energy_regular_formula Gp lp Cp zp hz).symm
#print axioms exact_total_energy_limit
end AdS5CFT4.Moduli.FullBlackD3
