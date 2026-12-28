import AdS5CFT4.Gauge.STUIncoherentMatrix
/-! Physical ordered UV/DC for arbitrary real source vector. The
UV spectral work includes the full metric-shift current, the latter
vanishes at infinity under normalizable boundary condition. Matched
ingoing finite-frequency family continuous at zero is explicit input.
The regular real symmetric matrix is recovered by polarization; no
claim of full AC existence or removal of the separate Drude delta. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Real Filter Set AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
def measuredPower {Q:Charge}{M h ω:ℝ}(a:Mode Q M h ω)(G:ℝ)(Vr Vi:ℝ→ℝ)(r:ℝ):ℝ:=
 -(power a r+∑i:Fin 3,(density Q M r i*(a.u r i*Vi r-a.v r i*Vr r)))/(16*π*G*ω)
theorem actual_UV_power {Q:Charge}{G h ω:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(gp:0<G)(wn:ω≠0)
    (a:Mode Q (horizonM Q h) h ω)(src:Vec)(Vr Vi:ℝ→ℝ)
    (U:∀i,Tendsto (fun r=>a.u r i) atTop (𝓝 (src i)))
    (V:∀i,Tendsto (fun r=>a.v r i) atTop (𝓝 0))
    (RU:Tendsto Vr atTop (𝓝 0))(RV:Tendsto Vi atTop (𝓝 0)):
    Tendsto (measuredPower a G Vr Vi) atTop
      (𝓝 (∑i:Fin 3,sigmaH Q G h i*(a.u h i^2+a.v h i^2))):=by
  have mp:=horizonM_pos hp qp
  have D(i:Fin 3):
      Tendsto (fun r=>density Q (horizonM Q h) r i*(a.u r i*Vi r-a.v r i*Vr r)) atTop (𝓝 0):=by
    have T := (((U i).mul RV).sub ((V i).mul RU)).const_mul (2*sqrt (horizonM Q h)*sqrt (Q i))
    simp only [mul_zero,sub_zero] at T
    apply T.congr'
    filter_upwards [eventually_ge_atTop h] with r hr
    rw [(physical_coefficients mp (lt_of_lt_of_le hp hr) qp i).1]
  have J:Tendsto (fun r=>∑i:Fin 3,(density Q (horizonM Q h) r i*(a.u r i*Vi r-a.v r i*Vr r))) atTop (𝓝 0):=by
    simpa [Fin.sum_univ_three] using ((D 0).add (D 1)).add (D 2)
  have H:Tendsto (power a) atTop (𝓝 (-ω*(∑i:Fin 3,alpha Q h i*(a.u h i^2+a.v h i^2)))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop h] with r hr
    exact (actual_horizon_power a hr hp qp).symm
  have T:=((H.add J).neg).div_const (16*π*G*ω)
  simp only [add_zero] at T
  have E: -(-ω*(∑i:Fin 3,alpha Q h i*(a.u h i^2+a.v h i^2)))/(16*π*G*ω)=
      ∑i:Fin 3,sigmaH Q G h i*(a.u h i^2+a.v h i^2):=by
    simp_rw [←actual_alpha_normalization gp hp qp]
    norm_num [Fin.sum_univ_three]
    field_simp [wn,gp.ne',pi_ne_zero]
    <;>ring
  rw [E] at T
  exact T
theorem actual_ordered_DC {Q:Charge}{G h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(gp:0<G)
    (a:(ω:ℝ)→Mode Q (horizonM Q h) h ω)(src:Vec)(Vr Vi:ℝ→ℝ→ℝ)
    (uv:∀ω:ℝ,ω≠0→(∀i,Tendsto (fun r=>(a ω).u r i) atTop (𝓝 (src i)))∧
      (∀i,Tendsto (fun r=>(a ω).v r i) atTop (𝓝 0))∧Tendsto (Vr ω) atTop (𝓝 0)∧Tendsto (Vi ω) atTop (𝓝 0))
    (U:∀i,Tendsto (fun ω=>(a ω).u h i) (𝓝[≠] 0) (𝓝 (modeA Q src h i)))
    (V:∀i,Tendsto (fun ω=>(a ω).v h i) (𝓝[≠] 0) (𝓝 0)):
    Tendsto (fun ω:ℝ=>limUnder atTop (measuredPower (a ω) G (Vr ω) (Vi ω))) (𝓝[≠] 0)
      (𝓝 (absorption Q G h src)):=by
  have J(i:Fin 3):Tendsto (fun ω:ℝ=>sigmaH Q G h i*((a ω).u h i^2+(a ω).v h i^2)) (𝓝[≠] 0)
      (𝓝 (sigmaH Q G h i*(modeA Q src h i)^2)):=by
    simpa using (((U i).pow 2).add ((V i).pow 2)).const_mul (sigmaH Q G h i)
  have T:Tendsto (fun ω:ℝ=>∑i:Fin 3,sigmaH Q G h i*((a ω).u h i^2+(a ω).v h i^2)) (𝓝[≠] 0)
      (𝓝 (absorption Q G h src)):=by
    simpa [absorption,Fin.sum_univ_three] using ((J 0).add (J 1)).add (J 2)
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with ω H
  have N:ω≠0:=H
  obtain ⟨U0,V0,R0,I0⟩:=uv ω N
  exact (actual_UV_power hp qp gp N (a ω) src (Vr ω) (Vi ω) U0 V0 R0 I0).limUnder_eq.symm
#print axioms actual_UV_power
#print axioms actual_ordered_DC
end AdS5CFT4.Gauge.STUIncoherent
