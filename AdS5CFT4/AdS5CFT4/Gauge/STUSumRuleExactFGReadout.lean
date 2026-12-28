import AdS5CFT4.Gauge.STUSumRuleExactFGMap
/-! Read the physical coefficient in the exact normalized FG
coordinate squared, not in a fixed polynomial trial chart.
Old u=z², new uFG=ζ². The first terms cancel and uFG/u→1,
so the independently computed second coefficient is identical
to the previously verified polynomial FG jets. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUSumRule
open Real Filter Set AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.RenyiDisplacement
open scoped Topology
def exactSpace(Q:Charge)(M u:ℝ):ℝ:=scaleFG Q M u*(Harm Q u)^(1/3:ℝ)
def exactTime(Q:Charge)(M u:ℝ):ℝ:=scaleFG Q M u*discOld Q M u*(Harm Q u)^(-2/3:ℝ)
theorem exact_space_jet(Q:Charge)(M:ℝ):Jet2 (exactSpace Q M) 1 0 (b4 Q M):=by
  unfold exactSpace
  convert (scaleFG_jet Q M).mul ((Harm_old_jet Q).unitPower (1/3)) using 1
  all_goals try simp only [g1,g2,b4,S1,S2,spread]
  all_goals ring
theorem exact_time_jet(Q:Charge)(M:ℝ):Jet2 (exactTime Q M) 1 0 (-a4 Q M):=by
  unfold exactTime
  convert ((scaleFG_jet Q M).mul (D_old_jet Q M)).mul ((Harm_old_jet Q).unitPower (-2/3)) using 1
  all_goals try simp only [g1,g2,a4,S1,S2,spread]
  all_goals ring
theorem actual_FG_local_radial(Q:Charge)(M:ℝ):
    ∀ᶠ u:ℝ in 𝓝[>] 0,
      0<coordFG Q M u ∧ 0<deriv (coordFG Q M) u ∧
      (G Q M u)^2/(4*u^2)/(deriv (coordFG Q M) u)^2=1/(4*(coordFG Q M u)^2):=by
  have J:=true_coord_jet Q M
  have H:good Q M∈𝓝 0:=(good_open Q M).mem_nhds (good_zero Q M)
  filter_upwards [J.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))),mem_nhdsWithin_of_mem_nhds H,self_mem_nhdsWithin (s:=Ioi (0:ℝ))]
    with u ju gu up
  have P:0<u:=up
  have Gp:0<G Q M u:=by unfold G;positivity [rpow_pos_of_pos gu.1 (1/6),rpow_pos_of_pos gu.2 (-1/2)]
  have F:0<scaleFG Q M u:=exp_pos _
  rw [ju.deriv]
  refine ⟨mul_pos P F,mul_pos F Gp,?_⟩
  unfold coordFG
  field_simp [P.ne',F.ne',Gp.ne']
  <;>ring
theorem exact_second_readout {f:ℝ→ℝ}{Q:Charge}{M c:ℝ}(F:Jet2 f 1 0 c):
    Tendsto (fun u=>(f u-1)/(coordFG Q M u)^2) (𝓝[>] (0:ℝ)) (𝓝 c):=by
  have D:=F.divided_jet
  have L:=D.tendsto_slope_zero_right
  have E:Tendsto (fun u=>(f u-1)/u^2) (𝓝[>] (0:ℝ)) (𝓝 c):=by
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with u hu
    have un:(u:ℝ)≠0:=(show 0<u from hu).ne'
    simp [Jet2.divided,un,smul_eq_mul]
    field_simp [un]
    <;>ring
  have C: Tendsto (scaleFG Q M) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    have T:=(scaleFG_jet Q M).first.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa [(scaleFG_jet Q M).value] using T
  have T:=E.div (C.pow 2) (by norm_num)
  simp only [one_pow,div_one] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with u hu
  unfold coordFG
  rw [mul_pow]
  simp only [Pi.div_apply]
  ring
theorem exact_physical_uv (Q:Charge)(M:ℝ):
    Tendsto (fun u=>(exactSpace Q M u-1)/(coordFG Q M u)^2) (𝓝[>] (0:ℝ)) (𝓝 (b4 Q M))∧
    Tendsto (fun u=>(exactTime Q M u-1)/(coordFG Q M u)^2) (𝓝[>] (0:ℝ)) (𝓝 (-a4 Q M)):=
  ⟨exact_second_readout (exact_space_jet Q M),exact_second_readout (exact_time_jet Q M)⟩
#print axioms actual_FG_local_radial
#print axioms exact_physical_uv
end AdS5CFT4.Gauge.STUSumRule
