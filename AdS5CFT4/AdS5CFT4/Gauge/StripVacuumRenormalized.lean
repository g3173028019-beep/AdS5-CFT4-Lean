import AdS5CFT4.Gauge.StripVacuumArea
/-! Common-cutoff finite area of the exact physical branch.
The rationalized subtraction is regular at the true boundary;
physical width equals 2sC. Thus renormalized strip entropy
per unit transverse area is −L³ C³/(G ℓ²), with C the actual
width integral. This is not a scaling ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Set MeasureTheory Filter
open scoped Interval Topology
def renArea (L s ε:ℝ):ℝ:=cutArea L s ε-L^3/ε^2
def finiteArea (L s:ℝ):ℝ:=-L^3*widthConst/s^2
def halfRound (t:ℝ):ℝ:= -t^4/(sqrt (1-t^6)+1)
theorem rationalized_cut {L s ε:ℝ}(lp:0<L)(sp:0<s)(ep:0<ε)(es:ε<s):
    renArea L s ε=L^3/s^2*(halfRound (ε/s)-tail (ε/s)):=by
  have H:ε/s∈Ioo (0:ℝ) 1:=⟨div_pos ep sp,(div_lt_one sp).mpr es⟩
  have A:=exact_cut_area H.1 H.2.le
  unfold renArea cutArea
  rw [A]
  unfold areaPrimitive halfRound
  have B:sqrt (1-(ε/s)^6)^2=1-(ε/s)^6:=sq_sqrt (gap_pos H).le
  have E:(sqrt (1-(ε/s)^6)-1)*(sqrt (1-(ε/s)^6)+1)= -(ε/s)^6:=by nlinarith
  have Z:0<sqrt (1-(ε/s)^6)+1:=by positivity
  have F:sqrt (1-(ε/s)^6)-1= -(ε/s)^6/(sqrt (1-(ε/s)^6)+1):=(eq_div_iff Z.ne').mpr E
  calc _=L^3/s^2*((sqrt (1-(ε/s)^6)-1)/(ε/s)^2-tail (ε/s)):=by field_simp [sp.ne',ep.ne'] <;>ring
       _=_:=by rw [F];field_simp [sp.ne',ep.ne',Z.ne'] <;>ring
theorem half_round_zero:Tendsto halfRound (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have C:ContinuousAt halfRound 0:=by
    unfold halfRound
    have A:Continuous (fun t:ℝ=>sqrt (1-t^6)+1):=by fun_prop
    exact ((continuous_id.pow 4).neg.continuousAt).div A.continuousAt (by change sqrt (1-(0:ℝ)^6)+1≠0;norm_num)
  simpa [halfRound] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem tail_zero:Tendsto tail (𝓝[>] (0:ℝ)) (𝓝 widthConst):=by
  rw [←tail_at_zero]
  have C:ContinuousWithinAt tail (Icc (0:ℝ) 1) 0:=tail_cont 0 ⟨le_rfl,zero_le_one⟩
  apply C.mono_of_mem_nhdsWithin
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨Iio 1,Iio_mem_nhds zero_lt_one,?_⟩
  intro t ht
  exact ⟨ht.2.le,ht.1.le⟩
theorem t_to_zero {s:ℝ}(sp:0<s):
    Tendsto (fun ε:ℝ=>ε/s) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  have A:ContinuousAt (fun ε:ℝ=>ε/s) 0:=(continuous_id.div_const s).continuousAt
  exact ⟨by simpa only [zero_div] using (A.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))),by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_pos hε sp⟩
theorem finite_area_limit {L s:ℝ}(lp:0<L)(sp:0<s):
    Tendsto (renArea L s) (𝓝[>] (0:ℝ)) (𝓝 (finiteArea L s)):=by
  have A:=((half_round_zero.comp (t_to_zero sp)).sub (tail_zero.comp (t_to_zero sp))).const_mul (L^3/s^2)
  have E:L^3/s^2*((0:ℝ)-widthConst)=finiteArea L s:=by unfold finiteArea;ring
  rw [E] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds sp)] with ε ep es
  exact (rationalized_cut lp sp ep es).symm
def turningRadius (width:ℝ):ℝ:=width/(2*widthConst)
theorem true_radius_pos {w:ℝ}(wp:0<w):0<turningRadius w:=by unfold turningRadius;positivity [width_positive]
theorem exact_width(w:ℝ):2*physicalX (turningRadius w) 0=w:=by
  rw [(physical_width _).1]
  unfold turningRadius
  field_simp [width_positive.ne'] <;>ring
def stripEntropy (L G w:ℝ):ℝ:=finiteArea L (turningRadius w)/(4*G)
theorem physical_strip_coefficient {L G w:ℝ}(gp:0<G)(wp:0<w):
    stripEntropy L G w= -L^3*widthConst^3/(G*w^2):=by
  unfold stripEntropy finiteArea turningRadius
  field_simp [wp.ne',width_positive.ne',gp.ne'] <;>ring
theorem actual_strip_entropy_limit {L G w:ℝ}(lp:0<L)(gp:0<G)(wp:0<w):
    Tendsto (fun ε=>renArea L (turningRadius w) ε/(4*G)) (𝓝[>] (0:ℝ))
      (𝓝 (-L^3*widthConst^3/(G*w^2))) :=by
  rw [←physical_strip_coefficient gp wp]
  exact (finite_area_limit lp (true_radius_pos wp)).div_const _
#print axioms finite_area_limit
#print axioms actual_strip_entropy_limit
end AdS5CFT4.Gauge.StripVacuum
