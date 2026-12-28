import AdS5CFT4.Gauge.StripVacuumMinimal
/-! Genuine finite-area comparison for any two-leg strip family
of fixed positive turning depth, with true endpoint work and a
controlled boundary width/renormalized area limit. The competing
depth is arbitrary. Among these families the exact physical
turning branch gives the universal minimum; non-invariant
higher-dimensional competing surfaces are not classified. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Filter Set MeasureTheory
open scoped Topology Interval
structure StripLeg (L s ε:ℝ) where
  X : ℝ→ℝ
  DX : ℝ→ℝ
def StripLeg.Regular {L s ε:ℝ}(A:StripLeg L s ε):Prop:=
  ContinuousOn A.X (Icc ε s) ∧
  (∀z∈Ioo ε s,HasDerivAt A.X (A.DX z) z) ∧
  IntervalIntegrable A.DX volume ε s ∧
  IntervalIntegrable (fun z=>graphDensity L z (A.DX z)) volume ε s
def StripLeg.projected {L s ε:ℝ}(A:StripLeg L s ε):ℝ:=A.X s-A.X ε
def StripLeg.area {L s ε:ℝ}(A:StripLeg L s ε):ℝ:=∫z in ε..s,graphDensity L z (A.DX z)
theorem two_leg_area_bound {L s ε:ℝ}(lp:0<L)(sp:0<s)(ep:0<ε)(es:ε<s)
    (A B:StripLeg L s ε)(RA:A.Regular)(RB:B.Regular):
    L^3/s^3*(A.projected+B.projected)+2*(∫z in ε..s,radialBase L s z)≤A.area+B.area:=by
  have x:=leg_bound lp sp ep es RA.1 RA.2.1 RA.2.2.1 RA.2.2.2
  have y:=leg_bound lp sp ep es RB.1 RB.2.1 RB.2.2.1 RB.2.2.2
  unfold StripLeg.projected StripLeg.area
  linarith
theorem any_finite_strip_lower {L s w finite:ℝ}(lp:0<L)(sp:0<s)(wp:0<w)
    (A B:(ε:ℝ)→StripLeg L s ε)
    (regular:∀ᶠ ε in 𝓝[>] (0:ℝ),(A ε).Regular∧(B ε).Regular)
    (width:Tendsto (fun ε=>(A ε).projected+(B ε).projected) (𝓝[>] (0:ℝ)) (𝓝 w))
    (area:Tendsto (fun ε=>(A ε).area+(B ε).area-L^3/ε^2) (𝓝[>] (0:ℝ)) (𝓝 finite)):
    finiteArea L (turningRadius w)≤finite:=by
  have J:=(width.const_mul (L^3/s^3)).add (base_finite_limit lp sp)
  have E:L^3/s^3*w+(-3*L^3*widthConst/s^2)=depthBound L w s:=by unfold depthBound;ring
  rw [E] at J
  have K:depthBound L w s≤finite:=by
    apply le_of_tendsto_of_tendsto J area
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds sp),regular] with ε ep es rr
    have E:=two_leg_area_bound lp sp ep es (A ε) (B ε) rr.1 rr.2
    linarith
  have O:finiteArea L (turningRadius w)= -4*L^3*widthConst^3/w^2:=by
    unfold finiteArea turningRadius
    field_simp [wp.ne',width_positive.ne'] <;>ring
  rw [O]
  exact (global_depth_lower lp wp sp).trans K
#print axioms any_finite_strip_lower
end AdS5CFT4.Gauge.StripVacuum
