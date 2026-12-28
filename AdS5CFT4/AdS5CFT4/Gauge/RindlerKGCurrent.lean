import AdS5CFT4.Gauge.RindlerKGMode
/-! Actual canonical scalar current obtained from the inverse and
volume of the identified AdS5 boost wedge. Local equality to explicit
separated coordinates, including radial neighborhood regularity. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Complex Real Filter Set
open scoped Topology
structure RadialMode(L:ℝ) where
  R : ℝ→ℂ
  B : ℝ→ℂ
  C : ℝ→ℂ
  Rjet : ∀r>L,HasDerivAt R (B r) r
  Bjet : ∀r>L,HasDerivAt B (C r) r
def rawCurrent(L:ℝ)(ω:ℂ)(ν:ℝ)(R:ℝ→ℂ)(q:Idx→ℝ)(i:Idx):ℂ:=
  originalFlux L (q 1) (q 2) (actualGradient ω ν R q) i
def spatialWeight(s:ℝ):ℂ:=((Real.exp s)^2:ℝ)
def radialWeight(L r:ℝ):ℂ:=(r^3*lapse L r:ℝ)
def lapseD(L r:ℝ):ℝ:=2*r/L^2
theorem lapseD_jet(L r:ℝ):HasDerivAt (lapse L) (lapseD L r) r:=by
  unfold lapse lapseD
  simpa using (((hasDerivAt_pow 2 r).sub_const (L^2)).div_const (L^2))
theorem radial_weight_jet(L r:ℝ):
    HasDerivAt (radialWeight L) ((3*r^2*lapse L r+r^3*lapseD L r:ℝ):ℂ) r:=by
  unfold radialWeight
  exact ((hasDerivAt_pow 3 r).fun_mul (lapseD_jet L r)).ofReal_comp
theorem spatial_weight_jet(s:ℝ):HasDerivAt spatialWeight (2*spatialWeight s) s:=by
  unfold spatialWeight
  have H:=((Real.hasDerivAt_exp s).pow 2).ofReal_comp
  convert H using 1
  norm_num;ring
def separatedCurrent(L:ℝ)(ω:ℂ)(ν:ℝ)(R B:ℝ→ℂ)(q:Idx→ℝ):Idx→ℂ:=
  ![-(q 1:ℂ)^3*spatialWeight (q 2)/(lapse L (q 1):ℂ)*timeCoeff ω*field ω ν R q,
    radialWeight L (q 1)*spatialWeight (q 2)*timeFactor ω (q 0)*B (q 1)*hypFactor ν (q 2),
    (q 1:ℂ)*spatialWeight (q 2)*hypCoeff ν*field ω ν R q,0,0]
theorem actual_current {L:ℝ}{ω:ℂ}{ν:ℝ}{q:Idx→ℝ}(lp:0<L)(rp:L<q 1)(D:RadialMode L):
    rawCurrent L ω ν D.R q=separatedCurrent L ω ν D.R D.B q:=by
  ext i
  unfold rawCurrent
  rw [actual_gradient (D.Rjet _ rp),flux_original lp rp]
  fin_cases i <;>norm_num [separatedCurrent,volumeDensity,inverseDiag,modeGradient,spatialWeight,radialWeight]
  · push_cast
    simp only [div_eq_mul_inv];ring
  · push_cast
    ring
  · push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (lp.trans rp).ne'] <;>ring
theorem current_germ {L:ℝ}{ω:ℂ}{ν:ℝ}{q:Idx→ℝ}(lp:0<L)(rp:L<q 1)(D:RadialMode L)(i:Idx):
    (fun x=>rawCurrent L ω ν D.R (coordinate q i x) i)=ᶠ[𝓝 (q i)]
      (fun x=>separatedCurrent L ω ν D.R D.B (coordinate q i x) i):=by
  have H:∀ᶠ x in 𝓝 (q i),L<coordinate q i x 1:=by
    by_cases E:i=1
    · subst i
      filter_upwards [Ioi_mem_nhds rp] with x hx
      simpa [coordinate] using hx
    · filter_upwards [] with x
      simpa [coordinate,Ne.symm E] using rp
  filter_upwards [H] with x hx
  rw [actual_current lp hx D]
#print axioms actual_current
#print axioms current_germ
end AdS5CFT4.Gauge.Rindler
