import AdS5CFT4.Gauge.RindlerKGEquation
/-! Actual radial change x=1−L²/r² maps the exterior to 0<x<1.
The original r³f differential operator becomes x(1−x)∂²+∂
with the genuine dimensionless frequency/mass, not a guessed Gauss
equation. All first and second chain derivatives are represented. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex Set
def compact(L r:ℝ):ℝ:=1-L^2/r^2
def compactD(L r:ℝ):ℝ:=2*L^2/r^3
def compactDD(L r:ℝ):ℝ:= -6*L^2/r^4
theorem compact_inside {L r:ℝ}(lp:0<L)(rp:L<r):compact L r∈Ioo (0:ℝ) 1:=by
  unfold compact
  have pos:0<r:=lp.trans rp
  have F:L^2<r^2:=sub_pos.mp (radicand_pos lp rp)
  constructor
  · exact sub_pos.mpr ((div_lt_one (sq_pos_of_pos pos)).mpr F)
  · linarith [div_pos (sq_pos_of_pos lp) (sq_pos_of_pos pos)]
theorem compact_jet (L:ℝ){r:ℝ}(rp:0<r):HasDerivAt (compact L) (compactD L r) r:=by
  unfold compact compactD
  have T:HasDerivAt (fun x:ℝ=>x^2) (2*r) r:=by simpa using hasDerivAt_pow 2 r
  have H:HasDerivAt (fun x:ℝ=>L^2/x^2) ((0*r^2-L^2*(2*r))/(r^2)^2) r:=
    (hasDerivAt_const r (L^2)).div T (pow_ne_zero 2 rp.ne')
  apply ((hasDerivAt_const r (1:ℝ)).sub H).congr_deriv
  field_simp [rp.ne'];ring
theorem compactD_jet (L:ℝ){r:ℝ}(rp:0<r):HasDerivAt (compactD L) (compactDD L r) r:=by
  unfold compactD compactDD
  apply ((hasDerivAt_const r (2*L^2)).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 rp.ne')).congr_deriv
  field_simp [rp.ne'];ring
structure CompactMode where
  F : ℝ→ℂ
  B : ℝ→ℂ
  C : ℝ→ℂ
  Fjet : ∀x∈Ioo (0:ℝ) 1,HasDerivAt F (B x) x
  Bjet : ∀x∈Ioo (0:ℝ) 1,HasDerivAt B (C x) x
def liftMode(L:ℝ)(lp:0<L)(D:CompactMode):RadialMode L where
  R:=fun r=>D.F (compact L r)
  B:=fun r=>(compactD L r:ℂ)*D.B (compact L r)
  C:=fun r=>(compactD L r:ℂ)^2*D.C (compact L r)+(compactDD L r:ℂ)*D.B (compact L r)
  Rjet:=by
    intro r rp
    have H:=(D.Fjet _ (compact_inside lp rp)).scomp r (compact_jet L (lp.trans rp))
    apply H.congr_deriv
    simp [Complex.real_smul]
  Bjet:=by
    intro r rp
    have H:=(compactD_jet L (lp.trans rp)).ofReal_comp
    have K:=(D.Bjet _ (compact_inside lp rp)).scomp r (compact_jet L (lp.trans rp))
    apply (H.fun_mul K).congr_deriv
    simp [Complex.real_smul];ring
def compactRow(Ω:ℂ)(ν m2 x:ℝ)(F B C:ℂ):ℂ:=
  (x:ℂ)*(1-(x:ℂ))*C+B+(Ω^2/(4*(x:ℂ))-((ν:ℂ)^2+1)/4-(m2:ℂ)/(4*(1-(x:ℂ))))*F
theorem actual_radial_transform {L r:ℝ}(lp:0<L)(rp:L<r)(D:CompactMode)(ω:ℂ)(ν M2:ℝ):
    radialRow L ω ν M2 r ((liftMode L lp D).R r) ((liftMode L lp D).B r) ((liftMode L lp D).C r)=
      4*(r:ℂ)*compactRow (ω*(L:ℂ)) ν (M2*L^2) (compact L r)
        (D.F (compact L r)) (D.B (compact L r)) (D.C (compact L r)):=by
  unfold radialRow liftMode radialWeight compactRow lapseD compactD compactDD compact lapse
  simp only
  push_cast
  have r0:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (lp.trans rp).ne'
  have l0:(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr lp.ne'
  have Q:(r:ℂ)^2-(L:ℂ)^2≠0:=by exact_mod_cast (radicand_pos lp rp).ne'
  field_simp [r0,l0,Q]
  ring
#print axioms liftMode
#print axioms actual_radial_transform
end AdS5CFT4.Gauge.Rindler
