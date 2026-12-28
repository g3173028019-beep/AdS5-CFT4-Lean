import AdS5CFT4.Protected.TenGreenLorentzianChord
/-! The actual local future time-coordinate pullback of the measured
ten-dimensional lightcone jump. This is a genuine inverse-chord
Jacobian, not simply substituting δ'''(q(t)) as an ordinary
function. Test support stays away from the coincident/critical root. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Lorentzian
open Real Filter MeasureTheory Set Function
open scoped Topology

def chordTime(D t:ℝ):ℝ:=D^2-t^2

lemma future_chord_image(D:ℝ):
 chordTime D '' Ioi (0:ℝ)=Iio (D^2):=by
 ext q
 constructor
 · rintro ⟨t,ht,rfl⟩
   change D^2-t^2<D^2
   exact sub_lt_self _ (sq_pos_of_pos (show 0<t from ht))
 · intro hq
   have P:0<D^2-q:=sub_pos.mpr (show q<D^2 from hq)
   refine ⟨sqrt (D^2-q),sqrt_pos.mpr P,?_⟩
   unfold chordTime
   rw [sq_sqrt P.le]
   ring

lemma actual_chord_jet(D t:ℝ):HasDerivAt (chordTime D) (-2*t) t:=by
 unfold chordTime
 convert ((hasDerivAt_id t).pow 2).const_sub (D^2) using 1 <;>simp <;>ring

lemma future_chord_inj(D:ℝ):InjOn (chordTime D) (Ioi (0:ℝ)):=by
 intro a ha b hb h
 unfold chordTime at h
 have A:0<a:=ha
 have B:0<b:=hb
 nlinarith [sq_nonneg (a-b)]

/-- Positive-time coordinate pullback of exactly the same scalar
test and original physical complex kernel. The factor 2t is the
actual absolute Jacobian |dq/dt| in this branch. -/
def timeTestIntegral(ρ z D:ℝ)(F:ChordTest)(e:ℝ):ℝ:=
 ∫t in Ioi (0:ℝ),(2*t)*F.f0 (chordTime D t)*(physicalAnalytic ρ z e (chordTime D t)).im

theorem actual_future_time_transform(ρ z D:ℝ)(F:ChordTest)(e:ℝ)(hR:F.R<D^2):
 timeTestIntegral ρ z D F e=∫q:ℝ,F.f0 q*(physicalAnalytic ρ z e q).im:=by
 let W:ℝ→ℝ:=fun q=>F.f0 q*(physicalAnalytic ρ z e q).im
 have H:=integral_image_eq_integral_abs_deriv_smul
   (s:=Ioi (0:ℝ)) (f:=chordTime D) measurableSet_Ioi
   (fun x _=>(actual_chord_jet D x).hasDerivWithinAt) (future_chord_inj D) W
 rw [future_chord_image] at H
 have C:support W⊆Iio (D^2):=by
   intro q hq
   have A: q∈support F.f0:=by
     rw [mem_support] at hq ⊢
     intro E;exact hq (by simp [W,E])
   exact ((F.support_f0 A).2).trans_lt hR
 rw [←integral_indicator measurableSet_Iio,indicator_eq_self.2 C] at H
 unfold timeTestIntegral
 rw [H]
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 have P:0<t:=ht
 dsimp [W]
 rw [abs_of_neg (show (-2*t:ℝ)<0 by linarith)]
 ring

/-- True tested physical future-time jump for compact support in the
nondegenerate invariant coordinate. The chosen time tests are
2t·f(D²−t²), so cut roots and the endpoint t=0 are excluded. -/
theorem normalized_future_time_jump(ρ z D:ℝ)(F:ChordTest)(hR:F.R<D^2):
 Tendsto (timeTestIntegral ρ z D F) (𝓝[>] 0)
    (𝓝 (-(ρ^4*z^4)/(4*π^4)*F.f3 0)):=by
 apply (normalized_lightcone_jump ρ z F).congr
 intro e
 exact (actual_future_time_transform ρ z D F e hR).symm

#print axioms future_chord_image
#print axioms actual_future_time_transform
#print axioms normalized_future_time_jump
end AdS5CFT4.Protected.TenGreen.Lorentzian
