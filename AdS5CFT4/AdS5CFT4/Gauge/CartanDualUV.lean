import AdS5CFT4.Gauge.CartanDualWard
/-! Selected exact constant boundary magnetic polarization on
AdS₅ with coordinate order (t,x,y,w,z), vanishing other external
Cartan sources here. Its dual massless B₂ has the genuine UV
logarithmic coefficient from the actual Hodge star. Compare
to old independent boundary Maxwell inverse-coupling running
in the same source units; finite local scale convention stated. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanDual
open Complex Real Finset
open AdS5CFT4.Protected.KK.ThreeForm (Slot Coeff starA signA hScale)
open CartanChiral (Idx Two)

def magField(B:ℝ):Coeff:=fun I=>if I={1,2} then (B:ℂ) else 0
def firstPair(i j:Idx):ℝ:=(if i=0∧j=3 then 1 else 0)-(if i=3∧j=0 then 1 else 0)
def dualProfile(L g B b0 μ z:ℝ):ℝ:=b0-(L/g)*B*Real.log (μ*z)
def dualPotential(L g B b0 μ z:ℝ):Two:=fun i j=>dualProfile L g B b0 μ z*firstPair i j

theorem actual_magnetic_star {L z:ℝ}(Lp:0<L)(zp:0<z)(B:ℝ):
    starA (L/z) 2 (magField B) ({0,3,4}:Slot)=(L/z*B:ℝ):=by
  have C:({0,3,4}:Slot)ᶜ=({1,2}:Slot):=by decide
  have E:signA ({1,2}:Slot)=1:=by decide
  unfold starA magField hScale
  rw [C,E,if_pos rfl]
  push_cast
  field_simp [ofReal_ne_zero.mpr Lp.ne',ofReal_ne_zero.mpr zp.ne'] <;>ring

theorem actual_other_star {L z:ℝ}(B:ℝ)(J:Slot)(h:J≠({0,3,4}:Slot)):
    starA (L/z) 2 (magField B) J=0:=by
  unfold starA magField
  have E:Jᶜ≠({1,2}:Slot):=by
    intro P
    have Q:({1,2}:Slot)ᶜ=({0,3,4}:Slot):=by decide
    exact h (by rw [←Q,←P,compl_compl])
  simp [E]

theorem actual_dual_log_jet {L g B b0 μ z:ℝ}(mp:0<μ)(zp:0<z):
    HasDerivAt (dualProfile L g B b0 μ) (-(L/g)*B/z) z:=by
  unfold dualProfile
  have D:HasDerivAt (fun z:ℝ=>μ*z) μ z:=by simpa using (hasDerivAt_id' z).const_mul μ
  apply (((D.log (by positivity:μ*z≠0)).const_mul (L/g*B)).const_sub b0).congr_deriv
  field_simp [mp.ne',zp.ne'] <;>ring

theorem actual_dual_field_component {L g B b0 μ z:ℝ}(Lp:0<L)(gp:0<g)(mp:0<μ)(zp:0<z):
    let D:=fun a i j:Idx=>if a=4 then (-(L/g)*B/z)*firstPair i j else 0
    (d2 D 0 3 4:ℂ)= -(1/(g:ℂ))*starA (L/z) 2 (magField B) ({0,3,4}:Slot):=by
  intro D
  rw [actual_magnetic_star Lp zp]
  unfold d2
  norm_num [D,firstPair]
  push_cast
  field_simp [ofReal_ne_zero.mpr gp.ne',ofReal_ne_zero.mpr zp.ne'] <;>ring

theorem actual_scale_running {L g B b0 μ ν z:ℝ}(mp:0<μ)(np:0<ν)(zp:0<z):
    dualProfile L g B b0 ν z-dualProfile L g B b0 μ z=
      -(L/g)*B*Real.log (ν/μ):=by
  unfold dualProfile
  rw [Real.log_mul np.ne' zp.ne',Real.log_mul mp.ne' zp.ne',Real.log_div np.ne' mp.ne']
  ring

theorem renormalized_source_shift {L g B b0 μ ν z:ℝ}(mp:0<μ)(np:0<ν)(zp:0<z):
    let Rμ:=dualProfile L g B b0 1 z+(L/g)*B*Real.log (μ*z)
    let Rν:=dualProfile L g B b0 1 z+(L/g)*B*Real.log (ν*z)
    Rν-Rμ=(L/g)*B*Real.log (ν/μ):=by
  intro Rμ Rν
  dsimp [Rμ,Rν]
  rw [Real.log_mul np.ne' zp.ne',Real.log_mul mp.ne' zp.ne',Real.log_div np.ne' mp.ne']
  ring

/-- At fixed mixed source combination B_ren+ρ *₄ f, the
opposite scale change of ρ is exactly the previously physical
Maxwell boundary running (selected convention). -/
theorem running_combination {L g B b0 μ ν z ρ:ℝ}(mp:0<μ)(np:0<ν)(zp:0<z):
    dualProfile L g B b0 1 z+(L/g)*B*Real.log (μ*z)+ρ*B=
    dualProfile L g B b0 1 z+(L/g)*B*Real.log (ν*z)+(ρ-(L/g)*Real.log (ν/μ))*B:=by
  rw [Real.log_mul np.ne' zp.ne',Real.log_mul mp.ne' zp.ne',Real.log_div np.ne' mp.ne']
  ring

#print axioms actual_magnetic_star
#print axioms actual_other_star
#print axioms actual_dual_log_jet
#print axioms actual_dual_field_component
#print axioms renormalized_source_shift
#print axioms running_combination
end AdS5CFT4.Gauge.CartanDual
