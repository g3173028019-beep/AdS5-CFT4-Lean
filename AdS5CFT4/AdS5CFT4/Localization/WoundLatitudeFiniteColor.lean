import AdS5CFT4.Localization.WoundLatitudeLadder
import AdS5CFT4.Localization.CircleLadderCrossSum
import AdS5CFT4.Localization.DefectWeakColor
/-! Exact finite-color Wick ladder part of the wound latitude.
The relative color factors are those of the actual fundamental Wilson
trace, not a planar rule applied to the crossing. λ=gYM²N convention. -/
noncomputable section
open Real Set MeasureTheory intervalIntegral
namespace AdS5CFT4.Localization.WoundLatitude
open CircleLadder DefectWeak
def crossLadder(ν:ℕ):ℝ:=pair13 (K ν) T/(64*π^4)
theorem cross_exact {ν:ℕ}(V:0<ν):crossLadder ν=(1-(ν:ℝ))^2/128-twoLadder ν:=by
  have J:=cross_sum (K_cont ν) (show 0≤T by unfold T;positivity)
  have G:(prim (prim (K ν)) T)=c0 ν*T^2/2:=by rw [K_modes V,prim_F,prim_G,G_end]
  rw [G] at J
  unfold crossLadder twoLadder
  unfold c0 T at *
  have P:π≠0:=pi_ne_zero
  field_simp [P]
  linear_combination 128*J
def finiteLadder(N ν:ℕ)(ζ:ℝ):ℝ:=
  (adjacent (N:=N) ζ*pair12 (K ν) T+crossed (N:=N) ζ*pair13 (K ν) T+
    nested (N:=N) ζ*pair14 (K ν) T)/(16*π^4*(N:ℝ)^2)
theorem finite_exact {N ν:ℕ}(HN:0<N)(V:0<ν)(ζ:ℝ):
    finiteLadder N ν ζ=(1-ζ/N)^2*twoLadder ν+
      (1-2*ζ*N+ζ^2)/(N:ℝ)^2*((1-(ν:ℝ))^2/128-twoLadder ν):=by
  unfold finiteLadder
  rw [adjacent_eval HN,nested_eval HN,crossed_eval HN]
  have C:=cross_exact V
  unfold crossLadder at C
  rw [show pair13 (K ν) T=64*π^4*((1-(ν:ℝ))^2/128-twoLadder ν) by
    rw [←C];field_simp [pi_ne_zero]]
  unfold cas twoLadder
  field_simp [pi_ne_zero,show (N:ℝ)≠0 by exact_mod_cast HN.ne']
  ring
#print axioms cross_exact
#print axioms finite_exact
end AdS5CFT4.Localization.WoundLatitude
