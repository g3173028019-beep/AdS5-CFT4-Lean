import AdS5CFT4.Gauge.HyperbolicShockGreen
import Mathlib.Analysis.SpecialFunctions.Arcosh
/-! Genuine generalized mass kernel in the same upper-half-space
Cartesian coordinates as the earlier m²=3 vacuum Siklos result.
The actual invariant chord derivatives are shared; mass is not. -/
noncomputable section
namespace AdS5CFT4.Gauge.HyperbolicShock
open AdS5CFT4.SUSY.ShockH3 Real
open scoped Topology
def chordGreen(a q:ℝ):ℝ:=exp (-a*arcosh q)/(4*π*S q)
def slope(a q:ℝ):ℝ:=a/S q+q/(S q)^2
def slopeD(a q:ℝ):ℝ:= -a*q/(S q)^3-(q^2+1)/(S q)^4
def chordD(a q:ℝ):ℝ:= -chordGreen a q*slope a q
def chordDD(a q:ℝ):ℝ:=chordGreen a q*((slope a q)^2-slopeD a q)
theorem chord_jet(a:ℝ){q:ℝ}(hq:1<q):
    HasDerivAt (chordGreen a) (chordD a q) q:=by
  have Q:0<S q:=root_pos hq
  have H:=((hasDerivAt_arcosh (show q∈Set.Ioi 1 from hq)).const_mul (-a)).exp
  have J:=((droot hq).const_mul (4*π))
  have H0:4*π*S q≠0:=by positivity
  convert H.div J H0 using 1
  · rfl
  · unfold chordD chordGreen slope
    unfold S at Q ⊢
    field_simp [pi_ne_zero,Q.ne'] <;>ring
theorem slope_jet(a:ℝ){q:ℝ}(hq:1<q):
    HasDerivAt (slope a) (slopeD a q) q:=by
  have W:0<S q:=root_pos hq
  have A:HasDerivAt (fun x=>a/S x) (-(a*q)/(S q)^3) q:=by
    convert (hasDerivAt_const q a).div (droot hq) W.ne' using 1
    field_simp [W.ne'] <;>ring
  have B:=((hasDerivAt_id' q).div ((droot hq).pow 2) (pow_ne_zero _ W.ne'))
  convert A.add B using 1
  · rfl
  · unfold slopeD
    simp only [Pi.pow_apply]
    field_simp [W.ne']
    ring_nf
    rw [show S q^3=S q*(S q)^2 by ring,root_sq hq]
    ring
theorem chord_second(a:ℝ){q:ℝ}(hq:1<q):
    HasDerivAt (chordD a) (chordDD a q) q:=by
  convert (chord_jet a hq).neg.mul (slope_jet a hq) using 1
  · rfl
  · unfold chordDD chordD
    simp only [Pi.neg_apply]
    ring
theorem chord_ode(a:ℝ){q:ℝ}(hq:1<q):
    (q^2-1)*chordDD a q+3*q*chordD a q=(a^2-1)*chordGreen a q:=by
  have N:0<S q:=root_pos hq
  have R:=root_sq hq
  unfold chordDD chordD slope slopeD
  rw [←R]
  field_simp [N.ne']
  ring_nf
  rw [R]
  ring
theorem actual_cartesian_screen(a x y:ℝ){z:ℝ}(hz:0<z)(hq:1<chord x y z):
    let q:=chord x y z
    z^2*(chordDD a q*(x/z)^2+chordD a q/z+
      (chordDD a q*(y/z)^2+chordD a q/z)+(chordDD a q*(qz x y z)^2+chordD a q*qzz x y z))-
      z*chordD a q*qz x y z=(a^2-1)*chordGreen a q:=by
  dsimp only
  obtain ⟨E,D⟩:=coordinates hz x y
  linear_combination chordDD a (chord x y z)*E+chordD a (chord x y z)*D+chord_ode a hq
theorem radial_match(a:ℝ){ρ:ℝ}(hp:0<ρ):chordGreen a (cosh ρ)=radialGreen a ρ:=by
  have H:S (cosh ρ)=sinh ρ:=by
    unfold S
    rw [←Real.sinh_sq,Real.sqrt_sq (sinh_pos_iff.mpr hp).le]
  unfold chordGreen radialGreen
  rw [H,arcosh_cosh hp.le]
#print axioms chord_jet
#print axioms chord_second
#print axioms actual_cartesian_screen
#print axioms radial_match
end AdS5CFT4.Gauge.HyperbolicShock
