import AdS5CFT4.Gauge.HyperbolicShockChord
import AdS5CFT4.Gauge.HyperbolicShockExpansion
/-! True original H3 shell test at every point away from the source
in its horospherical s,x,y coordinates (z=e^-s).
Use actual chord derivatives and the nonflat horizon shape trace. -/
noncomputable section
namespace AdS5CFT4.Gauge.HyperbolicShock
open AdS5CFT4.SUSY.ShockH3 Real Filter Set
open scoped Topology BigOperators
def horoChord(s x y:ℝ):ℝ:=chord x y (exp (-s))
def horoField(a s x y:ℝ):ℝ:=chordGreen a (horoChord s x y)
def gH(a s x y:ℝ)(i:Fin 3):ℝ:=
  let z:=exp (-s)
  let q:=chord x y z
  ![-z*qz x y z*chordD a q,x/z*chordD a q,y/z*chordD a q] i
def dH(a s x y:ℝ)(i:Fin 3):ℝ:=
  let z:=exp (-s)
  let q:=chord x y z
  ![(z*qz x y z)^2*chordDD a q+(z^2*qzz x y z+z*qz x y z)*chordD a q,
    (x/z)^2*chordDD a q+chordD a q/z,
    (y/z)^2*chordDD a q+chordD a q/z] i
theorem horo_chord_jets(s x y:ℝ):
    HasDerivAt (fun t=>horoChord t x y) (-(exp (-s))*qz x y (exp (-s))) s ∧
    HasDerivAt (fun t=> -(exp (-t))*qz x y (exp (-t)))
      ((exp (-s))^2*qzz x y (exp (-s))+exp (-s)*qz x y (exp (-s))) s:=by
  let z:=exp (-s)
  have hp:0<z:=exp_pos _
  obtain ⟨A,B⟩:=dz hp x y
  have J:HasDerivAt (fun t:ℝ=>exp (-t)) (-z) s:=by simpa [z] using ((hasDerivAt_id' s).neg.exp)
  constructor
  · convert A.comp s J using 1
    · rfl
    · ring
  · convert J.neg.mul (B.comp s J) using 1
    · rfl
    · dsimp [z]
      ring
private theorem chainJet(f g:ℝ→ℝ)(x d e:ℝ)
    (A:HasDerivAt f d (g x))(B:HasDerivAt g e x):HasDerivAt (fun t=>f (g t)) (d*e) x:=
  A.comp x B
theorem actual_horo_first(a s x y:ℝ)(hq:1<horoChord s x y):
    HasDerivAt (fun t=>horoField a t x y) (gH a s x y 0) s ∧
    HasDerivAt (fun t=>horoField a s t y) (gH a s x y 1) x ∧
    HasDerivAt (fun t=>horoField a s x t) (gH a s x y 2) y:=by
  let z:=exp (-s)
  have hp:0<z:=exp_pos _
  have H:=chord_jet a hq
  have Y:HasDerivAt (fun t=>chord x t z) (y/z) y:=by
    convert dx hp y x using 1
    funext t;unfold chord;ring
  refine ⟨?_,?_,?_⟩
  · have J:HasDerivAt (fun t=>horoField a t x y)
        (chordD a (horoChord s x y)*(-z*qz x y z)) s:=chainJet (chordGreen a) (fun t=>horoChord t x y) s _ _ H (horo_chord_jets s x y).1
    apply J.congr_deriv
    change _=(-z*qz x y z)*chordD a (chord x y z)
    unfold horoChord
    ring
  · have A:HasDerivAt (chordGreen a) (chordD a (chord x y z)) (chord x y z):=H
    have J:HasDerivAt (fun t=>horoField a s t y) (chordD a (chord x y z)*(x/z)) x:=chainJet (chordGreen a) (fun t=>chord t y z) x _ _ A (dx hp x y)
    apply J.congr_deriv
    change _=x/z*chordD a (chord x y z)
    ring
  · have A:HasDerivAt (chordGreen a) (chordD a (chord x y z)) (chord x y z):=H
    have J:HasDerivAt (fun t=>horoField a s x t) (chordD a (chord x y z)*(y/z)) y:=chainJet (chordGreen a) (fun t=>chord x t z) y _ _ A Y
    apply J.congr_deriv
    change _=y/z*chordD a (chord x y z)
    ring
theorem actual_horo_second(a s x y:ℝ)(hq:1<horoChord s x y):
    HasDerivAt (fun t=>gH a t x y 0) (dH a s x y 0) s ∧
    HasDerivAt (fun t=>gH a s t y 1) (dH a s x y 1) x ∧
    HasDerivAt (fun t=>gH a s x t 2) (dH a s x y 2) y:=by
  let z:=exp (-s)
  have hp:0<z:=exp_pos _
  have H:=chord_second a hq
  have Y:HasDerivAt (fun t=>chord x t z) (y/z) y:=by
    convert dx hp y x using 1
    funext t;unfold chord;ring
  refine ⟨?_,?_,?_⟩
  · have J:HasDerivAt (fun t=>chordD a (horoChord t x y)) (chordDD a (horoChord s x y)*(-z*qz x y z)) s:=
      chainJet (chordD a) (fun t=>horoChord t x y) s _ _ H (horo_chord_jets s x y).1
    have T:=((horo_chord_jets s x y).2.mul J)
    change HasDerivAt (fun t=>gH a t x y 0) _ s at T
    apply T.congr_deriv
    change _=(z*qz x y z)^2*chordDD a (chord x y z)+(z^2*qzz x y z+z*qz x y z)*chordD a (chord x y z)
    unfold horoChord
    dsimp [z]
    ring
  · have A:HasDerivAt (chordD a) (chordDD a (chord x y z)) (chord x y z):=H
    have T:=((hasDerivAt_id' x).div_const z).mul (chainJet (chordD a) (fun t=>chord t y z) x _ _ A (dx hp x y))
    change HasDerivAt (fun t=>gH a s t y 1) _ x at T
    apply T.congr_deriv
    change _=(x/z)^2*chordDD a (chord x y z)+chordD a (chord x y z)/z
    ring
  · have A:HasDerivAt (chordD a) (chordDD a (chord x y z)) (chord x y z):=H
    have T:=((hasDerivAt_id' y).div_const z).mul (chainJet (chordD a) (fun t=>chord x t z) y _ _ A Y)
    change HasDerivAt (fun t=>gH a s x t 2) _ y at T
    apply T.congr_deriv
    change _=(y/z)^2*chordDD a (chord x y z)+chordD a (chord x y z)/z
    ring
theorem horo_screen_operator(a s x y:ℝ)(hq:1<horoChord s x y):
    (∑i:Fin 3,dH a s x y i/diagH s i)+2*gH a s x y 0=
      (a^2-1)*horoField a s x y:=by
  let z:=exp (-s)
  have hp:0<z:=exp_pos _
  have H:=actual_cartesian_screen a x y hp hq
  unfold horoField horoChord
  norm_num [Fin.sum_univ_three,dH,gH,diagH]
  have K:(exp (2*s))⁻¹=exp (-s)^2:=by
    rw [←exp_neg,←exp_nat_mul]
    congr 1
    norm_num
  simp only [div_eq_mul_inv,K]
  change _ = _
  dsimp only at H
  linear_combination H
def geomHessian(a s x y:ℝ)(i j:Fin 3):ℝ:=if i=j then dH a s x y i else 0
/-- Mixed second derivatives are immaterial for this trace, and only
the true diagonal second derivatives are supplied to the contraction. -/
theorem true_selected_horizon_screen {h:ℝ}(d:Domain h)(Ap V s x y:ℝ)
    (hq:1<horoChord s x y)(a:ℝ)(ha:a^2-1=screenSq d):
    expansion (nullCoef d 0) (warp d 0) Ap (deriv (warp d) 0) (V+horoField a s x y) s (gH a s x y) (geomHessian a s x y)-
      expansion (nullCoef d 0) (warp d 0) Ap (deriv (warp d) 0) V s 0 0=0:=by
  rw [physical_jump]
  simp only [geomHessian,ite_true]
  rw [horo_screen_operator a s x y hq,ha,actual_screen d]
  ring
#print axioms actual_horo_first
#print axioms actual_horo_second
#print axioms true_selected_horizon_screen
end AdS5CFT4.Gauge.HyperbolicShock
