import AdS5CFT4.SUSY.RadialShorteningDamped

/-! Actual equality of second descendant reads forces
equality of their finite-reference damped measures.
Recover the visible primary weights by dividing the
true polynomial filter only away from its two walls. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialShortening
open Super.Gap RadialSpectralInverse Real Filter Set
open scoped Topology InnerProductSpace
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}{R:Rep side V}{wall:ℝ}(d:Packet R wall)
variable {W:Type*}[NormedAddCommGroup W][InnerProductSpace ℂ W]
variable {side':Bool}{R':Rep side' W}(f:Packet R' wall)

lemma same_damped_laplace (a t:ℝ)(T:0<a+t)
    (H:secondRead d (a+t)=secondRead f (a+t)):
    laplace (weightedSecond d a) t=laplace (weightedSecond f a) t:=by
  rw [actual_reference_shift d,actual_reference_shift f,actual_second_mass_read d T,
    actual_second_mass_read f T,H]

theorem actual_damped_spectral_inverse(a:ℝ)(A:0<a)
    (F:∀b:ℝ,{e:ℝ|e≤b∧mass d e≠0}.Finite)
    (G:∀b:ℝ,{e:ℝ|e≤b∧mass f e≠0}.Finite)
    (H:∀t:ℝ,0<t→secondRead d t=secondRead f t):
    weightedSecond d a=weightedSecond f a:=by
  have E:∀ᶠ t:ℝ in atTop,laplace (weightedSecond d a) t=laplace (weightedSecond f a) t:=by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t T
    have J:0<a+t:=by linarith
    exact same_damped_laplace d f a t J (H _ J)
  exact actual_laplace_injective (weightedSecond d a) (weightedSecond f a)
    (weightedSecond_absolute d A) (weightedSecond_absolute f A) (weightedSecond_negative d a)
    (weightedSecond_negative f a) (weightedSecond_finite d a F) (weightedSecond_finite f a G) E

lemma cancel_damped_filter(wall a e u v:ℝ)
    (H:(filter₂ wall e*u)*exp (-a*e)=(filter₂ wall e*v)*exp (-a*e))
    (N:e≠wall)(M:e≠wall+2):u=v:=by
  have S:filter₂ wall e*u=filter₂ wall e*v:=
    mul_right_cancel₀ (exp_pos (-a*e)).ne' H
  have K:filter₂ wall e≠0:=by
    unfold filter₂ κ
    intro Z
    rcases mul_eq_zero.mp Z with Z|Z
    · apply N;linarith
    · apply M;linarith
  exact mul_left_cancel₀ K S

lemma recover_long_mass (a e:ℝ)(H:weightedSecond d a e=weightedSecond f a e)
    (N:e≠wall)(M:e≠wall+2):mass d e=mass f e:=by
  have J:(filter₂ wall e*mass d e)*exp (-a*e)=
      (filter₂ wall e*mass f e)*exp (-a*e):=by
    simpa only [weightedSecond,actual_second_filter] using H
  exact cancel_damped_filter wall a e (mass d e) (mass f e) J N M

theorem actual_long_spectral_inverse
    (F:∀b:ℝ,{e:ℝ|e≤b∧mass d e≠0}.Finite)
    (G:∀b:ℝ,{e:ℝ|e≤b∧mass f e≠0}.Finite)
    (H:∀t:ℝ,0<t→secondRead d t=secondRead f t):
    ∀e:ℝ,e≠wall→e≠wall+2→mass d e=mass f e:=by
  have J:=actual_damped_spectral_inverse d f 1 zero_lt_one F G H
  intro e N M
  exact recover_long_mass d f 1 e (congrFun J e) N M

#print axioms actual_long_spectral_inverse
end AdS5CFT4.SUSY.RadialShortening
