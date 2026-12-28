import AdS5CFT4.Moduli.SU2MonopoleRadial
/-! Cartesian derivative bridge candidate. The two composed jets
are pending due deterministic whnf and a 90s wall timeout. Raw radial
tensor algebra and independent analytical profiles are checked separately. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole
open Real
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross)
theorem actual_A_jet {K:ℝ→ℝ}{x:Vec}{kp:ℝ}(xp:x≠0)
    (dk:HasDerivAt K kp (radius x))(i j a:Fin 3):
    HasDerivAt (fun t=>actualA K (coordinate x i t) j a)
      (aJet (normal x) (gaugeProfile K (radius x)) (gaugeSlope (K (radius x)) kp (radius x)) (radius x) i j a) 0:=by
  have gf:HasDerivAt (gaugeProfile K) (gaugeSlope (K (radius x)) kp (radius x)) (radius (coordinate x i 0)):=by
    rw [coordinate_zero]
    exact gaugeProfile_jet (radius_pos xp) dk
  have nj(k:Fin 3):HasDerivAt (fun t=>normal (coordinate x i t) k) (nJet (normal x) (radius x) i k) 0:=
    actual_normal_jet xp i k
  have cj:=cross_line_jet nj (basis j) a
  have rf:HasDerivAt (fun t=>gaugeProfile K (radius (coordinate x i t)))
      (gaugeSlope (K (radius x)) kp (radius x)*normal x i) 0:=gf.comp 0 (actual_radius_jet xp i)
  have C:=rf.mul cj
  rw [coordinate_zero] at C
  change HasDerivAt (fun t=>gaugeProfile K (radius (coordinate x i t))*cross (basis j) (normal (coordinate x i t)) a)
    (gaugeSlope (K (radius x)) kp (radius x)*normal x i*cross (basis j) (normal x) a+
      gaugeProfile K (radius x)*cross (basis j) (nJet (normal x) (radius x) i) a) 0
  exact C

theorem actual_phi_jet {H:ℝ→ℝ}{x:Vec}{hp:ℝ}(xp:x≠0)
    (dh:HasDerivAt H hp (radius x))(i a:Fin 3):
    HasDerivAt (fun t=>actualPhi H (coordinate x i t) a)
      (scalarJet (normal x) (H (radius x)) hp (radius x) i a) 0:=by
  have j:HasDerivAt H hp (radius (coordinate x i 0)):=by rw [coordinate_zero];exact dh
  have rf:HasDerivAt (fun t=>H (radius (coordinate x i t))) (hp*normal x i) 0:=j.comp 0 (actual_radius_jet xp i)
  have C:=rf.mul (actual_normal_jet xp i a)
  rw [coordinate_zero] at C
  change HasDerivAt (fun t=>H (radius (coordinate x i t))*normal (coordinate x i t) a)
    (hp*normal x i*normal x a+H (radius x)*nJet (normal x) (radius x) i a) 0
  exact C

def actualF(K:ℝ→ℝ)(x:Vec)(i j:Fin 3):Vec:=fun a=>
  deriv (fun t=>actualA K (coordinate x i t) j a) 0-
  deriv (fun t=>actualA K (coordinate x j t) i a) 0+
  cross (actualA K x i) (actualA K x j) a
def actualB(K:ℝ→ℝ)(x:Vec):Fin 3→Vec:=![actualF K x 1 2,actualF K x 2 0,actualF K x 0 1]
def actualD(K H:ℝ→ℝ)(x:Vec)(i:Fin 3):Vec:=fun a=>
  deriv (fun t=>actualPhi H (coordinate x i t) a) 0+cross (actualA K x i) (actualPhi H x) a

theorem magnetic_actual {K:ℝ→ℝ}{x:Vec}{kp:ℝ}(xp:x≠0)(dk:HasDerivAt K kp (radius x))(i a:Fin 3):
    actualB K x i a= -(1-(K (radius x))^2)/(radius x)^2*normal x i*normal x a+
      kp/radius x*(δ i a-normal x i*normal x a):=by
  have eq:actualB K x=bJet (normal x) (gaugeProfile K (radius x)) (gaugeSlope (K (radius x)) kp (radius x)) (radius x):=by
    unfold actualB bJet
    have e(i j:Fin 3):actualF K x i j=fJet (normal x) (gaugeProfile K (radius x))
        (gaugeSlope (K (radius x)) kp (radius x)) (radius x) i j:=by
      funext a
      unfold actualF fJet
      rw [(actual_A_jet xp dk i j a).deriv,(actual_A_jet xp dk j i a).deriv]
      rfl
    simp only [e]
  rw [eq,raw_magnetic,normalized xp]
  unfold gaugeProfile gaugeSlope
  field_simp [(radius_pos xp).ne'];ring

theorem covariant_actual {K H:ℝ→ℝ}{x:Vec}{hp:ℝ}(xp:x≠0)(dh:HasDerivAt H hp (radius x))(i a:Fin 3):
    actualD K H x i a=hp*normal x i*normal x a+
      H (radius x)*K (radius x)/radius x*(δ i a-normal x i*normal x a):=by
  have eq:actualD K H x i=covJet (normal x) (gaugeProfile K (radius x)) (H (radius x)) hp (radius x) i:=by
    funext a
    unfold actualD covJet
    rw [(actual_phi_jet xp dh i a).deriv]
    rfl
  rw [eq,raw_covariant,normalized xp]
  unfold gaugeProfile
  field_simp [(radius_pos xp).ne'];ring

theorem actual_bogomolny {K H:ℝ→ℝ}{x:Vec}{kp hp:ℝ}(xp:x≠0)
    (dk:HasDerivAt K kp (radius x))(dh:HasDerivAt H hp (radius x))
    (k:kp= -K (radius x)*H (radius x))
    (h:hp=(1-K (radius x)^2)/radius x^2):
    actualB K x=fun i a=> -actualD K H x i a:=by
  funext i a
  rw [magnetic_actual xp dk,covariant_actual xp dh,k,h]
  ring
#print axioms magnetic_actual
#print axioms covariant_actual
#print axioms actual_bogomolny
end AdS5CFT4.Moduli.SU2Monopole
