import AdS5CFT4.Perturbative.CorrelatorNullDoubleBox
import AdS5CFT4.Perturbative.CorrelatorNullLimit

/-! The two-loop identity also holds as an actual pointwise external
null limit, on the regular insertion patch. The y,z integration,
its IR regulator, and singular coincidence limits are excluded. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNull
open FourMass Finset Filter
open scoped Topology

theorem point6_cont(y z:V ℂ)(i:Fin 6):Continuous (fun x:X=>point6 x y z i):=by
  fin_cases i <;>simp [point6] <;>fun_prop

theorem W6_cont(y z:V ℂ)(i j:Fin 6):Continuous (fun x:X=>W6 x y z i j):=by
  have A:=point6_cont y z i
  have B:=point6_cont y z j
  unfold W6 FourMass.dist FourMass.sq dot
  simp only [Pi.sub_apply]
  fun_prop

theorem numerator_cont(y z:V ℂ)(p:Equiv.Perm (Fin 6)):
    Continuous (fun x:X=>numerator (W6 x y z) p):=by
  unfold numerator
  exact continuous_finsetProd _ (fun i _=>W6_cont y z _ _)

theorem orbit_cont(y z:V ℂ):Continuous (fun x:X=>literalOrbit (W6 x y z)):=by
  unfold literalOrbit
  exact (continuous_finsetSum _ (fun p _=>numerator_cont y z p)).const_mul (1/48)

theorem two_canceled_cont(h:Harm)(x:X)(y z:V ℂ)(κ:ℂ)
    (Y:spokes x y≠0)(Z:spokes x z≠0)(C:FourMass.dist y z≠0):
    ContinuousAt (fun x:X=>canceledRatio2 h x y z κ) x:=by
  have A:Continuous (fun x:X=>2*(Rpoly h x/HP h)):=
    ((Rpoly_cont h).div_const (HP h)).const_mul 2
  have B:Continuous (fun x:X=>κ^2/2*literalOrbit (W6 x y z)):=
    (orbit_cont y z).const_mul (κ^2/2)
  have D:Continuous (fun x:X=>spokes x y*spokes x z*FourMass.dist y z):=
    ((spokes_cont y).mul (spokes_cont z)).mul continuous_const
  have E:ContinuousAt (fun x:X=>κ^2/2*literalOrbit (W6 x y z)/
      (spokes x y*spokes x z*FourMass.dist y z)) x:=
    B.continuousAt.div D.continuousAt (mul_ne_zero (mul_ne_zero Y Z) C)
  exact A.continuousAt.mul E

theorem actual_two_loop_null_limit {α:Type*}(l:Filter α)(q:α→X)(x:X)
    (h:Harm)(y z:V ℂ)(κ₀ κ₁:ℂ)(dA:ℕ)
    (Q:Tendsto q l (𝓝 x))(E:∀ᶠ a in l,external (q a)≠0)
    (C:(dA:ℂ)≠0)(K:κ₀≠0)(H:HP h≠0)(Y:spokes x y≠0)
    (Z:spokes x z≠0)(S:FourMass.dist y z≠0)(N:nullEdge x):
    Tendsto (fun a=>corr2 h (q a) y z κ₀ κ₁ dA/born (edgeCov h (q a) κ₀) dA)
      l (𝓝 (amplitude1 x y κ₁*amplitude1 x z κ₁+2*symAmplitude2 x y z κ₁)):=by
  have A: Tendsto (fun a=>canceledRatio2 h (q a) y z κ₁) l
      (𝓝 (canceledRatio2 h x y z κ₁)):=
      (two_canceled_cont h x y z κ₁ Y Z S).tendsto.comp Q
  rw [two_loop_square_integrand h x y z κ₁ N H Y Z S] at A
  apply A.congr'
  filter_upwards [E] with a ha
  exact (actual_offshell_ratio2 h (q a) y z κ₀ κ₁ dA C K H ha).symm

#print axioms actual_two_loop_null_limit
end AdS5CFT4.Perturbative.CorrelatorNull
