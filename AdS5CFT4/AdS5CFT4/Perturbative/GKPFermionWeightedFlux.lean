import AdS5CFT4.Perturbative.GKPFermionTracePhysical

/-! True all-frequency positive weighted-flux form of the finite-modulus
folded GKP scalar GS fermion partner. This is a change of coordinates
on the measured second-order physical orbit, not a new spectral model. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set MeasureTheory Filter
open scoped Topology Interval
open AdS5CFT4.Perturbative.StringLax.Ordered
set_option backward.isDefEq.respectTransparency false

def weightedGen(p:Modulus)(s h x:ℝ):Op Pair:=
  (((zeroWave p s x)^2)⁻¹•sndL).prod ((h*(zeroWave p s x)^2)•fstL)

theorem weightedGen_read(p:Modulus)(s h x:ℝ)(z:Pair):
    weightedGen p s h x z=(((zeroWave p s x)^2)⁻¹*z.2,h*(zeroWave p s x)^2*z.1):=by
  rfl

theorem weightedGen_cont(p:Modulus)(s h:ℝ):Continuous (weightedGen p s h):=by
  have U:Continuous (zeroWave p s):=continuous_iff_continuousAt.mpr
    (fun x=>(zero_wave_jet p s x).continuousAt)
  unfold weightedGen
  have A:Continuous (fun x:ℝ=>((zeroWave p s x)^2)⁻¹ • sndL):=
    ((U.pow 2).inv₀ (fun x=>pow_ne_zero _ (zero_wave_pos p s x).ne')).smul continuous_const
  have B:Continuous (fun x:ℝ=>(h*(zeroWave p s x)^2) • fstL):=
    (continuous_const.mul (U.pow 2)).smul continuous_const
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (A.prodMk B)

def weightedCoord(p:Modulus)(s x:ℝ)(y:Pair):Pair:=
    (y.1/zeroWave p s x,zeroWave p s x*y.2-zeroVelocity p s x*y.1)

def weightedOrbit(p:Modulus)(s h:ℝ)(e:Pair)(x:ℝ):Pair:=
    weightedCoord p s x (physicalOrbit p s h e x)

theorem weighted_basis_initial(p:Modulus)(s:ℝ)(e:Pair):
    weightedCoord p s 0 (physicalPair p s 0 e)=e:=by
  unfold weightedCoord physicalPair
  rw [second_wave_zero,second_velocity_zero]
  have W:=actual_wronskian p s 0
  rw [second_wave_zero,second_velocity_zero, mul_zero,sub_zero] at W
  have N:zeroWave p s 0≠0:=(zero_wave_pos p s 0).ne'
  apply Prod.ext
  · simp [N]
  · change zeroWave p s 0*(zeroVelocity p s 0*e.1+zeroWave p (-s) 0*e.2)-
      zeroVelocity p s 0*(zeroWave p s 0*e.1+0*e.2)=e.2
    calc _ = (zeroWave p s 0*zeroWave p (-s) 0)*e.2:=by ring
         _ = e.2:=by rw [W,one_mul]

theorem weighted_initial(p:Modulus)(s h:ℝ)(e:Pair):
    weightedOrbit p s h e 0=e:=by
  rw [weightedOrbit,physical_initial,weighted_basis_initial]

theorem weighted_final(p:Modulus)(s h:ℝ)(e:Pair):
    weightedOrbit p s h e (2*π)=monodromyCoordinates p s h e:=by
  unfold weightedOrbit
  rw [physical_final]
  have U:=zero_wave_period p s 0
  have V:=zero_velocity_period p s 0
  rw [zero_add] at U V
  unfold weightedCoord
  rw [U,V]
  exact weighted_basis_initial p s _

theorem weighted_orbit_jet(p:Modulus){s:ℝ}(S:s^2=1)(h:ℝ)(e:Pair){x:ℝ}(X:x∈Icc 0 (2*π)):
    HasDerivWithinAt (weightedOrbit p s h e)
      (weightedGen p s h x (weightedOrbit p s h e x)) (Icc 0 (2*π)) x:=by
  let y:=physicalOrbit p s h e
  have J:=physical_orbit_jet p S h e X
  have Y1:HasDerivWithinAt (fun z=>(y z).1) (y x).2 (Icc 0 (2*π)) x:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x J
  have Y2:HasDerivWithinAt (fun z=>(y z).2) ((fermionV p s x+h)*(y x).1) (Icc 0 (2*π)) x:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x J
  have U:=(zero_wave_jet p s x).hasDerivWithinAt (s:=Icc 0 (2*π))
  have V:=(zero_wave_second p S x).hasDerivWithinAt (s:=Icc 0 (2*π))
  have A:=Y1.div U (zero_wave_pos p s x).ne'
  have B:=(U.mul Y2).sub (V.mul Y1)
  convert A.prodMk B using 1
  · rfl
  · rw [weightedGen_read]
    unfold weightedOrbit weightedCoord
    dsimp [y]
    ext
    · field_simp [(zero_wave_pos p s x).ne']
      <;> ring
    · field_simp [(zero_wave_pos p s x).ne']
      <;> ring

theorem actual_weighted_transfer(p:Modulus){s:ℝ}(S:s^2=1)(h:ℝ)(e:Pair):
    monodromyCoordinates p s h e=T (weightedGen p s h) e (2*π):=by
  have H:=AdS5CFT4.Perturbative.StringLax.Ordered.unique (weightedGen_cont p s h) (by positivity [pi_pos]:0≤2*π)
    (fun x X=>weighted_orbit_jet p S h e X) (weighted_initial p s h e)
  rw [←weighted_final]
  exact H ⟨by positivity [pi_pos],le_rfl⟩

#print axioms weighted_orbit_jet
#print axioms actual_weighted_transfer
end AdS5CFT4.Perturbative.GKP.Lame
