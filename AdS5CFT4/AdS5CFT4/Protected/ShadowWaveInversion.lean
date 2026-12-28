import AdS5CFT4.Protected.ShadowWaveIntegrable

/-! Actual selected Euclidean scalar conformal partial wave
at four distinct insertions, with equal dimensions in each
external pair. Shadow and direct three-point profiles
are kinematical; the wave is not yet a single conformal block
or the full superconformal four-point dynamical correlator. -/
noncomputable section
namespace AdS5CFT4.Protected.Shadow
open Real MeasureTheory EuclideanGeometry
open AdS5CFT4.Protected.Witten (E)

def invFactors(a b:ℝ)(h p q r s:E 4):ℝ:=
    (dist p h)^(-2*a)*(dist q h)^(-2*a)*(dist r h)^(-2*b)*(dist s h)^(-2*b)
lemma inverted_wave(a b:ℝ)(hab:a+b=2)(h p q r s y:E 4)
    (hp:p≠h)(hq:q≠h)(hr:r≠h)(hs:s≠h)(hy:y≠h):
    (1/dist y h^(2*4:ℕ))*waveRaw a b p q r s (inv h y)=
      invFactors a b h p q r s*waveRaw a b (inv h p) (inv h q) (inv h r) (inv h s) y:=by
  have Y:=dist_pos.mpr hy
  unfold waveRaw invFactors
  rw [external_riesz a hy hp,external_riesz a hy hq,external_riesz b hy hr,external_riesz b hy hs]
  have H:1/dist y h^(2*4:ℕ)=(dist y h)^(-8:ℝ):=by rw [Real.rpow_neg Y.le,show (8:ℝ)=((8:ℕ):ℝ) by norm_num,Real.rpow_natCast,one_div]
  rw [H]
  calc _=((dist y h)^(-8:ℝ)*(dist y h)^(2*a)*(dist y h)^(2*a)*(dist y h)^(2*b)*(dist y h)^(2*b))*
      (((dist p h)^(-2*a)*(dist q h)^(-2*a)*(dist r h)^(-2*b)*(dist s h)^(-2*b))*
      (distRiesz a (inv h p) y*distRiesz a (inv h q) y*distRiesz b (inv h r) y*distRiesz b (inv h s) y)):=by ring
      _=_:=by
        rw [←Real.rpow_add Y,←Real.rpow_add Y,←Real.rpow_add Y,←Real.rpow_add Y,
          show -8+2*a+2*a+2*b+2*b=0 by linarith,rpow_zero,one_mul]
theorem actual_waveRaw_inverted(a b:ℝ)(hab:a+b=2)(h p q r s:E 4)
    (hp:p≠h)(hq:q≠h)(hr:r≠h)(hs:s≠h):
    (∫y,waveRaw a b p q r s y)=invFactors a b h p q r s*
      (∫ y,waveRaw a b (inv h p) (inv h q) (inv h r) (inv h s) y):=by
  rw [inversion_pull h (waveRaw a b p q r s),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne h] with y hy
  exact inverted_wave a b hab h p q r s y hp hq hr hs hy

def profileOverlap(d e Δ:ℝ)(p q r s y:E 4):ℝ:=three d d Δ p q y*three e e (4-Δ) r s y
lemma overlap_raw(d e Δ:ℝ)(p q r s y:E 4):profileOverlap d e Δ p q r s y=
    ((dist p q)^(-(2*d-Δ))*(dist r s)^(-(2*e-(4-Δ))))*waveRaw (Δ/2) ((4-Δ)/2) p q r s y:=by
  unfold profileOverlap three waveRaw distRiesz
  rw [show -(d+d-Δ)=-(2*d-Δ) by ring,
    show -(e+e-(4-Δ))=-(2*e-(4-Δ)) by ring,
    show -(d+Δ-d)=-2*(Δ/2) by ring,show -(e+(4-Δ)-e)=-2*((4-Δ)/2) by ring]
  ring
theorem profileOverlap_L1(d e Δ:ℝ)(hΔ:0<Δ)(hΔ':Δ<4)(p q r s:E 4)
    (hpq:p≠q)(hpr:p≠r)(hps:p≠s)(hqr:q≠r)(hqs:q≠s)(hrs:r≠s):Integrable (profileOverlap d e Δ p q r s):=by
  have I:=actual_wave_L1 (Δ/2) ((4-Δ)/2) (by positivity) (by linarith) (by ring) p q r s hpq hpr hps hqr hqs hrs
  rw [show profileOverlap d e Δ p q r s=fun y=>((dist p q)^(-(2*d-Δ))*(dist r s)^(-(2*e-(4-Δ))))*waveRaw (Δ/2) ((4-Δ)/2) p q r s y from funext (overlap_raw d e Δ p q r s)]
  exact I.const_mul _
lemma pair_preweight(c:ℝ)(h p q:E 4)(hp:p≠h)(hq:q≠h):
    (dist p q)^(-c)=(dist p h)^(-c)*(dist q h)^(-c)*(dist (inv h p) (inv h q))^(-c):=by
  have P:=dist_pos.mpr hp
  have Q:=dist_pos.mpr hq
  have D:=dist_inversion_inversion hp hq (1:ℝ)
  change dist (inv h p) (inv h q)=(1:ℝ)^2/(dist p h*dist q h)*dist p q at D
  have J:dist p q=(dist p h*dist q h)*dist (inv h p) (inv h q):=by
    rw [D,one_pow];field_simp [P.ne',Q.ne']
  rw [J,Real.mul_rpow (by positivity) dist_nonneg,Real.mul_rpow P.le Q.le]

def partialWave(d e Δ:ℝ)(p q r s:E 4):ℝ:=∫y,profileOverlap d e Δ p q r s y
lemma wave_read(d e Δ:ℝ)(p q r s:E 4):partialWave d e Δ p q r s=
    ((dist p q)^(-(2*d-Δ))*(dist r s)^(-(2*e-(4-Δ))))*(∫y,waveRaw (Δ/2) ((4-Δ)/2) p q r s y):=by
  unfold partialWave;simp_rw [overlap_raw];rw [integral_const_mul]
theorem actual_partialWave_inverted(d e Δ:ℝ)(h p q r s:E 4)(hp:p≠h)(hq:q≠h)(hr:r≠h)(hs:s≠h):
    partialWave d e Δ p q r s=
      invFactors d e h p q r s*partialWave d e Δ (inv h p) (inv h q) (inv h r) (inv h s):=by
  rw [wave_read d e Δ p q r s,wave_read d e Δ (inv h p) (inv h q) (inv h r) (inv h s),
    actual_waveRaw_inverted (Δ/2) ((4-Δ)/2) (by ring) h p q r s hp hq hr hs,
    pair_preweight (2*d-Δ) h p q hp hq,pair_preweight (2*e-(4-Δ)) h r s hr hs]
  unfold invFactors
  calc _=((dist p h)^(-(2*d-Δ))*(dist p h)^(-2*(Δ/2)))*
      ((dist q h)^(-(2*d-Δ))*(dist q h)^(-2*(Δ/2)))*
      ((dist r h)^(-(2*e-(4-Δ)))*(dist r h)^(-2*((4-Δ)/2)))*
      ((dist s h)^(-(2*e-(4-Δ)))*(dist s h)^(-2*((4-Δ)/2)))*
      (((dist (inv h p) (inv h q))^(-(2*d-Δ))*(dist (inv h r) (inv h s))^(-(2*e-(4-Δ))))*
        (∫y,waveRaw (Δ/2) ((4-Δ)/2) (inv h p) (inv h q) (inv h r) (inv h s) y)):=by ring
       _=_:=by
         rw [←Real.rpow_add (dist_pos.mpr hp),←Real.rpow_add (dist_pos.mpr hq),←Real.rpow_add (dist_pos.mpr hr),←Real.rpow_add (dist_pos.mpr hs),
           show -(2*d-Δ)+ -2*(Δ/2)=-2*d by ring,show -(2*e-(4-Δ))+ -2*((4-Δ)/2)=-2*e by ring]
#print axioms actual_waveRaw_inverted
#print axioms profileOverlap_L1
#print axioms actual_partialWave_inverted
end AdS5CFT4.Protected.Shadow
