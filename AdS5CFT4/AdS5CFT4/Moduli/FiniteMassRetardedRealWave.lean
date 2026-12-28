import AdS5CFT4.Moduli.FiniteMassRetardedTime
/-! Direct real-time traveling-wave solution and its finite
endpoint force equation, independently of a Fourier inversion.
The retarded argument is t−z+z_m, not an advanced wave. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteMassResponse
open Real

structure WaveProfile where
  f : ℝ→ℝ
  d1 : ℝ→ℝ
  d2 : ℝ→ℝ
  d3 : ℝ→ℝ
  jet1 : ∀t,HasDerivAt f (d1 t) t
  jet2 : ∀t,HasDerivAt d1 (d2 t) t
  jet3 : ∀t,HasDerivAt d2 (d3 t) t

def lag(zm t z:ℝ):ℝ:=t-z+zm
def realWave(F:WaveProfile)(zm t z:ℝ):ℝ:=F.f (lag zm t z)+z*F.d1 (lag zm t z)
def timeJet(F:WaveProfile)(zm t z:ℝ):ℝ:=F.d1 (lag zm t z)+z*F.d2 (lag zm t z)
def radJet(F:WaveProfile)(zm t z:ℝ):ℝ:= -z*F.d2 (lag zm t z)

theorem actual_time_wave(F:WaveProfile)(zm t z:ℝ):
    HasDerivAt (fun s=>realWave F zm s z) (timeJet F zm t z) t:=by
  let s:=lag zm t z
  have H:HasDerivAt (fun t=>lag zm t z) 1 t:=by
    unfold lag;simpa using ((hasDerivAt_id' t).sub_const z).add_const zm
  have A:=(F.jet1 s).comp t H
  have B:=((F.jet2 s).comp t H).const_mul z
  simpa [Function.comp_def,s,realWave,timeJet] using A.fun_add B

theorem actual_rad_wave(F:WaveProfile)(zm t z:ℝ):
    HasDerivAt (realWave F zm t) (radJet F zm t z) z:=by
  let s:=lag zm t z
  have H:HasDerivAt (lag zm t) (-1) z:=by
    unfold lag
    simpa using (((hasDerivAt_const z t).sub (hasDerivAt_id' z)).add_const zm)
  have A:=(F.jet1 s).comp z H
  have B:=(hasDerivAt_id' z).fun_mul ((F.jet2 s).comp z H)
  convert A.fun_add B using 1
  · rfl
  · change -z*F.d2 (lag zm t z)=F.d1 (lag zm t z)*(-1)+(1*F.d1 (lag zm t z)+z*(F.d2 (lag zm t z)*(-1)))
    ring

theorem actual_tt_wave(F:WaveProfile)(zm t z:ℝ):
    HasDerivAt (fun t=>timeJet F zm t z) (F.d2 (lag zm t z)+z*F.d3 (lag zm t z)) t:=by
  let s:=lag zm t z
  have H:HasDerivAt (fun t=>lag zm t z) 1 t:=by unfold lag;simpa using ((hasDerivAt_id' t).sub_const z).add_const zm
  simpa [Function.comp_def,s,timeJet] using ((F.jet2 s).comp t H).fun_add (((F.jet3 s).comp t H).const_mul z)

theorem actual_rr_wave(F:WaveProfile)(zm t z:ℝ):
    HasDerivAt (radJet F zm t) (-F.d2 (lag zm t z)+z*F.d3 (lag zm t z)) z:=by
  let s:=lag zm t z
  have H:HasDerivAt (lag zm t) (-1) z:=by unfold lag;simpa using (((hasDerivAt_const z t).sub (hasDerivAt_id' z)).add_const zm)
  convert ((hasDerivAt_id' z).fun_neg.fun_mul ((F.jet3 s).comp z H)) using 1
  · rfl
  · dsimp [Function.comp_def,s]
    ring

theorem actual_real_wave_equation(F:WaveProfile)(zm t:ℝ){z:ℝ}(zp:0<z):
    deriv (radJet F zm t) z-2/z*radJet F zm t z-deriv (fun s=>timeJet F zm s z) t=0:=by
  rw [(actual_rr_wave F zm t z).deriv,(actual_tt_wave F zm t z).deriv]
  unfold radJet
  field_simp [zp.ne'] <;>ring

def endpointAcceleration(F:WaveProfile)(zm t:ℝ):ℝ:=F.d2 t+zm*F.d3 t
def actualApplied(T L zm:ℝ)(F:WaveProfile)(t:ℝ):ℝ:=
  -stringForce T L zm (radJet F zm t zm)

theorem endpoint_force_exact(T L:ℝ){zm:ℝ}(zp:0<zm)(F:WaveProfile)(t:ℝ):
    actualApplied T L zm F t=mass T L zm*F.d2 t:=by
  unfold actualApplied stringForce radJet lag mass
  have E:t-zm+zm=t:=by ring
  rw [E]
  field_simp [zp.ne'] <;>ring

theorem actual_endpoint_accel(F:WaveProfile)(zm t:ℝ):
    deriv (fun s=>timeJet F zm s zm) t=endpointAcceleration F zm t:=by
  rw [(actual_tt_wave F zm t zm).deriv]
  unfold lag endpointAcceleration
  rw [show t-zm+zm=t by ring]

theorem exact_real_force_equation(T L:ℝ){zm:ℝ}(zp:0<zm)(F:WaveProfile)(t:ℝ):
    actualApplied T L zm F t+zm*deriv (actualApplied T L zm F) t=
      mass T L zm*endpointAcceleration F zm t:=by
  rw [show actualApplied T L zm F=fun s=>mass T L zm*F.d2 s from funext (endpoint_force_exact T L zp F)]
  have H:HasDerivAt (fun s=>mass T L zm*F.d2 s) (mass T L zm*F.d3 t) t:=
    (F.jet3 t).const_mul _
  rw [H.deriv]
  unfold endpointAcceleration
  ring

#print axioms actual_real_wave_equation
#print axioms actual_endpoint_accel
#print axioms exact_real_force_equation
end AdS5CFT4.Moduli.FiniteMassResponse
