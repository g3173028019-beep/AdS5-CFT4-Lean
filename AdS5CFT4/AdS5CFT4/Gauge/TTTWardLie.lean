import AdS5CFT4.Gauge.TTTWardFourier
/-! Independent actual diffeomorphism contact actions on the two
transverse tensor boundary sources. All ordinary directional
derivatives of the Lie derivative are evaluated on the original
metric tensor fields; fibre/base support makes the two index
transport terms zero in this selected nonzero Ward geometry. -/
noncomputable section
namespace AdS5CFT4.Gauge.TTTWard
open AdS5CFT4.Gauge.GravitonCubic
open AdS5CFT4.Gauge.RCurrentJJJ (Vec dot step actual_phase_jet)
open Matrix
open scoped BigOperators

def sourceLie(p q:ℝ)(k:Vec)(x:Vec)(u:ℝ)(i j:I):ℂ:=
    ∑a:I,(pureField p q x a*deriv (fun t=>fibre k (step x a t) u i j) 0+
      deriv (fun t=>pureField p q (step x i t) a) 0*fibre k x u a j+
      deriv (fun t=>pureField p q (step x j t) a) 0*fibre k x u i a)

theorem actual_tensor_lie(p q:ℝ)(k:Vec)(x:Vec)(u:ℝ)(i j:I):
    sourceLie p q k x u i j=(dot (disp p q) k:ℂ)*wavePhase (rvec p q) x*
      fibre k x u i j:=by
  unfold sourceLie
  simp_rw [(fibre_phase_jet k x u _ _ _).deriv,(actual_pure_field_jet p q x _ _).deriv]
  have F(a:I): (disp p q a:ℂ)*fibre k x u a j=0 ∧
      (disp p q a:ℂ)*fibre k x u i a=0:=by
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [disp,fibre,block]
  have S(a:I):(((rvec p q i*disp p q a:ℝ):ℂ)*wavePhase (rvec p q) x)*fibre k x u a j=0:=by
    push_cast
    calc _=(rvec p q i:ℂ)*wavePhase (rvec p q) x*((disp p q a:ℂ)*fibre k x u a j):=by ring
         _=0:=by rw [(F a).1];ring
  have R(a:I):(((rvec p q j*disp p q a:ℝ):ℂ)*wavePhase (rvec p q) x)*fibre k x u i a=0:=by
    push_cast
    calc _=(rvec p q j:ℂ)*wavePhase (rvec p q) x*((disp p q a:ℂ)*fibre k x u i a):=by ring
         _=0:=by rw [(F a).2];ring
  simp_rw [S,R,add_zero]
  unfold pureField dot
  push_cast
  simp [Fin.sum_univ_four,disp]
  calc _=-(Complex.I*Complex.I)*((q:ℂ)*k 0-(p:ℂ)*k 1)*wavePhase (rvec p q) x*fibre k x u i j:=by ring
       _=_:=by rw [Complex.I_mul_I];ring

theorem opposite_phases_p(p q:ℝ)(x:Vec):
    wavePhase (rvec p q) x*wavePhase (pvec p) x=wavePhase (fun i=> -(qvec q i)) x:=by
  unfold wavePhase AdS5CFT4.Gauge.RCurrentJJJ.phase dot
  rw [←Complex.exp_add]
  congr 1
  simp [rvec,AdS5CFT4.Gauge.RCurrentJJJ.incoming,pvec,qvec,Fin.sum_univ_four]
  push_cast
  ring
theorem opposite_phases_q(p q:ℝ)(x:Vec):
    wavePhase (rvec p q) x*wavePhase (qvec q) x=wavePhase (fun i=> -(pvec p i)) x:=by
  unfold wavePhase AdS5CFT4.Gauge.RCurrentJJJ.phase dot
  rw [←Complex.exp_add]
  congr 1
  simp [rvec,AdS5CFT4.Gauge.RCurrentJJJ.incoming,pvec,qvec,Fin.sum_univ_four]
  push_cast
  ring

theorem actual_contact_p(p q:ℝ)(x:Vec)(u:ℝ)(i j:I):
    sourceLie p q (pvec p) x u i j=(p*q:ℂ)*fibre (fun a=> -(qvec q a)) x u i j:=by
  rw [actual_tensor_lie]
  have D:dot (disp p q) (pvec p)=p*q:=by simp [dot,pvec,disp,Fin.sum_univ_four];ring
  rw [D]
  unfold fibre
  push_cast
  calc _=(p*q:ℂ)*(block 0 0 u i j:ℂ)*(wavePhase (rvec p q) x*wavePhase (pvec p) x):=by ring
       _=_:=by rw [opposite_phases_p];ring
theorem actual_contact_q(p q:ℝ)(x:Vec)(v:ℝ)(i j:I):
    sourceLie p q (qvec q) x v i j=-(p*q:ℂ)*fibre (fun a=> -(pvec p a)) x v i j:=by
  rw [actual_tensor_lie]
  have D:dot (disp p q) (qvec q)= -p*q:=by simp [dot,qvec,disp,Fin.sum_univ_four]
  rw [D]
  unfold fibre
  push_cast
  calc _=-(p*q:ℂ)*(block 0 0 v i j:ℂ)*(wavePhase (rvec p q) x*wavePhase (qvec q) x):=by ring
       _=_:=by rw [opposite_phases_q];ring
#print axioms actual_tensor_lie
#print axioms actual_contact_p
#print axioms actual_contact_q
end AdS5CFT4.Gauge.TTTWard
