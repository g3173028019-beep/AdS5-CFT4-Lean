import AdS5CFT4.Gauge.FLRWConformalWeights
/-! Proper unit-time-slice volume from the original FLRW metric,
and the true scalar KG symplectic density after removing the
common (separately normalized) spatial Fourier factor. The same
time-mode normalization holds as in Minkowski conformal time. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Matrix Real

def actualSliceGram(a:ℝ→ℝ)(x:X4):Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j=>frwMetric a x i.succ j.succ
def actualSliceVolume(a:ℝ→ℝ)(x:X4):ℝ:=sqrt (actualSliceGram a x).det

theorem genuine_slice_gram(a:ℝ→ℝ)(x:X4):
    actualSliceGram a x=(a (x 0)^2:ℝ)•(1:Matrix (Fin 3) (Fin 3) ℝ):=by
  ext i j
  by_cases h:i=j
  · subst j
    simp [actualSliceGram,frwMetric,frwDiag,AdS5CFT4.Gauge.IIBLinear.GL.Static.diagField,
      Matrix.smul_apply]
  · have N:i.succ≠j.succ:=by exact fun E=>h (Fin.succ_injective _ E)
    simp [actualSliceGram,frwMetric,frwDiag,AdS5CFT4.Gauge.IIBLinear.GL.Static.diagField,
      Matrix.smul_apply,Matrix.one_apply,N,h]

theorem genuine_slice_volume {a:ℝ→ℝ}{x:X4}(ap:0<a (x 0)):
    actualSliceVolume a x=a (x 0)^3:=by
  unfold actualSliceVolume
  rw [genuine_slice_gram,Matrix.det_smul,Matrix.det_one,mul_one]
  norm_num
  rw [show (a (x 0)^2)^3=(a (x 0)^3)^2 by ring,
    Real.sqrt_sq_eq_abs,abs_of_pos (by positivity)]

def actualTimeSymplectic(a:ℝ→ℝ)(x:X4)(q r:ℝ→ℝ):ℝ:=
  actualSliceVolume a x*(q (x 0)*deriv r (x 0)-deriv q (x 0)*r (x 0))

theorem actual_conformal_symplectic {a v η f g p s:ℝ→ℝ}{x:X4}
    (ap:0<a (x 0))(da:HasDerivAt a (v (x 0)) (x 0))
    (dη:HasDerivAt η (1/a (x 0)) (x 0))
    (df:HasDerivAt f (g (η (x 0))) (η (x 0)))
    (dp:HasDerivAt p (s (η (x 0))) (η (x 0))):
    actualTimeSymplectic a x (conformalMode a η f) (conformalMode a η p)=
      f (η (x 0))*s (η (x 0))-g (η (x 0))*p (η (x 0)):=by
  unfold actualTimeSymplectic
  rw [genuine_slice_volume ap,(actual_conformal_velocity ap.ne' da dη df).deriv,
    (actual_conformal_velocity ap.ne' da dη dp).deriv]
  unfold conformalMode conformalVelocity
  field_simp [ap.ne']
  ring

def flatCos(k s:ℝ):ℝ:=cos (k*s)/sqrt k
def flatCosVel(k s:ℝ):ℝ:= -k*sin (k*s)/sqrt k
def flatSin(k s:ℝ):ℝ:=sin (k*s)/sqrt k
def flatSinVel(k s:ℝ):ℝ:=k*cos (k*s)/sqrt k

theorem actual_flat_cos_jet(k s:ℝ):HasDerivAt (flatCos k) (flatCosVel k s) s:=by
  unfold flatCos flatCosVel
  apply ((((hasDerivAt_id' s).const_mul k).cos).div_const (sqrt k)).congr_deriv
  ring
theorem actual_flat_sin_jet(k s:ℝ):HasDerivAt (flatSin k) (flatSinVel k s) s:=by
  unfold flatSin flatSinVel
  apply ((((hasDerivAt_id' s).const_mul k).sin).div_const (sqrt k)).congr_deriv
  ring

theorem actual_flat_cos_acc(k s:ℝ):
    HasDerivAt (flatCosVel k) (-k^2*flatCos k s) s:=by
  unfold flatCosVel flatCos
  apply ((((hasDerivAt_id' s).const_mul k).sin).const_mul (-k)).div_const (sqrt k) |>.congr_deriv
  ring
theorem actual_flat_sin_acc(k s:ℝ):
    HasDerivAt (flatSinVel k) (-k^2*flatSin k s) s:=by
  unfold flatSinVel flatSin
  apply ((((hasDerivAt_id' s).const_mul k).cos).const_mul k).div_const (sqrt k) |>.congr_deriv
  ring

theorem actual_normalized_flat_pair {k:ℝ}(kp:0<k)(s:ℝ):
    flatCos k s*flatSinVel k s-flatCosVel k s*flatSin k s=1:=by
  have sn:0<sqrt k:=sqrt_pos.mpr kp
  unfold flatCos flatSin flatCosVel flatSinVel
  field_simp [sn.ne']
  rw [sq_sqrt kp.le]
  linear_combination k*(cos_sq_add_sin_sq (k*s))

theorem actual_normalized_FRW_pair {a v η:ℝ→ℝ}{x:X4}{k:ℝ}(kp:0<k)
    (ap:0<a (x 0))(da:HasDerivAt a (v (x 0)) (x 0))
    (dη:HasDerivAt η (1/a (x 0)) (x 0)):
    actualTimeSymplectic a x (conformalMode a η (flatCos k)) (conformalMode a η (flatSin k))=1:=by
  rw [actual_conformal_symplectic ap da dη (actual_flat_cos_jet k _) (actual_flat_sin_jet k _)]
  exact actual_normalized_flat_pair kp _

theorem actual_cos_sin_FRW_waves {a v η:ℝ→ℝ}
    (an:∀t,a t≠0)(da:∀t,HasDerivAt a (v t) t)(dη:∀t,HasDerivAt η (1/a t) t)
    {x:X4}{w:ℝ}(dv:HasDerivAt v w (x 0))(k:ℝ):
    originalConformalWave a (realMode (conformalMode a η (flatCos k)) k) x=0 ∧
    originalConformalWave a (realMode (conformalMode a η (flatSin k)) k) x=0:=by
  rw [actual_FLRW_mode_flat_wave an da dη (actual_flat_cos_jet k) dv (actual_flat_cos_acc k _) k,
    actual_FLRW_mode_flat_wave an da dη (actual_flat_sin_jet k) dv (actual_flat_sin_acc k _) k]
  constructor <;>ring

#print axioms genuine_slice_volume
#print axioms actual_conformal_symplectic
#print axioms actual_normalized_FRW_pair
#print axioms actual_cos_sin_FRW_waves
end AdS5CFT4.Gauge.FLRW
