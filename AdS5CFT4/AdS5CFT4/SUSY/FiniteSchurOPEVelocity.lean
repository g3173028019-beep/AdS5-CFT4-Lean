import AdS5CFT4.SUSY.FiniteSchurPhysicalSpeed
/-! Phase-independent velocity bound for a genuine normalized
OPE-square: measured direct tensor insertion plus the three
horizontal state velocities. Combined with the certified
physical inverse-gap source estimates, this gives finite
coupling path control. -/
noncomputable section
open BigOperators Matrix Real
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
  [DecidableEq I][DecidableEq J][DecidableEq K]

def sumHorizontalSize(u:ℝ→Option I→ℂ)(v:ℝ→Option J→ℂ)(w:ℝ→Option K→ℂ)(t:ℝ):ℝ:=
  stateSize (horizontalVec u t)+stateSize (horizontalVec v t)+stateSize (horizontalVec w t)

lemma stateSize_normalized(v:Option I→ℂ)(N:normVecSq v=1):stateSize v=1:=by simp [stateSize,N]
lemma tensorSize_nonneg(T:OPETensor I J K):0≤tensorSize T:=Real.sqrt_nonneg _
lemma sumHorizontalSize_nonneg(u:ℝ→Option I→ℂ)(v:ℝ→Option J→ℂ)(w:ℝ→Option K→ℂ)(t:ℝ):
    0≤sumHorizontalSize u v w t:=by unfold sumHorizontalSize stateSize;positivity

theorem actual_horizontal_OPE_velocity(T:ℝ→OPETensor I J K)(dT:OPETensor I J K)
    (u:ℝ→Option I→ℂ)(v:ℝ→Option J→ℂ)(w:ℝ→Option K→ℂ)(t:ℝ)
    (Nu:normVecSq (u t)=1)(Nv:normVecSq (v t)=1)(Nw:normVecSq (w t)=1):
    ‖horizontalOPEjet T dT u v w t‖≤tensorSize dT+
      tensorSize (T t)*sumHorizontalSize u v w t:=by
  have A:=actual_triRead_bound dT (u t) (v t) (w t)
  have B:=actual_triRead_bound (T t) (horizontalVec u t) (v t) (w t)
  have C:=actual_triRead_bound (T t) (u t) (horizontalVec v t) (w t)
  have D:=actual_triRead_bound (T t) (u t) (v t) (horizontalVec w t)
  simp only [stateSize_normalized _ Nu,stateSize_normalized _ Nv,stateSize_normalized _ Nw,mul_one] at A B C D
  unfold horizontalOPEjet sumHorizontalSize
  have Z:=norm_add_le (triRead dT (u t) (v t) (w t)+
      triRead (T t) (horizontalVec u t) (v t) (w t)+
      triRead (T t) (u t) (horizontalVec v t) (w t))
    (triRead (T t) (u t) (v t) (horizontalVec w t))
  have Y:=norm_add_le (triRead dT (u t) (v t) (w t)+
      triRead (T t) (horizontalVec u t) (v t) (w t))
    (triRead (T t) (u t) (horizontalVec v t) (w t))
  have X:=norm_add_le (triRead dT (u t) (v t) (w t))
    (triRead (T t) (horizontalVec u t) (v t) (w t))
  linarith

theorem actual_OPE_square_velocity(T:ℝ→OPETensor I J K)(dT:OPETensor I J K)
    (u:ℝ→Option I→ℂ)(v:ℝ→Option J→ℂ)(w:ℝ→Option K→ℂ)(t:ℝ)
    (Nu:normVecSq (u t)=1)(Nv:normVecSq (v t)=1)(Nw:normVecSq (w t)=1):
    |2*(star (localOPE T u v w t)*horizontalOPEjet T dT u v w t).re|≤
      2*tensorSize (T t)*(tensorSize dT+tensorSize (T t)*sumHorizontalSize u v w t):=by
  have H:‖localOPE T u v w t‖≤tensorSize (T t):=by
    unfold localOPE
    simpa only [stateSize_normalized _ Nu,stateSize_normalized _ Nv,stateSize_normalized _ Nw,mul_one] using
      actual_triRead_bound (T t) (u t) (v t) (w t)
  have J:=actual_horizontal_OPE_velocity T dT u v w t Nu Nv Nw
  have R:=Complex.abs_re_le_norm (star (localOPE T u v w t)*horizontalOPEjet T dT u v w t)
  rw [norm_mul,norm_star] at R
  rw [abs_mul,abs_of_pos (show 0<(2:ℝ) by norm_num)]
  calc
    _≤2*(‖localOPE T u v w t‖*‖horizontalOPEjet T dT u v w t‖):=
      mul_le_mul_of_nonneg_left R (by norm_num)
    _≤2*(tensorSize (T t)*(tensorSize dT+tensorSize (T t)*sumHorizontalSize u v w t)):=
      mul_le_mul_of_nonneg_left (mul_le_mul H J (norm_nonneg _) (tensorSize_nonneg _)) (by norm_num)
    _=_:=by ring

#print axioms actual_OPE_square_velocity
end AdS5CFT4.SUSY.FiniteSchur
