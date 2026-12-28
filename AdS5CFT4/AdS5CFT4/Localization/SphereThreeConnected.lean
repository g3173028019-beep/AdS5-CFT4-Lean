import AdS5CFT4.Localization.SphereThreeMoment
/-! # True single-colour connected three-square expectation
For original X,Y,T and actual measure, all local means vanish.
The connected expectation equals eight times the triangle
of the three holomorphic cross contractions; the disconnected
X² × Y²T² piece is explicitly measured and cancelled.
-/
open Complex MeasureTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.SphereThreeConnected
open SphereThreeGaussian SphereThreeMoment SphereThreeMomentTable
open SphereGaussianPair (P μ)
open SphereComplexGaussian (X)

theorem right_table(j k:Fin 3):right j k=
    if j=k then if j=0 then 1 else if j=1 then 2 else 8 else 0:=conjugate_table j k
theorem left0(a:ℝ)(n:Fin 5):left a 0 n=if n=0 then 1 else 0:=by
  simpa only [left,pow_zero,one_mul] using left_zero n
theorem left2(a:ℝ)(n:Fin 5):left a 2 n=
    if n=0 then (a:ℂ)^2 else if n=2 then -2*(a:ℂ)^2 else 0:=left_two a n

theorem local_mean_y(a b d q:ℝ):moment a b d q 0 2 0=0:=by
  rw [actual]
  norm_num [sum_range_succ,coeff,
    show left a 0 2=0 by exact left0 a 2,
    show left a 0 1=0 by exact left0 a 1,
    show left a 0 0=1 by exact left0 a 0,
    show right 0 0=1 by exact right_table 0 0,
    show right 1 0=0 by exact right_table 1 0,
    show right 2 0=0 by exact right_table 2 0]

theorem local_mean_z(a b d q:ℝ):moment a b d q 0 0 2=0:=by
  rw [actual]
  norm_num [sum_range_succ,coeff,
    show left a 0 2=0 by exact left0 a 2,
    show left a 0 1=0 by exact left0 a 1,
    show left a 0 0=1 by exact left0 a 0,
    show right 0 0=1 by exact right_table 0 0,
    show right 0 1=0 by exact right_table 0 1,
    show right 0 2=0 by exact right_table 0 2]

theorem wilson_mean(a b d q:ℝ):moment a b d q 2 0 0=(a:ℂ)^2:=by
  rw [actual]
  norm_num [coeff,
    show left a 2 0=(a:ℂ)^2 by exact left2 a 0,
    show right 0 0=1 by exact right_table 0 0]

theorem local_pair(a b d q:ℝ):moment a b d q 0 2 2=2*(q:ℂ)^2:=by
  rw [actual]
  norm_num [sum_range_succ,coeff,
    show left a 0 4=0 by exact left0 a 4,show left a 0 3=0 by exact left0 a 3,
    show left a 0 2=0 by exact left0 a 2,show left a 0 1=0 by exact left0 a 1,
    show left a 0 0=1 by exact left0 a 0,
    show right 0 0=1 by exact right_table 0 0,
    show right 1 0=0 by exact right_table 1 0,
    show right 2 0=0 by exact right_table 2 0,
    show right 0 1=0 by exact right_table 0 1,
    show right 1 1=2 by exact right_table 1 1,
    show right 2 1=0 by exact right_table 2 1,
    show right 0 2=0 by exact right_table 0 2,
    show right 1 2=0 by exact right_table 1 2,
    show right 2 2=8 by exact right_table 2 2] <;>ring

theorem triple(a b d q:ℝ):moment a b d q 2 2 2=
    2*(a:ℂ)^2*(q:ℂ)^2-8*(a:ℂ)^2*(b:ℂ)*(d:ℂ)*(q:ℂ):=by
  rw [actual]
  norm_num [sum_range_succ,coeff,
    show left a 2 4=0 by exact left2 a 4,show left a 2 3=0 by exact left2 a 3,
    show left a 2 2= -2*(a:ℂ)^2 by exact left2 a 2,show left a 2 1=0 by exact left2 a 1,
    show left a 2 0=(a:ℂ)^2 by exact left2 a 0,
    show right 0 0=1 by exact right_table 0 0,
    show right 1 0=0 by exact right_table 1 0,
    show right 2 0=0 by exact right_table 2 0,
    show right 0 1=0 by exact right_table 0 1,
    show right 1 1=2 by exact right_table 1 1,
    show right 2 1=0 by exact right_table 2 1,
    show right 0 2=0 by exact right_table 0 2,
    show right 1 2=0 by exact right_table 1 2,
    show right 2 2=8 by exact right_table 2 2] <;>ring

def centered(a:ℝ)(p:State):ℂ:=(x a p)^2-(a:ℂ)^2
def yy(b:ℝ)(p:State):ℂ:=(y b p)^2
def zz(d q:ℝ)(p:State):ℂ:=(z d q p)^2

theorem actual_connected(a b d q:ℝ):
    (∫p:State,centered a p*yy b p*zz d q p ∂measure)=
      -8*(a:ℂ)^2*(b:ℂ)*(d:ℂ)*(q:ℂ):=by
  have H(p:State):centered a p*yy b p*zz d q p=
      (x a p)^2*(y b p)^2*(z d q p)^2-(a:ℂ)^2*((y b p)^2*(z d q p)^2):=by
    unfold centered yy zz
    ring
  have I:Integrable (fun p:State ↦(y b p)^2*(z d q p)^2) measure:=by
    simpa using actual_i a b d q 0 2 2
  simp_rw [H]
  rw [integral_sub (actual_i a b d q 2 2 2) (I.const_mul _),integral_const_mul]
  have E:(∫p:State,(y b p)^2*(z d q p)^2 ∂measure)=moment a b d q 0 2 2:=by simp [moment]
  rw [E,show (∫p:State,(x a p)^2*(y b p)^2*(z d q p)^2 ∂measure)=moment a b d q 2 2 2 by rfl,
    local_pair,triple]
  ring

#print axioms actual_connected
end AdS5CFT4.Localization.SphereThreeConnected
