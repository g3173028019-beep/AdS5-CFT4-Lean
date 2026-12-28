import AdS5CFT4.Protected.InternalTTKillingSeed
/-! The actual connection of the original stereographic metric
pulled back from the round S5 radius L. All Christoffel
coordinates are reduced from the literal metric partials and
its inverse at L>0; the subsequent TT derivative will use these
same connection functions. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm
open AdS5CFT4.Moduli.IIB.RR

def delta(i j:Idx):ℂ:=if i=j then 1 else 0
lemma delta_symm(i j:Idx):delta i j=delta j i:=by simp [delta,eq_comm]
@[simp] lemma delta_self(i:Idx):delta i i=1:=by simp [delta]

def metric(L:ℝ)(i j:Idx)(y:Chart):ℂ:=4*(L:ℂ)^2*invPower 2 y*delta i j
def inverse(L:ℝ)(i j:Idx)(y:Chart):ℂ:=denominator y^2/(4*(L:ℂ)^2)*delta i j

theorem actual_metric(L:ℝ)(i j:Idx)(y:Chart):
 (sphereChartGram L y i j:ℂ)=metric L i j y:=by
 unfold sphereChartGram
 rw [Matrix.of_apply,stereo_metric,coord_orth]
 unfold metric invPower
 rw [den_real]
 have D:den y=1+∑j:Idx,y j^2:=by unfold den δdot;simp [pow_two]
 rw [←D]
 by_cases h:i=j <;>simp [delta,h] <;>push_cast <;>ring

theorem actual_inverse{L:ℝ}(hL:0<L)(i j:Idx)(y:Chart):
 (∑k:Idx,inverse L i k y*metric L k j y)=delta i j:=by
 rw [sum_eq_single i]
 · unfold inverse metric invPower
   rw [delta_self]
   have Z:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
   field_simp [Z,den_ne y]
 · intro k _ E;simp [inverse,delta,Ne.symm E]
 · simp

lemma metric_smooth(L:ℝ)(i j:Idx)(y:Chart):DifferentiableAt ℝ (metric L i j) y:=by
 unfold metric
 exact ((smooth_inv 2 y).const_mul _).mul_const _

lemma metric_pd(L:ℝ)(i j a:Idx)(y:Chart):
 partDeriv (metric L i j) y a= -16*(L:ℂ)^2*zc a y*invPower 3 y*delta i j:=by
 have E:metric L i j=(fun y=> (4*(L:ℂ)^2*delta i j)*invPower 2 y):=by funext x;unfold metric;ring
 rw [E,pd_const _ _ _ _ (smooth_inv 2 y),pd_invPower]
 norm_num
 ring

def gamma(L:ℝ)(i j k:Idx)(y:Chart):ℂ:=
 (1/2:ℂ)*∑a:Idx,inverse L k a y*
  (partDeriv (metric L j a) y i+partDeriv (metric L i a) y j-partDeriv (metric L i j) y a)
def conn(i j k:Idx)(y:Chart):ℂ:= -2*invPower 1 y*(delta j k*zc i y+delta i k*zc j y-delta i j*zc k y)

theorem actual_gamma{L:ℝ}(hL:0<L)(i j k:Idx)(y:Chart):gamma L i j k y=conn i j k y:=by
 unfold gamma
 rw [sum_eq_single k]
 · simp_rw [metric_pd]
   unfold inverse conn invPower
   rw [delta_self,mul_one]
   have Z:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
   field_simp [Z,den_ne y]
   ring
 · intro a _ E;simp [inverse,delta,Ne.symm E]
 · simp

lemma conn_smooth(i j k:Idx)(y:Chart):DifferentiableAt ℝ (conn i j k) y:=by
 unfold conn
 exact ((smooth_inv 1 y).const_mul _).mul
  ((((smooth_zc i y).const_mul _).add ((smooth_zc j y).const_mul _)).sub ((smooth_zc k y).const_mul _))

lemma gamma_trace(i:Idx)(y:Chart):(∑j:Idx,conn j j i y)=6*invPower 1 y*zc i y:=by
 fin_cases i <;>norm_num [conn,delta,Fin.sum_univ_five] <;>ring

#print axioms actual_metric
#print axioms actual_gamma
end AdS5CFT4.Protected.KK.InternalTT
