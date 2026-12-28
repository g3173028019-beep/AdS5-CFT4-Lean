import AdS5CFT4.Gauge.RindlerKGMetric
import AdS5CFT4.Gauge.RindlerThermal
/-! Real, minimally coupled probe Klein--Gordon action on the actual pure
AdS5 ball wedge. The static Killing energy is independently the Legendre
Hamiltonian and the future-unit-normal stress charge. Restrict positivity
to nonnegative mass squared (no general BF-bound extension). -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler.Energy
open AdS5CFT4.Gauge.Rindler Real Matrix
abbrev Spatial:=Fin 4
def w(L:ℝ)(q:Idx→ℝ)(i:Idx):ℝ:=volumeDensity (q 1) (q 2)*inverseDiag L (q 1) (q 2) i
def A(L:ℝ)(q:Idx→ℝ):ℝ:= -w L q 0
def B(L:ℝ)(q:Idx→ℝ)(i:Spatial):ℝ:=w L q i.succ
def mu(M2:ℝ)(q:Idx→ℝ):ℝ:=volumeDensity (q 1) (q 2)*M2

def rawAction(L M2:ℝ)(q:Idx→ℝ)(φ:ℝ)(d:Idx→ℝ):ℝ:=
  -sqrt (-(metric L (q 1) (q 2)).det)/2*
    ((∑i:Idx,∑j:Idx, inverse L (q 1) (q 2) i j*d i*d j)+M2*φ^2)
def energy(L M2:ℝ)(q:Idx→ℝ)(φ:ℝ)(d:Idx→ℝ):ℝ:=
  (A L q*(d 0)^2+(∑i:Spatial,B L q i*(d i.succ)^2)+mu M2 q*φ^2)/2
def diagonalAction(L M2:ℝ)(q:Idx→ℝ)(φ:ℝ)(d:Idx→ℝ):ℝ:=
  (A L q*(d 0)^2-(∑i:Spatial,B L q i*(d i.succ)^2)-mu M2 q*φ^2)/2

theorem action_original {L:ℝ}{q:Idx→ℝ}(lp:0<L)(rp:L<q 1)(M2 φ:ℝ)(d:Idx→ℝ):
    rawAction L M2 q φ d=diagonalAction L M2 q φ d:=by
  unfold rawAction diagonalAction
  rw [true_volume lp rp]
  unfold A B w mu
  norm_num [Fin.sum_univ_succ,inverse,inverseDiag,Matrix.diagonal_apply]
  ring

theorem original_momentum {L:ℝ}{q:Idx→ℝ}(lp:0<L)(rp:L<q 1)(M2 φ:ℝ)(d:Idx→ℝ):
    HasDerivAt (fun u=>rawAction L M2 q φ (Function.update d 0 u)) (A L q*d 0) (d 0):=by
  have E:(fun u=>rawAction L M2 q φ (Function.update d 0 u))=
      fun u=>(A L q*u^2-(∑i:Spatial,B L q i*(d i.succ)^2)-mu M2 q*φ^2)/2:=by
    funext u
    rw [action_original lp rp,diagonalAction]
    simp [Function.update_of_ne (Fin.succ_ne_zero _)]
  rw [E]
  apply (((((hasDerivAt_pow 2 (d 0)).const_mul (A L q)).sub_const
    (∑i:Spatial,B L q i*(d i.succ)^2)).sub_const (mu M2 q*φ^2)).div_const 2).congr_deriv
  ring

theorem canonical_levendre {L:ℝ}{q:Idx→ℝ}(lp:0<L)(rp:L<q 1)(M2 φ:ℝ)(d:Idx→ℝ):
    deriv (fun u=>rawAction L M2 q φ (Function.update d 0 u)) (d 0)*d 0 -
      rawAction L M2 q φ d=energy L M2 q φ d:=by
  rw [(original_momentum lp rp M2 φ d).deriv,action_original lp rp]
  unfold diagonalAction energy
  ring

def originalStress(L M2:ℝ)(q:Idx→ℝ)(φ:ℝ)(d:Idx→ℝ)(i j:Idx):ℝ:=
  d i*d j-metric L (q 1) (q 2) i j/2*
    ((∑a:Idx,∑b:Idx,inverse L (q 1) (q 2) a b*d a*d b)+M2*φ^2)
def inducedSlice(L:ℝ)(q:Idx→ℝ):Matrix Spatial Spatial ℝ:=
  fun i j=>metric L (q 1) (q 2) i.succ j.succ
def unitNormal(L:ℝ)(q:Idx→ℝ):Idx→ℝ:=fun i=>if i=0 then 1/sqrt (lapse L (q 1)) else 0

theorem unit_normal {L:ℝ}{q:Idx→ℝ}(lp:0<L)(rp:L<q 1):
    (∑i:Idx,∑j:Idx,unitNormal L q i*metric L (q 1) (q 2) i j*unitNormal L q j)= -1:=by
  have f:=lapse_pos lp rp
  norm_num [Fin.sum_univ_succ,unitNormal,metric,metricDiag,Matrix.diagonal_apply]
  field_simp [(sqrt_pos.mpr f).ne']
  nlinarith [Real.sq_sqrt f.le]

theorem slice_density {L:ℝ}{q:Idx→ℝ}(lp:0<L)(rp:L<q 1):
    sqrt (inducedSlice L q).det=volumeDensity (q 1) (q 2)/sqrt (lapse L (q 1)):=by
  have f:=lapse_pos lp rp
  have E:inducedSlice L q=Matrix.diagonal (fun i:Spatial=>metricDiag L (q 1) (q 2) i.succ):=by
    ext i j;simp [inducedSlice,metric,Matrix.diagonal_apply]
  have D:(inducedSlice L q).det=(volumeDensity (q 1) (q 2)/sqrt (lapse L (q 1)))^2:=by
    rw [E,Matrix.det_diagonal]
    norm_num [Fin.prod_univ_succ,metricDiag,volumeDensity,div_pow,Real.sq_sqrt f.le]
    ring
  rw [D,Real.sqrt_sq (by have:=lp.trans rp;unfold volumeDensity;positivity)]

theorem scalar_stress0 {L:ℝ}{q:Idx→ℝ}(lp:0<L)(rp:L<q 1)(M2 φ:ℝ)(d:Idx→ℝ):
    volumeDensity (q 1) (q 2)/lapse L (q 1)*originalStress L M2 q φ d 0 0=
      energy L M2 q φ d:=by
  have f:=lapse_pos lp rp
  unfold originalStress energy A B w mu
  norm_num [Fin.sum_univ_succ,metric,metricDiag,inverse,inverseDiag,Matrix.diagonal_apply]
  field_simp [f.ne'] <;> ring

theorem physical_killing_charge {L:ℝ}{q:Idx→ℝ}(lp:0<L)(rp:L<q 1)(M2 φ:ℝ)(d:Idx→ℝ):
    sqrt (inducedSlice L q).det*(∑i:Idx,unitNormal L q i*originalStress L M2 q φ d i 0)=
      energy L M2 q φ d:=by
  rw [slice_density lp rp]
  have K:(∑i:Idx,unitNormal L q i*originalStress L M2 q φ d i 0)=
      (1/sqrt (lapse L (q 1)))*originalStress L M2 q φ d 0 0:=by
    norm_num [Fin.sum_univ_succ,unitNormal]
  rw [K,←mul_assoc,div_mul_div_comm,mul_one,←pow_two,Real.sq_sqrt (lapse_pos lp rp).le]
  exact scalar_stress0 lp rp M2 φ d

theorem positive_coefficients {L:ℝ}{q:Idx→ℝ}(lp:0<L)(rp:L<q 1):
    0<A L q ∧ ∀i:Spatial,0<B L q i:=by
  have f:=lapse_pos lp rp;have r:=lp.trans rp
  constructor
  · simp [A,w,inverseDiag,volumeDensity];positivity
  · intro i;fin_cases i <;>simp [B,w,inverseDiag,volumeDensity] <;>positivity

theorem classical_energy_nonneg {L M2:ℝ}{q:Idx→ℝ}(lp:0<L)(rp:L<q 1)(mp:0≤M2)(φ:ℝ)(d:Idx→ℝ):
    0≤energy L M2 q φ d:=by
  obtain ⟨P,Q⟩:=positive_coefficients lp rp
  have R:0≤∑i:Spatial,B L q i*(d i.succ)^2:=Finset.sum_nonneg (fun i _=>mul_nonneg (Q i).le (sq_nonneg _))
  have Z:0≤mu M2 q:=by unfold mu volumeDensity;have:=lp.trans rp;positivity
  unfold energy
  positivity

#print axioms canonical_levendre
#print axioms physical_killing_charge
#print axioms classical_energy_nonneg
end AdS5CFT4.Gauge.Rindler.Energy
