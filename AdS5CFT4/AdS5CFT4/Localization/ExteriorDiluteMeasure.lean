import AdS5CFT4.Localization.ExteriorDiluteBound
import AdS5CFT4.Localization.FermiCoupling
import AdS5CFT4.Localization.ExteriorCenter
import AdS5CFT4.Localization.Planar
/-! Bind the generic collision estimate to the original finite
Hermite compression and measured exterior character, not to a
fictitious independent eigenvalue distribution. -/
noncomputable section
open Real Finset Matrix Polynomial MeasureTheory
namespace AdS5CFT4.Localization.ExteriorDilute
open FermiSpectrum ExteriorWilson DoubleWilson

theorem actual_product(N:ℕ)(t:ℝ):
    generating N t=poly univ (eig N t):=by
  apply Polynomial.funext
  intro y
  rw [determinant_generating,←Polynomial.coe_evalRingHom,RingHom.map_det]
  have M:Matrix.map (1+(Polynomial.X:ℝ[X]) • (occupied N t).map Polynomial.C)
      (Polynomial.evalRingHom y)=1+y • occupied N t:=by
    ext i j;by_cases eq:i=j <;> simp [Matrix.one_apply,eq] <;> ring
  change ((1+(Polynomial.X:ℝ[X]) • (occupied N t).map Polynomial.C).map (Polynomial.evalRingHom y)).det=_
  rw [M,det_fugacity]
  change _=(poly univ (eig N t)).eval y
  simp only [poly,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  apply Finset.prod_congr rfl
  intro i _
  ring

theorem actual_elem(N k:ℕ)(t:ℝ):elem univ (eig N t) k=extU N k t:=by
  rw [elem,←actual_product,generating_coeff]

theorem actual_total{N:ℕ}(N0:0<N)(t:ℝ):total univ (eig N t)=(N:ℝ)*wilson N t:=by
  unfold total
  simp_rw [←actual_mean]
  rw [sum_moments,←one_trace N0]

theorem actual_second_bound{N:ℕ}(N0:0<N)(t:ℝ):second univ (eig N t)≤(N:ℝ)*wilson N (2*t):=by
  have H:0≤∑j,cost N t j:=sum_nonneg (fun j _=>by unfold cost;exact integral_nonneg (fun x=>by positivity))
  simp only [cost_split,sum_sub_distrib,sum_moments,←one_trace N0] at H
  exact sub_nonneg.mp H

theorem wilson_positive{N:ℕ}(N0:0<N)(t:ℝ):0<wilson N t:=by
  rw [wilson_associated,associatedAtNeg]
  apply div_pos (mul_pos (exp_pos _) _) (by exact_mod_cast N0)
  apply sum_pos'
  · intro k _;positivity
  · refine ⟨0,mem_range.mpr N0,?_⟩
    simp [show (0:ℝ)<N by exact_mod_cast N0]

theorem actual_total_pos{N:ℕ}(N0:0<N)(t:ℝ):0<total univ (eig N t):=by
  rw [actual_total N0]
  exact mul_pos (by exact_mod_cast N0) (wilson_positive N0 t)

theorem actual_collision_bound{N:ℕ}(N0:0<N)(t:ℝ):
    collision univ (eig N t)≤wilson N (2*t)/((N:ℝ)*(wilson N t)^2):=by
  unfold collision
  rw [actual_total N0]
  apply (div_le_div_of_nonneg_right (actual_second_bound N0 t) (sq_nonneg _)).trans_eq
  have A:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  field_simp [A] <;> ring

theorem uniform_elem(N k:ℕ):elem (univ:Finset (Fin N)) (fun _=>1) k=(N.choose k:ℝ):=by
  unfold elem poly
  simp [coeff_one_add_X_pow]

theorem uniform_prob(N k:ℕ):
    prob (univ:Finset (Fin N)) (fun _=>1) k=(k.factorial:ℝ)*(N.choose k:ℝ)/(N:ℝ)^k:=by
  unfold prob total
  rw [uniform_elem]
  simp

theorem uniform_collision{N:ℕ}(N0:0<N):
    collision (univ:Finset (Fin N)) (fun _=>1)=1/(N:ℝ):=by
  unfold collision total second
  simp only [one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have A:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  field_simp [A]

#print axioms actual_elem
#print axioms actual_collision_bound
#print axioms uniform_prob
end AdS5CFT4.Localization.ExteriorDilute
