import Mathlib
/-! The Cartan mass-response direction form is the squared norm on the
trace-free SU(N) Cartan, with the overall coefficient fixed by the
positive root count rather than by a low-rank fit. -/
noncomputable section
open Finset
namespace AdS5CFT4.Localization.WallMassHessian
theorem root_quadratic {n:ℕ}(v:Fin n→ℝ):
    ∑i,∑j∈univ.filter (i<·),(v j-v i)^2=
      (n:ℝ)*∑i,v i^2-(∑i,v i)^2:=by
  have E (i j:Fin n):
      (v j-v i)^2=(if i < j then (v j-v i)^2 else 0)+(if j < i then (v i-v j)^2 else 0):=by
    rcases lt_trichotomy i j with L|L|L
    · simp [L,not_lt_of_gt L]
    · simp [L]
    · simp [L,not_lt_of_gt L];ring
  have S: (∑i,∑j,(v j-v i)^2)=2*(∑i,∑j∈univ.filter (i<·),(v j-v i)^2):=by
    calc
      _=(∑i:Fin n,∑j:Fin n,((if i < j then (v j-v i)^2 else 0)+(if j < i then (v i-v j)^2 else 0))):=by
        apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;exact E i j
      _=_:=?Q
    case Q =>
      simp_rw [sum_add_distrib]
      rw [sum_comm (f:=fun i j:Fin n ↦if j < i then (v i-v j)^2 else 0)]
      simp only [sum_filter]
      ring
  have V : (∑i,∑j,(v j-v i)^2)=2*((n:ℝ)*∑i,v i^2-(∑i,v i)^2):=by
    simp_rw [show ∀i j:Fin n,(v j-v i)^2=(v j)^2-2*v i*v j+(v i)^2 from fun i j↦by ring,sum_add_distrib,sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,←sum_mul]
    ring
  linarith
theorem tracefree_quadratic {n:ℕ}(v:Fin n→ℝ)(T:∑i,v i=0):
    ∑i,∑j∈univ.filter (i<·),(v j-v i)^2=(n:ℝ)*∑i,v i^2:=by rw [root_quadratic,T];ring
#print axioms root_quadratic
end AdS5CFT4.Localization.WallMassHessian
