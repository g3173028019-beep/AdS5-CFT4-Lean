import AdS5CFT4.Gauge.STULongFuchsIndicial
/-! Exact positive Taylor-order nonresonance of the complete
fifteen-variable physical horizon system. The metric condition
is read through the actual original constraint matrix, not
inferred by counting perturbations. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset Matrix
open scoped BigOperators
theorem hor_metric_eigen_iff(J:HorCoeff)(s k ν n:ℂ)(a:State15)(na:J.A≠0)(nc:J.C≠0)(nd:horDet J s (Complex.I*k)≠0)(E:J.α=1):
    (horRHS J 0 s k ν a 0=n*a 0∧horRHS J 0 s k ν a 1=n*a 1∧horRHS J 0 s k ν a 2=n*a 2)↔
      shiftMetric J s (Complex.I*k) (ν+n) *ᵥ metVec a=horMatterAtH J (stateFields s k a):=by
  let d:=horMetric J 0 s k a
  have H:(horRHS J 0 s k ν a 0=n*a 0∧horRHS J 0 s k ν a 1=n*a 1∧horRHS J 0 s k ν a 2=n*a 2)↔
      d=shiftedDer J s k (ν+n) a:=by
    norm_num [horRHS,horNumerator,weight]
    constructor
    · rintro ⟨U,V,W⟩
      apply triple_ext
      · change d.u-ν*a 0=n*a 0 at U
        dsimp [shiftedDer];linear_combination U
      · change d.v-(ν+1)*a 1=n*a 1 at V
        dsimp [shiftedDer];linear_combination V
      · change d.w-(ν+1)*a 2=n*a 2 at W
        dsimp [shiftedDer];linear_combination W
    · intro HH
      change d.u-ν*a 0=n*a 0∧d.v-(ν+1)*a 1=n*a 1∧d.w-(ν+1)*a 2=n*a 2
      rw [HH]
      dsimp [shiftedDer]
      refine ⟨?_,?_,?_⟩ <;>ring
  rw [H,←true_shift_read J s k (ν+n) E a]
  unfold d horMetric
  rw [hor_solve_iff J s (Complex.I*k) _ _ na nc nd,eq_comm]
theorem matter_eigen_zero(J:HorCoeff)(s k ν n:ℂ)(a:State15)(E:J.ell=1)(EQ:∀i:N,J.ellq i=1)
    (F:J.D*s^2/J.A=ν^2)(hn:n≠0)(hn2:n+2*ν≠0)(T:∀i:Fin 15,horRHS J 0 s k ν a i=n*a i):
    ∀i:Fin 6,a (valIndex i)=0∧a (velIndex i)=0:=by
  intro i
  have V:=T (valIndex i)
  have W:=T (velIndex i)
  rw [(indicial_matter_pair J s k ν E EQ F a i).1] at V
  rw [(indicial_matter_pair J s k ν E EQ F a i).2] at W
  have Z:n*(n+2*ν)*a (valIndex i)=0:=by
    linear_combination -(n+ν)*V-W
  have X:(a (valIndex i))=0:=(mul_eq_zero.mp Z).resolve_left (mul_ne_zero hn hn2)
  rw [X] at V;simp at V
  exact ⟨X,V⟩
theorem hor_eigen_zero(J:HorCoeff)(s k ν n:ℂ)(a:State15)(na:J.A≠0)(nc:J.C≠0)(nd:horDet J s (Complex.I*k)≠0)
    (E:J.α=1)(EL:J.ell=1)(EQ:∀i:N,J.ellq i=1)(F:J.D*s^2/J.A=ν^2)
    (hn:n≠0)(hn2:n+2*ν≠0)(hm:0<(ν+n).re)(T:∀i:Fin 15,horRHS J 0 s k ν a i=n*a i):a=0:=by
  have X:=matter_eigen_zero J s k ν n a EL EQ F hn hn2 T
  have B0:=X 0;have B1:=X 1;have B2:=X 2
  have B3:=X 3;have B4:=X 4;have B5:=X 5
  norm_num [valIndex,velIndex] at B0 B1 B2 B3 B4 B5
  have H:= (hor_metric_eigen_iff J s k ν n a na nc nd E).mp ⟨T 0,T 1,T 2⟩
  have Z:horMatterAtH J (stateFields s k a)=0:=by
    funext i
    fin_cases i <;>norm_num [horMatterAtH,horUForce,horQForce,stateFields,Fin.sum_univ_three,
      B0.1,B0.2,B1.1,B1.2,B2.1,B2.2,B3.1,B3.2,B4.1,B4.2,B5.1,B5.2]
  rw [Z] at H
  have M:metVec a=0:=mulVec_injective_of_det_ne_zero (shift_nonzero J s (Complex.I*k) (ν+n) na nc E nd hm)
    (H.trans (mulVec_zero _).symm)
  have C0:=congrFun M (0:N);have C1:=congrFun M (1:N);have C2:=congrFun M (2:N)
  norm_num [metVec] at C0 C1 C2
  funext i
  fin_cases i
  · exact C0
  · exact C1
  · exact C2
  · exact B0.1
  · exact B0.2
  · exact B1.1
  · exact B1.2
  · exact B2.1
  · exact B2.2
  · exact B3.1
  · exact B3.2
  · exact B4.1
  · exact B4.2
  · exact B5.1
  · exact B5.2
theorem all_positive_taylor_orders(J:HorCoeff)(s k ν:ℂ)(a:State15)(na:J.A≠0)(nc:J.C≠0)(nd:horDet J s (Complex.I*k)≠0)
    (E:J.α=1)(EL:J.ell=1)(EQ:∀i:N,J.ellq i=1)(F:J.D*s^2/J.A=ν^2)(vp:0<ν.re)
    (n:ℕ)(np:0<n)(T:∀i:Fin 15,horRHS J 0 s k ν a i=(n:ℂ)*a i):a=0:=by
  apply hor_eigen_zero J s k ν (n:ℂ) a na nc nd E EL EQ F _ _ _ T
  · exact_mod_cast np.ne'
  · intro Z
    have R:=congrArg Complex.re Z
    norm_num [Complex.add_re,Complex.mul_re] at R
    have P:0<(n:ℝ):=by exact_mod_cast np
    linarith
  · norm_num [Complex.add_re]
    positivity
#print axioms all_positive_taylor_orders
end AdS5CFT4.Gauge.STULongDual
