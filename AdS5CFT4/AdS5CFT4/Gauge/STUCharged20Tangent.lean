import AdS5CFT4.Gauge.STUCharged20Potential
/-! Genuine first variation of the actual chart at its positive
unimodular STU background. The scalar current has no linear gauge
source at the throat (background DT=0); the constant gauge
displacement in the full six-dimensional field space was
proved independently, including cross variation with arbitrary F. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCharged20
open Real Matrix
open scoped BigOperators
theorem actual_background(X:Vec)(i:Fin 3):T X i 0 0=bkg X:=by
  have Z:Q 0 0=1:=by ext j k;fin_cases j <;>fin_cases k <;>norm_num [Q,a,chart,Matrix.one_apply]
  unfold T bkg
  simp [Z]
theorem actual_background_inv(X:Vec)(i:Fin 3):S X i 0 0=bkgInv X:=by
  have Z:Qinv 0 0=1:=by ext j k;fin_cases j <;>fin_cases k <;>norm_num [Qinv,a,chart,Matrix.one_apply]
  unfold S bkgInv
  simp [Z]

theorem Q_ray_jet(s t:ℝ)(u v:Fin 2):
    HasDerivAt (fun e=>Q (e*s) (e*t) u v) (mode s t u v) 0:=by
  have A:HasDerivAt (aRay s t) 0 0:=by simpa [aD] using ray_jet s t 0
  have S:=((hasDerivAt_id (0:ℝ)).mul_const s)
  have T:=((hasDerivAt_id (0:ℝ)).mul_const t)
  fin_cases u <;>fin_cases v
  · simpa [Q,chart,mode,ray_factor] using A.fun_add S
  · simpa [Q,chart,mode] using T
  · simpa [Q,chart,mode] using T
  · simpa [Q,chart,mode,ray_factor] using A.fun_sub S

theorem actual_chart_tangent(X:Vec)(i:Fin 3)(s t:ℝ)(u v:Fin 2×Fin 3):
    HasDerivAt (fun ε=>T X i (ε*s) (ε*t) u v) (fluct X i s t u v) 0:=by
  obtain ⟨u,j⟩:=u
  obtain ⟨v,k⟩:=v
  unfold T fluct
  by_cases H:j=k
  · subst k
    by_cases J:j=i
    · subst j
      simpa [Matrix.blockDiagonal_apply,Matrix.smul_apply] using (Q_ray_jet s t u v).const_mul (X i)
    · simpa [Matrix.blockDiagonal_apply,J,Matrix.smul_apply] using
        (hasDerivAt_const (0:ℝ) (X j*(1:Two) u v))
  · simpa [Matrix.blockDiagonal_apply,H] using (hasDerivAt_const (0:ℝ) (0:ℝ))

theorem commutator_first(X:Vec)(i:Fin 3)(s t:ℝ)(Xp:∀i,0<X i):
    bkgInv X*fluct X i s t-fluct X i s t*bkgInv X=0:=by
  rw [actual_normalized_tangent X i s t Xp]
  have H:fluct X i s t*bkgInv X=bareMode i s t:=by
    unfold fluct bkgInv bareMode
    rw [←Matrix.blockDiagonal_mul]
    congr 1;funext j
    by_cases I:j=i
    · subst j;simp [smul_mul_assoc,mul_smul_comm,smul_smul,(Xp i).ne']
    · simp [I]
  rw [H,sub_self]

theorem stress_linear_trace(X A:Vec)(i:Fin 3)(s t ds dt:ℝ)(Xp:∀i,0<X i):
    (bkgInv X*(fluct X i ds dt+(F A*fluct X i s t-fluct X i s t*F A))).trace=0:=by
  rw [actual_covariance,actual_normalized_tangent X i _ _ Xp]
  unfold bareMode
  rw [Matrix.trace_blockDiagonal]
  apply Finset.sum_eq_zero
  intro j _
  by_cases H:j=i <;>simp [H,mode_trace]

#print axioms actual_chart_tangent
#print axioms commutator_first
#print axioms stress_linear_trace
end AdS5CFT4.Gauge.STUCharged20
