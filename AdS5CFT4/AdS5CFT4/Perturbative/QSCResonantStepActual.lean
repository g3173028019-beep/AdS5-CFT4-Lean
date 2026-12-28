import AdS5CFT4.Perturbative.QSCKonishiIntegerResonance
import AdS5CFT4.Perturbative.QSCAdaptiveSeedComparison
import AdS5CFT4.Perturbative.QSCParameterSeedStep

/-! Fredholm compatibility is necessary as well as
sufficient for the next genuine analytic even seed,
not merely for a chosen constant correction. Earlier
nonresonant orders force any alternative seed to
agree through the lower Taylor coefficients. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter
open scoped Topology

theorem seed_next_iff_actual_solve {p r:ℂ→Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}
    (K:0<k)(S:ColumnSeed p r m h v k)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (NR:∀n:ℕ,0<n→n<k→det (coeffOperator m (p 0) (r 0) (h-2*(n:ℂ)))≠0):
    Nonempty (ColumnSeed p r m h v (k+1)) ↔
      ∃c:Vec4,coeffOperator m (p 0) (r 0) (h-2*(k:ℂ))*ᵥc= -I • S.rem 0:=by
  constructor
  · rintro ⟨T⟩
    let U:=T.lowerOrder k (Nat.le_succ k)
    obtain ⟨G,A,E⟩:=seed_difference_to_order U S P R NR (k-1) (by omega)
    have E0(w:ℂ)(a:Fin 4):U.B w a-S.B w a=w^(2*k)*G w a:=by
      have J:=E w a
      rwa [show k-1+1=k by omega] at J
    have G0(a:Fin 4):HasDerivAt (fun w=>actualResidual p r m (h-2*(k:ℂ)) G w a)
        (-S.rem 0 a) 0:=by
      have F:AnalyticAt ℂ (fun w=>U.rem w a-S.rem w a) 0:=(U.regular.2 a).sub (S.regular.2 a)
      have H:HasDerivAt (fun w:ℂ=>w*(U.rem w a-S.rem w a)) (-S.rem 0 a) 0:=by
        have Y:U.rem 0 a=0:=by
          unfold U ColumnSeed.lowerOrder
          change (0:ℂ)^(2*((k+1)-k))*T.rem 0 a=0
          rw [show 2*(k+1-k)=2 by omega]
          simp
        simpa [Y] using (hasDerivAt_id' (x:=(0:ℂ))).fun_mul F.differentiableAt.hasDerivAt
      have J:=divided_difference_residual U S k le_rfl G E0 a
      simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add,pow_one] at J
      exact H.congr_of_eventuallyEq J
    refine ⟨G 0,?_⟩
    funext a
    have A1:=residual_constant_plus p r m (h-2*(k:ℂ)) G P R A a
    have J:=A1.unique (G0 a)
    have L:=congrArg (fun x:ℂ=>I*x) J
    change I*(-I*((coeffOperator m (p 0) (r 0) (h-2*(k:ℂ))*ᵥG 0) a))=I*(-S.rem 0 a) at L
    rw [Pi.smul_apply,smul_eq_mul]
    have E0':I*(-I*((coeffOperator m (p 0) (r 0) (h-2*(k:ℂ))*ᵥG 0) a))=
        (coeffOperator m (p 0) (r 0) (h-2*(k:ℂ))*ᵥG 0) a:=by
      rw [←mul_assoc,mul_neg,←pow_two,I_sq,neg_neg,one_mul]
    rw [E0',mul_neg] at L
    simpa only [neg_mul] using L
  · rintro ⟨c,C⟩
    obtain ⟨T,_⟩:=seed_next_exact p r m h v P R k K S c C
    exact ⟨T⟩

theorem actual_Konishi_resonant_step {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}{i j:Fin 4}
    (K:0<k)(D:4<d)(J:kinH d i-2*(k:ℂ)=kinH d j)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(L:∀a,p 0 a*r 0 a=kinProducts d a)
    (NR:∀n:ℕ,0<n→n<k→∀b,kinH d i-2*(n:ℂ)≠kinH d b)
    (S:ColumnSeed p r kinM (kinH d i) ((kinLeading (p 0) d).col i) k):
    Nonempty (ColumnSeed p r kinM (kinH d i) ((kinLeading (p 0) d).col i) (k+1)) ↔
      ((kinLeading (p 0) d)⁻¹*ᵥ(-I • S.rem 0)) j=0:=by
  have V:=kin_leading_det_all _ _ d D L
  have E:=kin_leading_matrix_all _ _ d D L
  rw [seed_next_iff_actual_solve K S P R
    (fun n H H1=>coeffOperator_det _ _ _ _ _ V E _ (NR n H H1)),J]
  exact coeffOperator_resonant_solvable _ _ _ _ _ V E (kinH_injective d D) j _

#print axioms seed_next_iff_actual_solve
#print axioms actual_Konishi_resonant_step
end AdS5CFT4.Perturbative.QSC.MixedQ
