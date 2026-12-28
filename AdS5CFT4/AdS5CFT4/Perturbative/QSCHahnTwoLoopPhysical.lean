import AdS5CFT4.Perturbative.QSCHahnTwoLoopInverse
import AdS5CFT4.Perturbative.QSCHahnPhysical
/-! # Arbitrary positive even spin: unique physical next-order Baxter correction
The source degree reduction and exact lower Hahn inverse are combined.
Reflection of the genuine source forces the unique solution even in
rapidity, reducing its degree to ≤S−2. The coupling coefficient is the
actual independently computed one-loop gauge/QSC harmonic readout;
the literal source long-range Baxter equation is recovered in u.
No claim of the complete general-spin two-loop harmonic evaluation or
finite-g gluing. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial

def halfGamma(S:ℕ):ℂ:=4*(TwistTwo.H S:ℂ)
def physicalTransferOne(S:ℕ):ℂ:=-(4+halfGamma S*(2*(S:ℂ)+1))
def physicalCorrection(g:Polynomial ℂ)(u:ℂ):ℂ:=g.eval (rapidity u)

theorem physical_source(S:ℕ)(u:ℂ):
    sourceF S (halfGamma S) (rapidity u)=
     (2-I*halfGamma S*(u+I/2))*q S (u+I)+
     (2+I*halfGamma S*(u-I/2))*q S (u-I)+physicalTransferOne S*q S u:=by
  unfold sourceF q physicalTransferOne
  rw [rapidity_plus,rapidity_minus]
  have A: -I*(u+I/2)=rapidity u:=by unfold rapidity;ring_nf;rw [I_sq];ring
  have B:I*(u-I/2)=1-rapidity u:=by unfold rapidity;ring_nf;rw [I_sq];ring
  rw [show 2-I*halfGamma S*(u+I/2)=2+halfGamma S*(-I*(u+I/2)) by ring,A,
    show I*halfGamma S*(u-I/2)=halfGamma S*(I*(u-I/2)) by ring,B]
  ring

theorem physical_shift(S:ℕ)(g:Polynomial ℂ)(u:ℂ):
    (u+I/2)^2*physicalCorrection g (u+I)+(u-I/2)^2*physicalCorrection g (u-I)-
    (2*u^2-(S:ℂ)*(S+1:ℂ)-1/2)*physicalCorrection g u=
    shiftOp S g (rapidity u):=by
  have H:=physical_D (fun z=>g.eval z) u
  unfold physicalCorrection shiftOp
  ring_nf at H ⊢
  simp only [I_sq] at H ⊢
  linear_combination H

theorem shift_reflect(S:ℕ)(g:Polynomial ℂ)(x:ℂ):
    shiftOp S (g.comp (C 1-X)) x=shiftOp S g (1-x):=by
  unfold shiftOp
  simp only [eval_comp,eval_sub,eval_C,eval_X]
  rw [Dreflect (fun z:ℂ=>g.eval z) x]

theorem reflect_solution(M:ℕ)(g:Polynomial ℂ)(G:g.natDegree<2*M)
    (H:∀x:ℂ,shiftOp (2*M) g x=sourceF (2*M) (halfGamma (2*M)) x):
    g.comp (C 1-X)=g:=by
  apply lower_solution_unique (S:=2*M)
  · have E:natDegree (g.comp (C 1-X))≤g.natDegree:=natDegree_comp_le.trans (by rw [one_minus_degree,mul_one])
    exact E.trans_lt G
  · exact G
  · intro x
    rw [shift_reflect,H,H,source_reflect,sign_even,one_mul]

theorem parity_degree {M:ℕ}(M0:0<M){g:Polynomial ℂ}(G:g.natDegree<2*M)
    (H:g.comp (C 1-X)=g):g.natDegree≤2*M-2:=by
  by_cases E:g=0
  · rw [E,natDegree_zero];omega
  · have F:=congrArg Polynomial.leadingCoeff H
    rw [leadingCoeff_comp (by rw [one_minus_degree];decide),one_minus_lc] at F
    have P:(-1:ℂ)^g.natDegree=1:=by
      apply mul_left_cancel₀ (mt leadingCoeff_eq_zero.mp E)
      simpa using F
    have OddFree:Even g.natDegree:=(neg_one_pow_eq_one_iff_even (by norm_num:(-1:ℂ)≠1)).mp P
    obtain ⟨a,E'⟩:=OddFree
    omega

theorem actual_even_source_solution {M:ℕ}(M0:0<M):
    ∃!g:Polynomial ℂ,g.natDegree<2*M∧
      ∀x:ℂ,shiftOp (2*M) g x=sourceF (2*M) (halfGamma (2*M)) x:=by
  have H:0<2*M:=by omega
  have N:2*M-1<2*M:=by omega
  obtain ⟨g,G,L⟩:=lower_inverse (2*M) (2*M-1) N
    (sourceP (2*M) (halfGamma (2*M))) (source_degree H _)
  have E:∀x:ℂ,shiftOp (2*M) g x=sourceF (2*M) (halfGamma (2*M)) x:=by
    intro x;rw [L,source_eval]
  refine ⟨g,⟨G.trans_lt N,E⟩,?_⟩
  intro p P
  exact lower_solution_unique P.1 (G.trans_lt N) (fun x=> (P.2 x).trans (E x).symm)

theorem actual_even_two_loop_baxter {M:ℕ}(M0:0<M):
    ∃g:Polynomial ℂ,g.natDegree≤2*M-2∧
      (∀u:ℂ,physicalCorrection g (-u)=physicalCorrection g u)∧
      (∀u:ℂ,(u+I/2)^2*physicalCorrection g (u+I)+(u-I/2)^2*physicalCorrection g (u-I)-
        (2*u^2-(2*M:ℂ)*(2*M+1:ℂ)-1/2)*physicalCorrection g u=
        (2-I*halfGamma (2*M)*(u+I/2))*q (2*M) (u+I)+
        (2+I*halfGamma (2*M)*(u-I/2))*q (2*M) (u-I)+
        physicalTransferOne (2*M)*q (2*M) u):=by
  obtain ⟨g,⟨G,L⟩,_⟩:=actual_even_source_solution M0
  have R:=reflect_solution M g G L
  refine ⟨g,parity_degree M0 G R,?_,?_⟩
  · intro u
    unfold physicalCorrection
    rw [rapidity_neg]
    have E:=congrArg (fun p:Polynomial ℂ=>p.eval (rapidity u)) R
    simpa only [eval_comp,eval_sub,eval_C,eval_X] using E
  · intro u
    convert (physical_shift (2*M) g u).trans ((L (rapidity u)).trans (physical_source (2*M) u)) using 1 <;>push_cast <;>ring

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.actual_even_source_solution
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.actual_even_two_loop_baxter
