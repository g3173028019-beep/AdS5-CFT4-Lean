import AdS5CFT4.Perturbative.QSCHahnOrderedRoots
import AdS5CFT4.Perturbative.QSCHahnBethe
import AdS5CFT4.Perturbative.XXXCountingPhase
/-! # Actual noncompact SL(2) Bethe root product and logarithmic branch
Only the generic complex arctan phase factor is reused from the
compact XXX lane. The genuine SL(2) scattering is reciprocal, yielding
a PLUS counting term, not the compact subtraction. Include the self
factor -1 explicitly. The half-integer lattice follows from the
actual complex exponential equation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Real Finset
open scoped BigOperators
open XXX.Counting

def noncompactRational {n:ℕ}(r:Fin n→ℝ)(i:Fin n):Prop:=
  factor (1/2) (r i)^2= -(∏j:Fin n,(factor 1 (r i-r j))⁻¹)

theorem reciprocal_factor(a x:ℝ):
    (factor a x)⁻¹=((x:ℂ)-I*(a:ℂ))/((x:ℂ)+I*(a:ℂ)):=by
  unfold factor
  rw [inv_div]

set_option maxHeartbeats 700000 in
theorem actual_noncompact_rational(n:ℕ)(i:Fin n):noncompactRational (rootOrder n) i:=by
  let r:Fin n→ℝ:=rootOrder n
  have H:=Bethe n (ordered_root n i)
  change (((r i:ℂ)+I/2)/((r i:ℂ)-I/2))^2= -q n ((r i:ℂ)-I)/q n ((r i:ℂ)+I) at H
  have N:jacScale n≠0:=jacScale_ne n
  unfold noncompactRational
  change factor (1/2) (r i)^2= -(∏j:Fin n,(factor 1 (r i-r j))⁻¹)
  calc
    _=(((r i:ℂ)+I/2)/((r i:ℂ)-I/2))^2:=by unfold factor;push_cast;ring
    _= -q n ((r i:ℂ)-I)/q n ((r i:ℂ)+I):=H
    _= -((∏j:Fin n,(((r i:ℂ)-I)-(r j:ℂ)))/(∏j:Fin n,(((r i:ℂ)+I)-(r j:ℂ)))):=by
      rw [q_ordered_product n ((r i:ℂ)-I),q_ordered_product n ((r i:ℂ)+I)]
      change -(jacScale n*(∏j:Fin n,(((r i:ℂ)-I)-(r j:ℂ))))/
        (jacScale n*(∏j:Fin n,(((r i:ℂ)+I)-(r j:ℂ))))=_
      rw [neg_div,mul_div_mul_left _ _ N]
    _= -(∏j:Fin n,(factor 1 (r i-r j))⁻¹):=by
      rw [←prod_div_distrib]
      congr 1
      apply prod_congr rfl
      intro j _
      rw [reciprocal_factor]
      push_cast
      congr 1 <;>ring

def sl2Phase {n:ℕ}(r:Fin n→ℝ)(x:ℝ):ℝ:=theta (1/2) x+(∑j:Fin n,theta 1 (x-r j))/2

theorem sl2Phase_arctan {n:ℕ}(r:Fin n→ℝ)(x:ℝ):
    sl2Phase r x=2*Real.arctan (2*x)+∑j:Fin n,Real.arctan (x-r j):=by
  unfold sl2Phase theta
  rw [show x/(1/2:ℝ)=2*x by ring]
  simp only [div_one,←mul_sum]
  ring

theorem reciprocal_phase {a x:ℝ}(A:0<a):
    (factor a x)⁻¹= -Complex.exp ((theta a x:ℂ)*I):=by
  rw [factor_phase A,inv_neg,←Complex.exp_neg]
  congr 1
  ring

theorem noncompact_exp {M:ℕ}(r:Fin (2*M)→ℝ)(i:Fin (2*M))(H:noncompactRational r i):
    Complex.exp (-(2*(sl2Phase r (r i)):ℝ)*I)= -1:=by
  unfold noncompactRational at H
  simp_rw [factor_phase (by norm_num:(0:ℝ)<1/2),reciprocal_phase (by norm_num:(0:ℝ)<1)] at H
  rw [neg_sq,←Complex.exp_natCast_mul] at H
  have E:(∏j:Fin (2*M),-Complex.exp ((theta 1 (r i-r j):ℂ)*I))=
      Complex.exp (∑j:Fin (2*M),((theta 1 (r i-r j):ℂ)*I)):=by
    have Q:(∏j:Fin (2*M),-Complex.exp ((theta 1 (r i-r j):ℂ)*I))=
      ∏j:Fin (2*M),((-1:ℂ)*Complex.exp ((theta 1 (r i-r j):ℂ)*I)):=by
        apply prod_congr rfl
        intro j _
        rw [neg_one_mul]
    rw [Q,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,sign_even,one_mul,←Complex.exp_sum]
  rw [E] at H
  have F:-(2*(sl2Phase r (r i)):ℝ)*I=
    2*(-(theta (1/2) (r i):ℂ)*I)-(∑j:Fin (2*M),((theta 1 (r i-r j):ℂ)*I)):=by
    unfold sl2Phase
    push_cast
    rw [←sum_mul]
    ring
  rw [F,Complex.exp_sub]
  norm_num at H
  rw [show 2*(-(theta (1/2) (r i):ℂ)*I)= -(2*((theta (1/2) (r i):ℂ)*I)) by ring,H]
  rw [neg_div,div_self (Complex.exp_ne_zero _)]

theorem noncompact_half_integer {M:ℕ}(r:Fin (2*M)→ℝ)(i:Fin (2*M))
    (H:noncompactRational r i):∃m:ℤ,sl2Phase r (r i)=π*((m:ℝ)+1/2):=by
  have E:=noncompact_exp r i H
  rw [←Complex.exp_neg_pi_mul_I,Complex.exp_eq_exp_iff_exists_int] at E
  obtain ⟨m,K⟩:=E
  have J:=congrArg Complex.im K
  push_cast at J
  norm_num [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] at J
  refine ⟨-m,?_⟩
  push_cast
  linear_combination -J/2

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.actual_noncompact_rational
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.noncompact_half_integer
