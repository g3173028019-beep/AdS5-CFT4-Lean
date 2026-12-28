import AdS5CFT4.Perturbative.QSCKonishiLeadingBasis

/-! Actual twist-two spin-two Konishi charge matrix at
arbitrary real noninteger dimension Δ>4. The entire
physical leading basis remains nonzero and all
positive even differences are nonresonant; no weak
window upper bound Δ<5 is needed for these facts. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix

def NonintegerDim(d:ℝ):Prop:=∀n:ℤ,d≠(n:ℝ)

theorem kinH_m_regular_all(d:ℝ)(D:4<d)(i a:Fin 4):kinH d i≠kinM a:=by
  intro H
  have T:=congrArg Complex.re H
  fin_cases i <;> fin_cases a <;>
    norm_num [kinH,kinM,Complex.div_re,Complex.sub_re,Complex.add_re] at T <;> linarith

theorem kinH_even_nonresonant_all(d:ℝ)(D:4<d)(J:NonintegerDim d)(n:ℕ)(N:0<n)(i j:Fin 4):
    kinH d i-2*(n:ℂ)≠kinH d j:=by
  intro H
  have T:=congrArg Complex.re H
  have N0:(0:ℝ)<(n:ℝ):=by exact_mod_cast N
  have N1:(1:ℝ)≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  fin_cases i <;> fin_cases j <;>
    norm_num [kinH,Complex.div_re,Complex.sub_re,Complex.add_re,Complex.mul_re] at T <;>
    first
    | linarith
    | apply J (2*(n:ℤ));push_cast;linarith
    | apply J (2*(n:ℤ)+1);push_cast;linarith
    | apply J (2*(n:ℤ)-1);push_cast;linarith

theorem kin_rational_term_all(d:ℝ)(D:4<d)(i a:Fin 4):
    I*kinProducts d a/(kinH d i-kinM a)=
      (∏j∈Finset.univ.erase i,(kinM a-kinH d j))/(∏j∈Finset.univ.erase a,(kinM a-kinM j)):=by
  rw [actual_kinProducts,←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  field_simp [kin_denominator_ne a,sub_ne_zero.mpr (kinH_m_regular_all d D i a)]
  ring_nf
  simp [I_sq] <;>ring

theorem kin_rational_lead_all(d:ℝ)(D:4<d)(i:Fin 4):
    (∑a:Fin 4,I*kinProducts d a/(kinH d i-kinM a))=1:=by
  simp_rw [kin_rational_term_all d D i]
  have E0:Finset.univ.erase (0:Fin 4)={1,2,3}:=by decide
  have E1:Finset.univ.erase (1:Fin 4)={0,2,3}:=by decide
  have E2:Finset.univ.erase (2:Fin 4)={0,1,3}:=by decide
  have E3:Finset.univ.erase (3:Fin 4)={0,1,2}:=by decide
  fin_cases i <;>
    norm_num [kinH,kinM,Fin.sum_univ_four,E0,E1,E2,E3,Finset.prod_insert] <;> ring

theorem kin_leading_pair_all(A R:Vec4)(d:ℝ)(D:4<d)(P:∀a,A a*R a=kinProducts d a)(i:Fin 4):
    (∑a:Fin 4,R a*kinLeading A d a i)=1:=by
  rw [←kin_rational_lead_all d D i]
  apply Finset.sum_congr rfl
  intro a _
  unfold kinLeading
  rw [←P a]
  ring

theorem kin_leading_matrix_all(A R:Vec4)(d:ℝ)(D:4<d)(P:∀a,A a*R a=kinProducts d a):
    exponentMatrix kinM A R*kinLeading A d=kinLeading A d*diagonal (kinH d):=by
  ext a i
  unfold exponentMatrix
  rw [add_mul,Matrix.add_apply,diagonal_mul,mul_diagonal,vecMulVec_mul,vecMulVec_apply,vecMul_apply_eq_sum]
  change kinM a*kinLeading A d a i+(I*A a)*(∑b:Fin 4,R b*kinLeading A d b i)=kinLeading A d a i*kinH d i
  rw [kin_leading_pair_all A R d D P i]
  unfold kinLeading
  field_simp [sub_ne_zero.mpr (kinH_m_regular_all d D i a)]
  ring

theorem kin_leading_det_all(A R:Vec4)(d:ℝ)(D:4<d)(P:∀a,A a*R a=kinProducts d a):
    det (kinLeading A d)≠0:=by
  apply leading_det_nonzero kinM (kinH d) A R (kinLeading A d) (kin_leading_matrix_all A R d D P)
    (kinH_injective d D)
  intro i Z
  have J:=congrFun Z (0:Fin 4)
  have J0:A 0*R 0≠0:=by rw [P 0]; exact kin_product0_ne d D
  have K:A 0≠0:=left_ne_zero_of_mul J0
  change I*A 0/(kinH d i-kinM 0)=0 at J
  exact div_ne_zero (mul_ne_zero I_ne_zero K) (sub_ne_zero.mpr (kinH_m_regular_all d D i 0)) J

#print axioms kinH_even_nonresonant_all
#print axioms kin_leading_det_all
end AdS5CFT4.Perturbative.QSC.MixedQ
