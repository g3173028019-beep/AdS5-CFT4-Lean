import AdS5CFT4.Perturbative.QSCKonishiNonresonance

/-! Explicit actual leading basis for twist-two spin-two
Konishi on 4<Δ<5. Enforce the physical charge coefficient
products (1504.06640 Eq.13) at the P asymptotic, rather
than postulating an invertible Q asymptotic matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

def kinProducts(d:ℝ):Vec4:=
  ![I*((d:ℂ)^2-16)*((d:ℂ)^2-4)/96,
    -I*(d:ℂ)^2*((d:ℂ)^2-4)/32,
    I*(d:ℂ)^2*((d:ℂ)^2-4)/32,
    -I*((d:ℂ)^2-16)*((d:ℂ)^2-4)/96]

theorem actual_kinProducts(d:ℝ)(a:Fin 4):
    kinProducts d a=I*(∏i:Fin 4,(kinM a-kinH d i))/(∏i∈Finset.univ.erase a,(kinM a-kinM i)):=by
  have E0:Finset.univ.erase (0:Fin 4)={1,2,3}:=by decide
  have E1:Finset.univ.erase (1:Fin 4)={0,2,3}:=by decide
  have E2:Finset.univ.erase (2:Fin 4)={0,1,3}:=by decide
  have E3:Finset.univ.erase (3:Fin 4)={0,1,2}:=by decide
  fin_cases a <;>
    norm_num [kinProducts,kinM,kinH,Fin.prod_univ_four,E0,E1,E2,E3,Finset.prod_insert] <;> ring

theorem kin_product0_ne(d:ℝ)(D:4<d):kinProducts d 0≠0:=by
  have A:(d:ℝ)^2-16≠0:=by nlinarith [sq_nonneg (d-4)]
  have B:(d:ℝ)^2-4≠0:=by nlinarith [sq_nonneg (d-4)]
  have C:((d:ℂ)^2-16)≠0:=by exact_mod_cast A
  have E:((d:ℂ)^2-4)≠0:=by exact_mod_cast B
  simp only [kinProducts,Matrix.cons_val_zero]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero C) E) (by norm_num)

theorem kinM_injective : Function.Injective kinM:=by
  intro a b H
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [kinM] at H)

theorem kin_denominator_ne(a:Fin 4):(∏j∈Finset.univ.erase a,(kinM a-kinM j))≠0:=by
  apply Finset.prod_ne_zero_iff.mpr
  intro j J
  exact sub_ne_zero.mpr (fun H=>(Finset.mem_erase.mp J).1 (kinM_injective H).symm)

theorem kin_rational_term(d:ℝ)(D:4<d)(E:d<5)(i a:Fin 4):
    I*kinProducts d a/(kinH d i-kinM a)=
      (∏j∈Finset.univ.erase i,(kinM a-kinH d j))/(∏j∈Finset.univ.erase a,(kinM a-kinM j)):=by
  rw [actual_kinProducts,←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  field_simp [kin_denominator_ne a,sub_ne_zero.mpr (kinH_m_regular d D E i a)]
  ring_nf
  simp [I_sq] <;>ring

theorem kin_rational_lead(d:ℝ)(D:4<d)(E:d<5)(i:Fin 4):
    (∑a:Fin 4,I*kinProducts d a/(kinH d i-kinM a))=1:=by
  simp_rw [kin_rational_term d D E i]
  have E0:Finset.univ.erase (0:Fin 4)={1,2,3}:=by decide
  have E1:Finset.univ.erase (1:Fin 4)={0,2,3}:=by decide
  have E2:Finset.univ.erase (2:Fin 4)={0,1,3}:=by decide
  have E3:Finset.univ.erase (3:Fin 4)={0,1,2}:=by decide
  fin_cases i <;>
    norm_num [kinH,kinM,Fin.sum_univ_four,E0,E1,E2,E3,Finset.prod_insert] <;> ring

def kinLeading(A:Vec4)(d:ℝ):Mat4:=fun a i=>I*A a/(kinH d i-kinM a)

theorem kin_leading_pair(A R:Vec4)(d:ℝ)(D:4<d)(E:d<5)(P:∀a,A a*R a=kinProducts d a)(i:Fin 4):
    (∑a:Fin 4,R a*kinLeading A d a i)=1:=by
  rw [←kin_rational_lead d D E i]
  apply Finset.sum_congr rfl
  intro a _
  unfold kinLeading
  rw [←P a]
  ring

theorem kin_leading_matrix(A R:Vec4)(d:ℝ)(D:4<d)(E:d<5)(P:∀a,A a*R a=kinProducts d a):
    exponentMatrix kinM A R*kinLeading A d=kinLeading A d*diagonal (kinH d):=by
  ext a i
  unfold exponentMatrix
  rw [add_mul,Matrix.add_apply,diagonal_mul,mul_diagonal,vecMulVec_mul,vecMulVec_apply,vecMul_apply_eq_sum]
  change kinM a*kinLeading A d a i+(I*A a)*(∑b:Fin 4,R b*kinLeading A d b i)=kinLeading A d a i*kinH d i
  rw [kin_leading_pair A R d D E P i]
  unfold kinLeading
  field_simp [sub_ne_zero.mpr (kinH_m_regular d D E i a)]
  ring

theorem kin_leading_det(A R:Vec4)(d:ℝ)(D:4<d)(E:d<5)(P:∀a,A a*R a=kinProducts d a):
    det (kinLeading A d)≠0:=by
  apply leading_det_nonzero kinM (kinH d) A R (kinLeading A d) (kin_leading_matrix A R d D E P)
    (kinH_injective d D)
  intro i Z
  have J:=congrFun Z (0:Fin 4)
  have J0:A 0*R 0≠0:=by rw [P 0]; exact kin_product0_ne d D
  have K:A 0≠0:=left_ne_zero_of_mul J0
  change I*A 0/(kinH d i-kinM 0)=0 at J
  exact div_ne_zero (mul_ne_zero I_ne_zero K) (sub_ne_zero.mpr (kinH_m_regular d D E i 0)) J

#print axioms actual_kinProducts
#print axioms kin_leading_matrix
#print axioms kin_leading_det
end AdS5CFT4.Perturbative.QSC.MixedQ
