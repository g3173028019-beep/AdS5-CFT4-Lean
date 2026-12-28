import AdS5CFT4.Perturbative.SMTSecondQuantization
import AdS5CFT4.Perturbative.SO6GaussCasimir

/-! Actual finite-N adjoint color action of the matrix unit
on a one-particle matrix excitation. Reuse the previously
measured general *color* double-commutator Casimir, not the
SO(6) physical scalar Hamiltonian. The SMT mode-shift vertex
is constructed in the subsequent module. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SMT
open Matrix Finset
open AdS5CFT4.Perturbative.SO6 (unit)
open AdS5CFT4.Perturbative.SO6.Gauss (algebra_casimir)
open scoped ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def delta(i j:ι):ℂ:=if i=j then 1 else 0

theorem delta_comm(i j:ι):delta i j=delta j i:=by simp [delta,eq_comm]
theorem delta_real(i j:ι):conj (delta i j)=delta i j:=by unfold delta;split <;>simp

def adColor(i j:ι):Matrix (ι×ι) (ι×ι) ℂ:=
  fun r s=>delta r.1 i*delta s.1 j*delta r.2 s.2-
    delta r.1 s.1*delta s.2 i*delta r.2 j

theorem color_adjoint(i j:ι):(adColor i j)ᴴ=adColor j i:=by
  ext r s
  simp only [Matrix.conjTranspose_apply,Complex.star_def,adColor,map_sub,map_mul,delta_real]
  rw [delta_comm s.2 r.2,delta_comm s.1 r.1]
  ring

theorem adColor_measured(i j:ι)(M:Matrix ι ι ℂ)(r:ι×ι):
    (∑ s:ι×ι,adColor i j r s*M s.1 s.2)=
      (unit i j*M-M*unit i j:Matrix ι ι ℂ) r.1 r.2:=by
  rcases r with ⟨a,b⟩
  simp only [adColor,Fintype.sum_prod_type,sub_mul,Finset.sum_sub_distrib,
    Matrix.sub_apply,Matrix.mul_apply,unit,Matrix.single_apply]
  congr 1
  · by_cases h:a=i
    · simp [delta,h,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
    · simp [delta,h,Ne.symm h,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  · by_cases h:b=j
    · simp [delta,h,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
    · simp [delta,h,Ne.symm h,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']

theorem adColor_column(i j:ι)(r s:ι×ι):
    adColor i j r s=(unit i j*(unit s.1 s.2:Matrix ι ι ℂ)-unit s.1 s.2*unit i j:Matrix ι ι ℂ) r.1 r.2:=by
  have H:=adColor_measured i j (unit s.1 s.2) r
  have E(t:ι×ι):((unit s.1 s.2:Matrix ι ι ℂ) t.1 t.2)=if t=s then 1 else 0:=by
    simp [unit,Matrix.single_apply,Prod.ext_iff,eq_comm]
  simp only [E,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at H
  exact H

theorem adColor_product(i j:ι)(r s:ι×ι):
    ((adColor j i)*(adColor i j)) r s=
      (unit j i*(unit i j*(unit s.1 s.2:Matrix ι ι ℂ)-unit s.1 s.2*unit i j)-
        (unit i j*(unit s.1 s.2:Matrix ι ι ℂ)-unit s.1 s.2*unit i j)*unit j i:Matrix ι ι ℂ) r.1 r.2:=by
  rw [Matrix.mul_apply]
  simp_rw [adColor_column i j]
  exact adColor_measured j i _ r

def colorCasimir:Matrix (ι×ι) (ι×ι) ℂ:=
  fun r s=>2*((Fintype.card ι:ℂ)*delta r.1 s.1*delta r.2 s.2-delta s.1 s.2*delta r.1 r.2)

theorem measured_color_casimir:
    (∑i:ι,∑j:ι,(adColor i j)ᴴ*(adColor i j))=colorCasimir (ι:=ι):=by
  ext r s
  simp only [Matrix.sum_apply,color_adjoint,adColor_product]
  have E:=congrArg (fun M:Matrix ι ι ℂ=>M r.1 r.2) (algebra_casimir (unit s.1 s.2:Matrix ι ι ℂ))
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul] at E
  simp only [Matrix.sub_apply]
  rw [E]
  have U:Matrix.trace (unit s.1 s.2:Matrix ι ι ℂ)=delta s.1 s.2:=by
    by_cases h:s.1=s.2
    · rw [h];simp [unit,Matrix.trace,Matrix.diag,Matrix.single_apply,delta]
    · have H(x:ι):¬(x=s.1∧x=s.2):=by intro ⟨A,B⟩; exact h (A.symm.trans B)
      simp [unit,Matrix.trace,Matrix.diag,Matrix.single_apply,delta,h,Ne.symm h,H]
  have V:(unit s.1 s.2:Matrix ι ι ℂ) r.1 r.2=delta r.1 s.1*delta r.2 s.2:=by
    by_cases h1:r.1=s.1 <;>by_cases h2:r.2=s.2 <;>simp [unit,Matrix.single_apply,delta,h1,h2,eq_comm]
  have W:(1:Matrix ι ι ℂ) r.1 r.2=delta r.1 r.2:=by simp [Matrix.one_apply,delta]
  rw [U,V,W]
  unfold colorCasimir
  ring

#print axioms color_adjoint
#print axioms adColor_measured
#print axioms measured_color_casimir
end AdS5CFT4.Perturbative.SMT
