import AdS5CFT4.Localization.BubbleRankTwoCharacter
/-! SU(2) p=3,q=1: first genuinely two-node screened ADHM
sector. Doubled U(1)_K weights remove half-integers. The original
Laurent character equation fixes two nodes of dimension one, and
the original matrix invariance/complex moment map gives the literal
two-arrow, two-framing quiver (GOP arXiv:1105.2568 §7.3). -/
open Finset LaurentPolynomial Matrix
open scoped Matrix
noncomputable section
namespace AdS5CFT4.Localization.BubbleThree

def factor:LaurentPolynomial ℤ:=T 2+T (-2)-2
lemma factor_ne:factor≠0:=by
  intro H
  have J:=congrArg (fun f:LaurentPolynomial ℤ↦f.coeff (2:ℤ)) H
  unfold factor at J
  have E:(2:LaurentPolynomial ℤ)=C (2:ℤ):=by simp
  rw [E,AddMonoidAlgebra.coeff_sub,AddMonoidAlgebra.coeff_add] at J
  change (T (2:ℤ):LaurentPolynomial ℤ).coeff 2+(T (-2:ℤ):LaurentPolynomial ℤ).coeff 2-(C (2:ℤ)).coeff 2=0 at J
  rw [LaurentPolynomial.T,AddMonoidAlgebra.coeff_single_apply,if_pos (rfl:(2:ℤ)=2),
    LaurentPolynomial.T,AddMonoidAlgebra.coeff_single_apply,if_neg (by decide:(-2:ℤ)≠2),C_apply,if_neg (by decide:(2:ℤ)≠0)] at J
  omega
lemma factor_product:factor*(T 1+T (-1))=T 3+T (-3)-T 1-T (-1):=by
  unfold factor
  simp only [sub_mul,add_mul,mul_add,←LaurentPolynomial.T_add]
  norm_num
  ring
theorem unique_character(H:LaurentPolynomial ℤ)
    (E:T 3+T (-3)=T 1+T (-1)+factor*H):H=T 1+T (-1):=by
  apply mul_left_cancel₀ factor_ne
  rw [factor_product]
  linear_combination -E

abbrev M:=Matrix (Fin 2) (Fin 2) ℂ
def K:M:=!![1,0;0,-1]
def comm(a b:M):M:=a*b-b*a
structure Data where
  a:ℂ
  b:ℂ
  ih:ℂ
  il:ℂ
  jh:ℂ
  jl:ℂ
def B1(d:Data):M:=!![0,0;d.a,0]
def B2(d:Data):M:=!![0,d.b;0,0]
def I(d:Data):M:=!![d.ih,0;0,d.il]
def J(d:Data):M:=!![d.jh,0;0,d.jl]
def reduced(A B I J:M):Data:=⟨A 1 0,B 0 1,I 0 0,I 1 1,J 0 0,J 1 1⟩
def invariant(A B U V:M):Prop:=
  (2:ℂ) • A+comm K A=0 ∧ (-2:ℂ) • B+comm K B=0 ∧
  comm K U=0 ∧ comm K V=0
lemma all_invariant(d:Data):invariant (B1 d) (B2 d) (I d) (J d):=by
  unfold invariant
  repeat' apply And.intro
  all_goals ext i j;fin_cases i <;>fin_cases j <;>
    simp [B1,B2,I,J,K,comm,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;>ring
theorem actual_shape(A B U V:M)(H:invariant A B U V):
    A=B1 (reduced A B U V) ∧ B=B2 (reduced A B U V) ∧ U=I (reduced A B U V) ∧ V=J (reduced A B U V):=by
  rcases H with ⟨HA,HB,HU,HV⟩
  have HAt(i j:Fin 2):((2:ℂ) • A+comm K A) i j=0:=congrFun (congrFun HA i) j
  have HBt(i j:Fin 2):((-2:ℂ) • B+comm K B) i j=0:=congrFun (congrFun HB i) j
  have HUt(i j:Fin 2):comm K U i j=0:=congrFun (congrFun HU i) j
  have HVt(i j:Fin 2):comm K V i j=0:=congrFun (congrFun HV i) j
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    have h:=HAt i j
    fin_cases i <;>fin_cases j <;>
      simp [K,comm,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,B1,reduced] at h ⊢
    all_goals first | assumption | linear_combination h/2 | linear_combination h/4 | ring
  · ext i j
    have h:=HBt i j
    fin_cases i <;>fin_cases j <;>
      simp [K,comm,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,B2,reduced] at h ⊢
    all_goals first | assumption | linear_combination -h/2 | linear_combination -h/4 | ring
  · ext i j
    have h:=HUt i j
    fin_cases i <;>fin_cases j <;>
      simp [K,comm,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,I,reduced] at h ⊢
    all_goals first | assumption | linear_combination h/2 | linear_combination -h/2 | ring
  · ext i j
    have h:=HVt i j
    fin_cases i <;>fin_cases j <;>
      simp [K,comm,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,J,reduced] at h ⊢
    all_goals first | assumption | linear_combination h/2 | linear_combination -h/2 | ring

def moment(d:Data):Prop:=-d.a*d.b+d.ih*d.jh=0 ∧ d.a*d.b+d.il*d.jl=0
theorem actual_moment(d:Data):comm (B1 d) (B2 d)+I d*J d=0↔moment d:=by
  constructor
  · intro H
    have H0:=congrFun (congrFun H 0) 0
    have H1:=congrFun (congrFun H 1) 1
    unfold moment
    constructor
    · simp [B1,B2,I,J,comm,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at H0
      linear_combination H0
    · simpa [B1,B2,I,J,comm,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using H1
  · rintro ⟨H0,H1⟩
    ext i j
    fin_cases i <;>fin_cases j <;>
      simp [B1,B2,I,J,comm,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    all_goals first | assumption | linear_combination H0 | linear_combination H1 | ring
#print axioms unique_character
#print axioms actual_shape
#print axioms actual_moment
end AdS5CFT4.Localization.BubbleThree
