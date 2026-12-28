import AdS5CFT4.Perturbative.BargmannTransport
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Trace
/-! # Actual arbitrary-flavor F-term vertex in the finite-color Bargmann space

For the holomorphic three scalar SU(3) subsector of N=4 SYM, the physical
one-loop input is −gYM²/(8π²) Σ_{a<b}:Tr([Φ_a,Φ_b][∂a,∂b]):.
We state algebraically common facts for any finite flavor set, with
three flavors the intended physical case. Every color coordinate is
independent, no planar approximation and no trace-identity quotient.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.HolomorphicFterm
open MvPolynomial Finset Matrix
open AdS5CFT4.Protected.Gaussian (inner inner_coeff self_pos inner_norm)
open BargmannTransport
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
variable {F ι : Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]

abbrev Coord (F ι : Type*) := F×ι×ι
abbrev Poly (F ι : Type*) := MvPolynomial (Coord F ι) ℂ
abbrev Pair (F : Type*) [LinearOrder F] := {p : F×F // p.1<p.2}
abbrev Gen (F ι : Type*) [LinearOrder F] := Pair F × ι × ι

def letter (a : F) : Matrix ι ι (Poly F ι) := fun i j=>X (a,i,j)

def gen (e : Gen F ι) : Poly F ι :=
  ∑ k : ι, (X (e.1.val.1,e.2.1,k)*X (e.1.val.2,k,e.2.2) -
    X (e.1.val.2,e.2.1,k)*X (e.1.val.1,k,e.2.2))

theorem actual_gen (e : Gen F ι) :
    gen e=(((letter (ι:=ι) e.1.val.1)*letter e.1.val.2-
      letter e.1.val.2*letter e.1.val.1) : Matrix ι ι (Poly F ι)) e.2.1 e.2.2 := by
  simp [gen,letter,Matrix.mul_apply,Finset.sum_sub_distrib]

def low (e : Gen F ι) (p : Poly F ι) : Poly F ι :=
  ∑ k : ι, (pderiv (e.1.val.2,k,e.2.2) (pderiv (e.1.val.1,e.2.1,k) p) -
    pderiv (e.1.val.1,k,e.2.2) (pderiv (e.1.val.2,e.2.1,k) p))

def H (p : Poly F ι) : Poly F ι := ∑ e : Gen F ι,gen e*low e p

theorem actual_adjoint_pair (e : Gen F ι) (p r : Poly F ι) :
    inner (gen e*p) r=inner p (low e r) := by
  simp only [gen,Finset.sum_mul,sub_mul,mul_assoc,inner_sum_left,
    BargmannTransport.inner_sub_left,actual_adjoint,low,inner_sum_right,BargmannTransport.inner_sub_right]

theorem actual_gram (p r : Poly F ι) : inner (H p) r=∑ e : Gen F ι,inner (low e p) (low e r) := by
  simp only [H,inner_sum_left,actual_adjoint_pair]

theorem actual_hermitian (p r : Poly F ι) : inner (H p) r=inner p (H r) := by
  rw [actual_gram,←inner_conj (H r) p,actual_gram]
  simp only [map_sum,inner_conj]

theorem gaussian_nonneg (p : Poly F ι) : 0≤(inner p p).re := by
  by_cases h : p=0
  · simp [h,inner_coeff]
  · exact (self_pos p h).le

theorem actual_kernel (p : Poly F ι) : H p=0↔∀ e : Gen F ι,low e p=0 := by
  constructor
  · intro h e
    by_contra bad
    have P : 0<(inner (H p) p).re := by
      rw [actual_gram,Complex.re_sum]
      exact Finset.sum_pos' (fun i _=>gaussian_nonneg _) ⟨e,Finset.mem_univ _,self_pos _ bad⟩
    simp [h,inner_coeff] at P
  · intro h
    simp [H,h]

theorem low_add (e : Gen F ι) (p r : Poly F ι) :
    low e (p+r)=low e p+low e r := by
  simp only [low,map_add]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  abel

theorem low_C (e : Gen F ι) (c : ℂ) (p : Poly F ι) :
    low e (C c*p)=C c*low e p := by
  simp only [low,pderiv_C_mul,Finset.mul_sum,mul_sub]

def Hmap : Poly F ι →ₗ[ℂ] Poly F ι where
  toFun := H
  map_add' p r := by simp [H,low_add,mul_add,Finset.sum_add_distrib]
  map_smul' c p := by
    rw [MvPolynomial.smul_eq_C_mul,MvPolynomial.smul_eq_C_mul]
    simp only [H,low_C,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [RingHom.id_apply]
    ring

#print axioms actual_gen
#print axioms actual_gram
#print axioms actual_hermitian
#print axioms actual_kernel
end AdS5CFT4.Perturbative.HolomorphicFterm
