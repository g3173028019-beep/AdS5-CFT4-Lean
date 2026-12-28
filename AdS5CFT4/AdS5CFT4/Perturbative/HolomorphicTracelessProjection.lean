import AdS5CFT4.Perturbative.HolomorphicProjectionAdjoint
import AdS5CFT4.Perturbative.TracelessVertex
/-! # Actual finite-rank trace-free polynomial Wick projection

The color-singlet unit matrix direction is orthogonally removed in each
flavor, with reciprocal rank c=1/N. The covariance is no longer the
independent Cartesian one. The physical trace-free coordinates are
linear combinations of the measured Gaussian fields and their metric
is the induced positive Gaussian metric.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.HolomorphicTraceless
open MvPolynomial Matrix Finset
open HolomorphicFterm
open AdS5CFT4.Protected.Gaussian (inner)
open scoped ComplexConjugate
variable {F ι : Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι] [Nonempty ι]

def c (ι : Type*) [Fintype ι] : ℂ := 1/(Fintype.card ι : ℂ)
def tr (a : F) : Poly F ι := ∑ i : ι,X (a,i,i)
def projCoef (F ι : Type*) [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι] :
    Matrix (HolomorphicFterm.Coord F ι) (HolomorphicFterm.Coord F ι) ℂ := fun x y=>
  (if x=y then 1 else 0) -
  (if x.1=y.1 ∧ x.2.1=x.2.2 ∧ y.2.1=y.2.2 then c ι else 0)

def P : Poly F ι→ₐ[ℂ] Poly F ι := HolomorphicUnitary.T (projCoef F ι)

theorem c_card : C (c ι)*((Fintype.card ι : ℕ) : Poly F ι)=1 := by
  have h : (Fintype.card ι : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [←map_natCast (C : ℂ→+* Poly F ι),←map_mul]
  simp [c,h]

theorem proj_X (a : F) (i j : ι) :
    P (X (a,i,j))=X (a,i,j)-(if i=j then C (c ι)*tr a else 0) := by
  classical
  rw [P,HolomorphicUnitary.T_X]
  simp only [HolomorphicUnitary.image,projCoef,map_sub,sub_mul,Finset.sum_sub_distrib]
  have A : ∑ y : HolomorphicFterm.Coord F ι,C (if (a,i,j)=y then (1:ℂ) else 0)*X y=X (a,i,j) := by
    simp [apply_ite C,map_one,map_zero,ite_mul]
  rw [A]
  apply congrArg (fun z : Poly F ι=>X (a,i,j)-z)
  by_cases h : i=j
  · subst j
    simp only [ite_true,true_and,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp only [true_and]
      have B (r : ι) : ∑ s : ι,C (if r=s then c ι else 0)*X (a,r,s)=C (c ι)*X (a,r,r) := by
        simp [apply_ite C,map_zero,ite_mul]
      simp_rw [B]
      rw [←Finset.mul_sum]
      rfl
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp [h]

@[simp] theorem proj_trace (a : F) : P (tr (ι:=ι) a)=0 := by
  simp only [tr,map_sum,proj_X,ite_true,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul]
  rw [←mul_assoc,mul_comm ((Fintype.card ι : ℕ) : Poly F ι),c_card,one_mul,sub_self]

theorem proj_idempotent (p : Poly F ι) : P (P p)=P p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [P]
  | add p q hp hq => simp [hp,hq]
  | mul_X p x hp =>
    rcases x with ⟨a,i,j⟩
    rw [map_mul,map_mul,hp]
    apply congrArg (fun z : Poly F ι=>P p*z)
    conv_lhs => rw [proj_X,map_sub]
    by_cases h : i=j
    · simp only [h,ite_true,map_mul,proj_trace,mul_zero,sub_zero]
    · simp only [h,ite_false,map_zero,sub_zero]

theorem proj_hermitian : HolomorphicUnitary.hermitianCoef (projCoef F ι) := by
  intro x y
  have H : (y.1=x.1 ∧ y.2.1=y.2.2 ∧ x.2.1=x.2.2) ↔
      (x.1=y.1 ∧ x.2.1=x.2.2 ∧ y.2.1=y.2.2) := by
    constructor <;> rintro ⟨h,h₁,h₂⟩ <;> exact ⟨h.symm,h₂,h₁⟩
  simp only [projCoef,H,eq_comm (a:=y),map_sub]
  by_cases E : x=y <;>
    by_cases S : x.1=y.1 ∧ x.2.1=x.2.2 ∧ y.2.1=y.2.2 <;> simp [E,S,c]
  split <;> simp

theorem self_adjoint (p q : Poly F ι) : inner (P p) q=inner p (P q) :=
  HolomorphicUnitary.hermitian_substitution _ (proj_hermitian (F:=F) (ι:=ι)) p q

theorem proj_letter (a : F) :
    (HolomorphicFterm.letter (ι:=ι) a).map P = HolomorphicFterm.letter a-Matrix.scalar ι (C (c ι)*tr a) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Matrix.sub_apply,HolomorphicFterm.letter,Matrix.scalar_apply,Matrix.diagonal_apply,proj_X]

theorem proj_gen (e : Gen F ι) : P (gen e)=gen e := by
  rw [actual_gen]
  change (((HolomorphicFterm.letter e.1.val.1 * HolomorphicFterm.letter e.1.val.2-HolomorphicFterm.letter e.1.val.2 * HolomorphicFterm.letter e.1.val.1 :
    Matrix ι ι (Poly F ι))).map P) e.2.1 e.2.2=_
  rw [Matrix.map_sub,Matrix.map_mul,Matrix.map_mul,proj_letter,proj_letter,
    AdS5CFT4.Perturbative.bracket_sub_scalar]
  · exact fun i j=>mul_comm _ _
  · exact fun i j=>mul_comm _ _
  · exact mul_comm _ _
  · intro a b
    exact map_sub _ _ _

#print axioms proj_idempotent
#print axioms self_adjoint
#print axioms proj_letter
#print axioms proj_gen
end AdS5CFT4.Perturbative.HolomorphicTraceless
