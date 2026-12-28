import AdS5CFT4.Protected.StressTensorWickGraphs

/-! # Exact finite-rank colour sum for four O₂ insertions at Gaussian coupling
In an orthonormal adjoint basis each quadratic trace contracts two copies of
the same colour. Each propagator contributes the literal Kronecker delta
and a spacetime / null-polarization covariance. The four independent colour
indices are summed, not replaced by a hypothesized large-N graph rule. -/
noncomputable section
namespace AdS5CFT4.Protected.StressWick
open Finset
variable {R:Type*} [Field R] [CharZero R]

def edge {n:ℕ} (g:ℕ→R) (i j k l:Fin n) : ℕ→R
  | 1=>if i=j then g 1 else 0
  | 2=>if i=k then g 2 else 0
  | 3=>if i=l then g 3 else 0
  | 6=>if j=k then g 6 else 0
  | 7=>if j=l then g 7 else 0
  | 11=>if k=l then g 11 else 0
  | _=>0

def rawFour (n:ℕ) (g:ℕ→R) := ∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,∑ l:Fin n,pairingSum (edge g i j k l)

private lemma fixed {n:ℕ} (g:ℕ→R) (i j k l:Fin n) :
    pairingSum (edge g i j k l)=
       (if i=j∧k=l then 4*(g 1*g 11)^2 else 0)+
       (if i=k∧j=l then 4*(g 2*g 7)^2 else 0)+
       (if i=l∧j=k then 4*(g 3*g 6)^2 else 0)+
       (if i=j∧i=k∧i=l then 16*((g 1*g 11)*(g 2*g 7)+(g 1*g 11)*(g 3*g 6)+(g 2*g 7)*(g 3*g 6)) else 0) := by
  rw [pairing_formula];simp only [edge]
  by_cases h1:i=j
  · subst j
    by_cases h2:i=k
    · subst k;by_cases h3:i=l <;> simp [h3] <;> ring
    · by_cases h3:i=l
      · subst l;simp [h2,Ne.symm h2]
      · by_cases h4:k=l <;> simp [h2,h3,h4]
  · by_cases h2:i=k
    · subst k
      by_cases h3:i=l
      · subst l;simp [h1,Ne.symm h1]
      · by_cases h4:j=l <;> simp [h1,Ne.symm h1,h3,h4]
    · by_cases h3:i=l
      · subst l;by_cases h4:j=k <;> simp [h1,h2,Ne.symm h1,Ne.symm h2,h4]
      · by_cases h4:j=k <;> by_cases h5:j=l <;> by_cases h6:k=l <;> simp [h1,h2,h3,h4,h5,h6]

private lemma sum_pair (n:ℕ) (A:R) :
    (∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,∑ l:Fin n,if i=j∧k=l then A else 0)=(n:R)^2*A := by
  simp_rw [ite_and];simp [sum_ite_irrel,←mul_assoc,pow_two]
private lemma sum_cross (n:ℕ) (A:R) :
    (∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,∑ l:Fin n,if i=k∧j=l then A else 0)=(n:R)^2*A := by
  simp_rw [ite_and];simp [sum_ite_irrel,←mul_assoc,pow_two]
private lemma sum_last (n:ℕ) (A:R) :
    (∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,∑ l:Fin n,if i=l∧j=k then A else 0)=(n:R)^2*A := by

  simp_rw [ite_and];simp [sum_ite_irrel,←mul_assoc,pow_two]
private lemma sum_cycle (n:ℕ) (A:R) :
    (∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,∑ l:Fin n,if i=j∧i=k∧i=l then A else 0)=(n:R)*A := by
  simp_rw [ite_and];simp [sum_ite_irrel]

theorem finite_free (n:ℕ) (g:ℕ→R) :
    rawFour n g=4*(n:R)^2*((g 1*g 11)^2+(g 2*g 7)^2+(g 3*g 6)^2)+
      16*n*((g 1*g 11)*(g 2*g 7)+(g 1*g 11)*(g 3*g 6)+(g 2*g 7)*(g 3*g 6)) := by
  unfold rawFour;simp_rw [fixed,Finset.sum_add_distrib];rw [sum_pair,sum_cross,sum_last,sum_cycle];ring

/-- Normalizing each two-leg insertion by its Gaussian two-point gives
the disconnected plus three elementary 4/n-colour cycles. -/
theorem reduced_free {n:ℕ} (hn:0<n) (g:ℕ→R) (ha:g 1*g 11≠0) :
    rawFour n g/((2*(n:R))^2*(g 1*g 11)^2)=
      1+(g 2*g 7/(g 1*g 11))^2+(g 3*g 6/(g 1*g 11))^2+
      4/n*((g 2*g 7/(g 1*g 11))+(g 3*g 6/(g 1*g 11))+
        (g 2*g 7/(g 1*g 11))*(g 3*g 6/(g 1*g 11))) := by
  have h:(n:R)≠0:=Nat.cast_ne_zero.mpr hn.ne'
  have h1:=left_ne_zero_of_mul ha; have h2:=right_ne_zero_of_mul ha
  rw [finite_free];field_simp [h,h1,h2] <;> ring

end AdS5CFT4.Protected.StressWick
#print axioms AdS5CFT4.Protected.StressWick.finite_free
#print axioms AdS5CFT4.Protected.StressWick.reduced_free
