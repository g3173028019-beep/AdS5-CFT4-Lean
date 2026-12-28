import AdS5CFT4.Perturbative.TransferDilatation

/-! # The periodic transfer family yields commuting charges, coefficient by coefficient

Extracting first one and then the other *independent* spectral parameter from
RTT proves each pair of coefficient matrices commutes. In particular the
measured first derivative is a conserved operator; this is strictly stronger
than knowing an isolated parity degeneracy at a particular length. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX
open Matrix Polynomial
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {K : Type*} [CommRing K]

theorem coeff_mul_const {k l m : Type*} [Fintype l] (d : ℕ)
    (P : Matrix k l (Polynomial K)) (A : Matrix l m K) :
    coefficient (P*A.map Polynomial.C) d=coefficient P d * A := by
  ext i j
  simp [coefficient,Matrix.mul_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_mul_C]

theorem coeff_const_mul {k l m : Type*} [Fintype l] (d : ℕ)
    (A : Matrix k l K) (P : Matrix l m (Polynomial K)) :
    coefficient (A.map Polynomial.C*P) d=A*coefficient P d := by
  ext i j
  simp [coefficient,Matrix.mul_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]

def charge (K : Type*) [CommRing K] (n d : ℕ) : Matrix (Row n) (Row n) K :=
  coefficient (transfer (Polynomial.X : Polynomial K) n) d

theorem charge_transfer [IsDomain K] (v : K) (n d : ℕ) :
    charge K n d * transfer v n=transfer v n * charge K n d := by
  have H := congrArg (fun A : Matrix (Row n) (Row n) (Polynomial K)=>coefficient A d)
    (transfer_commute (Polynomial.X : Polynomial K) (Polynomial.C v) n)
  rw [←map_transfer Polynomial.C v n,coeff_mul_const,coeff_const_mul] at H
  exact H

theorem charge_map (f : K→+* Polynomial K) (n d : ℕ) :
    (charge K n d).map f=charge (Polynomial K) n d := by
  apply Matrix.ext
  intro i j
  change f ((transfer (Polynomial.X : Polynomial K) n i j).coeff d)=
    (transfer (Polynomial.X : Polynomial (Polynomial K)) n i j).coeff d
  have e := congrArg (fun A : Matrix (Row n) (Row n) (Polynomial (Polynomial K))=>(A i j).coeff d)
    (map_transfer (Polynomial.mapRingHom f) (Polynomial.X : Polynomial K) n)
  simpa [Matrix.map_apply,Polynomial.coeff_map] using e

theorem all_transfer_charges_commute [IsDomain K] (n a b : ℕ) :
    charge K n a * charge K n b=charge K n b * charge K n a := by
  have H:=congrArg (fun A : Matrix (Row n) (Row n) (Polynomial K)=>coefficient A b)
    (charge_transfer (Polynomial.X : Polynomial K) n a)
  rw [←charge_map (Polynomial.C : K→+*Polynomial K),coeff_const_mul,coeff_mul_const] at H
  exact H

theorem first_charge (n : ℕ) : charge K n 1=transferDerivative K n := by
  ext x y
  simp [charge,coefficient,transferDerivative,←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative]

end AdS5CFT4.Perturbative.XXX
#print axioms AdS5CFT4.Perturbative.XXX.all_transfer_charges_commute
