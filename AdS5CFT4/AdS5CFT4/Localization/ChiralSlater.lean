import AdS5CFT4.Localization.WilsonMultiplicative
/-! # Slater wavefunctions with independently occupied orbitals
A one-body observable acts by a sum of true column replacements. This is
needed when a local BPS excitation and the vacuum do *not* occupy the
same orbitals; diagonal-block Andréief alone would not compute the OPE. -/
open Polynomial MeasureTheory Finset Matrix Real
open scoped Matrix BigOperators
noncomputable section
namespace AdS5CFT4.Localization.ChiralSlater
open WilsonMultiplicative
abbrev Orbitals (N : ℕ) := Fin N→ℝ→ℝ

def S {N} (f : Orbitals N) (x : cartan N) := (Matrix.of (fun i j : Fin N ↦f j (x i))).det
def wave {N} (a : Fin N→ℕ) : Orbitals N := fun i ↦hfun (a i)
def ground (N : ℕ) := wave (Fin.val : Fin N→ℕ)
def G {N} (f g : Orbitals N) : Matrix (Fin N) (Fin N) ℝ := fun i j ↦∫z,f i z*g j z ∂stdGaussian
def H {N} (f g : Orbitals N) (p q : Equiv.Perm (Fin N)) (x : cartan N) :=
  eps p*eps q*∏i,(f (q i) (x i)*g (p i) (x i))

theorem vacuum {N} (x : cartan N) : S (ground N) x=(vandermonde x).det := by
  symm;apply Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x (fun j : Fin N ↦hermiteR j)
    (fun j ↦hermiteR_natDegree j) (fun j ↦hermiteR_monic j)

theorem expansion {N} (f : Orbitals N) (x : cartan N) :
    S f x=∑p : Equiv.Perm (Fin N),eps p*∏i,f (p i) (x i) := by
  rw [S,←Matrix.det_transpose,Matrix.det_apply'];rfl

theorem product {N} (f g : Orbitals N) (x : cartan N) :
    S f x*S g x=∑p : Equiv.Perm (Fin N),∑q : Equiv.Perm (Fin N),H f g p q x := by
  rw [expansion,expansion,mul_comm,sum_mul];apply sum_congr rfl;intro p _;rw [mul_sum]
  apply sum_congr rfl;intro q _;simp only [H,prod_mul_distrib];ring

theorem contract {N} (f g : Orbitals N) (I : ∀i j, Integrable (fun z ↦f i z*g j z) stdGaussian) :
    (∫x,S f x*S g x ∂gaussianCartan N)=(N.factorial:ℝ)*(G f g).det := by
  have ih (p q : Equiv.Perm (Fin N)) : Integrable (H f g p q) (gaussianCartan N) :=
    (Integrable.fintype_prod (f:=fun i : Fin N ↦fun z ↦ f (q i) z*g (p i) z) (fun i ↦I _ _)).const_mul _
  have hH (p q : Equiv.Perm (Fin N)) : (∫x,H f g p q x ∂gaussianCartan N)=eps p*eps q*∏i,G f g (q i) (p i) := by
    unfold H G;rw [integral_const_mul]
    apply congrArg (fun v : ℝ ↦eps p*eps q*v)
    exact integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin N ↦stdGaussian) (fun i z ↦f (q i) z*g (p i) z)
  have row (p : Equiv.Perm (Fin N)) : (∑q,eps p*eps q*∏i,G f g (q i) (p i))=(G f g).det := by
    calc
      _=eps p*((G f g).submatrix id p).det := by rw [Matrix.det_apply',Finset.mul_sum];apply sum_congr rfl;intro q _;simp [mul_assoc]
      _=_ := by rw [Matrix.det_permute'];change eps p*(eps p*(G f g).det)=_
                rw [←mul_assoc,show eps p*eps p=1 from by exact_mod_cast Int.isUnit_mul_self p.sign.isUnit,one_mul]
  simp_rw [product,integral_finsetSum _ (fun p _ ↦integrable_finsetSum _ (fun q _ ↦ih p q)),
    integral_finsetSum _ (fun q _ ↦ih _ q),hH,row]
  simp [Fintype.card_perm]

theorem int_product {N} (f g : Orbitals N) (I : ∀i j,Integrable (fun z ↦f i z*g j z) stdGaussian) :
    Integrable (fun x ↦ S f x*S g x) (gaussianCartan N) := by
  simp only [product]
  apply integrable_finsetSum;intro p _;apply integrable_finsetSum;intro q _
  exact (Integrable.fintype_prod (f:=fun i : Fin N ↦fun z ↦f (q i) z*g (p i) z) (fun i ↦I _ _)).const_mul _

def marked {N} (f : Orbitals N) (j : Fin N) (m : ℝ→ℝ) : Orbitals N := fun k z ↦
  (if k=j then m z else 1)*f k z

theorem one_body {N} (g : Orbitals N) (F : ℝ→ℝ) (x : cartan N) :
    (∑i,F (x i))*S g x=∑j,S (marked g j F) x := by
  simp only [expansion];rw [Finset.mul_sum,Finset.sum_comm]
  apply sum_congr rfl;intro p _
  have E (j : Fin N) : (∏i,marked g j F (p i) (x i))=F (x (p.symm j))*∏i,g (p i) (x i) := by
    simp only [marked,prod_mul_distrib]
    congr 1
    rw [prod_eq_single (p.symm j)]
    · simp only [Equiv.apply_symm_apply,ite_true]
    · intro i _ ne
      have D : p i≠j := by intro e;apply ne;rw [←e,Equiv.symm_apply_apply]
      simp [D]
    · simp
  simp_rw [E,mul_left_comm (eps p),←Finset.sum_mul,Equiv.sum_comp p.symm (fun i ↦F (x i))]

theorem orbit_integrable (k l : ℕ) (t : ℝ) :
    Integrable (fun z ↦hfun k z*hfun l z*exp (t*z)) stdGaussian := by
  simpa only [hfun,eval_mul] using integrable_gaussianPoly (hermiteR k*hermiteR l) t
theorem orbit_int (k l : ℕ) :
    Integrable (fun z ↦hfun k z*hfun l z) stdGaussian := by simpa using orbit_integrable k l 0
theorem hermite_G {N} (a b : Fin N→ℕ) (i j : Fin N) :
    G (wave a) (wave b) i j=(if a i=b j then ((a i).factorial:ℝ) else 0) := by
  have H:=hermiteGram_zero_source (a i) (b j)
  simpa [G,wave,hfun,hermiteGram,gaussianPoly,Polynomial.eval_mul] using H

#print axioms contract
#print axioms one_body
end AdS5CFT4.Localization.ChiralSlater

