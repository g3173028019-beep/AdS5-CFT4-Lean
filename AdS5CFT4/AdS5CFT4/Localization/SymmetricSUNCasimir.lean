import AdS5CFT4.Localization.SymmetricCharacter
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! # Actual arbitrary-rank symmetric polynomial Casimir
The degree-k homogeneous polynomials in N colour coordinates carry
Eᵢⱼ=Xᵢ∂ⱼ, with Euler E=sum Eᵢᵢ. The genuine compositions give
sum EᵢⱼEⱼᵢ=E²+(N−1)E on ALL polynomials. Subtraction of the free
trace uses the inverse trace pairing: C₂=½(sum EᵢⱼEⱼᵢ−E²/N).
Thus the physical normalization of the symmetric irreducible
highest-weight sector is computed, not inserted as its eigenvalue.
-/
open MvPolynomial Finset
noncomputable section
namespace AdS5CFT4.Localization.SymmetricSUNCasimir
abbrev P(N:ℕ):=MvPolynomial (Fin N) ℝ
def gen {N:ℕ}(i j:Fin N)(p:P N):P N:=X i*pderiv j p
def euler {N:ℕ}(p:P N):P N:=∑i:Fin N,gen i i p
def total {N:ℕ}(p:P N):P N:=∑i:Fin N,∑j:Fin N,gen i j (gen j i p)
def mixed {N:ℕ}(p:P N):P N:=∑i:Fin N,∑j:Fin N,X i*X j*pderiv j (pderiv i p)

theorem total_term {N:ℕ}(i j:Fin N)(p:P N):
    gen i j (gen j i p)=gen i i p+X i*X j*pderiv j (pderiv i p):=by
  unfold gen
  rw [pderiv_mul,pderiv_X_self,one_mul]
  ring

theorem total_expand {N:ℕ}(p:P N):total p=(N:ℝ) • euler p+mixed p:=by
  simp only [total,total_term,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,mixed,euler]
  simp_rw [←Nat.cast_smul_eq_nsmul ℝ,←Finset.smul_sum]

theorem euler_mixed {N:ℕ}(p:P N):euler (euler p)=euler p+mixed p:=by
  have D(i:Fin N):(∑j:Fin N,X j*(pderiv j (X i:P N)*pderiv i p))=gen i i p:=by
    rw [sum_eq_single i]
    · simp [gen]
    · intro j _ J
      rw [pderiv_X_of_ne (Ne.symm J),zero_mul,mul_zero]
    · simp
  calc
    euler (euler p)=(∑j:Fin N,∑i:Fin N,X j*(pderiv j (X i:P N)*pderiv i p+
        X i*pderiv j (pderiv i p))):=by
      unfold euler gen
      simp only [map_sum,mul_sum,pderiv_mul]
    _=(∑i:Fin N,∑j:Fin N,X j*(pderiv j (X i:P N)*pderiv i p+
        X i*pderiv j (pderiv i p))):=sum_comm
    _=(∑i:Fin N,gen i i p)+(∑i:Fin N,∑j:Fin N,X i*X j*pderiv j (pderiv i p)):=by
      simp_rw [mul_add,sum_add_distrib,D,show (∀i j:Fin N,X j*(X i*pderiv j (pderiv i p))=X i*X j*pderiv j (pderiv i p)) by intro i j;ring]
    _=_:=rfl

theorem total_identity {N:ℕ}(p:P N):
    total p=euler (euler p)+((N:ℝ)-1) • euler p:=by
  rw [total_expand,euler_mixed,sub_smul,one_smul]
  abel

theorem euler_C {N:ℕ}(c:ℝ)(p:P N):euler (C c*p)=C c*euler p:=by
  unfold euler gen
  simp_rw [pderiv_C_mul,show ∀i:Fin N,X i*(C c*pderiv i p)=C c*(X i*pderiv i p) by intro i;ring,←mul_sum]

def degree {N:ℕ}(a:Fin N→₀ℕ):ℕ:=∑i,a i
def basis {N:ℕ}(a:Fin N→₀ℕ):P N:=monomial a 1

theorem euler_basis {N:ℕ}(a:Fin N→₀ℕ):euler (basis a)=C (degree a:ℝ)*basis a:=by
  unfold euler gen basis
  simp_rw [X_mul_pderiv_monomial,←Nat.cast_smul_eq_nsmul ℝ,←sum_smul]
  rw [←Nat.cast_sum,Algebra.smul_def,MvPolynomial.algebraMap_eq]
  rfl

theorem euler_twice {N:ℕ}(a:Fin N→₀ℕ):euler (euler (basis a))=C ((degree a:ℝ)^2)*basis a:=by
  rw [euler_basis,euler_C,euler_basis,←mul_assoc,←map_mul,pow_two]

theorem total_basis {N:ℕ}(a:Fin N→₀ℕ):
    total (basis a)=C ((degree a:ℝ)*((N:ℝ)+(degree a:ℝ)-1))*basis a:=by
  rw [total_identity,euler_twice,euler_basis,Algebra.smul_def,MvPolynomial.algebraMap_eq,←mul_assoc,←map_mul,
    ←add_mul,←map_add]
  congr 1
  ring

def casimir {N:ℕ}(p:P N):P N:=
  C (1/2:ℝ)*(total p-C (1/(N:ℝ))*euler (euler p))
def value(N k:ℕ):ℝ:=(k:ℝ)*((N:ℝ)-1)*((N:ℝ)+k)/(2*N)

theorem casimir_basis {N:ℕ}(N0:0<N)(a:Fin N→₀ℕ):
    casimir (basis a)=C (value N (degree a))*basis a:=by
  unfold casimir value
  rw [total_basis,euler_twice,←mul_assoc,←map_mul,←sub_mul,←map_sub,←mul_assoc,←map_mul]
  congr 1
  field_simp [show (N:ℝ)≠0 by positivity] <;>ring

def countsFinsupp {N k:ℕ}(p:Sym (Fin N) k):Fin N→₀ℕ:=Finsupp.equivFunOnFinite.symm (fun i ↦p.val.count i)

theorem counts_degree {N k:ℕ}(p:Sym (Fin N) k):degree (countsFinsupp p)=k:=by
  unfold degree countsFinsupp
  change (∑i:Fin N,p.val.count i)=k
  exact SymmetricCharacter.counts p

theorem actual_occupation_casimir {N k:ℕ}(N0:0<N)(p:Sym (Fin N) k):
    casimir (basis (countsFinsupp p))=C (value N k)*basis (countsFinsupp p):=by
  rw [casimir_basis N0,counts_degree]

#print axioms total_identity
#print axioms actual_occupation_casimir
end AdS5CFT4.Localization.SymmetricSUNCasimir
