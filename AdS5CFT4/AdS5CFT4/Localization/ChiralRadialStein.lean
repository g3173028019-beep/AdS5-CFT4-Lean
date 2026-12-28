import AdS5CFT4.Localization.MassRadius
/-! # Radial integration by parts in the truly tilted finite-rank ensemble
The Weyl determinant has zeros. The argument expands its actual homogeneous
monomials and applies a one-dimensional Gaussian recurrence without division
by an eigenvalue or a gap. -/
open MeasureTheory Finset Real Filter
noncomputable section
namespace AdS5CFT4.Localization.ChiralRadialStein
open MassRadius MassLinear

def term {N} (a : Fin N→ℕ) (h x : cartan N) := ∏i,(x i)^(a i)*exp (h i*x i)
def upd {N} (a : Fin N→ℕ) (i : Fin N) (k : ℕ) (j : Fin N) := a j+if j=i then k else 0

theorem integrable_term {N} (a : Fin N→ℕ) (h : cartan N) : Integrable (term a h) (gaussianCartan N) :=
  Integrable.fintype_prod (f:=fun i : Fin N ↦fun z : ℝ ↦z^(a i)*exp (h i*z)) (μ:=fun _ : Fin N ↦stdGaussian) (fun i ↦integrable_tiltedMoment (a i) (h i))

theorem moment {N} (a : Fin N→ℕ) (h : cartan N) :
    ∫x,term a h x ∂gaussianCartan N=∏i,tiltedMoment (a i) (h i) :=
  integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin N ↦stdGaussian) (fun i z ↦z^(a i)*exp (h i*z))

theorem upd_term {N} (a : Fin N→ℕ) (h x : cartan N) (i : Fin N) (k : ℕ) :
    term (upd a i k) h x=(x i)^k*term a h x := by
  have E (j : Fin N) : (x j)^(a j+if j=i then k else 0)*exp (h j*x j)=
      (if j=i then (x i)^k else 1)*((x j)^(a j)*exp (h j*x j)) := by
    by_cases e : j=i <;> simp [e,pow_add] <;> ring
  simp only [term,upd,E,prod_mul_distrib];simp

theorem factor {N} (a : Fin N→ℕ) (h : cartan N) (i : Fin N) (k : ℕ) :
    (∏j,tiltedMoment (upd a i k j) (h j))=
    (∏j∈univ.erase i,tiltedMoment (a j) (h j))*tiltedMoment (a i+k) (h i) := by
  rw [←prod_erase_mul univ (fun j ↦tiltedMoment (upd a i k j) (h j)) (mem_univ i)]
  congr 1
  · apply prod_congr rfl;intro j hj
    simp [upd,(mem_erase.mp hj).1]
  · simp [upd]

def ibp {N} (a : Fin N→ℕ) (h : cartan N) (i : Fin N) (x : cartan N) :=
  term (upd a i 2) h x-h i*term (upd a i 1) h x

theorem int_ibp {N} (a : Fin N→ℕ) (h : cartan N) (i : Fin N) : Integrable (ibp a h i) (gaussianCartan N) :=
  (integrable_term (upd a i 2) h).sub ((integrable_term (upd a i 1) h).const_mul _)

theorem one_ibp {N} (a : Fin N→ℕ) (h : cartan N) (i : Fin N) :
    ∫x,ibp a h i x ∂gaussianCartan N=((a i:ℝ)+1)*∫x,term a h x ∂gaussianCartan N := by
  unfold ibp
  rw [integral_sub (integrable_term (upd a i 2) h) ((integrable_term (upd a i 1) h).const_mul _),
    integral_const_mul,moment,moment,moment,factor,factor,tiltedMoment_recurrence,
    ←prod_erase_mul univ (fun j ↦tiltedMoment (a j) (h j)) (mem_univ i)]
  push_cast;ring

theorem combine {N} (a : Fin N→ℕ) (h x : cartan N) :
    (R x-lin h x)*term a h x=∑i,ibp a h i x := by
  simp only [R,lin,ibp,upd_term,pow_one,sub_mul,Finset.sum_mul,←sum_sub_distrib,mul_assoc]

theorem int_radial {N} (a : Fin N→ℕ) (h : cartan N) :
    Integrable (fun x ↦(R x-lin h x)*term a h x) (gaussianCartan N) := by
  simpa only [combine] using integrable_finsetSum univ (fun i _ ↦int_ibp a h i)

theorem radial {N} (a : Fin N→ℕ) (h : cartan N) :
    ∫x,(R x-lin h x)*term a h x ∂gaussianCartan N=coeff a*∫x,term a h x ∂gaussianCartan N := by
  simp_rw [combine]
  rw [integral_finsetSum _ (fun i _ ↦ int_ibp a h i)]
  simp only [one_ibp,←sum_mul,coeff,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring

def contribution {N} (p q : Equiv.Perm (Fin N)) (h x : cartan N) :=
  (eps p*eps q)*((R x-lin h x)*term (index p q) h x)

theorem unroll {N} (h x : cartan N) : (R x-lin h x)*sourceWeight h x=
    ∑p : Equiv.Perm (Fin N),∑q,contribution p q h x := by
  rw [sourceWeight_expansion];simp_rw [Finset.mul_sum]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  change _*((eps p*eps q)*term (index p q) h x)=_
  unfold contribution;ring

theorem genuine {N} (h : cartan N) :
    ∫x,(R x-lin h x)*sourceWeight h x ∂gaussianCartan N=(N:ℝ)^2*sourceIntegral h := by
  simp_rw [unroll]
  have I (p q : Equiv.Perm (Fin N)) : Integrable (contribution p q h) (gaussianCartan N) :=
    (int_radial (index p q) h).const_mul _
  rw [integral_finsetSum _ (fun p _ ↦integrable_finsetSum _ (fun q _ ↦I p q)),
    sourceIntegral_permutation_formula,Finset.mul_sum]
  apply sum_congr rfl;intro p _
  rw [integral_finsetSum _ (fun q _ ↦I p q),Finset.mul_sum]
  apply sum_congr rfl;intro q _
  unfold contribution
  rw [integral_const_mul,radial,index_size,moment]
  change _=(N:ℝ)^2*(eps p*eps q*∏i,tiltedMoment (index p q i) (h i))
  ring

#print axioms genuine
end AdS5CFT4.Localization.ChiralRadialStein

