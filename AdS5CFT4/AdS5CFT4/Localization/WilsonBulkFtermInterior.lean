import AdS5CFT4.Localization.WilsonBulkFtermSplit
/-! Actual splitting of the two sides of a single impurity at any
position in a finite open word. The same unprojected bulk vertex
acts on both sides of the impurity; no full Wilson-line boundary
interaction or finite-N closure of the single-word sector is assumed. -/
noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace AdS5CFT4.Localization.WilsonBulkFterm
variable {ι:Type*}[Fintype ι][DecidableEq ι]

theorem dX_interior(i j:ι)(r s:ℕ):
    d (1,i,j) ((Z:M ι)^r*X*Z^s)=Z^r*E i j*Z^s:=by
  rw [d_mul,d_mul,dXpow,dXpow]
  simp [X,d_letter]

theorem mixed_interior(u v i j:ι)(r s:ℕ):
    d (0,u,v) (d (1,i,j) ((Z:M ι)^r*X*Z^s))=
    (∑l∈range r,Z^(r-1-l)*E u v*Z^l*E i j*Z^s)+
    (∑l∈range s,Z^r*E i j*Z^l*E u v*Z^(s-1-l)):=by
  rw [dX_interior,d_mul,d_mul,dZ_unit,dZpow,dZpow,mul_zero,add_zero]
  simp only [Finset.sum_mul,Finset.mul_sum]
  have hr : (∑l∈range r,(Z:M ι)^l*E u v*Z^(r-1-l)*E i j*Z^s)=
      ∑l∈range r,Z^(r-1-l)*E u v*Z^l*E i j*Z^s := by
    rw [←Finset.sum_range_reflect (fun l => (Z:M ι)^l*E u v*Z^(r-1-l)*E i j*Z^s)]
    apply sum_congr rfl;intro l L
    have hl:l<r:=mem_range.mp L
    rw [show r-1-(r-1-l)=l by omega]
  rw [hr]
  have hs : (∑l∈range s,((Z:M ι)^r*E i j)*(Z^l*E u v*Z^(s-1-l)))=
      ∑l∈range s,Z^r*E i j*Z^l*E u v*Z^(s-1-l):=by
    apply sum_congr rfl;intro l _
    simp only [Matrix.mul_assoc]
  rw [hs]

/-- Each term has one genuine product of an actual trace and an
    actual shorter open word. -/
def leftSplit(r s:ℕ):M ι:=
    ∑l∈range r,trace ((Z:M ι)^l) • (Z^(r-1-l)*comm*Z^s)
def rightSplit(r s:ℕ):M ι:=
    ∑l∈range s,trace ((Z:M ι)^l) • (Z^r*comm*Z^(s-1-l))

theorem first_interior(r s:ℕ):first ((Z:M ι)^r*X*Z^s)=leftSplit r s:=by
  unfold first leftSplit
  calc
    _ = (∑i:ι,∑j:ι,∑k:ι,∑l∈range r,
      comm i j • (Z^(r-1-l)*(E i k*Z^l*E k j)*Z^s))+
      (∑i:ι,∑j:ι,∑k:ι,∑l∈range s,
      comm i j • (Z^r*(E k j*Z^l*E i k)*Z^(s-1-l))):=by
      simp only [d_comm (1,_,_) (0,_,_),mixed_interior,
        smul_add,Finset.smul_sum,Finset.sum_add_distrib]
      simp only [Matrix.mul_assoc]
    _ = (∑l∈range r,Z^(r-1-l)*(∑i:ι,∑j:ι,∑k:ι,
      comm i j • (E i k*Z^l*E k j))*Z^s)+
      (∑l∈range s,Z^r*(∑i:ι,∑j:ι,∑k:ι,
      comm i j • (E k j*Z^l*E i k))*Z^(s-1-l)):=by
      rw [exchange_sites,exchange_sites]
      simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
    _ = _ :=by
      simp only [right_contract,left_contract,comm_trace,zero_smul,mul_zero,
        zero_mul,Finset.sum_const_zero,add_zero,Matrix.mul_smul,Matrix.smul_mul]

theorem second_interior(r s:ℕ):second ((Z:M ι)^r*X*Z^s)=rightSplit r s:=by
  unfold second rightSplit
  calc
    _ = (∑i:ι,∑j:ι,∑k:ι,∑l∈range r,
      comm i j • (Z^(r-1-l)*(E k j*Z^l*E i k)*Z^s))+
      (∑i:ι,∑j:ι,∑k:ι,∑l∈range s,
      comm i j • (Z^r*(E i k*Z^l*E k j)*Z^(s-1-l))):=by
      simp only [mixed_interior,smul_add,Finset.smul_sum,Finset.sum_add_distrib]
      simp only [Matrix.mul_assoc]
    _ = (∑l∈range r,Z^(r-1-l)*(∑i:ι,∑j:ι,∑k:ι,
      comm i j • (E k j*Z^l*E i k))*Z^s)+
      (∑l∈range s,Z^r*(∑i:ι,∑j:ι,∑k:ι,
      comm i j • (E i k*Z^l*E k j))*Z^(s-1-l)):=by
      rw [exchange_sites,exchange_sites]
      simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
    _ = _ :=by
      simp only [right_contract,left_contract,comm_trace,zero_smul,mul_zero,
        zero_mul,Finset.sum_const_zero,zero_add,Matrix.mul_smul,Matrix.smul_mul]

theorem general_split(r s:ℕ):bulkH ((Z:M ι)^r*X*Z^s)=
    leftSplit r s-rightSplit r s:=by
  rw [bulkH,first_interior,second_interior]

#print axioms mixed_interior
#print axioms general_split
end AdS5CFT4.Localization.WilsonBulkFterm
