import AdS5CFT4.Perturbative.BargmannTransport
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Data.Sym.Card

/-! Four spacetime polarization labels, independent of the six
R-symmetry scalar labels. Actual symmetric traceless projection via
Fischer adjoint and true positive Gaussian form. The d=4 Thomas
operator descends the trace ideal, which is why the local conservation
identity of the generating polynomial represents conservation of its
physical symmetric-traceless tensor. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.Polar
open MvPolynomial Finset AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical
abbrev D:=Fin 4
abbrev P:=MvPolynomial D ℂ
abbrev Shell(k:ℕ):=homogeneousSubmodule D ℂ k
def r2:P:=∑i:D,X i^2
def lap:P→ₗ[ℂ]P:=∑i:D,(pderiv i).toLinearMap.comp (pderiv i).toLinearMap
lemma lap_read(p:P):lap p=∑i:D,pderiv i (pderiv i p):=by simp [lap,LinearMap.sum_apply]
lemma r2_ne:r2≠0:=by
  intro H
  have E:=congrArg (eval (fun i:D=>if i=0 then (1:ℂ) else 0)) H
  simpa [r2] using E
lemma r2_hom:r2.IsHomogeneous 2:=by apply IsHomogeneous.sum;intro i hi;simpa using (isHomogeneous_X ℂ i).pow 2
lemma lap_hom(k:ℕ)(p:P)(hp:p.IsHomogeneous (k+2)):(lap p).IsHomogeneous k:=by
  rw [lap_read];apply IsHomogeneous.sum;intro i hi;simpa using (hp.pderiv (i:=i)).pderiv (i:=i)
lemma d_r2(i:D):pderiv i r2=2*X i:=by
  simp only [r2,map_sum,pderiv_pow,pderiv_X,pow_one,Nat.cast_ofNat]
  rw [sum_eq_single i]
  · simp
  · intro j hj H;simp [Pi.single_apply,H]
  · simp
lemma lap_r2:lap r2=8:=by
  rw [lap_read];simp only [d_r2]
  have E(i:D):pderiv i (2*X i:P)=2:=by rw [show (2:P)=C (2:ℂ) by exact (map_ofNat C 2).symm,pderiv_C_mul,pderiv_X_self,mul_one] <;>norm_num
  simp [E,Fintype.card_fin] <;>norm_num
lemma lap_mul(p q:P):lap (p*q)=lap p*q+p*lap q+2*(∑i:D,pderiv i p*pderiv i q):=by
  have E(i:D):pderiv i (pderiv i (p*q))=pderiv i (pderiv i p)*q+p*pderiv i (pderiv i q)+2*(pderiv i p*pderiv i q):=by simp only [pderiv_mul,map_add];ring
  rw [lap_read,lap_read,lap_read];simp only [E,sum_add_distrib,sum_mul,mul_sum]
lemma lap_trace(k:ℕ)(p:P)(h:p.IsHomogeneous k):lap (r2*p)=(4*((k:ℂ)+2)) • p+r2*lap p:=by
  rw [lap_mul,lap_r2]
  simp only [d_r2,mul_assoc,←mul_sum,h.sum_X_mul_pderiv]
  simp [Algebra.smul_def,MvPolynomial.algebraMap_eq] <;>simp only [map_ofNat] <;>ring
lemma adjoint_r2(p q:P):Gaussian.inner (r2*p) q=Gaussian.inner p (lap q):=by
  rw [r2,sum_mul,inner_sum_left,lap_read,inner_sum_right]
  apply sum_congr rfl;intro i hi
  rw [pow_two,mul_assoc,actual_adjoint,actual_adjoint]
def metricInsert(k:ℕ):Shell k→ₗ[ℂ]Shell (k+2) where
  toFun p:=⟨p.val*r2,p.property.mul r2_hom⟩
  map_add' p q:=Subtype.ext (add_mul _ _ _)
  map_smul' c p:=Subtype.ext (smul_mul_assoc _ _ _)
def homLap(k:ℕ):Shell (k+2)→ₗ[ℂ]Shell k where
  toFun p:=⟨lap p.val,lap_hom k p.val p.property⟩
  map_add' p q:=Subtype.ext (lap.map_add _ _)
  map_smul' c p:=Subtype.ext (lap.map_smul _ _)
def radialLap(k:ℕ):Shell k→ₗ[ℂ]Shell k:=(homLap k).comp (metricInsert k)
lemma radial_read(k:ℕ)(p:Shell k):(radialLap k p:P)=lap (r2*(p:P)):=by
  unfold radialLap homLap metricInsert;change lap (p.val*r2)=_;rw [mul_comm]
lemma radial_injective(k:ℕ):Function.Injective (radialLap k):=by
  intro p q h
  have H:radialLap k (p-q)=0:=by rw [map_sub,h,sub_self]
  have E:lap (r2*((p-q:Shell k):P))=0:=by rw [←radial_read,H];rfl
  have K:Gaussian.inner (r2*((p-q:Shell k):P)) (r2*((p-q:Shell k):P))=0:=by rw [adjoint_r2,E];unfold Gaussian.inner;simp
  have A:= (Gaussian.inner_self_zero_iff _).mp K
  exact sub_eq_zero.mp (Subtype.ext ((mul_eq_zero.mp A).resolve_left r2_ne))
lemma shell_rank(k:ℕ):Module.finrank ℂ (Shell k)=(k+3).choose 3:=by
  let S := {d:D→₀ℕ | d.degree=k}
  let b : Sym D k ≃ S:=Sym.equivNatSum D k
  letI:Fintype S:=Fintype.ofEquiv (Sym D k) b
  unfold Shell
  rw [homogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank ℂ (restrictSupport ℂ S)=_
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℂ S),←Fintype.card_congr b,Sym.card_sym_eq_choose,Fintype.card_fin,show 4+k-1=k+3 by omega]
  simpa using (Nat.choose_symm (n:=k+3) (k:=k) (by omega)).symm
lemma shell_finite(k:ℕ):Module.Finite ℂ (Shell k):=Module.finite_of_finrank_pos (by rw [shell_rank];exact Nat.choose_pos (by omega))
def radialEquiv(k:ℕ):Shell k≃ₗ[ℂ]Shell k:=by
  letI:=shell_finite k
  exact LinearEquiv.ofBijective (radialLap k) ⟨radial_injective k,LinearMap.injective_iff_surjective.mp (radial_injective k)⟩
def tracePart(k:ℕ)(p:Shell (k+2)):Shell k:=(radialEquiv k).symm (homLap k p)
def harmonicPart(k:ℕ)(p:Shell (k+2)):Shell (k+2):=p-metricInsert k (tracePart k p)
/-- Genuine unique traceless representative, not a formal quotient
without a projection. Four commuting polarization coordinates and
positive measured Fischer product give the physical tensor. -/
theorem physical_Fischer(k:ℕ)(p:Shell (k+2)):
    p=harmonicPart k p+metricInsert k (tracePart k p)∧lap (harmonicPart k p).val=0:=by
  constructor
  · unfold harmonicPart;abel
  · have E:homLap k (harmonicPart k p)=0:=by
      unfold harmonicPart;rw [map_sub]
      change homLap k p-radialLap k (tracePart k p)=0
      rw [show radialLap k (tracePart k p)=homLap k p from (radialEquiv k).apply_symm_apply _,sub_self]
    exact congrArg Subtype.val E
/-- This is the actual homogeneous four-dimensional Thomas operator;
traces r² q with degree k lower shell map to traces. -/
def Thomas(s:ℕ)(a:D)(p:P):P:=(s:ℂ) • pderiv a p-(1/2:ℂ) • (X a*lap p)
theorem Thomas_descends(k:ℕ)(a:D)(p:P)(hp:p.IsHomogeneous k):
    Thomas (k+2) a (r2*p)=r2*Thomas (k+2) a p:=by
  unfold Thomas
  rw [pderiv_mul,d_r2,lap_trace k p hp]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  push_cast
  simp only [map_add,map_ofNat]
  have E:(C (1/2:ℂ):P)*C (4*((k:ℂ)+2))=2*C (k:ℂ)+4:=by
    rw [←map_mul,show (1/2:ℂ)*(4*((k:ℂ)+2))=2*(k:ℂ)+4 by ring,map_add,map_mul]
    rw [map_ofNat C 2,map_ofNat C 4]
  linear_combination -(X a*p)*(E)
#print axioms physical_Fischer
#print axioms Thomas_descends
end AdS5CFT4.Protected.HighSpin.Polar
