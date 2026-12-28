import AdS5CFT4.Localization.CommutingCylinder

/-! Classical spatially homogeneous scalar sector of N=4 SYM on
the unit Lorentz cylinder S³×R. Reuse the independently integrated
physical density in CommutingCylinder.actual_integrated, including
its true curvature mass and finite color commutator potential.
The canonical Hamiltonian is derived by actual Legendre maximization,
not by imposing half-BPS commutativity at the outset.
Primary hep-th/0507203 §4, hep-th/0505129 §3 and hep-th/0605188.
This is the selected classical truncation, not a claim about the
complete quantum field theory. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.CylinderBPS
open Moduli
open Localization.CommutingCylinder (totalNorm commNorm integrated volume3)

def pair {N:ℕ}(A B:Color N):ℝ:=∑i,∑j,((A j i).re*(B j i).re+(A j i).im*(B j i).im)
def pairing {N:ℕ}(X Y:Scalars N):ℝ:=∑i:Fin 6,pair (X i) (Y i)
lemma pair_symm {N:ℕ}(A B:Color N):pair A B=pair B A:=by
 unfold pair
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 ring
lemma pair_self {N:ℕ}(A:Color N):pair A A=frobeniusSq A:=by rfl
lemma pair_add_left {N:ℕ}(A B C:Color N):pair (A+B) C=pair A C+pair B C:=by
 unfold pair
 rw [←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro i _
 rw [←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro j _
 simp only [Matrix.add_apply,Complex.add_re,Complex.add_im]
 ring
lemma pair_smul_left {N:ℕ}(a:ℝ)(A B:Color N):pair ((a:ℂ) • A) B=a*pair A B:=by
 unfold pair
 simp only [Matrix.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
  zero_mul,sub_zero,add_zero,←Finset.mul_sum]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro j _
 ring
lemma pair_neg_left {N:ℕ}(A B:Color N):pair (-A) B= -pair A B:=by
 unfold pair
 simp only [Matrix.neg_apply,Complex.neg_re,Complex.neg_im,neg_mul,←neg_add,Finset.sum_neg_distrib]
lemma pair_zero_left {N:ℕ}(A:Color N):pair 0 A=0:=by simp [pair]
lemma pair_add_right {N:ℕ}(A B C:Color N):pair A (B+C)=pair A B+pair A C:=by
 rw [pair_symm,pair_add_left,pair_symm B A,pair_symm C A]
lemma pair_neg_right {N:ℕ}(A B:Color N):pair A (-B)= -pair A B:=by rw [pair_symm,pair_neg_left,pair_symm]
lemma pair_zero_right {N:ℕ}(A:Color N):pair A 0=0:=by rw [pair_symm,pair_zero_left]
lemma pair_sub_left {N:ℕ}(A B C:Color N):pair (A-B) C=pair A C-pair B C:=by
 rw [sub_eq_add_neg,pair_add_left,pair_neg_left,sub_eq_add_neg]
lemma pair_sub_right {N:ℕ}(A B C:Color N):pair A (B-C)=pair A B-pair A C:=by
 rw [pair_symm,pair_sub_left,pair_symm B A,pair_symm C A]
lemma norm_sub {N:ℕ}(A B:Color N):frobeniusSq (A-B)=frobeniusSq A+frobeniusSq B-2*pair A B:=by
 rw [←pair_self,pair_sub_left,pair_sub_right,pair_sub_right,pair_self,pair_self,pair_symm B A]
 ring
lemma norm_add {N:ℕ}(A B:Color N):frobeniusSq (A+B)=frobeniusSq A+frobeniusSq B+2*pair A B:=by
 rw [←pair_self,pair_add_left,pair_add_right,pair_add_right,pair_self,pair_self,pair_symm B A]
 ring
lemma pair_eq_trace {N:ℕ}(A B:Color N):pair A B=((Aᴴ*B).trace).re:=by
 unfold pair
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.re_sum,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
lemma pair_hermitian_trace {N:ℕ}{A:Color N}(h:A.IsHermitian)(B:Color N):pair A B=(A*B).trace.re:=by
 rw [pair_eq_trace,h.eq]
lemma total_self {N:ℕ}(X:Scalars N):pairing X X=totalNorm X:=by unfold pairing totalNorm;simp only [pair_self]
lemma total_sub {N:ℕ}(P V:Scalars N):totalNorm (P-V)=totalNorm P+totalNorm V-2*pairing P V:=by
 unfold totalNorm pairing
 simp only [Pi.sub_apply,norm_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
lemma total_add {N:ℕ}(P V:Scalars N):totalNorm (P+V)=totalNorm P+totalNorm V+2*pairing P V:=by
 unfold totalNorm pairing
 simp only [Pi.add_apply,norm_add,Finset.sum_add_distrib,Finset.mul_sum]
lemma total_nonneg {N:ℕ}(P:Scalars N):0≤totalNorm P:=Finset.sum_nonneg fun _ _=>frobeniusSq_nonneg _
lemma total_zero_iff {N:ℕ}(P:Scalars N):totalNorm P=0↔P=0:=by
 constructor
 · intro h
   have S:∀i:Fin 6,frobeniusSq (P i)=0:=fun i=>
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>frobeniusSq_nonneg (P i))).mp h i (Finset.mem_univ _)
   funext i
   exact (frobeniusSq_eq_zero _).mp (S i)
 · rintro rfl;simp [totalNorm,frobeniusSq]
lemma total_symm {N:ℕ}(P V:Scalars N):pairing P V=pairing V P:=by unfold pairing;simp_rw [pair_symm]

def pot {N:ℕ}(g:ℝ)(X:Scalars N):ℝ:=g^2/(4*volume3)*commNorm X
def energy {N:ℕ}(g:ℝ)(X P:Scalars N):ℝ:=(totalNorm P+totalNorm X)/2+pot g X
theorem actual_legendre {N:ℕ}{g:ℝ}(hg:g≠0){X:Scalars N}(hx:HermitianScalars X)(P V:Scalars N):
 pairing P V-integrated g X V=energy g X P-totalNorm (V-P)/2:=by
 rw [Localization.CommutingCylinder.actual_integrated hg hx,total_sub,total_symm V P]
 unfold energy pot
 ring

/-- The actual canonical momentum P is the maximizing velocity,
with equality iff V=P; in particular no commuting hypothesis is
silently introduced into the Legendre transform. -/
theorem legendre_maximum {N:ℕ}{g:ℝ}(hg:g≠0){X:Scalars N}(hx:HermitianScalars X)(P:Scalars N):
 IsGreatest (Set.range (fun V:Scalars N=>pairing P V-integrated g X V)) (energy g X P):=by
 constructor
 · refine ⟨P,?_⟩
   change pairing P P-integrated g X P=energy g X P
   rw [actual_legendre hg hx,sub_self,(total_zero_iff _).mpr rfl,zero_div,sub_zero]
 · rintro y ⟨V,rfl⟩
   change pairing P V-integrated g X V≤energy g X P
   rw [actual_legendre hg hx]
   linarith [total_nonneg (V-P)]
theorem legendre_unique {N:ℕ}{g:ℝ}(hg:g≠0){X:Scalars N}(hx:HermitianScalars X)(P V:Scalars N):
 pairing P V-integrated g X V=energy g X P↔V=P:=by
 rw [actual_legendre hg hx]
 constructor
 · intro h
   have E:totalNorm (V-P)=0:=by linarith
   exact sub_eq_zero.mp ((total_zero_iff _).mp E)
 · rintro rfl;rw [sub_self,(total_zero_iff _).mpr rfl,zero_div,sub_zero]
#print axioms pair_hermitian_trace
#print axioms actual_legendre
#print axioms legendre_maximum
#print axioms legendre_unique
end AdS5CFT4.SUSY.CylinderBPS
