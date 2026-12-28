import AdS5CFT4.Moduli.D3HarmonicTower
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! These are actual KK scalar *angular profiles*. Every coefficient is
homogeneous of its radial order and obeys the S⁵ rotation-Casimir equation.
A configuration may have a vanishing multipole, e.g. the SU(N) dipole;
nothing here counts its vanishing as an excited state. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Angular
open Finset
open scoped BigOperators Polynomial
def graded (a:F):Prop:=∀n:ℕ,(a.coeff n).IsHomogeneous n
theorem balanced_mono {m:ℕ} {c:M} (h:c.IsHomogeneous m) :graded (Polynomial.monomial m c) := by
  intro n; rw [Polynomial.coeff_monomial,Finsupp.single_apply]; split
  · rename_i e; subst n; exact h
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem hom_arg (p:Polar):graded (arg (linear p) (rad2 p)) := by
  have hl:(linear p).IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun i _↦
    MvPolynomial.isHomogeneous_C_mul_X (p i) i
  have hl2:(2*linear p).IsHomogeneous 1 := by
    simpa only [show MvPolynomial.C (2:ℂ)=(2:M) from map_ofNat _ _] using hl.C_mul (2:ℂ)
  have hr:sqr.IsHomogeneous 2 := MvPolynomial.IsHomogeneous.sum _ _ _ fun i _↦by
    simpa [xd] using (MvPolynomial.isHomogeneous_X ℂ i).pow 2
  have hs:(rad2 p).IsHomogeneous 2:=hr.C_mul _
  intro n; unfold arg; rw [Polynomial.coeff_sub]
  apply MvPolynomial.IsHomogeneous.sub
  · rw [Polynomial.C_mul_X_eq_monomial]; exact balanced_mono hl2 n
  · rw [Polynomial.C_mul_X_pow_eq_monomial]; exact balanced_mono hs n

theorem hom_mul {a b:F} (h:graded a)(k:graded b):graded (a*b) := by
  intro n; rw [Polynomial.coeff_mul]
  apply MvPolynomial.IsHomogeneous.sum; intro ij hij
  exact (mem_antidiagonal.mp hij) ▸ (h ij.1).mul (k ij.2)

theorem hom_const (n:ℕ):graded (n:F) := by
  have e:(n:F)=Polynomial.monomial 0 (MvPolynomial.C (n:ℂ)):=by simp
  rw [e]; apply balanced_mono; exact MvPolynomial.isHomogeneous_C _ _

theorem hom_pow {a:F} (h:graded a) (n:ℕ):graded (a^n) := by
  induction n with
  | zero => simpa using hom_const 1
  | succ n ih => rw [pow_succ]; exact hom_mul ih h

theorem homogeneous_all (p:Polar) (k:ℕ):(G p k).IsHomogeneous k := by
  unfold G gegen approxG geom2; rw [Polynomial.finsetSum_coeff]
  apply MvPolynomial.IsHomogeneous.sum; intro j _
  have h:graded ((j:F)+1) := by simpa using hom_const (j+1)
  exact hom_mul h (hom_pow (hom_arg p) j) k

theorem casimir_all (p:Polar) (k:ℕ) :
    AdS4CFT3.AngularCasimir.sphereCasimir (G p k)=(k:M)*((k:M)+4)*G p k := by
  rw [AdS4CFT3.AngularCasimir.sphereCasimir_harmonic_homogeneous k _ (harmonic_all p k) (homogeneous_all p k)]
  simp only [Fintype.card_fin,Nat.cast_ofNat]; ring

theorem gegen_natural {A B:Type*} [CommRing A] [CommRing B] (φ:A→+*B) (n:ℕ) (b c:A):
    φ (gegen n b c)=gegen n (φ b) (φ c) := by
  unfold gegen; rw [←Polynomial.coeff_map]
  congr 1; simp [approxG,geom2,arg,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,show φ (2:A)=(2:B) from map_ofNat _ _]

def position (p:D3Transverse):Polar:=fun i↦(p i:ℂ)
theorem evaluate_profile (p:D3Transverse) (q:Polar) (k:ℕ):
    MvPolynomial.eval q (G (position p) k)=gegen k (dotq q p) (qsq q*(‖p‖^2:ℝ)) := by
  rw [G,gegen_natural]
  have rr:qsq (position p)=(‖p‖^2:ℝ) := by
    change (∑i,((p i:ℝ):ℂ)^2)=_
    norm_cast; exact transverseSq_norm p
  have R0:MvPolynomial.eval q (c0 (position p))=((‖p‖^2:ℝ):ℂ) := by simpa only [c0,MvPolynomial.eval_C] using rr
  simp only [rad2,map_mul,R0]; simp [linear,xd,sqr,dotq,position,qsq,mul_comm]

#print axioms casimir_all
#print axioms evaluate_profile
end AdS5CFT4.Moduli.Multipoles.Angular
