import AdS5CFT4.SUSY.SpacetimeCrossRatios
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Construct z and zbar as the unordered eigenvalues of a physical cross-ratio matrix
Four real Minkowski points give Weyl bispinors A,B,C,D. Two inverse intervals
need to be non-null. The determinant and complementary determinant of the
matrix are the two true invariant distance ratios. In Lorentzian signature
the roots are unordered, not assumed complex conjugates. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossRatios
open AdS5CFT4.SUSY.Conformal
open AdS5CFT4.SUSY.Super
open scoped Matrix

def crossMatrix (A B C D:Bispinor) := (A-B)*(B-D)⁻¹*(D-C)*(C-A)⁻¹

private theorem middle_factor (U V W J:Bispinor) (hJ:J*V=1) (hV:V*J=1) :
    W-U-U*J*(-V-W)=(U+V)*J*W := by
  calc
    _=W-U+U*(J*V)+U*J*W := by noncomm_ring
    _=U*J*W+(V*J)*W := by rw [hJ,hV,mul_one,one_mul]; abel
    _=_ := by noncomm_ring

theorem complement (A B C D:Bispinor) (bd:(B-D).det≠0) (ca:(C-A).det≠0) :
    1-crossMatrix A B C D=(A-D)*(B-D)⁻¹*(C-B)*(C-A)⁻¹ := by
  let U:=A-B; let V:=B-D; let W:=C-B
  have ca' : C-A=W-U := by dsimp [W,U]; abel
  have dc' : D-C= -V-W := by dsimp [V,W]; abel
  have ad' : A-D=U+V := by dsimp [U,V]; abel
  have m: C-A-(A-B)*(B-D)⁻¹*(D-C)=(A-D)*(B-D)⁻¹*(C-B) := by
    rw [ca',dc',ad']
    exact middle_factor U V W V⁻¹ (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr bd))
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr bd))
  rw [← m,Matrix.sub_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ca)]
  rfl

def spacetimeMatrix (q:Quad) := crossMatrix (sigma (q 0)) (sigma (q 1)) (sigma (q 2)) (sigma (q 3))

theorem signed_det (x y:Vec) : (sigma x-sigma y).det= -(interval x y:ℂ) := by
  rw [← sigma_sub,sigma_det]; rfl

theorem cross_det (q:Quad) : (spacetimeMatrix q).det=(U q:ℂ) := by
  simp only [spacetimeMatrix,crossMatrix,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,signed_det]
  rw [interval_swap (q 3) (q 2),interval_swap (q 2) (q 0)]
  unfold U; push_cast; simp only [inv_neg,div_eq_mul_inv,mul_inv_rev]; ring

theorem complement_det (q:Quad) (hq:(interval (q 1) (q 3))≠0) (hp:interval (q 0) (q 2)≠0) :
    (1-spacetimeMatrix q).det=(V q:ℂ) := by
  have b : (sigma (q 1)-sigma (q 3)).det≠0 := by rw [signed_det]; simp [hq]
  have c : (sigma (q 2)-sigma (q 0)).det≠0 := by rw [signed_det,interval_swap (q 2) (q 0)]; simp [hp]
  rw [spacetimeMatrix,complement _ _ _ _ b c]
  simp only [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,signed_det]
  rw [interval_swap (q 2) (q 1),interval_swap (q 2) (q 0)]
  unfold V; push_cast; simp only [inv_neg,div_eq_mul_inv,mul_inv_rev]; ring

def roots (u v z w:ℂ) := z*w=u ∧ (1-z)*(1-w)=v

theorem unordered {u v z w z' w':ℂ} (a:roots u v z w) (b:roots u v z' w') :
    (z'=z ∧ w'=w) ∨ (z'=w ∧ w'=z) := by
  have s : z'+w'=z+w := by linear_combination a.2-b.2 + b.1-a.1
  have e : (z'-z)*(z'-w)=0 := by linear_combination z'*s+a.1-b.1
  rcases mul_eq_zero.mp e with h|h
  · have h':z'=z:=sub_eq_zero.mp h; exact Or.inl ⟨h',by linear_combination s-h'⟩
  · have h':z'=w:=sub_eq_zero.mp h; exact Or.inr ⟨h',by linear_combination s-h'⟩

theorem roots_exist (u v:ℂ) : ∃z w,roots u v z w := by
  let S:=1+u-v
  obtain ⟨d,e⟩:=IsAlgClosed.exists_pow_nat_eq (S^2-4*u) (n:=2) (by decide)
  refine ⟨(S+d)/2,(S-d)/2,?_,?_⟩
  · linear_combination (-1/4:ℂ)*e
  · dsimp [S] at e ⊢; linear_combination (-1/4:ℂ)*e

theorem char_factors (q:Quad) (b:interval (q 1) (q 3)≠0) (c:interval (q 0) (q 2)≠0)
    {z w:ℂ} (r:roots (U q:ℂ) (V q:ℂ) z w) (t:ℂ) :
    (t • (1:Bispinor)-spacetimeMatrix q).det=(t-z)*(t-w) := by
  let M:=spacetimeMatrix q
  have p : M.det=z*w := (cross_det q).trans r.1.symm
  have v : (1-M).det=(1-z)*(1-w) := (complement_det q b c).trans r.2.symm
  change (t • (1:Bispinor)-M).det=_
  simp only [Matrix.det_fin_two,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
    Fin.zero_eq_one_iff,Fin.isValue,Fin.reduceEq,ite_true,ite_false,smul_eq_mul,mul_one,mul_zero] at p v ⊢
  linear_combination (1-t)*p+t*v

#print axioms complement_det
#print axioms char_factors
end AdS5CFT4.SUSY.CrossRatios
