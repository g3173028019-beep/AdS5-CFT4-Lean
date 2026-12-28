import AdS5CFT4.Perturbative.FourCuspDictionary

/-! # Feynman parameters of the on-shell one-loop four-gluon MHV scalar box

Physics input: the standard tree-normalised planar N=4 SYM one-loop
four-point integrand −ST/2 times the scalar box, Euclidean diagonal
moduli S,T>0 and equal internal Higgs mass squared m>0. Three independent
simplex coordinates have the full cube chart below, with Jacobian r(1−r).
The cubic flux is the tangent field b−(Σb)α of the actual simplex,
pushed through this chart. No integrated box formula is postulated. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Box
open Real Set Function Matrix
set_option linter.unusedSimpArgs false

abbrev Point := Fin 4→ℝ
def alpha (r x y : ℝ) : Point := ![r*(1-x),r*x,(1-r)*(1-y),(1-r)*y]
def J (r : ℝ) := r*(1-r)
def disc (s t x y : ℝ) :=s*(1-x)*(1-y)+t*x*y
def den (s t m r x y : ℝ) :=m+J r*disc s t x y
def A (s t : ℝ) := 1/s+1/t
def B (s t : ℝ) :=2*A s t
def simplex (p : Point) := (∀i,0<p i) ∧ ∑i,p i=1

theorem simplex_formula (s t m r x y : ℝ) : den s t m r x y=m+s*alpha r x y 0*alpha r x y 2+t*alpha r x y 1*alpha r x y 3:=by simp [den,disc,J,alpha];ring
theorem open_chart (p : Point) :
    simplex p ↔ ∃r∈Ioo 0 1,∃x∈Ioo 0 1,∃y∈Ioo 0 1,alpha r x y=p:=by
  constructor
  · rintro ⟨P,U⟩;rw [Fin.sum_univ_four] at U
    have R : 0<p 0+p 1:=by linarith [P 0,P 1]
    have S : 0<p 2+p 3:=by linarith [P 2,P 3]
    refine ⟨_,⟨R,by linarith⟩,_,⟨div_pos (P 1) R,(div_lt_one R).mpr (by linarith [P 0])⟩,_,⟨div_pos (P 3) S,(div_lt_one S).mpr (by linarith [P 2])⟩,?_⟩
    funext i;fin_cases i <;>simp [alpha,show 1-(p 0+p 1)=p 2+p 3 by linarith] <;>field_simp [R.ne',S.ne'] <;>ring
  · rintro ⟨r,⟨R,R'⟩,x,⟨X,X'⟩,y,⟨Y,Y'⟩,rfl⟩;constructor
    · intro i;fin_cases i <;>simp [alpha] <;>positivity
    · rw [Fin.sum_univ_four];simp [alpha];ring

def jacobian (r x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1-x, -r,0; x,r,0; -(1-y),0,-(1-r)]
theorem real_jacobian (r x y : ℝ) : (jacobian r x y).det= -J r:=by simp [jacobian,Matrix.det_fin_three,J];ring

theorem den_pos {s t m r x y : ℝ} (S : 0<s) (T : 0<t) (M : 0<m) (R : r∈Icc 0 1) (X : x∈Icc 0 1) (Y : y∈Icc 0 1) :
    0<den s t m r x y:=by
  rcases R with ⟨r0,r1⟩;rcases X with ⟨x0,x1⟩;rcases Y with ⟨y0,y1⟩;unfold den J disc;positivity

def fluxR (s t m r x y : ℝ) :=A s t*(1-2*r)*J r/den s t m r x y
def fluxX (s t m r x y : ℝ) :=(1-r)*(1/t-A s t*x)/den s t m r x y
def fluxY (s t m r x y : ℝ) :=r*(1/t-A s t*y)/den s t m r x y
def dR (s t m r x y : ℝ) :=
 let D:=den s t m r x y; (A s t*(-2*J r+(1-2*r)^2)*D-A s t*(1-2*r)*J r*((1-2*r)*disc s t x y))/D^2
def dX (s t m r x y : ℝ) :=
 let D:=den s t m r x y; (-(1-r)*A s t*D-(1-r)*(1/t-A s t*x)*(J r*(-s*(1-y)+t*y)))/D^2
def dY (s t m r x y : ℝ) :=
 let D:=den s t m r x y; (-r*A s t*D-r*(1/t-A s t*y)*(J r*(-s*(1-x)+t*x)))/D^2

theorem actual_jets {s t m r x y : ℝ} (D : den s t m r x y≠0) :
    HasDerivAt (fun R=>fluxR s t m R x y) (dR s t m r x y) r ∧
    HasDerivAt (fun X=>fluxX s t m r X y) (dX s t m r x y) x ∧
    HasDerivAt (fun Y=>fluxY s t m r x Y) (dY s t m r x y) y:=by
  have j (z : ℝ) : HasDerivAt J (1-2*z) z:=by
    apply ((hasDerivAt_id z).mul ((hasDerivAt_id z).const_sub 1)).congr_deriv;dsimp;ring
  have dx : HasDerivAt (fun u=>disc s t u y) (-s*(1-y)+t*y) x:=by
    apply (((((hasDerivAt_id x).const_sub 1).const_mul s).mul_const (1-y)).add (((hasDerivAt_id x).const_mul t).mul_const y)).congr_deriv;ring
  have dy : HasDerivAt (disc s t x) (-s*(1-x)+t*x) y:=by
    apply ((((hasDerivAt_id y).const_sub 1).const_mul (s*(1-x))).add ((hasDerivAt_id y).const_mul (t*x))).congr_deriv;ring
  have R:=((j r).mul_const (disc s t x y)).const_add m
  have X:=(dx.const_mul (J r)).const_add m
  have Y:=(dy.const_mul (J r)).const_add m
  refine ⟨?_,?_,?_⟩
  · apply ((((((hasDerivAt_id r).const_mul 2).const_sub 1).const_mul (A s t)).mul (j r)).div R D).congr_deriv
    unfold dR den;dsimp;ring
  · apply (((((hasDerivAt_id x).const_mul (A s t)).const_sub (1/t)).const_mul (1-r)).div X D).congr_deriv
    unfold dX den;dsimp;ring
  · apply (((((hasDerivAt_id y).const_mul (A s t)).const_sub (1/t)).const_mul r).div Y D).congr_deriv
    unfold dY den;dsimp;ring

theorem true_divergence {s t m r x y : ℝ} (S : s≠0) (T : t≠0) (D : den s t m r x y≠0) :
    dR s t m r x y+dX s t m r x y+dY s t m r x y=
      -(1+2*B s t*m)*(J r/den s t m r x y^2)-B s t*(J r/den s t m r x y) :=by
  unfold dR dX dY;dsimp only;field_simp [D];unfold den disc J B A;field_simp [S,T];ring

end AdS5CFT4.Perturbative.FourCusp.Box
#print axioms AdS5CFT4.Perturbative.FourCusp.Box.true_divergence
