import AdS5CFT4.Localization.CoulombTorusLattice
import AdS5CFT4.Localization.CoulombTorusDifferentiation
/-! True two-dimensional lattice image sum in physical flat
coordinates, with justified radial and both compact second
derivatives, not merely a termwise formal harmonic expression.
The original oblique torus is retained through its actual shifted
real/imaginary lattice components. -/
noncomputable section
open Real Complex UpperHalfPlane Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.CoulombTorus
open IIBR4Lattice (Lattice)

def px(τ:ℍ)(s x:ℝ)(i:Lattice):ℝ:=x-s*(period τ i).re
def py(τ:ℍ)(s y:ℝ)(i:Lattice):ℝ:=y-s*(period τ i).im
def actualTerm(τ:ℍ)(s r x y:ℝ)(i:Lattice):ℝ:=image 7 r (px τ s x i) (py τ s y i)
def actualSum(τ:ℍ)(s r x y:ℝ):ℝ:=∑'i:Lattice,actualTerm τ s r x y i

theorem term_shape(τ:ℍ){s:ℝ}(S:0 < s)(r x y:ℝ)(i:Lattice):
    actualTerm τ s r x y i=
      term 7 τ (r^2) (s^2*τ.im) (⟨x/s,y/s⟩:ℂ) i:=by
  unfold actualTerm image term den px py
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im]
  congr 2
  field_simp [S.ne',τ.im_pos.ne']
  <;>ring
theorem actual_summable(τ:ℍ){s r:ℝ}(S:0 < s)(R:0 < r)(x y:ℝ):
    Summable (actualTerm τ s r x y):=by
  refine (absolute 7 (by decide) τ (sq_pos_of_pos R)
    (mul_pos (sq_pos_of_pos S) τ.im_pos) (⟨x/s,y/s⟩:ℂ)).congr (fun i=>?_ )
  exact (term_shape τ S r x y i).symm

theorem inverse_bound{a b K:ℝ}(A:0 < a)(B:0 < b)(H:a≤K*b):
    1/b^7≤K^7*(1/a^7):=by
  have T:=pow_le_pow_left₀ A.le H 7
  rw [mul_pow] at T
  rw [←div_eq_mul_one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa [mul_comm] using T)

theorem circle_family{ι:Type*}(c d:ι→ℝ){r x:ℝ}(R:0 < r)
    (C:∀i,r^2≤c i)(S:Summable (fun i=>powerKernel 7 (c i) (x-d i))):
    HasDerivAt (fun t=>∑'i,powerKernel 7 (c i) (t-d i)) (∑'i,jet 7 (c i) (x-d i)) x ∧
    HasDerivAt (fun t=>deriv (fun u=>∑'i,powerKernel 7 (c i) (u-d i)) t)
      (∑'i,jet2 7 (c i) (x-d i)) x ∧
    Summable (fun i=>jet 7 (c i) (x-d i)) ∧ Summable (fun i=>jet2 7 (c i) (x-d i)):=by
  have X:x∈Ioo (x-r) (x+r):=⟨by linarith,by linarith⟩
  apply family_jets c d isOpen_Ioo (convex_Ioo _ _).isPreconnected X R
    (K:=3^7) (by positivity) (fun i=>(sq_nonneg r).trans (C i)) S
  · intro i t T;linarith [C i,sq_nonneg (t-d i)]
  · intro i t T
    have E:(x-t)^2≤r^2:=by
      nlinarith only [mul_nonneg (show 0≤r-(x-t) by linarith [T.1])
        (show 0≤r+(x-t) by linarith [T.2])]
    have H:c i+(x-d i)^2≤3*(c i+(t-d i)^2):=by
      nlinarith only [C i,E,sq_nonneg ((t-d i)-(x-t))]
    exact inverse_bound (by nlinarith [C i,sq_nonneg (x-d i),sq_pos_of_pos R])
      (by nlinarith [C i,sq_nonneg (t-d i),sq_pos_of_pos R]) H

theorem radial_family{ι:Type*}(c:ι→ℝ){r:ℝ}(R:0 < r)
    (C:∀i,0≤c i)(S:Summable (fun i=>powerKernel 7 (c i) r)):
    HasDerivAt (fun t=>∑'i,powerKernel 7 (c i) t) (∑'i,jet 7 (c i) r) r ∧
    HasDerivAt (fun t=>deriv (fun u=>∑'i,powerKernel 7 (c i) u) t)
      (∑'i,jet2 7 (c i) r) r ∧
    Summable (fun i=>jet 7 (c i) r) ∧ Summable (fun i=>jet2 7 (c i) r):=by
  have X:r∈Ioi (r/2):=by change r/2<r;linarith
  have A:0 < r/2:=by positivity
  have Z(t:ℝ)(T:t∈Ioi (r/2)):r^2≤4*t^2:=by
    have E:2*t-r≥0:=by have :=T.out;linarith
    have F:2*t+r≥0:=by have :=T.out;linarith
    nlinarith only [mul_nonneg E F]
  have M:=family_jets c (fun _=>0) isOpen_Ioi (convex_Ioi _).isPreconnected X A
    (K:=4^7) (by positivity) C (by simpa only [sub_zero] using S)
    (fun i t T=>by simp only [sub_zero];nlinarith [Z t T,C i])
    (fun i t T=>by
      simp only [sub_zero]
      exact inverse_bound (by have :=C i;positivity)
        (by have :=Z t T;have :=sq_pos_of_pos R;linarith [C i]) (by nlinarith [Z t T,C i]))
  simpa only [sub_zero] using M

theorem raw_radial(τ:ℍ){s r:ℝ}(S:0 < s)(R:0 < r)(x y:ℝ):
    HasDerivAt (fun t=>actualSum τ s t x y) (∑'i:Lattice,firstR 7 r (px τ s x i) (py τ s y i)) r ∧
    HasDerivAt (fun t=>deriv (fun u=>actualSum τ s u x y) t)
      (∑'i:Lattice,secondR 7 r (px τ s x i) (py τ s y i)) r ∧
    Summable (fun i:Lattice=>firstR 7 r (px τ s x i) (py τ s y i)) ∧
    Summable (fun i:Lattice=>secondR 7 r (px τ s x i) (py τ s y i)):=by
  let c(i:Lattice):ℝ:=(px τ s x i)^2+(py τ s y i)^2
  have E(t:ℝ)(i:Lattice):actualTerm τ s t x y i=powerKernel 7 (c i) t:=by
    unfold actualTerm image powerKernel c;congr 2;ring
  have J:=radial_family c R (fun i=>by unfold c;positivity) ((actual_summable τ S R x y).congr (E r))
  simpa only [actualSum,E,firstR,secondR,c] using J

theorem raw_x(τ:ℍ){s r:ℝ}(S:0 < s)(R:0 < r)(x y:ℝ):
    HasDerivAt (fun t=>actualSum τ s r t y) (∑'i:Lattice,firstX 7 r (px τ s x i) (py τ s y i)) x ∧
    HasDerivAt (fun t=>deriv (fun u=>actualSum τ s r u y) t)
      (∑'i:Lattice,secondX 7 r (px τ s x i) (py τ s y i)) x ∧
    Summable (fun i:Lattice=>firstX 7 r (px τ s x i) (py τ s y i)) ∧
    Summable (fun i:Lattice=>secondX 7 r (px τ s x i) (py τ s y i)):=by
  let c(i:Lattice):ℝ:=r^2+(py τ s y i)^2
  let d(i:Lattice):ℝ:=s*(period τ i).re
  have E(t:ℝ)(i:Lattice):actualTerm τ s r t y i=powerKernel 7 (c i) (t-d i):=by
    unfold actualTerm image powerKernel c d px;congr 2;ring
  have J:=circle_family c d R (fun i=>by unfold c;linarith [sq_nonneg (py τ s y i)])
    ((actual_summable τ S R x y).congr (E x))
  simpa only [actualSum,E,firstX,secondX,c,d,px] using J

theorem raw_y(τ:ℍ){s r:ℝ}(S:0 < s)(R:0 < r)(x y:ℝ):
    HasDerivAt (fun t=>actualSum τ s r x t) (∑'i:Lattice,firstY 7 r (px τ s x i) (py τ s y i)) y ∧
    HasDerivAt (fun t=>deriv (fun u=>actualSum τ s r x u) t)
      (∑'i:Lattice,secondY 7 r (px τ s x i) (py τ s y i)) y ∧
    Summable (fun i:Lattice=>firstY 7 r (px τ s x i) (py τ s y i)) ∧
    Summable (fun i:Lattice=>secondY 7 r (px τ s x i) (py τ s y i)):=by
  let c(i:Lattice):ℝ:=r^2+(px τ s x i)^2
  let d(i:Lattice):ℝ:=s*(period τ i).im
  have E(t:ℝ)(i:Lattice):actualTerm τ s r x t i=powerKernel 7 (c i) (t-d i):=rfl
  have J:=circle_family c d R (fun i=>by unfold c;linarith [sq_nonneg (px τ s x i)])
    ((actual_summable τ S R x y).congr (E y))
  simpa only [actualSum,E,firstY,secondY,c,d,py] using J

theorem actual_harmonic(τ:ℍ){s r:ℝ}(S:0 < s)(R:0 < r)(x y:ℝ):
    deriv (fun t=>deriv (fun u=>actualSum τ s u x y) t) r+
    13/r*deriv (fun t=>actualSum τ s t x y) r+
    deriv (fun t=>deriv (fun u=>actualSum τ s r u y) t) x+
    deriv (fun t=>deriv (fun u=>actualSum τ s r x u) t) y=0:=by
  obtain ⟨J,K,A,B⟩:=raw_radial τ S R x y
  obtain ⟨_,L,_,C⟩:=raw_x τ S R x y
  obtain ⟨_,M,_,D⟩:=raw_y τ S R x y
  rw [J.deriv,K.deriv,L.deriv,M.deriv,←tsum_mul_left,←Summable.tsum_add B (A.mul_left (13/r)),
    ←Summable.tsum_add (B.add (A.mul_left (13/r))) C,
    ←Summable.tsum_add ((B.add (A.mul_left (13/r))).add C) D]
  simp_rw [single_harmonic R]
  simp

#print axioms actual_summable
#print axioms actual_harmonic
end AdS5CFT4.Localization.CoulombTorus
