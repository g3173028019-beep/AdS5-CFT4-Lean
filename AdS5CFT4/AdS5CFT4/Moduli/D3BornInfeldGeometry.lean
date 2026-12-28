import AdS5CFT4.Moduli.SchwingerDiskDictionary
/-! Full constant Abelian electric and magnetic field on a D3 probe.
Coordinates are local orthonormal Minkowski ones and E,B already
dimensionless (2πα′ times measured field). The DBI branch is the
actual four-dimensional determinant, not a quartic expansion.
No non-Abelian completion or S-duality of the quantum theory. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld
open Real Matrix
abbrev Vec:=Fin 3→ℝ
def dot(a b:Vec):ℝ:=a 0*b 0+a 1*b 1+a 2*b 2
def sq(a:Vec):ℝ:=dot a a
def cross(a b:Vec):Vec:=![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
def D(b:Vec):ℝ:=1+sq b
def radicand(e b:Vec):ℝ:=D b-sq e-(dot e b)^2
def matrix(e b:Vec):Matrix (Fin 4) (Fin 4) ℝ:=
  !![-1,e 0,e 1,e 2;-e 0,1,b 2,-b 1;-e 1,-b 2,1,b 0;-e 2,b 1,-b 0,1]
theorem actual_DBI_det(e b:Vec):-(matrix e b).det=radicand e b:=by
  unfold matrix radicand D sq dot
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ]
  ring
theorem sq_nonnegative(a:Vec):0≤sq a:=by unfold sq dot; nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2)]
theorem sq_positive {a:Vec}(h:a≠0):0<sq a:=by
  have h0:=sq_nonnegative a
  by_contra hn
  have e:sq a=0:=le_antisymm (le_of_not_gt hn) h0
  apply h
  funext i
  unfold sq dot at e
  fin_cases i
  · change a 0=0
    nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2)]
  · change a 1=0
    nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2)]
  · change a 2=0
    nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2)]
theorem Dpos(b:Vec):0<D b:=by unfold D;linarith [sq_nonnegative b]
theorem cross_identity(a b:Vec):sq (cross a b)=sq a*sq b-(dot a b)^2:=by
  norm_num [sq,dot,cross];ring
theorem dot_cauchy(a b:Vec):(dot a b)^2≤sq a*sq b:=by
  rw [←sub_nonneg,←cross_identity];exact sq_nonnegative _
def scale(k:ℝ)(v:Vec):Vec:=fun i=>k*v i
theorem radicand_along(u b:Vec)(E:ℝ):
    radicand (scale E u) b=D b-E^2*(sq u+(dot u b)^2):=by
  unfold radicand D sq dot scale;ring
def threshold(u b:Vec):ℝ:=sqrt (D b/(sq u+(dot u b)^2))
theorem positive_DBI_iff {u b:Vec}{E:ℝ}(un:u≠0)(ep:0≤E):
    (0< -(matrix (scale E u) b).det)↔E<threshold u b:=by
  have n:0<sq u+(dot u b)^2:=add_pos_of_pos_of_nonneg (sq_positive un) (sq_nonneg _)
  have dp:=Dpos b
  rw [actual_DBI_det,radicand_along,sub_pos]
  unfold threshold
  rw [←sq_lt_sq₀ ep (sqrt_nonneg _),sq_sqrt (div_nonneg dp.le n.le)]
  exact (lt_div_iff₀ n).symm
theorem threshold_unit_direction {u b:Vec}(n:sq u=1):
    threshold u b=sqrt ((1+sq b)/(1+(dot u b)^2)):=by unfold threshold D;rw [n]
theorem threshold_no_decrease {u b:Vec}(un:sq u=1):1≤threshold u b:=by
  rw [threshold_unit_direction un]
  have h0:=dot_cauchy u b
  rw [un,one_mul] at h0
  have h:1≤(1+sq b)/(1+(dot u b)^2):=(le_div_iff₀ (by positivity)).mpr (by nlinarith)
  simpa using sqrt_le_sqrt h
#print axioms actual_DBI_det
#print axioms positive_DBI_iff
#print axioms threshold_no_decrease
end AdS5CFT4.Moduli.D3BornInfeld
