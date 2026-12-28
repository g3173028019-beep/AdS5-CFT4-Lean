import AdS5CFT4.Perturbative.CuspHomogeneousSaddle

/-! # A physical normal chart of the D3 null cusp in AdS₅×S⁵

X,N are the timelike orthonormal radial and interior-normal vectors.
The other two AdS normals are the Cartesian transverse boundary vectors;
the remaining five are actual unit-sphere tangent components. The chart
normalizations enforce both original target quadrics at finite deformation.
In particular the interior timelike normal is not treated as an ordinary
positive real Nambu–Goto variable before analytic continuation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp.Q
open Real Penrose CircularString AdS5CFT4.Moduli Finset
open scoped BigOperators
set_option linter.unusedSimpArgs false

abbrev V (n : ℕ) := Fin n→ℝ
def dot {n : ℕ} (u v : V n) :=∑ i,u i*v i
def scale {n : ℕ} (a : ℝ) (v : V n) : V n :=fun i=>a*v i
theorem dot_scale {n : ℕ} (a b : ℝ) (v w : V n) : dot (scale a v) (scale b w)=a*b*dot v w :=by
  unfold scale dot;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
theorem dot_nonneg {n : ℕ} (v : V n) : 0≤dot v v:=Finset.sum_nonneg (fun i _=>mul_self_nonneg _)

def basis (s y p n a b : ℝ) (h : V 2) : Amb :=
  ⟨rad*exp (-s)*(p+n-a),rad*exp s*(p+n+a),
   ![rad*((p-n)*cosh y+b*sinh y),rad*((p-n)*sinh y+b*cosh y),h 0,h 1]⟩

theorem basis_pair (s y p n a b P N A B : ℝ) (h H : V 2) :
    amb (basis s y p n a b h) (basis s y P N A B H)=
      -p*P-n*N+(a*A+b*B)/2+dot h H :=by
  have e:= Real.exp_ne_zero s
  have hyp (u d U D : ℝ) :
      -(u*cosh y+d*sinh y)*(U*cosh y+D*sinh y)+(u*sinh y+d*cosh y)*(U*sinh y+D*cosh y)= -u*U+d*D :=by
    linear_combination (norm:=ring) (-u*U+d*D)*Real.cosh_sq_sub_sinh_sq y
  have t : -(rad*exp (-s)*(p+n-a)*(rad*exp s*(P+N+A))+rad*exp s*(p+n+a)*(rad*exp (-s)*(P+N-A)))/2 =
      rad^2*(-(p+n)*(P+N)+a*A) :=by rw [Real.exp_neg];field_simp [e];ring
  unfold amb basis;simp only [minkowski4,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Fin.isValue,reduceCtorEq,ite_true,ite_false,one_mul,neg_one_mul]
  rw [t]
  dsimp only [Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold dot;rw [Fin.sum_univ_two]
  simp only [show (1:Fin 4)≠0 by decide,show (2:Fin 4)≠0 by decide,show (3:Fin 4)≠0 by decide,if_false,one_mul]
  linear_combination (norm:=ring_nf) rad^2*hyp (p-n) b (P-N) B + 2*(-p*P-n*N+(a*A+b*B)/2)*rad_sq
  simp [Function.comp_def]

def K (t f h2 : ℝ) := sqrt (1+t^2*(h2-f^2))
def L (t y2 : ℝ) := sqrt (1-t^2*y2)
def point (s y t f : ℝ) (h : V 2) :=basis s y (K t f (dot h h)) (t*f) 0 0 (scale t h)
def sphere (t : ℝ) (w : V 5) : V 6 :=Fin.cons (L t (dot w w)) (scale t w)

theorem chart_exact {t f : ℝ} (s y : ℝ) (h : V 2) (w : V 5)
   (hk : 0≤1+t^2*(dot h h-f^2)) (hl : 0≤1-t^2*dot w w) :
    amb (point s y t f h) (point s y t f h)= -1 ∧ dot (sphere t w) (sphere t w)=1 :=by
  constructor
  · unfold point;rw [basis_pair,dot_scale]
    have H:=Real.sq_sqrt hk;unfold K;linear_combination -H
  · unfold sphere dot;rw [Fin.sum_univ_succ]
    change L t (dot w w)*L t (dot w w)+dot (scale t w) (scale t w)=1
    rw [dot_scale];unfold L;linear_combination Real.sq_sqrt hl

theorem base_point (s y : ℝ) : point s y 0 0 0=sheet s y :=by
  ext i
  · simp [point,basis,sheet,K]
  · simp [point,basis,sheet,K]
  · fin_cases i <;>simp [point,basis,sheet,K,scale,vec]

/-- Coordinate jets of the actual square-root charts, in a worldsheet spatial/time
parameter, not variations constrained to constant normal amplitudes. -/
theorem dot_deriv {n : ℕ} {F : ℝ→V n} {x : ℝ} (V' : V n)
   (d : ∀i,HasDerivAt (fun u=>F u i) (V' i) x) :
    HasDerivAt (fun u=>dot (F u) (F u)) (2*dot (F x) V') x :=by
  have H:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(d i).mul (d i))
  convert H using 1
  · rfl
  unfold dot;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring

theorem chart_jets {F : ℝ→ℝ} {H : ℝ→V 2} {W : ℝ→V 5} {t x fp : ℝ} (hp : V 2) (wp : V 5)
    (df : HasDerivAt F fp x) (dh : ∀i,HasDerivAt (fun u=>H u i) (hp i) x) (dw : ∀i,HasDerivAt (fun u=>W u i) (wp i) x)
    (hk : 0<1+t^2*(dot (H x) (H x)-(F x)^2)) (hl : 0<1-t^2*dot (W x) (W x)) :
    HasDerivAt (fun u=>K t (F u) (dot (H u) (H u))) (t^2*(dot (H x) hp-F x*fp)/K t (F x) (dot (H x) (H x))) x ∧
    HasDerivAt (fun u=>L t (dot (W u) (W u))) (-(t^2*(dot (W x) wp))/L t (dot (W x) (W x))) x :=by
  have a:= (((((dot_deriv hp dh).sub (df.pow 2)).const_mul (t^2)).const_add 1)).sqrt hk.ne'
  have b:= (((dot_deriv wp dw).const_mul (t^2)).const_sub 1).sqrt hl.ne'
  constructor
  · convert a using 1
    · rfl
    · unfold K;dsimp;ring
  · convert b using 1
    · rfl
    · unfold L;try dsimp
      ring

end AdS5CFT4.Perturbative.NullCusp.Q
#print axioms AdS5CFT4.Perturbative.NullCusp.Q.chart_exact
#print axioms AdS5CFT4.Perturbative.NullCusp.Q.chart_jets
