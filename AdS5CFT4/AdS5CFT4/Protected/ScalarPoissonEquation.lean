import AdS5CFT4.Protected.ScalarBoundaryFlux

/-! # Pointwise covariant bulk equation for the physical source kernel
Differentiate the actual nonhomogeneous propagator (including its transverse
dependence). The inverse metric and √g give z²(∂zz+Σ∂ii)−3z∂z in AdS₅.
No KG equation or harmonic radial replacement is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten
open Real Filter
open scoped Topology BigOperators

private def slope (d t q : ℝ) := d/t-2*d*t/(q+t^2)
private theorem htSlope {d z q : ℝ} (hz : z≠0) (hQ : q+z^2≠0) :
    HasDerivAt (fun t=>slope d t q) (-d/z^2-2*d/(q+z^2)+4*d*z^2/(q+z^2)^2) z := by
  have A := (hasDerivAt_const z d).div (hasDerivAt_id z) hz
  have B := ((hasDerivAt_id z).const_mul (2*d)).div ((hasDerivAt_pow 2 z).const_add q) hQ
  convert A.sub B using 1 <;> first | rfl | (simp;field_simp [hz,hQ];ring)

theorem height_second_gen (C : ℝ) {d z q : ℝ} (hz : 0<z) (hq : 0≤q) :
    deriv (deriv (fun t=>genK C d t q)) z =
    genK C d z q*((slope d z q)^2-d/z^2-2*d/(q+z^2)+4*d*z^2/(q+z^2)^2) := by
  have hQ : 0<q+z^2 := by positivity
  have e : deriv (fun t=>genK C d t q) =ᶠ[𝓝 z] fun t=>genK C d t q*slope d t q := by
    filter_upwards [lt_mem_nhds hz] with t ht using (gen_height C ht (show 0<q+t^2 by positivity)).deriv
  have H := ((gen_height C (d:=d) hz hQ).mul (htSlope (d:=d) hz.ne' hQ.ne')).deriv
  change deriv (fun t=>genK C d t q*slope d t q) z = _ at H
  rw [e.deriv_eq,H];unfold slope;ring

def lineQ (Q b t : ℝ) := Q+2*b*t+t^2
private lemma qD (Q b t : ℝ) : HasDerivAt (lineQ Q b) (2*b+2*t) t := by
  have h := (((hasDerivAt_id t).const_mul (2*b)).const_add Q).add (hasDerivAt_pow 2 t)
  convert h using 1 <;> first | rfl | simp
private def lineS (d A b t : ℝ) := (2*b+2*t)*(-d)*(lineQ A b t)^(-d-1)
private theorem lineD {d A b t : ℝ} (h : 0<lineQ A b t) :
    HasDerivAt (fun u=>(lineQ A b u)^(-d)) (lineS d A b t) t :=
  (qD A b t).rpow_const (Or.inl h.ne')

private theorem line_second {d A b : ℝ} (h : 0<A) :
    deriv (deriv (fun t=>(lineQ A b t)^(-d))) 0 =
      A^(-d)*(-2*d/A+4*d*(d+1)*b^2/A^2) := by
  have hA : 0<lineQ A b 0 := by simpa [lineQ] using h
  have hC := (qD A b 0).continuousAt
  have e : deriv (fun t=>(lineQ A b t)^(-d)) =ᶠ[𝓝 0] lineS d A b := by
    filter_upwards [hC.eventually (lt_mem_nhds hA)] with t ht using (lineD ht).deriv
  have u := (((hasDerivAt_id (0:ℝ)).const_mul 2).const_add (2*b)).mul_const (-d)
  have v := (qD A b 0).rpow_const (p:=-d-1) (Or.inl hA.ne')
  rw [e.deriv_eq,show deriv (lineS d A b) 0 = _ from (u.mul v).deriv]
  simp only [lineQ,mul_zero,add_zero,mul_one,id_eq,zero_pow (by decide : (2:ℕ)≠0)]
  rw [Real.rpow_sub_one h.ne' (-d-1), Real.rpow_sub_one h.ne' (-d)]
  field_simp [h.ne'] <;> ring

def step (i : Fin 4) (t : ℝ) : E4 := EuclideanSpace.single i t
lemma step_dist (i : Fin 4) (t : ℝ) (x y : E4) :
    dist (x+step i t) y^2 = dist x y^2+2*(x i-y i)*t+t^2 := by
  rw [dist_eq_norm, show x+step i t-y = (x-y)+step i t by abel, norm_add_sq_real,
    dist_eq_norm,step,EuclideanSpace.inner_single_right,PiLp.norm_single]
  simp [Real.norm_eq_abs,sq_abs];ring

/-- The transverse Laplacian is a sum of actual second derivatives in
the Euclidean orthonormal coordinate frame, not a derivative in |x−y| alone. -/
def Δspace_gen (c d z : ℝ) (x y : E4) := ∑ i : Fin 4,
  deriv (deriv (fun t=>genK c d z (dist (x+step i t) y^2))) 0

theorem Δspace_eq_gen (c : ℝ) {d z : ℝ} (hz : 0<z) (x y : E4) :
    Δspace_gen c d z x y = genK c d z (dist x y^2)*
      (-8*d/(dist x y^2+z^2)+4*d*(d+1)*dist x y^2/(dist x y^2+z^2)^2) := by
  let Q:=dist x y^2+z^2
  have hQ : 0<Q := by dsimp [Q];positivity
  let C := c*z^d
  have each (i : Fin 4) :
    deriv (deriv (fun t=>genK c d z (dist (x+step i t) y^2))) 0 =
    C*Q^(-d)*(-2*d/Q+4*d*(d+1)*(x i-y i)^2/Q^2) := by
    have h (t : ℝ) : genK c d z (dist (x+step i t) y^2) =
      C*(lineQ Q (x i-y i) t)^(-d) := by
      rw [genK,step_dist];change C*(_)^(-d)=C*(_)^(-d);congr 2;unfold lineQ Q;ring
    have hpos (t:ℝ) : 0<lineQ Q (x i-y i) t := by
      have R : lineQ Q (x i-y i) t=dist (x+step i t) y^2+z^2 := by rw [step_dist];unfold lineQ Q;ring
      rw [R];positivity
    simp_rw [h]
    have ee (t:ℝ) : deriv (fun u=>C*(lineQ Q (x i-y i) u)^(-d)) t =
        C*deriv (fun u=>(lineQ Q (x i-y i) u)^(-d)) t := by
      rw [((lineD (d:=d) (hpos t)).const_mul C).deriv,(lineD (hpos t)).deriv]
    rw [funext ee]
    have ev : deriv (fun u=>(lineQ Q (x i-y i) u)^(-d)) =ᶠ[𝓝 0] lineS d Q (x i-y i) :=
      Eventually.of_forall (fun t=>(lineD (hpos t)).deriv)
    have hv := ((qD Q (x i-y i) 0).rpow_const (p:=-d-1) (Or.inl (hpos 0).ne')).differentiableAt
    have hs : DifferentiableAt ℝ (lineS d Q (x i-y i)) 0 := by
      unfold lineS
      have u := (((hasDerivAt_id (0:ℝ)).const_mul 2).const_add (2*(x i-y i))).mul_const (-d)
      exact u.differentiableAt.mul hv
    rw [deriv_const_mul C (hs.congr_of_eventuallyEq ev),line_second hQ];ring
  have sq : ∑ i : Fin 4,(x i-y i)^2=dist x y^2 := by
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq];rfl
  unfold Δspace_gen;simp_rw [each];rw [←Finset.mul_sum]
  change C*Q^(-d)*_=C*Q^(-d)*_
  congr 1
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←Finset.sum_div,←Finset.mul_sum,sq];unfold Q;ring

def kleinGordon_gen (c d z : ℝ) (x y : E4) := z^2*
  (deriv (deriv (fun t=>genK c d t (dist x y^2))) z+Δspace_gen c d z x y) -
  3*z*deriv (fun t=>genK c d t (dist x y^2)) z

theorem bulk_equation_gen (c:ℝ) {z : ℝ} (hz : 0<z) (d : ℝ) (x y : E4) :
    kleinGordon_gen c d z x y=d*(d-4)*genK c d z (dist x y^2) := by
  let q := dist x y^2
  have hq : 0≤q:=sq_nonneg _
  have Q : 0<q+z^2:=by positivity
  rw [kleinGordon_gen,height_second_gen c hz (sq_nonneg _),Δspace_eq_gen c hz,(gen_height c hz Q).deriv]
  unfold slope
  change z^2*(genK c d z q*(_)+genK c d z q*_)-3*z*(genK c d z q*_)=d*(d-4)*genK c d z q
  field_simp [hz.ne',Q.ne'];ring

def Δspace (d z:ℝ) (x y:E4) := Δspace_gen (kernelMass 4 d)⁻¹ d z x y
def kleinGordon (d z:ℝ) (x y:E4) := kleinGordon_gen (kernelMass 4 d)⁻¹ d z x y
theorem height_second {d z q : ℝ} (hz : 0<z) (hq : 0≤q) :
    deriv (deriv (fun t=>K d t q)) z =
    K d z q*((slope d z q)^2-d/z^2-2*d/(q+z^2)+4*d*z^2/(q+z^2)^2) :=
  height_second_gen _ hz hq
theorem Δspace_eq {d z : ℝ} (hz : 0<z) (x y : E4) :
    Δspace d z x y = K d z (dist x y^2)*
      (-8*d/(dist x y^2+z^2)+4*d*(d+1)*dist x y^2/(dist x y^2+z^2)^2) := Δspace_eq_gen _ hz x y
theorem true_bulk_equation {z : ℝ} (hz : 0<z) (d : ℝ) (x y : E4) :
    kleinGordon d z x y=d*(d-4)*K d z (dist x y^2) := bulk_equation_gen _ hz d x y

end AdS5CFT4.Protected.Witten
#print axioms AdS5CFT4.Protected.Witten.true_bulk_equation
