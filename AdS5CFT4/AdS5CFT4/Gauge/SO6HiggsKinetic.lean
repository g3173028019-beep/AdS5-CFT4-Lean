import AdS5CFT4.Gauge.SO6CriticalSpectrum
import AdS5CFT4.Gauge.SO6MatrixFields
/-! Diagonalization of the actual kinetic bilinear on arbitrary
constant positive diagonal T. The 15 independent real skew components
are not assumed to have unit kinetic norm. For each root plane (i,j)
the two ordered entries give the actual common factor 1/(λᵢ λⱼ). -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators
theorem diag_inverse(v:EigenSix)(hn:∀i,v i≠0):
    (diagonal v)⁻¹=diagonal (fun i=>(v i)⁻¹):=by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  apply congrArg (fun x:EigenSix=>diagonal x)
  funext i
  change (v i)⁻¹*v i=1
  exact inv_mul_cancel₀ (hn i)
theorem true_diag_quadratic(v:EigenSix)(hn:∀i,v i≠0)(X:Mat):
    quadratic (diagonal v) X=∑i:Fin 6,∑j:Fin 6,(v i)⁻¹*X i j*(v j)⁻¹*X j i:=by
  unfold quadratic
  rw [diag_inverse v hn,Matrix.mul_assoc (diagonal (fun i=>(v i)⁻¹)*X)]
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_mul,mul_assoc]

def pairField(i j:Fin 6)(x y:ℝ):Mat:=fun r s=>
  (if r=i ∧ s=j then x else 0)+(if r=j ∧ s=i then y else 0)
def plane(i j:Fin 6)(x:ℝ):Mat:=pairField i j x (-x)

theorem pair_quadratic(v:EigenSix)(hn:∀i,v i≠0)
    (i j:Fin 6)(hij:i≠j)(x y:ℝ):
    quadratic (diagonal v) (pairField i j x y)=2*(v i)⁻¹*(v j)⁻¹*x*y:=by
  classical
  rw [true_diag_quadratic v hn]
  have E(r s:Fin 6):(v r)⁻¹*pairField i j x y r s*(v s)⁻¹*pairField i j x y s r=
    ((if r=i then if s=j then (v i)⁻¹*x*(v j)⁻¹*y else 0 else 0)+
      (if r=j then if s=i then (v j)⁻¹*y*(v i)⁻¹*x else 0 else 0)):=by
    by_cases ri:r=i <;> by_cases rj:r=j <;> by_cases si:s=i <;> by_cases sj:s=j <;>
      simp [pairField,ri,rj,si,sj,hij,Ne.symm hij] at * <;> try omega
  simp_rw [E,Finset.sum_add_distrib]
  have S (k l:Fin 6)(z:ℝ):
      (∑r:Fin 6,∑s:Fin 6,if r=k then if s=l then z else 0 else 0)=z:=by
    calc
      _=∑r:Fin 6,if r=k then z else 0:=by
        apply Finset.sum_congr rfl
        intro r _
        by_cases e:r=k <;> simp [e]
      _=_:=by simp
  rw [S,S]
  ring

theorem plane_skew(i j:Fin 6)(x:ℝ):(plane i j x)ᵀ= -plane i j x:=by
  ext r s
  change plane i j x s r= -plane i j x r s
  unfold plane pairField
  by_cases hij:i=j
  · subst j
    by_cases ri:r=i <;> by_cases si:s=i <;> simp [ri,si]
  · by_cases ri:r=i <;> by_cases rj:r=j <;> by_cases si:s=i <;> by_cases sj:s=j <;>
      simp [ri,rj,si,sj,hij,Ne.symm hij] <;>ring

theorem pair_bracket(v:EigenSix)(i j:Fin 6)(hij:i≠j)(x y:ℝ):
    bracket (pairField i j x y) (diagonal v)=
      pairField i j ((v j-v i)*x) ((v i-v j)*y):=by
  ext r s
  unfold bracket
  simp only [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  unfold pairField
  by_cases ri:r=i <;> by_cases rj:r=j <;> by_cases si:s=i <;> by_cases sj:s=j <;>
    simp [ri,rj,si,sj,hij,Ne.symm hij] <;> ring

theorem true_plane_cov(v:EigenSix)(i j:Fin 6)(hij:i≠j)(g x:ℝ):
    cov g (plane i j x) (diagonal v) 0=
      pairField i j (g*(v j-v i)*x) (g*(v j-v i)*x):=by
  unfold cov plane
  rw [zero_add,pair_bracket v i j hij]
  ext r s
  simp only [Matrix.smul_apply,smul_eq_mul,pairField]
  by_cases ri:r=i <;> by_cases rj:r=j <;> by_cases si:s=i <;> by_cases sj:s=j <;>
    simp [ri,rj,si,sj,hij,Ne.symm hij] <;> ring

theorem original_vector_pair(v:EigenSix)(hn:∀i,v i≠0)
    (i j:Fin 6)(hij:i≠j)(g x f:ℝ):
    gaugeDensity (diagonal v) (plane i j f)= -f^2/(4*v i*v j)
    ∧ scalarDensity (diagonal v) (cov g (plane i j x) (diagonal v) 0)=
      -(g^2*(v j-v i)^2*x^2)/(2*v i*v j):=by
  constructor
  · unfold gaugeDensity plane
    rw [pair_quadratic v hn i j hij]
    field_simp [hn i,hn j]
    ring
  · rw [true_plane_cov v i j hij]
    unfold scalarDensity
    rw [pair_quadratic v hn i j hij]
    field_simp [hn i,hn j]
    ring

def canonRoot(v:EigenSix)(i j:Fin 6)(x:ℝ):ℝ:=x/Real.sqrt (v i*v j)
theorem actual_canonRoot_norm(v:EigenSix)(pos:∀i,0<v i)(i j:Fin 6)(x:ℝ):
    canonRoot v i j x^2=x^2/(v i*v j):=by
  rw [canonRoot,div_pow,Real.sq_sqrt (mul_pos (pos i) (pos j)).le]
theorem actual_vector_mass(v:EigenSix)(pos:∀i,0<v i)
    (i j:Fin 6)(hij:i≠j)(g x f:ℝ):
    gaugeDensity (diagonal v) (plane i j f)= -(canonRoot v i j f)^2/4
    ∧ scalarDensity (diagonal v) (cov g (plane i j x) (diagonal v) 0)=
      -(g^2*(v j-v i)^2)*(canonRoot v i j x)^2/2:=by
  obtain ⟨E,H⟩:=original_vector_pair v (fun i=>(pos i).ne') i j hij g x f
  rw [E,H,actual_canonRoot_norm v pos i j f,actual_canonRoot_norm v pos i j x]
  constructor <;> ring
#print axioms true_diag_quadratic
#print axioms original_vector_pair
#print axioms actual_vector_mass
end AdS5CFT4.Gauge.SO6
