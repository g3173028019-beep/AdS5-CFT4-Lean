import AdS5CFT4.Perturbative.InclusiveBPSRealPhase

/-! # Actual massive W-box Feynman parameter chart and all mixed moments

In the Coulomb branch U(N+1)→U(N)×U(1) the external photons are
massless and the internal W multiplet is massive.
Physical input: arXiv:1508.00554 (5.1)-(5.9). The parameter denominator
m² − s α₂α₄ − t α₁α₃ uses crossed *within-pair* products, unlike
the earlier on-shell planar infrared-regulator shape. Reuse only the
same mathematical simplex chart with the source's different labels. Calculate the literal
weighted cube moments at every nonnegative p,q.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombMassive
open Real Set MeasureTheory Filter
open scoped Topology
open InclusiveBPS (betaDensity beta_mass)
abbrev Cube := ℝ × (ℝ × ℝ)
abbrev ν : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
abbrev cubeMeasure : Measure Cube := ν.prod (ν.prod ν)

def weight (z : Cube) := z.1*(1-z.1)
def U (z : Cube) := (1-z.1)^2*z.2.2*(1-z.2.2)
def V (z : Cube) := z.1^2*z.2.1*(1-z.2.1)

/-- The original source labels order the members of each group opposite
one another around the actual box. -/
def sourceAlpha (z : Cube) : Fin 4 → ℝ :=
  ![z.1*z.2.1,(1-z.1)*z.2.2,z.1*(1-z.2.1),(1-z.1)*(1-z.2.2)]

theorem actual_channels (z : Cube) :
    sourceAlpha z 1 * sourceAlpha z 3=U z ∧
    sourceAlpha z 0 * sourceAlpha z 2=V z := by
  constructor <;> simp [sourceAlpha,U,V] <;> ring

theorem source_simplex (z : Cube) : ∑ i,sourceAlpha z i=1 := by
  rw [Fin.sum_univ_four]
  simp [sourceAlpha] <;>ring

theorem source_open_chart (a : Fin 4 → ℝ) (ha : ∀ i,0<a i) (hs : ∑ i,a i=1) :
    ∃ z : Cube, z.1∈Ioo 0 1 ∧ z.2.1∈Ioo 0 1 ∧ z.2.2∈Ioo 0 1 ∧ sourceAlpha z=a := by
  rw [Fin.sum_univ_four] at hs
  have R : 0<a 0+a 2 := by linarith [ha 0,ha 2]
  have S : 0<a 1+a 3 := by linarith [ha 1,ha 3]
  refine ⟨(a 0+a 2,a 0/(a 0+a 2),a 1/(a 1+a 3)),
    ⟨R,by linarith⟩,⟨div_pos (ha 0) R,(div_lt_one R).mpr (by linarith [ha 2])⟩,
    ⟨div_pos (ha 1) S,(div_lt_one S).mpr (by linarith [ha 3])⟩,?_⟩
  funext i
  fin_cases i <;> simp [sourceAlpha,show 1-(a 0+a 2)=a 1+a 3 by linarith] <;>
    field_simp [R.ne',S.ne'] <;> ring

def chartJacobian (r x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x,r,0;-y,0,1-r;1-x,-r,0]

theorem actual_chart (r x y : ℝ) : (chartJacobian r x y).det= weight (r,x,y) := by
  simp [chartJacobian,Matrix.det_fin_three,weight]
  ring

def natBeta (p q : ℕ) (x : ℝ) := x^p*(1-x)^q

theorem nat_beta_mass (p q : ℕ) :
    (∫ x,natBeta p q x ∂ν)=(p.factorial:ℝ)*q.factorial/(p+q+1).factorial := by
  have H : natBeta p q = betaDensity ((p:ℝ)+1) ((q:ℝ)+1) := by
    funext x
    simp [natBeta,betaDensity,Real.rpow_natCast]
  rw [H,beta_mass (by positivity) (by positivity)]
  rw [show (p:ℝ)+1+(q+1)=((p+q+1:ℕ):ℝ)+1 by push_cast; ring]
  simp only [Real.Gamma_nat_eq_factorial]

theorem weight_factor (z : Cube) (p q : ℕ) :
    weight z*(U z)^p*(V z)^q =
      natBeta (2*q+1) (2*p+1) z.1*(natBeta q q z.2.1*natBeta p p z.2.2) := by
  simp only [weight,U,V,natBeta,mul_pow,pow_add,pow_mul,pow_one]
  ring

theorem cube_moment (p q : ℕ) :
    (∫ z, weight z*(U z)^p*(V z)^q ∂cubeMeasure) =
      ((p.factorial:ℝ)^2*(q.factorial:ℝ)^2) / (2*p+2*q+3).factorial := by
  simp_rw [weight_factor]
  rw [integral_prod_mul (natBeta (2*q+1) (2*p+1)) (fun z : ℝ×ℝ=>natBeta q q z.1*natBeta p p z.2),
    integral_prod_mul (natBeta q q) (natBeta p p),nat_beta_mass,nat_beta_mass,nat_beta_mass]
  have D : q+q+1=2*q+1 := by omega
  have E : p+p+1=2*p+1 := by omega
  rw [show 2*q+1+(2*p+1)+1=2*p+2*q+3 by omega,D,E]
  have h1 : ((2*q+1).factorial:ℝ)≠0 := by positivity
  have h2 : ((2*p+1).factorial:ℝ)≠0 := by positivity
  field_simp <;>ring

#print axioms actual_channels
#print axioms source_open_chart
#print axioms actual_chart
#print axioms cube_moment
end AdS5CFT4.Perturbative.CoulombMassive
