import AdS5CFT4.Perturbative.ThreeBMNFinite

/-! # The three-impurity planar BMN anomalous dimension from the actual roots

The large-charge limit is taken on the genuine contact-scattering roots, not
on putative independent plane waves. The length is L=J+3, and the coupling
held in the coefficient is λ/J², with J the number of Z fields. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThreeMagnon.BMN3
open Filter Complex
open scoped Topology
set_option linter.unusedSimpArgs false

def scaledE (h x : ℂ) := -(x*expRel (h*x))^2*Complex.exp (-(h*x))

theorem remove_energy_zero (h x : ℂ) : epsilon (Complex.exp (h*x))=h^2*scaledE h x := by
  let z:=Complex.exp (h*x)
  have h₁ : h*(x*expRel (h*x))=z-1 := by simpa [mul_assoc,z] using rel_eq (h*x)
  have nz : z≠0:=Complex.exp_ne_zero _
  rw [epsilon,scaledE,Complex.exp_neg]
  change 2-z-z⁻¹=h^2*(-(x*expRel (h*x))^2*z⁻¹)
  apply mul_right_cancel₀ nz
  calc
    (2-z-z⁻¹)*z = -(z-1)^2 := by field_simp;ring
    _ = _ := by rw [←h₁];field_simp <;> ring

def actualCoefficient (n : ℕ) (p : P) : ℂ :=
  ((n+1:ℕ):ℂ)^2*en (root n p.1) (root n p.2) (root n (third p))/(8*(Real.pi:ℂ)^2)

theorem coefficient_formula (n : ℕ) (p : P) :
    actualCoefficient n p=(1-3*step n)^2 *
      (scaledE (step n) p.1+scaledE (step n) p.2+scaledE (step n) (third p))/(8*(Real.pi:ℂ)^2) := by
  have hn : ((n+4:ℕ):ℂ)≠0 := by exact_mod_cast (show n+4≠0 by omega)
  have K : ((n+1:ℕ):ℂ)*step n=1-3*step n := by
    unfold step;field_simp;push_cast;ring
  simp only [actualCoefficient,en,root,remove_energy_zero]
  rw [←K];ring

theorem coefficient_lim {p : P} {f : ℕ→P} (F : Tendsto f atTop (𝓝 p)) :
    Tendsto (fun n=>actualCoefficient n (f n)) atTop
      (𝓝 ((-(p.1)^2-(p.2)^2-(third p)^2)/(8*(Real.pi:ℂ)^2))) := by
  have C : Continuous (fun q : Domain=>(1-3*q.1)^2*
     (scaledE q.1 q.2.1+scaledE q.1 q.2.2+scaledE q.1 (third q.2))/(8*(Real.pi:ℂ)^2)) := by
    have rel : Continuous expRel := continuous_iff_continuousAt.mpr fun z=>(rel_smooth z).continuousAt
    unfold scaledE third;fun_prop (disch:=simp [Real.pi_ne_zero])
  simp_rw [coefficient_formula]
  have g:= C.continuousAt.tendsto.comp (step_lim.prodMk_nhds F)
  simpa [Function.comp_def,scaledE,sub_eq_add_neg] using g

def modePoint (a b : ℤ) : P := (modeX a,modeX b)
theorem third_mode (a b : ℤ) : third (modePoint a b)=modeX (-a-b) := by
  simp [third,modePoint,modeX];ring

theorem distinct_iff (a b : ℤ) : separated (modePoint a b) ↔ a≠b ∧ b≠-a-b ∧ -a-b≠a := by
  unfold separated
  rw [third_mode]
  simp [modePoint,mode_injective.eq_iff]

theorem mode_energy (a b : ℤ) :
    (-(modePoint a b).1^2-(modePoint a b).2^2-(third (modePoint a b))^2)/(8*(Real.pi:ℂ)^2)=
      ((a:ℂ)^2+(b:ℂ)^2+((-a-b:ℤ):ℂ)^2)/2 := by
  rw [third_mode]
  simp only [modePoint,modeX,Int.cast_sub,Int.cast_neg]
  have nz : (Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [nz];ring_nf;simp [Complex.I_sq] <;> ring

/-- Every triple of distinct integral mode numbers with total zero supports
a finite-length periodic Bethe branch. Its true one-loop planar dimension
has coefficient (m₁²+m₂²+m₃²)/2 in units λ′. -/
theorem separated_three_BMN (a b : ℤ) (h : a≠b ∧ b≠-a-b ∧ -a-b≠a) :
    ∃ f : ℕ→P,Tendsto f atTop (𝓝 (modePoint a b)) ∧
      (∀ᶠ n in atTop,solution n (f n)) ∧
      Tendsto (fun n=>actualCoefficient n (f n)) atTop
        (𝓝 (((a:ℂ)^2+(b:ℂ)^2+((-a-b:ℤ):ℂ)^2)/2)) := by
  obtain ⟨f,F,Q⟩:=finite_roots ((distinct_iff a b).mpr h)
    (Complex.exp_int_mul_two_pi_mul_I a) (Complex.exp_int_mul_two_pi_mul_I b)
  exact ⟨f,F,Q,by rw [←mode_energy];exact coefficient_lim F⟩

end AdS5CFT4.Perturbative.ThreeMagnon.BMN3
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.BMN3.separated_three_BMN
