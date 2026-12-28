import AdS5CFT4.SUSY.MarginalSpectralCurvature
import AdS5CFT4.SUSY.MarginalSphereMatrix

/-! Selected primary packet, physical marginal coefficient.
The true first derivative of the cylinder Hamiltonian is
assumed to be minus the integrated raw insertion (the
Euclidean -∂S convention, using unit radius). The frame is
a fixed measured orthonormal local identification. H2 is
its actual direct second derivative including contact/
connection contributions. The packet is assumed closed
under the selected differentiable matrix problem; omitted
states and regulator removal are not controlled here. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpectral
open Real Complex Finset
variable {I:Type*}[Fintype I][DecidableEq I]

theorem physical_first_FH(P:SpectralPath I){a:I}{E:I→ℝ}(F:InitialFrame P a E)
    (C:I→I→ℂ)(read:∀ i j,P.H1 0 i j= -cylinderTransition (C i j)):
    P.e1 0=-(2*π^2:ℝ) • C a a:=by
  rw [first_FH P F,read,actual_cylinder_read]
  simp

lemma normSq_cylinder(C:ℂ):
    Complex.normSq (-cylinderTransition C)=4*π^4*Complex.normSq C:=by
  rw [Complex.normSq_neg,actual_cylinder_read]
  change Complex.normSq ((↑(2*π^2:ℝ):ℂ)*C)=_
  rw [Complex.normSq_mul,Complex.normSq_ofReal]
  ring

theorem physical_curvature_complex(P:SpectralPath I){a:I}{E:I→ℝ}(F:InitialFrame P a E)
    (C:I→I→ℂ)(read:∀ i j,P.H1 0 i j= -cylinderTransition (C i j)):
    P.e2=P.H2 a a+((8*π^4*∑j∈univ.erase a,Complex.normSq (C j a)/(E a-E j)):ℝ):=by
  rw [actual_second_FH P F]
  simp_rw [read,normSq_cylinder]
  push_cast
  have K(j:I):(4*(π:ℂ)^4)*(Complex.normSq (C j a):ℂ)/((E a:ℂ)-(E j:ℂ))=
    (4*π^4)*((Complex.normSq (C j a):ℂ)/((E a:ℂ)-(E j:ℂ))):=by ring
  simp_rw [K,←mul_sum]
  ring

theorem physical_second_FH(P:SpectralPath I){a:I}{E:I→ℝ}(F:InitialFrame P a E)
    (C:I→I→ℂ)(read:∀ i j,P.H1 0 i j= -cylinderTransition (C i j)):
    P.e2.re=(P.H2 a a).re+8*π^4*∑j∈univ.erase a,Complex.normSq (C j a)/(E a-E j):=by
  rw [physical_curvature_complex P F C read]
  simp only [Complex.add_re,Complex.ofReal_re]

/-- The spectral transition contribution for the lowest
isolated state has definite nonpositive sign. The total
curvature has no such unconditional sign, because the
true direct/marginal contact term remains. -/
theorem lowest_transition_nonpos(P:SpectralPath I){a:I}{E:I→ℝ}(F:InitialFrame P a E)
    (C:I→I→ℂ)(read:∀ i j,P.H1 0 i j= -cylinderTransition (C i j))
    (lo:∀ j≠a,E a<E j):P.e2.re≤(P.H2 a a).re:=by
  rw [physical_second_FH P F C read]
  have S:(∑j∈univ.erase a,Complex.normSq (C j a)/(E a-E j))≤0:=by
    apply sum_nonpos
    intro j hj
    exact div_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _)
      (sub_nonpos.mpr (lo j (mem_erase.mp hj).1).le)
  linarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ)≤8*π^4 by positivity) S]

#print axioms physical_first_FH
#print axioms physical_second_FH
#print axioms lowest_transition_nonpos
end AdS5CFT4.SUSY.MarginalSpectral
