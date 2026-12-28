import AdS5CFT4.Perturbative.SphereFactorizedResidue

/-! Include the physical reduced four-graviton scalar prefactor
1/[π(a+b)^2] so the massive closed-string tower's residue has
one fewer factor in its polynomial square. This is the pole
of the analytically continued amplitude, not the divergent
ordinary integral at a=-n. The omitted kinematic tensor
carries the physical polarization and spin content. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Sphere
open Complex Filter Finset Set
open scoped Topology

def reducedContinuation(a b:ℂ):ℂ:=gammaContinuation a b/((Real.pi:ℂ)*(a+b)^2)

theorem reduced_pole(n:ℕ)(b:ℝ)(hb:0<b)(hB:b<1):
    Tendsto (fun w:ℂ=>w*reducedContinuation (w-n) b) (𝓝[≠] 0)
      (𝓝 ((diskPolynomial n b/(n.factorial:ℂ))^2/((b:ℂ)-n)^2)):=by
  have L:=genuine_factorized_pole n b hb hB
  have D:Tendsto (fun w:ℂ=>(Real.pi:ℂ)*(w-n+b)^2) (𝓝[≠] 0)
      (𝓝 ((Real.pi:ℂ)*((b:ℂ)-n)^2)):=by
    have T:=cont_shift (fun w:ℂ=>(Real.pi:ℂ)*(w-n+b)^2) (by fun_prop)
    rw [show (0:ℂ)-n+b=(b:ℂ)-n by ring] at T
    exact T
  have B:(b:ℂ)-n≠0:=by simpa using noninteger_shift b hb hB n 0
  have P:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have J:=L.div D (mul_ne_zero P (pow_ne_zero 2 B))
  have E:((Real.pi:ℂ)*(diskPolynomial n b/(n.factorial:ℂ))^2)/
      ((Real.pi:ℂ)*((b:ℂ)-n)^2)=(diskPolynomial n b/(n.factorial:ℂ))^2/((b:ℂ)-n)^2:=by
    field_simp [P,B]
  rw [E] at J
  refine J.congr' (Eventually.of_forall (fun w=>?_))
  change (w*gammaContinuation (w-n) b)/((Real.pi:ℂ)*(w-n+b)^2)=
    w*(gammaContinuation (w-n) b/((Real.pi:ℂ)*(w-n+b)^2))
  exact mul_div_assoc _ _ _

theorem massless_pole(b:ℝ)(hb:0<b)(hB:b<1):
    Tendsto (fun w:ℂ=>w*reducedContinuation w b) (𝓝[≠] 0) (𝓝 (1/(b:ℂ)^2)):=by
  simpa [diskPolynomial] using reduced_pole 0 b hb hB

theorem massive_pole(n:ℕ)(b:ℝ)(hb:0<b)(hB:b<1):
    Tendsto (fun w:ℂ=>w*reducedContinuation (w-(n+1:ℕ)) b) (𝓝[≠] 0)
      (𝓝 ((diskPolynomial n b/((n+1).factorial:ℂ))^2)):=by
  have T:=reduced_pole (n+1) b hb hB
  have B:(b:ℂ)-(n+1:ℕ)≠0:=by simpa using noninteger_shift b hb hB (n+1) 0
  have E:(diskPolynomial (n+1) b/((n+1).factorial:ℂ))^2/((b:ℂ)-(n+1:ℕ))^2=
      (diskPolynomial n b/((n+1).factorial:ℂ))^2:=by
    rw [diskPolynomial_succ]
    field_simp [B]
  rw [E] at T
  exact T
#print axioms massless_pole
#print axioms massive_pole
end AdS5CFT4.Perturbative.Sphere
