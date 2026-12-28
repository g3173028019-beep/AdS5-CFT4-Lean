import AdS5CFT4.Gauge.GaugeDressingScalar
import AdS5CFT4.Gauge.GaugeDressingLine

/-! Canonical symplectic convention {A_a,PiE^b}=δ_a^b and
{φ_j,π_k}=δ_jk at the equal-time slice (in field theory read in
smooth smeared functional sense). Compute the true first jets of
the Gauss generator with respect to independent phase-space fibers,
rather than assuming its action on the scalar. The spatial derivative
and actual finite-surface terms are treated in the next leaf. -/
noncomputable section
namespace AdS5CFT4.Gauge.Dressing
open Complex Real

def generator (PiE grad:Vec)(q Λ φ1 φ2 p1 p2:ℝ):ℝ:=
  (∑i:Spatial,PiE i*grad i)+Λ*charge q φ1 φ2 p1 p2

theorem momentum_jet (PiE J grad:Vec)(q Λ φ1 φ2 p1 p2:ℝ):
    HasDerivAt (fun ε:ℝ=>generator (fun i=>PiE i+ε*J i) grad q Λ φ1 φ2 p1 p2)
      (∑i:Spatial,J i*grad i) 0:=by
  have H(ε:ℝ):generator (fun i=>PiE i+ε*J i) grad q Λ φ1 φ2 p1 p2=
      generator PiE grad q Λ φ1 φ2 p1 p2+ε*∑i:Spatial,J i*grad i:=by
    simp [generator,Fin.sum_univ_four]
    ring
  simp_rw [H]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (∑i:Spatial,J i*grad i)).const_add (generator PiE grad q Λ φ1 φ2 p1 p2))

theorem scalar_momentum_jet (PiE grad:Vec)(q Λ φ1 φ2 p1 p2 h1 h2:ℝ):
    HasDerivAt (fun ε:ℝ=>generator PiE grad q Λ φ1 φ2 (p1+ε*h1) (p2+ε*h2))
      ((-q*Λ*φ2)*h1+(q*Λ*φ1)*h2) 0:=by
  have H(ε:ℝ):generator PiE grad q Λ φ1 φ2 (p1+ε*h1) (p2+ε*h2)=
      generator PiE grad q Λ φ1 φ2 p1 p2+ε*((-q*Λ*φ2)*h1+(q*Λ*φ1)*h2):=by
    unfold generator charge
    ring
  simp_rw [H]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ((-q*Λ*φ2)*h1+(q*Λ*φ1)*h2)).const_add (generator PiE grad q Λ φ1 φ2 p1 p2))

theorem scalar_field_jet (PiE grad:Vec)(q Λ φ1 φ2 p1 p2 h1 h2:ℝ):
    HasDerivAt (fun ε:ℝ=>generator PiE grad q Λ (φ1+ε*h1) (φ2+ε*h2) p1 p2)
      ((q*Λ*p2)*h1+(-q*Λ*p1)*h2) 0:=by
  have H(ε:ℝ):generator PiE grad q Λ (φ1+ε*h1) (φ2+ε*h2) p1 p2=
      generator PiE grad q Λ φ1 φ2 p1 p2+ε*((q*Λ*p2)*h1+(-q*Λ*p1)*h2):=by
    unfold generator charge
    ring
  simp_rw [H]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ((q*Λ*p2)*h1+(-q*Λ*p1)*h2)).const_add (generator PiE grad q Λ φ1 φ2 p1 p2))

theorem actual_generator_hamiltonian_rotation (q Λ φ1 φ2:ℝ):
    I*(q*Λ:ℝ)*((φ1:ℂ)+I*(φ2:ℝ))=
      ((-q*Λ*φ2:ℝ):ℂ)+I*(q*Λ*φ1:ℝ):=by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem true_generator_dressed_ward {q b z:ℝ}{A Λ:ℝ→ℝ}
    (hA:IntervalIntegrable A MeasureTheory.volume b z)
    (hΛ:∀s∈Set.uIcc b z,DifferentiableAt ℝ Λ s)
    (hD:IntervalIntegrable (deriv Λ) MeasureTheory.volume b z)(ψ:ℂ):
    HasDerivAt (fun ε:ℝ=>dressed q b z (fun s=>A s+ε*deriv Λ s)
        (rotation q (ε*Λ z)*ψ))
      (I*(q*Λ b:ℝ)*dressed q b z A ψ) 0:=by
  have H(ε:ℝ):dressed q b z (fun s=>A s+ε*deriv Λ s) (rotation q (ε*Λ z)*ψ)=
      rotation q (ε*Λ b)*dressed q b z A ψ:=by
    have D(s:ℝ)(hs:s∈Set.uIcc b z):deriv (fun s=>ε*Λ s) s=ε*deriv Λ s:=
      (((hΛ s hs).hasDerivAt).const_mul ε).deriv
    have I0:IntervalIntegrable (deriv (fun s=>ε*Λ s)) MeasureTheory.volume b z:=by
      apply (hD.const_mul ε).congr
      exact fun s hs=> (D s (Set.uIoc_subset_uIcc hs)).symm
    have G:=actual_finite_gauge hA (q:=q) (Λ:=fun s=>ε*Λ s)
      (fun s hs=>((hΛ s hs).const_mul ε)) I0 ψ
    unfold dressed at G ⊢
    have E:line b z (fun s=>A s+ε*deriv Λ s)=line b z (fun s=>A s+deriv (fun s=>ε*Λ s) s):=by
      unfold line
      apply intervalIntegral.integral_congr
      intro s hs
      change A s+ε*deriv Λ s=A s+deriv (fun s=>ε*Λ s) s
      rw [D s hs]
    rw [E]
    exact G
  simp_rw [H]
  exact (phase_jet q (Λ b)).mul_const _

#print axioms momentum_jet
#print axioms scalar_momentum_jet
#print axioms scalar_field_jet
#print axioms true_generator_dressed_ward
end AdS5CFT4.Gauge.Dressing
