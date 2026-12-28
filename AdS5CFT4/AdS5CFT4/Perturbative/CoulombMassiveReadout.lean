import AdS5CFT4.Perturbative.CoulombMassiveCrossing
import AdS5CFT4.Perturbative.CoulombWCharge

/-! # Physical Abelian four-photon one-loop low-momentum coefficients

In arXiv:1508.00554 (5.1)-(5.4), the common on-shell SUSY/helicity
numerator is [12]²<34>² in the (--++) component conventions up to
orientation. Our amplitude is its scalar coefficient in that
normalization. The physical W-multiplet integral numerator and the
relative normalization g⁴ of the three boxes are the loop inputs.
The N charged-pair color factor is independently measured.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombMassive
open Real Filter
open scoped Topology BigOperators

def amplitude (N : ℕ) (g m s t u : ℝ) :=
  g^4*(N:ℝ)/(4*π)^2*fullBox (m^2) s t u

theorem finite_W_multiplicity (N : ℕ) (g m s t u : ℝ) :
    amplitude N g m s t u =
      g^4*((1/2:ℝ)*(∑ i : Fin (N+1),∑ j : Fin (N+1),(charge N i-charge N j)^4))/
        (4*π)^2 * fullBox (m^2) s t u := by rw [physical_W_pairs]; rfl

theorem physical_D4F4 (N : ℕ) (g : ℝ) {m s t u : ℝ} (hm : 0<m) (h : s+t+u=0) :
    Tendsto (fun k=>(amplitude N g m (k*s) (k*t) (k*u)-
      g^4*(N:ℝ)/(2*(4*π)^2*m^4))/k^2) punct
      (𝓝 (g^4*(N:ℝ)*(s^2+t^2+u^2)/(240*(4*π)^2*m^8))) := by
  have T := (crossing_quadratic_lim (M:=m^2) (sq_pos_of_pos hm) h).const_mul
    (g^4*(N:ℝ)/(4*π)^2)
  rw [show g^4*(N:ℝ)/(4*π)^2*quad (m^2) s t u =
      g^4*(N:ℝ)*(s^2+t^2+u^2)/(240*(4*π)^2*m^8) by unfold quad;field_simp [hm.ne',Real.pi_ne_zero] <;>ring] at T
  have E : g^4*(N:ℝ)/(4*π)^2*(1/(2*(m^2)^2))=
      g^4*(N:ℝ)/(2*(4*π)^2*m^4) := by
    field_simp [hm.ne',Real.pi_ne_zero] <;>ring
  apply T.congr'
  exact Eventually.of_forall (fun k=>by
    dsimp only
    unfold amplitude
    rw [←E]
    ring)

theorem physical_no_D2F4 (N : ℕ) (g : ℝ) {m s t u : ℝ} (hm : 0<m) (h : s+t+u=0) :
    Tendsto (fun k=>(amplitude N g m (k*s) (k*t) (k*u)-
      g^4*(N:ℝ)/(2*(4*π)^2*m^4))/k) punct (𝓝 0) := by
  have T := (no_D2F4 (M:=m^2) (sq_pos_of_pos hm) h).const_mul
    (g^4*(N:ℝ)/(4*π)^2)
  simp only [mul_zero] at T
  have E : g^4*(N:ℝ)/(4*π)^2*(1/(2*(m^2)^2))=
      g^4*(N:ℝ)/(2*(4*π)^2*m^4) := by
    field_simp [hm.ne',Real.pi_ne_zero] <;>ring
  apply T.congr'
  exact Eventually.of_forall (fun k=>by dsimp only; unfold amplitude;rw [←E];ring)

#print axioms physical_D4F4
#print axioms physical_no_D2F4
end AdS5CFT4.Perturbative.CoulombMassive
