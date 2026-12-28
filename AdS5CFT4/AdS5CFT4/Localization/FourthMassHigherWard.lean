import AdS5CFT4.Localization.FourthMassHigherLimits
/-! # Physical I₄ normalization of the second integrated four-point function
Chester–Pufu arXiv:2003.08412 Eq.(2.16): for F=−log Z, F₄=−48cζ(3)−c² I₄[T].
Thus the selected zero-instanton sphere observable is (W−48cζ(3))/c².
The external integrated Ward equality with the actual CFT correlator
is not proved here; its precise normalization and three coefficients
of the measured localization side are. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.FourthMassHigher
open MassKernel ChiralQuadratic
open AdS5CFT4.SUSY.SphereFourth

def central(N:ℕ):ℝ:=d N/4
def normalized(N:ℕ)(s:ℝ):ℝ:=(W N s-contact N)/(central N)^2
theorem central_pos{N:ℕ}(N2:1<N):0<central N:=by
  have H:(2:ℝ)≤N:=by exact_mod_cast (show 2≤N by omega)
  unfold central d;nlinarith
theorem ward_contact(N:ℕ):contact N=48*central N*moment 3:=by
  unfold contact central d;ring
theorem normalized_two_loop{N:ℕ}(N2:1<N):
    Tendsto (fun s:ℝ↦(normalized N s-c1 N/(central N)^2*coupling N s)/(coupling N s)^2)
        (𝓝[≠] 0) (𝓝 (c2 N/(central N)^2)):=by
  apply ((two_loop (N:=N) (by omega)).div_const ((central N)^2)).congr
  intro s
  unfold normalized
  ring
theorem normalized_three_loop{N:ℕ}(N2:1<N):
    Tendsto (fun s:ℝ↦(normalized N s-c1 N/(central N)^2*coupling N s-
      c2 N/(central N)^2*(coupling N s)^2)/(coupling N s)^3)
        (𝓝[≠] 0) (𝓝 (c3 N/(central N)^2)):=by
  apply ((three_loop (N:=N) (by omega)).div_const ((central N)^2)).congr
  intro s
  unfold normalized
  ring
theorem normalized_coefficients{N:ℕ}(N2:1<N):
    c1 N/(central N)^2= -960*moment 5/d N ∧
    c2 N/(central N)^2=(4200*moment 7+864*(moment 3)^2)/d N ∧
    c3 N/(central N)^2= -(17640*moment 9+7200*moment 3*moment 5)/d N:=by
  have H:0<d N:=by have:=central_pos N2;unfold central at this;linarith
  unfold c1 c2 c3 central
  refine ⟨?_,?_,?_⟩ <;> field_simp [H.ne'] <;> ring
#print axioms normalized_two_loop
#print axioms normalized_three_loop
#print axioms normalized_coefficients
end AdS5CFT4.Localization.FourthMassHigher
