import AdS5CFT4.Moduli.LLMSqueezedSchrDilation
import AdS5CFT4.Moduli.LLMEllipseMoments
/-! A selected nonradial half-BPS moment dictionary: the finite
occupied projector on squeezed Schrödinger oscillator levels 0..N−1
has the same quadratic readout as the classical uniform black ellipse.
The standard free-fermion occupation rule is the physical input.
Equality of all pointwise symbols, or of interacting quantum geometry,
is not asserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Squeezed
open MeasureTheory Real Finset
open AdS5CFT4.Moduli.LLM.Ellipse

def filledQ(N:ℕ)(k:ℝ):ℝ:=∑n∈range N,dilatedQ k n
def filledP(N:ℕ)(k:ℝ):ℝ:=∑n∈range N,dilatedP k n

theorem filled_weight(N:ℕ):(∑n∈range N,((n:ℝ)+1/2))=(N:ℝ)^2/2:=by
  induction N with
  | zero=>simp
  | succ N IH=>rw [sum_range_succ,IH,Nat.cast_succ];ring

theorem occupied_moments(N:ℕ){k:ℝ}(kp:0<k):
    filledQ N k=k^2*(N:ℝ)^2/2 ∧ filledP N k=k⁻¹^2*(N:ℝ)^2/2:=by
  unfold filledQ filledP
  simp_rw [(true_dilation_moments kp _).1,(true_dilation_moments kp _).2,←mul_sum,filled_weight]
  constructor <;>ring

theorem black_ellipse_dictionary(N:ℕ){k:ℝ}(kp:0<k):
    phaseMoment N k (fun _=>1)=N ∧
    phaseMoment N k (fun z=>z.re^2)=filledQ N k ∧
    phaseMoment N k (fun z=>z.im^2)=filledP N k:=by
  exact ⟨ellipse_mass N kp,(ellipse_re_moment N kp).trans (occupied_moments N kp).1.symm,
    (ellipse_im_moment N kp).trans (occupied_moments N kp).2.symm⟩

def excitation(N:ℕ)(k:ℝ):ℝ:=(filledQ N k+filledP N k)/2-(N:ℝ)^2/2
def quadrupole(N:ℕ)(k:ℝ):ℝ:=filledQ N k-filledP N k

theorem selected_energy(N:ℕ){k:ℝ}(kp:0<k):
    excitation N k=(N:ℝ)^2/4*(k-k⁻¹)^2 ∧
    quadrupole N k=(N:ℝ)^2/2*(k^2-k⁻¹^2):=by
  unfold excitation quadrupole
  rw [(occupied_moments N kp).1,(occupied_moments N kp).2]
  constructor <;>field_simp [kp.ne'] <;>ring

theorem selected_excitation_nonneg (N:ℕ){k:ℝ}(kp:0<k):0≤excitation N k:=by
  rw [(selected_energy N kp).1]
  positivity

theorem selected_excitation_zero (N:ℕ)(Np:0<N){k:ℝ}(kp:0<k):
    excitation N k=0 ↔ k=1:=by
  rw [(selected_energy N kp).1,mul_eq_zero]
  have E:(N:ℝ)^2/4≠0:=by positivity
  simp only [E,false_or,pow_eq_zero_iff (by decide:2≠0),sub_eq_zero]
  constructor
  · intro h
    have F:k^2=1:=by field_simp [kp.ne'] at h; nlinarith
    nlinarith
  · intro h;rw [h,inv_one]

#print axioms black_ellipse_dictionary
#print axioms selected_energy
#print axioms selected_excitation_zero
end AdS5CFT4.Moduli.LLM.Squeezed
