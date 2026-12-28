import AdS5CFT4.Protected.MarkedMellinMoment

/-! # Nonconstant Mellin amplitude from the actual AdS₅ covariant derivative vertex
After the same six-Gamma strip as for D_ΔΔΔΔ, marking the derivatives on
boundary legs 3,4 gives (Δ²−4(Δ−1)s) times the zero-derivative amplitude.
The real-strip convention is precisely the one in ContactMellinAmplitude. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open Real MeasureTheory Filter

def pairPolynomial (d s:ℝ) := d^2-4*(d-1)*s

theorem derivative_mellin (b:Strip) :
    (∫ uv:Pair,uv.1^(b.s-1)*uv.2^(b.t-1)*derivativeProfile b.d uv.1 uv.2 ∂pairs)=
    (pairPolynomial b.d b.s*amplitude b.d)*(Gamma b.s^2*Gamma b.t^2*Gamma b.k^2) := by
  let I (uv:Pair):=uv.1^(b.s-1)*uv.2^(b.t-1)*profile b.d uv.1 uv.2
  let J (uv:Pair):=uv.1^(b.s-1)*uv.2^(b.t-1)*firstProfile b.d uv.1 uv.2
  have hi : Integrable I pairs := (rectangular_weights b).integral_prod_right.congr
    (Eventually.of_forall (fun uv=>(weight_read b uv).symm))
  have hj : Integrable J pairs := (tilted_integrable b).integral_prod_right.congr
    (Eventually.of_forall (fun uv=>(first_read b uv).symm))
  have eq (uv:Pair) : uv.1^(b.s-1)*uv.2^(b.t-1)*derivativeProfile b.d uv.1 uv.2=
      (amplitude b.d*Gamma (2*b.d))*(b.d^2*I uv-4*b.d*(2*b.d-2)*J uv) := by unfold I J derivativeProfile;ring
  simp_rw [eq];rw [integral_const_mul,integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
  change _*(_*transform b-_*firstTransform b)=_
  rw [first_mellin,real_mellin,pairPolynomial]
  have hd:=b.hd.ne'
  have g:Gamma (2*b.d)≠0:=(Gamma_pos_of_pos (show 0<2*b.d by linarith [b.hd])).ne'
  field_simp [hd,g] <;> ring

/-- Summing the three possible partner channels gives −m²L², consistent
with integration by parts for the on-shell scalar eigenmode. -/
theorem channel_polynomial_sum (b:Strip) :
    pairPolynomial b.d b.s+pairPolynomial b.d b.t+pairPolynomial b.d b.k=b.d*(4-b.d) := by
  unfold pairPolynomial Strip.k;ring

theorem bf_amplitude (s:ℝ) :
    pairPolynomial 2 s*amplitude 2=(4-4*s)*(π^2/2) := by
  unfold pairPolynomial amplitude;norm_num [Real.Gamma_two] <;> ring

end AdS5CFT4.Protected.Witten.Contact.Four.Mellin
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.Mellin.derivative_mellin
