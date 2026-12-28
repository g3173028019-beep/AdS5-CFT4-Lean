import AdS5CFT4.Protected.HKLLPoincarePlane

/-! The actual compact smearing, not merely a formal Bessel model,
equals the normalizable Bessel series under plane polarization.
Spacelike q² and the analytic continuation are kept in the same
entire function of q², without an implicit branch choice. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open Real Complex
def besselCoefficient(d q:ℝ)(m:ℕ):ℂ:=
    (Real.Gamma (d-1):ℂ)*(-(q:ℂ)/4)^m/
      ((m.factorial:ℂ)*(Real.Gamma (d-1+(m:ℝ)):ℂ))
lemma normalized_moment(d:ℝ)(hd:3<d)(ω p₁ p₂ p₃:ℝ)(m:ℕ):
    normalizer d*rawM d (plane ω p₁ p₂ p₃) (2*m)/((2*m).factorial:ℂ)=
      besselCoefficient d (qSquare ω p₁ p₂ p₃) m:=by
  rw [rawM,compact_even d hd,plane_B,normalizer,besselCoefficient,div_pow]
  have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have A:(Real.Gamma (d-3):ℂ)≠0:=by exact_mod_cast (Real.Gamma_pos_of_pos (by linarith:0<d-3)).ne'
  have G:(Real.Gamma (d-1+(m:ℝ)):ℂ)≠0:=by exact_mod_cast
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α:=ℝ) m]:0<d-1+(m:ℝ))).ne'
  have F:((2*m).factorial:ℂ)≠0:=by positivity
  field_simp [P,A,G,F]
theorem actual_bessel_expansion(d:ℝ)(hd:3<d)(ω p₁ p₂ p₃ z:ℝ):
    HasSum (fun m:ℕ=> (z^d:ℝ)*besselCoefficient d (qSquare ω p₁ p₂ p₃) m*((z:ℂ)^2)^m)
      (smear d (plane ω p₁ p₂ p₃) z):=by
  let v:=plane ω p₁ p₂ p₃
  let f(n:ℕ):ℂ:=(z:ℂ)^n/(n.factorial:ℂ)*rawM d v n
  have H:HasSum f (waveDef d v 0 (z:ℂ)):=by simpa [f] using actual_exponential_series d hd v (z:ℂ) 0
  have O(n:ℕ):f (2*n+1)=0:=by unfold f;rw [rawM,compact_odd d hd,mul_zero]
  have HE:Summable (fun n=>f (2*n)):=H.summable.comp_injective (by intro a b h;omega)
  have HO:HasSum (fun n=>f (2*n+1)) 0:=by simp_rw [O];exact hasSum_zero
  have E:HasSum (fun n=>f (2*n)) (waveDef d v 0 (z:ℂ)):=by
    have J:=HE.hasSum.even_add_odd HO
    rw [add_zero] at J
    simpa only [J.unique H] using HE.hasSum
  have K:=E.mul_left (normalizer d*(z^d:ℝ))
  have T(m:ℕ):normalizer d*(z^d:ℝ)*f (2*m)=
      (z^d:ℝ)*besselCoefficient d (qSquare ω p₁ p₂ p₃) m*((z:ℂ)^2)^m:=by
    unfold f
    rw [pow_mul,←normalized_moment d hd ω p₁ p₂ p₃ m]
    ring
  simpa only [T,smear,v,mul_assoc] using K
#print axioms actual_bessel_expansion
end AdS5CFT4.Protected.HKLL
