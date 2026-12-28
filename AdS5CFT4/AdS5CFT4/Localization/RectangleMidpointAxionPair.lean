import AdS5CFT4.Localization.RectangleMidpointUpperReality
/-! Actual upper and moving-pole sums have zero imaginary part, and
thus so does every real linear combination of those two exact pieces.
The instanton/anti-instanton phase pair then has only a cosine. -/
noncomputable section
open Complex Real Finset
namespace AdS5CFT4.Localization.RectangleMidpoint
theorem real_combination{N:ℕ}{A:ℝ}(A0:0<A)(B c d:ℝ)(a:Fin N→ℝ)(H:Function.Injective a):
    ((c:ℂ)*complexUpperSum A B a+(d:ℂ)*∑i:Fin N,upperJet A B a i).im=0:=by
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    complexUpper_real A0 B a H,complexJet_real A0 B a H,mul_zero,zero_mul,zero_add]

theorem phase_pair(z:ℂ)(Z:z.im=0)(θ S:ℝ):
    (Complex.exp ((-S:ℝ)+I*(θ:ℂ))*z+
      star (Complex.exp ((-S:ℝ)+I*(θ:ℂ))*z))=
       (2*Real.exp (-S)*Real.cos θ*z.re:ℝ):=by
  have E:(((-S:ℝ):ℂ)+I*(θ:ℂ)).re= -S:=by simp [Complex.mul_re]
  have F:(((-S:ℝ):ℂ)+I*(θ:ℂ)).im=θ:=by simp [Complex.mul_im]
  apply Complex.ext
  · simp only [Complex.ofReal_re,Complex.add_re,Complex.star_def,Complex.conj_re,Complex.mul_re,
      Complex.exp_re,E,F,Z,mul_zero,sub_zero]
    ring
  · simp only [Complex.add_im,Complex.star_def,Complex.conj_im,Complex.ofReal_im];ring

theorem actual_pair_cos{N:ℕ}{A:ℝ}(A0:0<A)(B c d:ℝ)(a:Fin N→ℝ)(H:Function.Injective a)(θ S:ℝ):
    let z:ℂ:=(c:ℂ)*complexUpperSum A B a+(d:ℂ)*∑i:Fin N,upperJet A B a i
    (Complex.exp ((-S:ℝ)+I*(θ:ℂ))*z+
      star (Complex.exp ((-S:ℝ)+I*(θ:ℂ))*z))=
      (2*Real.exp (-S)*Real.cos θ*z.re:ℝ):=by
  dsimp
  exact phase_pair _ (real_combination A0 B c d a H) θ S
#print axioms actual_pair_cos
end AdS5CFT4.Localization.RectangleMidpoint
