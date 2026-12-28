import AdS5CFT4.Perturbative.AdjointReggeComplexAngle

/-! Restore both complex Fourier–Mellin phases of the original
source kernel. Radial parity of the literal profile eliminates the
sine term after actual absolute L1 has been proved for every integer
angular harmonic, including the spectrum's possible zeros. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointRegge
open Real Complex MeasureTheory Filter

def complexMellin(n:ℤ)(ν:ℝ):ℂ:=
    ∫x:ℝ,complexAngle n x*Complex.exp ((((2*ν*x:ℝ):ℂ))*I)

theorem angleRead_abs(n:ℤ):angleRead n=angleRead (n.natAbs:ℤ):=by
  funext x;unfold angleRead;simp_rw [cw_abs n]

theorem angleRead_even(n:ℤ)(x:ℝ):angleRead n (-x)=angleRead n x:=by
  by_cases X:x=0
  · simp [X]
  · unfold angleRead profile
    simp_rw [actual_literal_fold (neg_ne_zero.mpr X),abs_neg,actual_literal_fold X]

theorem angleRead_L1(n:ℤ):Integrable (angleRead n):=by
  rw [angleRead_abs n]
  cases h:n.natAbs with
  | zero=>
    have E:originalZero 0=angleRead 0:=by
      funext x;unfold originalZero angleRead profile cw;simp
    exact E ▸ (actual_original_transform 0).1
  | succ k=>
    have E:originalMode k 0=angleRead ((k+1:ℕ):ℤ):=by
      funext x;unfold originalMode angleRead profile;simp
    exact E ▸ actual_nonzero_L1 k 0

theorem actual_complexMellin(n:ℤ)(ν:ℝ):
    complexMellin n ν=(((∫x:ℝ,angleRead n x*Real.cos (2*ν*x)):ℝ):ℂ):=by
  let f:ℝ→ℂ:=fun x=>(angleRead n x:ℂ)*Complex.exp (((2*ν*x:ℝ):ℂ)*I)
  have A:=angleRead_L1 n
  have H:Integrable f:=by
    apply A.norm.mono'
    · unfold f
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable A.aestronglyMeasurable).mul
        ((show Continuous (fun x:ℝ=>Complex.exp (((2*ν*x:ℝ):ℂ)*I)) by fun_prop).aestronglyMeasurable)
    · apply ae_of_all;intro x
      unfold f
      rw [norm_mul,Complex.norm_real,Complex.norm_exp_ofReal_mul_I,mul_one]
  have E:(fun x=>complexAngle n x*Complex.exp (((2*ν*x:ℝ):ℂ)*I))=ᵐ[volume]f:=by
    filter_upwards [Measure.ae_ne (volume:Measure ℝ) (0:ℝ)] with x X
    unfold f;rw [actual_complexAngle X]
  unfold complexMellin
  rw [integral_congr_ae E]
  have R(x:ℝ):(f x).re=angleRead n x*Real.cos (2*ν*x):=by
    unfold f
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re]
    ring
  have M(x:ℝ):(f x).im=angleRead n x*Real.sin (2*ν*x):=by
    unfold f
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_im]
    ring
  have O:(fun x:ℝ=>angleRead n (-x)*Real.sin (2*ν*(-x)))=fun x=> -(angleRead n x*Real.sin (2*ν*x)):=by
    funext x;rw [angleRead_even,mul_neg,Real.sin_neg,mul_neg]
  have Z:=integral_neg_eq_self (fun x:ℝ=>angleRead n x*Real.sin (2*ν*x)) volume
  rw [O,integral_neg] at Z
  have Y:(∫x:ℝ,angleRead n x*Real.sin (2*ν*x))=0:=by linarith
  have R₁:(∫x,(f x).re)=(∫x,f x).re:=integral_re H
  have M₁:(∫x,(f x).im)=(∫x,f x).im:=integral_im H
  simp_rw [R] at R₁
  simp_rw [M] at M₁
  apply Complex.ext
  · rw [←R₁,Complex.ofReal_re]
  · rw [←M₁,Complex.ofReal_im,Y]

theorem actual_complex_zero(ν:ℝ):complexMellin 0 ν=(spectrumZero ν:ℂ):=by
  rw [actual_complexMellin]
  have E:(fun x=>angleRead 0 x*Real.cos (2*ν*x))=originalZero ν:=by
    funext x;unfold angleRead profile cw originalZero;simp
  rw [E,(actual_original_transform ν).2]

theorem actual_complex_nonzero(k:ℕ)(ν:ℝ):
    complexMellin ((k+1:ℕ):ℤ) ν=(signK k*eigenEuler k (2*ν)/(ν^2+freq k^2/4):ℝ):=by
  rw [actual_complexMellin]
  have E:(fun x=>angleRead ((k+1:ℕ):ℤ) x*Real.cos (2*ν*x))=originalMode k (2*ν):=by
    funext x;unfold angleRead profile originalMode;push_cast;rfl
  rw [E,actual_source_nonzero]

theorem actual_signed_complex(n:ℤ)(ν:ℝ):complexMellin n ν=complexMellin (n.natAbs:ℤ) ν:=by
  rw [actual_complexMellin,actual_complexMellin,angleRead_abs n]

#print axioms actual_complex_zero
#print axioms actual_complex_nonzero
#print axioms actual_signed_complex
end AdS5CFT4.Perturbative.AdjointRegge
