import AdS5CFT4.Localization.DyonicSchwingerFourier
import AdS5CFT4.Localization.CommutingEquatorWeight
/-! Actual normalized Haar axion Fourier projection of the new
Schwinger lift. The full Fourier series is absolutely summable before
the projection. Genuine character orthogonality selects n k=ℓ;
for ℓ≠0 this support is a finite set of signed divisor pairs. -/
noncomputable section
open Real Complex MeasureTheory Finset UpperHalfPlane
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.DyonicSchwinger
open CommutingEquatorWeight
open IIBR4Lattice

def amplitude(y t1 t2 t3:ℝ)(p:Pair):ℝ:=electricPref y t1 t2 t3 p.1*fourierWeight y t2 p.2
def axionTheta(y t1 t2 t3:ℝ)(u:C):ℂ:=
  ((Real.sqrt (t2/y):ℂ)⁻¹)*∑'p:Pair,(amplitude y t1 t2 t3 p:ℂ)*F (p.1*p.2) u

theorem phase_circle(x:ℝ)(n k:ℤ):phase x n k=F (n*k) (x:C):=by
  unfold phase F
  rw [AddCircle.fourier_coe_apply]
  push_cast;ring_nf

theorem actual_axion {y t1 t2 t3:ℝ}(Y:0<y)(T:0<t2)(U:0 ≤ t3)(A:0 ≤ t1)(x:ℝ):
    axionTheta y t1 t2 t3 (x:C)=(theta 1 (point x y Y) t1 t2 t3:ℂ):=by
  rw [actual_electric_fourier Y T U A x]
  unfold axionTheta mode amplitude
  simp_rw [phase_circle,Complex.ofReal_mul]

def projected(y t1 t2 t3:ℝ)(ℓ:ℤ)(p:Pair)(u:C):ℂ:=
  (amplitude y t1 t2 t3 p:ℂ)*F (p.1*p.2-ℓ) u
def axionCoeff(y t1 t2 t3:ℝ)(ℓ:ℤ):ℂ:=
  ∫u:C,axionTheta y t1 t2 t3 u*conj (F ℓ u) ∂μ

theorem projected_norm(y t1 t2 t3:ℝ)(ℓ:ℤ)(p:Pair)(u:C):
    ‖projected y t1 t2 t3 ℓ p u‖=amplitude y t1 t2 t3 p:=by
  unfold projected
  have S:‖F (p.1*p.2-ℓ) u‖=1:=Circle.norm_coe _
  rw [norm_mul,S,mul_one,Complex.norm_real,Real.norm_of_nonneg]
  unfold amplitude fourierWeight
  exact mul_nonneg (pref_nonnegative _ _ _ _ _) (exp_pos _).le

theorem projected_i(y t1 t2 t3:ℝ)(ℓ:ℤ)(p:Pair):
    Integrable (projected y t1 t2 t3 ℓ p) μ:=by
  have H:Continuous (projected y t1 t2 t3 ℓ p):=continuous_const.mul (Fcont _)
  exact H.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem projected_sum {y t1 t2 t3:ℝ}(Y:0<y)(T:0<t2)(U:0 ≤ t3)(A:0 ≤ t1)(ℓ:ℤ):
    Summable (fun p:Pair↦∫u:C,‖projected y t1 t2 t3 ℓ p u‖ ∂μ):=by
  have E(p:Pair):(∫u:C,‖projected y t1 t2 t3 ℓ p u‖ ∂μ)=amplitude y t1 t2 t3 p:=by
    simp_rw [projected_norm]
    simp
  simp_rw [E]
  exact mode_norm_sum Y T U A

theorem actual_projection {y t1 t2 t3:ℝ}(Y:0<y)(T:0<t2)(U:0 ≤ t3)(A:0 ≤ t1)(ℓ:ℤ):
    axionCoeff y t1 t2 t3 ℓ=((Real.sqrt (t2/y):ℂ)⁻¹)*
      ∑'p:Pair,if p.1*p.2=ℓ then (amplitude y t1 t2 t3 p:ℂ) else 0:=by
  unfold axionCoeff
  have E(u:C):axionTheta y t1 t2 t3 u*conj (F ℓ u)=
      ((Real.sqrt (t2/y):ℂ)⁻¹)*∑'p:Pair,projected y t1 t2 t3 ℓ p u:=by
    unfold axionTheta
    rw [mul_assoc,←tsum_mul_right]
    congr 1
    apply tsum_congr;intro p
    unfold projected
    rw [mul_assoc,characters_mul_conj]
  simp_rw [E]
  rw [integral_const_mul,←integral_tsum_of_summable_integral_norm (projected_i _ _ _ _ ℓ) (projected_sum Y T U A ℓ)]
  congr 1
  apply tsum_congr;intro p
  unfold projected
  rw [integral_const_mul,character_integral]
  simp only [sub_eq_zero]
  by_cases J:p.1*p.2=ℓ <;>simp [J]

def divisorBox(ℓ:ℤ):Finset Pair:=Finset.Icc (-|ℓ|)  |ℓ| ×ˢ Finset.Icc (-|ℓ|)  |ℓ|
theorem divisor_support{ℓ:ℤ}(L:ℓ≠0){p:Pair}(H:p.1*p.2=ℓ):p∈divisorBox ℓ:=by
  have N:p.1≠0:=by intro Z;rw [Z,zero_mul] at H;exact L H.symm
  have M:p.2≠0:=by intro Z;rw [Z,mul_zero] at H;exact L H.symm
  have E:|p.1| * |p.2| = |ℓ| :=by rw [←abs_mul,H]
  have P:|p.1|  ≤  |ℓ|:=by
    have J:=mul_le_mul_of_nonneg_left (Int.one_le_abs M) (abs_nonneg p.1)
    simpa [E] using J
  have Q:|p.2|  ≤  |ℓ|:=by
    have J:=mul_le_mul_of_nonneg_right (Int.one_le_abs N) (abs_nonneg p.2)
    simpa [E] using J
  simp only [divisorBox,mem_product,mem_Icc]
  exact ⟨abs_le.mp P,abs_le.mp Q⟩

theorem finite_divisor_projection {y t1 t2 t3:ℝ}(Y:0<y)(T:0<t2)(U:0 ≤ t3)(A:0 ≤ t1)
    {ℓ:ℤ}(L:ℓ≠0):
    axionCoeff y t1 t2 t3 ℓ=((Real.sqrt (t2/y):ℂ)⁻¹)*
      ∑p∈(divisorBox ℓ).filter (fun p↦p.1*p.2=ℓ),(amplitude y t1 t2 t3 p:ℂ):=by
  rw [actual_projection Y T U A]
  congr 1
  rw [tsum_eq_sum (s:=divisorBox ℓ)]
  · rw [sum_filter]
  · intro p P
    exact if_neg (fun E↦P (divisor_support L E))

#print axioms actual_axion
#print axioms finite_divisor_projection
end AdS5CFT4.Localization.DyonicSchwinger
