import AdS5CFT4.Perturbative.QSCSmallSpinLaurentSplit
/-! Each genuine diagonal of the exponential product equals
the already measured positive modified Bessel coefficient.
Both Laurent projections converge absolutely at every nonzero
Zhukovsky coordinate, rather than only in a weak-g expansion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex
open AdS5CFT4.Perturbative.Basso (bessel)
open AdS5CFT4.Perturbative.Basso.Angular (coeff)
open AdS5CFT4.Localization.ChiralEdgeLimit (edgeI)
open AdS5CFT4.Localization.WilsonChiralBessel (thick)

def Icoeff(c:ℝ)(k:ℕ):ℂ:=(bessel k (2*c):ℝ)

theorem Icoeff_series(c:ℝ)(k:ℕ)(C:0<c):
    Icoeff c k=(c:ℂ)^k*∑'n:ℕ,(c:ℂ)^(2*n)/((n.factorial:ℂ)*(n+k).factorial):=by
  unfold Icoeff bessel edgeI thick
  rw [show (2*c)^2/4=c^2 by ring,Real.sqrt_sq C.le,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro n
  push_cast
  rw [pow_mul]

theorem upper_factor(c:ℝ)(z:ℂ)(k n:ℕ)(Z:z≠0):
    doubleExp c z (upperDiag (k,n))=
      ((c:ℂ)^k*z^k)*((c:ℂ)^(2*n)/((n.factorial:ℂ)*(n+k).factorial)):=by
  unfold doubleExp upperDiag coeff
  simp only [Prod.fst,Prod.snd]
  rw [pow_add]
  have E:((c:ℂ)*z)^n*((c:ℂ)*z⁻¹)^n=(c:ℂ)^(2*n):=by
    rw [←mul_pow,pow_mul]
    congr 1
    field_simp [Z]
  calc
    _=((c:ℂ)*z)^k*(((c:ℂ)*z)^n*((c:ℂ)*z⁻¹)^n)/((n.factorial:ℂ)*(n+k).factorial):=by ring
    _=_:=by rw [E,mul_pow];ring

theorem lower_factor(c:ℝ)(z:ℂ)(k n:ℕ)(Z:z≠0):
    doubleExp c z (lowerDiag (k,n))=
      ((c:ℂ)^(k+1)*(z⁻¹)^(k+1))*((c:ℂ)^(2*n)/((n.factorial:ℂ)*(n+(k+1)).factorial)):=by
  have A:doubleExp c z (lowerDiag (k,n))=doubleExp c z⁻¹ (upperDiag (k+1,n)):=by
    unfold doubleExp lowerDiag upperDiag
    simp [mul_comm]
  rw [A,upper_factor c z⁻¹ (k+1) n (inv_ne_zero Z)]

theorem upper_group(c:ℝ)(z:ℂ)(k:ℕ)(C:0<c)(Z:z≠0):
    (∑'n,doubleExp c z (upperDiag (k,n)))=Icoeff c k*z^k:=by
  simp_rw [upper_factor c z k _ Z]
  rw [tsum_mul_left,Icoeff_series c k C]
  ring

theorem lower_group(c:ℝ)(z:ℂ)(k:ℕ)(C:0<c)(Z:z≠0):
    (∑'n,doubleExp c z (lowerDiag (k,n)))=Icoeff c (k+1)*(z⁻¹)^(k+1):=by
  simp_rw [lower_factor c z k _ Z]
  rw [tsum_mul_left,Icoeff_series c (k+1) C]
  ring

theorem positive_abs(c:ℝ)(z:ℂ)(C:0<c)(Z:z≠0):
    Summable (fun k:ℕ=>‖Icoeff c k*z^k‖):=by
  have H:=upper_abs c z
  apply H.prod.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro k
  rw [←upper_group c z k C Z]
  exact norm_tsum_le_tsum_norm (H.prod_factor k)

theorem negative_abs(c:ℝ)(z:ℂ)(C:0<c)(Z:z≠0):
    Summable (fun k:ℕ=>‖Icoeff c (k+1)*(z⁻¹)^(k+1)‖):=by
  have H:=lower_abs c z
  apply H.prod.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro k
  rw [←lower_group c z k C Z]
  exact norm_tsum_le_tsum_norm (H.prod_factor k)

theorem laurent_generation(c:ℝ)(z:ℂ)(C:0<c)(Z:z≠0):
    Complex.exp ((c:ℂ)*(z+z⁻¹))=(∑'k:ℕ,Icoeff c k*z^k)+
      (∑'k:ℕ,Icoeff c (k+1)*(z⁻¹)^(k+1)):=by
  rw [diagonal_total c z,(upper_abs c z).of_norm.tsum_prod,(lower_abs c z).of_norm.tsum_prod]
  simp_rw [upper_group c z _ C Z,lower_group c z _ C Z]

#print axioms laurent_generation
#print axioms positive_abs
#print axioms negative_abs
end AdS5CFT4.Perturbative.QSC.SmallSpin
