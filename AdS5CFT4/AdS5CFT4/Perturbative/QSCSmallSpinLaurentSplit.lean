import AdS5CFT4.Perturbative.BassoBesselContour
/-! Genuine finite-g Laurent generation on the Zhukovsky
double cover: split the two absolutely convergent exponential
Taylor indices into the two ordered triangular sectors.
No use of a formal unproved modified-Bessel generating series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex
open AdS5CFT4.Perturbative.Basso (bessel)
open AdS5CFT4.Perturbative.Basso.Angular (coeff coeff_sum coeff_norm)
open AdS5CFT4.Localization.ChiralEdgeLimit (edgeI)
open AdS5CFT4.Localization.WilsonChiralBessel (thick)

def upperDiag(p:ℕ×ℕ):ℕ×ℕ:=(p.2+p.1,p.2)
def lowerDiag(p:ℕ×ℕ):ℕ×ℕ:=(p.2,p.2+(p.1+1))
def diagonalSplit:(ℕ×ℕ)⊕(ℕ×ℕ)≃ℕ×ℕ where
  toFun:=Sum.elim upperDiag lowerDiag
  invFun:=fun p=>if p.2≤p.1 then Sum.inl (p.1-p.2,p.2) else Sum.inr (p.2-p.1-1,p.1)
  left_inv:=by
    intro p
    rcases p with ⟨k,n⟩|⟨k,n⟩
    · change (if n≤n+k then Sum.inl (n+k-n,n) else Sum.inr (n-(n+k)-1,n+k))=Sum.inl (k,n)
      rw [if_pos (by omega),show n+k-n=k by omega]
    · change (if n+(k+1)≤n then Sum.inl (n-(n+(k+1)), n+(k+1)) else Sum.inr (n+(k+1)-n-1,n))=Sum.inr (k,n)
      rw [if_neg (by omega),show n+(k+1)-n-1=k by omega]
  right_inv:=by
    rintro ⟨m,n⟩
    change Sum.elim upperDiag lowerDiag (if n≤m then Sum.inl (m-n,n) else Sum.inr (n-m-1,m))=(m,n)
    split
    · rename_i H
      change (n+(m-n),n)=(m,n)
      rw [show n+(m-n)=m by omega]
    · rename_i H
      change (m,m+(n-m-1+1))=(m,n)
      rw [show m+(n-m-1+1)=n by omega]

def doubleExp(c:ℝ)(z:ℂ)(p:ℕ×ℕ):ℂ:=coeff ((c:ℂ)*z) p.1*coeff ((c:ℂ)*z⁻¹) p.2

theorem doubleExp_abs(c:ℝ)(z:ℂ):Summable (fun p=>‖doubleExp c z p‖):=by
  have A (w:ℂ):Summable (fun n=>‖coeff w n‖):=by
    simpa only [coeff_norm] using Real.summable_pow_div_factorial ‖w‖
  unfold doubleExp
  simp_rw [norm_mul]
  exact (A ((c:ℂ)*z)).mul_of_nonneg (A ((c:ℂ)*z⁻¹)) (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)

theorem doubleExp_sum(c:ℝ)(z:ℂ):
    HasSum (doubleExp c z) (Complex.exp ((c:ℂ)*(z+z⁻¹))):=by
  have A (w:ℂ):Summable (fun n=>‖coeff w n‖):=by
    simpa only [coeff_norm] using Real.summable_pow_div_factorial ‖w‖
  have H:HasSum (doubleExp c z) (Complex.exp ((c:ℂ)*z)*Complex.exp ((c:ℂ)*z⁻¹)):=
    (coeff_sum ((c:ℂ)*z)).mul (coeff_sum ((c:ℂ)*z⁻¹)) (summable_mul_of_summable_norm (A _) (A _))
  rwa [←Complex.exp_add,←mul_add] at H

theorem upper_abs(c:ℝ)(z:ℂ):Summable (fun p=>‖doubleExp c z (upperDiag p)‖):=by
  apply (doubleExp_abs c z).comp_injective (i:=upperDiag)
  intro a b E
  exact Sum.inl.inj (diagonalSplit.injective (show diagonalSplit (Sum.inl a)=diagonalSplit (Sum.inl b) from E))

theorem lower_abs(c:ℝ)(z:ℂ):Summable (fun p=>‖doubleExp c z (lowerDiag p)‖):=by
  apply (doubleExp_abs c z).comp_injective (i:=lowerDiag)
  intro a b E
  exact Sum.inr.inj (diagonalSplit.injective (show diagonalSplit (Sum.inr a)=diagonalSplit (Sum.inr b) from E))

theorem diagonal_total(c:ℝ)(z:ℂ):
    Complex.exp ((c:ℂ)*(z+z⁻¹))=
      (∑'p,doubleExp c z (upperDiag p))+(∑'p,doubleExp c z (lowerDiag p)):=by
  have A:=((doubleExp_sum c z).tsum_eq).symm
  rw [←diagonalSplit.tsum_eq (doubleExp c z)] at A
  rw [A]
  exact Summable.tsum_sum (f:=doubleExp c z ∘ diagonalSplit) (upper_abs c z).of_norm (lower_abs c z).of_norm

#print axioms doubleExp_sum
#print axioms diagonal_total
end AdS5CFT4.Perturbative.QSC.SmallSpin
