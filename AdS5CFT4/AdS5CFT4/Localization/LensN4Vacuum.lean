import AdS5CFT4.Localization.LensModePhase
import AdS5CFT4.Localization.LensCenterCells
/-! # Selected N=4 lens almost-sector one-loop normalization
The zero-point factors of Razamat--Willett 1307.4381v2 Eq.(3.10)
and Eq.(3.11) are supplied physical regularized weights. Here their
actual logarithms cancel between the three adjoint R=2/3 chirals
and vector, for positive flavor fugacities with product one.
The theta sign in (3.12),(3.13) multiplies exactly the empty
almost-commuting sector independently of the remaining weights.
No full elliptic-gamma identity or microscopic localization theorem.
-/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.LensHolonomy
def chiralVac(r:ℕ)(R p q u:ℝ):ℝ:=
  exp (((r:ℝ)/8)*((1-R)*log (p*q)-2*log u))
def vectorVac(r:ℕ)(p q:ℝ):ℝ:=exp (-((r:ℝ)/8)*log (p*q))
theorem n4_vacuum_cancel(r:ℕ)(p q:ℝ)(u:Fin 3→ℝ)
    (U:∀i,0<u i)(H:∏i,u i=1):
    vectorVac r p q*(∏i:Fin 3,chiralVac r (2/3) p q (u i))=1:=by
  have E:log (u 0)+log (u 1)+log (u 2)=0:=by
    rw [←log_mul (U 0).ne' (U 1).ne',
      ←log_mul (mul_ne_zero (U 0).ne' (U 1).ne') (U 2).ne']
    have J:=H
    rw [Fin.prod_univ_three] at J
    rw [J,log_one]
  unfold vectorVac chiralVac
  rw [Fin.prod_univ_three]
  simp_rw [←Real.exp_add]
  rw [show -((r:ℝ)/8)*log (p*q)+
      (((r:ℝ)/8)*((1-2/3)*log (p*q)-2*log (u 0))+
       ((r:ℝ)/8)*((1-2/3)*log (p*q)-2*log (u 1))+
       ((r:ℝ)/8)*((1-2/3)*log (p*q)-2*log (u 2)))=0 by
        linear_combination -(r:ℝ)/4*E,exp_zero]
/-- Physical sector labels: μ=+1 and μ=−1 for commuting sector ν=+1;
the two anti labels in the ν=−1 sector. -/
structure SectorWeights where
  plusPlus:ℂ
  minusPlus:ℂ
  plusMinus:ℂ
  minusMinus:ℂ
def antiWeight(W:SectorWeights)(sgn:Mat):ℂ:=if sgn=1 then W.plusMinus else W.minusMinus
def spinIndex(W:SectorWeights):ℂ:=W.plusPlus
def SOplus(W:SectorWeights):ℂ:=(W.plusPlus+W.minusPlus+W.plusMinus+W.minusMinus)/2
def SOminus(k:ℕ)(W:SectorWeights):ℂ:=
  if k%2=0 then (W.plusPlus+W.minusPlus+W.plusMinus-W.minusMinus)/2
  else (W.plusPlus+W.minusPlus+W.minusMinus-W.plusMinus)/2
/-- Physical input: a sector without the actual flat pair contributes
zero. The actual forbidden sector is proven, not assumed. -/
theorem theta_blind(k:ℕ)(W:SectorWeights)
    (Z:∀mu:Mat,mu=1∨mu= -1→¬liftedPair (2*k) mu→antiWeight W mu=0):
    SOplus W=SOminus k W:=by
  have negMat:(-1:Mat)≠1:=by
    intro H
    have E:=congrArg (fun A:Mat↦A 0 0) H
    norm_num [Matrix.one_apply] at E
  have A: (-1:Mat)^k=1∨(-1:Mat)^k= -1:=by
    rcases negative_one_power k with H|H
    · left;have J:=congrArg qMat H;simpa [qMat_pow,qMat_neg,qMat_one] using J
    · right;have J:=congrArg qMat H;simpa [qMat_pow,qMat_neg,qMat_one] using J
  by_cases E:k%2=0
  · have K:(-1:Mat)^k=1:=by
      obtain ⟨j,J⟩:∃j,k=2*j:=⟨k/2,by omega⟩
      rw [J,pow_mul];simp
    have H:¬liftedPair (2*k) (-1):=by simpa [K] using absent_opposite k
    have J:W.minusMinus=0:=by simpa [antiWeight,negMat] using Z (-1) (Or.inr rfl) H
    simp [SOplus,SOminus,E,J]
  · have K:(-1:Mat)^k= -1:=by
      obtain ⟨j,J⟩:∃j,k=2*j+1:=⟨k/2,by omega⟩
      rw [J,pow_succ,pow_mul];simp
    have H:¬liftedPair (2*k) 1:=by simpa [K] using absent_opposite k
    have J:W.plusMinus=0:=by simpa [antiWeight] using Z 1 (Or.inl rfl) H
    unfold SOplus SOminus;rw [if_neg E,J];ring
#print axioms n4_vacuum_cancel
#print axioms theta_blind
end AdS5CFT4.Localization.LensHolonomy
