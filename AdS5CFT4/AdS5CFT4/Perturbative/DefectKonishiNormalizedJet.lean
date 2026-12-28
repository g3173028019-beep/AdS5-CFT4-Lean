import AdS5CFT4.Perturbative.DefectKonishiCyclicSinglet
import AdS5CFT4.Perturbative.DefectKonishiRenormalized

/-! Selected actual normalized one-loop defect coefficient, source
arXiv:1704.07386v2 Eq.(2),(3),(17), using their t1,t2 convention.
The finite bulk unit-two-point renormalization contributes the supplied
universal flux jet 12[ψ((k+1)/2)+γ_E−log2+1/2]; the derivation
of that bulk normalization is not claimed here. The actual tree MPS,
AMPS, unique cyclic singlet and state norm are independently proven.
The normalized profile is unaffected by a moving real positive-phase
two-loop singlet vector; no claim of all-loop defect factorization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectKonishi
open Matrix
open AdS5CFT4.Localization.RankJumpNahm (X Y Z comm XY)

theorem true_K_XY(k:ℕ):K (X k) (Y k)=(k:ℂ)*((k:ℂ)^2-1)/24:=by
  have H:=literal_K_bracket (X k) (Y k)
  change (comm (X k) (Y k)*comm (X k) (Y k)).trace= _ at H
  rw [XY,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,
    Matrix.trace_smul,neg_one_smul,cartan_square] at H
  linear_combination (1/2:ℂ)*H

theorem actual_norm(v:Fin 6→ℝ)(C:cyclic v)(Q:∀i,raising v i=0)(P:0<v 0):
    Real.sqrt (gram v)=2*Real.sqrt 3*v 0:=by
  have H:=congrArg gram (singlet_characterization v C Q)
  rw [H,singlet_gram]
  rw [Real.sqrt_mul (by norm_num:0≤(12:ℝ)),Real.sqrt_sq_eq_abs,abs_of_pos P,
    show (12:ℝ)=4*3 by norm_num,Real.sqrt_mul (by norm_num)]
  norm_num

def normalizedMPS(k:ℕ)(v:Fin 6→ℝ):ℂ :=
  mpsPacket (X k) (Y k) v/(Real.sqrt (gram v):ℂ)
def normalizedAMPS(k:ℕ)(v:Fin 6→ℝ):ℂ :=
  ampsPacket (X k) (Y k) v/(Real.sqrt (gram v):ℂ)

def treeCoefficient(k:ℕ):ℂ :=
  (k:ℂ)*((k:ℂ)^2-1)/(12*(Real.sqrt 3:ℂ))

theorem normalized_mps_exact(k:ℕ)(v:Fin 6→ℝ)(C:cyclic v)(Q:∀i,raising v i=0)(P:0<v 0):
    normalizedMPS k v=treeCoefficient k:=by
  have H:=congrArg (mpsPacket (X k) (Y k)) (singlet_characterization v C Q)
  rw [singlet_mps,true_K_XY] at H
  unfold normalizedMPS treeCoefficient
  rw [actual_norm v C Q P,H]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr P.ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num:0<(3:ℝ))).ne'] <;> ring

theorem normalized_amps_exact(k:ℕ)(v:Fin 6→ℝ)(C:cyclic v)(Q:∀i,raising v i=0)(P:0<v 0):
    normalizedAMPS k v=4*treeCoefficient k:=by
  have H:=congrArg (ampsPacket (X k) (Y k)) (singlet_characterization v C Q)
  rw [singlet_amps,(quadratic_rotation k).1,(quadratic_rotation k).2,cartan_square] at H
  unfold normalizedAMPS treeCoefficient
  rw [actual_norm v C Q P,H]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr P.ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num:0<(3:ℝ))).ne'] <;> ring

/-- Universal finite bulk normalization in source Eq.(17).
The γ−log2+1/2 offset from the MSbar raw polynomial is not inferred
from the tree Gram. It is the precise supplied finite scheme input. -/
def fluxCoef(k:ℕ):ℂ :=
  12*(Complex.digamma (realA (k:ℝ))+(Real.eulerMascheroniConstant:ℂ)-
    (Real.log 2:ℂ)+1/2)

/-- Actual first-order truncated source; no O(g^4) product retained. -/
def normalizedJet(k:ℕ)(x:ℝ)(v:Fin 6→ℝ):ℂ :=
  normalizedMPS k v+(x:ℂ)*(normalizedAMPS k v+fluxCoef k*normalizedMPS k v)

theorem actual_normalizedJet(k:ℕ)(x:ℝ)(v:Fin 6→ℝ)(C:cyclic v)
    (Q:∀i,raising v i=0)(P:0<v 0):
    normalizedJet k x v=treeCoefficient k*
      (1+12*(x:ℂ)*(Complex.digamma (realA (k:ℝ))+(Real.eulerMascheroniConstant:ℂ)-
        (Real.log 2:ℂ)+5/6)):=by
  unfold normalizedJet fluxCoef
  rw [normalized_mps_exact k v C Q P,normalized_amps_exact k v C Q P]
  ring

theorem flux_rank_difference(k:ℕ)(hk:2≤k):
    fluxCoef (k+2)-fluxCoef k=24/((k:ℂ)+1):=by
  have R:realA ((k+2:ℕ):ℝ)=realA (k:ℝ)+1:=by unfold realA;push_cast;ring
  unfold fluxCoef
  rw [R,next_digamma (k:ℝ) (by exact_mod_cast hk)]
  have A:(k:ℂ)+1≠0:=by
    intro E
    have T:=congrArg Complex.re E
    simp at T
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  unfold realA
  push_cast
  field_simp [A] <;> ring

#print axioms normalized_mps_exact
#print axioms normalized_amps_exact
#print axioms actual_normalizedJet
#print axioms flux_rank_difference
end AdS5CFT4.Perturbative.DefectKonishi
