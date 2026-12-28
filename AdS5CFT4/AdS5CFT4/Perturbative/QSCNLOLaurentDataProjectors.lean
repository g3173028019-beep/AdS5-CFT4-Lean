import AdS5CFT4.Perturbative.QSCNLOLaurentAlgebra

/-! The literal measured H/K boundary projectors act within the
actual absolutely summable Laurent data class, so they can be
composed with the source products without adding new convergence
hypotheses at each stage of the NLO P correction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex
set_option backward.isDefEq.respectTransparency false

def hCoeff(c:ℤ→ℂ)(k:ℤ):ℂ:=if k<0 then c k else if k=0 then c 0/2 else 0
def kCoeff(c:ℤ→ℂ)(k:ℤ):ℂ:=if k<0 then -c k else 0

theorem hCoeff_bound(c:ℤ→ℂ)(k:ℤ):‖hCoeff c k‖≤‖c k‖:=by
  unfold hCoeff
  split
  · rfl
  split
  · rename_i Z
    subst k
    rw [norm_div,Complex.norm_ofNat]
    linarith [norm_nonneg (c 0)]
  · simp

theorem kCoeff_bound(c:ℤ→ℂ)(k:ℤ):‖kCoeff c k‖≤‖c k‖:=by
  unfold kCoeff
  split <;>simp

def Data.H(c:Data):Data:=⟨hCoeff c.coeff,c.absSum.of_nonneg_of_le (fun _=>norm_nonneg _) (hCoeff_bound _)⟩
def Data.K(c:Data):Data:=⟨kCoeff c.coeff,c.absSum.of_nonneg_of_le (fun _=>norm_nonneg _) (kCoeff_bound _)⟩

theorem hCoeff_negPart(c:ℤ→ℂ)(θ:ℝ):negPart (hCoeff c) θ=negPart c θ:=by
  unfold negPart
  apply tsum_congr
  intro n
  have N:negIndex n<0:=by unfold negIndex posIndex;omega
  simp [hCoeff,N]

theorem kCoeff_negPart(c:ℤ→ℂ)(θ:ℝ):negPart (kCoeff c) θ= -negPart c θ:=by
  unfold negPart
  rw [←tsum_neg]
  apply tsum_congr
  intro n
  have N:negIndex n<0:=by unfold negIndex posIndex;omega
  simp [kCoeff,N]

theorem hCoeff_posPart(c:ℤ→ℂ)(θ:ℝ):posPart (hCoeff c) θ=0:=by
  unfold posPart
  have E:∀n:ℕ,0<posIndex n:=by intro n;unfold posIndex;omega
  simp [hCoeff,(E _).ne',not_lt.mpr (E _).le]

theorem kCoeff_posPart(c:ℤ→ℂ)(θ:ℝ):posPart (kCoeff c) θ=0:=by
  unfold posPart
  have E:∀n:ℕ,0<posIndex n:=by intro n;unfold posIndex;omega
  simp [kCoeff,not_lt.mpr (E _).le]

theorem Data.read_H(c:Data)(θ:ℝ):c.H.read θ=Hproj c.coeff θ:=by
  unfold Data.read Data.H Hproj
  dsimp only
  rw [actual_measured_split _ (c.absSum.of_nonneg_of_le (fun _=>norm_nonneg _) (hCoeff_bound _)),
    hCoeff_posPart,hCoeff_negPart]
  simp [hCoeff]

theorem Data.read_K(c:Data)(θ:ℝ):c.K.read θ=Kproj c.coeff θ:=by
  unfold Data.read Data.K Kproj
  dsimp only
  rw [actual_measured_split _ (c.absSum.of_nonneg_of_le (fun _=>norm_nonneg _) (kCoeff_bound _)),
    kCoeff_posPart,kCoeff_negPart]
  simp [kCoeff]

theorem Data.H_even(c:Data)(H:∀θ,c.read (-θ)=c.read θ)(θ:ℝ):
    c.H.read (-θ)+c.H.read θ=c.read θ:=by
  rw [Data.read_H,Data.read_H]
  exact H_reciprocal _ c.absSum H θ

theorem Data.K_odd(c:Data)(K:∀θ,c.read (-θ)= -c.read θ)(θ:ℝ):
    c.K.read (-θ)-c.K.read θ=c.read θ:=by
  rw [Data.read_K,Data.read_K]
  exact K_reciprocal _ c.absSum K θ

#print axioms Data.read_H
#print axioms Data.H_even
#print axioms Data.K_odd
end AdS5CFT4.Perturbative.QSC.NLOLaurent
