import AdS5CFT4.Perturbative.QSCNLONegativeData
import AdS5CFT4.Perturbative.QSCSmallSpinMuFullShift

/-! Every actual regular Bessel tail of the literal NLO μ source
is a nonpositive-power ℓ¹ Laurent data element. This supplies
the concrete negative modes in the true Γ′ convolution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex
open AdS5CFT4.Perturbative.QSC.SmallSpin
  (Icoeff positive_abs tailRegular tailRegular_abs)
open AdS5CFT4.Perturbative.QSC.Curvature (mode mode_pow circle)
set_option backward.isDefEq.respectTransparency false

def tailCoeff(c:ℝ)(j:ℕ)(k:ℤ):ℂ:=
  if k≤0 ∧ k.natAbs%2=0 then Icoeff c (k.natAbs+2*j+1) else 0

theorem shifted_I_abs(c:ℝ)(C:0<c)(j:ℕ):Summable (fun n:ℕ=>‖Icoeff c (n+j)‖):=by
  have H:Summable (fun n=>‖Icoeff c n‖):=by simpa using positive_abs c 1 C one_ne_zero
  have J:Function.Injective (fun n:ℕ=>n+j):=by intro a b E;change a+j=b+j at E;omega
  exact H.comp_injective J

theorem tailCoeff_abs(c:ℝ)(C:0<c)(j:ℕ):Summable (fun k=>‖tailCoeff c j k‖):=by
  apply Summable.of_nat_of_neg_add_one
  · have E:(fun n:ℕ=>‖tailCoeff c j (n:ℤ)‖)=fun n=>if n=0 then ‖Icoeff c (2*j+1)‖ else 0:=by
      funext n
      by_cases N:n=0
      · subst n;simp [tailCoeff]
      · have P:0<(n:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero N
        simp [tailCoeff,N,not_le.mpr P]
    rw [E];exact (hasSum_ite_eq _ _).summable
  · have H:Summable (fun n:ℕ=>‖Icoeff c (n+(2*j+2))‖):=shifted_I_abs c C _
    apply H.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro n
    unfold tailCoeff
    have E:(-((n:ℤ)+1)).natAbs=n+1:=by rw [Int.natAbs_neg];omega
    rw [E]
    split
    · rw [show n+1+2*j+1=n+(2*j+2) by omega]
    · simp

def tailData(c:ℝ)(C:0<c)(j:ℕ):Data:=⟨tailCoeff c j,tailCoeff_abs c C j⟩

theorem tailData_nonPos(c:ℝ)(C:0<c)(j:ℕ):(tailData c C j).nonPos:=by
  intro k K
  change tailCoeff c j k=0
  simp [tailCoeff,not_le.mpr K]

theorem tailData_read(c:ℝ)(C:0<c)(j:ℕ)(θ:ℝ):
    (tailData c C j).read θ=tailRegular c j (circle θ)⁻¹:=by
  let f:=fun n:ℕ=>tailCoeff c j (negIndex n)*mode (negIndex n) θ
  have V:Summable f:=((measured_abs _ (tailCoeff_abs c C j) θ).of_norm).comp_injective neg_index_injective
  have A:Summable (fun n:ℕ=>f (2*n)):=V.comp_injective (by intro a b E;change 2*a=2*b at E;omega)
  have B:Summable (fun n:ℕ=>f (2*n+1)):=V.comp_injective (by intro a b E;change 2*a+1=2*b+1 at E;omega)
  have F:∀n:ℕ,f (2*n)=0:=by
    intro n
    unfold f tailCoeff
    rw [show (negIndex (2*n)).natAbs=2*n+1 by unfold negIndex posIndex;rw [Int.natAbs_neg];omega,
      if_neg (by omega)]
    ring
  have S:posPart (tailCoeff c j) θ=0:=by
    unfold posPart
    have Z(n:ℕ):tailCoeff c j (posIndex n)=0:=by
      change (tailData c C j).coeff (posIndex n)=0
      exact tailData_nonPos c C j (posIndex n) (by unfold posIndex;omega)
    simp [Z]
  change measured (tailCoeff c j) θ=_
  rw [actual_measured_split _ (tailCoeff_abs c C j),S,add_zero]
  change tailCoeff c j 0+(∑' n,f n)=tailRegular c j (circle θ)⁻¹
  rw [←tsum_even_add_odd A B]
  simp_rw [F]
  simp only [tsum_zero,zero_add]
  unfold tailRegular
  rw [(tailRegular_abs c j (circle θ)⁻¹ C).of_norm.tsum_eq_zero_add]
  simp only [Nat.zero_add,Nat.mul_zero,pow_zero,mul_one,tailCoeff,Int.natAbs_zero,le_refl,
    Nat.zero_mod,and_self,ite_true]
  congr 1
  apply tsum_congr
  intro n
  unfold f tailCoeff
  have H:(negIndex (2*n+1)).natAbs=2*(n+1):=by unfold negIndex posIndex;rw [Int.natAbs_neg];omega
  have N:negIndex (2*n+1)≤0:=by unfold negIndex posIndex;omega
  rw [H,if_pos ⟨N,by omega⟩,←mode_pow]
  congr 1
  · congr 1;omega
  · rw [show negIndex (2*n+1)= -((2*(n+1):ℕ):ℤ) by unfold negIndex posIndex;push_cast;ring,
      zpow_neg,zpow_natCast,←inv_pow]

#print axioms tailData_read
#print axioms tailData_nonPos
end AdS5CFT4.Perturbative.QSC.NLOLaurent
