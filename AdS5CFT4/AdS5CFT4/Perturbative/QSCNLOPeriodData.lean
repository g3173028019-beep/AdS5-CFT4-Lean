import AdS5CFT4.Perturbative.QSCNLOLaurentAlgebra
import AdS5CFT4.Perturbative.QSCSmallSpinMuFullShift

/-! Actual i-periodic sinh source of the twist-two QSC on the
reciprocal circle is an explicit absolutely summable Laurent
data element, from the already verified Bessel generation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real
open AdS5CFT4.Perturbative.QSC.SmallSpin (Icoeff positive_abs oddPlus oddMinus sinh_projection uniformU speriod)
open AdS5CFT4.Perturbative.QSC.Curvature (mode mode_pow circle)
set_option backward.isDefEq.respectTransparency false

def oddCoeff(c:ℝ)(n:ℕ):ℂ:=if n%2=1 then Icoeff c n else 0
def periodicCoeff(c:ℝ)(k:ℤ):ℂ:=oddCoeff c k.natAbs

theorem oddCoeff_abs(c:ℝ)(C:0<c):Summable fun n=>‖oddCoeff c n‖:=by
  have H:Summable (fun n=>‖Icoeff c n‖):=by
    simpa using positive_abs c 1 C one_ne_zero
  apply H.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro n
  unfold oddCoeff
  split <;>simp

theorem periodic_coeff_abs(c:ℝ)(C:0<c):Summable fun k=>‖periodicCoeff c k‖:=by
  apply Summable.of_nat_of_neg_add_one
  · simpa [periodicCoeff] using oddCoeff_abs c C
  · change Summable (fun n:ℕ=>‖oddCoeff c (-( (n:ℤ)+1)).natAbs‖)
    have E(n:ℕ):(-((n:ℤ)+1)).natAbs=n+1:=by rw [Int.natAbs_neg];omega
    simp_rw [E]
    have J:Function.Injective (fun n:ℕ=>n+1):=by intro a b E;change a+1=b+1 at E;omega
    have A:Summable (fun n:ℕ=>‖oddCoeff c (n+1)‖):=(oddCoeff_abs c C).comp_injective J
    exact A

def periodData(c:ℝ)(C:0<c):Data:=⟨periodicCoeff c,periodic_coeff_abs c C⟩

theorem pos_natAbs(n:ℕ):(posIndex n).natAbs=n+1:=by
  unfold posIndex
  omega

theorem neg_natAbs(n:ℕ):(negIndex n).natAbs=n+1:=by
  unfold negIndex;rw [Int.natAbs_neg,pos_natAbs]

theorem periodic_pos_read(c:ℝ)(C:0<c)(θ:ℝ):posPart (periodicCoeff c) θ=oddPlus c (circle θ):=by
  let f:=fun n:ℕ=>periodicCoeff c (posIndex n)*mode (posIndex n) θ
  have V:Summable f:=((measured_abs _ (periodic_coeff_abs c C) θ).of_norm).comp_injective pos_index_injective
  have A:Summable (fun n:ℕ=>f (2*n)):=V.comp_injective (by intro a b E;change 2*a=2*b at E;omega)
  have B:Summable (fun n:ℕ=>f (2*n+1)):=V.comp_injective (by intro a b E;change 2*a+1=2*b+1 at E;omega)
  change (∑'n,f n)=oddPlus c (circle θ)
  rw [←tsum_even_add_odd A B]
  have E:∀n:ℕ,f (2*n+1)=0:=by
    intro n
    unfold f periodicCoeff oddCoeff
    rw [pos_natAbs,if_neg (by omega)]
    ring
  simp_rw [E]
  simp only [tsum_zero,add_zero]
  unfold oddPlus
  apply tsum_congr
  intro n
  unfold f periodicCoeff oddCoeff
  rw [pos_natAbs,if_pos (by omega),←mode_pow]
  rfl

theorem periodic_neg_read(c:ℝ)(C:0<c)(θ:ℝ):negPart (periodicCoeff c) θ=oddMinus c (circle θ):=by
  let f:=fun n:ℕ=>periodicCoeff c (negIndex n)*mode (negIndex n) θ
  have V:Summable f:=((measured_abs _ (periodic_coeff_abs c C) θ).of_norm).comp_injective neg_index_injective
  have A:Summable (fun n:ℕ=>f (2*n)):=V.comp_injective (by intro a b E;change 2*a=2*b at E;omega)
  have B:Summable (fun n:ℕ=>f (2*n+1)):=V.comp_injective (by intro a b E;change 2*a+1=2*b+1 at E;omega)
  change (∑'n,f n)=oddMinus c (circle θ)
  rw [←tsum_even_add_odd A B]
  have E:∀n:ℕ,f (2*n+1)=0:=by
    intro n
    unfold f periodicCoeff oddCoeff
    rw [neg_natAbs,if_neg (by omega)]
    ring
  simp_rw [E]
  simp only [tsum_zero,add_zero]
  unfold oddMinus oddPlus
  apply tsum_congr
  intro n
  unfold f periodicCoeff oddCoeff
  rw [neg_natAbs,if_pos (by omega),←mode_pow]
  congr 1
  rw [show negIndex (2*n)= -((2*n+1:ℕ):ℤ) by unfold negIndex posIndex;push_cast;ring,
    zpow_neg,zpow_natCast,←inv_pow]

theorem periodData_read(c:ℝ)(C:0<c)(θ:ℝ):
    (periodData c C).read θ=Complex.sinh ((c:ℂ)*(circle θ+(circle θ)⁻¹)):=by
  change measured (periodicCoeff c) θ=_
  rw [actual_measured_split _ (periodic_coeff_abs c C),periodic_pos_read c C,periodic_neg_read c C]
  simp only [periodicCoeff,Int.natAbs_zero,oddCoeff,show 0%2≠1 by decide,ite_false,zero_add]
  exact (sinh_projection c (circle θ) C (by unfold circle AdS5CFT4.Perturbative.QSC.Curvature.mode;exact exp_ne_zero _)).symm

theorem physical_period_read(g:ℝ)(G:0<g)(θ:ℝ):
    (periodData (2*Real.pi*g) (by positivity)).read θ=speriod (uniformU g (circle θ)):=by
  rw [periodData_read]
  unfold speriod uniformU
  congr 1
  push_cast
  ring

theorem period_read_even(c:ℝ)(C:0<c)(θ:ℝ):
    (periodData c C).read (-θ)=(periodData c C).read θ:=by
  rw [periodData_read,periodData_read]
  have E:circle (-θ)=(circle θ)⁻¹:=by
    unfold circle
    rw [mode_neg_arg,←mode_pow]
    simp [circle]
  rw [E,inv_inv,add_comm]

#print axioms physical_period_read
#print axioms period_read_even
end AdS5CFT4.Perturbative.QSC.NLOLaurent
