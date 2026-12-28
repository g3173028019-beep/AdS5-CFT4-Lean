import AdS5CFT4.Localization.DGWRankExamples
import AdS5CFT4.Localization.DGWRankLattice
/-! # Literal zero-vector radial integrals for ranks 2, 3, 4.
Independent of the rank recurrence, these are the exact zero-mode
constants, not chosen to enforce the recurrence.
-/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.DGWRankMass
open DGWRankPolynomial DGWRankExamples DGWRankLattice
def invShift(t:ℝ):ℝ:=(1+t)⁻¹
def ant2(t:ℝ):ℝ:= -9*invShift t+57/2*invShift t^2-32*invShift t^3+12*invShift t^4
def ant3(t:ℝ):ℝ:= -36*invShift t+189*invShift t^2-468*invShift t^3+(1251/2)*invShift t^4-432*invShift t^5+120*invShift t^6
def ant4(t:ℝ):ℝ:= -90*invShift t+660*invShift t^2-2510*invShift t^3+5790*invShift t^4-8418*invShift t^5+7565*invShift t^6-3840*invShift t^7+840*invShift t^8
theorem inv_D(t:ℝ)(T:0 ≤ t):HasDerivAt invShift (-(invShift t)^2) t:=by
  unfold invShift
  convert (((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id' t)).inv (show 1+t≠0 from by positivity)) using 1
  simp;ring
theorem ant2_D(t:ℝ)(T:0 ≤ t):HasDerivAt ant2 (B 2 t) t:=by
  let D:=inv_D t T
  apply (((((D.const_mul (-9)).add ((D.pow 2).const_mul (57/2))).sub ((D.pow 3).const_mul 32))).add ((D.pow 4).const_mul 12)).congr_deriv
  unfold invShift
  rw [B2];unfold DGWLattice.B₂
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp [show 1+t≠0 by positivity] <;>ring
theorem ant3_D(t:ℝ)(T:0 ≤ t):HasDerivAt ant3 (B 3 t) t:=by
  let D:=inv_D t T
  apply ((((((D.const_mul (-36)).add ((D.pow 2).const_mul 189)).sub ((D.pow 3).const_mul 468)).add ((D.pow 4).const_mul (1251/2))).sub ((D.pow 5).const_mul 432)).add ((D.pow 6).const_mul 120)).congr_deriv
  unfold invShift
  rw [B3];simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp [show 1+t≠0 by positivity] <;>ring
theorem ant4_D(t:ℝ)(T:0 ≤ t):HasDerivAt ant4 (B 4 t) t:=by
  let D:=inv_D t T
  apply ((((((((D.const_mul (-90)).add ((D.pow 2).const_mul 660)).sub ((D.pow 3).const_mul 2510)).add ((D.pow 4).const_mul 5790)).sub ((D.pow 5).const_mul 8418)).add ((D.pow 6).const_mul 7565)).sub ((D.pow 7).const_mul 3840)).add ((D.pow 8).const_mul 840)).congr_deriv
  unfold invShift
  rw [B4];simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp [show 1+t≠0 by positivity] <;>ring
theorem inv_decay:Tendsto invShift atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)
theorem mass2:(∫t in Ioi (0:ℝ),B 2 t)=1/2:=by
  let U:=inv_decay
  have H:=(((U.const_mul (-9)).add ((U.pow 2).const_mul (57/2))).sub ((U.pow 3).const_mul 32)).add ((U.pow 4).const_mul 12)
  have D:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ)) (fun t T↦ant2_D t T.out) (B_integrable (n:=2) (by decide)) H
  norm_num [ant2,invShift] at D
  exact D
theorem mass3:(∫t in Ioi (0:ℝ),B 3 t)=3/2:=by
  let U:=inv_decay
  have H:=(((((U.const_mul (-36)).add ((U.pow 2).const_mul 189)).sub ((U.pow 3).const_mul 468)).add ((U.pow 4).const_mul (1251/2))).sub ((U.pow 5).const_mul 432)).add ((U.pow 6).const_mul 120)
  have D:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ)) (fun t T↦ant3_D t T.out) (B_integrable (n:=3) (by decide)) H
  norm_num [ant3,invShift] at D
  exact D
theorem mass4:(∫t in Ioi (0:ℝ),B 4 t)=3:=by
  let U:=inv_decay
  have H:=(((((((U.const_mul (-90)).add ((U.pow 2).const_mul 660)).sub ((U.pow 3).const_mul 2510)).add ((U.pow 4).const_mul 5790)).sub ((U.pow 5).const_mul 8418)).add ((U.pow 6).const_mul 7565)).sub ((U.pow 7).const_mul 3840)).add ((U.pow 8).const_mul 840)
  have D:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ)) (fun t T↦ant4_D t T.out) (B_integrable (n:=4) (by decide)) H
  norm_num [ant4,invShift] at D
  exact D
#print axioms mass2
#print axioms mass3
#print axioms mass4
end AdS5CFT4.Localization.DGWRankMass
