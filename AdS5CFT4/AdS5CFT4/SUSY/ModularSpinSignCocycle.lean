import AdS5CFT4.SUSY.ModularSpinTwoLift

/-! Constant sign in the composition of the selected spin lifts. -/
noncomputable section
open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.SUSY.IIBSpin

lemma chosen_ne(M:SL(2,ℤ))(τ:ℍ):chosenSpinLift M τ≠0:=by
 intro E
 have H:=lift_unit (chosen_square M τ)
 rw [E,norm_zero] at H
 norm_num at H
lemma continuous_moebius(M:SL(2,ℤ)):Continuous fun τ:ℍ=>M • τ:=by
 change Continuous fun τ:ℍ=>SpecialLinearGroup.mapGL ℝ M • τ
 exact continuous_const_smul _

def spinSign(M N:SL(2,ℤ)):ℂ:=
 chosenSpinLift M (N • UpperHalfPlane.I)*chosenSpinLift N UpperHalfPlane.I/
   chosenSpinLift (M*N) UpperHalfPlane.I

theorem sign_and_composition(M N:SL(2,ℤ)):
 (spinSign M N=1∨spinSign M N= -1)∧
 ∀τ:ℍ,chosenSpinLift M (N • τ)*chosenSpinLift N τ=
     spinSign M N*chosenSpinLift (M*N) τ:=by
 let f:ℍ→ℂ:=fun τ=>chosenSpinLift M (N • τ)*chosenSpinLift N τ
 have fc:Continuous f:=((continuous_chosen M).comp (continuous_moebius N)).mul (continuous_chosen N)
 have fs:∀τ,IsSpinLift (M*N) τ (f τ):=fun τ=>lift_compose (chosen_square M _) (chosen_square N τ)
 rcases continuous_lift_sign (M*N) (chosenSpinLift (M*N)) f (continuous_chosen _) fc (chosen_square _) fs with E|E
 · have J:spinSign M N=1:=by
    unfold spinSign
    change f UpperHalfPlane.I/chosenSpinLift (M*N) UpperHalfPlane.I=1
    rw [E,div_self (chosen_ne _ _)]
   exact ⟨Or.inl J,by intro τ;change f τ=_;rw [E,J,one_mul]⟩
 · have J:spinSign M N= -1:=by
    unfold spinSign
    change f UpperHalfPlane.I/chosenSpinLift (M*N) UpperHalfPlane.I= -1
    rw [E,neg_div,div_self (chosen_ne _ _)]
   exact ⟨Or.inr J,by intro τ;change f τ=_;rw [E,J,neg_one_mul]⟩

theorem actual_sign_cocycle(M N P:SL(2,ℤ)):
 spinSign M N*spinSign (M*N) P=spinSign N P*spinSign M (N*P):=by
 let τ:=UpperHalfPlane.I
 apply mul_right_cancel₀ (chosen_ne (M*N*P) τ)
 calc
  _=(spinSign M N)*(spinSign (M*N) P*chosenSpinLift (M*N*P) τ):=by ring
  _=spinSign M N*(chosenSpinLift (M*N) (P • τ)*chosenSpinLift P τ):=by
    rw [←(sign_and_composition (M*N) P).2]
  _=(spinSign M N*chosenSpinLift (M*N) (P • τ))*chosenSpinLift P τ:=by ring
  _=(chosenSpinLift M (N • (P • τ))*chosenSpinLift N (P • τ))*chosenSpinLift P τ:=by
    rw [←(sign_and_composition M N).2]
  _=chosenSpinLift M ((N*P) • τ)*(chosenSpinLift N (P • τ)*chosenSpinLift P τ):=by
    rw [mul_smul,mul_assoc]
  _=chosenSpinLift M ((N*P) • τ)*(spinSign N P*chosenSpinLift (N*P) τ):=by
    rw [(sign_and_composition N P).2]
  _=spinSign N P*(chosenSpinLift M ((N*P) • τ)*chosenSpinLift (N*P) τ):=by ring
  _=_:=by rw [(sign_and_composition M (N*P)).2,←mul_assoc,mul_assoc M N P]

#print axioms sign_and_composition
#print axioms actual_sign_cocycle
end AdS5CFT4.SUSY.IIBSpin
