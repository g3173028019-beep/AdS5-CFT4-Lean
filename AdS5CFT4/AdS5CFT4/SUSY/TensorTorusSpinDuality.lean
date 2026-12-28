import AdS5CFT4.SUSY.TensorTorusSpinorRotation
import AdS5CFT4.SUSY.TensorTorusFramePhase
import AdS5CFT4.SUSY.AbelianDualitySuperphase
/-! Component phase, not just phase of the complex
coframe: a real covector has η in p=Re(η conj(e)).
The actual coordinate change therefore rotates η by the
inverse Maxwell phase. Its Spin(2) lift has opposite
Weyl weights, matching independently verified
four-dimensional massless free supercharges. -/
noncomputable section
open Matrix Real
namespace AdS5CFT4.SUSY.TensorSpin
open AdS5CFT4.SUSY.AbelianDual

def coframePair(η e:ℂ):ℝ:=(η*star e).re
theorem actual_coframe_pair(M:SL)(x y A du dv:ℝ)(Y:0<y)(H:0<A)(η:ℂ):
 coframePair η (complexFrame x y A (M.d*du+M.b*dv) (M.c*du+M.a*dv))=
 coframePair ((emPhase M x y)⁻¹*η) (complexFrame (newX M x y) (newY M x y) A du dv):=by
 rw [actual_coframe_phase M x y A du dv Y H]
 unfold coframePair
 have U:Complex.normSq (emPhase M x y)=1:=by
  rw [←Complex.sq_norm,actual_phase_unit M x Y,one_pow]
 rw [star_mul,unit_conj_inv _ U]
 congr 1;ring
theorem actual_spin_components(v:ℂ)(Ψ:M4)(a:Fin 2)(i:Fin 4):
 (spinRot v⁻¹*Ψ) (undot a) i=v⁻¹*Ψ (undot a) i ∧
 (spinRot v⁻¹*Ψ) (dot a) i=v*Ψ (dot a) i:=by
 fin_cases a <;>simp [spinRot,Matrix.diagonal_mul,undot,dot]
theorem actual_torus_spin_duality(M:SL)(x y:ℝ)(Y:0<y)(v:ℂ)(V:v^2=emPhase M x y)(H:‖v‖=1)
 (p:Momentum6):
 spinRot v⁻¹*z6 p*(spinRot v⁻¹)ᵀ=z6 (rotateMomentum p v⁻¹) ∧
 eta (rotateMomentum p v⁻¹)=(emPhase M x y)⁻¹*eta p ∧
 sq6 (rotateMomentum p v⁻¹)=sq6 p:=by
 have N:Complex.normSq (v⁻¹)=1:=by
  rw [←Complex.sq_norm,norm_inv,H,inv_one,one_pow]
 refine ⟨actual_momentum_rotation p v⁻¹ N,?_,actual_rotation_mass p v⁻¹ N⟩
 rw [eta_rotate,inv_pow,V]
theorem actual_shared_lift(M:SL)(x y:ℝ)(Y:0<y)(p:Momentum6)
 (ls lt:Weyl)(α d:Fin 2)(i j:Fin 4)(Ψ:Multiplet)(F:M4):
 ∃v:ℂ,v^2=emPhase M x y∧
 eta (rotateMomentum p v⁻¹)=(emPhase M x y)⁻¹*eta p∧
 (spinRot v⁻¹*F) (undot α) i=v⁻¹*F (undot α) i∧
 (spinRot v⁻¹*F) (dot d) j=v*F (dot d) j∧
 multipletPhase v (q ls α i Ψ)=v⁻¹•q ls α i (multipletPhase v Ψ)∧
 multipletPhase v (qbar lt d j Ψ)=v•qbar lt d j (multipletPhase v Ψ):=by
 obtain ⟨v,V,H⟩:=actual_spin_lift_exists M x Y
 have N:v≠0:=by intro e;rw [e,norm_zero] at H;norm_num at H
 refine ⟨v,V,(actual_torus_spin_duality M x y Y v V H p).2.1,
  (actual_spin_components v F α i).1,(actual_spin_components v F d j).2,
  actual_Q_phase v ls α i Ψ,actual_Qbar_phase v N lt d j Ψ⟩
#print axioms actual_coframe_pair
#print axioms actual_torus_spin_duality
#print axioms actual_shared_lift
end AdS5CFT4.SUSY.TensorSpin
