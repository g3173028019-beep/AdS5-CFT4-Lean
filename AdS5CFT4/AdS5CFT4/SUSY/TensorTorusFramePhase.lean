import AdS5CFT4.SUSY.TensorTorusCentralKK
import AdS5CFT4.SUSY.AbelianDualityChiral
/-! Actual complex orthonormal torus coframe and its phase
under the already verified cycle congruence. Distinguish
the phase of the one-form frame from that of orthonormal
covector components. This gives an independent geometric
origin for the canonical four-dimensional photon phase. -/
noncomputable section
open Matrix Real
namespace AdS5CFT4.SUSY.TensorSpin
open AdS5CFT4.SUSY.AbelianDual

def complexFrame(x y A du dv:ℝ):ℂ:=
 (frameScale y A:ℂ)*((du:ℂ)+tau x y*(dv:ℂ))
theorem actual_complex_frame(x y A du dv:ℝ):
 complexFrame x y A du dv=
 (((torusFrame x y A)*ᵥ ![du,dv]) 0:ℂ)+Complex.I*(((torusFrame x y A)*ᵥ ![du,dv]) 1:ℂ):=by
 simp [complexFrame,torusFrame,tau,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
 ring
lemma actual_new_scale(M:SL)(x y A:ℝ)(Y:0<y)(H:0<A):
 frameScale (newY M x y) A=frameScale y A*Real.sqrt (denSq M x y):=by
 unfold frameScale newY
 have D:=den_pos M x Y
 have E:A/(y/denSq M x y)=(A/y)*denSq M x y:=by field_simp [Y.ne',D.ne']
 rw [E,Real.sqrt_mul (div_nonneg H.le Y.le)]
lemma den_read(M:SL)(x y:ℝ):phaseDen M x y=(M.c:ℂ)*tau x y+(M.d:ℂ):=by
 simp [phaseDen,reDen,imDen,tau];ring
lemma actual_modulus_cross(M:SL)(x y:ℝ)(Y:0<y):
 phaseDen M x y*tau (newX M x y) (newY M x y)=(M.a:ℂ)*tau x y+(M.b:ℂ):=by
 have H:phaseDen M x y≠0:=by
  intro E
  have N:=phaseDen_normSq M x y
  rw [E,map_zero] at N
  exact (den_pos M x Y).ne' N.symm
 rw [actual_tau M x Y,←den_read]
 field_simp [H]
theorem actual_coframe_phase(M:SL)(x y A du dv:ℝ)(Y:0<y)(H:0<A):
 complexFrame x y A (M.d*du+M.b*dv) (M.c*du+M.a*dv)=
 emPhase M x y*complexFrame (newX M x y) (newY M x y) A du dv:=by
 have D:((Real.sqrt (denSq M x y):ℝ):ℂ)≠0:=by
  exact_mod_cast (Real.sqrt_pos.2 (den_pos M x Y)).ne'
 unfold complexFrame
 rw [actual_new_scale M x y A Y H]
 push_cast
 unfold emPhase
 field_simp [D]
 have E:=actual_modulus_cross M x y Y
 calc
  _ = (frameScale y A:ℂ)*
   (phaseDen M x y*(du:ℂ)+((M.a:ℂ)*tau x y+(M.b:ℂ))*(dv:ℂ)) := by
    rw [den_read];ring
  _ = _ := by rw [←E];ring
#print axioms actual_complex_frame
#print axioms actual_coframe_phase
end AdS5CFT4.SUSY.TensorSpin
