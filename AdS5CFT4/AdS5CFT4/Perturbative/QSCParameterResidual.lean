import AdS5CFT4.Perturbative.QSCAsymptoticCorrection
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Joint parameter regularity of the actual symmetric
physical QSC residual, preserving the same shifted
powers and true finite Laurent source. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Set Metric
set_option maxHeartbeats 100000


def paramDisk(E:Type*)(R:ℝ):Set (E × ℂ):=Set.univ ×ˢ closedBall 0 R

theorem safe_half_shift (w:ℂ)(W:‖w‖≤1) (c:ℂ)(C:c=I/2∨c= -I/2):
    1+c*w∈Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff]
  left
  have M:=Complex.abs_im_le_norm w
  rcases C with rfl|rfl <;>simp [Complex.add_re,Complex.mul_re,Complex.div_im,Complex.div_re] <;>
    linarith [(abs_le.mp (M.trans W)).1,(abs_le.mp (M.trans W)).2]

variable {E:Type*} [TopologicalSpace E]

theorem scalar_shift_continuous(h:E → ℂ)(H:Continuous h)(B:E × ℂ → ℂ)
    (BC:Continuous B)(c:ℂ)(C:c=I/2∨c= -I/2)(R:ℝ)(R1:R≤1):
    ContinuousOn (fun p:E × ℂ  =>  (1+c*p.2)^(h p.1)*B (p.1,wShift c p.2)) (paramDisk E R):=by
  let K:=paramDisk E R
  let P:E × ℂ → ℂ:=fun p => 1+c*p.2
  have PC:Continuous P:=continuous_const.add (continuous_const.mul continuous_snd)
  have S:∀p∈K,P p∈Complex.slitPlane:=by
    intro p Q
    have W:‖p.2‖≤R:=by simpa [Metric.mem_closedBall,dist_eq_norm] using Q.2
    exact safe_half_shift _ (W.trans R1) c C
  have Z:∀p∈K,P p≠0:=fun p Q => Complex.slitPlane_ne_zero (S p Q)
  have U:Continuous (fun p:E × ℂ => h p.1):=H.comp continuous_fst
  have V:ContinuousOn (fun p:E × ℂ => P p^(h p.1)) K:=PC.continuousOn.cpow U.continuousOn S
  have C1:ContinuousOn (fun p:E × ℂ=>p.2) K:=continuous_snd.continuousOn
  have C2:ContinuousOn P K:=PC.continuousOn
  have W0:ContinuousOn ((fun p:E × ℂ=>p.2)/P) K:=ContinuousOn.div C1 C2 Z
  have W:ContinuousOn (fun p:E × ℂ=>p.2/P p) K:=by
    rw [show ((fun p:E × ℂ=>p.2)/P)=(fun p=>p.2/P p) by funext p;rfl] at W0
    exact W0
  have M:ContinuousOn (fun p:E × ℂ => (p.1,p.2/P p)) K:=continuous_fst.continuousOn.prodMk W
  have A:ContinuousOn (fun p:E × ℂ => B (p.1,p.2/P p)) K:=BC.comp_continuousOn M
  exact V.mul A

theorem scalar_shift_diff(h:ℂ)(B:ℂ → ℂ)(BA:Differentiable ℂ B)
    (c:ℂ)(C:c=I/2∨c= -I/2)(w:ℂ)(W:‖w‖≤1):
    DifferentiableAt ℂ (fun v:ℂ => (1+c*v)^h*B (wShift c v)) w:=by
  have S:=safe_half_shift w W c C
  let P:ℂ → ℂ:=fun v => 1+c*v
  have Z:P w≠0:=Complex.slitPlane_ne_zero S
  have PD:Differentiable ℂ P:=(differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  have V:DifferentiableAt ℂ (fun v:ℂ => P v^h) w:=(PD w).cpow (differentiableAt_const _) S
  have C1:DifferentiableAt ℂ (fun v:ℂ=>v) w:=differentiableAt_id
  have C2:DifferentiableAt ℂ P w:=PD w
  have T0:DifferentiableAt ℂ ((fun v:ℂ=>v)/P) w:=DifferentiableAt.div C1 C2 Z
  have T:DifferentiableAt ℂ (fun v:ℂ=>v/P v) w:=by
    rw [show ((fun v:ℂ=>v)/P)=(fun v=>v/P v) by funext v;rfl] at T0
    exact T0
  have X:DifferentiableAt ℂ (fun v:ℂ => B (v/P v)) w:=(BA _).comp w T
  exact V.mul X

theorem family_shifted_continuous(h:E → ℂ)(H:Continuous h)(m:Vec4)(B:E → ℂ → Vec4)
    (BC:∀a,Continuous (fun p:E × ℂ => B p.1 p.2 a))
    (c:ℂ)(C:c=I/2∨c= -I/2)(R:ℝ)(R1:R≤1)(a:Fin 4):
    ContinuousOn (fun p:E × ℂ => shiftedField (fun b => h p.1-m b) (B p.1) c p.2 a) (paramDisk E R):=
  scalar_shift_continuous (fun x => h x-m a) (H.sub continuous_const)
    (fun p => B p.1 p.2 a) (BC a) c C R R1

theorem family_shifted_differentiable(h:ℂ)(m:Vec4)(B:ℂ → Vec4)
    (BA:∀a,Differentiable ℂ (fun w => B w a))
    (c:ℂ)(C:c=I/2∨c= -I/2)(R:ℝ)(R1:R≤1)(a:Fin 4):
    DifferentiableOn ℂ (fun w => shiftedField (fun b => h-m b) B c w a) (closedBall 0 R):=by
  intro w W
  have J:‖w‖≤R:=by simpa [Metric.mem_closedBall,dist_eq_norm] using W
  exact (scalar_shift_diff (h-m a) (fun v => B v a) (BA a) c C w (J.trans R1)).differentiableWithinAt

theorem family_residual_continuous(p r B:E → ℂ → Vec4)(h:E → ℂ)(H:Continuous h)(m:Vec4)
    (R:ℝ)(R1:R≤1)
    (PC:∀a,ContinuousOn (fun q:E × ℂ  =>  p q.1 q.2 a) (paramDisk E R))
    (RC:∀a,ContinuousOn (fun q:E × ℂ  =>  r q.1 q.2 a) (paramDisk E R))
    (BC:∀a,Continuous (fun q:E × ℂ  =>  B q.1 q.2 a))(a:Fin 4):
    ContinuousOn (fun q:E × ℂ  =>  actualResidual (p q.1) (r q.1) m (h q.1) (B q.1) q.2 a) (paramDisk E R):=by
  have A:=fun b  =>  family_shifted_continuous h H m B BC (-I/2) (Or.inr rfl) R R1 b
  have B0:=fun b  =>  family_shifted_continuous h H m B BC (I/2) (Or.inl rfl) R R1 b
  unfold actualResidual symResidual
  have T:∀b:Fin 4,ContinuousOn (fun q:E × ℂ  =>  r q.1 q.2 b*(shiftedField (fun a => h q.1-m a) (B q.1) (-I/2) q.2 b+shiftedField (fun a => h q.1-m a) (B q.1) (I/2) q.2 b)) (paramDisk E R):=
    fun b => (RC b).mul ((A b).add (B0 b))
  simp only [Fin.sum_univ_four]
  exact ((A a).sub (B0 a)).sub
    (((continuous_snd.continuousOn.div_const _).mul (PC a)).mul (((T 0).add (T 1)).add (T 2) |>.add (T 3)))

theorem family_residual_differentiable(p r B:ℂ → Vec4)(h:ℂ)(m:Vec4)(R:ℝ)(R1:R≤1)
    (PA:∀a,DifferentiableOn ℂ (fun w  =>  p w a) (closedBall 0 R))
    (RA:∀a,DifferentiableOn ℂ (fun w  =>  r w a) (closedBall 0 R))
    (BA:∀a,Differentiable ℂ (fun w  =>  B w a))(a:Fin 4):
    DifferentiableOn ℂ (fun w  =>  actualResidual p r m h B w a) (closedBall 0 R):=by
  have A:=fun b  =>  family_shifted_differentiable h m B BA (-I/2) (Or.inr rfl) R R1 b
  have B0:=fun b  =>  family_shifted_differentiable h m B BA (I/2) (Or.inl rfl) R R1 b
  unfold actualResidual symResidual
  have T:∀b:Fin 4,DifferentiableOn ℂ (fun w => r w b*(shiftedField (fun a => h-m a) B (-I/2) w b+shiftedField (fun a => h-m a) B (I/2) w b)) (closedBall 0 R):=
    fun b => (RA b).mul ((A b).add (B0 b))
  simp only [Fin.sum_univ_four]
  exact ((A a).sub (B0 a)).sub
    (((differentiableOn_id.div_const _).mul (PA a)).mul (((T 0).add (T 1)).add (T 2) |>.add (T 3)))

#print axioms family_residual_continuous
#print axioms family_residual_differentiable
end AdS5CFT4.Perturbative.QSC.MixedQ
