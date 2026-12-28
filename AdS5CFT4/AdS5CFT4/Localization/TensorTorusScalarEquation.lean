import AdS5CFT4.Localization.TensorTorusScalarHodge
import AdS5CFT4.Localization.TensorTorusClosure
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-! # The sixth scalar: actual derivative, wave equation, and area scale
b=∫_{T²} B is the period-one B_uv zero mode, v=db. The independent
ordered components of dH are the purely external 0123 component and
the mixed ij uv components. Self-duality identifies T3=A^{-1}*4 db,
so dT3=0 is actually □b=0; dv=0 is genuine Hessian commutation. -/
open Real Matrix Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.TensorTorus

def partial4(f:X4→ℝ)(p:X4)(i:Fin 4):ℝ:=fderiv ℝ f p (axis i)
def gradScalar(b:X4→ℝ)(p:X4):X4:=fun i↦partial4 b p i
def scalarHess(b:X4→ℝ)(p:X4)(i j:Fin 4):ℝ:=partial4 (fun z↦gradScalar b z j) p i
theorem second_partial(b:X4→ℝ)(p:X4)(i j:Fin 4)(D:ContDiffAt ℝ 2 b p):
    scalarHess b p i j=fderiv ℝ (fderiv ℝ b) p (axis i) (axis j):=by
  have H:DifferentiableAt ℝ (fderiv ℝ b) p:=
    (D.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  unfold scalarHess gradScalar partial4
  rw [fderiv_clm_apply H (differentiableAt_const _)]
  simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
theorem hessian_symm(b:X4→ℝ)(p:X4)(i j:Fin 4)(D:ContDiffAt ℝ 2 b p):
    scalarHess b p i j=scalarHess b p j i:=by
  rw [second_partial b p i j D,second_partial b p j i D]
  exact D.isSymmSndFDerivAt (by simp) _ _
theorem grad_smooth(b:X4→ℝ)(p:X4)(j:Fin 4)(D:ContDiffAt ℝ 2 b p):
    DifferentiableAt ℝ (fun z↦gradScalar b z j) p:=by
  have H:DifferentiableAt ℝ (fderiv ℝ b) p:=
    (D.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  exact H.clm_apply (differentiableAt_const _)
def scalarTriple(A:ℝ)(b:X4→ℝ)(p:X4):X4:=(1/A)•star13 (gradScalar b p)
theorem actual_scalarTripleJet(A:ℝ)(b:X4→ℝ)(p:X4)(i j:Fin 4)(D:ContDiffAt ℝ 2 b p):
    partial4 (fun z↦scalarTriple A b z j) p i=((1/A)•star13 (scalarHess b p i)) j:=by
  have V(l:Fin 4):DifferentiableAt ℝ (fun z↦gradScalar b z l) p:=grad_smooth b p l D
  have U(c:ℝ)(l:Fin 4):partial4 (fun z↦c*gradScalar b z l) p i=c*scalarHess b p i l:=by
    unfold partial4 scalarHess partial4
    rw [fderiv_const_mul (V l)]
    rfl
  fin_cases j <;> simp [scalarTriple,star13,Pi.smul_apply,mul_neg,←neg_mul, U]
/-- The actual independent exterior derivative components, with the
chosen coordinate orientation and period-one internal cycles. -/
def topDerivative(T:Fin 4→X4):ℝ:=T 0 0-T 1 1+T 2 2-T 3 3
def twoDerivative(V:Fin 4→X4)(i j:Fin 4):ℝ:=V i j-V j i
def wave(b:X4→ℝ)(p:X4):ℝ:=-scalarHess b p 0 0+scalarHess b p 1 1+scalarHess b p 2 2+scalarHess b p 3 3
theorem scalar_bianchi(A:ℝ)(P:0<A)(b:X4→ℝ)(p:X4)(D:ContDiffAt ℝ 2 b p):
    topDerivative (fun i j↦partial4 (fun z↦scalarTriple A b z j) p i)=wave b p/A ∧
    ∀i j,twoDerivative (scalarHess b p) i j=0:=by
  constructor
  · unfold topDerivative
    simp_rw [actual_scalarTripleJet A b p _ _ D]
    simp [wave,star13,Pi.smul_apply];ring
  · intro i j
    unfold twoDerivative
    rw [hessian_symm b p i j D,sub_self]
theorem scalar_wave_equivalence(A:ℝ)(P:0<A)(b:X4→ℝ)(p:X4)(D:ContDiffAt ℝ 2 b p):
    (topDerivative (fun i j↦partial4 (fun z↦scalarTriple A b z j) p i)=0∧
      ∀i j,twoDerivative (scalarHess b p) i j=0)↔wave b p=0:=by
  have H:=scalar_bianchi A P b p D
  rw [H.1,div_eq_zero_iff]
  simp [P.ne',H.2]
/-- The compact scalar b obeys b~b+2πn, fixing its canonical period after
the independent scalar polarization is normalized. This is a statement
about the zero-mode kinetic normalization, not naive substitution in a
non-chiral unconstrained action (the self-dual norm is zero). -/
def phi(A b:ℝ):ℝ:=b/sqrt A
theorem scalar_period(A b:ℝ)(P:0<A)(n:ℤ):
    phi A (b+2*π*n)=phi A b+(2*π/sqrt A)*n:=by
  unfold phi;ring
theorem scalar_period_to_infinity:
    Tendsto (fun A:ℝ↦2*π/sqrt A) (𝓝[>] 0) atTop:=by
  have V:Tendsto (fun A:ℝ↦sqrt A) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with A HA
      exact sqrt_pos.mpr HA
  simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp V).const_mul_atTop (show 0<(2*π:ℝ) by positivity)
theorem dot1_scale(c:ℝ)(v:X4):dot1 (c•v) (c•v)=c^2*dot1 v v:=by
  simp [dot1,Pi.smul_apply];ring
theorem scalar_kinetic_scale(A:ℝ)(P:0<A)(v:X4):
    dot1 ((1/sqrt A)•v) ((1/sqrt A)•v)=dot1 v v/A:=by
  rw [dot1_scale,div_pow,one_pow,sq_sqrt P.le];ring
theorem ordinary_scalar_scale(A:ℝ)(P:0<A)(v:X4):
    dot1 ((sqrt A)•v) ((sqrt A)•v)=A*dot1 v v:=by
  rw [dot1_scale,sq_sqrt P.le]
/-- Five original real scalars on T² and the chiral scalar b make six
actual kinetic terms with identical canonical normalization. -/
theorem six_real_terms(A:ℝ)(P:0<A)(w:Fin 5→X4)(v:X4):
    (∑i:Fin 5,dot1 ((sqrt A)•w i) ((sqrt A)•w i))+
      dot1 ((1/sqrt A)•v) ((1/sqrt A)•v)=
    A*(∑i:Fin 5,dot1 (w i) (w i))+dot1 v v/A:=by
  simp_rw [ordinary_scalar_scale A P,scalar_kinetic_scale A P,←mul_sum]
#print axioms hessian_symm
#print axioms scalar_wave_equivalence
#print axioms scalar_period_to_infinity
#print axioms six_real_terms
end AdS5CFT4.Localization.TensorTorus
