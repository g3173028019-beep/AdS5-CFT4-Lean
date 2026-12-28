import AdS5CFT4.SUSY.MarginalQGTPositivity
import AdS5CFT4.SUSY.ModularMarginalTransition

/-! At a physical modular fixed point, the actual
integrated marginal transition operator is a covector
under the selected unitary duality. This independently
verified source law gives covariance of the quantum
geometric tensor (squared gaps, unlike energy curvature).
Same fixed orthonormal energy/duality frame and isolated
state are required; no finite-coupling numerical value
or global Berry holonomy is asserted. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalQGT
open ModularSpectrum Complex Finset
open scoped ComplexConjugate
variable {I:Type*}[Fintype I][DecidableEq I]

def response(a:I)(E:I→ℝ)(V:Source I)(v:ℂ)(i:I):ℂ:=
  V v i a/((E a-E i:ℝ):ℂ)

def sourceTensor(a:I)(E:I→ℝ)(V:Source I)(v w:ℂ):ℂ:=tensor a (response a E V v) (response a E V w)

lemma sourceTensor_gap(a:I)(E:I→ℝ)(V:Source I)(v w:ℂ):
    sourceTensor a E V v w=gapTensor a E (V v) (V w):=by
  unfold sourceTensor tensor gapTensor response
  apply sum_congr rfl
  intro i _
  rw [map_div₀,Complex.conj_ofReal,div_mul_div_comm,←pow_two]

lemma transition_phase(V:Source I)(u:I→ℂ){c:ℝ}{τ:ℂ}(C:Covariant V u c τ)
    (U:∀i,conj (u i)*u i=1)(v:ℂ)(a i:I):
    V (tangent c τ v) i a=(u i*conj (u a))*V v i a:=by
  have H:=actual_entry_covariance V u C v i a
  have K:=congrArg (fun x:ℂ=>x*conj (u a)) H
  calc
    _=V (tangent c τ v) i a*(conj (u a)*u a):=by rw [U, mul_one]
    _=(u i*conj (u a))*V v i a:=by
      calc
        _=V (tangent c τ v) i a*u a*conj (u a):=by ring
        _=u i*V v i a*conj (u a):=K.symm
        _=_:=by ring

lemma response_phase(a:I)(E:I→ℝ)(V:Source I)(u:I→ℂ){c:ℝ}{τ:ℂ}
    (C:Covariant V u c τ)(U:∀i,conj (u i)*u i=1)(v:ℂ)(i:I):
    response a E V (tangent c τ v) i=(u i*conj (u a))*response a E V v i:=by
  unfold response
  rw [transition_phase V u C U v a i,mul_div_assoc]

lemma relative_phase_unit(u:I→ℂ)(U:∀i,conj (u i)*u i=1)(a i:I):
    conj (u i*conj (u a))*(u i*conj (u a))=1:=by
  simp only [map_mul,Complex.conj_conj]
  calc
    _=(conj (u i)*u i)*(conj (u a)*u a):=by ring
    _=_:=by rw [U,U,one_mul]

theorem actual_sourceTensor_covariance(a:I)(E:I→ℝ)(V:Source I)(u:I→ℂ)
    {c:ℝ}{τ:ℂ}(C:Covariant V u c τ)(U:∀i,conj (u i)*u i=1)(v w:ℂ):
    sourceTensor a E V (tangent c τ v) (tangent c τ w)=sourceTensor a E V v w:=by
  unfold sourceTensor tensor
  apply sum_congr rfl
  intro i _
  rw [response_phase a E V u C U v i,response_phase a E V u C U w i,map_mul]
  calc
    _=(conj (u i*conj (u a))*(u i*conj (u a)))*
        (conj (response a E V v i)*response a E V w i):=by ring
    _=_:=by rw [relative_phase_unit u U a i,one_mul]

lemma response_axis(a:I)(E:I→ℝ)(V:Source I)(x y:ℝ)(i:I):
    response a E V (axis x y) i=(x:ℂ)*response a E V 1 i+(y:ℂ)*response a E V Complex.I i:=by
  unfold response
  rw [source_axis,add_div,mul_div_assoc,mul_div_assoc]

lemma sourceTensor_axes(a:I)(E:I→ℝ)(V:Source I)(x y p q:ℝ):
    sourceTensor a E V (axis x y) (axis p q)=
      (x*p:ℝ)*sourceTensor a E V 1 1+(x*q:ℝ)*sourceTensor a E V 1 Complex.I+
      (y*p:ℝ)*sourceTensor a E V Complex.I 1+
      (y*q:ℝ)*sourceTensor a E V Complex.I Complex.I:=by
  unfold sourceTensor tensor
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib,response_axis,map_add,map_mul,Complex.conj_ofReal]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

theorem actual_ST_qgt_isotropy(a:I)(E:I→ℝ)(V:Source I)(u:I→ℂ)
    (C:Covariant V u (-1) rho)(U:∀i,conj (u i)*u i=1):
    (sourceTensor a E V 1 1).re=(sourceTensor a E V Complex.I Complex.I).re ∧
      (sourceTensor a E V 1 Complex.I).re=0:=by
  have A:=actual_sourceTensor_covariance a E V u C U 1 1
  rw [R_one,sourceTensor_axes] at A
  have J:=actual_sourceTensor_covariance a E V u C U 1 Complex.I
  rw [R_one,R_I,sourceTensor_axes] at J
  have K:=actual_sourceTensor_covariance a E V u C U Complex.I 1
  rw [R_I,R_one,sourceTensor_axes] at K
  have Ar:=congrArg Complex.re A
  have Jr:=congrArg Complex.re J
  have Kr:=congrArg Complex.re K
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at Ar Jr Kr
  let x:ℝ:=(sourceTensor a E V 1 1).re-(sourceTensor a E V Complex.I Complex.I).re
  let y:ℝ:=(sourceTensor a E V 1 Complex.I).re+(sourceTensor a E V Complex.I 1).re
  have L:3*x+2*bθ*y=0:=by
    dsimp [x,y]
    linear_combination -4*Ar+4*(sourceTensor a E V Complex.I Complex.I).re*bθ_sq
  have M:3*y-2*bθ*x=0:=by
    dsimp [x,y]
    linear_combination -2*Jr-2*Kr-2*((sourceTensor a E V 1 Complex.I).re+
      (sourceTensor a E V Complex.I 1).re)*bθ_sq
  have Z:12*x=0:=by linear_combination 3*L-2*bθ*M-4*x*bθ_sq
  have P:x=0:=by linarith
  have Q:y=0:=by rw [P,mul_zero,sub_zero] at M;linarith
  have S:(sourceTensor a E V Complex.I 1).re=(sourceTensor a E V 1 Complex.I).re:=
    metric_symm a (response a E V 1) (response a E V Complex.I)
  exact ⟨sub_eq_zero.mp P,by dsimp [y] at Q;linarith⟩

#print axioms actual_sourceTensor_covariance
#print axioms actual_ST_qgt_isotropy
end AdS5CFT4.SUSY.MarginalQGT
