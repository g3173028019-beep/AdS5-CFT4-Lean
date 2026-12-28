import AdS5CFT4.SUSY.RadialDuhamelSpectralRead
/-! Exact actual finite physical transfer restricted to a
literal energy-diagonal measured packet. Independent of
the arbitrary eigenbasis chosen by the spectral theorem;
this is the finite cutoff realization of the countable
smeared Duhamel sums. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open NormedSpace BigOperators Matrix FiniteSchur MeasureTheory intervalIntegral
open scoped Matrix.Norms.Operator
variable {I:Type*}[Fintype I][DecidableEq I]

def realEnergyMatrix(E:Option I→ℝ):HMat I:=diagonal (fun i=>(E i:ℂ))

lemma actual_real_energy_exp(E:Option I→ℝ)(r:ℝ):
    exp (r • realEnergyMatrix E)=diagonal (fun i=>(Real.exp (r*E i):ℂ)):=by
  have D:r • realEnergyMatrix E=diagonal (fun i=>((r*E i:ℝ):ℂ)):=by
    unfold realEnergyMatrix
    ext i j
    by_cases K:i=j
    · subst j;simp [Complex.real_smul]
    · simp [Matrix.diagonal_apply,K]
  rw [D,Matrix.exp_diagonal]
  simp only [Pi.exp_def,←Complex.exp_eq_exp_ℂ,Complex.ofReal_exp]

lemma actual_diagonal_kernel_entry(E:Option I→ℝ)(C:HMat I)(τ s:ℝ)(i j:Option I):
    kernel (-τ • realEnergyMatrix E) C (-τ • realEnergyMatrix E) s i j=
      C i j*(Real.exp (-τ*((1-s)*E i+s*E j)):ℂ):=by
  unfold kernel
  rw [smul_smul,smul_smul]
  have L:=actual_real_energy_exp E ((1-s)*(-τ))
  have R:=actual_real_energy_exp E (s*(-τ))
  let D1:=diagonal (fun k=>(Real.exp (((1-s)*(-τ))*E k):ℂ))
  let D2:=diagonal (fun k=>(Real.exp ((s*(-τ))*E k):ℂ))
  calc
    _=(D1*C*D2) i j:=
      congrArg (fun Q:HMat I=>Q i j) (congrArg₂ (fun X Y:HMat I=>X*C*Y) L R)
    _=C i j*((Real.exp (((1-s)* -τ)*E i):ℂ)*(Real.exp ((s* -τ)*E j):ℂ)):=by
      unfold D1 D2
      simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
      ring
    _=_:=by rw [←Complex.ofReal_mul,←Real.exp_add];congr 2;ring

theorem actual_diagonal_insert_entry(E:Option I→ℝ)(C:HMat I)(τ:ℝ)(i j:Option I):
    insert (-τ • realEnergyMatrix E) C (-τ • realEnergyMatrix E) i j=
      C i j*((show ℝ from ∫s in (0:ℝ)..1,Real.exp (-τ*((1-s)*E i+s*E j))):ℂ):=by
  let L:=transferEntryCLM i j
  change L (∫s in (0:ℝ)..1,kernel (-τ • realEnergyMatrix E) C (-τ • realEnergyMatrix E) s)=_
  calc
    _=∫s in (0:ℝ)..1,L (kernel (-τ • realEnergyMatrix E) C (-τ • realEnergyMatrix E) s):=
      (L.intervalIntegral_comp_comm ((kernel_continuous _ _ _).intervalIntegrable 0 1)).symm
    _=C i j*(∫s in (0:ℝ)..1,(Real.exp (-τ*((1-s)*E i+s*E j)):ℂ)):=by
      have Q(s:ℝ):L (kernel (-τ • realEnergyMatrix E) C (-τ • realEnergyMatrix E) s)=
          C i j*(Real.exp (-τ*((1-s)*E i+s*E j)):ℂ):=actual_diagonal_kernel_entry E C τ s i j
      simp_rw [Q]
      rw [intervalIntegral.integral_const_mul]
    _=_:=by
      have B:Continuous (fun s:ℝ=>Real.exp (-τ*((1-s)*E i+s*E j))):=by fun_prop
      have F:=Complex.ofRealCLM.intervalIntegral_comp_comm (B.intervalIntegrable (μ:=volume) 0 1)
      simp only [Complex.ofRealCLM_apply] at F
      rw [F]

theorem actual_diagonal_physical_insert_entry(E:Option I→ℝ)(C:HMat I)(τ:ℝ)(i j:Option I):
    ((2*Real.pi^2*τ:ℝ) • insert (-τ • realEnergyMatrix E) C (-τ • realEnergyMatrix E)) i j=
      (2*Real.pi^2:ℝ)*C i j*(transitionKernel τ (E i) (E j):ℂ):=by
  rw [Matrix.smul_apply]
  erw [actual_diagonal_insert_entry E C τ i j]
  unfold transitionKernel
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

theorem actual_diagonal_physical_pair(E:Option I→ℝ)(C:HMat I)(τ:ℝ)(u v:Option I→ℂ):
    mixedRead u ((2*Real.pi^2*τ:ℝ) • insert (-τ • realEnergyMatrix E) C (-τ • realEnergyMatrix E)) v=
      ∑i,∑j,star (u i)*((2*Real.pi^2:ℝ)*C i j*(transitionKernel τ (E i) (E j):ℂ))*v j:=by
  unfold mixedRead overlap
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  erw [actual_diagonal_physical_insert_entry E C τ i j]
  ring

#print axioms actual_diagonal_physical_insert_entry
#print axioms actual_diagonal_physical_pair
end AdS5CFT4.SUSY.RadialDuhamel
