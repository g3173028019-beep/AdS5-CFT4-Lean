import AdS5CFT4.Moduli.CoulombKineticAllVelocity
/-! The finite-color Gauss minimum is unchanged when the physical
time connection is traceless as in SU(N). Subtracting its true
central trace component has exactly zero commutator with every
scalar, so the very same covariant velocity and minimizing energy
are attained. The tracefree residual velocities retain only the
relative six-vector sums. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombKinetic
open Matrix Finset
open scoped Matrix BigOperators

def tracelessPart {N:ℕ}(A:Color N):Color N:=
  A-((A.trace.re/(N:ℝ):ℝ):ℂ) • (1:Color N)

theorem tracelessPart_hermitian {N:ℕ}{A:Color N}(hA:A.IsHermitian):(tracelessPart A).IsHermitian:=by
  unfold tracelessPart
  exact hA.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))

theorem hermitian_trace_real {N:ℕ}{A:Color N}(hA:A.IsHermitian):(A.trace.re:ℂ)=A.trace:=by
  have H:star A.trace=A.trace:=by rw [←Matrix.trace_conjTranspose,hA.eq]
  exact Complex.conj_eq_iff_re.mp H

theorem tracelessPart_zero_trace {N:ℕ}(Np:0<N){A:Color N}(hA:A.IsHermitian):(tracelessPart A).trace=0:=by
  rw [tracelessPart,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul,
    Complex.ofReal_div,Complex.ofReal_natCast,hermitian_trace_real hA]
  field_simp [show (N:ℂ)≠0 by exact_mod_cast Np.ne'] <;> ring

theorem central_sub_bracket {N:ℕ}(A B:Color N):bracket (tracelessPart A) B=bracket A B:=by
  unfold tracelessPart bracket
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  abel

theorem traceless_connection_jet {N:ℕ}(x:Positions N)(Y:Scalars N)(A:Color N):
    generalJet x Y (tracelessPart A)=generalJet x Y A:=by
  funext I;rw [generalJet,generalJet,central_sub_bracket]

theorem traceless_connection_energy {N:ℕ}(g:ℝ)(x:Positions N)(Y:Scalars N)(A:Color N):
    generalEnergy g x Y (tracelessPart A)=generalEnergy g x Y A:=by
  rw [generalEnergy,generalEnergy,traceless_connection_jet]

theorem traceless_connection_gauss {N:ℕ}(x:Positions N)(Y:Scalars N)(A:Color N):
    generalGauss x Y (tracelessPart A)=generalGauss x Y A:=by
  rw [generalGauss,generalGauss,traceless_connection_jet]

theorem equal_spectrum_energy_sets {N:ℕ}(Np:0<N)(g:ℝ)(x:Positions N)(Y:Scalars N):
    {e:ℝ|∃A:Color N,A.IsHermitian∧A.trace=0∧e=generalEnergy g x Y A}=
      {e:ℝ|∃A:Color N,A.IsHermitian∧e=generalEnergy g x Y A}:=by
  ext e
  constructor
  · rintro ⟨A,hA,_,E⟩;exact ⟨A,hA,E⟩
  · rintro ⟨A,hA,E⟩
    refine ⟨tracelessPart A,tracelessPart_hermitian hA,tracelessPart_zero_trace Np hA,?_⟩
    rw [traceless_connection_energy,E]

theorem gaugeVariation_trace_zero {N:ℕ}(x:Positions N)(K:Color N)(I:Fin 6):
    (gaugeVariation x K I).trace=0:=by
  simp only [gaugeVariation,bracket,Matrix.trace_smul,Matrix.trace_sub]
  rw [Matrix.trace_mul_comm K (diagonalScalars x I),sub_self,smul_zero]

theorem relative_residual_trace {N:ℕ}(x:Positions N)(Y R:Scalars N)(K:Color N)
    (Y0:∀I,(Y I).trace=0)(hs:∀I,Y I=gaugeVariation x K I+R I)(I:Fin 6):
    (R I).trace=0:=by
  have H:=Y0 I
  rw [hs I,Matrix.trace_add,gaugeVariation_trace_zero,zero_add] at H
  exact H

theorem eigenvalue_tracefree {N:ℕ}(R:Scalars N)(v:Positions N)(R0:∀I,(R I).trace=0)
    (equiv:GaugeEquivalent R (diagonalScalars v)):∀I,∑a,v a I=0:=by
  obtain ⟨U,H⟩:=equiv
  apply (diagonal_traceless_iff v).mp
  intro I
  have U1:U.valᴴ*U.val=1:=Matrix.UnitaryGroup.star_mul_self U
  have U2:U.val*U.valᴴ=1:=Unitary.mul_star_self_of_mem U.prop
  have T:(R I).trace=(diagonalScalars v I).trace:=by
    calc
      _=(R I*U.val*U.valᴴ).trace:=by rw [Matrix.mul_assoc,U2,mul_one]
      _=(U.val*diagonalScalars v I*U.valᴴ).trace:=by rw [H]
      _=(U.valᴴ*(U.val*diagonalScalars v I)).trace:=Matrix.trace_mul_comm _ _
      _=_:=by rw [←Matrix.mul_assoc,U1,one_mul]
  exact T.symm.trans (R0 I)

theorem SU_actual_velocity_minimum {N:ℕ}(Np:0<N){g:ℝ}(hg:g≠0)(x:Positions N)
    {Y:Scalars N}(hY:HermitianScalars Y)(Y0:∀I,(Y I).trace=0)(hv:IsVacuumVelocity g x Y):
    ∃v:Positions N,(∀I,∑a,v a I=0)∧
      IsLeast {e:ℝ|∃A:Color N,A.IsHermitian∧A.trace=0∧e=generalEnergy g x Y A} (flatEnergy g v) ∧
      (∀A:Color N,generalEnergy g x Y A=flatEnergy g v ↔ generalGauss x Y A=0):=by
  obtain ⟨K,R,v,hK,hR,hs,hb,hc,U,hm,he⟩:=arbitrary_vacuum_velocity_minimum hg x hY hv
  refine ⟨v,eigenvalue_tracefree R v (relative_residual_trace x Y R K Y0 hs) U,?_,he⟩
  rw [equal_spectrum_energy_sets Np]
  exact hm

#print axioms equal_spectrum_energy_sets
#print axioms SU_actual_velocity_minimum
end AdS5CFT4.Moduli.CoulombKinetic
