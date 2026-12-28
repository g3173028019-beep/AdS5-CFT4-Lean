import AdS5CFT4.Gauge.ColliderScalarVector
import AdS5CFT4.Gauge.ColliderWeyl
/-! Actual free N=4 SYM stress collider with the complete finite
color multiplicity and canonical physical species weights. The
2-real-scalar identical phase-space factor, the two opposite
Weyl detector assignments, and the two transverse photon polarizations
were independently obtained from original pair form factors.
At fixed total energy, the energy-flow reading is proportional to
these two-body intensities (Hofman--Maldacena collider prescription).
This is a free-theory result, not a proof of interacting ANEC or
nonrenormalization. -/
noncomputable section
namespace AdS5CFT4.Gauge.Collider
open Matrix Complex
open scoped BigOperators

def totalIntensity(E:Pol)(e:ℝ)(color:ℕ):ℝ:=
  color*(6*scalarIntensity E e+4*weylIntensity E e+vectorIntensity E e)

theorem free_multiplet_isotropic(E:Pol)(e:ℝ)(ep:0≤e)(s:E.IsSymm)(tr:E.trace=0)(color:ℕ):
    totalIntensity E e color=8*color*e^4*norm2 E:=by
  unfold totalIntensity
  rw [scalar_intensity,weyl_intensity E e ep s,vector_intensity E e s tr,pol_decomposition E s tr]
  ring

theorem true_SU_color_isotropic(E:Pol)(e:ℝ)(ep:0≤e)(s:E.IsSymm)(tr:E.trace=0)(N:ℕ):
    totalIntensity E e (N^2-1)=8*((N^2-1:ℕ):ℝ)*e^4*norm2 E:=
  free_multiplet_isotropic E e ep s tr _

/-- The same physical complex stress source in an arbitrary real
orthogonal detector frame. Recording both inverse products explicitly
avoids treating an arbitrary complex unitary matrix as a real rotation. -/
structure Frame where
  Q:Pol
  real:∀i j,star (Q i j)=Q i j
  left:Qᵀ*Q=1
  right:Q*Qᵀ=1

def rotated(F:Frame)(E:Pol):Pol:=F.Qᵀ*E*F.Q
theorem real_conjTranspose(F:Frame):F.Qᴴ=F.Qᵀ:=by
  ext i j
  exact F.real j i

theorem rotated_symm(F:Frame)(E:Pol)(s:E.IsSymm):(rotated F E).IsSymm:=by
  unfold rotated Matrix.IsSymm
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,s,Matrix.mul_assoc]

theorem rotated_trace(F:Frame)(E:Pol):(rotated F E).trace=E.trace:=by
  unfold rotated
  rw [Matrix.trace_mul_comm (F.Qᵀ*E) F.Q,←Matrix.mul_assoc,F.right,one_mul]

theorem norm_from_trace(E:Pol):norm2 E=((E*Eᴴ).trace).re:=by
  unfold norm2 Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.star_def,Complex.mul_conj]

theorem rotated_norm(F:Frame)(E:Pol):norm2 (rotated F E)=norm2 E:=by
  rw [norm_from_trace,norm_from_trace]
  apply congrArg Complex.re
  have Q1:(F.Qᵀ)ᴴ=F.Q:=by
    rw [←real_conjTranspose F,Matrix.conjTranspose_conjTranspose]
  unfold rotated
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,real_conjTranspose F,Q1]
  have P:(F.Qᵀ*E*F.Q)*(F.Qᵀ*(Eᴴ*F.Q))=F.Qᵀ*(E*Eᴴ)*F.Q:=by
    calc
      _=F.Qᵀ*E*(F.Q*F.Qᵀ)*Eᴴ*F.Q:=by noncomm_ring
      _=F.Qᵀ*(E*Eᴴ)*F.Q:=by simp [F.right,Matrix.mul_assoc]
  rw [P,Matrix.trace_mul_comm (F.Qᵀ*(E*Eᴴ)) F.Q,←Matrix.mul_assoc,F.right,one_mul]

theorem physical_frame_independence(F:Frame)(E:Pol)(e:ℝ)(ep:0≤e)(s:E.IsSymm)(tr:E.trace=0)(color:ℕ):
    totalIntensity (rotated F E) e color=totalIntensity E e color:=by
  rw [free_multiplet_isotropic _ _ ep (rotated_symm F E s) (by rw [rotated_trace,tr]),
    free_multiplet_isotropic E e ep s tr,rotated_norm]

/-- Given the standard energy-flow normalization on the sky,
a nonzero color/stress source has no directional dependence and
its normalized flux is exactly E_total/(4π). No coupling extrapolation. -/
def normalizedFlux (E:Pol)(e:ℝ)(color:ℕ)(energy:ℝ)(F:Frame):ℝ:=
  energy/(4*Real.pi)*totalIntensity (rotated F E) e color /
  (8*color*e^4*norm2 E)
theorem actual_isotropic_energy_flow(F:Frame)(E:Pol)(e energy:ℝ)(ep:0<e)(s:E.IsSymm)
    (tr:E.trace=0)(color:ℕ)(cp:0<color)(np:0<norm2 E):
    normalizedFlux E e color energy F=energy/(4*Real.pi):=by
  unfold normalizedFlux
  rw [physical_frame_independence F E e ep.le s tr,free_multiplet_isotropic E e ep.le s tr]
  have N:(8*(color:ℝ)*e^4*norm2 E)≠0:=by positivity
  exact mul_div_cancel_right₀ _ N

#print axioms free_multiplet_isotropic
#print axioms physical_frame_independence
#print axioms actual_isotropic_energy_flow
end AdS5CFT4.Gauge.Collider
