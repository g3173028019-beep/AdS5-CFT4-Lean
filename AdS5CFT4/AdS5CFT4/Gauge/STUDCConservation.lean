import AdS5CFT4.Gauge.STUDCFlux
/-! Stationary homogeneous STU DC Maxwell row: all electric two-forms
have support only on v,r,y, so the original Cartan Chern–Simons
four-form source vanishes for any two of the three fields.
The exact radial flux polynomial proves that its true linearized
ordinary Maxwell divergence is the derivative of the physical
linear current. A continuous ingoing horizon trace then fixes the
constant current of any actual solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open Matrix Set Filter
open scoped BigOperators Topology
theorem field_support(a E B ε:ℝ)(i j:Ix)(h:field a E B ε i j≠0):
    (i=0∧j=1)∨(i=1∧j=0)∨(i=0∧j=2)∨(i=2∧j=0)∨(i=1∧j=2)∨(i=2∧j=1):=by
  fin_cases i <;>fin_cases j <;>norm_num [field] at h <;> decide
theorem actual_zero_cartan_CS(a E B a' E' B' ε:ℝ)(σ:Equiv.Perm Ix):
    field a E B ε (σ 1) (σ 2)*field a' E' B' ε (σ 3) (σ 4)=0:=by
  by_cases A:field a E B ε (σ 1) (σ 2)=0
  · simp [A]
  by_cases C:field a' E' B' ε (σ 3) (σ 4)=0
  · simp [C]
  have D13:σ 1≠σ 3:=σ.injective.ne (by decide)
  have D14:σ 1≠σ 4:=σ.injective.ne (by decide)
  have D23:σ 2≠σ 3:=σ.injective.ne (by decide)
  have D24:σ 2≠σ 4:=σ.injective.ne (by decide)
  have P:=field_support a E B ε _ _ A
  have Q:=field_support a' E' B' ε _ _ C
  exfalso
  rcases P with ⟨a1,a2⟩|⟨a1,a2⟩|⟨a1,a2⟩|⟨a1,a2⟩|⟨a1,a2⟩|⟨a1,a2⟩ <;>
    rcases Q with ⟨b1,b2⟩|⟨b1,b2⟩|⟨b1,b2⟩|⟨b1,b2⟩|⟨b1,b2⟩|⟨b1,b2⟩ <;> simp_all

/-- Genuine ordinary radial divergence: at each perturbation amplitude
the stationary homogeneous density has only the radial derivative.
The polynomial equality is the actual exactCurrent identity above
specialized to radial background/perturbation functions. -/
theorem actual_linearized_radial {F:ℝ→ℝ→ℝ}{J J3:ℝ→ℝ}{r j j3:ℝ}
    (hJ:HasDerivAt J j r)(hJ3:HasDerivAt J3 j3 r)
    (eq:∀ε:ℝ,(fun u=>F ε u)=ᶠ[𝓝 r](fun u=>ε*J u+ε^3*J3 u)):
    HasDerivAt (fun ε=>deriv (F ε) r) j 0:=by
  have E(ε:ℝ):deriv (F ε) r=ε*j+ε^3*j3:=by
    rw [(eq ε).deriv_eq]
    exact ((hJ.const_mul ε).fun_add (hJ3.const_mul (ε^3))).deriv
  simp_rw [E]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const j).fun_add
    ((hasDerivAt_pow 3 (0:ℝ)).mul_const j3))
theorem actual_radial_onShell {F:ℝ→ℝ→ℝ}{J J3:ℝ→ℝ}{r j j3:ℝ}
    (hJ:HasDerivAt J j r)(hJ3:HasDerivAt J3 j3 r)
    (eq:∀ε:ℝ,(fun u=>F ε u)=ᶠ[𝓝 r](fun u=>ε*J u+ε^3*J3 u))
    (row:deriv (fun ε=>deriv (F ε) r) 0=0):deriv J r=0:=by
  rw [(actual_linearized_radial hJ hJ3 eq).deriv] at row
  rw [hJ.deriv,row]

theorem actual_horizon_trace_constant {J:ℝ→ℝ}{h r:ℝ}(hr:h<r)
    (C:ContinuousOn J (Icc h r))(D:∀u∈Ioo h r, HasDerivAt J 0 u):
    J r=J h:=by
  obtain ⟨u,hu,E⟩:=exists_deriv_eq_slope J hr C
    (fun u hu=>(D u hu).differentiableAt.differentiableWithinAt)
  rw [(D u hu).deriv] at E
  field_simp [(sub_pos.mpr hr).ne'] at E
  linarith
#print axioms actual_zero_cartan_CS
#print axioms actual_linearized_radial
#print axioms actual_radial_onShell
#print axioms actual_horizon_trace_constant
end AdS5CFT4.Gauge.STUDC
