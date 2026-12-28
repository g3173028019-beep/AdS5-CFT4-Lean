import AdS5CFT4.Localization.MaximalGiantCharge
import AdS5CFT4.Localization.GiantExpansionDictionary
import AdS5CFT4.Localization.OrientifoldRP3Probe
import AdS4CFT3.D4FluxActualBargmannProbabilityMeasure
/-! # Selected negative-charge maximal giant oscillator quantization
The true classical homogeneous BPS phase plane has canonical
dp∧dq pullback −2N dx∧dy and charge shift −N|z|².
With the standard oscillator quantization and normal ordering
(supplied), choose z as annihilator and conjugate z as creator.
Verify the literal polynomial operator commutator, the nonnegative
Gaussian norm of every state, and the negative relative charge
spectrum. This is one mode, not a derivation of noncommuting U(m)
worldvolume quantum theory nor the full giant index.
The trace converges only on the negative-charge side q>1; at
0<q<1 its rational continuation is precisely not a convergent trace.
-/
noncomputable section
open Real Polynomial MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.MaximalGiantOneMode
open GiantExpansionDictionary
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (bare bare_overlap μ)

/-- Reuse only the actual S³ angular integral from the projective
geometry module, not its RP³ quotient or shifted O3 charge.
For the ordinary AdS5×S5 D3 five-form flux the full wrapped
angular scale is N. -/
theorem trueD3_scale{L gs α r:ℝ}(G:0<gs)(A:0<α)(R:0<r)(N:ℕ)
    (F:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N):
    (∫_s:CircleImageFlux.Sphere 4,L^4/((2*π)^3*gs*α^2) ∂CircleImageFlux.angular 4)=(N:ℝ):=by
  have C:L^4=4*π*gs*N*α^2:=(AdS5CFT4.Moduli.quantized_flux_iff_charge G R 1 (L^4) N).mp F
  rw [integral_const,smul_eq_mul,OrientifoldRP3Probe.measured_S3,C]
  field_simp [G.ne',A.ne',Real.pi_ne_zero]
  <;>ring
theorem actual_maximal_charge(N:ℕ):
    (N:ℝ)+N*deriv (MaximalGiantLimit.spinL 0 0) 1=N ∧
    N*(deriv (MaximalGiantLimit.spinL 0 0) 1-MaximalGiantLimit.spinL 0 0 1)=N:=by
  have H:=MaximalGiantLimit.shifted_energy (x:=0) (y:=0)
    (by norm_num [MaximalGiantCartesian.radiusSq,MaximalGiantCartesian.square]) (N:ℝ)
  simpa [MaximalGiantCartesian.radiusSq,MaximalGiantCartesian.square] using H

def create(p:ℂ[X]):ℂ[X]:=X*p
def annihilate(p:ℂ[X]):ℂ[X]:=p.derivative
def relCharge(p:ℂ[X]):ℂ[X]:= -create (annihilate p)
theorem actual_CCR(p:ℂ[X]):annihilate (create p)-create (annihilate p)=p:=by
  simp [annihilate,create,derivative_mul]
def zOp(N:ℝ)(p:ℂ[X]):ℂ[X]:=((sqrt N:ℝ):ℂ)⁻¹•annihilate p
def zbarOp(N:ℝ)(p:ℂ[X]):ℂ[X]:=((sqrt N:ℝ):ℂ)⁻¹•create p
theorem create_linear(c:ℂ)(p:ℂ[X]):create (c•p)=c•create p:=by
  unfold create
  simp only [Polynomial.smul_eq_C_mul]
  ring
theorem annihilate_linear(c:ℂ)(p:ℂ[X]):annihilate (c•p)=c•annihilate p:=by
  unfold annihilate
  exact map_smul _ _ _
theorem z_commutator{N:ℝ}(N0:0<N)(p:ℂ[X]):
    zOp N (zbarOp N p)-zbarOp N (zOp N p)=((N:ℂ)⁻¹)•p:=by
  have E:((sqrt N:ℝ):ℂ)^2=(N:ℂ):=by exact_mod_cast sq_sqrt N0.le
  unfold zOp zbarOp
  simp only [annihilate_linear,create_linear,smul_smul,←smul_sub,actual_CCR,←sq]
  rw [inv_pow,E]
theorem creation_negative(p:ℂ[X]):relCharge (create p)-create (relCharge p)= -create p:=by
  simp only [relCharge,annihilate,create,derivative_mul,derivative_X,one_mul]
  ring
theorem eigen_negative(n:ℕ):relCharge (X^n)= -((n:ℂ)•(X^n)):=by
  unfold relCharge create annihilate
  cases n with
  | zero=>simp
  | succ n=>
    rw [derivative_pow,derivative_X,mul_one,Nat.succ_sub_one]
    simp only [smul_eq_C_mul]
    push_cast
    ring
theorem actual_norm(n:ℕ):
    (∫z:ℂ,conj (z^n)*z^n ∂μ)=(n.factorial:ℂ):=by
  change (∫z,bare n n z ∂μ)=_
  simp [bare_overlap]
theorem norm_positive(n:ℕ):0<((∫z:ℂ,conj (z^n)*z^n ∂μ):ℂ).re:=by
  rw [actual_norm]
  exact_mod_cast Nat.factorial_pos n

theorem true_negative_trace{q:ℝ}(Q:1<q):
    Summable (fun n:ℕ↦(q⁻¹)^n) ∧ (∑'n:ℕ,(q⁻¹)^n)=rationalGiant 1 q⁻¹:=by
  have A:0<q:=zero_lt_one.trans Q
  have B:q⁻¹<1:=(inv_lt_one₀ A).2 Q
  refine ⟨summable_geometric_of_lt_one (inv_nonneg.mpr A.le) B,?_⟩
  rw [tsum_geometric_of_lt_one (inv_nonneg.mpr A.le) B]
  simp [rationalGiant,GiantExpansionProduct.poch,GiantExpansionProduct.tail,Finset.prod_range_succ]
theorem not_trace{q:ℝ}(Q:0<q)(R:q<1):¬Summable (fun n:ℕ↦(q⁻¹)^n):=by
  intro H
  have T:=H.tendsto_atTop_zero
  have B:∀n:ℕ,1≤(q⁻¹)^n:=fun n↦one_le_pow₀ ((one_le_inv₀ Q).2 R.le)
  have E:=ge_of_tendsto' T B
  norm_num at E
#print axioms actual_CCR
#print axioms z_commutator
#print axioms creation_negative
#print axioms eigen_negative
#print axioms actual_norm
#print axioms true_negative_trace
#print axioms not_trace
end AdS5CFT4.Localization.MaximalGiantOneMode
