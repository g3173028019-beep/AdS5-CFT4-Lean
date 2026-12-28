import AdS5CFT4.Localization.ProjectiveTwistWeak
import AdS5CFT4.Localization.BoundaryNeumannFree
/-! Original signed-Cartan integral of the charge-conjugation
twisted RP^4 matrix model, N=2n, no additional holonomy sum.
Keep the two real symmetry signs separately. The common physical
normalization depends on the source convention; this is the actual
integral containing the complete Δ(a²)² and the product of 2a coth/tanh.
The common dilation is σ²=gYM²/(16π²). -/
noncomputable section
open Real Finset MeasureTheory Filter Set Matrix
open scoped Topology
namespace AdS5CFT4.Localization.ProjectiveTwist
open ClassicalRootMass OrientifoldHermiteParity BoundaryNeumann
def raw {n:ℕ}(σ:ℝ)(e:Bool)(a:cartan n):ℝ:=
  exp (-(halfsq a)/σ^2)*(vandermonde (fun i↦(a i)^2)).det^2*∏i,weight e (a i)
def partition (n:ℕ)(σ:ℝ)(e:Bool):ℝ:=∫a:cartan n,raw σ e a
def degree (n:ℕ)(e:Bool):ℕ:=4*n.choose 2+2*parity e*n
theorem physicalRaw {n:ℕ}(σ:ℝ)(e:Bool)(a:cartan n)(A:∀i,a i≠0):
    raw σ e a=exp (-(halfsq a)/σ^2)*(vandermonde (fun i↦(a i)^2)).det^2*
      ∏i,(if e then 2*a i*tanh (π*a i) else 2*a i*(cosh (π*a i)/sinh (π*a i))) :=by
  unfold raw
  simp_rw [original_factor e (A _)]
theorem raw_scale {n:ℕ}{σ:ℝ}(S:σ≠0)(e:Bool)(x:cartan n):
    raw σ e (σ•x)=σ^(degree n e)*(gweight x*(parityWeyl (parity e) x*scaled σ e x)):=by
  unfold raw
  rw [halfsq_scale,show -(σ^2*halfsq x)/σ^2=-(halfsq x) by field_simp]
  rw [show (fun i:Fin n↦((σ•x) i)^2)=σ^2•(fun i:Fin n↦(x i)^2) by ext i;simp [Pi.smul_apply,smul_eq_mul,mul_pow]]
  rw [det_scale,mul_pow,←pow_mul,←pow_mul,show 2*(n.choose 2*2)=4*n.choose 2 by omega]
  unfold degree gweight parityWeyl scaled weight
  simp_rw [Pi.smul_apply,smul_eq_mul,mul_pow,←show (if e then 1 else 0:ℕ)=parity e by rfl]
  simp_rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul]
  rw [pow_add]
  ring
theorem rawI {n:ℕ}{σ:ℝ}(S:0<σ)(T:σ≤1)(e:Bool):Integrable (raw (n:=n) σ e) volume:=by
  rw [←integrable_comp_smul_iff volume _ S.ne']
  simp_rw [raw_scale S.ne']
  apply Integrable.const_mul
  apply volumeI
  exact (root_integrability _).mp (scaledI S.le T e)
theorem original_scaled {n:ℕ}{σ:ℝ}(S:0<σ)(e:Bool):
    partition n σ e/σ^(n+degree n e)=sqrtTwoPi^n*measured n σ e:=by
  have V:=Measure.integral_comp_inv_smul_of_nonneg (volume:Measure (cartan n))
    (raw (n:=n) σ e) (inv_nonneg.mpr S.le)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_inv,smul_eq_mul] at V
  simp_rw [raw_scale S.ne',integral_const_mul] at V
  rw [volumeUnit,←measured_root] at V
  unfold partition measured
  rw [pow_add]
  rw [inv_pow] at V
  field_simp [S.ne'] at V ⊢
  linear_combination -V
theorem total_degree (n:ℕ)(e:Bool):
    n+degree n e=n*(2*n-1+2*parity e):=by
  have D:=BoundaryNeumann.degree n
  by_cases N:n=0
  · simp [N,degree]
  have H:1≤2*n:=by omega
  have E:(n+degree n e:ℝ)=n*(2*n-1+2*parity e):=by
    simp only [degree,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,D]
    ring
  exact_mod_cast (show ((n+degree n e:ℕ):ℝ)=((n*(2*n-1+2*parity e):ℕ):ℝ) by
    push_cast [Nat.cast_sub H];exact E)
theorem original_weak_limit (n:ℕ)(e:Bool):
    Tendsto (fun σ:ℝ↦partition n σ e/σ^(n*(2*n-1+2*parity e))) (𝓝[>] (0:ℝ))
      (𝓝 (sqrtTwoPi^n*(residual e 0^n*rootPartition n (parity e)))):=by
  refine ((weak_limit n e).const_mul (sqrtTwoPi^n)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ S
  rw [←total_degree n e]
  exact (original_scaled S e).symm
theorem original_coeff_pos (n:ℕ)(e:Bool):0<sqrtTwoPi^n*(residual e 0^n*rootPartition n (parity e)):=
  mul_pos (pow_pos sqtpPos _) (weak_coeff_pos n e)
#print axioms physicalRaw
#print axioms original_weak_limit
end AdS5CFT4.Localization.ProjectiveTwist
