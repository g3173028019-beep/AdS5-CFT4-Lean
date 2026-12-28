import AdS5CFT4.Moduli.TorusCenterChernWeil

/-! Constant Cartan flux is a genuine local Yang–Mills stationary
background. Its true Euclidean action density gives an exact
Bogomolny bound for this selected two-plane family. In the matrix
coupling convention S=(4g²)^−1 sum_μν Tr Fμν², the self-dual action
is 4π² |Q|/g² (=8π²|Q|/gYM² for gYM²=2g²). -/
noncomputable section
namespace AdS5CFT4.Moduli.TorusCenter
open Matrix Finset
open scoped BigOperators

theorem covariantly_constant {N:ℕ}(u v:Charges N)(x:X)(κ μ ν:Fin 4)(a b:Fin N):
    HasDerivAt (fun t:ℝ=>F u v (Function.update x κ t) μ ν a b) 0 (x κ) ∧
    bracket (A u v x κ) (F u v x μ ν)=0:=by
  constructor
  · simpa only [actual_curvature] using
      hasDerivAt_const (x κ) ((derivative u v μ ν-derivative u v ν μ) a b)
  · have C:(diagCharge u)*(diagCharge v)=(diagCharge v)*(diagCharge u):=by
      simp [diagCharge,Matrix.diagonal_mul_diagonal,mul_comm]
    rw [actual_curvature]
    unfold A derivative bracket
    split_ifs <;>simp [Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
      C,smul_smul,mul_comm]

def YMActionDensity {N:ℕ}(g:ℝ)(u v:Charges N)(x:X):ℝ:=
    (∑μ:Fin 4,∑ν:Fin 4,((F u v x μ ν)*(F u v x μ ν)).trace.re)/(4*g^2)
def YMAction {N:ℕ}(g:ℝ)(u v:Charges N):ℝ:=cubeIntegral (YMActionDensity g u v)

theorem actual_YM_density {N:ℕ}(g:ℝ)(u v:Charges N)(x:X):
    YMActionDensity g u v x=
      2*Real.pi^2/g^2*(chargePair u u+chargePair v v):=by
  unfold YMActionDensity
  simp only [actual_curvature,derivative,Fin.sum_univ_four]
  norm_num [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,
    trace_charge_product,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem original_YM_action {N:ℕ}(g:ℝ)(u v:Charges N):
    YMAction g u v=2*Real.pi^2/g^2*(chargePair u u+chargePair v v):=by
  unfold YMAction cubeIntegral
  simp_rw [actual_YM_density]
  simp

theorem charge_cs {N:ℕ}(u v:Charges N):
    2*|chargePair u v|≤chargePair u u+chargePair v v:=by
  have P:0≤∑a,(u a-v a)^2:=sum_nonneg fun _ _=>sq_nonneg _
  have M:0≤∑a,(u a+v a)^2:=sum_nonneg fun _ _=>sq_nonneg _
  have E:(∑a,(u a-v a)^2)=chargePair u u+chargePair v v-2*chargePair u v:=by
    unfold chargePair
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have G:(∑a,(u a+v a)^2)=chargePair u u+chargePair v v+2*chargePair u v:=by
    unfold chargePair
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [E] at P;rw [G] at M
  rcases le_total 0 (chargePair u v) with h|h
  · rw [abs_of_nonneg h];linarith
  · rw [abs_of_nonpos h];linarith

theorem classical_action_bound {N:ℕ}(g:ℝ)(u v:Charges N):
    4*Real.pi^2/g^2*|instantonNumber u v|≤YMAction g u v:=by
  rw [actual_number,original_YM_action]
  convert mul_le_mul_of_nonneg_left (charge_cs u v)
    (show 0≤2*Real.pi^2/g^2 by positivity) using 1 <;>ring

theorem selected_selfdual {N:ℕ}(g:ℝ)(u:Charges N)(x:X):
    F u u x 0 1=F u u x 2 3 ∧
    0 ≤ instantonNumber u u ∧
    YMAction g u u=4*Real.pi^2/g^2*instantonNumber u u:=by
  obtain ⟨h1,h2,_⟩:=F_blocks u u x
  constructor
  · rw [h1,h2]
  rw [actual_number,original_YM_action]
  constructor
  · exact sum_nonneg fun _ _=>mul_self_nonneg _
  · ring

#print axioms covariantly_constant
#print axioms original_YM_action
#print axioms classical_action_bound
#print axioms selected_selfdual
end AdS5CFT4.Moduli.TorusCenter
