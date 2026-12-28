import AdS5CFT4.Perturbative.QSCHahnPhysicalMoments

/-! Exact finite integer-grid sums needed for the actual
large-spin low moments. Scale by the actual positive spin
S=n+2, so the first two diagonal Jacobi power sums and the
adjacent fourth-moment term have true limits 1/3,1/5,1/5.
No continuum Riemann approximation is posited. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Real Filter Finset
open scoped BigOperators Topology

def sumTwo(n:ℕ):ℝ:=∑j∈range n,((j:ℝ)+1)^2
def sumFour(n:ℕ):ℝ:=∑j∈range n,((j:ℝ)+1)^4
def sumAdjacent(n:ℕ):ℝ:=∑j∈range n,((j:ℝ)+1)^2*((j:ℝ)+2)^2

theorem sumTwo_formula(n:ℕ):sumTwo n=(n:ℝ)*((n:ℝ)+1)*(2*(n:ℝ)+1)/6:=by
  induction n with
  | zero=>norm_num [sumTwo]
  | succ n ih=>
    rw [sumTwo,sum_range_succ,←sumTwo,ih,Nat.cast_succ]
    ring

theorem sumFour_formula(n:ℕ):sumFour n=(n:ℝ)*((n:ℝ)+1)*(2*(n:ℝ)+1)*
    (3*(n:ℝ)^2+3*(n:ℝ)-1)/30:=by
  induction n with
  | zero=>norm_num [sumFour]
  | succ n ih=>
    rw [sumFour,sum_range_succ,←sumFour,ih,Nat.cast_succ]
    ring

theorem sumAdjacent_formula(n:ℕ):sumAdjacent n=(n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)*
    (3*(n:ℝ)^2+6*(n:ℝ)+1)/15:=by
  induction n with
  | zero=>norm_num [sumAdjacent]
  | succ n ih=>
    rw [sumAdjacent,sum_range_succ,←sumAdjacent,ih,Nat.cast_succ]
    ring

def spinInv(n:ℕ):ℝ:=((n:ℝ)+2)⁻¹

theorem spin_inv_zero:Tendsto spinInv atTop (𝓝 0):=by
  have A:Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop:=
    tendsto_atTop_mono (f:=fun n:ℕ=>(n:ℝ)) (fun _=>by linarith) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp A

theorem sumTwo_limit:Tendsto (fun n=>sumTwo (n+1)/((n:ℝ)+2)^3) atTop (𝓝 (1/3)):=by
  let F:=fun x:ℝ=>(1-x)*(2-x)/6
  have C:Continuous F:=by unfold F;fun_prop
  have T:=(C.tendsto 0).comp spin_inv_zero
  have E(n:ℕ):F (spinInv n)=sumTwo (n+1)/((n:ℝ)+2)^3:=by
    have P:(0:ℝ)<(n:ℝ)+2:=by positivity
    rw [sumTwo_formula]
    unfold F spinInv
    push_cast
    field_simp [P.ne']
    <;>ring
  convert T.congr' (Eventually.of_forall E) using 1 <;>norm_num [F]

theorem sumFour_limit:Tendsto (fun n=>sumFour (n+1)/((n:ℝ)+2)^5) atTop (𝓝 (1/5)):=by
  let F:=fun x:ℝ=>(1-x)*(2-x)*(3*(1-x)^2+3*(1-x)*x-x^2)/30
  have C:Continuous F:=by unfold F;fun_prop
  have T:=(C.tendsto 0).comp spin_inv_zero
  have E(n:ℕ):F (spinInv n)=sumFour (n+1)/((n:ℝ)+2)^5:=by
    have P:(0:ℝ)<(n:ℝ)+2:=by positivity
    rw [sumFour_formula]
    unfold F spinInv
    push_cast
    field_simp [P.ne']
    <;>ring
  convert T.congr' (Eventually.of_forall E) using 1 <;>norm_num [F]

theorem sumAdjacent_limit:Tendsto (fun n=>sumAdjacent n/((n:ℝ)+2)^5) atTop (𝓝 (1/5)):=by
  let F:=fun x:ℝ=>(1-2*x)*(1-x)*(3*(1-2*x)^2+6*(1-2*x)*x+x^2)/15
  have C:Continuous F:=by unfold F;fun_prop
  have T:=(C.tendsto 0).comp spin_inv_zero
  have E(n:ℕ):F (spinInv n)=sumAdjacent n/((n:ℝ)+2)^5:=by
    have P:(0:ℝ)<(n:ℝ)+2:=by positivity
    rw [sumAdjacent_formula]
    unfold F spinInv
    field_simp [P.ne']
    <;>ring
  convert T.congr' (Eventually.of_forall E) using 1 <;>norm_num [F]

#print axioms sumTwo_limit
#print axioms sumFour_limit
#print axioms sumAdjacent_limit
end AdS5CFT4.Perturbative.QSC.Hahn
