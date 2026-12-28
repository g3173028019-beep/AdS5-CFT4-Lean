import AdS5CFT4.Localization.WallMassHessianRoot
import AdS5CFT4.Localization.WallMassRayRegular
/-! # Actual finite-rank mass Hessian of the 3d S-duality wall
The full mass-dependent partition function has already been derived
from the nested Cartan integrals, including colliding masses. We now
differentiate its real free energy at zero mass, along any Cartan ray.
Interpreting this Hessian as a physical current two-point normalization
requires the independent three-dimensional supersymmetric Ward identity. -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.WallMassHessian
open WallHyper WallMassRay WallRootLimit WallQuiver
def free {n:ℕ}(v:E n)(t:ℝ):ℝ := -log ‖Z n (fun i↦t*v i) 0‖
def diff {n:ℕ}(v:E n)(i j:Fin n):ℝ := π*(v j-v i)
theorem rootprod_log {n:ℕ}(f:Fin n→Fin n→ℝ)(P:∀ i j,0<f i j):
    log (rootProd f)=∑i,∑j∈univ.filter (i<·),log (f i j):=by
  unfold rootProd
  rw [log_prod (fun i _↦(prod_pos (fun j _↦P i j)).ne')]
  simp_rw [log_prod (fun j _↦(P _ j).ne')]
theorem value_pos (n:ℕ):0<WallFreeRate.value n:=by
  unfold WallFreeRate.value; positivity [WallFreeRate.Gpos n]
theorem quiver_real {n:ℕ}(m:E n):
    ‖Z n m 0‖=WallFreeRate.value n*rootProd (fun i j:Fin n↦(root (π*(m j-m i)))⁻¹):=by
  rw [all_mass_quiver,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (value_pos n)]
  congr 1
  unfold rootProd
  simp only [norm_prod,norm_inv,Complex.norm_real,Real.norm_eq_abs]
  apply prod_congr rfl;intro i _
  apply prod_congr rfl;intro j _
  rw [show WallConfluent.b=root from rfl,abs_of_pos (root_pos _)]
theorem free_eq {n:ℕ}(v:E n)(t:ℝ):
    free v t= -log (WallFreeRate.value n)+∑i,∑j∈univ.filter (i<·),response (t*diff v i j):=by
  unfold free
  have P:0<rootProd (fun i j:Fin n↦(root (π*((t*v j)-(t*v i))))⁻¹):=by
    unfold rootProd;apply prod_pos;intro i _;apply prod_pos;intro j _;exact inv_pos.mpr (root_pos _)
  rw [quiver_real,log_mul (value_pos n).ne' P.ne',rootprod_log]
  · simp only [log_inv,sum_neg_distrib,neg_add_rev,neg_neg]
    rw [add_comm]
    unfold response diff
    congr 1
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    congr 2;ring
  · intro i j;exact inv_pos.mpr (root_pos _)
theorem first_ray {n:ℕ}(v:E n)(t:ℝ):
    deriv (free v) t=∑i,∑j∈univ.filter (i<·),deriv response (t*diff v i j)*diff v i j:=by
  have E : HasDerivAt (fun s↦-log (WallFreeRate.value n)+∑i,∑j∈univ.filter (i<·),response (s*diff v i j))
      (∑i,∑j∈univ.filter (i<·),deriv response (t*diff v i j)*diff v i j) t:=by
    apply HasDerivAt.const_add
    apply HasDerivAt.fun_sum;intro i _
    apply HasDerivAt.fun_sum;intro j _
    have A:HasDerivAt response (deriv response (t*diff v i j)) (t*diff v i j):=
      (response_deriv _).differentiableAt.hasDerivAt
    have B:HasDerivAt (fun s:ℝ↦s*diff v i j) (diff v i j) t:=by simpa using (hasDerivAt_id' t).mul_const (diff v i j)
    exact HasDerivAt.comp t (h₂:=response) (h:=fun s:ℝ↦s*diff v i j) A B
  rw [show free v=fun s↦-log (WallFreeRate.value n)+∑i,∑j∈univ.filter (i<·),response (s*diff v i j) from funext (free_eq v)]
  exact E.deriv
theorem hessian_ray {n:ℕ}(v:E n):
    HasDerivAt (deriv (free v)) ((π^2/3)*∑i,∑j∈univ.filter (i<·),(v j-v i)^2) 0:=by
  simp_rw [show deriv (free v)=fun t↦∑i,∑j∈univ.filter (i<·),deriv response (t*diff v i j)*diff v i j from funext (first_ray v)]
  have E:HasDerivAt (fun t:ℝ↦∑i,∑j∈univ.filter (i<·),deriv response (t*diff v i j)*diff v i j)
    (∑i,∑j∈univ.filter (i<·),(1/3)*diff v i j*diff v i j) 0:=by
    apply HasDerivAt.fun_sum;intro i _
    apply HasDerivAt.fun_sum;intro j _
    have A:HasDerivAt (fun t:ℝ↦deriv response (t*diff v i j)) ((1/3)*diff v i j) 0:=by
      have C:HasDerivAt (deriv response) (1/3) (0*diff v i j):=by simpa using curvature
      have D:HasDerivAt (fun t:ℝ↦t*diff v i j) (diff v i j) 0:=by simpa using (hasDerivAt_id' 0).mul_const (diff v i j)
      exact HasDerivAt.comp 0 (h₂:=deriv response) (h:=fun t:ℝ↦t*diff v i j) C D
    exact A.mul_const _
  convert E using 1
  simp only [Finset.mul_sum,diff]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;ring
#print axioms free_eq
#print axioms hessian_ray
end AdS5CFT4.Localization.WallMassHessian
