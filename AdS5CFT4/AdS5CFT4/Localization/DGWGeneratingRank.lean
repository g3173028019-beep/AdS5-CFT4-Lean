import AdS5CFT4.Localization.DGWGeneratingPDE
import AdS5CFT4.Localization.DGWGeneratingRecurrence
import AdS5CFT4.Localization.DGWRankPolynomial
/-! # Actual all-rank coefficient recurrence of the DGW generating function
The original positive real branch is smooth locally at z=0 for t>0.
Extract the literal derivative jets using the true polynomial PDE.
Two distinct bridges are not presumed: the closed generating function's
all-rank coefficient identity with the original finite Jacobi formula
(DGW Eq.2.2) and the interchange of its t-jets with all z-jets.
The final finite Jacobi differential relation states these inputs
explicitly, with 2× old kernel convention (2102.09537 Eq.1.3 vs
2210.14038 Eq.1.2), not as custom axioms or as a complete physical lattice proof.
-/
noncomputable section
open Filter
open scoped Topology
namespace AdS5CFT4.Localization.DGWGeneratingAlgebra
open DGWGeneratingTaylor
theorem root_patch{t:ℝ}(T:0<t):∀ᶠz in 𝓝 (0:ℝ),0<A z∧0<D t z:=by
  have H:0<A 0:=by norm_num [A]
  have B:0<D t 0:=by simp [D];positivity
  exact ((A_D 0).continuousAt.eventually (Ioi_mem_nhds H)).and
     ((D_z t 0).continuousAt.eventually (Ioi_mem_nhds B))

theorem smooth_W{t:ℝ}(T:0<t)(n:ℕ):ContDiffAt ℝ n (W t) 0:=by
  have H:A 0≠0:=by norm_num [A]
  have B:D t 0≠0:=by simp [D];positivity
  have FA:ContDiffAt ℝ n A 0:=by unfold A;fun_prop
  have FD:ContDiffAt ℝ n (D t) 0:=by unfold D;fun_prop
  exact (contDiffAt_const.mul (FA.rpow_const_of_ne H)).mul (FD.rpow_const_of_ne B)
theorem smooth_gen{t:ℝ}(T:0<t)(n:ℕ):ContDiffAt ℝ n (gen t) 0:=by
  apply (smooth_W T n).mul
  unfold P
  fun_prop
def Lt(t z:ℝ):ℝ:=t^2*gtt t z+2*t*gt t z
theorem smooth_L{t:ℝ}(T:0<t)(n:ℕ):ContDiffAt ℝ n (Lt t) 0:=by
  have B:D t 0≠0:=by simp [D];positivity
  have M:ContDiffAt ℝ n (D t) 0:=by unfold D;fun_prop
  have W0:=smooth_W T n
  have H:ContDiffAt ℝ n (ht t) 0:=by unfold ht Dt;fun_prop
  have J:ContDiffAt ℝ n (htt t) 0:=by
    unfold htt Dt Dtt
    have B2:D t 0^2≠0:=pow_ne_zero _ B
    fun_prop
  have P0:ContDiffAt ℝ n (P t) 0:=by unfold P;fun_prop
  have P1:ContDiffAt ℝ n (Pt t) 0:=by unfold Pt;fun_prop
  have P2:ContDiffAt ℝ n (Ptt t) 0:=by unfold Ptt;fun_prop
  unfold Lt gt gtt
  fun_prop

def rankCoeff(n:ℕ)(t:ℝ):ℝ:=coeff n (gen t)
def leftCoeff(n:ℕ)(t:ℝ):ℝ:=coeff n (Lt t)

theorem actual_rank(n:ℕ){t:ℝ}(T:0<t):
    leftCoeff (n+3) t=
      (n+3:ℕ)*(n+2:ℕ)*rankCoeff (n+4) t-
      2*((n+3:ℕ)^2-1:ℝ)*rankCoeff (n+3) t+
      (n+3:ℕ)*(n+4:ℕ)*rankCoeff (n+2) t:=by
  have F:=smooth_gen T (n+4)
  have G:ContDiffAt ℝ (n+4:ℕ) (deriv (gen t)) 0:=
    (smooth_gen T (n+5)).derivWithin (by exact_mod_cast (show n+4+1≤n+5 by omega))
  have G5:ContDiffAt ℝ (n+5:ℕ) (deriv (gen t)) 0:=
    (smooth_gen T (n+6)).derivWithin (by exact_mod_cast (show n+5+1≤n+6 by omega))
  have H:ContDiffAt ℝ (n+4:ℕ) (deriv (deriv (gen t))) 0:=
    G5.derivWithin (by exact_mod_cast (show n+4+1≤n+5 by omega))
  have E:shifted 1 (Lt t)=ᶠ[𝓝 (0:ℝ)]rhs (gen t):=(root_patch T).mono (fun z ⟨A0,D0⟩↦by
    unfold shifted Lt rhs
    rw [pow_one,(gen_z A0 D0).deriv,true_gzz A0 D0]
    exact verified_pde A0 D0)
  exact rank_recurrence n F G H (smooth_L T (n+4)) E

/-- The finite-rank Jacobi consequence, conditional on the
source's coefficient identification and the corresponding
t/z jet interchange. This theorem does not use or restore the
previous long lattice/heat transform closure. -/
theorem jacobi_rank(n:ℕ){t:ℝ}(T:0<t)
    (C:∀k:ℕ,2*rankCoeff k t=DGWRankPolynomial.B k t)
    (J:2*leftCoeff (n+3) t=
      t^2*deriv (deriv (DGWRankPolynomial.B (n+3))) t+
      2*t*deriv (DGWRankPolynomial.B (n+3)) t):
    t^2*deriv (deriv (DGWRankPolynomial.B (n+3))) t+
      2*t*deriv (DGWRankPolynomial.B (n+3)) t=
      (n+3:ℕ)*(n+2:ℕ)*DGWRankPolynomial.B (n+4) t-
      2*((n+3:ℕ)^2-1:ℝ)*DGWRankPolynomial.B (n+3) t+
      (n+3:ℕ)*(n+4:ℕ)*DGWRankPolynomial.B (n+2) t:=by
  rw [←J]
  calc
    _ = (n+3:ℕ)*(n+2:ℕ)*(2*rankCoeff (n+4) t)-
      2*((n+3:ℕ)^2-1:ℝ)*(2*rankCoeff (n+3) t)+
      (n+3:ℕ)*(n+4:ℕ)*(2*rankCoeff (n+2) t):=by rw [actual_rank n T];ring
    _ = _ :=by rw [C,C,C]
#print axioms actual_rank
#print axioms jacobi_rank
end AdS5CFT4.Localization.DGWGeneratingAlgebra
