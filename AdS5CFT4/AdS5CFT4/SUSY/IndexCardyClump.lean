import AdS5CFT4.SUSY.IndexCardyLimit
import AdS5CFT4.SUSY.IndexBernoulli
import AdS5CFT4.SUSY.IndexWeylHaar
/-! # Exact cubic phase of the clumped finite-N trace before the holonomy integral
The eigenvalues are kept on the compact torus. Adj(U^n) is the actual
trace of the traceless conjugation representation, not N² independent
Abelian particles. This is a pointwise Cardy limit, also for moving clumps;
there is no claim of saddle dominance in an oscillatory gauge integral. -/
open Real Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.IndexCardy
open IndexHaar IndexBernoulli
open AdS4CFT3.D4FluxIndexHaarProjection
open AdS4CFT3.RankOneBF (ch)
theorem unit_ch(n:ℤ)(x:AdS4CFT3.RankOneBF.T):‖ch n x‖=1:=by
  change ‖(AddCircle.toCircle (n • x):ℂ)‖=1;exact Circle.norm_coe _
theorem adj_bound {N:ℕ}(n:ℤ)(x:Tor N):‖adj n x‖≤(N:ℝ)^2+1:=by
  have S(m:ℤ):‖∑i:Fin N,ch m (x i)‖≤N:=calc
    _≤∑i:Fin N,‖ch m (x i)‖:=norm_sum_le _ _
    _=(N:ℝ):=by simp [unit_ch]
  rw [IndexHaar.diagonal];exact (norm_sub_le _ _).trans (by rw [norm_mul,norm_one,sq];gcongr <;>exact S _)
theorem clump_adj {N:ℕ}(n:ℤ)(x:Tor N)(h:∀i j,x i=x j):adj n x=(N:ℂ)^2-1:=by
  unfold adj
  have H(i j:Fin N):ch n (x i-x j)=1:=by rw [h i j,sub_self];simp
  simp_rw [at_edge,H]
  simp [pow_two]
theorem adj_cont {N:ℕ}(n:ℤ):Continuous (adj (N:=N) n):=by
  unfold adj
  apply Continuous.sub _ continuous_const
  apply continuous_finsetSum _;intro i _
  apply continuous_finsetSum _;intro j _
  exact cont _
def phase(x y z:ℝ):Fin 3→ℂ:=![wave 1 x,wave 1 y,wave 1 z]
theorem phase_norm(x y z:ℝ)(i:Fin 3):‖phase x y z i‖=1:=by fin_cases i <;>simp only [phase,Fin.mk_zero,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;>unfold wave <;>exact Complex.norm_exp_ofReal_mul_I _
theorem phase_power(n:ℕ)(u:ℝ):wave 1 u^n=wave n u:=by
  unfold wave;rw [←Complex.exp_nat_mul];congr 1;push_cast;ring
theorem phase_bal {x y z:ℝ}{m:ℕ}(h:x+y+z=m):phase x y z 0*phase x y z 1*phase x y z 2=1:=by
  change wave 1 x*wave 1 y*wave 1 z=1
  rw [←IndexBernoulli.add,←IndexBernoulli.add,h,period]
theorem phase_head(n:ℕ)(x y z:ℝ):head (phase x y z) n=num n x y z:=by
  change -(1-wave 1 x^n)*(1-wave 1 y^n)*(1-wave 1 z^n)=_
  simp [phase_power,num]
theorem cubic_coefficient {N:ℕ} (v w:ℂ){x y z:ℝ}
    (X:x∈Set.Icc (0:ℝ) 1)(Y:y∈Set.Icc (0:ℝ) 1)(Z:z∈Set.Icc (0:ℝ) 1)(bal:x+y+z=1):
    (∑'n:ℕ,head (phase x y z) n/(v*w)*((N:ℂ)^2-1)/(n:ℂ)^3)=
      (((N:ℂ)^2-1)/(v*w))*(4*(π:ℂ)^3*Complex.I*(x*y*z:ℝ)):=by
  have H:= (IndexBernoulli.coefficient X Y Z 1 (by simpa using bal)).tsum_eq
  have S: (fun n:ℕ↦head (phase x y z) n/(v*w)*((N:ℂ)^2-1)/(n:ℂ)^3)=
      (fun n:ℕ↦(((N:ℂ)^2-1)/(v*w))*(num n x y z/(n:ℂ)^3)):=by
    ext n;rw [phase_head];ring
  rw [S,tsum_mul_left,H,chamber1 bal];push_cast;ring
theorem moving {N:ℕ}{v w:ℂ}(μ:Fin 3→ℂ){d:ℝ}
    (hd:0<d)(V:d≤v.re)(W:d≤w.re)(M:∀i,d≤(μ i).re)
    {x y z:ℝ}(X:x∈Set.Icc 0 1)(Y:y∈Set.Icc 0 1)(Z:z∈Set.Icc 0 1)(B:x+y+z=1)
    (U:ℝ→Tor N)(U₀:Tor N)(lim:Tendsto U (𝓝[>] (0:ℝ)) (𝓝 U₀))(cl:∀i j,U₀ i=U₀ j):
    Tendsto (fun β:ℝ↦(β:ℂ)^2*L v w μ (phase x y z) (fun b n↦adj (n:ℤ) (U b)) β)
      (𝓝[>] 0) (𝓝 ((((N:ℂ)^2-1)/(v*w))*(4*(π:ℂ)^3*Complex.I*(x*y*z:ℝ)))):=by
  have H:=all_windings hd V W M (phase_norm x y z) (phase_bal (m:=1) (by simpa using B))
    (fun b n↦adj (n:ℤ) (U b)) (fun _↦((N:ℂ)^2-1)) (fun β _ n↦adj_bound _ _) (fun n↦by
      rw [←clump_adj (n:=(n:ℤ)) U₀ cl];exact (adj_cont (n:=(n:ℤ))).continuousAt.tendsto.comp lim)
  rwa [cubic_coefficient v w X Y Z B] at H
#print axioms adj_bound
#print axioms moving
end AdS5CFT4.SUSY.IndexCardy
